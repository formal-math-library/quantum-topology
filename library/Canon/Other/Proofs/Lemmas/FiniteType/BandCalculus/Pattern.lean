import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Congruence
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.Doubling
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning

/-!
# Patterns under the last strand

A pattern of level zero is a straight strand. A pattern of the next level creates a pair of ends,
clasps one of them with the bundle on top of a pattern and turns that bundle down. A braid is
absorbed over the patterns of a level when, with its last strand replaced by the bundle on top of
such a pattern, it may be removed there up to boxes of the Brunnian braid.

## Main definitions

* `Canon.SlicedTangle.IsPattern`: the patterns.
* `Canon.SlicedTangle.absorbedBraids`: the absorbed braids, a subgroup.
-/

noncomputable section

namespace Canon.SlicedTangle

open BraidGroup (ofWord toPerm natGen)
open CodeValue (Word)

variable {κ : Type} {n j M : ℕ} {D E : Set (TangleEnd κ)} {s t L : List (TangleEnd κ)} {W : Word κ}

/-- The double crossing of one strand with a bundle on its right. -/
def claspWord (b : TangleEnd κ) (t : List (TangleEnd κ)) : Word κ :=
  braidWord true [b] t ++ braidWord true t [b]

/-- The next pattern: a new pair on the left, one of it clasped with the bundle, which is then
turned down. -/
def patternStep (t : List (TangleEnd κ)) (e : TangleEnd κ) (W : Word κ) : Word κ :=
  W.map (Slice.whisker · [] (dualEnds t)) ++
    (⟨[], .cup e, t ++ dualEnds t⟩ ::
      ((claspWord e.flip t).map (Slice.whisker · [e] (dualEnds t)) ++
      (capsWord t).map (Slice.whisker · [e, e.flip] [])))

/-- The patterns of each level, with their lower and upper ends, on strands that run in
directions of `D`, the straight strand in one of `E` as well. -/
inductive IsPattern (D E : Set (TangleEnd κ)) :
    ℕ → List (TangleEnd κ) → List (TangleEnd κ) → (Word κ) → Prop
  | zero (a : TangleEnd κ) (ha : a ∈ D) (ha' : a ∈ E) : IsPattern D E 0 [a] [a] []
  | succ {j : ℕ} {s t : List (TangleEnd κ)} {W : Word κ} (h : IsPattern D E j s t W)
      (e : TangleEnd κ) (he : e.flip ∈ D) :
      IsPattern D E (j + 1) (s ++ dualEnds t) [e, e.flip] (patternStep t e W)

theorem isPath_claspWord (b : TangleEnd κ) (t : List (TangleEnd κ)) :
    IsPath (b :: t) (claspWord b t) (b :: t) :=
  (isPath_braidWord true [b] t).append (by simpa using isPath_braidWord true t [b])

theorem IsPattern.isPath (h : IsPattern D E j s t W) : IsPath s W t := by
  induction h with
  | zero a ha ha' => exact rfl
  | @succ j s t W h e he ih =>
    refine IsPath.append (t := t ++ dualEnds t) (by simpa using ih.whisker [] (dualEnds t))
      ⟨by simp [Slice.src, Generator.src], ?_⟩
    refine IsPath.append (t := e :: e.flip :: (t ++ dualEnds t)) ?_ ?_
    · simpa [Slice.tgt, Generator.tgt] using (isPath_claspWord e.flip t).whisker [e] (dualEnds t)
    · simpa using (isPath_capsWord (Coupon := NoCoupon κ) t).whisker [e, e.flip] []

theorem IsPattern.one_le_top (h : IsPattern D E j s t W) : 1 ≤ t.length := by
  cases h <;> simp

theorem IsPattern.one_le_bottom (h : IsPattern D E j s t W) : 1 ≤ s.length := by
  induction h with
  | zero => simp
  | succ h e he ih => simp; omega

/-! ### Braids with the last strand replaced by a bundle -/

/-- The slices of a word with the last strand replaced by the bundle `t`. -/
def bundleSlices (L t : List (TangleEnd κ)) (w : BraidWord (M + 1)) : Word κ :=
  braidSlices (L ++ t) (bundleWord t.length w)

variable [Inhabited κ]

/-- A diagram on the bundle slides along a word that keeps the last strand. -/
theorem exists_bundle_natural (hL : L.length = M) {w : BraidWord (M + 1)}
    (hw : toPerm (ofWord w) (Fin.last M) = Fin.last M) :
    ∃ L', L'.length = M ∧ (∀ a ∈ L', a ∈ L) ∧ ∀ t : List (TangleEnd κ),
      braidEnds (L ++ t) (bundleWord t.length w) = L' ++ t ∧
        ∀ (t' : List (TangleEnd κ)) (v : Word κ), IsPath t v t' →
          WordIsotopic (L ++ t) (L' ++ t') (bundleSlices L t w ++ v.map (Slice.whisker · L' []))
            (v.map (Slice.whisker · L []) ++ bundleSlices L t' w) := by
  let a : TangleEnd κ := (default, false)
  obtain ⟨L', R', e, hl, i⟩ := exists_cableWord_natural (Coupon := NoCoupon κ) (L := L)
    (R := []) (a := a) (p := Fin.last M) (by simp [hL]) (by simp [hL]) w
  rw [hw] at hl
  have hR : R' = [] := List.eq_nil_of_length_eq_zero (by
    have := congrArg List.length e
    simp [hL] at this
    have hl' : L'.length = M := hl
    omega)
  subst hR
  refine ⟨L', hl, fun x hx => ?_, fun t => ?_⟩
  · have h₀ : braidEnds (L ++ []) (bundleWord 0 w) = L' ++ [] := by
      simpa [bundleWord] using (i [] (M := M) (by simp)).1
    simp only [List.append_nil] at h₀
    exact mem_of_mem_braidEnds (w := bundleWord 0 w) (h₀ ▸ hx)
  obtain ⟨e₁, g⟩ := i t (M := M + t.length) (by omega)
  refine ⟨by simpa [bundleWord] using e₁, fun t' v hv => ?_⟩
  simpa [bundleSlices, bundleWord] using g t' (M' := M + t'.length) (by omega) v hv

/-- Along a pure word a diagram on the bundle comes back to its place. -/
theorem wordIsotopic_bundle_natural (hL : L.length = M) {w : BraidWord (M + 1)}
    (hw : toPerm (ofWord w) = 1) {t t' : List (TangleEnd κ)} {v : Word κ} (hv : IsPath t v t') :
    WordIsotopic (L ++ t) (L ++ t') (bundleSlices L t w ++ v.map (Slice.whisker · L []))
      (v.map (Slice.whisker · L []) ++ bundleSlices L t' w) := by
  have := (wordIsotopic_cableWord_of_pure (Coupon := NoCoupon κ) (L := L) (R := [])
    (a := (default, false)) (p := Fin.last M) (by simp [hL]) (by simp [hL])
    (MonoidHom.mem_ker.2 hw) t
    (M := M + t.length) (by omega)).2 t' (M' := M + t'.length) (by omega) v hv
  simpa [bundleSlices, bundleWord] using this

theorem braidEnds_bundleWord (hL : L.length = M) {w : BraidWord (M + 1)}
    (hw : toPerm (ofWord w) = 1) (t : List (TangleEnd κ)) :
    braidEnds (L ++ t) (bundleWord t.length w) = L ++ t := by
  have := (wordIsotopic_cableWord_of_pure (Coupon := NoCoupon κ) (L := L) (R := [])
    (a := (default, false)) (p := Fin.last M) (by simp [hL]) (by simp [hL])
    (MonoidHom.mem_ker.2 hw) t
    (M := M + t.length) (by omega)).1
  simpa [bundleWord] using this

omit [Inhabited κ] in
theorem bundleSlices_append (v : BraidWord (M + 1)) {w : BraidWord (M + 1)}
    (hw : toPerm (ofWord w) (Fin.last M) = Fin.last M) {L' : List (TangleEnd κ)}
    (e : braidEnds (L ++ t) (bundleWord t.length w) = L' ++ t) :
    bundleSlices L t (v ++ w) = bundleSlices L t w ++ bundleSlices L' t v := by
  rw [bundleSlices, bundleWord_append v hw, braidSlices_append, e]
  rfl

omit [Inhabited κ] in
theorem wordIsotopic_bundleSlices_congr (hL : L.length = M) (ht : 1 ≤ t.length)
    {v w : BraidWord (M + 1)} (e : ofWord v = ofWord w) :
    WordIsotopic (L ++ t) (braidEnds (L ++ t) (bundleWord t.length v)) (bundleSlices L t v)
      (bundleSlices L t w) :=
  wordIsotopic_braidSlices (by simp [hL]) (ofWord_bundleWord_congr ht e)

theorem isPath_bundleSlices (hL : L.length = M) {w : BraidWord (M + 1)}
    (hw : toPerm (ofWord w) = 1) (t : List (TangleEnd κ)) :
    IsPath (L ++ t) (bundleSlices L t w) (L ++ t) := by
  have := isPath_braidSlices (Coupon := NoCoupon κ) (L ++ t) (bundleWord t.length w)
  rwa [braidEnds_bundleWord hL hw t] at this

/-! ### Absorbed braids -/

/-- A word is absorbed over the pattern `W`. -/
def AbsorbedWord (n : ℕ) (D E : Set (TangleEnd κ)) (L s t : List (TangleEnd κ))
    (W : Word κ) (w : BraidWord (M + 1)) :
    Prop :=
  BoxEquivalent n D E (L ++ s) (L ++ t) (W.map (Slice.whisker · L []) ++ bundleSlices L t w)
    (W.map (Slice.whisker · L []))

/-- The pure braids absorbed over all patterns of level `j` on strands in directions of `D`, with
the last strand replaced by the bundle on top. -/
def absorbedBraids (n : ℕ) (D E : Set (TangleEnd κ)) (j M : ℕ) :
    Subgroup (BraidGroup (M + 1)) where
  carrier := {z | toPerm z = 1 ∧ ∀ (s t : List (TangleEnd κ)) (W : Word κ), IsPattern D E j s t W →
    ∀ L : List (TangleEnd κ), L.length = M → (∀ a ∈ L, a ∈ D) →
      ∀ w : BraidWord (M + 1), ofWord w = z →
      AbsorbedWord n D E L s t W w}
  one_mem' := ⟨map_one _, fun s t W hW L hL hD w hw => by
    have hp : IsPath (L ++ s) (W.map (Slice.whisker · L [])) (L ++ t) := by
      simpa using hW.isPath.whisker L []
    have := (wordIsotopic_bundleSlices_congr hL hW.one_le_top
      (v := w) (w := []) (by rw [hw, BraidGroup.ofWord_nil])).cast rfl
        (braidEnds_bundleWord hL (by rw [hw, map_one]) t)
    simpa [AbsorbedWord, bundleSlices, bundleWord, cableWord, braidSlices] using
      (this.appendLeft hp).boxEquivalent (n := n) (D := D) (E := E)⟩
  mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul, hx.1, hy.1, mul_one],
    fun s t W hW L hL hD w hw => by
      obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective x
      obtain ⟨b, rfl⟩ := BraidGroup.ofWord_surjective y
      have hp : IsPath (L ++ s) (W.map (Slice.whisker · L [])) (L ++ t) := by
        simpa using hW.isPath.whisker L []
      have i := ((wordIsotopic_bundleSlices_congr hL hW.one_le_top (v := w) (w := a ++ b)
        (by rw [hw, BraidGroup.ofWord_append])).cast rfl
          (braidEnds_bundleWord hL (by rw [hw, map_mul, hx.1, hy.1, mul_one]) t)).appendLeft hp
      rw [bundleSlices_append (L' := L) a (by rw [hy.1]; rfl) (braidEnds_bundleWord hL hy.1 t)] at i
      have k := (hy.2 s t W hW L hL hD b rfl).appendRight (isPath_bundleSlices hL hx.1 t)
      rw [List.append_assoc] at k
      exact (i.boxEquivalent (n := n) (D := D) (E := E)).trans
        (k.trans (hx.2 s t W hW L hL hD a rfl))⟩
  inv_mem' := fun {x} hx => ⟨by rw [map_inv, hx.1, inv_one], fun s t W hW L hL hD w hw => by
    obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective x
    have hwp : toPerm (ofWord w) = 1 := by rw [hw, map_inv, hx.1, inv_one]
    have hp : IsPath (L ++ s) (W.map (Slice.whisker · L [])) (L ++ t) := by
      simpa using hW.isPath.whisker L []
    have hab : ofWord (w ++ a) = ofWord ([] : BraidWord (M + 1)) := by
      rw [BraidGroup.ofWord_append, hw, inv_mul_cancel, BraidGroup.ofWord_nil]
    have i := ((wordIsotopic_bundleSlices_congr hL hW.one_le_top hab).cast rfl
      (braidEnds_bundleWord hL (by rw [hab, BraidGroup.ofWord_nil, map_one]) t)).appendLeft hp
    rw [bundleSlices_append (L' := L) w (by rw [hx.1]; rfl) (braidEnds_bundleWord hL hx.1 t)] at i
    have k := (hx.2 s t W hW L hL hD a rfl).appendRight (isPath_bundleSlices hL hwp t)
    rw [List.append_assoc] at k
    have := k.symm.trans (i.boxEquivalent (n := n) (D := D) (E := E))
    simpa [AbsorbedWord, bundleSlices, bundleWord, cableWord, braidSlices] using this⟩

/-- A braid keeping the last position carries absorbed braids to absorbed braids. -/
theorem conj_mem_absorbedBraids {z k : BraidGroup (M + 1)} (hz : z ∈ absorbedBraids n D E j M)
    (hk : toPerm k (Fin.last M) = Fin.last M) : k * z * k⁻¹ ∈ absorbedBraids n D E j M := by
  refine ⟨by rw [map_mul, map_mul, hz.1, mul_one, map_inv, mul_inv_cancel],
    fun s t W hW L hL hD w hw => ?_⟩
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective z
  obtain ⟨c, rfl⟩ := BraidGroup.ofWord_surjective k
  obtain ⟨c', hc'⟩ := BraidGroup.ofWord_surjective (ofWord c)⁻¹
  have hc'p : toPerm (ofWord c') (Fin.last M) = Fin.last M := by
    rw [hc', map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hk]
  obtain ⟨L', hL', hmem, nat⟩ := exists_bundle_natural hL hc'p
  obtain ⟨L'', -, -, nat''⟩ := exists_bundle_natural hL' hk
  have hback : ∀ u : List (TangleEnd κ), braidEnds (L' ++ u) (bundleWord u.length c) = L ++ u :=
    fun u => by
      rw [← (nat u).1, ← braidEnds_append, ← bundleWord_append c hc'p]
      exact braidEnds_bundleWord hL
        (by rw [BraidGroup.ofWord_append, hc', mul_inv_cancel, map_one]) u
  have hcd : toPerm (ofWord (a ++ c')) (Fin.last M) = Fin.last M := by
    rw [BraidGroup.ofWord_append, map_mul, Equiv.Perm.mul_apply, hc'p, hz.1]; rfl
  have hw' : ofWord w = ofWord (c ++ (a ++ c')) := by
    rw [hw, BraidGroup.ofWord_append, BraidGroup.ofWord_append, hc', mul_assoc]
  have e₁ : braidEnds (L ++ t) (bundleWord t.length (a ++ c')) = L' ++ t := by
    rw [bundleWord_append a hc'p, braidEnds_append, (nat t).1, braidEnds_bundleWord hL' hz.1]
  have i := ((wordIsotopic_bundleSlices_congr hL hW.one_le_top hw').cast rfl
    (braidEnds_bundleWord hL (by rw [hw, map_mul, map_mul, hz.1, mul_one, map_inv,
      mul_inv_cancel]) t)).appendLeft (v := W.map (Slice.whisker · L [])) (u := L ++ s)
        (by simpa using hW.isPath.whisker L [])
  rw [bundleSlices_append c hcd e₁, bundleSlices_append a hc'p (nat t).1] at i
  have pc : IsPath (L' ++ t) (bundleSlices L' t c) (L ++ t) := by
    have := isPath_braidSlices (Coupon := NoCoupon κ) (L' ++ t) (bundleWord t.length c)
    rwa [hback t] at this
  have pc' : IsPath (L ++ s) (bundleSlices L s c') (L' ++ s) := by
    have := isPath_braidSlices (Coupon := NoCoupon κ) (L ++ s) (bundleWord s.length c')
    rwa [(nat s).1] at this
  have pa := isPath_bundleSlices (t := t) hL' (w := a) hz.1
  -- the first braid slides below the pattern
  have j₁ := (((nat s).2 t W hW.isPath).symm.appendRight (pa.append pc)).boxEquivalent
    (n := n) (D := D) (E := E)
  have j₂ :=
    ((hz.2 s t W hW L' hL' (fun x hx => hD x (hmem x hx)) a rfl).appendLeft pc').appendRight pc
  have j₃ := (((nat s).2 t W hW.isPath).appendRight pc).boxEquivalent (n := n) (D := D) (E := E)
  have hab : ofWord (c ++ c') = ofWord ([] : BraidWord (M + 1)) := by
    rw [BraidGroup.ofWord_append, hc', mul_inv_cancel, BraidGroup.ofWord_nil]
  have j₄ := (((wordIsotopic_bundleSlices_congr hL hW.one_le_top hab).cast rfl
    (braidEnds_bundleWord hL (by rw [hab, BraidGroup.ofWord_nil, map_one]) t)).appendLeft
      (v := W.map (Slice.whisker · L [])) (u := L ++ s)
        (by simpa using hW.isPath.whisker L [])).boxEquivalent (n := n) (D := D) (E := E)
  rw [bundleSlices_append c hc'p (nat t).1] at j₄
  simp only [List.append_assoc] at i j₁ j₂ j₃ j₄
  have := (i.boxEquivalent (n := n) (D := D) (E := E)).trans (j₁.trans (j₂.trans (j₃.trans j₄)))
  simpa [AbsorbedWord, bundleSlices, bundleWord, cableWord, braidSlices] using this

/-- A braid absorbed over the straight strand is removable. -/
theorem absorbedBraids_zero_le : absorbedBraids n D D 0 M ≤ removableBraids n D (M + 1) := by
  intro z hz
  refine ⟨MonoidHom.mem_ker.2 hz.1, fun s w hs hD hw => ?_⟩
  obtain ⟨L, a, rfl⟩ := (List.eq_nil_or_concat' s).resolve_left (by rintro rfl; simp at hs)
  have := hz.2 [a] [a] [] (.zero a (hD a (by simp)) (hD a (by simp))) L (by simpa using hs)
    (fun x hx => hD x (List.mem_append_left _ hx)) w hw
  simpa [AbsorbedWord, bundleSlices, bundleWord] using this

end Canon.SlicedTangle
