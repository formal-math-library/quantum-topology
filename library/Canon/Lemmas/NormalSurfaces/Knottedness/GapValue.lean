/-
Values on the gaps of edges from their boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface

/-!
# Values on the gaps of the edges

When numbers of points are given on the darts, alike on the copies of each edge, values on the
gaps at the boundary that agree on the two boundary darts of an edge, and values on the gaps of the
other edges that agree on their copies, are those of one value of the gaps of each edge.

## Main definitions

* `PatternedComplex.gapReversal`: the gaps of a dart as seen from its image under an involution.
* `PatternedComplex.edgeGapSetoid`: the copies of one gap of an edge.

## Main results

* `PatternedComplex.exists_gapValue`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex} {count : Fin C.size → ℕ} {β : Type*}

/-- The gaps of a dart seen backwards from its image under an involution; fixed darts keep
theirs. -/
def gapReversal (f : Perm (Fin C.size)) (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, count (f d) = count d) : Perm (Place count) :=
  let g : Place count → Place count := fun x =>
    if f x.1 = x.1 then x else ⟨f x.1, ⟨count x.1 - x.2.1, by rw [hc]; omega⟩⟩
  have hg : Involutive g := fun x => by
    by_cases h : f x.1 = x.1
    · simp [g, h]
    · have h' : f (f x.1) ≠ f x.1 := fun e => h (f.injective e)
      simp only [g, if_neg h, if_neg h']
      exact Place.ext_val (hf x.1) (by simp only [hc]; omega)
  hg.toPerm g

section

variable {f : Perm (Fin C.size)} {hf : ∀ d, f (f d) = d} {hc : ∀ d, count (f d) = count d}

/-- Reversed twice a gap is back. -/
theorem gapReversal_gapReversal : Involutive (gapReversal f hf hc) :=
  (gapReversal f hf hc).left_inv

/-- The gaps of a fixed dart are kept. -/
theorem gapReversal_eq_self {x : Place count} (h : f x.1 = x.1) : gapReversal f hf hc x = x :=
  if_pos h

/-- The reversed gap lies on the image dart. -/
theorem fst_gapReversal (x : Place count) : (gapReversal f hf hc x).1 = f x.1 := by
  by_cases h : f x.1 = x.1
  · rw [gapReversal_eq_self h, h]
  · exact congrArg Sigma.fst (if_neg h)

/-- On a moved dart reversed gaps are the pairs that make up the number of points. -/
theorem gapReversal_eq {x y : Place count} (h : f x.1 ≠ x.1) (hd : y.1 = f x.1)
    (hsum : x.2.1 + y.2.1 = count x.1) : gapReversal f hf hc x = y :=
  (if_neg h).trans (Place.ext_val hd.symm (by
    show count x.1 - x.2.1 = y.2.1
    omega))

end

variable (hflip : ∀ d, count (C.flip d) = count d) (hglue : ∀ d, count (C.glue d) = count d)

/-- The copies of one gap of an edge, chained by flipping and gluing. -/
def edgeGapSetoid : Setoid (Place count) :=
  circleSetoid (gapReversal C.flip C.flip_flip hflip) (gapReversal C.glue C.glue_glue hglue)

variable {hflip hglue}

/-- A gap on the flipped dart is a copy. -/
theorem edgeGapSetoid_flip {x y : Place count} (hd : y.1 = C.flip x.1)
    (hsum : x.2.1 + y.2.1 = count x.1) : edgeGapSetoid hflip hglue x y :=
  gapReversal_eq (hf := C.flip_flip) (hc := hflip) (C.flip_ne x.1) hd hsum ▸
    circleSetoid_left _ _ x

/-- A gap on the glued dart is a copy. -/
theorem edgeGapSetoid_glue {x y : Place count} (hk : C.kind x.1 = .glued)
    (hd : y.1 = C.glue x.1) (hsum : x.2.1 + y.2.1 = count x.1) :
    edgeGapSetoid hflip hglue x y :=
  gapReversal_eq (hf := C.glue_glue) (hc := hglue) ((C.glue_ne_iff _).2 hk) hd hsum ▸
    circleSetoid_right _ _ x

/-- Copies lie on copies of one edge. -/
theorem circleSetoid_fst {x y : Place count} (h : edgeGapSetoid hflip hglue x y) :
    circleSetoid C.flip C.glue x.1 y.1 := by
  refine Setoid.eqvGen_le (s := (circleSetoid C.flip C.glue).comap
    fun z : Place count => z.1) ?_ h
  rintro u u' (rfl | rfl)
  · show circleSetoid C.flip C.glue u.1 (gapReversal C.flip C.flip_flip hflip u).1
    rw [fst_gapReversal]
    exact circleSetoid_left C.flip C.glue u.1
  · show circleSetoid C.flip C.glue u.1 (gapReversal C.glue C.glue_glue hglue u).1
    rw [fst_gapReversal]
    exact circleSetoid_right C.flip C.glue u.1

/-- A gap has a copy on every copy of its edge. -/
theorem exists_edgeGapSetoid_fst {x : Place count} {e : Fin C.size}
    (he : circleSetoid C.flip C.glue x.1 e) :
    ∃ z : Place count, z.1 = e ∧ edgeGapSetoid hflip hglue x z := by
  let Q : Fin C.size → Prop := fun d => ∃ z : Place count, z.1 = d ∧ edgeGapSetoid hflip hglue x z
  have step : ∀ d, Q d → Q (C.flip d) ∧ Q (C.glue d) := by
    rintro d ⟨z, rfl, hz⟩
    exact ⟨⟨_, fst_gapReversal z, Setoid.trans' _ hz (circleSetoid_left _ _ z)⟩,
      ⟨_, fst_gapReversal z, Setoid.trans' _ hz (circleSetoid_right _ _ z)⟩⟩
  suffices key : ∀ d d', circleSetoid C.flip C.glue d d' → (Q d ↔ Q d') from
    (key _ _ he).1 ⟨x, rfl, Setoid.refl' _ _⟩
  intro d d' hdd
  induction hdd with
  | rel u u' h =>
    rcases h with rfl | rfl
    · exact ⟨fun h => (step _ h).1, fun h => by simpa [C.flip_flip] using (step _ h).1⟩
    · exact ⟨fun h => (step _ h).2, fun h => by simpa [C.glue_glue] using (step _ h).2⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The gaps at the two boundary darts of an edge are copies. -/
theorem edgeGapSetoid_boundaryMate {x y : Place count} (hx : C.kind x.1 ≠ .glued)
    (hy : y.1 = C.boundaryMate x.1) (hsum : x.2.1 + y.2.1 = count x.1) :
    edgeGapSetoid hflip hglue x y := by
  obtain ⟨d, ⟨z, rfl, hz, hc, hr⟩, hd⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne
    C.glue_glue (glue_eq_self_iff.2 hx)
    (P := fun d => ∃ z : Place count, z.1 = d ∧ z.2.1 = x.2.1 ∧ count z.1 = count x.1 ∧
      edgeGapSetoid hflip hglue x z)
    ⟨x, rfl, rfl, rfl, Setoid.refl' _ _⟩
    fun d ⟨z, hzd, hz, hc, hr⟩ hne => by
      subst hzd
      have := z.2.2
      let u : Place count := ⟨C.flip z.1, ⟨count z.1 - z.2.1, by rw [hflip]; omega⟩⟩
      let w : Place count := ⟨C.glue (C.flip z.1),
        ⟨count (C.flip z.1) - (count z.1 - z.2.1), by rw [hglue]; omega⟩⟩
      refine ⟨w, rfl, ?_, (hglue _).trans ((hflip _).trans hc),
        Setoid.trans' _ hr (Setoid.trans' _ (edgeGapSetoid_flip (y := u) rfl ?_)
          (edgeGapSetoid_glue (x := u) ((C.glue_ne_iff _).1 hne) rfl ?_))⟩
      · show count (C.flip z.1) - (count z.1 - z.2.1) = x.2.1
        rw [hflip]
        omega
      · show z.2.1 + (count z.1 - z.2.1) = count z.1
        omega
      · show count z.1 - z.2.1 + (count (C.flip z.1) - (count z.1 - z.2.1)) = count (C.flip z.1)
        rw [hflip]
        omega
  exact Setoid.trans' _ hr (edgeGapSetoid_flip (hy.trans hd.symm) (by omega))

/-- Values at the boundary that agree on the two boundary darts of an edge agree on copies. -/
theorem eq_of_edgeGapSetoid {v : Place count → β}
    (hv : ∀ (x y : Place count), C.kind x.1 ≠ .glued → y.1 = C.boundaryMate x.1 →
      x.2.1 + y.2.1 = count x.1 → v y = v x)
    {x y : Place count} (hx : C.kind x.1 ≠ .glued) (hy : C.kind y.1 ≠ .glued)
    (hxy : edgeGapSetoid hflip hglue x y) : v y = v x := by
  by_cases e : y = x
  · rw [e]
  have hfix : ∀ z : Place count, C.kind z.1 ≠ .glued →
      gapReversal C.glue C.glue_glue hglue z = z :=
    fun z hz => gapReversal_eq_self (glue_eq_self_iff.2 hz)
  obtain ⟨z, -, hz⟩ := existsUnique_other_fixed gapReversal_gapReversal
    (fun u hu => C.flip_ne u.1 ((fst_gapReversal (hf := C.flip_flip) (hc := hflip) u).symm.trans
      (congrArg Sigma.fst hu))) gapReversal_gapReversal (hfix x hx)
  have hc : count (C.boundaryMate x.1) = count x.1 := by
    refine ((Setoid.eqvGen_le (s := Setoid.ker count) ?_) (circleSetoid_boundaryMate x.1)).symm
    rintro u w (rfl | rfl)
    exacts [(hflip u).symm, (hglue u).symm]
  let m : Place count := ⟨C.boundaryMate x.1, ⟨count x.1 - x.2.1, by rw [hc]; omega⟩⟩
  have hm : x.2.1 + m.2.1 = count x.1 := by
    have := x.2.2
    show x.2.1 + (count x.1 - x.2.1) = count x.1
    omega
  have hne : m ≠ x := fun e' => boundaryMate_ne hx (congrArg Sigma.fst e')
  rw [show y = m from (hz y ⟨e, hfix y hy, hxy⟩).trans
    (hz m ⟨hne, hfix m (kind_boundaryMate_ne hx), edgeGapSetoid_boundaryMate hx rfl hm⟩).symm]
  exact hv x m hx rfl hm

/-- **Values of the gaps of all edges from those at the boundary**: `v` on the boundary and `w` on
the edges without boundary. -/
theorem exists_gapValue (hflip : ∀ d, count (C.flip d) = count d)
    (hglue : ∀ d, count (C.glue d) = count d) (v w : Place count → β)
    (hv : ∀ (x y : Place count), C.kind x.1 ≠ .glued → y.1 = C.boundaryMate x.1 →
      x.2.1 + y.2.1 = count x.1 → v y = v x)
    (hw : ∀ x y : Place count, (∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued) →
      (y.1 = C.flip x.1 ∨ y.1 = C.glue x.1) → x.2.1 + y.2.1 = count x.1 → w y = w x) :
    ∃ G : Place count → β,
      (∀ x y : Place count, y.1 = C.flip x.1 → x.2.1 + y.2.1 = count x.1 → G y = G x) ∧
      (∀ x y : Place count, C.kind x.1 = .glued → y.1 = C.glue x.1 →
        x.2.1 + y.2.1 = count x.1 → G y = G x) ∧
      (∀ x, C.kind x.1 ≠ .glued → G x = v x) ∧
      ∀ x : Place count, (∀ e, circleSetoid C.flip C.glue x.1 e → C.kind e = .glued) →
        G x = w x := by
  classical
  let r : Setoid (Place count) := edgeGapSetoid hflip hglue
  let hit : Place count → Prop := fun x => ∃ y, r x y ∧ C.kind y.1 ≠ .glued
  let G : Place count → β := fun x => if h : hit x then v h.choose else w x
  have hstep : ∀ x y : Place count, r x y →
      (y.1 = C.flip x.1 ∨ y.1 = C.glue x.1) → x.2.1 + y.2.1 = count x.1 → G y = G x := by
    intro x y hxy hd hsum
    by_cases hx : hit x
    · have hy : hit y := ⟨hx.choose, Setoid.trans' _ (Setoid.symm' _ hxy) hx.choose_spec.1,
        hx.choose_spec.2⟩
      simp only [G, dif_pos hx, dif_pos hy]
      exact eq_of_edgeGapSetoid hv hx.choose_spec.2 hy.choose_spec.2 (Setoid.trans' _
        (Setoid.symm' _ hx.choose_spec.1) (Setoid.trans' _ hxy hy.choose_spec.1))
    · have hy : ¬ hit y := fun ⟨z, hz, hk⟩ => hx ⟨z, Setoid.trans' _ hxy hz, hk⟩
      simp only [G, dif_neg hx, dif_neg hy]
      refine hw x y (fun e he => by_contra fun hk => hx ?_) hd hsum
      obtain ⟨z, rfl, hz⟩ := exists_edgeGapSetoid_fst he
      exact ⟨z, hz, hk⟩
  refine ⟨G, fun x y hd hsum => hstep x y (edgeGapSetoid_flip hd hsum) (.inl hd) hsum,
    fun x y hk hd hsum => hstep x y (edgeGapSetoid_glue hk hd hsum) (.inr hd) hsum,
    fun x hx => ?_, fun x hx => dif_neg fun ⟨y, hy, hk⟩ => hk (hx y.1 (circleSetoid_fst hy))⟩
  have h : hit x := ⟨x, Setoid.refl' _ _, hx⟩
  simp only [G, dif_pos h]
  exact eq_of_edgeGapSetoid hv hx h.choose_spec.2 h.choose_spec.1

end NormalSurfaces.Knottedness.PatternedComplex
