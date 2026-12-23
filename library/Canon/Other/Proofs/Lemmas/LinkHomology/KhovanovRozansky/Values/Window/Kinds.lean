import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KindPairMap
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.MatchingComposition
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.Rigidity

/-!
# The maps over the disc of two isotopy or Morse windows

During a part of the time of a window with at most one critical point a map over the disc is a
homotopy equivalence relative to the outside if nothing critical is passed, and a chain map that is
not null, of the degree of the critical point, if one is. In a pair of windows the degrees of the
points differ from the changes of the Euler characteristics below by one number common to both.
Such pairs compose, and over the whole time the two maps differ by a factor up to null maps where
the insides at the two ends have a generator of that degree.

## Main definitions

* `LinkHomology.KhovanovRozansky.IsKindMap`, `LinkHomology.KhovanovRozansky.IsKindPair`.

## Main results

* `IsKindMap.comp`, `IsKindPair.comp`, `IsKindPair.exists_smul_sub`;
* `IsKindPair.upToFactor_eq_of_isotopy`, `IsKindPair.upToFactor_eq_of_morse`.
-/

noncomputable section

open Set

namespace Canon.LinkHomology.KhovanovRozansky

open LinkCobordism

namespace DiagramMatching

variable {D D' D'' : LinkDiagram} {L : DiagramMatching D D'} {L' : DiagramMatching D' D''}
  {n : ℕ} {p p' : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}

/-- If a map after an equivalence is null, so is the map, where all of its outside is outside for
the equivalence too. -/
lemma IsNullHomotopic.of_comp_equivalence {q : ℤ} (e : L.marking' = L'.marking)
    (hσ : ∀ c c', c' ∈ L'.crossings c → L.crossings.symm c ≠ none)
    (hτ : ∀ m m', m' ∈ L'.marks m → (e.symm ▸ L.marks.symm) m ≠ none)
    (hα : ∀ j j', j' ∈ L'.arcs j → (e.symm ▸ L.arcs.symm) j ≠ none)
    (hg : L'.IsChainMap n p' q g) (hf : L.IsHomotopyEquivalence n p f)
    (h : (L.trans L' e).IsNullHomotopic n (p + p') q (g ∘ₗ LinkMarking.castChain e ∘ₗ f)) :
    L'.IsNullHomotopic n p' q g := by
  obtain ⟨-, f', hf', -, hff'⟩ := hf
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  let R : DiagramMatching D' D'' := ⟨L.marking', ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩
  let ψ : L.marking'.Chain →ₗ[ℚ] LinkMarking.Chain ν' := g
  let φ' : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := f'
  have hle : ∀ {α β γ : Type} (u : β ≃. γ) (v : α ≃. β), (∀ x y, y ∈ u x → v.symm x ≠ none) →
      u ≤ v.symm.trans (v.trans u) := by
    intro α β γ u v huv x y hxy
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (huv x y hxy)
    exact (PEquiv.mem_trans _ _ _ _).2 ⟨z, hz, (PEquiv.mem_trans _ _ _ _).2
      ⟨x, (PEquiv.mem_iff_mem _).1 hz, hxy⟩⟩
  have t₁ := h.comp (L := L.symm) (L' := L.trans R rfl) rfl hf'
  rw [show p + (p + p') = p' by rw [← add_assoc, (by decide : ∀ x : ZMod 2, x + x = 0), zero_add],
    zero_add] at t₁
  have t₂ := hg.comp_isNullHomotopic (L := L.symm.source) (L' := R) rfl hff'
  rw [zero_add, zero_add] at t₂
  have u₁ := t₁.restrict (L := L.symm.trans (L.trans R rfl) rfl) (hσ := hle σ L.crossings hσ)
    (hslot := R.slot_eq) (harc := R.arc_eq) (hle τ L.marks hτ) (hle α L.arcs hα)
  have u₂ := t₂.restrict (L := L.symm.source.trans R rfl)
    (hσ := (hle σ L.crossings hσ).trans (PEquiv.trans_assoc _ _ _).ge) (hslot := R.slot_eq)
    (harc := R.arc_eq) ((hle τ L.marks hτ).trans (PEquiv.trans_assoc _ _ _).ge)
    ((hle α L.arcs hα).trans (PEquiv.trans_assoc _ _ _).ge)
  have v₁ : R.IsNullHomotopic n p' q (ψ ∘ₗ f ∘ₗ φ') := u₁
  have v₂ : R.IsNullHomotopic n p' q (ψ ∘ₗ (f ∘ₗ φ' - LinearMap.id)) := u₂
  have heq : ψ ∘ₗ f ∘ₗ φ' - ψ ∘ₗ (f ∘ₗ φ' - LinearMap.id) = ψ := by
    rw [LinearMap.comp_sub, LinearMap.comp_id]
    module
  exact Eq.mp (congrArg (R.IsNullHomotopic n p' q) heq) (v₁.sub v₂)

end DiagramMatching

variable {L₀ L₁ : Link}

/-- A map over the disc between two times: an equivalence relative to the outside if no critical
point over the disc takes place between them, and a chain map that is not null, of degree
`(1 - n) d`, if one does. -/
def IsKindMap (T : LinkCobordism L₀ L₁) (n : ℕ) (d : ℤ) (c : ℝ × ℝ) (r u v : ℝ)
    {D D' : LinkDiagram} (L : DiagramMatching D D')
    (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain) : Prop :=
  ((∀ p ∈ T.columnPiece c r u v, ¬ T.IsCriticalPoint p) →
    L.IsHomotopyEquivalence n (resolutionParity D' - resolutionParity D) f) ∧
  ((∃ p ∈ T.columnPiece c r u v, T.IsCriticalPoint p) →
    L.IsChainMap n (resolutionParity D' - resolutionParity D) ((1 - n) * d) f ∧
    ¬ L.IsNullHomotopic n (resolutionParity D' - resolutionParity D) ((1 - n) * d) f)

/-- Maps for two surfaces of the kinds of their critical points over the disc, the degrees of
these falling short of the changes of the Euler characteristics below by the same number. -/
def IsKindPair (G G' : LinkCobordism L₀ L₁) (n : ℕ) (d d' : ℤ) (c : ℝ × ℝ) (r u v : ℝ)
    {D D' E E' : LinkDiagram} (L : DiagramMatching D D') (L' : DiagramMatching E E')
    (f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain)
    (f' : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain) : Prop :=
  IsKindMap G n d c r u v L f ∧ IsKindMap G' n d' c r u v L' f' ∧
    ∃ e e' k, G.HasLocalDegree d c r u v e ∧ G'.HasLocalDegree d' c r u v e' ∧
      (∀ χ, HasEulerChar (G.below u) χ → HasEulerChar (G.below v) (χ + (e + k))) ∧
      ∀ χ, HasEulerChar (G'.below u) χ → HasEulerChar (G'.below v) (χ + (e' + k))

variable {T G G' : LinkCobordism L₀ L₁} {n : ℕ} {d d' : ℤ} {c : ℝ × ℝ} {r a b u v w : ℝ}
  {D D' D'' E E' E'' : LinkDiagram} {L : DiagramMatching D D'} {L' : DiagramMatching D' D''}
  {M : DiagramMatching E E'} {M' : DiagramMatching E' E''}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}
  {f' : M.marking.Chain →ₗ[ℚ] M.marking'.Chain} {g' : M'.marking.Chain →ₗ[ℚ] M'.marking'.Chain}

/-- Such maps compose where at most one critical point is passed and none at the middle time. -/
theorem IsKindMap.comp (hf : IsKindMap T n d c r u v L f) (hg : IsKindMap T n d c r v w L' g)
    (e : L.marking' = L'.marking) (hout : L.SharesOutside L' e)
    (hone : ∀ p ∈ T.columnPiece c r a b, ∀ q ∈ T.columnPiece c r a b, T.IsCriticalPoint p →
      T.IsCriticalPoint q → p = q)
    (hmid : ∀ p ∈ T.columnPiece c r a b, T.IsCriticalPoint p → p.2 ≠ v)
    (hau : a ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwb : w ≤ b) :
    IsKindMap T n d c r u w (L.trans L' e) (g ∘ₗ LinkMarking.castChain e ∘ₗ f) := by
  have hleft : ∀ {p}, p ∈ T.columnPiece c r u v → p ∈ T.columnPiece c r u w := fun hp =>
    ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.trans hvw⟩
  have hright : ∀ {p}, p ∈ T.columnPiece c r v w → p ∈ T.columnPiece c r u w := fun hp =>
    ⟨hp.1, hp.2.1, huv.trans hp.2.2.1, hp.2.2.2⟩
  have hall : ∀ {p}, p ∈ T.columnPiece c r u w → p ∈ T.columnPiece c r a b := fun hp =>
    ⟨hp.1, hp.2.1, hau.trans hp.2.2.1, hp.2.2.2.trans hwb⟩
  have hpar : resolutionParity D'' - resolutionParity D = (resolutionParity D' - resolutionParity D)
      + (resolutionParity D'' - resolutionParity D') := by abel
  obtain ⟨h₁, h₂, h₃⟩ := hout
  refine ⟨fun hreg => ?_, fun ⟨p, hp, hpc⟩ => ?_⟩
  · rw [hpar]
    exact (hg.1 fun p hp => hreg p (hright hp)).comp e (hf.1 fun p hp => hreg p (hleft hp))
  rcases lt_or_gt_of_ne (hmid p (hall hp) hpc) with hlt | hgt
  · obtain ⟨hc, hn⟩ := hf.2 ⟨p, ⟨hp.1, hp.2.1, hp.2.2.1, hlt.le⟩, hpc⟩
    have he := hg.1 fun q hq hqc => by
      obtain rfl := hone q (hall (hright hq)) p (hall hp) hqc hpc
      exact hq.2.2.1.not_gt hlt
    have t := he.1.comp e hc
    rw [add_zero, ← hpar] at t
    refine ⟨t, fun h => hn ?_⟩
    rw [hpar] at h
    exact DiagramMatching.IsNullHomotopic.of_equivalence_comp e
      (fun x y hxy => (h₁ y).not.1 (by rw [(PEquiv.mem_iff_mem _).2 hxy]; simp))
      (fun x y hxy => (h₂ y).not.1 (by rw [(PEquiv.mem_iff_mem _).2 hxy]; simp))
      (fun x y hxy => (h₃ y).not.1 (by rw [(PEquiv.mem_iff_mem _).2 hxy]; simp)) he hc h
  · obtain ⟨hc, hn⟩ := hg.2 ⟨p, ⟨hp.1, hp.2.1, hgt.le, hp.2.2.2⟩, hpc⟩
    have he := hf.1 fun q hq hqc => by
      obtain rfl := hone q (hall (hleft hq)) p (hall hp) hqc hpc
      exact hq.2.2.2.not_gt hgt
    have t := hc.comp e he.1
    rw [zero_add, ← hpar] at t
    refine ⟨t, fun h => hn ?_⟩
    rw [hpar] at h
    obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
    obtain rfl : L.marking' = ν := e
    exact DiagramMatching.IsNullHomotopic.of_comp_equivalence rfl
      (fun x y hxy => (h₁ x).not.2 (by rw [hxy]; simp))
      (fun x y hxy => (h₂ x).not.2 (by show τ x ≠ none; rw [hxy]; simp))
      (fun x y hxy => (h₃ x).not.2 (by show α x ≠ none; rw [hxy]; simp)) hc he h

/-- Pairs of such maps compose. -/
theorem IsKindPair.comp (hf : IsKindPair G G' n d d' c r u v L M f f')
    (hg : IsKindPair G G' n d d' c r v w L' M' g g')
    (e : L.marking' = L'.marking) (hout : L.SharesOutside L' e)
    (e' : M.marking' = M'.marking) (hout' : M.SharesOutside M' e')
    (hone : ∀ p ∈ G.columnPiece c r a b, ∀ q ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      G.IsCriticalPoint q → p = q)
    (hone' : ∀ p ∈ G'.columnPiece c r a b, ∀ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      G'.IsCriticalPoint q → p = q)
    (hmid : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p → p.2 ≠ v)
    (hmid' : ∀ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p → p.2 ≠ v)
    (hau : a ≤ u) (huv : u ≤ v) (hvw : v ≤ w) (hwb : w ≤ b) :
    IsKindPair G G' n d d' c r u w (L.trans L' e) (M.trans M' e')
      (g ∘ₗ LinkMarking.castChain e ∘ₗ f) (g' ∘ₗ LinkMarking.castChain e' ∘ₗ f') := by
  obtain ⟨hf, hf', e₁, e₁', k₁, he₁, he₁', hχ₁, hχ₁'⟩ := hf
  obtain ⟨hg, hg', e₂, e₂', k₂, he₂, he₂', hχ₂, hχ₂'⟩ := hg
  refine ⟨hf.comp hg e hout hone hmid hau huv hvw hwb,
    hf'.comp hg' e' hout' hone' hmid' hau huv hvw hwb, e₁ + e₂, e₁' + e₂', k₁ + k₂,
    he₁.add he₂ hone hmid hau huv hvw hwb, he₁'.add he₂' hone' hmid' hau huv hvw hwb,
    fun χ hχ => ?_, fun χ hχ => ?_⟩
  · simpa [add_assoc, add_left_comm k₁] using hχ₂ _ (hχ₁ χ hχ)
  · simpa [add_assoc, add_left_comm k₁] using hχ₂' _ (hχ₁' χ hχ)

variable {f₂ : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {b' : ℕ}
  {T₀ T₁ : VirtualTangleDiagram b'} {ν : Marking T₀} {ν' : Marking T₁}
  [IsEmpty ν.MarklessCircle] [IsEmpty ν'.MarklessCircle]

/-- **A pair of windows has one map over the disc up to a factor**: over the whole time, on one
replacement, where the first inside has a generator to itself if nothing critical is passed and
the insides have one of the degree and the parity of the change if something is. -/
theorem IsKindPair.exists_smul_sub (h : IsKindPair G G' n d d' c r a b L L f f₂)
    (hp : IsWindowPair G G' c r a b) {χ : ℤ} (hχ : HasEulerChar (G.below a) χ)
    (I : InnerTangle L ν ν')
    (hsame : ∀ p ∈ G.columnPiece c r a b, G.IsCriticalPoint p →
      ∃ q ∈ G'.columnPiece c r a b, G'.IsCriticalPoint q)
    (hsame' : ∀ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p →
      ∃ q ∈ G.columnPiece c r a b, G.IsCriticalPoint q)
    (hgen : (∀ p ∈ G'.columnPiece c r a b, ¬ G'.IsCriticalPoint p) →
      HasGenerator n T₀ T₀ 0)
    (hgen' : (∃ p ∈ G'.columnPiece c r a b, G'.IsCriticalPoint p) →
      HasGenerator n T₀ T₁ d' ∧ resolutionParity D' - resolutionParity D =
        (d' : ZMod 2) + T₀.numCrossings + T₁.numCrossings) :
    ∃ s : ℚ, s ≠ 0 ∧ ∃ e, G'.HasLocalDegree d' c r a b e ∧
      L.IsNullHomotopic n (resolutionParity D' - resolutionParity D) ((1 - n) * e)
        (f₂ - s • f) := by
  obtain ⟨hf, hf', e, e', k, he, he', hG, hG'⟩ := h
  obtain rfl : e = e' := add_right_cancel (hp.eq_of_hasEulerChar_below hχ (hG χ hχ) hG')
  rcases he' with ⟨hreg, rfl⟩ | ⟨hcrit, rfl⟩
  · obtain ⟨s, hs, hn⟩ := I.exists_smul_sub_of_equivalences (hgen hreg)
      (hf.1 fun p hp hpc => by
        obtain ⟨q, hq, hqc⟩ := hsame p hp hpc
        exact hreg q hq hqc) (hf'.1 hreg)
    exact ⟨s, hs, 0, .inl ⟨hreg, rfl⟩, by rwa [mul_zero]⟩
  · obtain ⟨p, hp', hpc⟩ := id hcrit
    obtain ⟨q, hq, hqc⟩ := hsame' p hp' hpc
    obtain rfl : d = e := by
      rcases he with ⟨hno, -⟩ | ⟨-, h⟩
      exacts [absurd hqc (hno q hq), h.symm]
    obtain ⟨hgen, hpar⟩ := hgen' hcrit
    obtain ⟨hc, hn⟩ := hf.2 ⟨q, hq, hqc⟩
    obtain ⟨hc', hn'⟩ := hf'.2 hcrit
    obtain ⟨s, hs, hnull⟩ := I.exists_smul_sub_of_not_null hgen hpar rfl hc hn hc' hn'
    exact ⟨s, hs, d, .inr ⟨hcrit, rfl⟩, hnull⟩

/-- **A pair of isotopy windows has one class**: maps over the whole time induce the same, where
the first inside has a generator to itself. -/
theorem IsKindPair.upToFactor_eq_of_isotopy (h : IsKindPair G G' n d d' c r a b L L f f₂)
    (hp : IsWindowPair G G' c r a b) {χ : ℤ} (hχ : HasEulerChar (G.below a) χ)
    (I : InnerTangle L ν ν') (hw : G.IsIsotopyWindow c r a b) (hw' : G'.IsIsotopyWindow c r a b)
    (hgen : HasGenerator n T₀ T₀ 0) {φ φ' : GradedMap n D D'} (hφ : L.Induces n 0 f φ)
    (hφ' : L.Induces n 0 f₂ φ') : φ.upToFactor = φ'.upToFactor := by
  obtain ⟨s, hs, e, he, hnull⟩ := h.exists_smul_sub hp hχ I
    (fun p hp hpc => absurd hpc (hw.regular p hp)) (fun p hp hpc => absurd hpc (hw'.regular p hp))
    (fun _ => hgen) fun ⟨p, hp, hpc⟩ => absurd hpc (hw'.regular p hp)
  obtain rfl : e = 0 := by
    rcases he with ⟨-, he⟩ | ⟨⟨p, hp', hpc⟩, -⟩
    exacts [he, absurd hpc (hw'.regular p hp')]
  rw [mul_zero] at hnull
  exact hφ.upToFactor_eq hφ' (h.1.1 hw.regular).1 (h.2.1.1 hw'.regular).1 (add_sub_cancel _ _)
    hs hnull

/-- **A pair of Morse windows has one class**: maps over the whole time induce the same, where
the insides have a generator of the degree and the parity of the critical point. -/
theorem IsKindPair.upToFactor_eq_of_morse (h : IsKindPair G G' n d d' c r a b L L f f₂)
    (hp : IsWindowPair G G' c r a b) {χ : ℤ} (hχ : HasEulerChar (G.below a) χ)
    (I : InnerTangle L ν ν') (hw : G.IsMorseWindow c r a b) (hw' : G'.IsMorseWindow c r a b)
    (hgen : HasGenerator n T₀ T₁ d') (hpar : resolutionParity D' - resolutionParity D =
      (d' : ZMod 2) + T₀.numCrossings + T₁.numCrossings) {φ φ' : GradedMap n D D'}
    (hφ : L.Induces n ((1 - n) * d) f φ) (hφ' : L.Induces n ((1 - n) * d') f₂ φ') :
    φ.upToFactor = φ'.upToFactor := by
  obtain ⟨p, hp₀, hpnd, -⟩ := hw.exists_critical
  obtain ⟨q, hq₀, hqnd, -⟩ := hw'.exists_critical
  obtain ⟨s, hs, e, he, hnull⟩ := h.exists_smul_sub hp hχ I (fun _ _ _ => ⟨q, hq₀, hqnd.1⟩)
    (fun _ _ _ => ⟨p, hp₀, hpnd.1⟩) (fun hno => absurd hqnd.1 (hno q hq₀))
    fun _ => ⟨hgen, hpar⟩
  obtain rfl : e = d' := by
    rcases he with ⟨hno, -⟩ | ⟨-, he⟩
    exacts [absurd hqnd.1 (hno q hq₀), he]
  obtain ⟨hf, hf', e₁, e₂, k, hd, hd', hG, hG'⟩ := h
  have hdd : e₁ = e₂ :=
    add_right_cancel (hp.eq_of_hasEulerChar_below hχ (hG χ hχ) hG')
  rcases hd with ⟨hno, -⟩ | ⟨-, rfl⟩
  · exact absurd hpnd.1 (hno p hp₀)
  rcases hd' with ⟨hno, -⟩ | ⟨-, h₂⟩
  · exact absurd hqnd.1 (hno q hq₀)
  rw [h₂] at hdd
  subst hdd
  exact hφ.upToFactor_eq hφ' (hf.2 ⟨p, hp₀, hpnd.1⟩).1 (hf'.2 ⟨q, hq₀, hqnd.1⟩).1
    (add_sub_cancel _ _) hs hnull

end Canon.LinkHomology.KhovanovRozansky

end
