import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.AgreeingMotions
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.PlacedCuts
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionComp

/-!
# Cuts over a disc where two surfaces agree

Let two cobordisms agree over a closed disc and have columns over one smaller disc inside it, and
let the fillings of the larger disc at the two times be the same for both. Cuts of these fillings
into the smaller disc and crossings, carried by motions that keep the larger disc, then give the
same map over the larger disc up to one sign for the same map over the smaller one.

## Main results

* `LinkCobordism.AgreeOn.exists_map_slot_eq`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.AgreeOn

open CategoryTheory BarNatan Link

variable {L₀ L₁ K₀ K₁ L L₂ L' L₂' : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism K₀ K₁}
  {c c' c₀ c₀' : ℝ × ℝ} {r r' ρ ρ' s t : ℝ}
  {n n' d d' : ℕ} {e e₂ : Fin n → PictureEnd} {e' e₂' : Fin n' → PictureEnd}
  {F : L.HoleFilling (.disc c r) e} {F₂ : L₂.HoleFilling (.disc c r) e₂}
  {F' : L'.HoleFilling (.disc c r) e'} {F₂' : L₂'.HoleFilling (.disc c r) e₂'}
  {k : Fin d → ℕ} {k' : Fin d' → ℕ} {A : ArcCode k n} {A' : ArcCode k' n'}
  {H H₂ : Fin d → PictureHole} {H' H₂' : Fin d' → PictureHole}
  {list list₂ : ∀ i, Fin (k i) → PictureEnd} {list' list₂' : ∀ i, Fin (k' i) → PictureEnd}
  {part : ∀ i, L.HoleFilling (H i) (list i)} {part₂ : ∀ i, L₂.HoleFilling (H₂ i) (list₂ i)}
  {part' : ∀ i, L'.HoleFilling (H' i) (list' i)} {part₂' : ∀ i, L₂'.HoleFilling (H₂' i) (list₂' i)}
  {C : L.HoleCut F A H list part} {C₂ : L₂.HoleCut F₂ A H₂ list₂ part₂}
  {C' : L'.HoleCut F' A' H' list' part'} {C₂' : L₂'.HoleCut F₂' A' H₂' list₂' part₂'}

/-- **A map over a smaller disc gives one map over the larger one** for both surfaces, up to
sign. -/
theorem exists_map_slot_eq (h : AgreeOn T T' (roundDisc c r) (Icc s t)) (hst : s ≤ t)
    (hin : roundDisc c' r' ⊆ openRoundDisc c r) {D : LinkDiagram} (V : D.Drawing L')
    (hL : T.IsSliceAt s L) (hL₂ : T.IsSliceAt t L₂) (hL' : T'.IsSliceAt s L')
    (hL₂' : T'.IsSliceAt t L₂') (M : T.ColumnMotion c' r' c₀ ρ s t)
    (M' : T'.ColumnMotion c' r' c₀' ρ' s t)
    (hkeep : ∀ u x, (M.planeFlow u x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r)
    (hkeep' : ∀ u x, (M'.planeFlow u x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r)
    (hF : F.Same F') (hF₂ : F₂.Same F₂') (he : HEq e e') (he₂ : HEq e₂ e₂')
    (hC : ∀ a, C₂.circle a = M.spaceMap '' C.circle a)
    (hC' : ∀ a, C₂'.circle a = M'.spaceMap '' C'.circle a)
    (hH₂ : ∀ i, H₂ i = (H i).map M.planeMap) (hH₂' : ∀ i, H₂' i = (H' i).map M'.planeMap)
    {i₀ : Fin d} {i₀' : Fin d'} (hdisc : H i₀ = .disc c' r') (hdisc' : H' i₀' = .disc c' r')
    (hcross : ∀ i, i ≠ i₀ → ∃ P, H i = .crossing P)
    (hcross' : ∀ i, i ≠ i₀' → ∃ P, H' i = .crossing P)
    (hlist : HEq (list i₀) (list' i₀')) (hlist₂ : HEq (list₂ i₀) (list₂' i₀'))
    (hpart : (part i₀).Same (part' i₀')) (hpart₂ : (part₂ i₀).Same (part₂' i₀'))
    {g : (part i₀).code.bracket ℤ (part i₀).isPlanar ⟶
      (part₂ i₀).code.bracket ℤ (part₂ i₀).isPlanar}
    {g' : (part' i₀').code.bracket ℤ (part' i₀').isPlanar ⟶
      (part₂' i₀').code.bracket ℤ (part₂' i₀').isPlanar} (hg : HEq g g') :
    ∃ f' : F'.code.bracket ℤ F'.isPlanar ⟶ F₂'.code.bracket ℤ F₂'.isPlanar,
      HEq (C.cut.map C₂.cut F.isPlanar F₂.isPlanar
        (slotFamily (hT := fun i => (part i).isPlanar) (hT' := fun i => (part₂ i).isPlanar)
          i₀ g)) f' ∧
      (C'.cut.map C₂'.cut F'.isPlanar F₂'.isPlanar
          (slotFamily (hT := fun i => (part' i).isPlanar) (hT' := fun i => (part₂' i).isPlanar)
            i₀' g') = f' ∨
        C'.cut.map C₂'.cut F'.isPlanar F₂'.isPlanar
          (slotFamily (hT := fun i => (part' i).isPlanar) (hT' := fun i => (part₂' i).isPlanar)
            i₀' g') = -f') := by
  obtain rfl := hF.1
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq he₂
  have hag := h.agreesOn hL hL' (left_mem_Icc.2 hst)
  have hag₂ := h.agreesOn hL₂ hL₂' (right_mem_Icc.2 hst)
  have hΩ : (PictureHole.disc c r).carrier ⊆ roundDisc c r := Subset.rfl
  obtain rfl : F.ofAgreesOn hag hΩ = F' :=
    eq_of_heq (((F.same_ofAgreesOn hag hΩ).symm.trans hF).heq rfl HEq.rfl)
  obtain rfl : F₂.ofAgreesOn hag₂ hΩ = F₂' :=
    eq_of_heq (((F₂.same_ofAgreesOn hag₂ hΩ).symm.trans hF₂).heq rfl HEq.rfl)
  have hne : ∀ i, H i ≠ .disc c r := fun i hi => by
    rcases eq_or_ne i i₀ with rfl | hii
    · obtain ⟨h₁, h₂⟩ := PictureHole.disc.inj (hdisc.symm.trans hi)
      have hmem := hin (show ((c.1 + r, c.2) : ℝ × ℝ) ∈ roundDisc c' r' by
        show (c.1 + r - c'.1) ^ 2 + (c.2 - c'.2) ^ 2 ≤ r' ^ 2
        rw [h₁, h₂]
        ring_nf
        exact le_rfl)
      simp [openRoundDisc] at hmem
    · obtain ⟨P, hP⟩ := hcross i hii
      exact absurd (hP.symm.trans hi) (by simp)
  have hne₂ : ∀ i, H₂ i ≠ .disc c r := fun i hi => by
    rw [hH₂] at hi
    cases hHi : H i with
    | disc a b =>
      rw [hHi] at hi
      exact hne i (hHi.trans hi)
    | crossing P => rw [hHi] at hi; simp [PictureHole.map] at hi
  let Ct := C.ofAgreesOn hne hag Subset.rfl
  let Ct₂ := C₂.ofAgreesOn hne₂ hag₂ Subset.rfl
  have hne' : ∀ i, H' i ≠ .disc c r := fun i hi => by
    rcases eq_or_ne i i₀' with rfl | hii
    · exact hne i₀ (hdisc.trans (hdisc'.symm.trans hi))
    · obtain ⟨P, hP⟩ := hcross' i hii
      exact absurd (hP.symm.trans hi) (by simp)
  have hne₂' : ∀ i, H₂' i ≠ .disc c r := fun i hi => by
    rw [hH₂'] at hi
    cases hHi : H' i with
    | disc a b =>
      rw [hHi] at hi
      exact hne' i (hHi.trans hi)
    | crossing P => rw [hHi] at hi; simp [PictureHole.map] at hi
  have hone : ∀ {d : ℕ} {H : Fin d → PictureHole} {i₀ : Fin d}, H i₀ = .disc c' r' →
      (∀ i, i ≠ i₀ → ∃ P, H i = .crossing P) → ∀ i a b, H i = .disc a b →
        i = i₀ ∧ a = c' ∧ b = r' := fun {d H i₀} hd hc i a b hi => by
    rcases eq_or_ne i i₀ with rfl | hii
    · exact ⟨rfl, PictureHole.disc.inj (hi.symm.trans hd)⟩
    · obtain ⟨P, hP⟩ := hc i hii
      exact absurd (hP.symm.trans hi) (by simp)
  obtain ⟨π, hπ⟩ := (C'.isPiece hne').exists_holeEquiv (Ct.isPiece hne)
    (fun i a b hi => by
      obtain ⟨-, rfl, rfl⟩ := hone hdisc' hcross' i a b hi
      exact ⟨i₀, hdisc⟩)
    fun i a b hi => by
      obtain ⟨-, rfl, rfl⟩ := hone hdisc hcross i a b hi
      exact ⟨i₀', hdisc'⟩
  obtain rfl : π i₀ = i₀' := (hone hdisc' hcross' _ c' r' ((hπ i₀).trans hdisc)).1
  have hlow : ∀ {P : ℝ × ℝ} {i}, i ≠ i₀ → H i = .crossing P →
      P ∈ roundDisc c r ∧ P ∉ openRoundDisc c' r' := fun {P i} hi hP => by
    refine ⟨C.carrier_subset hne i (by rw [hP]; rfl), fun hs => ?_⟩
    have hd := (C.isPiece hne).proper.disjoint hi
    exact Set.disjoint_left.1 hd (show P ∈ (H i).carrier by rw [hP]; rfl)
      (show P ∈ (H i₀).carrier by rw [hdisc]; exact le_of_lt (α := ℝ) hs)
  obtain ⟨g₁, hg₁, key⟩ := HoleCut.map_slot_congr (C := C') (C' := C₂') Ct Ct₂ hne' hne₂' π i₀
    (fun i => (hπ i).symm)
    (fun i => by
      rw [hH₂, hH₂', hπ]
      rcases eq_or_ne i i₀ with rfl | hi
      · rw [hdisc]; rfl
      · obtain ⟨P, hP⟩ := hcross i hi
        have hlist : L.IsSlotList P (list i) := by
          have := (C.isPiece hne).isHoleList i
          simp only [PictureRegion.hole_mk, hP] at this
          exact this
        rw [hP]
        exact congrArg PictureHole.crossing
          (h.symm.planeMap_eq_of_isSlotList hst hL' M' M hkeep V
            (hag.isSlotList hlist (hlow hi hP).1) (hlow hi hP).1 (hlow hi hP).2).symm)
    (fun i hi => by
      obtain ⟨P, hP⟩ := hcross i hi
      exact ⟨P, _, hP, (hH₂ i).trans (congrArg (PictureHole.map M.planeMap) hP)⟩)
    hpart.1 hlist hlist₂
    ((((part i₀).same_ofAgreesOn hag _).symm.trans hpart).heq (hπ i₀).symm hlist)
    ((((part₂ i₀).same_ofAgreesOn hag₂ _).symm.trans hpart₂).heq (by
      rw [hH₂, hH₂', hπ, hdisc]
      rfl) hlist₂)
    (fun a a₁ he => by
      rw [hC', show Ct₂.circle a₁ = C₂.circle a₁ from rfl, hC, show C.circle a₁ = Ct.circle a₁
        from rfl, ← he]
      obtain ⟨m, hm, hin'⟩ := ((Set.ext_iff.1 (C'.isPiece hne').range_circle _).1 ⟨a, rfl⟩)
      rw [hm]
      refine h.symm.spaceMap_image_range hst hL' M' M hkeep hL hkeep'
        (isOpen_openRoundDisc c r) (fun P hP => le_of_lt (α := ℝ) hP) fun u => ?_
      have hu := mem_interior_iff.1 (hin' u)
      exact ⟨hu.1, fun hs => hu.2 (π i₀) (show L'.shadow m u ∈ (H' (π i₀)).carrier by
        rw [hdisc']; exact le_of_lt (α := ℝ) hs)⟩)
    g'
  obtain rfl : g₁ = g := eq_of_heq (hg₁.trans hg.symm)
  exact ⟨_, HEq.rfl, key⟩

end Canon.LinkCobordism.AgreeOn

end
