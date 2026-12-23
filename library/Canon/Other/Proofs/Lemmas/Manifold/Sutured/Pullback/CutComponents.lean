import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CutCopies

/-!
# The components of a cut above the height

Above the small height each point of the edge of a fine cut lies over one point of the sheet, and
over each point of the sheet there is one point of each sign of the cut suture function. So a
component there is a copy of a component of the sheet above the height.

## Main definitions

* `Canon.Sutured.CutCollar.IsOver`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsFine.exists_homeomorph_component`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- A homeomorphism of two sets maps the components of one onto those of the other. -/
theorem exists_homeomorph_connectedComponentIn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} {B : Set Y} (E : A ≃ₜ B) {x : X} (hx : x ∈ A) :
    ∃ e : connectedComponentIn A x ≃ₜ connectedComponentIn B (E ⟨x, hx⟩).1,
      ∀ w, ∃ h : w.1 ∈ A, (e w).1 = (E ⟨w.1, h⟩).1 := by
  have hsub := connectedComponentIn_subset A x
  have himg : (fun w : A => (E w).1) '' connectedComponent ⟨x, hx⟩ =
      connectedComponentIn B (E ⟨x, hx⟩).1 := by
    rw [connectedComponentIn_eq_image (E ⟨x, hx⟩).2]
    show _ = Subtype.val '' connectedComponent (E ⟨x, hx⟩)
    have h := E.image_connectedComponentIn (s := univ) (x := ⟨x, hx⟩) (mem_univ _)
    rw [image_univ, E.surjective.range_eq, connectedComponentIn_univ,
        connectedComponentIn_univ] at h
    rw [← h, ← image_comp]
    rfl
  let g : connectedComponentIn A x ≃ₜ connectedComponent (⟨x, hx⟩ : A) :=
    (Homeomorph.setCongr (connectedComponentIn_eq_image hx)).trans
      (IsEmbedding.subtypeVal.homeomorphImage _).symm
  refine ⟨g.trans (((IsEmbedding.subtypeVal.comp E.isEmbedding).homeomorphImage _).trans
    (Homeomorph.setCongr himg)), fun w => ⟨hsub w.2, ?_⟩⟩
  show (E (g w).1).1 = _
  have hv : ((g w).1 : X) = w.1 := by
    have h := (IsEmbedding.subtypeVal (p := (· ∈ A))).homeomorphImage
      (connectedComponent (⟨x, hx⟩ : A)) |>.apply_symm_apply
        (Homeomorph.setCongr (connectedComponentIn_eq_image hx) w)
    exact congrArg Subtype.val h
  exact congrArg (fun a => (E a).1) (Subtype.ext hv)

namespace Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ}

/-- The point `z` lies on the line of the band of the sheet over the point `y`. -/
def IsOver (C : CutCollar P φ) (y z : N) : Prop :=
  ∃ (l : {l // l ∈ P.sheet φ ∧ 0 < P.height l}) (s : Ioo (-1 : ℝ) 1),
    l.1 = y ∧ C.sheetBand (l, s) = z

theorem IsOver.eq {y y' z : N} (h : C.IsOver y z) (h' : C.IsOver y' z) : y = y' := by
  obtain ⟨l, s, rfl, hz⟩ := h
  obtain ⟨l', s', rfl, hz'⟩ := h'
  exact congrArg (fun p => (p.1 : N)) (C.isOpenEmbedding_sheetBand.injective (hz.trans hz'.symm))

namespace Bounds.IsFine

variable [T2Space N] {B : C.Bounds} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

omit [T2Space N] in
/-- Above the height the cut suture function vanishes nowhere. -/
theorem cutSign_ne_zero (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.cutAbove φ c ε) :
    P.cutSign φ z ≠ 0 := fun h0 => by
  have h := hB.cutSign_mul_im_neg hφ hz.1 (by linarith [hz.2, hB.height_pos])
  rw [h0, zero_mul] at h
  exact lt_irrefl _ h

/-- Above the height the part of either sign of the cut suture function is a copy of the sheet. -/
theorem exists_copy_sign (hφ : P.IsSheet φ) {a : ℝ} (ha : a ≠ 0) :
    ∃ E : {z // z ∈ P.cutAbove φ c ε ∧ 0 < a * P.cutSign φ z} ≃ₜ P.sheetAbove φ c,
      (∀ z, C.IsOver (E z).1 z.1) ∧ ∀ z, P.height (E z).1 = c ↔ P.height z.1 = c := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · obtain ⟨E, hE, ht⟩ := hB.exists_copy_neg hφ
    have hs : {z | z ∈ P.cutAbove φ c ε ∧ 0 < a * P.cutSign φ z} =
        {z | z ∈ P.cutAbove φ c ε ∧ P.cutSign φ z < 0} := Set.ext fun z =>
      and_congr_right fun _ => ⟨fun h => neg_of_mul_pos_right h ha.le,
        fun h => mul_pos_of_neg_of_neg ha h⟩
    refine ⟨(Homeomorph.setCongr hs).trans E, fun z => ?_, fun z => ht _⟩
    obtain ⟨l, s, hl, -, hz⟩ := hE (Homeomorph.setCongr hs z)
    exact ⟨l, s, hl, hz⟩
  · obtain ⟨E, hE, ht⟩ := hB.exists_copy_pos hφ
    have hs : {z | z ∈ P.cutAbove φ c ε ∧ 0 < a * P.cutSign φ z} =
        {z | z ∈ P.cutAbove φ c ε ∧ 0 < P.cutSign φ z} := Set.ext fun z =>
      and_congr_right fun _ => mul_pos_iff_of_pos_left ha
    refine ⟨(Homeomorph.setCongr hs).trans E, fun z => ?_, fun z => ht _⟩
    obtain ⟨l, s, hl, -, hz⟩ := hE (Homeomorph.setCongr hs z)
    exact ⟨l, s, hl, hz⟩

/-- Each point of the cut above the height lies over the sheet there. -/
theorem exists_over (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.cutAbove φ c ε) :
    ∃ y ∈ P.sheetAbove φ c, C.IsOver y z := by
  have ha := hB.cutSign_ne_zero hφ hz
  obtain ⟨E, hE, -⟩ := hB.exists_copy_sign hφ ha
  exact ⟨_, (E ⟨z, hz, mul_self_pos.2 ha⟩).2, hE _⟩

/-- Over each point of the sheet above the height there is a point of the cut of either sign. -/
theorem exists_point_over (hφ : P.IsSheet φ) {y : N} (hy : y ∈ P.sheetAbove φ c) {a : ℝ}
    (ha : a ≠ 0) : ∃ z ∈ P.cutAbove φ c ε, C.IsOver y z ∧ 0 < a * P.cutSign φ z := by
  obtain ⟨E, hE, -⟩ := hB.exists_copy_sign hφ ha
  have h := hE (E.symm ⟨y, hy⟩)
  rw [E.apply_symm_apply] at h
  exact ⟨_, (E.symm ⟨y, hy⟩).2.1, h, (E.symm ⟨y, hy⟩).2.2⟩

/-- Over a point of the sheet there is only one point of each sign. -/
theorem over_unique (hφ : P.IsSheet φ) {y z z' : N} (hz : z ∈ P.cutAbove φ c ε)
    (hz' : z' ∈ P.cutAbove φ c ε) (h : C.IsOver y z) (h' : C.IsOver y z')
    (hs : 0 < P.cutSign φ z * P.cutSign φ z') : z = z' := by
  have ha := hB.cutSign_ne_zero hφ hz
  obtain ⟨E, hE, -⟩ := hB.exists_copy_sign hφ ha
  exact congrArg Subtype.val (E.injective (a₁ := ⟨z, hz, mul_self_pos.2 ha⟩) (a₂ := ⟨z', hz', hs⟩)
    (Subtype.ext (((hE _).eq h).trans ((hE _).eq h').symm)))

/-- A component of the cut above the height is a copy, of one sign, of a component of the sheet
there. -/
theorem exists_homeomorph_component (hφ : P.IsSheet φ) {y z : N} (hz : z ∈ P.cutAbove φ c ε)
    (hyz : C.IsOver y z) :
    ∃ e : connectedComponentIn (P.cutAbove φ c ε) z ≃ₜ connectedComponentIn (P.sheetAbove φ c) y,
      ∀ w, C.IsOver (e w).1 w.1 ∧ (P.height (e w).1 = c ↔ P.height w.1 = c) ∧
        0 < P.cutSign φ z * P.cutSign φ w.1 := by
  set a := P.cutSign φ z
  have ha : a ≠ 0 := hB.cutSign_ne_zero hφ hz
  obtain ⟨E, hE, ht⟩ := hB.exists_copy_sign hφ ha
  set A : Set N := {w | w ∈ P.cutAbove φ c ε ∧ 0 < a * P.cutSign φ w}
  have hzA : z ∈ A := ⟨hz, mul_self_pos.2 ha⟩
  have hcomp : connectedComponentIn (P.cutAbove φ c ε) z = connectedComponentIn A z := by
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz) fun w hw => ?_)
      (connectedComponentIn_mono _ fun w hw => hw.1)
    refine ⟨connectedComponentIn_subset _ _ hw, ?_⟩
    by_contra hle
    have hf : Continuous fun v => a * P.cutSign φ v :=
      continuous_const.mul (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
    obtain ⟨v, hv, hv0⟩ := isPreconnected_connectedComponentIn.intermediate_value hw
      (mem_connectedComponentIn hz) hf.continuousOn
      (show (0 : ℝ) ∈ Icc (a * P.cutSign φ w) (a * P.cutSign φ z) from
        ⟨not_lt.1 hle, mul_self_nonneg a⟩)
    exact hB.cutSign_ne_zero hφ (connectedComponentIn_subset _ _ hv)
      ((mul_eq_zero.1 hv0).resolve_left ha)
  obtain ⟨e, he⟩ := exists_homeomorph_connectedComponentIn E hzA
  have hy : (E ⟨z, hzA⟩).1 = y := (hE _).eq hyz
  refine ⟨(Homeomorph.setCongr hcomp).trans (e.trans (Homeomorph.setCongr (by rw [hy]))),
    fun w => ?_⟩
  obtain ⟨hw, hew⟩ := he (Homeomorph.setCongr hcomp w)
  show C.IsOver (e (Homeomorph.setCongr hcomp w)).1 w.1 ∧ _
  exact ⟨hew ▸ hE ⟨_, hw⟩, hew ▸ ht ⟨_, hw⟩, hw.2⟩

/-- Points of one sign over one component of the sheet lie in one component of the cut. -/
theorem mem_component_of_over (hφ : P.IsSheet φ) {v v' w w' : N} (hw : w ∈ P.cutAbove φ c ε)
    (hw' : w' ∈ P.cutAbove φ c ε) (hvw : C.IsOver v w) (hvw' : C.IsOver v' w')
    (hv : v' ∈ connectedComponentIn (P.sheetAbove φ c) v)
    (hs : 0 < P.cutSign φ w * P.cutSign φ w') :
    w' ∈ connectedComponentIn (P.cutAbove φ c ε) w := by
  obtain ⟨e, he⟩ := hB.exists_homeomorph_component hφ hw hvw
  have h := he (e.symm ⟨v', hv⟩)
  rw [e.apply_symm_apply] at h
  have hu := connectedComponentIn_subset _ _ (e.symm ⟨v', hv⟩).2
  suffices w' = (e.symm ⟨v', hv⟩).1 from this ▸ (e.symm ⟨v', hv⟩).2
  refine hB.over_unique hφ hw' hu hvw' h.1 (pos_of_mul_pos_right ?_
    (mul_self_nonneg (P.cutSign φ w)))
  calc (0 : ℝ) < (P.cutSign φ w * P.cutSign φ w') *
      (P.cutSign φ w * P.cutSign φ (e.symm ⟨v', hv⟩).1) := mul_pos hs h.2.2
    _ = _ := by ring

/-- The bases of two points of a component of the cut lie in one component of the sheet. -/
theorem mem_component_of_mem (hφ : P.IsSheet φ) {v v' w w' : N} (hw : w ∈ P.cutAbove φ c ε)
    (hvw : C.IsOver v w) (hvw' : C.IsOver v' w')
    (h : w' ∈ connectedComponentIn (P.cutAbove φ c ε) w) :
    v' ∈ connectedComponentIn (P.sheetAbove φ c) v ∧ 0 < P.cutSign φ w * P.cutSign φ w' := by
  obtain ⟨e, he⟩ := hB.exists_homeomorph_component hφ hw hvw
  exact ⟨(he ⟨w', h⟩).1.eq hvw' ▸ (e ⟨w', h⟩).2, (he ⟨w', h⟩).2.2⟩

end Bounds.IsFine

end Sutured.CutCollar

end Canon

end
