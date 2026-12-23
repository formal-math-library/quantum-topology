/-
The ends of a continuous family of framed flow categories are homotopy equivalent.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Deformation
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Ends

/-!
# The ends of a continuous family are homotopy equivalent

The realisations of the two ends of a continuous family of framed flow categories are contained in
the space that is glued from the cells of all members.  This space can be deformed into either of
them.  So the two realisations are homotopy equivalent as pointed spaces, without any suspension.

## Main results

* `StatementNotions.KhovanovFlow.IsContinuousFamily.nonempty_basedHomotopyEquiv`: the equivalence.
-/

universe v u

open CategoryTheory Set Topology ContinuousMap
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

/-- The product of the unit interval with a space can be deformed into the start of the interval and
a cofibred subset. -/
theorem exists_deformation {Y : Type*} [TopologicalSpace Y] {B : Set Y} (hB : Cofibred B) :
    ∃ H : C(I × (I × Y), I × Y), (∀ z, H (0, z) = z) ∧
      (∀ z, (H (1, z)).1 = 0 ∨ (H (1, z)).2 ∈ B) ∧
        ∀ τ z, (z.1 = 0 ∨ z.2 ∈ B) → H (τ, z) = z := by
  obtain ⟨ρ, h, h0, hb⟩ := hB.exists_retraction
  refine ⟨⟨fun z => (projIcc 0 1 zero_le_one ((1 - (z.1 : ℝ)) * z.2.1 + z.1 * (ρ (z.2.2, z.2.1)).2),
    (ρ (z.2.2, z.1 * z.2.1)).1), (continuous_projIcc.comp (by fun_prop)).prodMk (by fun_prop)⟩,
    fun z => ?_, fun z => ?_, fun τ z hz => ?_⟩
  · refine Prod.ext ?_ ?_
    · change projIcc 0 1 zero_le_one ((1 - ((0 : I) : ℝ)) * (z.1 : ℝ) + ((0 : I) : ℝ) * _) = z.1
      rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, projIcc_val]
    · change (ρ (z.2, 0 * z.1)).1 = z.2
      rw [zero_mul, h0]
  · have h1 : projIcc 0 1 zero_le_one ((1 - ((1 : I) : ℝ)) * (z.1 : ℝ) +
        ((1 : I) : ℝ) * (ρ (z.2, z.1)).2) = (ρ (z.2, z.1)).2 := by
      rw [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, projIcc_val]
    refine (h (z.2, z.1)).imp h1.trans fun h => ?_
    change (ρ (z.2, 1 * z.1)).1 ∈ B
    rwa [one_mul]
  · obtain ⟨t, y⟩ := z
    have h1 : ρ (y, t) = (y, t) := by
      obtain rfl | hz := hz
      exacts [h0 y, hb y hz t]
    have h2 : (ρ (y, τ * t)).1 = y := by
      obtain rfl | hz := hz
      · rw [mul_zero, h0]
      · rw [hb y hz]
    refine Prod.ext ?_ h2
    change projIcc 0 1 zero_le_one ((1 - (τ : ℝ)) * (t : ℝ) + τ * (ρ (y, t)).2) = t
    rw [h1]
    change projIcc 0 1 zero_le_one ((1 - (τ : ℝ)) * (t : ℝ) + τ * t) = t
    rw [← add_mul, sub_add_cancel, one_mul, projIcc_val]

variable {C : Type u} [Category.{v} C] [∀ x y : C, TopologicalSpace (x ⟶ y)] {g : C → ℕ} {N : ℕ}
  {d : Fin N → ℕ} {J : I → FlowFraming C g d} {T : ∀ t, (J t).Thickening}

namespace IsContinuousFamily

/-- The space of a continuous family is built from the cells of the family. -/
theorem isCellular_familySpace (hT : IsContinuousFamily T) : IsCellular g (familyBoundary T)
    (familySpace T).pt fun x a => (Quot.mk _ (.inr ⟨x, a⟩) : (familySpace T).right) := by
  have := (J 0).compactSpace
  exact hT.isGluing.isCellular

/-- A point of the space of the family that comes from a point of a cell outside the boundary comes
from one member if and only if this point does. -/
theorem exists_memberMap_eq_iff (hT : IsContinuousFamily T) (t : I) {x : C} {a : FamilyCell T x}
    (ha : a ∉ familyBoundary T x) :
    (∃ p, (memberMap T t).right p = Quot.mk _ (.inr ⟨x, a⟩)) ↔ a.1.1 = t := by
  have hX := hT.isCellular_familySpace
  constructor
  · rintro ⟨p, hp⟩
    by_cases hp' : p = (T t).realization.pt
    · exact absurd (hp.symm.trans (hp' ▸ rfl)) (hX.ne_pt x a ha)
    · obtain ⟨y, b, hb, rfl⟩ := (isCellular_realization (T t)).exists_eq p hp'
      have h := hX.sigma_eq y x (memberCell T t y b) hb a ha hp
      cases h
      rfl
  · obtain ⟨⟨t', a⟩, ha'⟩ := a
    rintro rfl
    exact ⟨(T t').point x ⟨a, ha'⟩, rfl⟩

/-- The inclusion of one member is injective. -/
theorem injective_memberMap (hT : IsContinuousFamily T) (t : I) :
    Function.Injective (memberMap T t).right := by
  have hX := hT.isCellular_familySpace
  have h := isCellular_realization (T t)
  intro p p' hpp
  by_cases hp : p = (T t).realization.pt
  · by_cases hp' : p' = (T t).realization.pt
    · rw [hp, hp']
    · obtain ⟨y, b, hb, rfl⟩ := h.exists_eq p' hp'
      exact absurd (hpp.symm.trans (hp ▸ rfl)) (hX.ne_pt y (memberCell T t y b) hb)
  · obtain ⟨x, a, ha, rfl⟩ := h.exists_eq p hp
    by_cases hp' : p' = (T t).realization.pt
    · exact absurd (hpp.trans (hp' ▸ rfl)) (hX.ne_pt x (memberCell T t x a) ha)
    · obtain ⟨y, b, hb, rfl⟩ := h.exists_eq p' hp'
      have h1 := hX.sigma_eq x y (memberCell T t x a) ha (memberCell T t y b) hb hpp
      obtain rfl : x = y := congrArg Sigma.fst h1
      rw [show a = b from Subtype.ext (congrArg (fun z : FamilyCell T x => z.1.2)
        (eq_of_heq (Sigma.mk.inj h1).2))]

/-- A cell of the family can be deformed into its boundary and the cell of one end. -/
theorem exists_deformation (hT : IsContinuousFamily T) (e : I ≃ₜ I) (x : C) :
    ∃ H : C(I × FamilyCell T x, FamilyCell T x), (∀ a, H (0, a) = a) ∧
      (∀ a, H (1, a) ∈ familyBoundary T x ∨ (H (1, a)).1.1 = e 0) ∧
        ∀ τ a, (a ∈ familyBoundary T x ∨ a.1.1 = e 0) → H (τ, a) = a := by
  set h := (e.prodCongr (.refl _)).trans (hT.homeomorph x) with hh
  have hbd : ∀ z, h z ∈ familyBoundary T x ↔ z.2 ∈ {s | ∃ κ, s κ = 0 ∨ s κ = 1} := fun z => by
    refine (not_congr (boxPoint_mem_interior_iff (T (e z.1)).bound_pos (T (e z.1)).radius_pos (g x)
      z.2)).trans ?_
    simp only [not_forall, not_and_or, not_not, mem_ofPred_eq]
  have hend : ∀ z, (h z).1.1 = e 0 ↔ z.1 = 0 := fun z => e.injective.eq_iff
  obtain ⟨H, h0, h1, hH⟩ := KhovanovFlow.exists_deformation
    (cofibred_cubeBoundary_of_finite (BoxCoordinate d (g x)))
  refine ⟨⟨fun z => h (H (z.1, h.symm z.2)), by fun_prop⟩, fun a => ?_, fun a => ?_,
    fun τ a ha => ?_⟩
  · exact (congrArg h (h0 _)).trans (h.apply_symm_apply a)
  · exact (h1 (h.symm a)).symm.imp (hbd _).2 (hend _).2
  · obtain ⟨z, rfl⟩ := h.surjective a
    change h (H (τ, h.symm (h z))) = h z
    rw [h.symm_apply_apply, hH τ z (ha.symm.imp (hend z).1 (hbd z).1)]

/-- The realisation of an end of the family is homotopy equivalent to the space of the family. -/
theorem nonempty_basedHomotopyEquiv_familySpace (hT : IsContinuousFamily T) (e : I ≃ₜ I) :
    Nonempty (BasedHomotopyEquiv (T (e 0)).realization.pt (familySpace T).pt) := by
  have := (J 0).finite
  have := (J 0).compactSpace
  have := hT.compactSpace
  have : T2Space (familySpace T).right := hT.isGluing.t2Space
  have hX := hT.isCellular_familySpace
  have : CompactSpace (T (e 0)).realization.right := isCompact_univ_iff.1
    ((isCellular_realization (T (e 0))).part_univ ▸
      (isCellular_realization (T (e 0))).isCompact_part finite_univ)
  let i : C((T (e 0)).realization.right, (familySpace T).right) := (memberMap T (e 0)).right.hom
  have hi : IsClosedEmbedding i := i.continuous.isClosedEmbedding (hT.injective_memberMap (e 0))
  choose H h0 h1 hH using fun x => hT.exists_deformation e x
  obtain ⟨r, hr, hr'⟩ := hX.exists_retraction (A := range i) hi.isClosed_range
    ⟨(T (e 0)).realization.pt, rfl⟩ H h0 (fun x a => or_iff_not_imp_left.2 fun ha =>
      (hT.exists_memberMap_eq_iff (e 0) ha).2 ((h1 x a).resolve_left ha)) fun x τ a ha =>
        hH x τ a (or_iff_not_imp_left.2 fun ha' =>
          (hT.exists_memberMap_eq_iff (e 0) ha').1 (ha.resolve_left ha'))
  let i' : (T (e 0)).realization.right ≃ₜ range i := hi.isEmbedding.toHomeomorph
  have hri (p) : i'.symm (r (i p)) = p :=
    (congrArg i'.symm (hr ⟨i p, mem_range_self p⟩)).trans (i'.symm_apply_apply p)
  have hir (y) : i (i'.symm y) = y.1 := congrArg Subtype.val (i'.apply_symm_apply y)
  refine ⟨⟨⟨i, rfl⟩, ⟨(i'.symm : C(range i, _)).comp r, hri (T (e 0)).realization.pt⟩,
    ?_, ?_⟩⟩
  · rw [show ((i'.symm : C(range i, _)).comp r).comp i = .id _ from ContinuousMap.ext hri]
    exact .refl _ fun _ h => h
  · rwa [show i.comp ((i'.symm : C(range i, _)).comp r) =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range i, _)).comp r from
        ContinuousMap.ext fun y => hir (r y)]

/-- **The ends of a continuous family are homotopy equivalent.**  If the immersions and the frames
of a flow category and the sizes of the cells depend continuously on a parameter in the unit
interval, then the realisations at the two ends of the interval are homotopy equivalent as pointed
spaces. -/
theorem nonempty_basedHomotopyEquiv (hT : IsContinuousFamily T) :
    Nonempty (BasedHomotopyEquiv (T 0).realization.pt (T 1).realization.pt) := by
  have h := hT.nonempty_basedHomotopyEquiv_familySpace unitInterval.symmHomeomorph
  rw [show unitInterval.symmHomeomorph 0 = 1 from unitInterval.symm_zero] at h
  exact nonempty_basedHomotopyEquiv_trans (hT.nonempty_basedHomotopyEquiv_familySpace (.refl I))
    (nonempty_basedHomotopyEquiv_symm h)

end IsContinuousFamily

end StatementNotions.KhovanovFlow
