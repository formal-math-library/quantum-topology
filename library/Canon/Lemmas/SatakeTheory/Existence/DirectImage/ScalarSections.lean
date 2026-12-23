/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.IntermediateClauses
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.ScalarEndomorphisms

/-!
# Endomorphisms of the sections of an intermediate extension

Over an affine open an intermediate extension of the structure sheaf of an irreducible subvariety
has simple or no sections. Their endomorphisms extend to all smaller opens, so to a chart on which
the module is the delta module of a coordinate subspace, where one sees that they are scalars.

## Main results

* `SatakeTheory.exists_chart_le`: charts of a subvariety in an open.
* `SatakeTheory.exists_forall_eq_constantOperator_smul`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace ClassicalLanglands
  LanglandsSatake

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Y : Set X.left}
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Near a point of the subvariety of an intermediate extension, and inside a given open, it is the
zero set of some coordinates. -/
theorem exists_chart_le (hM : IsIntermediateExtensionOfStructure X Y M) {U : X.left.Opens}
    {x : X.left} (hx : x ∈ Y) (hxU : x ∈ U) :
    ∃ V ≤ U, ∃ (_ : IsAffineOpen V) (n : ℕ) (c : CoordinateSystem k Γ(X.left, V) (Fin n))
      (S : Set (Fin n)), x ∈ V ∧ ∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i) := by
  obtain ⟨V, hV, n, c, S, hxV, hS, -⟩ := (isIntermediateExtensionOfStructure_iff.1 hM).2.2.2 x hx
  obtain ⟨g, hg, hxg⟩ := hV.exists_basicOpen_le (V := U) ⟨x, hxU⟩ hxV
  refine ⟨X.left.basicOpen g, hg, hV.basicOpen g, n, basicOpenCoordinates X hV g c, S, hxg,
    fun y hy => (hS y (X.left.basicOpen_le g hy)).trans (forall₂_congr fun i _ => not_congr ?_)⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (X.left.basicOpen_res (c.coord i) (homOfLE (X.left.basicOpen_le g)).op).ge ⟨hy, h⟩
  · exact ((X.left.basicOpen_res (c.coord i) (homOfLE (X.left.basicOpen_le g)).op).le h).2

omit [CharZero k] in
/-- On a chart in which it is the zero set of coordinates a subset has no boundary. -/
theorem subset_coborder_of_coord {V : X.left.Opens} {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {S : Set (Fin n)}
    (hS : ∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) :
    (V : Set X.left) ⊆ coborder Y := fun y hy h => h.2 <| (hS y hy).2 fun i hi hyi => by
  obtain ⟨z, hz, hzY⟩ := mem_closure_iff.1 h.1
    (X.left.basicOpen (c.coord i) : Set X.left) (X.left.basicOpen _).isOpen hyi
  exact (hS z (X.left.basicOpen_le _ hz)).1 hzY i hi hz

variable [Smooth X.hom] (hY : IsLocallyClosed Y) (hirr : IsIrreducible Y)
  (hM : IsIntermediateExtensionOfStructure X Y M)

include hY hirr hM

/-- The coordinates vanishing on an irreducible subvariety span a prime ideal. -/
theorem isPrime_span_coord_of_irreducible {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {S : Set (Fin n)} {x : X.left} (hx : x ∈ Y)
    (hxV : x ∈ V) (hS : ∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) :
    (Ideal.span (c.coord '' S)).IsPrime := by
  obtain ⟨Z, j, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hY hirr hM
  obtain ⟨-, -, -, hker, -⟩ :=
    exists_deltaEquiv_pushforward hV c j (subset_coborder_of_coord c hS) hS
  have : IsReduced Z.left := isReduced_of_smooth Z.hom
  have : IsIntegral Z.left := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨z, rfl⟩ := hx
  have : Nonempty (j.left ⁻¹ᵁ V) := ⟨⟨z, hxV⟩⟩
  exact hker ▸ RingHom.ker_isPrime _

/-- The generator of the delta module of an irreducible subvariety is not zero. -/
theorem deltaEquiv_mk_one_ne_zero {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {S : Set (Fin n)} {x : X.left} (hx : x ∈ Y)
    (hxV : x ∈ V) (hS : ∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i))
    (E : (differentialOperatorsOn X V ⧸ deltaRelations hV c S)
      ≃ₗ[differentialOperatorsOn X V] sectionsModule X M V) :
    E (Submodule.Quotient.mk 1) ≠ 0 := fun h => by
  obtain ⟨ε, hε, -, -, hann, -⟩ := exists_deltaSocle hV c E
  refine (isPrime_span_coord_of_irreducible hY hirr hM hV c hx hxV hS).ne_top
    ((Ideal.eq_top_iff_one _).2 ?_)
  exact (hann 1).1 (by rw [hε, h, smul_zero])

/-- So on a chart there is a section other than zero that the relations of the delta module kill. -/
theorem exists_section_of_isDeltaOn {V : X.left.Opens} {hV : IsAffineOpen V} {n : ℕ}
    {c : CoordinateSystem k Γ(X.left, V) (Fin n)} {S : Set (Fin n)} (h : IsDeltaOn M hV c S)
    {x : X.left} (hx : x ∈ Y) (hxV : x ∈ V)
    (hS : ∀ y ∈ V, y ∈ Y ↔ ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) :
    ∃ m : sectionsModule X M V, m ≠ 0 ∧ ∀ P ∈ deltaRelations hV c S, P • m = 0 :=
  h.elim fun E => ⟨_, deltaEquiv_mk_one_ne_zero hY hirr hM hV c hx hxV hS E,
    fun _ hP => smul_mk_one_eq_zero E hP⟩

omit [Smooth X.hom] hirr hY in
/-- A section of an intermediate extension lives near a point of the subvariety. -/
theorem exists_mem_of_nontrivial {U : X.left.Opens} (hU : Nontrivial (sectionsModule X M U)) :
    ∃ x ∈ Y, x ∈ U := by
  by_contra! h
  refine not_subsingleton (sectionsModule X M U)
    (isZeroOn_of_isIntermediateExtension hM U fun y hy hyc => ?_)
  obtain ⟨z, hz, hzY⟩ := mem_closure_iff.1 hyc U U.isOpen hy
  exact h z hzY hz

variable [IsAlgClosed k]

/-- **Over an affine open the endomorphisms of an intermediate extension are the scalars.** -/
theorem exists_forall_eq_constantOperator_smul {U : X.left.Opens} (hU : IsAffineOpen U)
    (f : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X M U) :
    ∃ r : k, ∀ m, f m = constantOperator X (op U) r • m := by
  have hMs := hM.isSimpleDModule hY hirr
  have hMq := isQuasicoherent_of_isHolonomic (isHolonomic_of_isIntermediateExtension hM)
  cases subsingleton_or_nontrivial (sectionsModule X M U)
  · exact ⟨0, fun m => Subsingleton.elim _ _⟩
  obtain ⟨x, hxY, hxU⟩ := exists_mem_of_nontrivial hM ‹_›
  obtain ⟨V, hVU, hV, n, c, S, hxV, hS⟩ := exists_chart_le hM hxY hxU
  obtain ⟨E⟩ := nonempty_deltaEquiv_of_subset_coborder hV c hY hirr hM
    (subset_coborder_of_coord c hS) hS
  obtain ⟨s, hs⟩ := exists_overApp_eq hU hMq f
  obtain ⟨r, ε, hε, h⟩ := exists_smul_eq_of_deltaEquiv hV c
    (isPrime_span_coord_of_irreducible hY hirr hM hV c hxY hxV hS) E
    { toFun := SheafOfModules.overApp s hVU
      map_add' := SheafOfModules.overApp_add s hVU
      map_smul' := SheafOfModules.overApp_smul s hVU }
  have := hMs.isSimpleModule_sectionsModule hU fun A hA => isCompact_inf_of_smooth hA U
  let s' : M.over U ⟶ M.over U := s - (SheafOfModules.overFunctor _ U).map (r • 𝟙 M)
  let f' : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X M U :=
    { toFun := SheafOfModules.overApp s' le_rfl
      map_add' := SheafOfModules.overApp_add s' le_rfl
      map_smul' := SheafOfModules.overApp_smul s' le_rfl }
  refine ⟨r, fun m => ?_⟩
  rcases LinearMap.bijective_or_eq_zero f' with hf | hf
  · obtain ⟨t, ht⟩ := exists_overApp_eq hU hMq (LinearEquiv.ofBijective f' hf).symm.toLinearMap
    have hst : s' ≫ t = 𝟙 _ := hom_over_ext hU hMq fun m =>
      (ht (f' m)).trans ((LinearEquiv.ofBijective f' hf).symm_apply_apply m)
    refine absurd ?_ hε
    have h0 : SheafOfModules.overApp s' hVU ε = 0 := sub_eq_zero.2 h
    exact (congrArg (fun g => SheafOfModules.overApp g hVU ε) hst).symm.trans
      ((congrArg (SheafOfModules.overApp t hVU) h0).trans (SheafOfModules.overApp_zero t hVU))
  · exact (hs m).symm.trans (sub_eq_zero.1 (LinearMap.congr_fun hf m))

end SatakeTheory
