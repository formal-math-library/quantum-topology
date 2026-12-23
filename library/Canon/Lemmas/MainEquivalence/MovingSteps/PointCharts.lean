import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.TwoCharts
import Canon.Lemmas.MainEquivalence.Regular.PlaceExpansion
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.SpacedSteps

/-!
# Two charts of a curve around a point

A smooth projective curve over an algebraically closed field of characteristic zero is covered by
two affine opens with coordinates that both contain a point, which is the only zero of the
coordinate less its value there.  The ratio of these two functions is a unit on the intersection,
and its logarithmic differential is no sum of forms that extend to either open and an exact form.

See more: Serre, *Algebraic groups and class fields*, II.8.

## Main definitions

* `SatakeTheory.IsCurveChart`: smooth domains with one coordinate.
* `SatakeTheory.PointCharts`: two charts around a point.

## Main results

* `SatakeTheory.exists_pointFunctions`: the coordinates.
* `SatakeTheory.nonempty_pointCharts`: the charts.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands CurveField DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsSpectral.CurveClasses
open AlgebraicSet (functionFieldAlgebra Place)
open KaehlerDifferential (D)

namespace SatakeTheory

section Functions

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]

/-- The values at a place of functions that are regular there. -/
theorem exists_algHom_eq_zero_iff {A : Type*} [CommRing A] [Algebra k A] (φ : A →ₐ[k] K)
    (P : Place k K) (h : ∀ a, φ a ∈ P.ring) :
    ∃ e : A →ₐ[k] k, ∀ a, φ a ≠ 0 → (e a = 0 ↔ 0 < ord P (φ a)) := by
  obtain ⟨ε, hε⟩ := exists_evaluation P
  let ψ : A →ₐ[k] P.ring :=
    { toFun := fun a => ⟨φ a, h a⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b)
      commutes' := fun c => Subtype.ext (φ.commutes c) }
  refine ⟨ε.comp ψ, fun a h₀ => ?_⟩
  have h₁ := mem_maximalIdeal_iff P (f := ψ a) fun h' => h₀ (congrArg Subtype.val h')
  rwa [← hε, RingHom.mem_ker] at h₁

/-- The orders of a function at the places other than its only simple zero in their complement. -/
theorem sum_ord_eq_neg_one {P₀ : Place k K} {S : Finset (Place k K)} (hS : P₀ ∉ S) {t : K}
    (h₀ : ord P₀ t = 1) (h : ∀ P ∉ S, P ≠ P₀ → ord P t = 0) : ∑ P ∈ S, ord P t = -1 := by
  classical
  have h₁ := finsum_ord_eq_zero k t
  rw [finsum_eq_sum_of_support_subset _ (s := insert P₀ S) fun P hP => by_contra fun h' =>
    hP (h P (fun hn => h' (Finset.mem_insert_of_mem hn)) fun e =>
      h' (e ▸ Finset.mem_insert_self _ _)), Finset.sum_insert hS, h₀] at h₁
  omega

variable [CharZero k]

/-- **Functions for two charts around a place**: two functions with a simple zero there and `τ`
such that each is a coordinate without further zeros where `τ` and its inverse are regular. -/
theorem exists_pointFunctions (P₀ : Place k K) :
    ∃ (t : Fin 2 → K) (τ : K), Transcendental k τ ∧ ord P₀ τ = 0 ∧ ∀ i, ord P₀ (t i) = 1 ∧
      ∀ P, ![τ, τ⁻¹] i ∈ P.ring → t i ∈ P.ring ∧ formOrder P (D k K (t i)) = 0 ∧
        (P ≠ P₀ → ord P (t i) = 0) := by
  classical
  let bad (t : K) : Set (Place k K) :=
    {P | t ∉ P.ring ∨ formOrder P (D k K t) ≠ 0} ∪ ({P | ord P t ≠ 0} \ {P₀})
  have hfin (t : K) : (bad t).Finite :=
    (finite_setOf_notCoordinate t).union ((finite_setOf_ord_ne_zero t).subset Set.sdiff_subset)
  have hbad {t : K} {P : Place k K} (h : P ∉ bad t) :
      t ∈ P.ring ∧ formOrder P (D k K t) = 0 ∧ (P ≠ P₀ → ord P t = 0) := by
    simp only [bad, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
      not_or, not_and, not_not] at h
    exact ⟨h.1.1, h.1.2, fun hP => by_contra fun h' => hP (h.2 h')⟩
  have hP₀ {t : K} (ht : ord P₀ t = 1) : P₀ ∉ bad t := by
    simp [bad, formOrder_D_of_ord_eq_one P₀ ht, mem_ring_of_ord_nonneg P₀ (ht ▸ zero_le_one)]
  obtain ⟨t₀, -, ht₀⟩ := exists_ord_eq_one P₀
  obtain ⟨P₁, hP₁⟩ : (bad t₀).Nonempty := by
    by_contra h
    have h₁ := finsum_ord_eq_zero k t₀
    rw [finsum_eq_single _ P₀ fun P hP => (hbad fun hb => h ⟨P, hb⟩).2.2 hP, ht₀] at h₁
    exact one_ne_zero h₁
  -- the second function has the value one at the bad places of the first
  obtain ⟨t₁, ht₁, hgood⟩ : ∃ t₁, ord P₀ t₁ = 1 ∧ ∀ P ∈ bad t₀, P ∉ bad t₁ := by
    obtain ⟨h, hh0, hh⟩ := exists_ord_eq (insert P₀ (hfin t₀).toFinset)
      fun P => if P = P₀ then 1 else -1
    have hh₀ : ord P₀ h = 1 := (hh P₀ (Finset.mem_insert_self _ _)).trans (if_pos rfl)
    have hh₁ : ∀ P ∈ bad t₀, ord P h = -1 := fun P hP =>
      (hh P (Finset.mem_insert_of_mem ((hfin t₀).mem_toFinset.2 hP))).trans
        (if_neg (ne_of_mem_of_not_mem hP (hP₀ ht₀)))
    obtain ⟨hd0, hd₀⟩ := ord_add_eq_of_lt P₀ (neg_ne_zero.2 one_ne_zero) hh0
      (by rw [ord_neg, ord_one, hh₀]; exact zero_lt_one)
    have hd₁ : ∀ P ∈ bad t₀, ord P (-1 + h) = -1 := fun P hP => by
      rw [ord_eq_of_sub_mem P (a := h) (by rw [hh₁ P hP]; decide)
        (by rw [add_sub_cancel_right]; exact neg_mem (one_mem _)), hh₁ P hP]
    have h₁ : 1 + (-1 + h)⁻¹ = h * (-1 + h)⁻¹ := by field_simp; ring
    refine ⟨1 + (-1 + h)⁻¹, ?_, fun P hP => ?_⟩
    · rw [h₁, ord_mul P₀ hh0 (inv_ne_zero hd0), ord_inv, hh₀, hd₀, ord_neg, ord_one]
      rfl
    · have h₀ : ord P (1 + (-1 + h)⁻¹) = 0 := by
        rw [h₁, ord_mul P hh0 (inv_ne_zero hd0), ord_inv, hh₁ P hP, hd₁ P hP]
        rfl
      simp [bad, h₀, mem_ring_of_ord_nonneg P h₀.ge, formOrder_D_of_ord_eq_one P
        (show ord P (-1 + h)⁻¹ = 1 by rw [ord_inv, hd₁ P hP, neg_neg])]
  obtain ⟨τ, -, hτ⟩ := exists_ord_eq (insert P₀ ((hfin t₀).toFinset ∪ (hfin t₁).toFinset))
    fun P => if P = P₀ then 0 else if P ∈ bad t₀ then -1 else 1
  have hτ₀ : ∀ P ∈ bad t₀, τ ∉ P.ring := fun P hP => notMem_ring_of_ord_neg P (by
    rw [hτ P (by simp [hP]), if_neg (ne_of_mem_of_not_mem hP (hP₀ ht₀)), if_pos hP]
    decide)
  have hτ₁ : ∀ P ∈ bad t₁, τ⁻¹ ∉ P.ring := fun P hP => notMem_ring_of_ord_neg P (by
    rw [ord_inv, hτ P (by simp [hP]), if_neg (ne_of_mem_of_not_mem hP (hP₀ ht₁)),
      if_neg fun h' => hgood P h' hP]
    decide)
  exact ⟨![t₀, t₁], τ, IsAffineSet.transcendental_of_notMem (hτ₀ P₁ hP₁),
    (hτ P₀ (Finset.mem_insert_self _ _)).trans (if_pos rfl), Fin.forall_fin_two.2
      ⟨⟨ht₀, fun P hP => hbad fun h => hτ₀ P h hP⟩, ht₁, fun P hP => hbad fun h => hτ₁ P h hP⟩⟩

end Functions

section Algebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- A smooth domain over a field with one coordinate. -/
structure IsCurveChart (R : CommAlgCat.{u} k) : Prop where
  isDomain : IsDomain R
  smooth : Algebra.Smooth k R
  nonempty_coordinateSystem : Nonempty (CoordinateSystem k R (Fin 1))

/-- Two charts with coordinates that cover a curve, with a point in both that is the only zero of
the coordinate less its value there. -/
structure PointCharts where
  /-- The functions on the charts. -/
  ring (i : Fin 2) : CommAlgCat.{u} k
  isChart (i : Fin 2) : IsCurveChart (ring i)
  /-- The functions on the intersection. -/
  overlap : CommAlgCat.{u} k
  isChart_overlap : IsCurveChart overlap
  /-- The restriction to the intersection. -/
  restrict (i : Fin 2) : ring i ⟶ overlap
  injective_restrict (i : Fin 2) : Function.Injective (restrict i).hom
  /-- The charts as points of the curve. -/
  chart (i : Fin 2) : ChartedPoint (ring i) X
  restrict_comp : testHom (restrict 0) ≫ (chart 0).point = testHom (restrict 1) ≫ (chart 1).point
  /-- The values at the point. -/
  eval (i : Fin 2) : ring i ⟶ CommAlgCat.of k k
  eval_comp : testHom (eval 0) ≫ (chart 0).point = testHom (eval 1) ≫ (chart 1).point
  sub_mem (i : Fin 2) (a : ring i) : a - algebraMap k (ring i) ((eval i).hom a) ∈
    Ideal.span {(chart i).value - algebraMap k (ring i) ((eval i).hom (chart i).value)}
  /-- The ratio of the coordinates less their values at the point. -/
  ratio : overlapˣ
  ratio_eq : (restrict 1).hom
      ((chart 1).value - algebraMap k (ring 1) ((eval 1).hom (chart 1).value)) =
    (restrict 0).hom
      ((chart 0).value - algebraMap k (ring 0) ((eval 0).hom (chart 0).value)) * ratio
  dlog_ne (η₀ : Ω[ring 0⁄k]) (η₁ : Ω[ring 1⁄k]) (q : overlap) :
    letI := (restrict 0).hom.toRingHom.toAlgebra
    letI := (restrict 1).hom.toRingHom.toAlgebra
    (↑ratio⁻¹ : overlap) • D k overlap ratio ≠
      KaehlerDifferential.map k k (ring 0) overlap η₀ +
        KaehlerDifferential.map k k (ring 1) overlap η₁ + D k overlap q

end Algebra

section Opens

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {U W : X.left.Opens}

/-- An affine open with a coordinate as a point over its functions. -/
def openChart (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) :
    ChartedPoint (CommAlgCat.of k Γ(X.left, U)) X where
  point := Over.homMk hU.fromSpec (by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top _) hU
      (le_top.trans_eq X.hom.preimage_top.symm)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h.symm)
  opens := U
  isAffineOpen := hU
  top_le := fun x _ => hU.range_fromSpec.le ⟨x, rfl⟩
  coordinate := c.coord 0
  isCoordinate := ⟨c.basis, c.basis_apply 0⟩

/-- The coordinate is its own value. -/
theorem openChart_value (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) :
    (openChart hU c).value = c.coord 0 := by
  have h := (cancel_mono hU.fromSpec).1 ((specMap_curveValue hU (openChart hU c).top_le).trans
    (Category.id_comp _).symm)
  exact congrArg (fun ψ => ψ.hom (c.coord 0)) (Spec.map_injective (h.trans (Spec.map_id _).symm))

/-- Affine opens as points agree on smaller ones. -/
theorem testHom_comp_openChart (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) (h : W ≤ U) :
    (testHom (CommAlgCat.ofHom (restrictSections X h)) ≫ (openChart hU c).point).left =
      hW.fromSpec :=
  hU.map_fromSpec hW (homOfLE h).op

variable [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left] [Nonempty U]

/-- The functions on an affine open with a coordinate. -/
theorem isCurveChart (hU : IsAffineOpen U) (c : CoordinateSystem k Γ(X.left, U) (Fin 1)) :
    IsCurveChart (CommAlgCat.of k Γ(X.left, U)) where
  isDomain := inferInstanceAs (IsDomain Γ(X.left, U))
  smooth := by
    have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
    exact RingHom.smooth_algebraMap.1 <|
      (RingHom.Smooth.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
          (X.hom.smooth_appLE (isAffineOpen_top _) hU _)
  nonempty_coordinateSystem := ⟨c⟩

variable [IsAlgClosed k] {P : letI := functionFieldAlgebra X.hom; Place k X.left.functionField}

/-- The places outside an intersection. -/
theorem notMem_placesOff_inf [Nonempty W] [Nonempty ↑(U ⊓ W)] :
    P ∉ placesOff (U ⊓ W) ↔ P ∉ placesOff U ∧ P ∉ placesOff W := by
  obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
  simp only [toPlace_mem_placesOff_iff, not_not]
  rfl

variable (W) in
/-- A function without zeros and poles on an open is a unit there. -/
theorem exists_germAlgHom_unit [Nonempty W] (r : X.left.functionField) :
    letI := functionFieldAlgebra X.hom
    r ≠ 0 → (∀ P : Place k X.left.functionField, P ∉ placesOff W → ord P r = 0) →
      ∃ g : Γ(X.left, W)ˣ, germAlgHom W g = r := by
  let _ := functionFieldAlgebra X.hom
  intro hr h
  obtain ⟨a, ha⟩ := (mem_range_germAlgHom_iff W r).2 fun P hP =>
    mem_ring_of_ord_nonneg P (h P hP).ge
  obtain ⟨b, hb⟩ := (mem_range_germAlgHom_iff W r⁻¹).2 fun P hP =>
    mem_ring_of_ord_nonneg P (by rw [ord_inv, h P hP, neg_zero])
  have hab : a * b = 1 := X.left.germToFunctionField_injective W (by
    change germAlgHom W (a * b) = germAlgHom W 1
    rw [map_mul, ha, hb, mul_inv_cancel₀ hr, map_one])
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩

variable [CharZero k]

omit [Nonempty U] in
variable (X) in
/-- **Two affine opens around a place** on which it is the only zero, and simple, of a
coordinate. -/
theorem exists_pointOpens :
    letI := functionFieldAlgebra X.hom
    ∃ (P₀ : Place k X.left.functionField) (U : Fin 2 → X.left.Opens) (_ : ∀ i, Nonempty (U i))
      (c : ∀ i, CoordinateSystem k Γ(X.left, U i) (Fin 1)), (∀ i, IsAffineOpen (U i)) ∧
      U 0 ⊔ U 1 = ⊤ ∧ Nonempty (CoordinateSystem k Γ(X.left, U 0 ⊓ U 1) (Fin 1)) ∧
      ∀ i, P₀ ∉ placesOff (U i) ∧ ord P₀ (germAlgHom (U i) ((c i).coord 0)) = 1 ∧
        ∀ P, P ∉ placesOff (U i) → P ≠ P₀ → ord P (germAlgHom (U i) ((c i).coord 0)) = 0 := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  have : IsSeparated (Limits.terminal.from X.left) := by
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance
  obtain ⟨z, hz⟩ := exists_transcendental (k := k) (K := X.left.functionField)
  obtain ⟨P₀, -⟩ := exists_notMem_ring (K := X.left.functionField) hz
  obtain ⟨t, τ, hτt, hτ, ht⟩ := exists_pointFunctions P₀
  have hτt' : ∀ i, Transcendental k (![τ, τ⁻¹] i) :=
    Fin.forall_fin_two.2 ⟨hτt, fun h => hτt (inv_inv τ ▸ h.inv)⟩
  choose U hne hU using fun i => CurveBridge.exists_opens_regular_iff X.hom (![τ, τ⁻¹] i)
  have hA (i : Fin 2) : IsAffineOpen (U i) :=
    CurveBridge.isAffineOpen_of_regular_iff X.hom (hτt' i) (hU i)
  have hin (i : Fin 2) (P) : P ∉ placesOff (U i) ↔ ![τ, τ⁻¹] i ∈ P.ring := by
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    rw [toPlace_mem_placesOff_iff, not_not, hU]
  have hgen (i : Fin 2) : genericPoint X.left ∈ U i :=
    ((genericPoint_spec X.left).mem_open_set_iff (U i).2).2
      (by simpa using (hne i).elim fun w => ⟨w.1, w.2⟩)
  have hneW : Nonempty ↑(U 0 ⊓ U 1) := ⟨⟨_, hgen 0, hgen 1⟩⟩
  have key (V : X.left.Opens) [Nonempty V] (hV : IsAffineOpen V) (i : Fin 2)
      (h : ∀ P, P ∉ placesOff V → P ∉ placesOff (U i)) :
      ∃ c : CoordinateSystem k Γ(X.left, V) (Fin 1), germAlgHom V (c.coord 0) = t i := by
    obtain ⟨s, hs⟩ := (mem_range_germAlgHom_iff V (t i)).2 fun P hP =>
      ((ht i).2 P ((hin i P).1 (h P hP))).1
    obtain ⟨c, hc⟩ := exists_coordinateSystem_of_formOrder hV s
      (by rw [hs]; exact D_ne_zero_of_ord_eq_one P₀ (ht i).1)
      fun P hP => by rw [hs]; exact ((ht i).2 P ((hin i P).1 (h P hP))).2.1
    exact ⟨c, hc ▸ hs⟩
  choose c hc using fun i => key (U i) (hA i) i fun _ h => h
  obtain ⟨cW, -⟩ := key (U 0 ⊓ U 1) (IsAffineOpen.inf (hA 0) (hA 1)) 0 fun P h =>
    (notMem_placesOff_inf.1 h).1
  refine ⟨P₀, U, hne, c, hA, eq_top_iff.2 fun p _ => ?_, ⟨cW⟩, fun i => ⟨(hin i _).2 ?_, ?_⟩⟩
  · rcases CurveBridge.eq_genericPoint_or_isClosed X.hom p with rfl | hp
    · exact Or.inl (hgen 0)
    · exact ((CurveBridge.toPlace X.hom ⟨p, hp⟩).ring.mem_or_inv_mem τ).imp (hU 0 ⟨p, hp⟩).2
        (hU 1 ⟨p, hp⟩).2
  · refine mem_ring_of_ord_nonneg P₀ (ge_of_eq ?_)
    revert i
    exact Fin.forall_fin_two.2 ⟨hτ, (ord_inv P₀ τ).trans (by rw [hτ, neg_zero])⟩
  · rw [hc]
    exact ⟨(ht i).1, fun P hP => ((ht i).2 P ((hin i P).1 hP)).2.2⟩

omit [IsIntegral X.left] [Nonempty U] in
variable (X) in
/-- **Two charts of a curve around a point.** -/
theorem nonempty_pointCharts : Nonempty (PointCharts X) := by
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  have : IsSeparated (Limits.terminal.from X.left) := by
    rw [← Limits.terminal.comp_from X.hom]
    infer_instance
  obtain ⟨P₀, U, hne, c, hA, hcov, ⟨cW⟩, h⟩ := exists_pointOpens X
  have hAW : IsAffineOpen (U 0 ⊓ U 1) := IsAffineOpen.inf (hA 0) (hA 1)
  have hW : ∀ i, U 0 ⊓ U 1 ≤ U i := Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩
  have hneW : Nonempty ↑(U 0 ⊓ U 1) := by
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P₀
    exact ⟨⟨x.1, not_not.1 fun h' => (h 0).1 ((toPlace_mem_placesOff_iff _ x).2 h'),
      not_not.1 fun h' => (h 1).1 ((toPlace_mem_placesOff_iff _ x).2 h')⟩⟩
  have hinW {P} (hP : P ∉ placesOff (U 0 ⊓ U 1)) : ∀ i, P ∉ placesOff (U i) :=
    Fin.forall_fin_two.2 (notMem_placesOff_inf.1 hP)
  have hor {P} (hP : P ∈ placesOff (U 0)) : P ∉ placesOff (U 1) := fun h' => by
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    exact (hcov.ge trivial).elim ((toPlace_mem_placesOff_iff _ x).1 hP)
      ((toPlace_mem_placesOff_iff _ x).1 h')
  let t (i : Fin 2) := germAlgHom (U i) ((c i).coord 0)
  have ht0 (i : Fin 2) : t i ≠ 0 := fun h' => by
    have := (h i).2.1
    rw [show germAlgHom (U i) ((c i).coord 0) = 0 from h', ord_zero] at this
    exact zero_ne_one this
  have hres (i : Fin 2) (a : Γ(X.left, U i)) :
      germAlgHom (U 0 ⊓ U 1) (restrictSections X (hW i) a) = germAlgHom (U i) a :=
    X.left.presheaf.germ_res_apply _ _ _ _
  obtain ⟨e, he⟩ := exists_algHom_eq_zero_iff (germAlgHom (U 0 ⊓ U 1)) P₀ fun a =>
    (mem_range_germAlgHom_iff _ _).1 ⟨a, rfl⟩ P₀ (notMem_placesOff_inf.2 ⟨(h 0).1, (h 1).1⟩)
  have hes (i : Fin 2) : e (restrictSections X (hW i) ((c i).coord 0)) = 0 := by
    refine (he _ ?_).2 ?_ <;> rw [hres]
    exacts [ht0 i, (h i).2.1 ▸ zero_lt_one]
  -- functions with a zero at the point are multiples of the coordinate
  have hspan (i : Fin 2) (a : Γ(X.left, U i)) (ha : e (restrictSections X (hW i) a) = 0) :
      a ∈ Ideal.span {(c i).coord 0} := by
    rcases eq_or_ne (germAlgHom (U i) a) 0 with h0 | h0
    · rw [(map_eq_zero_iff _ (X.left.germToFunctionField_injective (U i))).1 h0]
      exact zero_mem _
    obtain ⟨b, hb⟩ := (mem_range_germAlgHom_iff (U i) (germAlgHom (U i) a * (t i)⁻¹)).2
      fun P hP => by
        rcases eq_or_ne P P₀ with rfl | hne
        · have h₁ := (he _ (by rwa [hres])).1 ha
          rw [hres] at h₁
          refine mem_ring_of_ord_nonneg P ?_
          rw [ord_mul P h0 (inv_ne_zero (ht0 i)), ord_inv, (h i).2.1]
          omega
        · refine mul_mem ((mem_range_germAlgHom_iff (U i) _).1 ⟨a, rfl⟩ P hP)
            (mem_ring_of_ord_nonneg P ?_)
          rw [ord_inv, (h i).2.2 P hP hne, neg_zero]
    refine Ideal.mem_span_singleton'.2 ⟨b, X.left.germToFunctionField_injective (U i) ?_⟩
    change germAlgHom (U i) (b * (c i).coord 0) = germAlgHom (U i) a
    rw [map_mul, hb, inv_mul_cancel_right₀ (ht0 i)]
  obtain ⟨g, hg⟩ := exists_germAlgHom_unit (U 0 ⊓ U 1) (t 1 * (t 0)⁻¹)
    (mul_ne_zero (ht0 1) (inv_ne_zero (ht0 0))) fun P hP => by
      rw [ord_mul P (ht0 1) (inv_ne_zero (ht0 0)), ord_inv, ← sub_eq_add_neg, sub_eq_zero]
      rcases eq_or_ne P P₀ with rfl | hne
      · exact (h 1).2.1.trans (h 0).2.1.symm
      · exact ((h 1).2.2 P (hinW hP 1) hne).trans ((h 0).2.2 P (hinW hP 0) hne).symm
  have hdlog := dlog_notMem_sup (hA 0) (hA 1) hcov g (by
    rw [hg, Finset.sum_congr rfl fun P hP => show ord P (t 1 * (t 0)⁻¹) = -ord P (t 0) by
      rw [ord_mul P (ht0 1) (inv_ne_zero (ht0 0)), ord_inv, (h 1).2.2 P (hor hP)
        fun e => (h 0).1 (e ▸ hP), zero_add], Finset.sum_neg_distrib,
      sum_ord_eq_neg_one (h 0).1 (h 0).2.1 (h 0).2.2]
    decide)
  obtain ⟨r, -, hr, hker⟩ := exists_overlapResidue (hA 0) (hA 1) hcov
  have hcomp : testHom (CommAlgCat.ofHom (restrictSections X (hW 0))) ≫
      (openChart (hA 0) (c 0)).point =
        testHom (CommAlgCat.ofHom (restrictSections X (hW 1))) ≫ (openChart (hA 1) (c 1)).point :=
    Over.OverMorphism.ext ((testHom_comp_openChart (hA 0) hAW (c 0) (hW 0)).trans
      (testHom_comp_openChart (hA 1) hAW (c 1) (hW 1)).symm)
  have hv (i : Fin 2) : (openChart (hA i) (c i)).value -
      algebraMap k _ (e (restrictSections X (hW i) (openChart (hA i) (c i)).value)) =
        (c i).coord 0 := by
    rw [openChart_value, hes, map_zero]
    exact sub_zero _
  exact ⟨{
    ring := fun i => .of k Γ(X.left, U i)
    isChart := fun i => isCurveChart (hA i) (c i)
    overlap := .of k Γ(X.left, U 0 ⊓ U 1)
    isChart_overlap := isCurveChart hAW cW
    restrict := fun i => CommAlgCat.ofHom (restrictSections X (hW i))
    injective_restrict := fun i a b h => X.left.germToFunctionField_injective (U i)
      ((hres i a).symm.trans ((congrArg (germAlgHom (U 0 ⊓ U 1)) h).trans (hres i b)))
    chart := fun i => openChart (hA i) (c i)
    restrict_comp := hcomp
    eval := fun i => CommAlgCat.ofHom (restrictSections X (hW i)) ≫ CommAlgCat.ofHom e
    eval_comp := by
      rw [PuncturedDiscData.testHom_comp, PuncturedDiscData.testHom_comp, Category.assoc, hcomp,
        Category.assoc]
    sub_mem := fun i a => by
      refine (congrArg (fun v => _ ∈ Ideal.span {v}) (hv i)).mpr (hspan i _ ?_)
      rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]
      exact sub_self _
    ratio := g
    ratio_eq := by
      have h₁ : restrictSections X (hW 1) ((c 1).coord 0) =
          restrictSections X (hW 0) ((c 0).coord 0) * g :=
        X.left.germToFunctionField_injective (U 0 ⊓ U 1) (by
          change germAlgHom (U 0 ⊓ U 1) _ = germAlgHom (U 0 ⊓ U 1) _
          rw [map_mul, hres, hres, hg, mul_comm, inv_mul_cancel_right₀ (ht0 0)])
      exact (congrArg (restrictSections X (hW 1)) (hv 1)).trans
        (h₁.trans (congrArg (restrictSections X (hW 0) · * ↑g) (hv 0).symm))
    dlog_ne := fun η₀ η₁ q h' => hdlog (by
      rw [h']
      refine add_mem (Submodule.add_mem_sup ⟨η₀, rfl⟩ ⟨η₁, rfl⟩) ?_
      rw [← hker]
      exact hr q) }⟩

end Opens

end SatakeTheory
