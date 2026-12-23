import Mathlib.Algebra.Polynomial.Expand
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic

universe u

namespace Canon.Models.AffineLineSquaring

open AlgebraicGeometry CategoryTheory Polynomial

variable (k : Type u) [Field k]

/-- The ring map `k[X] → k[X]`, `X ↦ X²`. -/
noncomputable def squareHom : k[X] →+* k[X] := (expand k 2 : k[X] →ₐ[k] k[X]).toRingHom

/-- The squaring map `𝔸¹ → 𝔸¹`, `x ↦ x²`. -/
noncomputable def squareMap : Spec (.of k[X]) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (squareHom k))

/-- The map `𝔾ₘ → 𝔸¹`, `t ↦ t²`: on rings `k[X] → k[X, X⁻¹]`, `X ↦ X²`. -/
noncomputable def squarePunctured :
    Spec (.of (Localization.Away (X : k[X]))) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom (algebraMap k (Localization.Away (X : k[X])))
    (algebraMap k[X] (Localization.Away (X : k[X])) X ^ 2)))

/-- The squaring ring map sends `X` to `X²`. -/
theorem squareHom_X : squareHom k X = X ^ 2 := by
  simp [squareHom]

/-- The squaring ring map `k[X] → k[X]` is finite: it is integral (each monomial is a root of a
monic `T² - c`) and of finite type. -/
theorem finite_squareHom : (squareHom k).Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨fun p ↦ ?_, ?_⟩
  · induction p using Polynomial.induction_on' with
    | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
    | monomial n a =>
      refine ⟨X ^ 2 - C (monomial n (a ^ 2)), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp [squareHom, expand_monomial, monomial_pow]
  · refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k k[X]) ?_
    have h : (squareHom k).comp (algebraMap k k[X]) = algebraMap k k[X] :=
      (expand k 2).comp_algebraMap
    rw [h]
    exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The squaring map `𝔸¹ → 𝔸¹` is finite. -/
theorem isFinite_squareMap : IsFinite (squareMap k) :=
  (IsFinite.SpecMap_iff _).mpr (finite_squareHom k)

/-- The squaring map `𝔸¹ → 𝔸¹` is proper. -/
theorem isProper_squareMap : IsProper (squareMap k) := by
  have := isFinite_squareMap k
  infer_instance

/-- `t ↦ t²` on `𝔾ₘ` is the inclusion `𝔾ₘ ⊆ 𝔸¹` followed by the squaring map. -/
theorem puncturedLine_comp_squareMap :
    Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X : k[X])))) ≫
      squareMap k = squarePunctured k := by
  rw [squareMap, squarePunctured, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · simp only [squareHom, CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_C,
      coe_eval₂RingHom, eval₂_C]
    rw [IsScalarTower.algebraMap_apply k k[X] (Localization.Away (X : k[X])) a,
      Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  · simp [squareHom]

/-- A map of rings whose `Spec` is an isomorphism is bijective. -/
theorem bijective_of_isIso_SpecMap {R S : CommRingCat.{u}} (f : R ⟶ S) (h : IsIso (Spec.map f)) :
    Function.Bijective f := by
  have : IsIso (Scheme.Spec.map f.op) := h
  have : IsIso f.op := isIso_of_reflects_iso f.op Scheme.Spec
  have : IsIso f := (isIso_op_iff f).mp this
  exact ConcreteCategory.bijective_of_isIso f

/-- The squaring map `𝔸¹ → 𝔸¹` is not an isomorphism: `X` is not a polynomial in `X²`. -/
theorem not_isIso_squareMap : ¬ IsIso (squareMap k) := fun h ↦ by
  obtain ⟨p, hp⟩ := (bijective_of_isIso_SpecMap _ h).2 (X : k[X])
  have h1 := congrArg (fun q : k[X] ↦ q.coeff 1) hp
  simp [squareHom, coeff_expand] at h1

/-- The inclusion `𝔾ₘ ⊆ 𝔸¹` is not an isomorphism: `X` is a unit in `k[X, X⁻¹]`, not in `k[X]`. -/
theorem not_isIso_puncturedLine :
    ¬ IsIso (Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X : k[X]))))) :=
  fun h ↦ by
    have hb := bijective_of_isIso_SpecMap _ h
    have hu : IsUnit (algebraMap k[X] (Localization.Away (X : k[X])) X) :=
      IsLocalization.Away.algebraMap_isUnit X
    exact not_isUnit_X ((isUnit_map_iff (RingEquiv.ofBijective _ hb) X).mp hu)

/-- The map `𝔾ₘ → 𝔸¹`, `t ↦ t²`, is not proper: else the inclusion `𝔾ₘ ⊆ 𝔸¹` would be proper,
its image closed and open in the connected `𝔸¹`, and the inclusion onto. -/
theorem not_isProper_squarePunctured : ¬ IsProper (squarePunctured k) := fun h ↦ by
  let ι := Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X : k[X]))))
  have : IsProper (ι ≫ squareMap k) := by
    rw [puncturedLine_comp_squareMap]
    exact h
  have := isProper_squareMap k
  have : IsProper ι := IsProper.of_comp ι (squareMap k)
  have hc : IsClopen (Set.range ι) :=
    ⟨ι.isClosedMap.isClosed_range, IsOpenImmersion.isOpen_range ι⟩
  have : IsDomain (Localization.Away (X : k[X])) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)
  have hne : (Set.range ι).Nonempty :=
    ⟨_, ⟨(inferInstance : Nonempty (PrimeSpectrum (Localization.Away (X : k[X])))).some, rfl⟩⟩
  have hu : Set.range ι = Set.univ := (isClopen_iff.mp hc).resolve_left hne.ne_empty
  refine not_isIso_puncturedLine k ((isIso_iff_isOpenImmersion_and_surjective ι).mpr
    ⟨inferInstance, ⟨fun y ↦ ?_⟩⟩)
  have hy : y ∈ Set.range ι := hu ▸ Set.mem_univ y
  exact hy

/-- The squaring map `𝔸¹ → 𝔸¹` lies over `Spec k`: on rings it fixes the constants. -/
theorem squareMap_comp_structure :
    squareMap k ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
      Spec.map (CommRingCat.ofHom (algebraMap k k[X])) := by
  rw [squareMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (expand k 2).comp_algebraMap

/-- The point `t = a` of `𝔾ₘ`, for a unit `a` of `k`: on rings `k[X, X⁻¹] → k`, `X ↦ a`. -/
noncomputable def puncturedPoint (a : k) (ha : IsUnit a) :
    Localization.Away (X : k[X]) →+* k :=
  IsLocalization.Away.lift (X : k[X]) (g := evalRingHom a) (by simpa using ha)

/-- The point `t = a` of `𝔾ₘ`, followed by `t ↦ t²`, is the point `a²` of `𝔸¹`. -/
theorem puncturedPoint_comp_squarePunctured (a : k) (ha : IsUnit a) :
    Spec.map (CommRingCat.ofHom (puncturedPoint k a ha)) ≫ squarePunctured k =
      Spec.map (CommRingCat.ofHom (evalRingHom (a ^ 2))) := by
  rw [squarePunctured, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine Polynomial.ringHom_ext (fun b ↦ ?_) ?_
  · simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
      Function.comp_apply, coe_eval₂RingHom, eval₂_C, coe_evalRingHom, eval_C]
    rw [IsScalarTower.algebraMap_apply k k[X] (Localization.Away (X : k[X])) b, puncturedPoint,
      IsLocalization.Away.lift_eq, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coe_evalRingHom, eval_C]
  · simp [puncturedPoint]

/-- When `2 ≠ 0` in `k`, the map `𝔾ₘ → 𝔸¹`, `t ↦ t²`, is not a monomorphism: the points `t = 1`
and `t = -1` of `𝔾ₘ` have the same image. -/
theorem not_mono_squarePunctured (h2 : (2 : k) ≠ 0) : ¬ Mono (squarePunctured k) := fun _ ↦ by
  have h : Spec.map (CommRingCat.ofHom (puncturedPoint k 1 isUnit_one)) ≫ squarePunctured k =
      Spec.map (CommRingCat.ofHom (puncturedPoint k (-1) isUnit_one.neg)) ≫ squarePunctured k := by
    rw [puncturedPoint_comp_squarePunctured, puncturedPoint_comp_squarePunctured, neg_one_sq,
      one_pow]
  have h' := congrArg (fun f ↦ f.hom (algebraMap k[X] (Localization.Away (X : k[X])) X))
    (Spec.map_injective (cancel_mono (squarePunctured k) |>.mp h))
  simp only [CommRingCat.hom_ofHom, puncturedPoint, IsLocalization.Away.lift_eq, coe_evalRingHom,
    eval_X] at h'
  exact h2 (by rw [← one_add_one_eq_two]; nth_rw 2 [h']; exact add_neg_cancel 1)

end Canon.Models.AffineLineSquaring
