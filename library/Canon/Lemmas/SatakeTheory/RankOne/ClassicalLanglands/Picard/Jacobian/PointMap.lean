import Canon.Lemmas.ClassicalLanglands.Picard.GroupScheme.Proper
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.ChartGlue
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointClasses
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.FibreDegree
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.GroupClasses

/-!
# The map of a curve to its Jacobian

Let `P` represent `Pic⁰` of a pointed curve `(X, x)` over an algebraically closed field. On each
chart the difference of the tautological point and `x` is a class of degree zero, and these agree
on the overlap, so they give a morphism `f : X ⟶ P` whose value at a rational point `y` is the
class of `y - x`. It is the only morphism with these values, and it sends `x` to the neutral
point.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_pointMap`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard
  _root_.ClassicalLanglands.Picard.TwoChartCover
open TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {P : Over (Spec (CommRingCat.of k))}
  (r : (picardDegreeFunctor x 0).RepresentableBy P)

/-- The difference of a family of points and a rational one, restricted along a map of
algebras. -/
theorem baseChange_ofPoint_div {R : Type u} [CommRing R] [Algebra k R] (R' : Type u) [CommRing R']
    [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']
    (p : (C.toTwoChartCurve.A₁ →ₐ[k] R) ⊕ (C.toTwoChartCurve.A₀ →ₐ[k] R))
    (c : C.toTwoChartCurve.BundleClass k) :
    BundleClass.baseChange R' (BundleClass.ofPoint C.toTwoChartCurve p /
        BundleClass.baseChange R c) =
      BundleClass.ofPoint C.toTwoChartCurve (p.map (IsScalarTower.toAlgHom k R R').comp
        (IsScalarTower.toAlgHom k R R').comp) / BundleClass.baseChange R' c := by
  rw [map_div, BundleClass.baseChange_ofPoint R', BundleClass.baseChange_baseChange]

/-- A morphism given on an affine scheme by a family of differences is given by their restrictions
at points of that scheme. -/
theorem homEquiv_specOverMap_comp {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (φ : R →ₐ[k] R') {g : specOver k R ⟶ P}
    {p : (C.toTwoChartCurve.A₁ →ₐ[k] R) ⊕ (C.toTwoChartCurve.A₀ →ₐ[k] R)}
    {c : C.toTwoChartCurve.BundleClass k}
    (hg : (r.homEquiv g).1 = C.classAt x (BundleClass.ofPoint C.toTwoChartCurve p /
      BundleClass.baseChange R c)) :
    (r.homEquiv (specOverMap φ ≫ g)).1 = C.classAt x
      (BundleClass.ofPoint C.toTwoChartCurve (p.map φ.comp φ.comp) /
        BundleClass.baseChange R' c) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k R R' := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  rw [r.homEquiv_comp]
  change (rigidifiedPicard x).map (specOverMap φ).op (r.homEquiv g).1 = _
  rw [hg, show φ = IsScalarTower.toAlgHom k R R' from AlgHom.ext fun _ ↦ rfl, C.map_classAt,
    C.baseChange_ofPoint_div]

/-- **The map of the curve to its Jacobian**: its value at a rational point `y` is the class of
`y - x`. -/
theorem exists_pointMap :
    ∃ f : X ⟶ P, ∀ y : specOver k k ⟶ X, C.classAt x
      (BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint y) /
        BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint (toUnit _ ≫ x))) =
      (r.homEquiv (y ≫ f)).1 := by
  let C₂ := C.toTwoChartCurve
  let c := BundleClass.ofPoint C₂ (C.rationalPoint (toUnit _ ≫ x))
  let a₁ := BundleClass.ofPoint C₂ (.inl (AlgHom.id k C₂.A₁)) / BundleClass.baseChange C₂.A₁ c
  let a₀ := BundleClass.ofPoint C₂ (.inr (AlgHom.id k C₂.A₀)) / BundleClass.baseChange C₂.A₀ c
  have := C₂.finiteType₀
  have := C₂.finiteType₁
  have h₁ : ∃ g : specOver k C₂.A₁ ⟶ P, (r.homEquiv g).1 = C.classAt x a₁ :=
    ⟨r.homEquiv.symm ⟨C.classAt x a₁, (C.classAt_mem_iff x a₁ 0).2 fun K _ _ _ _ ↦
      BundleClass.euler_baseChange_ofPoint_div _ _ K⟩,
      congrArg Subtype.val (r.homEquiv.apply_symm_apply _)⟩
  have h₀ : ∃ g : specOver k C₂.A₀ ⟶ P, (r.homEquiv g).1 = C.classAt x a₀ :=
    ⟨r.homEquiv.symm ⟨C.classAt x a₀, (C.classAt_mem_iff x a₀ 0).2 fun K _ _ _ _ ↦
      BundleClass.euler_baseChange_ofPoint_div _ _ K⟩,
      congrArg Subtype.val (r.homEquiv.apply_symm_apply _)⟩
  obtain ⟨g₁, hg₁⟩ := h₁
  obtain ⟨g₀, hg₀⟩ := h₀
  have hglue : specOverMap C₂.i₀ ≫ g₀ = specOverMap C₂.i₁ ≫ g₁ := by
    refine r.homEquiv.injective (Subtype.ext ?_)
    rw [C.homEquiv_specOverMap_comp x r C₂.i₀ hg₀, C.homEquiv_specOverMap_comp x r C₂.i₁ hg₁]
    exact congrArg (fun b ↦ C.classAt x (b / _)) (BundleClass.ofPoint_overlap (AlgHom.id k C₂.A))
  obtain ⟨f, ⟨hf₀, hf₁⟩, -⟩ := C.existsUnique_hom g₀ g₁ hglue
  refine ⟨f, fun y ↦ ?_⟩
  by_cases h : ⊤ ≤ y.left ⁻¹ᵁ C.U₁
  · rw [rationalPoint, dif_pos h]
    refine Eq.trans ?_ (congrArg (fun z ↦ (r.homEquiv z).1)
      ((congrArg (_ ≫ ·) hf₁.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (C.specOverMap_pointHom_incl₁ y h)))))
    refine Eq.trans ?_ (C.homEquiv_specOverMap_comp x r _ hg₁).symm
    exact congrArg (fun b ↦ C.classAt x (_ / b)) (C.baseChange_self c).symm
  · rw [rationalPoint, dif_neg h]
    refine Eq.trans ?_ (congrArg (fun z ↦ (r.homEquiv z).1)
      ((congrArg (_ ≫ ·) hf₀.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (C.specOverMap_pointHom_incl₀ y (C.le_preimage₀ y h))))))
    refine Eq.trans ?_ (C.homEquiv_specOverMap_comp x r _ hg₀).symm
    exact congrArg (fun b ↦ C.classAt x (_ / b)) (C.baseChange_self c).symm

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover
