import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GermDifferential
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.CurveInjective

/-!
# The forms of the Jacobian are the forms of the curve

Let `f : X ⟶ J` be a morphism from a smooth projective curve which generates the integral
commutative group scheme `J` over an algebraically closed field of characteristic zero. The
pullback of an invariant form is regular at every place, and pullback is injective; if moreover
the dimension of `J` is the genus, invariant forms are the regular differentials of the curve.

## Main results

* `AlgebraicGeometry.cotangentPullback_mem_regularForms`: pullbacks are regular.
* `AlgebraicGeometry.range_cotangentPullback_curve`: they are all regular forms.
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open AlgebraicSet

universe u

namespace SatakeTheory.RankOne.CurveField

open _root_.CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  [CharZero k]

/-- The forms regular at every place. -/
def everywhereRegularForms (k K : Type*) [Field k] [Field K] [Algebra k K] [IsAlgClosed k]
    [IsCurveField k K] [CharZero k] : Submodule k Ω[K⁄k] :=
  ⨅ x : Place k K, regularForms x

/-- Linear maps sending regular functions to regular forms are forms regular everywhere. -/
def dualFormsRegularEquiv :
    dualForms (regular : Place k K → Submodule k K) ≃ₗ[k] everywhereRegularForms k K where
  toFun φ := ⟨φ.1 1, (Submodule.mem_iInf _).2 fun x => φ.2 x 1 (mem_regular.2 x.ring.one_mem)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨LinearMap.toSpanSingleton K Ω[K⁄k] w.1, fun x _ hv =>
    smul_mem_regularForms (mem_regular.1 hv) ((Submodule.mem_iInf _).1 w.2 x)⟩
  left_inv _ := Subtype.ext (LinearMap.ext_ring (one_smul K _))
  right_inv _ := Subtype.ext (one_smul K _)

/-- The forms regular everywhere have the genus as dimension. -/
theorem finrank_everywhereRegularForms :
    Module.Finite k (everywhereRegularForms k K) ∧
      Module.finrank k (everywhereRegularForms k K) = genus k K := by
  have hL : IsLatticeFamily (regular : Place k K → Submodule k K) := isLatticeFamily_regular
  have := hL.isFiniteFamily.2
  have : Module.Finite k (dualForms (regular : Place k K → Submodule k K)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_dualityPairing hL)).symm
  exact ⟨Module.Finite.equiv dualFormsRegularEquiv,
    dualFormsRegularEquiv.finrank_eq.symm.trans (finrank_dualForms hL)⟩

end SatakeTheory.RankOne.CurveField

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.ClassicalLanglands _root_.CurveField SatakeTheory.RankOne.CurveField
  _root_.AlgebraicGeometry.Scheme

variable {k : Type u} [Field k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {J X : Over (Spec (CommRingCat.of k))} [GrpObj J]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ J) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

include b j₀ h₀ in
/-- A group scheme with an `n`-dimensional cotangent space at the identity is smooth of relative
dimension `n` when it is smooth. -/
theorem smoothOfRelativeDimension_of_cotangentBasis [Smooth J.hom] :
    SmoothOfRelativeDimension n J.hom := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hU, V, hV, hxV, e, hf⟩ := Smooth.exists_isStandardSmooth J.hom x
  have htop : U = ⊤ := by
    refine top_le_iff.1 fun y _ => ?_
    rw [Subsingleton.elim y (J.hom x)]
    exact e hxV
  subst htop
  refine ⟨⊤, hU, V, hV, hxV, e, ?_⟩
  let E : k ≃+* Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  let := chartAlgebra J V
  let B := Γ(J.left, V)
  have hsm : (algebraMap k B).IsStandardSmooth :=
    RingHom.isStandardSmooth_respectsIso.right (J.hom.appLE ⊤ V e).hom E hf
  have : Algebra.IsStandardSmooth k B := RingHom.isStandardSmooth_algebraMap.1 hsm
  have : Nonempty (V : Scheme) := ⟨⟨x, hxV⟩⟩
  let φ₀ : B₀ →ₐ[k] B := (Algebra.ofId k B).comp (IsScalarTower.toAlgHom k B₀ k)
  let : Algebra B₀ B := φ₀.toRingHom.toAlgebra
  have : IsScalarTower k B₀ B := IsScalarTower.of_algebraMap_eq' φ₀.comp_algebraMap.symm
  have : IsScalarTower B₀ k B := IsScalarTower.of_algebraMap_eq' rfl
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ J := affineChart hV
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hV
  obtain ⟨w, -⟩ := exists_invariant_basis b j j₀ h₀
  have h : Algebra.IsStandardSmoothOfRelativeDimension n k B := by
    rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth,
      rank_eq_card_basis w, Fintype.card_fin]
  have h' : (algebraMap k B).IsStandardSmoothOfRelativeDimension n :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 h
  have := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _ E.symm h'
  convert this using 1
  ext y
  exact congrArg (J.hom.appLE ⊤ V e).hom (E.apply_symm_apply y).symm

variable [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom]
    [AlgebraicGeometry.IsIntegral X.left]
  (f : X ⟶ J)

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- The generic point of the curve is carried by the generic point. -/
theorem curveGenericPoint_apply :
    letI := functionFieldAlgebra X.hom
    ∀ p, (curveGenericPoint X).left p = genericPoint X.left := by
  let := functionFieldAlgebra X.hom
  intro p
  rw [show p = IsLocalRing.closedPoint X.left.functionField from
    Subsingleton.elim (α := PrimeSpectrum X.left.functionField) _ _]
  exact Scheme.fromSpecStalk_closedPoint

/-- The pullback of an invariant form is regular at every place. -/
theorem cotangentPullback_mem_regularForms :
    letI := functionFieldAlgebra X.hom
    haveI := CurveBridge.isCurveField X.hom
    ∀ v, cotangentPullback j₀ h₀ (curveGenericPoint X ≫ f) v ∈
      everywhereRegularForms k X.left.functionField := by
  let := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  intro v
  refine (Submodule.mem_iInf _).2 fun P => ?_
  obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
  obtain ⟨_, ⟨W, (hW : IsAffineOpen W), rfl⟩, hxW, -⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x.1) isOpen_univ
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  rw [← germDifferential_cotangentPullback W j₀ h₀ f hW v]
  exact germDifferential_mem_regularForms W _ hxW

include b in
/-- **The invariant forms of the Jacobian are the regular forms of the curve**: if the curve
generates `J` and the dimension of `J` is the genus, pullback is a bijection. -/
theorem range_cotangentPullback_curve [IsCommMonObj J] [AlgebraicGeometry.IsIntegral J.left]
    [Smooth J.hom] {m : ℕ}
    (hgen : ∀ a : 𝟙_ _ ⟶ J, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a)
    (hdim : letI := functionFieldAlgebra X.hom
      topologicalKrullDim J.left = (genus k X.left.functionField : ℕ)) :
    letI := functionFieldAlgebra X.hom
    haveI := CurveBridge.isCurveField X.hom
    Function.Injective (cotangentPullback j₀ h₀ (curveGenericPoint X ≫ f)) ∧
      LinearMap.range (cotangentPullback j₀ h₀ (curveGenericPoint X ≫ f)) =
        everywhereRegularForms k X.left.functionField := by
  let := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  have hinj := injective_cotangentPullback_curve b j₀ h₀ f (curveGenericPoint X)
    curveGenericPoint_apply hgen
  refine ⟨hinj, ?_⟩
  have hn : n = genus k X.left.functionField := by
    have := smoothOfRelativeDimension_of_cotangentBasis b j₀ h₀ (J := J)
    have h := topologicalKrullDim_eq_of_smoothOfRelativeDimension J.hom n
    rw [hdim] at h
    exact_mod_cast h.symm
  obtain ⟨hfin, hrank⟩ := finrank_everywhereRegularForms (k := k) (K := X.left.functionField)
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact cotangentPullback_mem_regularForms j₀ h₀ f v
  · rw [hrank, LinearMap.finrank_range_of_inj hinj, Module.finrank_eq_card_basis b,
      Fintype.card_fin, hn]

end SatakeTheory.RankOne.AlgebraicGeometry

end
