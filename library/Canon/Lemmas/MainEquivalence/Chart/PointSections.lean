import Canon.Lemmas.MainEquivalence.Chart.CharacterValue
import Canon.MainEquivalence.ConstantType

/-!
# The character of a bundle at a point of its base

A bundle with fixed torus bundle over an algebra has sections on the charts of a curve, at each
point of the algebra with values in the ground field. The character of `Bun_N` has at the point the
value of the linear forms of the simple roots at the transition of these sections.

## Main definitions

* `BunUnipotent.TwoCharts.evalAt`: functions on a chart over an algebra at a point.

## Main results

* `BunUnipotent.TwoCharts.exists_sectionsAt`: the sections.
* `LanglandsStatement.TorusFrame.exists_sectionsAt_point`: the value of the character.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan
open ClassicalLanglands LanglandsStatement MainEquivalence PositiveGradedBialgebra
open Multiplicative (ofAdd)
open scoped MonObj TensorProduct

namespace BunUnipotent.TwoCharts

variable {k : Type u} [Field k] (R : CommAlgCat.{u} k) {Q : CommAlgCat.{u} k} (z : Q →ₐ[k] k)

/-- The functions on a chart over an algebra at a point of the algebra. -/
def evalAt : (chartFunctor R).obj Q ⟶ R :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift (AlgHom.id k R) ((Algebra.ofId k R).comp z)
    fun _ _ => .all _ _)

theorem chartLeft_evalAt : chartLeft R Q ≫ evalAt R z = 𝟙 R :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by simp [evalAt])

theorem chartRight_evalAt : chartRight R Q ≫ evalAt R z =
    CommAlgCat.ofHom ((Algebra.ofId k R).comp z) :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by simp [evalAt])

variable {R}

theorem chartMap_evalAt {R' : CommAlgCat.{u} k} (a : R ⟶ R') :
    (chartMap a).app Q ≫ evalAt R' z = evalAt R z ≫ a :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun r q => by simp [evalAt, chartMap])

/-- A linear form of the functions on a chart over an algebra, at a point of the algebra. -/
theorem map_lid_rTensor (l : R →ₗ[k] k) (x : R ⊗[k] Q) :
    z (TensorProduct.lid k Q (l.rTensor Q x)) = l ((evalAt R z).hom x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, smul_eq_mul, mul_comm]
    refine ((map_smul l (z y) x).symm.trans (congrArg l ?_))
    exact (Algebra.smul_def (z y) x).trans (mul_comm _ _)

theorem affineMap_evalAt_chartIncl {X : Over (Spec (CommRingCat.of k))} (j : affineBase R ⟶ X) :
    affineMap (evalAt R z) ≫ chartIncl j Q =
      lift j (affineMap (CommAlgCat.ofHom ((Algebra.ofId k R).comp z))) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, chartIncl_fst, ← affineMap_comp_assoc, chartLeft_evalAt]
    exact ((congrArg (· ≫ j) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.id_comp _)).trans (lift_fst _ _).symm
  · rw [Category.assoc, chartIncl_snd, ← affineMap_comp, chartRight_evalAt]
    exact (lift_snd _ _).symm

variable {H Λ : Type u} [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup X}
  {R₀ R₁ : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} (c : TwoCharts Λ X F R₀ R₁ R a₀ a₁)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}

/-- **Sections of a bundle at a point** of its base, with their transition. -/
theorem exists_sectionsAt {E : SchemeTorsor P.borelGroup (X ⊗ affineBase Q)} {h : E.tot ⟶ F.tot}
    {e₀ : (c.frame Q).piece₀ ⟶ E.tot} {e₁ : (c.frame Q).piece₁ ⟶ E.tot}
    {g : Points k (H ⧸ P.radical) ((chartFunctor R).obj Q)}
    (ht : (c.frame Q).IsTransition (borelProjection r) P.torusInclusion P.radicalInclusion E h
      e₀ e₁ (radicalPoint _ g)) :
    ∃ (s₀ : affineBase R₀ ⟶ E.tot) (s₁ : affineBase R₁ ⟶ E.tot),
      s₀ ≫ E.proj = lift c.chart₀ (affineMap (CommAlgCat.ofHom ((Algebra.ofId k R₀).comp z))) ∧
      s₁ ≫ E.proj = lift c.chart₁ (affineMap (CommAlgCat.ofHom ((Algebra.ofId k R₁).comp z))) ∧
      s₀ ≫ h = c.sect₀ ∧ s₁ ≫ h = c.sect₁ ∧
      affineMap a₁ ≫ s₁ = lift (affineMap a₀ ≫ s₀)
        ((radicalPoint _ (pointsMap k (H ⧸ P.radical) (evalAt R z).hom g) ≫ P.radicalInclusion) *
          (charPoint c.point ≫ P.torusInclusion)) ≫ E.act := by
  have hs {R : CommAlgCat.{u} k} {Y : Over (Spec (CommRingCat.of k))} (s : affineBase R ⟶ Y) :
      affineMap (evalAt R z) ≫ affineMap (chartLeft R Q) ≫ s = s := by
    rw [← affineMap_comp_assoc, chartLeft_evalAt]
    exact (congrArg (· ≫ s) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  refine ⟨affineMap (evalAt R₀ z) ≫ e₀, affineMap (evalAt R₁ z) ≫ e₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, ht.lift₀_proj, affineMap_evalAt_chartIncl]
  · rw [Category.assoc, ht.lift₁_proj, affineMap_evalAt_chartIncl]
  · rw [Category.assoc, ht.lift₀_map, hs]
  · rw [Category.assoc, ht.lift₁_map, hs]
  · rw [← affineMap_comp_assoc, ← chartMap_evalAt, affineMap_comp_assoc, ht.transition,
      comp_lift_assoc, ← affineMap_comp_assoc, chartMap_evalAt, affineMap_comp_assoc]
    refine congrArg (CartesianMonoidalCategory.lift _ · ≫ E.act)
      ((MonObj.comp_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_))
    · rw [← affineMap_radicalPoint, Category.assoc]
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.torusInclusion) (hs _))

end BunUnipotent.TwoCharts

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

namespace LanglandsStatement.TorusFrame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {P : Pinning k H Λ}
  {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}

/-- **The character of a bundle of constant type at a point** in terms of sections on the charts and
their transition. -/
theorem exists_sectionsAt_point (w : TorusFrame F) (hG : IsReductive k H)
    (hinj : Function.Injective P.toBorelTorus.productHom)
    (hr : ∀ f, P.toBorelTorus.productHom (r f) = f ⊗ₜ[k] 1) {ξ a : P.simpleRoots → H ⧸ P.borel}
    (ha : ∀ α : P.simpleRoots, IsSimpleRootCoordinate P α (ξ α) (a α))
    {l : P.simpleRoots → w.curve.A →ₗ[k] k}
    (hv : ∀ (A : BunUnipotentPoint P.toBorelTorus X F)
        (e₀ : (w.twoCharts.frame A.borel.algebra).piece₀ ⟶ A.borel.torsor.tot)
        (e₁ : (w.twoCharts.frame A.borel.algebra).piece₁ ⟶ A.borel.torsor.tot)
        (g : Points k (H ⧸ P.radical) ((chartFunctor (.of k w.curve.A)).obj A.borel.algebra)),
        (w.twoCharts.frame A.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
          P.radicalInclusion A.borel.torsor A.toFixed e₀ e₁ (radicalPoint _ g) →
        lineValue χ A = ∑ᶠ α : P.simpleRoots, TensorProduct.lid k A.borel.algebra
          ((l α).rTensor A.borel.algebra (pointHom g (P.radicalRestriction (a α)))))
    (E : BundlesOfType X (groupMap r) (constantType F)) (z : E.right.algebra →ₐ[k] k) :
    ∃ (s₀ : (Spec (.of w.curve.A₀)).asOver (Spec (.of k)) ⟶ E.right.torsor.tot)
      (s₁ : (Spec (.of w.curve.A₁)).asOver (Spec (.of k)) ⟶ E.right.torsor.tot)
      (β : H ⧸ P.borel →ₐ[k] w.curve.A),
      s₀ ≫ E.right.torsor.proj =
        lift w.cover.ι₀ (algHomEquivSpec ((Algebra.ofId k w.curve.A₀).comp z)) ∧
      s₁ ≫ E.right.torsor.proj =
        lift w.cover.ι₁ (algHomEquivSpec ((Algebra.ofId k w.curve.A₁).comp z)) ∧
      s₀ ≫ E.toType ≫ F.pullbackFst _ = w.sect₀ ∧ s₁ ≫ E.toType ≫ F.pullbackFst _ = w.sect₁ ∧
      algHomEquivSpec w.curve.i₁ ≫ s₁ = lift (algHomEquivSpec w.curve.i₀ ≫ s₀)
        (algHomEquivSpec β) ≫ E.right.torsor.act ∧
      (∀ α : P.simpleRoots, β (ξ α) = w.point (ofAdd α.1)) ∧
      z (lineValue χ ((constantTypeFunctor hinj hr F).obj E)) = ∑ᶠ α, l α (β (a α)) := by
  classical
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  obtain ⟨g, e₀, e₁, ht⟩ := exists_transition_point hA hinj hr w.twoCharts
    (inducesTorusTorsor_toType hinj hr F E)
  obtain ⟨s₀, s₁, h₁, h₂, h₃, h₄, h₅⟩ := w.twoCharts.exists_sectionsAt z ht
  have hβ (α : P.simpleRoots) := (ha α).exists_radicalPoint_mul_charPoint hG
    (A := .of k w.curve.A) (pointsMap k (H ⧸ P.radical) (TwoCharts.evalAt _ z).hom g) w.point
  obtain ⟨β, hβ'⟩ := algHomEquivSpec.surjective ((radicalPoint (.of k w.curve.A)
    (pointsMap k (H ⧸ P.radical) (TwoCharts.evalAt _ z).hom g) ≫ P.radicalInclusion) *
      (charPoint (A := .of k w.curve.A) w.point ≫ P.torusInclusion))
  refine ⟨s₀, s₁, β, h₁, h₂, h₃, h₄, ?_, fun α => ?_, ?_⟩
  · rw [hβ']
    exact h₅
  · obtain ⟨b, hb, hξ, -⟩ := hβ α
    rwa [algHomEquivSpec.injective (hβ'.trans hb)]
  have : Finite P.simpleRoots :=
    (P.finite_positiveRoots.subset P.simpleRoots_subset).to_subtype
  let := Fintype.ofFinite P.simpleRoots
  have h₆ : lineValue χ ((constantTypeFunctor hinj hr F).obj E) = ∑ α : P.simpleRoots,
      TensorProduct.lid k E.right.algebra ((l α).rTensor E.right.algebra
        (pointHom g (P.radicalRestriction (a α)))) :=
    (hv ((constantTypeFunctor hinj hr F).obj E) e₀ e₁ g ht).trans (finsum_eq_sum_of_fintype _)
  refine (congrArg z h₆).trans ?_
  rw [finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun α _ => (TwoCharts.map_lid_rTensor (R := .of k w.curve.A) z (l α)
    (pointHom g (P.radicalRestriction (a α)))).trans ?_
  obtain ⟨b, hb, -, ha⟩ := hβ α
  rw [algHomEquivSpec.injective (hβ'.trans hb), ha]
  rfl

end LanglandsStatement.TorusFrame

end
