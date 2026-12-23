import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ChartInclusions
import Canon.Lemmas.LanglandsSpectral.RK1.LinearGenerator
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Proofs.CurveChartConnectivity
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Proofs.LocalSystemsDeformations
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.ResidueClasses
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CommutativeSections

/-!
# Degree one from the components on two charts

When on two coordinate charts of a curve and their intersection the components of the deformations
over vector spaces are tensor products with quotients of the forms, compatibly with restriction,
the deformations over suspended vector spaces are the maps out of a space with one generator, for
a commutative group of dimension one.

## Main results

* `LanglandsSpectral.exists_linearComponents_of_chartComponents`
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry AlgebraicGeometry
open InfinityCat.mappingFibration (precomp)
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement ClassicalLanglands.Picard
  DeRhamCrystal
open AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne _root_.LanglandsSpectral

section Gluing

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {S U₀₁ U₀ U₁ : Over (Spec (CommRingCat.of k))}
  {a : U₀₁ ⟶ U₀} {b : U₀₁ ⟶ U₁} {c : U₀ ⟶ S} {d : U₁ ⟶ S} [IsOpenImmersion c.left]
  [IsOpenImmersion d.left] (hab : IsPullback a b c d)
  (hcov : Set.range c.left ∪ Set.range d.left = Set.univ) {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η)

variable [LocallyOfFiniteType U₀.hom] [IsSeparated U₀.hom] [LocallyOfFiniteType U₁.hom]
  [IsSeparated U₁.hom] {K : CommAlgCat.{u} k}
  {σ : (localSystems S Z).points _⦋0⦌} {σ₀ : (localSystems U₀ Z).points _⦋0⦌}
  {σ₁ : (localSystems U₁ Z).points _⦋0⦌} {σ₀₁ : (localSystems U₀₁ Z).points _⦋0⦌}
  {M₀ M₁ M : ModuleCat.{u} K} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}

include hab hcov hη in
/-- **The components of a glued local system over suspended spaces.** -/
theorem hasLinearComponents_suspended_localSystems
    (h₀ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₀ Z).obj n)
    (h₁ : ∀ n : ℤ, 1 ≤ n → InjectiveOnShift (localSystems U₁ Z).obj n)
    (hσ₀ : (precomp (chartDeRhamMap c) Z.obj).left.app _ σ = σ₀)
    (hσ₁ : (precomp (chartDeRhamMap d) Z.obj).left.app _ σ = σ₁)
    (ha : (precomp (chartDeRhamMap a) Z.obj).left.app _ σ₀ = σ₀₁)
    (hb : (precomp (chartDeRhamMap b) Z.obj).left.app _ σ₁ = σ₀₁)
    (hσ : (localSystems S Z).proj.app _ σ = CotangentSpacePoint.pointVertex K) (hK : IsField K)
    (hX : IsLocalOverModules (deformationsOver K (localSystems U₀ Z) σ₀))
    (hU : IsLocalOverModules (deformationsOver K (localSystems U₁ Z) σ₁))
    (hW : IsLocalOverModules (deformationsOver K (localSystems U₀₁ Z) σ₀₁))
    {φ₀ : ∀ V : ModuleCat.{u} K, TensorProduct K M₀ V ≃
      SSet.π₀ (objectFibre (deformationsOver K (localSystems U₀ Z) σ₀) ((constModules K).obj V))}
    {φ₁ : ∀ V : ModuleCat.{u} K, TensorProduct K M₁ V ≃
      SSet.π₀ (objectFibre (deformationsOver K (localSystems U₁ Z) σ₁) ((constModules K).obj V))}
    {φ : ∀ V : ModuleCat.{u} K, TensorProduct K M V ≃
      SSet.π₀ (objectFibre (deformationsOver K (localSystems U₀₁ Z) σ₀₁)
        ((constModules K).obj V))}
    (hφ : IsTensorComponents (constModules K) M φ)
    (hr₀ : IsTensorComponentsMap (deformationsMap _ ha) r₀ φ₀ φ)
    (hr₁ : IsTensorComponentsMap (deformationsMap _ hb) r₁ φ₁ φ)
    [Module.Finite K (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom))] :
    HasLinearComponents (deformationsOver K (localSystems S Z) σ) (suspendedModules K)
      (ModuleCat.of K (Module.Dual K (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)))) :=
  have hl := fun (U : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType U.hom]
    [IsSeparated U.hom] => isPostnikovLocal_localSystems U hη
  hasLinearComponents_deformations_suspended (Y := localSystems S Z) (X := localSystems U₀ Z)
    (U := localSystems U₁ Z) (W := localSystems U₀₁ Z) (precomp_chartDeRhamMap_comm hab)
    (isWeakEquivalence_overFibreMap_chartGluing hab hcov hη) hσ₀ hσ₁ ha hb hσ hK
    (subsingleton_π₀_deformations_suspendedModules (hl U₀) (fun n => h₀ _ (by omega))
      (proj_app_map hσ₀ hσ))
    (subsingleton_π₀_deformations_suspendedModules (hl U₁) (fun n => h₁ _ (by omega))
      (proj_app_map hσ₁ hσ))
    (ψ₁ := suspendedLoopComponents hX φ₀) (ψ₂ := suspendedLoopComponents hU φ₁)
    (ψ := suspendedLoopComponents hW φ)
    (isTensorComponents_suspendedLoopComponents hW φ hφ)
    (fun t t' e => isTensorComponentsMap_suspendedLoopComponents hX φ₀ hW _ hr₀ t t' e)
    (fun t t' e => isTensorComponentsMap_suspendedLoopComponents hU φ₁ hW _ hr₁ t t' e)

end Gluing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj} {C : TwoChartCover X.hom}
  {σ : (localSystems X Z).points _⦋0⦌}
  {σ₀ : (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {σ₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {σ₀₁ : (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z).points _⦋0⦌}
  {M₀ M₁ M : ModuleCat.{u} A.toBunPoint.algebra} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}
  {π₀ : (formsTerm A (HopfAlgebra.adjointComodule k H)).obj.obj (op (chartPreimage A C.U₀))
    →ₗ[A.toBunPoint.algebra] M₀}
  {π₁ : (formsTerm A (HopfAlgebra.adjointComodule k H)).obj.obj (op (chartPreimage A C.U₁))
    →ₗ[A.toBunPoint.algebra] M₁}
  {π : (formsTerm A (HopfAlgebra.adjointComodule k H)).obj.obj
    (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁)) →ₗ[A.toBunPoint.algebra] M}

omit [IsAlgClosed k] [CharZero k] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Coalgebra.IsCocomm k H] [IsSmoothProjectiveCurve X.hom] in
/-- A map killing the image of the first map and sending those of the others into the range of
`r₀` and `r₁` kills the whole image modulo this range. -/
theorem range_coprod_coprod_le_ker {R E₀ E₁ E₂ F M₀ M₁ M : Type u} [CommRing R] [AddCommGroup E₀]
    [Module R E₀] [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂] [AddCommGroup F]
    [Module R F] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M]
    [Module R M] (d : E₂ →ₗ[R] F) (f₀ : E₀ →ₗ[R] F) (f₁ : E₁ →ₗ[R] F) (r₀ : M₀ →ₗ[R] M)
    (r₁ : M₁ →ₗ[R] M) (π : F →ₗ[R] M) (π₀ : E₀ → M₀) (π₁ : E₁ → M₁)
    (hd : LinearMap.range d ≤ LinearMap.ker π) (h₀ : ∀ y, π (f₀ y) = r₀ (π₀ y))
    (h₁ : ∀ y, π (f₁ y) = r₁ (π₁ y)) :
    LinearMap.range (d.coprod (-(f₀.coprod (-f₁)))) ≤
      LinearMap.ker ((LinearMap.range (r₀.coprod r₁)).mkQ ∘ₗ π) := by
  rw [LinearMap.range_coprod, LinearMap.range_neg, LinearMap.range_coprod, LinearMap.range_neg,
    LinearMap.ker_comp, Submodule.ker_mkQ]
  refine sup_le (fun x hx => ?_) (sup_le ?_ ?_)
  · rw [Submodule.mem_comap, LinearMap.mem_ker.1 (hd hx)]
    exact Submodule.zero_mem _
  · rintro _ ⟨y, rfl⟩
    exact ⟨(π₀ y, 0), by simp [h₀]⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨(0, π₁ y), by simp [h₁]⟩

/-- The quotient of the classes on the intersection by those of the two charts is generated by
one class. -/
theorem exists_chartQuotient_generator
    (b : Module.Basis (Fin 1) k (HopfAlgebra.PointDerivation k H))
    (hA : IsField A.toBunPoint.algebra)
    (hπ : Function.Surjective π) (hπk : LinearMap.range
      ((A.covariantDerivative (HopfAlgebra.adjointComodule k H)).hom.app
        (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom ≤ LinearMap.ker π)
    (hπr₀ : ∀ y, π ((formsTerm A (HopfAlgebra.adjointComodule k H)).obj.map
      (homOfLE (inf_le_left : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₀ (π₀ y))
    (hπr₁ : ∀ y, π ((formsTerm A (HopfAlgebra.adjointComodule k H)).obj.map
      (homOfLE (inf_le_right : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₁ (π₁ y)) :
    ∃ m₀ : M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom), ∀ m, ∃ c : A.toBunPoint.algebra,
      m = c • m₀ := by
  let K := A.toBunPoint.algebra
  let V := HopfAlgebra.adjointComodule k H
  let N := LinearMap.range (r₀.hom.coprod r₁.hom)
  have hle : LinearMap.range (chartSecond (A.covariantDerivative V) (chartPreimage A C.U₀)
      (chartPreimage A C.U₁)) ≤ LinearMap.ker (N.mkQ ∘ₗ π) :=
    range_coprod_coprod_le_ker _ _ _ r₀.hom r₁.hom π π₀ π₁ hπk hπr₀ hπr₁
  obtain ⟨q, hq⟩ := exists_overlapClass_generator b C A hA
  let e := chartClassesEquiv A.connection (A := CommRingCat.of K) (𝟙 _) V (chartPreimage A C.U₀)
    (chartPreimage A C.U₁)
  let p := (Submodule.liftQ _ (N.mkQ ∘ₗ π) hle) ∘ₗ e.symm.toLinearMap
  have hs : Function.Surjective ((LinearMap.range (chartSecond (A.covariantDerivative V)
      (chartPreimage A C.U₀) (chartPreimage A C.U₁))).liftQ (N.mkQ ∘ₗ π) hle) := by
    rw [← LinearMap.range_eq_top, Submodule.range_liftQ, LinearMap.range_eq_top]
    exact N.mkQ_surjective.comp hπ
  have hp : Function.Surjective p := hs.comp e.symm.surjective
  have hq' : ∀ m : M ⧸ N, ∃ c : K, m = c • p q := fun m => by
    obtain ⟨x, rfl⟩ := hp m
    obtain ⟨c, rfl⟩ := hq x
    exact ⟨c, p.map_smul c q⟩
  exact ⟨p q, hq'⟩

omit [Coalgebra.IsCocomm k H] in
/-- The components over suspended spaces are the maps out of the dual of this quotient. -/
theorem hasLinearComponents_suspended_of_chartComponents
    (hη : IsClassifyingStack k H η) (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (hA : IsField A.toBunPoint.algebra)
    (hσ : (localSystems X Z).proj.app _ σ = CotangentSpacePoint.pointVertex A.toBunPoint.algebra)
    (hσ₀ : (precomp (chartDeRhamMap C.ι₀) Z.obj).left.app _ σ = σ₀)
    (hσ₁ : (precomp (chartDeRhamMap C.ι₁) Z.obj).left.app _ σ = σ₁)
    (ha : (precomp (chartDeRhamMap (chartInl C)) Z.obj).left.app _ σ₀ = σ₀₁)
    (hb : (precomp (chartDeRhamMap (chartInr C)) Z.obj).left.app _ σ₁ = σ₀₁)
    (hX : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀))
    (hU : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁))
    (hW : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁))
    {φ₀ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M₀ E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ₁ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M₁ E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    (hφ : IsTensorComponents (constModules A.toBunPoint.algebra) M φ)
    (hr₀ : IsTensorComponentsMap (deformationsMap _ ha) r₀ φ₀ φ)
    (hr₁ : IsTensorComponentsMap (deformationsMap _ hb) r₁ φ₁ φ)
    [Module.Finite A.toBunPoint.algebra (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom))] :
    HasLinearComponents (deformationsOver A.toBunPoint.algebra (localSystems X Z) σ)
      (suspendedModules A.toBunPoint.algebra) (ModuleCat.of A.toBunPoint.algebra
        (Module.Dual A.toBunPoint.algebra (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)))) := by
  have := h₀.1
  have := h₁.1
  have (R : Type u) [CommRing R] [Algebra k R] :
      IsSeparated ((Spec (.of R)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))
  have := locallyOfFiniteType_of_isCoordinateChart h₀
  have := locallyOfFiniteType_of_isCoordinateChart h₁
  exact hasLinearComponents_suspended_localSystems C.isPullback_ι C.range_ι_union hη
    (fun n hn => injectiveOnShift_localSystems_of_isCoordinateChart hη h₀ hn)
    (fun n hn => injectiveOnShift_localSystems_of_isCoordinateChart hη h₁ hn)
    hσ₀ hσ₁ ha hb hσ hA hX hU hW hφ hr₀ hr₁

/-- **Linear components with one generator from the components on the charts.** -/
theorem exists_linearComponents_of_chartComponents
    (b : Module.Basis (Fin 1) k (HopfAlgebra.PointDerivation k H))
    (hη : IsClassifyingStack k H η) (h₀ : IsCoordinateChart C.ι₀) (h₁ : IsCoordinateChart C.ι₁)
    (hA : IsField A.toBunPoint.algebra)
    (hσ : (localSystems X Z).proj.app _ σ = CotangentSpacePoint.pointVertex A.toBunPoint.algebra)
    (hσ₀ : (precomp (chartDeRhamMap C.ι₀) Z.obj).left.app _ σ = σ₀)
    (hσ₁ : (precomp (chartDeRhamMap C.ι₁) Z.obj).left.app _ σ = σ₁)
    (ha : (precomp (chartDeRhamMap (chartInl C)) Z.obj).left.app _ σ₀ = σ₀₁)
    (hb : (precomp (chartDeRhamMap (chartInr C)) Z.obj).left.app _ σ₁ = σ₀₁)
    (hX : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀))
    (hU : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁))
    (hW : IsLocalOverModules (deformationsOver A.toBunPoint.algebra
      (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁))
    (hπ : Function.Surjective π) (hπk : LinearMap.range
      ((A.covariantDerivative (HopfAlgebra.adjointComodule k H)).hom.app
        (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom ≤ LinearMap.ker π)
    (hπr₀ : ∀ y, π ((formsTerm A (HopfAlgebra.adjointComodule k H)).obj.map
      (homOfLE (inf_le_left : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₀ (π₀ y))
    (hπr₁ : ∀ y, π ((formsTerm A (HopfAlgebra.adjointComodule k H)).obj.map
      (homOfLE (inf_le_right : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₁ (π₁ y))
    {φ₀ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M₀ E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k))) Z) σ₀)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ₁ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M₁ E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k))) Z) σ₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    {φ : ∀ E : ModuleCat.{u} A.toBunPoint.algebra, TensorProduct A.toBunPoint.algebra M E ≃
      SSet.π₀ (objectFibre (deformationsOver A.toBunPoint.algebra
        (localSystems ((Spec (.of C.toTwoChartCurve.A)).asOver (Spec (.of k))) Z) σ₀₁)
          ((constModules A.toBunPoint.algebra).obj E))}
    (hφ : IsTensorComponents (constModules A.toBunPoint.algebra) M φ)
    (hr₀ : IsTensorComponentsMap (deformationsMap _ ha) r₀ φ₀ φ)
    (hr₁ : IsTensorComponentsMap (deformationsMap _ hb) r₁ φ₁ φ) :
    ∃ (L : ModuleCat.{u} A.toBunPoint.algebra) (l₀ : L),
      HasLinearComponents (deformationsOver A.toBunPoint.algebra (localSystems X Z) σ)
          (suspendedModules A.toBunPoint.algebra) L ∧
        ∀ l : L, ∃ c : A.toBunPoint.algebra, l = c • l₀ := by
  obtain ⟨m₀, hm₀⟩ := exists_chartQuotient_generator b hA hπ hπk hπr₀ hπr₁
  have : Module.Finite A.toBunPoint.algebra (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)) :=
    ⟨⟨{m₀}, by
      rw [Finset.coe_singleton, eq_top_iff]
      exact fun m _ => Submodule.mem_span_singleton.2 ((hm₀ m).imp fun _ h => h.symm)⟩⟩
  obtain ⟨l₀, hl₀⟩ := exists_dual_generator hA hm₀
  exact ⟨_, l₀, hasLinearComponents_suspended_of_chartComponents hη h₀ h₁ hA hσ hσ₀ hσ₁ ha hb
    hX hU hW hφ hr₀ hr₁, hl₀⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
