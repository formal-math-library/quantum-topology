import Canon.Lemmas.ClassicalLanglands.BunUnipotent.SectionMaps
import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.SatakeTheory.VacuumChart.BorelMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.FaithfulRoots
import Canon.Lemmas.SatakeTheory.VacuumChart.Slice
import Canon.Lemmas.SatakeTheory.VacuumChart.TorusPart

/-!
# Maps of bundles preserve the reductions to `B`

If the line bundles of a torus bundle have no maps that lower the degrees, the maps of the
`G`-bundles of two points of `Bun_{N,F}` preserve their reductions to the Borel subgroup.

## Main definition

* `SatakeTheory.CoarseFunctor.swapPoints`: points on a chart times the spectrum of an algebra.

## Main results

* `SatakeTheory.CoarseFunctor.exists_algHom_of_hom`: maps of bundles in transitions.
* `SatakeTheory.CoarseFunctor.preservesBorel`
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open AlgebraicGeometry.SplitTorus LanglandsStatement LanglandsTheory ClassicalLanglands.CurveBridge
open BeilinsonDrinfeldGrassmannian (IsBaseChange)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open WithConv (toConv)
open scoped MonObj TensorProduct

universe u

namespace SatakeTheory.CoarseFunctor

section Swap

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Points of a group on a chart times the spectrum of an algebra, with the factors exchanged. -/
def swapPoints (H : Type u) [CommRing H] [HopfAlgebra k H] (R A : CommAlgCat.{u} k) :
    (affineBase ((chartFunctor R).obj A) ⟶ (Spec (.of H)).asOver (Spec (.of k))) ≃*
      Points k H (A ⊗[k] R) :=
  testPointsEquiv (R := (chartFunctor R).obj A) (Algebra.TensorProduct.comm k R A)

/-- Restriction to smaller charts. -/
theorem swapPoints_chartMap {R R' : CommAlgCat.{u} k} (i : R ⟶ R') (A : CommAlgCat.{u} k)
    (q : affineBase ((chartFunctor R).obj A) ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    swapPoints H R' A (affineMap ((chartMap i).app A) ≫ q) =
      pointsMap k H (Algebra.TensorProduct.map (.id k A) i.hom) (swapPoints H R A q) := by
  refine testPointsEquiv_comp (f := (chartMap i).app A) (fun r ↦ ?_) q
  exact DFunLike.congr_fun (Algebra.TensorProduct.ext'
    (g := (Algebra.TensorProduct.comm k R' A : R' ⊗[k] A →ₐ[k] A ⊗[k] R').comp
      ((chartMap i).app A).hom) (h := (Algebra.TensorProduct.map (.id k A) i.hom).comp
        (Algebra.TensorProduct.comm k R A : R ⊗[k] A →ₐ[k] A ⊗[k] R)) fun _ _ ↦ rfl) r

variable [IsAlgClosed k] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {R A : CommAlgCat.{u} k}

/-- A point of the unipotent radical as a point of the group, with the factors exchanged. -/
abbrev radicalPoints (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A)) :
    Points k H (A ⊗[k] R) :=
  subgroupPoints P.radical (pointsMap k _
    (Algebra.TensorProduct.comm k R A : R ⊗[k] A →ₐ[k] A ⊗[k] R) g)

/-- The transition of a bundle induced from `B`. -/
theorem swapPoints_transition (g : Points k (H ⧸ P.radical) ((chartFunctor R).obj A))
    (t : Multiplicative Λ →* R) :
    swapPoints H R A (((radicalPoint _ g ≫ P.radicalInclusion) *
        ((affineMap (chartLeft R A) ≫ charPoint t) ≫ P.torusInclusion)) ≫ P.borelInclusion) =
      radicalPoints P g * torusPoint (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
        ((Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R).toMonoidHom.comp t) := by
  have h (w : Points k H ((chartFunctor R).obj A)) :
      swapPoints H R A (Generators.specPointsEquiv _ w) =
        pointsMap k H (Algebra.TensorProduct.comm k R A : R ⊗[k] A →ₐ[k] A ⊗[k] R) w :=
    (testPointsEquiv_algHomEquivSpec (R := (chartFunctor R).obj A)
      (Algebra.TensorProduct.comm k R A) (pointHom w)).trans (Units.ext rfl)
  rw [affineMap_charPoint, MonObj.mul_comp, Category.assoc, Category.assoc,
    radicalPoint_borelInclusion, charPoint_borelInclusion, ← map_mul, h, map_mul,
    pointsMap_torusPoint]
  rfl

/-- Points that kill the ideal of the Borel subgroup lie in it. -/
theorem exists_comp_borelInclusion
    {q : affineBase ((chartFunctor R).obj A) ⟶ P.ambientGroup}
    (hq : ∀ a ∈ P.borel, pointHom (swapPoints H R A q) a = 0) :
    ∃ b : _ ⟶ P.borelGroup, b ≫ P.borelInclusion = q := by
  obtain ⟨p, rfl⟩ : ∃ p : H →ₐ[k] (chartFunctor R).obj A, algHomEquivSpec p = q :=
    algHomEquivSpec.surjective q
  have hp : ∀ a ∈ P.borel, p a = 0 := fun a ha ↦ by
    have h := hq a ha
    rw [swapPoints, testPointsEquiv_algHomEquivSpec] at h
    exact (Algebra.TensorProduct.comm k R A).injective (h.trans (map_zero _).symm)
  exact ⟨algHomEquivSpec (Ideal.Quotient.liftₐ P.borel p hp),
    (algHomEquivSpec_comp (Ideal.Quotient.liftₐ P.borel p hp) (Ideal.Quotient.mkₐ k P.borel)).symm⟩

/-- Two points on the charts that are related by the transitions of bundles induced from `B`, as
maps of algebras. -/
theorem exists_algHom_of_transition {C : TwoChartCurve k} {t : Multiplicative Λ →* C.A}
    {g g' : Points k (H ⧸ P.radical) ((chartFunctor (.of k C.A)).obj A)}
    {q₀ : affineBase ((chartFunctor (.of k C.A₀)).obj A) ⟶ P.ambientGroup}
    {q₁ : affineBase ((chartFunctor (.of k C.A₁)).obj A) ⟶ P.ambientGroup}
    (h : (affineMap ((chartMap (CommAlgCat.ofHom C.i₀)).app A) ≫ q₀) *
        (((radicalPoint _ g' ≫ P.radicalInclusion) *
          ((affineMap (chartLeft (.of k C.A) A) ≫ charPoint t) ≫ P.torusInclusion)) ≫
            P.borelInclusion) =
      (((radicalPoint _ g ≫ P.radicalInclusion) *
        ((affineMap (chartLeft (.of k C.A) A) ≫ charPoint t) ≫ P.torusInclusion)) ≫
          P.borelInclusion) * (affineMap ((chartMap (CommAlgCat.ofHom C.i₁)).app A) ≫ q₁)) :
    ∃ (p₀ : H →ₐ[k] A ⊗[k] C.A₀) (p₁ : H →ₐ[k] A ⊗[k] C.A₁),
      toConv (((C.res₀ A).restrictScalars k).comp p₀) * (toConv (pointHom (radicalPoints P g')) *
        toConv ((Algebra.TensorProduct.includeRight.comp (AddMonoidAlgebra.lift k C.A Λ t)).comp
          (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) =
      toConv (pointHom (radicalPoints P g)) *
        toConv ((Algebra.TensorProduct.includeRight.comp (AddMonoidAlgebra.lift k C.A Λ t)).comp
          (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) *
        toConv (((C.res₁ A).restrictScalars k).comp p₁) ∧
      ((∀ b ∈ P.borel, p₀ b = 0 ∧ p₁ b = 0) →
        (∃ b, b ≫ P.borelInclusion = q₀) ∧ ∃ b, b ≫ P.borelInclusion = q₁) := by
  have h₁ := congrArg (swapPoints H (.of k C.A) A) h
  rw [map_mul, map_mul, swapPoints_transition, swapPoints_transition, swapPoints_chartMap,
    swapPoints_chartMap] at h₁
  have ht : Algebra.TensorProduct.includeRight.comp (AddMonoidAlgebra.lift k C.A Λ t) =
      AddMonoidAlgebra.lift k (A ⊗[k] C.A) Λ
        ((Algebra.TensorProduct.includeRight : C.A →ₐ[k] A ⊗[k] C.A).toMonoidHom.comp t) :=
    AddMonoidAlgebra.algHom_ext (fun _ ↦ by simp) (Subsingleton.elim _ _)
  refine ⟨pointHom (swapPoints H (.of k C.A₀) A q₀), pointHom (swapPoints H (.of k C.A₁) A q₁),
    by rw [ht]; exact congrArg Units.val h₁, fun hB ↦ ?_⟩
  exact ⟨exists_comp_borelInclusion P fun b hb ↦ (hB b hb).1,
    exists_comp_borelInclusion P fun b hb ↦ (hB b hb).2⟩

end Swap

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Maps of bundles induced from `B` in transitions**: pairs of points of the group, which are in
`B` only if the map preserves the reductions to `B`. -/
theorem exists_algHom_of_hom {P : BorelTorus k H Λ}
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} (D : TwoChartCover X.hom)
    (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
      (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
    {y y' : BunUnipotentPoint P X F} (f : y.groupPoint ⟶ y'.groupPoint)
    {g : Points k (H ⧸ P.radical) ((chartFunctor (chartAlg X.hom (D.U₀ ⊓ D.U₁))).obj
      y.borel.algebra)} {x₀ x₁} (hy : (c.frame y.borel.algebra).IsTransition (borelProjection r)
        P.torusInclusion P.radicalInclusion y.borel.torsor y.toFixed x₀ x₁ (radicalPoint _ g))
    {g' : Points k (H ⧸ P.radical) ((chartFunctor (chartAlg X.hom (D.U₀ ⊓ D.U₁))).obj
      y'.borel.algebra)} {x₀' x₁'} (hy' : (c.frame y'.borel.algebra).IsTransition (borelProjection r)
        P.torusInclusion P.radicalInclusion y'.borel.torsor y'.toFixed x₀' x₁' (radicalPoint _ g')) :
    ∃ (p₀ : H →ₐ[k] y'.borel.algebra ⊗[k] D.toTwoChartCurve.A₀)
      (p₁ : H →ₐ[k] y'.borel.algebra ⊗[k] D.toTwoChartCurve.A₁),
      toConv (((D.toTwoChartCurve.res₀ y'.borel.algebra).restrictScalars k).comp p₀) *
        (toConv (pointHom (radicalPoints P g') :
          H →ₐ[k] y'.borel.algebra ⊗[k] D.toTwoChartCurve.A) *
          toConv ((Algebra.TensorProduct.includeRight.comp
            (AddMonoidAlgebra.lift k D.toTwoChartCurve.A Λ c.point)).comp
              (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) =
      toConv (pointHom (radicalPoints P (pointsMap k _ ((chartFunctor _).map f.map).hom g)) :
          H →ₐ[k] y'.borel.algebra ⊗[k] D.toTwoChartCurve.A) *
        toConv ((Algebra.TensorProduct.includeRight.comp
          (AddMonoidAlgebra.lift k D.toTwoChartCurve.A Λ c.point)).comp
            (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) *
        toConv (((D.toTwoChartCurve.res₁ y'.borel.algebra).restrictScalars k).comp p₁) ∧
      ((∀ b ∈ P.borel, p₀ b = 0 ∧ p₁ b = 0) → BunUnipotentPoint.PreservesBorel f) := by
  have hv : IsBaseChange y'.group y.group _ f.torsor.hom := ⟨f.torsor.isPullback, f.torsor.act_hom⟩
  let m := c.frameMap f.map
  have hw {z : BunUnipotentPoint P X F} : z.toGroup ≫ z.group.proj =
      z.borel.torsor.proj := z.inducesGroup.comp_proj.trans (Category.comp_id _)
  have hact {z : BunUnipotentPoint P X F} {S : Over (Spec (CommRingCat.of k))}
      (x : S ⟶ z.borel.torsor.tot) (b : S ⟶ P.borelGroup) :
      (lift x b ≫ z.borel.torsor.act) ≫ z.toGroup =
        lift (x ≫ z.toGroup) (b ≫ P.borelInclusion) ≫ z.group.act := by
    rw [Category.assoc, z.inducesGroup.equivariant, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  have hproj {V V' : Over (Spec (CommRingCat.of k))} {n : V' ⟶ V} {j : V ⟶ _} {j' : V' ⟶ _}
      (hn : n ≫ j = j' ≫ (X ◁ affineMap f.map)) {x : V ⟶ y.borel.torsor.tot}
      {x' : V' ⟶ y'.borel.torsor.tot} (hx : x ≫ y.borel.torsor.proj = j)
      (hx' : x' ≫ y'.borel.torsor.proj = j') :
      (n ≫ x ≫ y.toGroup) ≫ y.group.proj =
        ((x' ≫ y'.toGroup) ≫ f.torsor.hom) ≫ y.group.proj := by
    rw [Category.assoc, Category.assoc, hw, hx, hn, Category.assoc, hv.isPullback.w, Category.assoc,
      reassoc_of% (hw (z := y')), reassoc_of% hx']
  -- the map is a pair of points of the group
  obtain ⟨q₀, q₁, hq₀, hq₁, h⟩ := SchemeTorsor.exists_points_of_isBaseChange hv m.res₀_map
    m.res₁_map (s₀ := x₀ ≫ y.toGroup) (s₁ := x₁ ≫ y.toGroup)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y.toGroup) hy.transition).trans
      ((hact _ _).trans (congrArg (lift · _ ≫ _) (Category.assoc _ _ _)))))
    (s₀' := x₀' ≫ y'.toGroup) (s₁' := x₁' ≫ y'.toGroup)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y'.toGroup) hy'.transition).trans
      ((hact _ _).trans (congrArg (lift · _ ≫ _) (Category.assoc _ _ _)))))
    (hproj m.map₀_incl hy.lift₀_proj hy'.lift₀_proj)
    (hproj m.map₁_incl hy.lift₁_proj hy'.lift₁_proj)
  rw [← Category.assoc m.mapOverlap, MonObj.comp_mul, ← Category.assoc, ← Category.assoc,
    m.map_point, affineMap_radicalPoint] at h
  obtain ⟨p₀, p₁, hp, hB⟩ := exists_algHom_of_transition P (C := D.toTwoChartCurve)
    (A := y'.borel.algebra) (q₀ := q₀) (q₁ := q₁) h
  refine ⟨p₀, p₁, hp, fun h' ↦ ?_⟩
  obtain ⟨⟨b₀, rfl⟩, b₁, rfl⟩ := hB h'
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  have := y.mono_toGroup
  obtain ⟨u, hu, huw⟩ := SchemeTorsor.exists_isBaseChange_of_sections hv
    (z₀ := lift (m.map₀ ≫ x₀) b₀ ≫ y.borel.torsor.act)
    (z₁ := lift (m.map₁ ≫ x₁) b₁ ≫ y.borel.torsor.act) y.inducesGroup.equivariant hw
    y'.inducesGroup.equivariant hw (c.frame y'.borel.algebra).isPullback
    (c.frame y'.borel.algebra).isOpenPair hy'.lift₀_proj hy'.lift₁_proj hy'.transition
    ((hact _ _).trans ((congrArg (lift · _ ≫ _) (Category.assoc _ _ _)).trans (hq₀.trans
      (Category.assoc _ _ _))))
    ((hact _ _).trans ((congrArg (lift · _ ≫ _) (Category.assoc _ _ _)).trans (hq₁.trans
      (Category.assoc _ _ _))))
  exact ⟨⟨f.map, ⟨u, hu.isPullback, hu.act⟩⟩, rfl, huw⟩

/-- **All maps preserve the reductions to `B`** if the lines of the torus bundle have no maps that
lower the degrees. -/
theorem preservesBorel [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
    {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} (D : TwoChartCover X.hom)
    (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
      (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
    {deg : Λ →+ ℤ} (hpos : ∀ α ∈ P.positiveRoots, 0 < deg α)
    (hneg : ∀ χ, deg χ < 0 → LinearMap.ker (lineDifference (CommAlgCat.ofHom D.toTwoChartCurve.i₀)
      (CommAlgCat.ofHom D.toTwoChartCurve.i₁) (overlapPoint D c (Multiplicative.ofAdd χ))) = ⊥)
    {y y' : BunUnipotentPoint P.toBorelTorus X F} (f : y.groupPoint ⟶ y'.groupPoint) :
    BunUnipotentPoint.PreservesBorel f := by
  classical
  obtain ⟨_, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction hinj hA
  obtain ⟨g, x₀, x₁, hy⟩ := exists_transition_point hA hinj hρ c y.fixed
  obtain ⟨g', x₀', x₁', hy'⟩ := exists_transition_point hA hinj hρ c y'.fixed
  obtain ⟨p₀, p₁, h, hf⟩ := exists_algHom_of_hom D c f hy hy'
  obtain ⟨τ, n₀, n₁, hn₀, hn₁, e₀, e₁⟩ := exists_torusPart_of_transition hG P.toBorelTorus hpos hneg
    (fun a ha ↦ subgroupPoints_vanish P.radical _ ha)
    (fun a ha ↦ subgroupPoints_vanish P.radical _ ha) h
  -- products of points of the radical and of the torus are points of `B`
  have hB {R : Type u} [CommRing R] [Algebra k R] {p n : H →ₐ[k] y'.borel.algebra ⊗[k] R}
      (hn : ∀ a ∈ P.radical, n a = 0) (e : toConv p = toConv n * toConv
        ((Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k y'.borel.algebra Λ τ)).comp
          (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) (a) (ha : a ∈ P.borel) : p a = 0 := by
    let j : AddMonoidAlgebra k Λ →ₐ[k] y'.borel.algebra ⊗[k] R :=
      Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k y'.borel.algebra Λ τ)
    obtain ⟨v, hv⟩ := exists_subgroupPoints_eq P.borel (g := Points.ofAlgHom k H n)
      fun a ha ↦ hn a (P.isUnipotentRadical.1.1 ha)
    obtain ⟨v', hv'⟩ := exists_subgroupPoints_eq P.borel (g := Points.ofAlgHom k H
      (j.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ))) fun a ha ↦
        (congrArg j (P.borel_le_ker_torus ha)).trans (map_zero j)
    have hp : subgroupPoints P.borel (v * v') = Points.ofAlgHom k H p := by
      rw [map_mul, hv, hv']
      exact Units.ext e.symm
    exact (congrArg (fun g ↦ pointHom g a) hp).symm.trans (subgroupPoints_vanish P.borel _ ha)
  exact hf fun b hb ↦ ⟨hB hn₀ e₀ b hb, hB hn₁ e₁ b hb⟩

end SatakeTheory.CoarseFunctor
