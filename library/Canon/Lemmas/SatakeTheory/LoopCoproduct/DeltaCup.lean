/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDelta
import Canon.Lemmas.SatakeTheory.LoopCoproduct.BasePoint

/-!
# Cup products on products with delta

On the product of a module on the loops with the delta module of the affine Grassmannian, the
inverse images of a class along the multiplication `(g, h Λ₀) ↦ g h Λ₀` and along
`(g, h Λ₀) ↦ g Λ₀` have the same cup products.

## Main results

* `SatakeTheory.IsFamilyCup.of_delta`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback
  LanglandsSatake.smooth_rationalPoint smooth_graphAmbient isIso_graphLattice_zero smooth_prod
  MatrixRealisation.smooth_latticeAmbient smooth_comp_left smooth_prod_fst smooth_graphLattice
  smooth_graphComp

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {b c : ℕ}

/-- **The product of a module with delta** is its direct image along `g ↦ (g, Λ₀)`. -/
theorem exists_externalProduct_delta_iso
    {D : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hD : Nonempty (D ≅ (pushforwardDModule (ρ.loopPoint (K := k) b 1)).obj
      (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c))}
    (hM : IsHolonomicDModule M) :
    ∃ e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ graphAmbient ρ 0 b,
      e ≫ graphLattice ρ 0 b = ρ.loopPoint b 1 ∧ IsClosedImmersion e.left ∧
        haveI := isIso_rationalPoint_hom (k := k)
        Nonempty (((externalProduct _ _).obj M).obj ((graphLift ρ 0 b).obj D) ≅
          (pushforwardDModule (baseSection (X := graphAmbient ρ b c) e)).obj M) := by
  have := isIso_rationalPoint_hom (k := k)
  have := isClosedImmersion_loopPoint_one ρ b
  let e : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ graphAmbient ρ 0 b :=
    ρ.loopPoint b 1 ≫ inv (graphLattice ρ 0 b)
  have he : e ≫ graphLattice ρ 0 b = ρ.loopPoint b 1 := by simp [e]
  have : IsIso (inv (graphLattice ρ 0 b)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (inv (graphLattice ρ 0 b))))
  have hi : IsClosedImmersion e.left :=
    inferInstanceAs (IsClosedImmersion ((ρ.loopPoint b 1).left ≫ (inv (graphLattice ρ 0 b)).left))
  obtain ⟨d⟩ := hD
  obtain ⟨l⟩ := nonempty_graphLift_zero_delta_iso ρ b e he
  obtain ⟨p⟩ := nonempty_externalProduct_basePoint_iso (smoothSeparated_graphAmbient ρ b c)
    (smoothSeparated_graphAmbient ρ 0 b) (smoothSeparated_baseOver k) e
  exact ⟨e, he, hi, ⟨((externalProduct _ _).obj M).mapIso ((graphLift ρ 0 b).mapIso d ≪≫ l) ≪≫
    p.app ⟨M, hM⟩⟩⟩

/-- **On products with delta the multiplication and the projection have the same cup products.** -/
theorem IsFamilyCup.of_delta
    {D : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hD : Nonempty (D ≅ (pushforwardDModule (ρ.loopPoint (K := k) b 1)).obj
      (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj))
    {m : ℕ} {Z : Closeds (ρ.latticeAmbient c k).left}
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))}
    {t : (singleFunctor _ 0).obj (structureModule (ρ.latticeAmbient c k)) ⟶ K}
    {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (ρ.latticeAmbient c k))) K (m : ℤ)}
    (ht : IsConstantComplex Z t) {T : Closeds (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).left}
    {L : DerivedCategory (SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)))}
    {u : (singleFunctor _ 0).obj (structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)) ⟶ L}
    {x x' : ShiftedHom ((singleFunctor _ 0).obj
      (structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b))) L (m : ℤ)}
    (hu : IsConstantComplex T u)
    (hx : IsPullbackClass (modulePullback (graphComp ρ 0 b c ≫ graphLattice ρ 0 c))
      (transferPullbackEvalIso _).inv t y u x)
    (hx' : IsPullbackClass (modulePullback (prod.fst ≫ graphLattice ρ b c))
      (transferPullbackEvalIso _).inv t y u x')
    (hT : T ≤ Z.preimage (graphComp ρ 0 b c ≫ graphLattice ρ 0 c).left.continuous)
    (hT' : T ≤ Z.preimage (prod.fst ≫ graphLattice ρ b c : _ ⟶ _).left.continuous)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c))}
    (hM : IsHolonomicDModule M)
    (hMT : ∀ V : (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).left.Opens,
      Disjoint (V : Set (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).left) T →
        IsZeroOn (((externalProduct _ _).obj M).obj ((graphLift ρ 0 b).obj D)) V)
    {z z' : ∀ n, Ext (structureModule _)
      (((externalProduct _ _).obj M).obj ((graphLift ρ 0 b).obj D)) n}
    (hz : IsFamilyCup u x z z') : IsFamilyCup u x' z z' := by
  have := isIso_rationalPoint_hom (k := k)
  obtain ⟨e, he, _, ⟨i⟩⟩ := exists_externalProduct_delta_iso ρ hD hM
  obtain ⟨_, -⟩ := isClosedImmersion_baseSection_left (smoothSeparated_graphAmbient ρ b c)
    (smoothSeparated_graphAmbient ρ 0 b) e
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
    (baseSection (X := graphAmbient ρ b c) e)
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (baseSection (X := graphAmbient ρ b c) e)
  have h := (isZeroOn_pushforwardDModule_iff (baseSection (X := graphAmbient ρ b c) e) M).1
    (IsZeroOn.of_iso i (hMT T.compl disjoint_compl_left))
  have h' := (IsFamilyCup.of_basePoint ρ e he ht hu hx hx' hT hT' hM
    (fun U hU O hO => h O fun p hp => Set.disjoint_left.1 hU (hO hp)) (hz.post i.hom)).post i.inv
  have hi : ∀ w : ∀ n, Ext (structureModule _)
      (((externalProduct _ _).obj M).obj ((graphLift ρ 0 b).obj D)) n,
      gradedPost (gradedPost w i.hom) i.inv = w := fun w => by
    funext n
    simp [gradedPost]
  rwa [hi, hi] at h'

end SatakeTheory

end
