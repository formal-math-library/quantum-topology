/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveRight
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.Graph.RightActionSmooth
import Canon.Lemmas.SatakeTheory.LoopCoproduct.Retractions

/-!
# Cup products over the base point

On the loops `g` times the base point `Λ₀` of the affine Grassmannian the multiplication
`(g, h Λ₀) ↦ g h Λ₀` and the projection `(g, h Λ₀) ↦ g Λ₀` agree. So the inverse images of one class
along them have the same cup products with the classes of a module on that slice: both maps lift to
the pairs `(g, h)` of loops, where they come from the product `g h` and from `g`, two retractions of
the slice `h = 1`.

## Main definitions

* `SatakeTheory.identityGraph`: the graph of the identity.
* `SatakeTheory.moveBase`: the base point moved by a graph.

## Main results

* `SatakeTheory.IsFamilyCup.of_basePoint`: the cup products agree over the base point.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
  DerivedCategory TopologicalSpace

noncomputable section

namespace SatakeTheory

attribute [local instance] ClassicalLanglands.smooth_rationalPoint smooth_graphAmbient
  isIso_graphLattice_zero

section Over

variable {k : Type u} [Field k] {X Y Z T : Over (Spec (CommRingCat.of k))}

/-- A map of the second factor moves the section over a point. -/
theorem baseSection_map [IsIso T.hom] (e : T ⟶ Y) (f : Y ⟶ Z) :
    baseSection (X := X) e ≫ prod.map (𝟙 X) f = baseSection (e ≫ f) := by
  rw [prod.lift_map, Category.comp_id, Category.assoc]

/-- A map of the second factor does not change what depends on the first. -/
theorem prod_map_id_fst_comp (f : Y ⟶ Z) (g : X ⟶ T) :
    prod.map (𝟙 X) f ≫ prod.fst ≫ g = prod.fst ≫ g := by
  rw [prod.map_fst_assoc, Category.id_comp]

end Over

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {a b c : ℕ}

/-- The graph of the identity is a unit on the right. -/
theorem lift_translationGraph_one_right {K : Type u} [CommRing K] [Algebra k K]
    (hone : ∀ j, ∃ D : Matrix (ρ.Slots j a) (ρ.Slots j a) K, 1 * D = 1)
    {X : Over (Spec (CommRingCat.of k))} (p : X ⟶ baseOver k K) (g : X ⟶ graphAmbient ρ a b) :
    prod.lift g (p ≫ translationGraph ρ (fun _ => 1) hone) ≫ graphComp ρ a a b = g := by
  refine graphAmbient_hom_ext ρ fun j => ?_
  rw [Category.assoc, graphComp_proj, prod.lift_map_assoc, Category.assoc, translationGraph_proj]
  exact lift_compHom_one_right p _ (hone j)

variable (b) in
/-- The graph of the identity of the window. -/
def identityGraph : baseOver k k ⟶ graphAmbient ρ b b :=
  translationGraph ρ (fun _ => 1) fun _ => ⟨1, one_mul 1⟩

variable [IsIso (baseOver k k).hom]

variable (c) in
/-- Composition with the identity. -/
theorem baseSection_identityGraph :
    baseSection (X := graphAmbient ρ b c) (identityGraph ρ b) ≫ graphComp ρ b b c = 𝟙 _ :=
  lift_translationGraph_one_right ρ _ _ _

variable (e : baseOver k k ⟶ graphAmbient ρ 0 b)

/-- The graph of level zero over the base point moved by a graph. -/
def moveBase : graphAmbient ρ b b ⟶ graphAmbient ρ 0 b :=
  baseSection (X := graphAmbient ρ b b) e ≫ graphComp ρ 0 b b

theorem identityGraph_moveBase : identityGraph ρ b ≫ moveBase ρ e = e := by
  have h₁ : identityGraph ρ b ≫ toBaseHom = 𝟙 (baseOver k k) :=
    Over.OverMorphism.ext (by simp [toBaseHom])
  have h : identityGraph ρ b ≫ baseSection (X := graphAmbient ρ b b) e =
      prod.lift (𝟙 _ ≫ identityGraph ρ b) e := by
    rw [prod.comp_lift, Category.comp_id, Category.id_comp, ← Category.assoc, h₁, Category.id_comp]
  rw [moveBase, ← Category.assoc, h]
  exact lift_translationGraph_one ρ _ _ _

/-- The point over the identity moves to the base point. -/
theorem baseSection_map_moveBase :
    baseSection (X := graphAmbient ρ b c) (identityGraph ρ b) ≫ prod.map (𝟙 _) (moveBase ρ e) =
      baseSection e :=
  (baseSection_map _ _).trans (congrArg _ (identityGraph_moveBase ρ e))

/-- A product moved by the lattice of a graph is the lattice of the composite. -/
theorem map_moveBase_graphComp (he : e ≫ graphLattice ρ 0 b = ρ.loopPoint b 1) :
    prod.map (𝟙 (graphAmbient ρ b c)) (moveBase ρ e) ≫ graphComp ρ 0 b c ≫ graphLattice ρ 0 c =
      graphComp ρ b b c ≫ graphLattice ρ b c := by
  rw [graphComp_lattice, graphComp_lattice, prod.map_map_assoc, Category.comp_id, moveBase,
    Category.assoc, baseSection_graphComp_graphLattice ρ e he]

/-- Moving the base point is smooth. -/
theorem smooth_moveBase (he : e ≫ graphLattice ρ 0 b = ρ.loopPoint b 1) :
    Smooth (moveBase ρ e).left := by
  have h : moveBase ρ e = graphLattice ρ b b ≫ inv (graphLattice ρ 0 b) := by
    rw [IsIso.eq_comp_inv, moveBase, Category.assoc, baseSection_graphComp_graphLattice ρ e he]
  have := smooth_graphLattice ρ b b
  have : IsIso (inv (graphLattice ρ 0 b)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (inv (graphLattice ρ 0 b))))
  rw [h]
  exact inferInstanceAs (Smooth ((graphLattice ρ b b).left ≫ (inv (graphLattice ρ 0 b)).left))

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback smooth_prod
  MatrixRealisation.smooth_latticeAmbient smooth_graphLattice smooth_graphComp

section Section

variable {X Z : Over (Spec (CommRingCat.of k))} (hX : smoothSeparated k X)
  (hZ : smoothSeparated k Z) (e : baseOver k k ⟶ Z) [Smooth X.hom] [Smooth Z.hom]

include hX hZ in
/-- The section over a rational point is a closed immersion of constant codimension. -/
theorem isClosedImmersion_baseSection_left :
    IsClosedImmersion (baseSection (X := X) e).left ∧ ∃ d, ∀ n,
      dimensionLocus X n ≤ (baseSection (X := X) e).left ⁻¹ᵁ dimensionLocus (X ⨯ Z) (n + d) := by
  let e' : (⟨baseOver k k, smoothSeparated_baseOver k⟩ : SmoothVariety k) ⟶ ⟨Z, hZ⟩ :=
    ObjectProperty.homMk e
  have := hZ.2.1
  have : IsClosedImmersion (e.left ≫ Z.hom) := by rw [Over.w]; infer_instance
  have : IsClosedImmersion (toSchemeHom e') := IsClosedImmersion.of_comp e.left Z.hom
  have : IsIso (⟨baseOver k k, smoothSeparated_baseOver k⟩ : SmoothVariety k).obj.hom := ‹_›
  refine ⟨isClosedImmersion_baseSection (X := ⟨X, hX⟩) e', ?_⟩
  obtain ⟨d, -, hd⟩ := exists_dimension_baseSection (X := ⟨X, hX⟩) e'
  refine ⟨d, fun n x hx => ?_⟩
  obtain ⟨m, hm⟩ := exists_mem_dimensionLocus (X := X ⨯ Z) ((baseSection (X := X) e).left x)
  have h := hd (n, m) fun h0 => (h0.le ⟨hx, hm⟩ : x ∈ (⊥ : X.left.Opens))
  obtain rfl : m = n + d := by dsimp only at h; omega
  exact hm

/-- The section over a rational point lies in one part of a product with a smooth map. -/
theorem exists_range_baseSection_subset {Z' : Over (Spec (CommRingCat.of k))} [Smooth Z'.hom]
    (f : Z ⟶ Z') [Smooth f.left] : ∃ d : ℕ, Set.range (baseSection (X := X) e).left ⊆
      relativeDimensionPart (prod.map (𝟙 X) f) (d : ℤ) := by
  have : Subsingleton (baseOver k k).left :=
    ((baseOver k k).hom.homeomorph).injective.subsingleton
  by_cases hne : Nonempty X.left
  · obtain ⟨x₀⟩ := hne
    let t := (toBaseHom : X ⟶ baseOver k k).left x₀
    obtain ⟨r, hr⟩ := Opens.mem_iSup.1
      ((iSup_relativeDimensionPart f).ge (Opens.mem_top (e.left t)))
    have hr0 : 0 ≤ r := by
      by_contra h
      exact (relativeDimensionPart_eq_bot_of_neg f (not_le.1 h)).le hr
    refine ⟨r.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hr0, relativeDimensionPart_prod_map_id_left]
    rintro _ ⟨x, rfl⟩
    show (prod.snd : X ⨯ Z ⟶ Z).left ((baseSection (X := X) e).left x) ∈ relativeDimensionPart f r
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_snd, Over.comp_left,
      Scheme.Hom.comp_apply, Subsingleton.elim ((toBaseHom : X ⟶ baseOver k k).left x) t]
    exact hr
  · exact ⟨0, by rintro _ ⟨x, -⟩; exact (hne ⟨x⟩).elim⟩

end Section

section Cup

attribute [local instance] smooth_prod_fst smooth_comp_left

variable [IsAlgClosed k] [CharZero k] (he : e ≫ graphLattice ρ 0 b = ρ.loopPoint b 1) {m : ℕ}
  {Z : Closeds (ρ.latticeAmbient c k).left}
  {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))}
  {t : (singleFunctor _ 0).obj (structureModule (ρ.latticeAmbient c k)) ⟶ K}
  {y : ShiftedHom ((singleFunctor _ 0).obj (structureModule (ρ.latticeAmbient c k))) K (m : ℤ)}
  {T : Closeds (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b).left}
  {L : DerivedCategory (SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)))}
  {u : (singleFunctor _ 0).obj (structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)) ⟶ L}
  {x x' : ShiftedHom ((singleFunctor _ 0).obj
    (structureModule (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b))) L (m : ℤ)}
  {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c))}

include he in
/-- **Over the base point the multiplication of loops and lattices is the projection**: the inverse
images of one class along both have the same cup products with the classes of a module there. -/
theorem IsFamilyCup.of_basePoint (ht : IsConstantComplex Z t) (hu : IsConstantComplex T u)
    (hx : IsPullbackClass (modulePullback (graphComp ρ 0 b c ≫ graphLattice ρ 0 c))
      (transferPullbackEvalIso _).inv t y u x)
    (hx' : IsPullbackClass (modulePullback (prod.fst ≫ graphLattice ρ b c))
      (transferPullbackEvalIso _).inv t y u x')
    (hT : T ≤ Z.preimage (graphComp ρ 0 b c ≫ graphLattice ρ 0 c).left.continuous)
    (hT' : T ≤ Z.preimage (prod.fst ≫ graphLattice ρ b c : _ ⟶ _).left.continuous)
    (hM : IsHolonomicDModule M) (hMT : ∀ U : (graphAmbient ρ b c).left.Opens,
      Disjoint (U : Set (graphAmbient ρ b c).left) ((baseSection e).left ⁻¹' T) → IsZeroOn M U)
    [PreservesFiniteLimits (pushforwardDModule (baseSection (X := graphAmbient ρ b c) e))]
    [PreservesFiniteColimits (pushforwardDModule (baseSection (X := graphAmbient ρ b c) e))]
    {z z' : ∀ n, Ext (structureModule _) ((pushforwardDModule (baseSection e)).obj M) n}
    (hz : IsFamilyCup u x z z') : IsFamilyCup u x' z z' := by
  have hE := smoothSeparated_graphAmbient ρ b c
  have hG := smoothSeparated_graphAmbient ρ b b
  have hG' := smoothSeparated_graphAmbient ρ 0 b
  obtain ⟨_, d, hd⟩ := isClosedImmersion_baseSection_left hE hG (identityGraph ρ b)
  obtain ⟨_, -⟩ := isClosedImmersion_baseSection_left hE hG' e
  have := smooth_moveBase ρ e he
  have : Smooth (prod.map (𝟙 (graphAmbient ρ b c)) (moveBase ρ e)).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id _ _).map (Over.forget _)).flip ‹_›
  obtain ⟨d', hd'⟩ := exists_range_baseSection_subset (X := graphAmbient ρ b c) (identityGraph ρ b)
    (moveBase ρ e)
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion
    (baseSection (X := graphAmbient ρ b c) (identityGraph ρ b))
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (baseSection (X := graphAmbient ρ b c) (identityGraph ρ b))
  have hV := smoothSeparated_prod hE hG
  have hW := smoothSeparated_prod hE hG'
  have hB := ht.inverseImage hE (ambientVariety ρ c).property (graphLattice ρ b c)
  have hu' := hu.inverseImage hV hW (prod.map (𝟙 (graphAmbient ρ b c)) (moveBase ρ e))
  have hπ := isPullbackClass_self
    (F := modulePullback (prod.map (𝟙 (graphAmbient ρ b c)) (moveBase ρ e)))
    (transferPullbackEvalIso _).inv u x
  have hπ' := isPullbackClass_self
    (F := modulePullback (prod.map (𝟙 (graphAmbient ρ b c)) (moveBase ρ e)))
    (transferPullbackEvalIso _).inv u x'
  have h' := prod_map_id_fst_comp (moveBase ρ e) (graphLattice ρ b c)
  refine IsFamilyCup.of_lift hE hV hW (baseSection_map_moveBase ρ e) hd' hu hu' hπ hπ' rfl hM hMT
    (fun z z' h => h.of_retractions hE hV (baseSection_identityGraph ρ c) (prod.lift_fst _ _) hd hB
      hu' (hx.of_square (map_moveBase_graphComp ρ e he) hπ) (hx'.of_square h' hπ')
      (preimage_le_of_square (map_moveBase_graphComp ρ e he) hT) (preimage_le_of_square h' hT') hM
      fun U hU => hMT U (by rwa [← preimage_comp_eq (baseSection_map_moveBase ρ e)])) hz

end Cup

end SatakeTheory

end
