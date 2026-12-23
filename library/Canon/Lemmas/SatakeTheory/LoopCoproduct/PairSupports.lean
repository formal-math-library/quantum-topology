/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLocalZero
import Canon.Lemmas.LanglandsSatake.Convolution.SupportFunctorSections
import Canon.Lemmas.LanglandsSatake.Convolution.SupportedExchange
import Canon.Lemmas.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyLiftCut
import Canon.Lemmas.SatakeTheory.ClosedCohomology.AmbientClass
import Canon.Lemmas.SatakeTheory.LoopCoproduct.FamilyPart
import Canon.Lemmas.SatakeTheory.PairData.Fibres
import Canon.Lemmas.SatakeTheory.PairData.JetChart

/-!
# The supports of the products of the family of pairs

Let `A` and `B` be objects of level `L` of the Satake category. The lifts of `A` and `B` to windows
live on the products of loops and lattices of level `L`; the family of `A` and the lift of `B` live
on a closed subset of the family of pairs, and the fibre at a point where the roots are apart on the
products of lattices of level `L` with jets and lattices of level `L`.

## Main results

* `SatakeTheory.holonomicOn_windowPart`: the products of the lifts of two objects.
* `SatakeTheory.holonomicOn_familyPart`: those of the family of one with the lift of the other.
* `SatakeTheory.holonomicOn_splitPart`: the fibre of these where the roots are apart.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake DerivedCategory
  TopologicalSpace
open scoped Polynomial
open Polynomial (X)

noncomputable section

namespace SatakeTheory

attribute [local instance] standardDModuleDerived

variable {k : Type u} [Field k]

/-- A map `f` of the second factor takes the pairs in `S` and `f⁻¹(T)` to the pairs in `S` and `T`.
-/
theorem mem_of_map_id {X Y Z : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Z) {S : Set X.left}
    {T : Set Z.left} {x : (X ⨯ Y).left} (hS : (prod.fst : X ⨯ Y ⟶ X).left x ∈ S)
    (hT : f.left ((prod.snd : X ⨯ Y ⟶ Y).left x) ∈ T) :
    (prod.fst : X ⨯ Z ⟶ X).left ((prod.map (𝟙 X) f).left x) ∈ S ∧
      (prod.snd : X ⨯ Z ⟶ Z).left ((prod.map (𝟙 X) f).left x) ∈ T := by
  simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.map_fst, prod.map_snd,
    Category.comp_id] at hT ⊢
  exact ⟨hS, hT⟩

/-- A module on two closed subsets is on their intersection. -/
theorem isZeroOn_of_disjoint_inf {X : Over (Spec (CommRingCat.of k))}
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {S T : Closeds X.left}
    (hS : ∀ V : X.left.Opens, Disjoint (V : Set X.left) S → IsZeroOn M V)
    (hT : ∀ V : X.left.Opens, Disjoint (V : Set X.left) T → IsZeroOn M V) (V : X.left.Opens)
    (hV : Disjoint (V : Set X.left) (S ⊓ T : Closeds X.left)) : IsZeroOn M V := fun O hO =>
  isZeroOn_sup (hS S.compl disjoint_compl_left) (hT T.compl disjoint_compl_left) O fun _ hx =>
    not_and_or.1 fun h => Set.disjoint_left.1 hV (hO hx) h

variable [CharZero k]

/-- An exterior product of holonomic modules on closed subsets, as a complex on a closed subset
with the intersection of their preimages. -/
theorem holonomicOn_externalProduct {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] [Smooth (X ⨯ Y).hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) {S : Closeds X.left} {T : Closeds Y.left}
    (hS : ∀ V : X.left.Opens, Disjoint (V : Set X.left) S → IsZeroOn M V)
    (hT : ∀ V : Y.left.Opens, Disjoint (V : Set Y.left) T → IsZeroOn N V)
    {Z : Closeds (X ⨯ Y).left} (hZ : S.preimage (prod.fst : X ⨯ Y ⟶ X).left.continuous ⊓
      T.preimage (prod.snd : X ⨯ Y ⟶ Y).left.continuous ≤ Z) :
    holonomicOn (X ⨯ Y) Z ((singleFunctor _ 0).obj (((externalProduct X Y).obj M).obj N)) :=
  ⟨holonomicComplexes_of_module (isHolonomicDModule_externalProduct ‹_› hM hN),
    supportOutside_of_isZeroOn Z.isClosed fun V hV =>
      isZeroOn_externalProduct S.isClosed T.isClosed hS hT V (hV.mono_right hZ)⟩

variable [IsAlgClosed k]

/-- The sections with support on `E` of the inverse image of a module on a closed subset `T` live on
the intersection of `E` with the preimage of `T`. -/
theorem isZeroOn_homology_supportedSections {Z W : SmoothVariety k} [Smooth Z.obj.hom]
    [Smooth W.obj.hom] [QuasiCompact Z.obj.hom] (q : Z ⟶ W) (E : Closeds Z.obj.left)
    {C : SheafOfModules.{u} (differentialOperatorSheaf W.obj)} (hC : IsHolonomicDModule C)
    {T : Closeds W.obj.left}
    (hT : ∀ V : W.obj.left.Opens, Disjoint (V : Set W.obj.left) T → IsZeroOn C V) (n : ℤ)
    (V : Z.obj.left.Opens) (hV : Disjoint (V : Set Z.obj.left)
      (E ⊓ T.preimage (toSchemeHom q).continuous : Closeds Z.obj.left)) :
    IsZeroOn ((homologyFunctor _ n).obj ((derivedSupportedSections E _).obj
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj C)))) V := by
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  obtain ⟨e⟩ := nonempty_supportFunctor_iso I (Z := Z) E E.compl rfl
  let N : Hol.{u + 1} W := ⟨(singleFunctor _ 0).obj C, holonomicComplexes_single _ hC⟩
  let K := (holonomicPreservation.holPull q).obj N
  have h₁ : I.operations.vanishesOn W T.compl N :=
    (vanishesOn_single_iff I _ N hC.1.1 (Iso.refl _)).2 (hT _ disjoint_compl_left)
  have key : ∀ {U : Z.obj.left.Opens},
      I.operations.vanishesOn Z U ((supportFunctor I.operations E.compl).obj K) →
        IsZeroOn ((homologyFunctor _ n).obj ((derivedSupportedSections E _).obj
          ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj C)))) U := fun h =>
    IsZeroOn.of_iso ((homologyFunctor _ n).mapIso (e.app K))
      (isZeroOn_homology_of_vanishesOn I h n)
  have hE := key (isSupportPart_supportι I.operations E.compl K).vanishesOn
  have hq := key (vanishesOn_supportFunctor_obj I.operations (I.operations.vanishesOn_pull q h₁))
  refine isZeroOn_of_disjoint_inf (T := T.preimage (toSchemeHom q).continuous)
    (fun U hU O hO => hE O fun x hx => Set.disjoint_left.1 hU (hO hx))
    (fun U hU O hO => hq O fun x hx => ?_) V hV
  exact fun h => Set.disjoint_left.1 hU (hO hx) h

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {L N a b : ℕ}

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver

/-- The lift of a module on a closed subset lives on the graphs of loops with lattice in it. -/
theorem isZeroOn_graphLift_of_disjoint_inf
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsHolonomicDModule M) {T : Closeds (ρ.latticeAmbient b k).left}
    (hT : ∀ V : (ρ.latticeAmbient b k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient b k).left) T → IsZeroOn M V)
    (V : (graphAmbient ρ a b).left.Opens) (hV : Disjoint (V : Set (graphAmbient ρ a b).left)
      (graphLocus ρ a b ⊓ T.preimage (graphLattice ρ a b).left.continuous :
        Closeds (graphAmbient ρ a b).left)) :
    IsZeroOn ((graphLift ρ a b).obj M) V :=
  isZeroOn_homology_supportedSections (Z := graphVariety ρ a b) (W := ambientVariety ρ b)
    (ObjectProperty.homMk (graphLattice ρ a b)) (graphLocus ρ a b) hM hT _ V hV

/-- The lift in a family of a module on a closed subset `S` lives, on the closed subset of the lift,
over a closed subset with the image of `S`. -/
theorem isZeroOn_familyLift {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a)
    (hb : N + a = b) (E : Closeds (graphAmbient ρ a b ⨯ baseOver k R).left)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsHolonomicDModule M) {S : Closeds (ρ.latticeAmbient N k).left}
    (hS : ∀ V : (ρ.latticeAmbient N k).left.Opens,
      Disjoint (V : Set (ρ.latticeAmbient N k).left) S → IsZeroOn M V)
    {T : Closeds (ρ.latticeAmbient b k ⨯ baseOver k R).left}
    (hT : S.preimage (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _).left.continuous ≤
      T.preimage (familyInclusion ρ hb h f hh hhN hf hfa).left.continuous)
    (V : (graphAmbient ρ a b ⨯ baseOver k R).left.Opens)
    (hV : Disjoint (V : Set (graphAmbient ρ a b ⨯ baseOver k R).left)
      (E ⊓ T.preimage (familyLattice ρ b f hf hfa).left.continuous :
        Closeds (graphAmbient ρ a b ⨯ baseOver k R).left)) :
    IsZeroOn ((familyLift ρ h f hh hhN hf hfa hb E).obj M) V := by
  let D := parameterVariety k R
  let e : prodVariety (ambientVariety ρ N) D ⟶ prodVariety (ambientVariety ρ b) D :=
    familyInclusionMap ρ hf hfa hb h hh hhN
  let p := (prodVarietyFst (ambientVariety ρ N) D).hom
  have := (prodVariety (ambientVariety ρ N) D).property.1
  have := (prodVariety (ambientVariety ρ b) D).property.1
  obtain ⟨_, _, _⟩ := (prodVariety (graphVariety ρ a b) D).property
  have : IsClosedImmersion (familyInclusion ρ hb h f hh hhN hf hfa).left :=
    isClosedImmersion_familyInclusion ρ hb h f hh hhN hf hfa
  have : IsClosedImmersion (toSchemeHom e) := ‹_›
  have : Smooth p.left := MorphismProperty.of_isPullback
    (isPullback_prodVariety (ambientVariety ρ N) D).flip D.property.1
  rw [familyLift_obj_eq_homology]
  refine isZeroOn_homology_supportedSections (Z := prodVariety (graphVariety ρ a b) D)
    (W := prodVariety (ambientVariety ρ b) D) (ObjectProperty.homMk (familyLattice ρ b f hf hfa)) E
    (isHolonomicDModule_pushforward e (isHolonomicDModule_transferPullback p hM)) (T := T)
    (fun U hU => (isZeroOn_pushforwardDModule_iff (familyInclusion ρ hb h f hh hhN hf hfa) _).2
      fun O hO => ?_) _ V hV
  exact isZeroOn_transferPullback p hM.1.1 (hS S.compl disjoint_compl_left) O
    fun x hx hx' => Set.disjoint_left.1 hU (hO hx) (hT hx')

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {A B : ρ.SatakeCategory P}
  (hA : HasSatakeLevel ρ P A L) (hB : HasSatakeLevel ρ P B L)

include hA

/-- The members of an object of level `L` live on the lattices of level `L`. -/
theorem isZeroOn_member (hb : L ≤ b) (V : (ρ.latticeAmbient b k).left.Opens)
    (hV : Disjoint (V : Set (ρ.latticeAmbient b k).left) (levelLocus ρ L b)) :
    IsZeroOn (StableSystem.obj A.obj b) V := fun O hO =>
  (hA.2 b hb).2.isZeroOn_boundedPoints_compl O fun _ hx => Set.disjoint_left.1 hV (hO hx)

/-- The lifts of an object of level `L` to windows live on the graphs of loops with lattice of level
`L`. -/
theorem isZeroOn_windowObj (hb : L ≤ b) (V : (graphAmbient ρ a b).left.Opens)
    (hV : Disjoint (V : Set (graphAmbient ρ a b).left)
      (graphLocus ρ a b ⊓ (levelLocus ρ L b).preimage (graphLattice ρ a b).left.continuous :
        Closeds (graphAmbient ρ a b).left)) : IsZeroOn (windowObj ρ P A a b) V :=
  isZeroOn_graphLift_of_disjoint_inf ρ (hA.2 b hb).1.1 (isZeroOn_member ρ hA hb) V hV

/-- The family of an object of level `L` lives on the graphs of the torsor with lattice of level
`L`. -/
theorem isZeroOn_objectFamily [Algebra.Smooth k k[X]] (hN : L ≤ N)
    (V : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left.Opens)
    (hV : Disjoint (V : Set (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left)
      (familyTorsor ρ a (N + a) N (X : k[X]) ⊓ (familyLevel ρ L N a).preimage
        (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) (monic_rootPolynomial _ _)
          (natDegree_rootPolynomial _ _)).left.continuous :
            Closeds (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left)) :
    IsZeroOn (objectFamily ρ A N a) V :=
  isZeroOn_familyLift ρ _ _ _ _ _ _ _ _ (hA.2 N hN).1.1 (isZeroOn_member ρ hA hN)
    (T := familyLevel ρ L N a) (fun x hx => ⟨x, hx, rfl⟩) V hV

include hB

/-- **The products of the lifts of two objects of level `L`** live on the products of loops and
lattices of level `L`. -/
theorem holonomicOn_windowPart (hN : L ≤ N) (ha : L ≤ a) :
    holonomicOn (graphAmbient ρ a (N + a) ⨯ graphAmbient ρ 0 a) (windowPart ρ L N a)
      ((singleFunctor _ 0).obj (((externalProduct _ _).obj (windowObj ρ P A a (N + a))).obj
        (windowObj ρ P B 0 a))) := by
  have := smooth_graphAmbient_prod ρ a (N + a) 0 a
  have hb : L ≤ N + a := hN.trans (Nat.le_add_right N a)
  refine holonomicOn_externalProduct (isHolonomicDModule_graphLift ρ (hA.2 _ hb).1.1)
    (isHolonomicDModule_graphLift ρ (hB.2 _ ha).1.1) (isZeroOn_windowObj ρ hA hb)
    (isZeroOn_windowObj ρ hB ha) ?_
  rintro x ⟨h₁, -, h₂⟩
  obtain ⟨⟨g₁, g₂⟩, g₃⟩ := mem_of_map_id (graphLattice ρ 0 a) (S := (graphLocus ρ a (N + a) ⊓
    (levelLocus ρ L (N + a)).preimage (graphLattice ρ a (N + a)).left.continuous : Closeds _))
    (T := levelLocus ρ L a) h₁ h₂
  exact ⟨g₁, g₂, g₃⟩

/-- **The products of the family of an object of level `L` with a lift of one** live on the closed
subset of the family of pairs. -/
theorem holonomicOn_familyPart [Algebra.Smooth k k[X]] (hN : L ≤ N) (ha : L ≤ a) :
    holonomicOn ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a)
      (familyPart ρ L N a) ((singleFunctor _ 0).obj
        (((externalProduct _ _).obj (objectFamily ρ A N a)).obj (windowObj ρ P B 0 a))) := by
  have := smooth_prod_hom (smooth_graphAmbient_baseOver (R := k[X]) ρ a (N + a))
    (smooth_graphAmbient ρ 0 a)
  have h : IsHolonomicDModule (X := graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
    (objectFamily ρ A N a) := isHolonomicDModule_familyLift ρ _ _ _ _ _ _ _ _ (hA.2 N hN).1.1
  refine holonomicOn_externalProduct h (isHolonomicDModule_graphLift ρ (hB.2 _ ha).1.1)
    (isZeroOn_objectFamily ρ hA hN) (isZeroOn_windowObj ρ hB ha) ?_
  rintro x ⟨h₁, -, h₂⟩
  exact ⟨h₁, h₂⟩

/-- **The fibre of these products where the roots are apart** lives on the lattices of level `L`
with a jet, times the lattices of level `L`. -/
theorem holonomicOn_splitPart [Algebra.Smooth k (AlgebraicGeometry.JetAlgebra k H (2 * a))]
    (hN : L ≤ N) (ha : L ≤ a) :
    holonomicOn ((ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)) ⨯ graphAmbient ρ 0 a)
      (splitPart ρ L N a) ((singleFunctor _ 0).obj (((externalProduct _ _).obj
        ((modulePullback (jetFst ρ N a)).obj (StableSystem.obj A.obj N))).obj
          (windowObj ρ P B 0 a))) := by
  have : Smooth (jetFst ρ N a).left :=
    (smooth_prod_fst_snd (ambientVariety ρ N).property.1 (jetVariety k H a).property.1).1
  have : Smooth (ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a)).hom :=
    (prodVariety (ambientVariety ρ N) (jetVariety k H a)).property.1
  have := smooth_prod_hom this (smooth_graphAmbient ρ 0 a)
  have h := (hA.2 N hN).1.1
  refine holonomicOn_externalProduct (isHolonomicDModule_transferPullback (jetFst ρ N a) h)
    (isHolonomicDModule_graphLift ρ (hB.2 _ ha).1.1)
    (S := (levelLocus ρ L N).preimage (jetFst ρ N a).left.continuous) (fun V hV O hO => ?_)
    (isZeroOn_windowObj ρ hB ha) ?_
  · exact isZeroOn_transferPullback (jetFst ρ N a) h.1.1
      (isZeroOn_member ρ hA hN (levelLocus ρ L N).compl disjoint_compl_left) O
        fun x hx hx' => Set.disjoint_left.1 hV (hO hx) hx'
  · rintro x ⟨h₁, -, h₂⟩
    exact ⟨h₁, h₂⟩

end SatakeTheory

end
