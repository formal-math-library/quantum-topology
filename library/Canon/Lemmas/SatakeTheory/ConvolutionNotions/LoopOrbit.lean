/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.LiftDeltaJets
import Canon.Lemmas.LanglandsSatake.Graph.JetTorsorClosed
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.LoopTranslation

/-!
# The lift of a delta module

The graphs of the loops `g η`, `η` a jet, are a closed subvariety of the graphs, the fibre over
`g Λ₀` of the locus of the graphs of loops.  So the lift to graphs of the delta module at `g Λ₀` is
the module of functions of this orbit.

## Main definitions

* `SatakeTheory.loopOrbit`: the orbit of the graph of a loop under the jets.
* `SatakeTheory.loopPointModule`: the delta module at the lattice of a loop.

## Main results

* `SatakeTheory.isClosedImmersion_loopOrbit`
* `SatakeTheory.mem_range_loopOrbit`: the orbit is the fibre.
* `SatakeTheory.nonempty_graphLift_loopPointModule_iso`: the lift of a delta module.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement LanglandsSatake
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (a : ℕ) {N : ℕ} {g : LoopGroup k H k}

/-- The section of a product over a rational point of the first factor is closed. -/
theorem isClosedImmersion_pointSection {X Y : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
    (z : baseOver k k ⟶ X) :
    IsClosedImmersion (prod.lift (toBaseOver Y ≫ z) (𝟙 Y)).left := by
  have : IsSeparated (prod.snd : X ⨯ Y ⟶ Y).left := by
    rw [← Over.prodLeftIsoPullback_hom_snd]
    infer_instance
  have : IsClosedImmersion ((prod.lift (toBaseOver Y ≫ z) (𝟙 Y)).left ≫
      (prod.snd : X ⨯ Y ⟶ Y).left) := by
    rw [← Over.comp_left, prod.lift_snd, Over.id_left]
    infer_instance
  exact IsClosedImmersion.of_comp _ (prod.snd : X ⨯ Y ⟶ Y).left

/-- **The graphs of the loops `g η`**, `η` a jet of order `2a`. -/
def loopOrbit (hg : ρ.IsBounded N g) : affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a (a + N) :=
  prod.lift (toBaseOver _ ≫ graphPoint ρ a N g hg) (𝟙 _) ≫ rightJetAction ρ a (a + N)

/-- The orbit is a closed subvariety of the graphs. -/
theorem isClosedImmersion_loopOrbit (hg : ρ.IsBounded N g) :
    IsClosedImmersion (loopOrbit ρ a hg).left := by
  have := isSeparated_graphAmbient ρ a (a + N)
  let z := graphPoint ρ a N g hg
  let s := prod.lift (toBaseOver (graphAmbient ρ a (a + N)) ≫ z) (𝟙 _)
  let t := prod.lift (toBaseOver (affineJetScheme k H (2 * a)) ≫ z) (𝟙 _)
  have hs : IsClosedImmersion s.left := isClosedImmersion_pointSection z
  have ht : IsClosedImmersion t.left := isClosedImmersion_pointSection z
  have hsh := isClosedImmersion_lift_fst_rightJetAction (ρ := ρ) (a := a) (b := a + N)
  have e : loopOrbit ρ a hg ≫ s = t ≫ prod.lift prod.fst (rightJetAction ρ a (a + N)) := by
    rw [prod.comp_lift, prod.comp_lift, prod.lift_fst, Category.comp_id, ← Category.assoc,
      comp_toBaseOver]
    rfl
  have : IsClosedImmersion ((loopOrbit ρ a hg).left ≫ s.left) := by
    rw [← Over.comp_left, e, Over.comp_left]
    infer_instance
  exact IsClosedImmersion.of_comp _ s.left

/-- The graphs of the orbit are over the lattice of `g`. -/
theorem loopOrbit_graphLattice (hg : ρ.IsBounded N g) :
    loopOrbit ρ a hg ≫ graphLattice ρ a (a + N) = toBaseOver _ ≫ ρ.loopPoint (a + N) g := by
  rw [loopOrbit, Category.assoc, rightJetAction_graphLattice, prod.lift_fst_assoc, Category.assoc,
    graphPoint_graphLattice]

/-- The constant map from a point is the value at the closed point. -/
theorem toBaseOver_comp_apply {X Y : Over (Spec (CommRingCat.of k))} (z : baseOver k k ⟶ Y)
    (x : X.left) : (toBaseOver X ≫ z).left x = z.left (IsLocalRing.closedPoint k) := by
  rw [Over.comp_left, Scheme.Hom.comp_apply]
  exact congrArg z.left (@Subsingleton.elim (PrimeSpectrum k) _ _ _)

/-- At an arc the orbit is the graph of the product. -/
theorem arcJetPoint_loopOrbit (hg : ρ.IsBounded N g) (η : ArcGroup k H k)
    (hgη : ρ.IsBounded N (g * ArcGroup.toLoopGroup k H k η)) :
    arcJetPoint η (2 * a) ≫ loopOrbit ρ a hg =
      graphPoint ρ a N (g * ArcGroup.toLoopGroup k H k η) hgη := by
  rw [← graphPoint_rightJetAction hg η hgη, loopOrbit, prod.comp_lift_assoc, Category.comp_id,
    ← Category.assoc, comp_toBaseOver]
  congr 2
  exact (congrArg (· ≫ _) (hom_baseOver_ext _ (𝟙 _))).trans (Category.id_comp _)

variable [IsAlgClosed k]

/-- The orbit lies in the locus of the graphs of loops. -/
theorem loopOrbit_mem_loopGraphLocus [Algebra.Smooth k H] (hg : ρ.IsBounded N g)
    (x : (affineJetScheme k H (2 * a)).left) :
    (loopOrbit ρ a hg).left x ∈ loopGraphLocus ρ a N := by
  rw [← coe_graphLocus, loopOrbit, Over.comp_left, Scheme.Hom.comp_apply]
  refine rightJetAction_mem_graphLocus (Nat.le_add_right a N) ?_
  refine (coe_graphLocus ρ a N).ge ?_
  refine (congrArg (· ∈ loopGraphLocus ρ a N) ?_).mpr (subset_closure ⟨⟨g, hg⟩, rfl⟩)
  exact ((Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg
    (fun f : affineJetScheme k H (2 * a) ⟶ graphAmbient ρ a (a + N) => f.left x)
    (prod.lift_fst _ _))).trans (toBaseOver_comp_apply _ x)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X)

include hG P in
/-- **The orbit is the fibre of the locus over the lattice of `g`.** -/
theorem mem_range_loopOrbit (hg : ρ.IsBounded N g) {x : (graphAmbient ρ a (a + N)).left}
    (hx : x ∈ loopGraphLocus ρ a N) (hxc : IsClosed {x})
    (hq : (graphLattice ρ a (a + N)).left x = ρ.loopClosedPoint (a + N) g) :
    x ∈ Set.range (loopOrbit ρ a hg).left := by
  obtain ⟨⟨g', hg'⟩, rfl⟩ := (loopGraphLocus_inter_closedPoints ρ hG P).le ⟨hx, hxc⟩
  rw [graphLattice_graphPoint_closedPoint ρ hg', ρ.loopClosedPoint_eq_iff_window_eq] at hq
  obtain ⟨η, hη⟩ := (window_eq_iff ρ (hg'.mono (Nat.le_add_left N a))
    (hg.mono (Nat.le_add_left N a))).1 hq
  obtain rfl : g' = g * ArcGroup.toLoopGroup k H k η⁻¹ := by
    rw [map_inv, hη, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  exact ⟨(arcJetPoint η⁻¹ (2 * a)).left (IsLocalRing.closedPoint k),
    (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f : baseOver k k ⟶ _ =>
      f.left (IsLocalRing.closedPoint k)) (arcJetPoint_loopOrbit ρ a hg η⁻¹ hg'))⟩

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  LanglandsSatake.smooth_rationalPoint
  zariskiTopologyPoints

/-- The delta module at the lattice of a loop. -/
abbrev loopPointModule (b : ℕ) (g : LoopGroup k H k) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)) :=
  (pushforwardDModule (ρ.loopPoint (K := k) b g)).obj
    (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The point of a lattice is closed. -/
theorem isClosedImmersion_loopPoint (b : ℕ) (g : LoopGroup k H k) :
    IsClosedImmersion (ρ.loopPoint (K := k) b g).left := by
  have := ρ.isProper_latticeAmbient b k
  have : IsSeparated (ρ.latticeAmbient b k).hom := inferInstance
  have : IsClosedImmersion ((ρ.loopPoint (K := k) b g).left ≫ (ρ.latticeAmbient b k).hom) := by
    rw [Over.w]
    have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      infer_instance
    exact inferInstanceAs (IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k))))
  exact IsClosedImmersion.of_comp (ρ.loopPoint (K := k) b g).left (ρ.latticeAmbient b k).hom

include hG P in
/-- **The lift of the delta module at `g Λ₀` is the functions of the orbit of `g`.** -/
theorem nonempty_graphLift_loopPointModule_iso [Smooth (affineJetScheme k H (2 * a)).hom]
    (hg : ρ.IsBounded N g) :
    Nonempty ((graphLift ρ a (a + N)).obj (loopPointModule ρ (a + N) g) ≅
      (pushforwardDModule (loopOrbit ρ a hg)).obj
        (DModule.structureSheaf (affineJetScheme k H (2 * a))).obj) := by
  let : ∀ V : Over (Spec (CommRingCat.of k)), HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (differentialOperatorSheaf V)) := fun V => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have hd := smoothOfRelativeDimension_jets hG (2 * a)
  let T : SmoothVariety k := ⟨baseOver k k, LanglandsSatake.smooth_rationalPoint,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let J : SmoothVariety k := ⟨affineJetScheme k H (2 * a), ‹_›,
    inferInstanceAs (IsSeparated (Spec.map _)), inferInstanceAs (QuasiCompact (Spec.map _))⟩
  let i : J ⟶ graphVariety ρ a (a + N) := ObjectProperty.homMk (loopOrbit ρ a hg)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_loopOrbit ρ a hg
  have : IsClosedImmersion i.hom.left := isClosedImmersion_loopOrbit ρ a hg
  let p : T ⟶ ambientVariety ρ (a + N) := ObjectProperty.homMk (ρ.loopPoint (a + N) g)
  have : IsClosedImmersion (toSchemeHom p) := isClosedImmersion_loopPoint ρ (a + N) g
  let c : J ⟶ T := ObjectProperty.homMk (toBaseOver _)
  let q : graphVariety ρ a (a + N) ⟶ ambientVariety ρ (a + N) :=
    ObjectProperty.homMk (graphLattice ρ a (a + N))
  have hcp : c ≫ p = i ≫ q := by
    ext1
    exact (loopOrbit_graphLattice ρ a hg).symm
  let Z := graphLocus ρ a (a + N)
  have hZ : (Z : Set (graphAmbient ρ a (a + N)).left) = loopGraphLocus ρ a N :=
    coe_graphLocus ρ a N
  let D : (graphVariety ρ a (a + N)).obj.left.Opens := Z.compl
  let W : (ρ.latticeAmbient (a + N) k).left.Opens :=
    ⟨(Set.range (toSchemeHom p))ᶜ,
      (toSchemeHom p).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)) :=
    loopPointModule ρ (a + N) g
  have hO : IsHolonomicDModule (DModule.structureSheaf T.obj).obj :=
    isHolonomicDModule_structureModule
  have hM : IsHolonomicDModule M := isHolonomicDModule_pushforward p hO
  have : IsClosedImmersion (ρ.loopPoint (K := k) (a + N) g).left :=
    ‹IsClosedImmersion (toSchemeHom p)›
  have hW := isZero_restrict_pushforward_point (ρ.loopPoint (K := k) (a + N) g)
    (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj W
    fun x hx => hx ⟨x, rfl⟩
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing Z.compl
    (differentialOperatorSheaf (graphAmbient ρ a (a + N)))))
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing D (differentialOperatorSheaf (graphVariety ρ a (a + N)).obj))) := by
    assumption
  obtain ⟨R, adjR, hR, -⟩ := exists_derived_restrictModules_adjunction.{u + 1, u + 1} Z.compl
    (differentialOperatorSheaf (graphAmbient ρ a (a + N)))
  obtain ⟨δ, hΔ⟩ := exists_distTriang_derivedSupportedSections adjR
    ((shriekPullback (graphLattice ρ a (a + N))).obj ((singleFunctor _ 0).obj M))
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  obtain ⟨e⟩ := nonempty_sectionsSupport_iso_of_preimage hP I q D adjR W
    (holonomicComplexes_single _ hM) hW _ δ hΔ
    (supportOutside_derivedSupportedSections Z
      (differentialOperatorSheaf (graphAmbient ρ a (a + N))) _) i
    (fun x hx => hx (hZ.ge (loopOrbit_mem_loopGraphLocus ρ a hg x))) fun y => by
      by_cases hy : pointImage y ∈ loopGraphLocus ρ a N
      swap
      · exact Or.inl fun h => hy (hZ.subset h)
      by_cases hq : pointImage (y ≫ q) ∈ W
      · exact Or.inr (Or.inl hq)
      refine Or.inr (Or.inr (mem_range_loopOrbit ρ a hG P hg hy ?_ ?_))
      · have := (toSchemeHom y).isClosedEmbedding.isClosed_range
        rwa [show Set.range (toSchemeHom y) = {pointImage y} from
          Set.range_eq_singleton_iff.2 fun o => congrArg (toSchemeHom y)
            (Subsingleton.elim (α := (point (k := k)).obj.left) _ _)] at this
      · obtain ⟨o, ho⟩ := not_not.1 hq
        refine ho.symm.trans ?_
        exact congrArg (ρ.loopPoint (a + N) g).left
          (@Subsingleton.elim (PrimeSpectrum k) _ _ _)
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a)) c.hom.left := hd
  obtain ⟨f⟩ := nonempty_shriekPullback_push_structureModule_iso hP I c p
    (jetsDimension k H (2 * a))
  obtain ⟨g⟩ := nonempty_homology_directImage_shift_iso i.hom (structureModule J.obj)
    (jetsDimension k H (2 * a))
  rw [hcp] at f
  exact ⟨(homologyFunctor _ _).mapIso (e ≪≫ (directImage i.hom).mapIso f) ≪≫ g⟩

end SatakeTheory

end
