import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AttachedSteps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.IdleChainValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.IdleCuts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.TrivialRoots
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits
import Canon.Lemmas.SatakeTheory.LocalHecke.StepNodes

/-!
# Maps from the half-twisted sheaf of the unit

The half-twisted crystal of the unit lives on the chains whose bundles agree and is the structure
sheaf of the trivial ones.  So it has no maps to a half-twisted crystal whose values there live in
positive cohomological degrees, which one sees at the arcs.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `SatakeTheory.IsUnitCrystal.bijective_map_idleFibreι`: they are maps on the chains whose bundles all
  agree;
* `SatakeTheory.IsUnitCrystal.subsingleton_hom_rootedCrystals`: half-twisted crystals;
* `SatakeTheory.IsUnitCrystal.subsingleton_hom_loopSheaf`: half-twisted sheaves over one label.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory SSet Simplicial InfinityCat Opposite AlgebraicGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
  LanglandsTheory.Hecke LanglandsSpectral
open DerivedGeometry.Prestack (valueTuple)
open LanglandsTheory.CrystalPoint (dgPoint)
open LanglandsStatement.FactorisationOperation (colour heckeInputs)
open SatakeTheory.LocalHecke (localFibre agreeing colourIdentity)
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

/-- There is at most one map in the homotopy category when the space of maps is contractible. -/
theorem subsingleton_hom_of_trivialFibrations {C : SSet.{u}} [Quasicategory C] {v y : C _⦋0⦌}
    (h : SSet.trivialFibrations (toUnit (C.mapSpace v y))) : Subsingleton (hoObj v ⟶ hoObj y) where
  allEq f g := by
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq g
    obtain ⟨d, ⟨a⟩, ⟨b⟩⟩ := exists_compStruct_of_trivialFibrations_toUnit_homSpace h e e'
    have h₁ := Truncated.HomotopyCategory.homMk_comp_homMk a.toTruncated
    have h₂ := Truncated.HomotopyCategory.homMk_comp_homMk b.toTruncated
    rw [show Truncated.HomotopyCategory.homMk (Edge.id v).toTruncated = 𝟙 _ from
      Truncated.HomotopyCategory.homMk_id _, Category.id_comp] at h₁
    rw [show Truncated.HomotopyCategory.homMk (Edge.id y).toTruncated = 𝟙 _ from
      Truncated.HomotopyCategory.homMk_id _, Category.comp_id] at h₂
    exact h₂.trans h₁.symm

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {ρ : FactorisationOperation.{u + 1}} (hρ : HasOneLabel ρ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {I : Type} [Nonempty I] (c : I → ChainNode ρ) (σ : MatrixRealisation k H) {i j : I}

/-- **Maps from the half-twisted crystal of the unit** are those on the chains whose bundles all
agree. -/
theorem IsUnitCrystal.bijective_map_idleFibreι
    (hc : agreeing hL {(c i, c j)} ⊆ agreeing hL Set.univ) {N₁ : Crystals (loopPrestack k H I)}
    (h₁ : IsUnitCrystal σ i j N₁) (P : Crystals (localFibre hL ρ)) :
    Function.Bijective ((crystalPullback (idleFibreι hL (ρ := ρ))).map :
      ((rootedCrystals hH 𝒜 F hρ hL c).obj N₁ ⟶ P) → _) :=
  SatakeTheory.bijective_map_idleFibreι fun y hy =>
    h₁.zeroOver_rootedCrystals hH 𝒜 F hρ hL c y fun b f hb hbS => hy b f hb (hc hbS)

variable [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)]

/-- **Maps from the half-twisted crystal of the unit** to one whose crystal on loops has homology in
negative degrees only at the arcs. -/
theorem IsUnitCrystal.subsingleton_hom_rootedCrystals
    (hc : agreeing hL {(c i, c j)} ⊆ agreeing hL Set.univ) {N₁ N : Crystals (loopPrestack k H I)}
    (h₁ : IsUnitCrystal σ i j N₁)
    (hN : ∀ w : CrystalPoint (loopPrestack k H I), LoopChain.hasLevel σ 0 i j w.pt → ∀ n, 0 ≤ n →
      ∀ b, ((valueTuple _ N.as.as (dgPoint w)).obj b).toDGModule.HomologyVanishes n) :
    Subsingleton ((rootedCrystals hH 𝒜 F hρ hL c).obj N₁ ⟶
      (rootedCrystals hH 𝒜 F hρ hL c).obj N) := by
  let P := (rootedCrystals hH 𝒜 F hρ hL c).obj N
  have hb := h₁.bijective_map_idleFibreι hH 𝒜 F hρ hL c σ hc P
  have := Prestack.quasicategory_qcoh (idleFibre hL ρ).deRham
  refine ⟨fun f g => hb.1 ?_⟩
  obtain ⟨A, _, _, _, x, hx⟩ := exists_tupleChart X (colour ρ)
  let T := (specToFunctor x).comp (trivialIdle hL ρ hH)
  let K := (specToFunctor x).comp (trivialFibre hL hH ρ)
  have hT : crystalPullback (idleFibreι hL (ρ := ρ)) ⋙ crystalPullback T = crystalPullback K :=
    (crystalPullback_comp T _).symm
  have hK (z) : K.obj z ∈ agreeing hL {(c i, c j)} := fun p _ => cutsExtend_trivialChain _ _ _ _
  let a : IdleRoots (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) :=
    (trivialIdleRoots hH hL ρ).comp (specToFunctor x).toFunctor
  obtain ⟨e⟩ := h₁.nonempty_pullback_iso hH 𝒜 F hρ hL c hK a
  refine (subsingleton_hom_of_trivialFibrations (trivialFibrations_toUnit_mapSpace_idle
    (hL := hL) (hH := hH) hx (hasContractibleMaps_of_pos
      (eqToIso (Functor.congr_obj hT _) ≪≫ e) fun n hn z hz _ => ?_))).elim _ _
  let w := (CrystalPoint.ofReductionPoint (specOver (CommAlgCat.of k A))).obj z
  have : IsNoetherianRing w.alg := Algebra.FiniteType.isNoetherianRing k z.1.obj
  have h := homologyVanishes_rootedCrystals_idle hH 𝒜 F hρ hL c σ hK a (N := N) (m := -1)
    (fun w hw n hn => hN w hw n (by omega)) (z := w) (n := n) (by omega)
  exact (congrArg (fun M : Crystals _ => ∀ b, ((valueTuple _ M.as.as (dgPoint w)).obj
    b).toDGModule.HomologyVanishes n) (Functor.congr_obj hT P)).mpr h

section Colour

variable {Y : FactorisationOperad.{u + 1}} {r : Fin Y.index.card}

/-- The identity at a colour of Hecke kind has a run. -/
theorem nonempty_rootSet_colourIdentity (hr : (Y.colour r).isHecke = true) :
    Nonempty (RootSet (colourIdentity Y r)) :=
  ⟨{r}, fun _ (ha : _ = r) => ⟨ha ▸ hr, congrArg some ha⟩, Set.singleton_nonempty r,
    fun _ _ h _ => by
      obtain ⟨_, ⟨_, hd⟩, -⟩ := Relation.TransGen.head'_iff.1 h
      exact hd.elim⟩

variable [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] (hY : ∀ s, s = r)
  (hr : (Y.colour r).isHecke = true) [Subsingleton (Y.colour r).Label]

omit [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)] in
/-- **Maps from the half-twisted sheaf of the unit** to one whose crystal on loops has homology in
negative degrees only at the arcs. -/
theorem IsUnitCrystal.subsingleton_hom_loopSheaf {N₁ N : Crystals (loopPrestack k H (Fin 2))}
    (h₁ : IsUnitCrystal σ 0 1 N₁)
    (hN : ∀ w : CrystalPoint (loopPrestack k H (Fin 2)), LoopChain.hasLevel σ 0 0 1 w.pt →
      ∀ n, 0 ≤ n → ∀ b, ((valueTuple _ N.as.as (dgPoint w)).obj
        b).toDGModule.HomologyVanishes n) :
    Subsingleton ((loopSheaf hH 𝒜 F hL hY hr).obj N₁ ⟶ (loopSheaf hH 𝒜 F hL hY hr).obj N) := by
  have hs := subsingleton_heckeInputs_colourIdentity (Y := Y) (a := r)
  have := nonempty_rootSet_colourIdentity hr
  have := LocalHecke.subsingleton_rootSet hs
  have h := h₁.subsingleton_hom_rootedCrystals (i := 0) (j := 1) hH 𝒜 F
    (hasOneLabel_colourIdentity hr) hL (endNodes hr) σ (agreeing_endNodes_subset hs hr) hN
  obtain ⟨e⟩ := nonempty_loopSheaf_colourCrystal_iso hH 𝒜 F hL hY hr
  let G := StableHomotopy.map (isStableCategory_fibreQCat _ _ Y) (Prestack.isStableCategory_qcoh _)
    (LocalHecke.colourCrystal hL hH Y r)
  have : G.IsEquivalence := StableHomotopy.isEquivalence_map
    (LocalHecke.isEquivalence_colourCrystal hL hH hY)
  have h' : Subsingleton (G.obj ((loopSheaf hH 𝒜 F hL hY hr).obj N₁) ⟶
      G.obj ((loopSheaf hH 𝒜 F hL hY hr).obj N)) :=
    @Equiv.subsingleton _ _ ((e.app N₁).homCongr (e.app N)) h
  exact ⟨fun f g => G.map_injective (h'.elim _ _)⟩

end Colour

end SatakeTheory

end
