/-
Naturality maps of plus complexes restrict to naturality maps of hat complexes.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.HatPart
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionFlavours.Proofs.MinusNaturality

/-!
# Naturality maps of the hat flavour

A move of the plus flavour is a move of the hat flavour with the same diagrams, and the counts that
give its map on plus complexes give its map on hat complexes.  So the part at the level zero of a
naturality map of plus complexes is a naturality map of hat complexes.

## Main definition

* `RefinedNotions.OpenBookClass.hatVertex n`: the vertex of the hat flavour.

## Main result

* `RefinedNotions.OpenBookClass.isNaturalityMap_hatPart`: the restriction.
-/

open Set HeegaardFloer FloerAnalysis StatementNotions FloerTheory.VertexSequences
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- **The vertex of the hat flavour** with the diagram and the path of one of the plus flavour. -/
abbrev hatVertex (n : FloerVertex X .plus s) : FloerVertex X .hat s :=
  withFlavour n .hat ((isAdmissibleFor_iff n).1.2 n.isAdmissible)

variable {n n' : FloerVertex X .plus s}

/-- A triple that is admissible for the plus flavour is so for the hat flavour. -/
theorem isTriangleAdmissibleFor_hat {D : AnalyticDiagram X.orientation}
    {a b c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    {K : CharacteristicVector a b c D.basepoint} {r : Bool}
    (h : IsTriangleAdmissibleFor K .plus (relative := r)) :
    IsTriangleAdmissibleFor K .hat (relative := r) :=
  ⟨fun hm => absurd (show (-1 : ℤ) = 0 from hm) (by decide),
    fun _ => h.2.1 fun hm => absurd (show (0 : ℤ) ≤ -1 from hm) (by decide), fun e =>
      absurd ((congrArg (fun f : Flavour => (1 : ℤ) ∈ f.levels) e).mpr (show (0 : ℤ) ≤ 1 by decide))
        (show ¬ (1 : ℤ) = 0 by decide)⟩

/-- A change of the upper circles in the hat flavour. -/
def hatUpper (σ : UpperTriangleStep .plus s n.diagram n.path n'.diagram n'.path) :
    UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path where
  __ := σ
  isAdmissible := σ.isAdmissible.imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, isTriangleAdmissibleFor_hat h.2.2.2⟩

/-- A change of the lower circles in the hat flavour. -/
def hatLower (σ : LowerTriangleStep .plus s n.diagram n.path n'.diagram n'.path) :
    LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path where
  __ := σ
  isAdmissible := σ.isAdmissible.imp fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, isTriangleAdmissibleFor_hat h.2.2.2⟩

/-- **Homotopic maps** have homotopic restrictions. -/
theorem areHomotopic_hatPart {φ ψ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : n.AreHomotopic n' φ ψ) :
    (hatVertex n).AreHomotopic (hatVertex n') (hatPart φ) (hatPart ψ) := by
  have := finite_spinGenerators n
  have := finite_spinGenerators n'
  exact areEquivariantlyHomotopic_hatPart (coefficient_of_neg n) (coefficient_of_neg n') h

/-- Maps that are homotopic to one given by coefficients. -/
theorem areHomotopic_hatPart_levelMap {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    (hc : ∀ x y k, k < 0 → c x y k = 0) (h : n.AreHomotopic n' φ (levelMap c Flavour.plus.levels)) :
    (hatVertex n).AreHomotopic (hatVertex n') (hatPart φ) (levelMap c Flavour.hat.levels) := by
  have := finite_spinGenerators n'
  exact hatPart_levelMap hc ▸ areHomotopic_hatPart h

/-- The coefficients of a matching of generators are at zero alone. -/
theorem pointCoefficient_of_neg {G G' : Type*} (r : G → G' → Prop) (x : G) (y : G') (k : ℤ)
    (hk : k < 0) : pointCoefficient r x y k = 0 := by
  classical
  exact if_neg fun h => hk.ne h.1

/-- Maps that are homotopic to a matching of generators. -/
theorem areHomotopic_hatPart_sameGenerators {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hφ : n.AreHomotopic n' φ (sameGenerators .plus s h)) :
    (hatVertex n).AreHomotopic (hatVertex n') (hatPart φ) (sameGenerators .hat s h) :=
  areHomotopic_hatPart_levelMap (c := pointCoefficient fun (x : n.diagram.spinGenerators s)
    (y : n'.diagram.spinGenerators s) => Carries h x.1.1 y.1.1) (pointCoefficient_of_neg _) hφ

/-- **Homotopy inverses** have restrictions that are homotopy inverses. -/
theorem isHomotopyInverse_hatPart {φ : n.Chains →ₗ[ZMod 2] n'.Chains}
    {ψ : n'.Chains →ₗ[ZMod 2] n.Chains} (h : n.IsHomotopyInverse n' φ ψ) :
    (hatVertex n).IsHomotopyInverse (hatVertex n') (hatPart φ) (hatPart ψ) := by
  have := finite_spinGenerators n
  have := finite_spinGenerators n'
  have hc := coefficient_of_neg n
  have hc' := coefficient_of_neg n'
  refine ⟨isEquivariantChainMap_hatPart hc hc' h.1, isEquivariantChainMap_hatPart hc' hc h.2.1,
    ?_, ?_⟩
  · exact hatPart_comp h.1.1 ψ ▸ hatPart_id (R := ZMod 2) (G := n.diagram.spinGenerators s) ▸
      areHomotopic_hatPart h.2.2.1
  · exact hatPart_comp h.2.1.1 φ ▸ hatPart_id (R := ZMod 2) (G := n'.diagram.spinGenerators s) ▸
      areHomotopic_hatPart h.2.2.2

/-- **Triangle maps of the upper circles.** -/
theorem isUpperChainMap_hatPart
    {σ : UpperTriangleStep .plus s n.diagram n.path n'.diagram n'.path}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsUpperChainMap n n' σ φ) :
    IsUpperChainMap (hatVertex n) (hatVertex n') (hatUpper σ) (hatPart φ) := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hpos
  · exact (FloerTheory.TriangleChainMaps.isUpperChainMap_iff (n := hatVertex n) (n' := hatVertex n')
      (hatUpper σ) h0 _).2 (areHomotopic_hatPart_levelMap (pointCoefficient_of_neg _)
        ((FloerTheory.TriangleChainMaps.isUpperChainMap_iff σ h0 φ).1 hφ))
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  exact hφ.imp fun G h => ⟨h.1, h.2.1, fun J₂ hJ₂ => ⟨(h.2.2 J₂ hJ₂).1, fun θ hθ T hT =>
    ((h.2.2 J₂ hJ₂).2 θ hθ T hT).imp id fun h' => h'.imp fun G' h' => ⟨h'.1, h'.2.1, fun K hK =>
      areHomotopic_hatPart_levelMap (hasFlavour_coefficient_upper σ hd hθ K.2).neg (h'.2.2 K hK)⟩⟩⟩

/-- **Triangle maps of the lower circles.** -/
theorem isLowerChainMap_hatPart
    {σ : LowerTriangleStep .plus s n.diagram n.path n'.diagram n'.path}
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsLowerChainMap n n' σ φ) :
    IsLowerChainMap (hatVertex n) (hatVertex n') (hatLower σ) (hatPart φ) := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with h0 | hpos
  · exact (FloerTheory.TriangleChainMaps.isLowerChainMap_iff (n := hatVertex n) (n' := hatVertex n')
      (hatLower σ) h0 _).2 (areHomotopic_hatPart_levelMap (pointCoefficient_of_neg _)
        ((FloerTheory.TriangleChainMaps.isLowerChainMap_iff σ h0 φ).1 hφ))
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  exact hφ.imp fun G h => ⟨h.1, h.2.1, fun J₂ hJ₂ => ⟨(h.2.2 J₂ hJ₂).1, fun θ hθ T hT =>
    ((h.2.2 J₂ hJ₂).2 θ hθ T hT).imp id fun h' => h'.imp fun G' h' => ⟨h'.1, h'.2.1, fun K hK =>
      areHomotopic_hatPart_levelMap (hasFlavour_coefficient_lower σ hd hθ K.2).neg (h'.2.2 K hK)⟩⟩⟩

/-- The map of a family over the strip has coefficients from zero on. -/
theorem continuationCount_of_neg {D : AnalyticDiagram X.orientation}
    {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
    {J J' : D.StructurePath} {T : ℝ}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (hK : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J'
      T K) (x y : D.spinGenerators s) (k : ℤ) (hk : k < 0) :
    continuationCount (range ∘ D.lower) (range ∘ D.upper) D.basepoint K x.1.1 y.1.1 k = 0 := by
  obtain ⟨ha, hb, -⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  exact FloerTheory.ContinuationU.continuationCount_eq_zero_of_neg
    (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed)
    D.meetsEveryRegion D.basepoint_mem_marked hK x.1.1 y.1.1 hk

/-- **Continuation maps.** -/
theorem isContinuationChainMap_hatPart {J : n.diagram.StructurePath}
    {hJ : J ∈ GenericPaths n.diagram}
    {φ : n.Chains →ₗ[ZMod 2] FloerVertex.Chains { n with path := J, mem_generic := hJ }}
    (hφ : IsContinuationChainMap n J hJ φ) :
    IsContinuationChainMap (hatVertex n) J hJ (hatPart φ) := by
  obtain ⟨U, hU, T, K, hK, hreg, hhom⟩ := hφ
  refine ⟨U, hU, T, K, hK, hreg, ?_⟩
  exact areHomotopic_hatPart_levelMap (n := n) (n' := { n with path := J, mem_generic := hJ })
    (c := fun x y : n.diagram.spinGenerators s => continuationCount (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) n.diagram.basepoint K x.1.1 y.1.1)
    (continuationCount_of_neg hK) hhom

/-- **Stabilisation maps.** -/
theorem isStabilisationChainMap_hatPart {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J' : n'.diagram.StructurePath} (hlong : IsLongNeck K ε s J')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' K ε J' φ) :
    IsStabilisationChainMap (hatVertex n) (hatVertex n') K ε J' (hatPart φ) := by
  obtain ⟨hε, h, _, _, hp, rfl, _, T, L, hL, hreg, hhom⟩ := hφ
  have := finite_spinGenerators n'
  have h1 := appendsCrossing_comm (n := n) (n' := n') hlong hp
  have h2 := appendsCrossing_comm (n := hatVertex n) (n' := hatVertex n') hlong hp
  obtain ⟨σ, hσ⟩ := exists_inducesOnHomology h2.2 h2.1
  refine ⟨hε, h, _, σ, hp, rfl, hσ, T, L, hL, hreg, ?_⟩
  have e1 := hatPart_comp h1.1 (continuationChainMap n'.diagram .plus s L)
  have e2 := (congrArg hatPart (continuationChainMap_eq_levelMap n'.diagram .plus s L)).trans
    (hatPart_levelMap (continuationCount_of_neg hL))
  exact (congrArg ((hatVertex n).AreHomotopic (hatVertex n') (hatPart φ))
    (e1.trans (congrArg₂ (· ∘ₗ ·) e2 (hatPart_levelMap (pointCoefficient_of_neg _))))).mp
      (areHomotopic_hatPart hhom)

/-- **Naturality maps of plus complexes** restrict to naturality maps of hat complexes. -/
theorem isNaturalityMap_hatPart {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (h : IsNaturalityMap n n' φ) :
    IsNaturalityMap (hatVertex n) (hatVertex n') (hatPart φ) := by
  induction h with
  | refl n =>
    exact hatPart_id (R := ZMod 2) (G := n.diagram.spinGenerators s) ▸ .refl (hatVertex n)
  | @lower n n' σ φ hφ =>
    exact .lower (n := hatVertex n) (n' := hatVertex n') (hatLower σ) _ (isLowerChainMap_hatPart hφ)
  | @upper n n' σ φ hφ =>
    exact .upper (n := hatVertex n) (n' := hatVertex n') (hatUpper σ) _ (isUpperChainMap_hatPart hφ)
  | @stabilisation n n' K hs hK ε J' stretched long φ hφ =>
    exact .stabilisation (n := hatVertex n) (n' := hatVertex n') K hs hK ε J' stretched long _
      (isStabilisationChainMap_hatPart long hφ)
  | @diffeomorphism n n' d hd h hh φ hφ =>
    exact .diffeomorphism (n := hatVertex n) (n' := hatVertex n') d hd h hh _
      (areHomotopic_hatPart_sameGenerators hφ)
  | @continuation n J hJ φ hφ =>
    exact .continuation (n := hatVertex n) _ (isContinuationChainMap_hatPart hφ)
  | @perturbation n n' hp h hh φ hφ =>
    exact .perturbation (n := hatVertex n) (n' := hatVertex n') hp h hh _
      (areHomotopic_hatPart_sameGenerators hφ)
  | @symm n n' φ _ ψ hψ ih =>
    exact .symm (n := hatVertex n) (n' := hatVertex n') ih _ (isHomotopyInverse_hatPart hψ)
  | @trans n n' n'' φ φ' h h' ih ih' =>
    have hφ := ((hasNaturalityMaps s).areHomotopic _ _ _ _ h h).1
    exact hatPart_comp hφ.1 φ' ▸
      .trans (n := hatVertex n) (n' := hatVertex n') (n'' := hatVertex n'') ih ih'

end RefinedNotions.OpenBookClass

end
