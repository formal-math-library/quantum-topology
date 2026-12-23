import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.Proofs.ReductiveModuleSquare
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.JointDiscs

/-!
# The square of a join of colours

Let the colours of a join act on the module in turn.  The chains of this operation are pairs of a
chain by which the join acts, and of a chain of colours on the disc of its label with the same first
and last bundle.

## Main definitions and results

* `SatakeTheory.MainEquivalence.toJoin`: the colours are joined.
* `SatakeTheory.MainEquivalence.isObjectPullback_join`: the square.
* `SatakeTheory.MainEquivalence.discChains`: chains on discs over an operation with a colour as
  output, with `SatakeTheory.MainEquivalence.nonempty_discChains_transport`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands SSet LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad

namespace SatakeTheory.MainEquivalence

section Operations

variable {Y : FactorisationOperad.{u + 1}} {t : ℕ} (f : Y ⟶ (heckeObject t).points) {s : ℕ}
  (e : Fin (t + 1) → Fin s)

variable (s) in
/-- The colours are joined. -/
def toJoin : joinColour f s ⟶ labelsColour.{u} t s :=
  (⟨joinBeside f s, 𝟙 _, (congrArg (joinBeside f s ≫ ·) (Category.comp_id _)).trans
    (Category.comp_id _), congrFun (positionMap_id (π := toFinPtd) _) _⟩ :
      (joinColour f s).whole ⟶ (labelsColour.{u} t s).whole)

/-- Colours act in turn as their join does. -/
theorem actedJoin_comp : actedJoin f e ≫ (KeptOperation.toWhole algebraEmbedding).map (toJoin f s) =
    ModuleOperation.toOperation.map (toJoinAction f e) ≫ toColourPart e :=
  Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

variable {f} in
/-- A colour that joins two others is not kept. -/
theorem not_isKeptPosition_join (h : ∀ a, f.index a = some (0 : Fin 1)) {a a' : Fin Y.index.card}
    (ha : a ≠ a') : ¬ HeckeSteps.IsKeptPosition (joinBeside f s) (colourPosition.{u} t s) := by
  intro hk
  obtain ⟨b, hb, -⟩ := (HeckeSteps.isKeptPosition_castAdd (joinBeside f s) (0 : Fin 1)).1 hk
  exact ha (((hb a).1 (h a)).trans ((hb a').1 (h a')).symm)

end Operations

/-- **The chains by which the colours of a join act in turn** are the chains by which the join acts,
with a chain of the colours on the disc of its label. -/
theorem isObjectPullback_join {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
    (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) {Y : FactorisationOperad.{u + 1}} {t s : ℕ}
    (f : Y ⟶ (heckeObject.{u + 1} t).points) (e : Fin (t + 1) → Fin s)
    (hk : ¬ HeckeSteps.IsKeptPosition (joinBeside f s) (colourPosition.{u} t s)) :
    IsObjectPullback (HeckeChain.toBase χ hχ) (ModuleOperation.toOperation.map (toJoinAction f e))
      (actedJoin f e) ((KeptOperation.toWhole algebraEmbedding).map (toJoin f s))
        (toColourPart e) :=
  isObjectPullback_module_of_reductive hH χ hχ (joinBeside f s) (colourAction t e)
    (colourPosition.{u} t s) (positionsMap_labelsAction.{u} e (colourPosition.{u} t s)) hk
    (fun d' _ hd' => by
      obtain rfl | rfl := eq_colourPosition_or d'
      · exact absurd rfl hd'
      · exact (HeckeSteps.isKeptPosition_module (joinBeside f s)).2
          ⟨fun _ => rfl, fun a => Fin.elim0 a, Function.bijective_id⟩)
    _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

section Transport

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {τ σ : ColourOperation.{u + 1}}

/-- The chains on discs over an operation with a colour as output. -/
abbrev discChains (τ : ColourOperation.{u + 1}) :=
  Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) τ

/-- **Transport of chains over colours** is that of chains on discs. -/
theorem nonempty_discChains_transport (g : τ ⟶ σ) :
    Nonempty ((discChains hG hL τ).comp (operationTransport (HeckeChain.toBase χ hχ)
        (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
        ((KeptOperation.toWhole algebraEmbedding).map g)) ⟶
      (operationTransport (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) (ColourOperation.toFactorisation.map g)).comp
          (discChains hG hL σ)) := by
  obtain ⟨ψ, hψ⟩ := Hecke.exists_colourLift (hR := exists_isHomLift_of_leftFibrations hL)
    (hR' := existsUnique_factor_of_leftFibrations hL) (τ := σ)
    ((discChains hG hL τ).comp (operationTransport (HeckeChain.toBase χ hχ)
      (exists_isHomLift_of_leftFibrations hG) (existsUnique_factor_of_leftFibrations hG)
      ((KeptOperation.toWhole algebraEmbedding).map g)))
  have h₁ : NatOver ((KeptOperation.toWhole algebraEmbedding).map g)
      ((BasedFunctor.id _).comp (discChains hG hL τ)) (ψ.comp (discChains hG hL σ)) :=
    ((NatOver.transport (discChains hG hL τ) _).comp hψ.symm).congr (Category.comp_id _)
  obtain ⟨α⟩ := ((NatOver.of_colourChains h₁).factor
    (NatOver.transport (BasedFunctor.id _) (ColourOperation.toFactorisation.map g))
      (Category.comp_id _)).nonempty_hom
  obtain ⟨β⟩ := hψ.symm.nonempty_hom
  exact ⟨β ≫ BasedCategory.whiskerRight α (discChains hG hL σ)⟩

end Transport

end SatakeTheory.MainEquivalence

end
