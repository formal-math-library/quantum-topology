import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourPullback
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.KeptLifts
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.CurveDiscs

/-!
# Maps to the disc of a chain on the curve

A chain with roots on the curve over the action of one colour restricts to the disc of the colour.
The restriction lies over the same map of operations for all chains, and the sign of the first root
is that of the root on the disc.

## Main definitions and results

* `MainEquivalence.crossHom`: restrictions to discs, among all maps of chains.
* `MainEquivalence.colourDiscMap`: the map of discs of a map of chains.
* `MainEquivalence.precomp_crossDisc`: the sign of the first root.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke SSet SatakeTheory.Tori SatakeTheory.ModuleFibre
open SatakeTheory.LocalHecke (localFibre)

namespace MainEquivalence

/-- A map of objects over an operation lies over its identity and the map of algebras. -/
theorem isHomLift_operationFibre {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
    {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
    (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    {ρ : B} {R S : CommAlgCat.{u} k} (g : R ⟶ S) {a b : (operationFibre p hlift hfac ρ).obj}
    (α : a ⟶ b) [(operationFibre p hlift hfac ρ).p.IsHomLift g α] :
    p.IsHomLift (Prod.mkHom (𝟙 ρ) g) α.1 :=
  IsHomLift.of_fac' p _ _ (Prod.ext a.2 (IsHomLift.domain_eq (operationFibre p hlift hfac ρ).p g α))
    (Prod.ext b.2 (IsHomLift.codomain_eq (operationFibre p hlift hfac ρ).p g α))
      (Prod.ext ((fiber_map_fst p α).trans (by simp))
        ((IsHomLift.fac' (operationFibre p hlift hfac ρ).p g α).trans (by simp; rfl)))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Fibre

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {ρ : FactorisationOperation.{u + 1}} {R : CommAlgCat.{u} k} {a b : (localFibre hL ρ).obj}
  (m : a.1 ⟶ b.1) (hm : (RootedChainPoint.toBase k H X).IsHomLift (𝟙 (ρ, R)) m)

/-- A map of chains with roots over the identities, as one over an operation. -/
def fibreMap : a ⟶ b :=
  ⟨m, IsHomLift.of_fac' _ _ _ a.2 b.2 ((congrArg Prod.fst
    (IsHomLift.fac' (RootedChainPoint.toBase k H X) (𝟙 (ρ, R)) m)).trans (by simp))⟩

/-- It is constant in the algebra. -/
theorem map_fibreMap (h : (localFibre hL ρ).p.obj a = (localFibre hL ρ).p.obj b) :
    (localFibre hL ρ).p.map (fibreMap hL m hm) = eqToHom h :=
  (congrArg Prod.snd (IsHomLift.fac' (RootedChainPoint.toBase k H X) (𝟙 (ρ, R)) m)).trans
    (by simp; rfl)

end Fibre

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ}

variable (hχ) in
/-- A map from a chain on the curve to one on discs, among all maps of chains. -/
abbrev crossHom {A : RootedGlobalChain.{u, u + 1} L} {B : RootedColourChain.{u, u + 1} k H X}
    (y : RootedCrossChain χ A B) :
    (Collage.left A : HeckeChain χ hχ) ⟶ (colourChainInclusion χ hχ).obj B :=
  y

/-- A map of chains on discs over the identity of an operation, on the chains with roots. -/
theorem isHomLift_point_of_eq {κ : ColourOperation.{u + 1}} {R : CommAlgCat.{u} k} :
    ∀ {B C : RootedColourChain.{u, u + 1} k H X} (_ : B.operation = κ) (_ : C.operation = κ)
      {ζ : B ⟶ C}, (HeckeChain.toBase χ hχ).IsHomLift (𝟙 (κ.whole, R))
        ((colourChainInclusion χ hχ).map ζ) → (RootedChainPoint.toBase k H X).IsHomLift
          (𝟙 (ColourOperation.toFactorisation.obj κ, R)) ζ.point := by
  rintro ⟨_, P, hP⟩ ⟨_, Q, hQ⟩ rfl h ζ hζ
  dsimp only at h
  subst h
  exact (isHomLift_point χ hχ (𝟙 _) ζ hζ).2

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}

/-- The map of discs of a map of chains. -/
abbrev colourDiscMap {a b : (actionFibre L e).obj} (φ : a ⟶ b) :
    colourDisc hG a ⟶ colourDisc hG b :=
  (discPoint hG s).map ((chainColour hG e).map φ)

/-- The restriction to the disc lies over one map of operations and keeps the algebra. -/
theorem isHomLift_toColourDisc (a : (actionFibre L e).obj) : (HeckeChain.toBase χ hχ).IsHomLift
    (Prod.mkHom (toActing.{u} e) (𝟙 a.1.chain.algebra)) (toColourDisc hG a) :=
  (IsHomLift.eqToHom_comp_lift_iff _ _ _ _).2 (isHomLift_transportHom
    (exists_isHomLift_of_leftFibrations hG) (toActing.{u} e) ((chainInclusion hG _).obj a) rfl)

/-- The map of discs keeps the operation and has the same map of algebras. -/
theorem isHomLift_colourDiscMap {a b : (actionFibre L e).obj} (φ : a ⟶ b) :
    (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (𝟙 (actingColour.{u} s).whole) ((actionFibre L e).p.map φ))
      ((colourChainInclusion χ hχ).map (colourDiscMap hG φ)) := by
  rw [colourChainInclusion_map_discPoint]
  refine (IsHomLift.comp_eqToHom_lift_iff _ _ _ _).2
    ((IsHomLift.eqToHom_comp_lift_iff _ _ _ _).2 ?_)
  let g := (actionFibre L e).p.map φ
  have := BasedFunctor.preserves_isHomLift (chainColour hG e) g φ
  exact isHomLift_operationFibre (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) g ((chainColour hG e).map φ)

omit [Algebra.FiniteType k H] in
/-- The chains on the curve have one colour that acts. -/
theorem card_points_actionFibre (a : (actionFibre L e).obj) :
    a.1.chain.operation.src.points.index.card = 1 := by
  rw [show a.1.chain.operation = mapOperation (colourAction.{u + 1} 0 e) from a.2]
  rfl

/-- **On the disc the sign of the first root** is that of the root of the colour. -/
theorem precomp_crossDisc (a : (actionFibre L e).obj) : (crossDisc hG a).precomp (startNeg a.1) hχ =
    (crossDisc hG a).postcomp hχ (colourNeg (colourDisc hG a) 0) := by
  have : Subsingleton (Fin a.1.chain.operation.src.points.index.card) := by
    rw [card_points_actionFibre a]
    infer_instance
  exact precomp_startNeg hχ (crossDisc hG a) (forall_rootSet_of_eq
    (discPoint_operation hG s ((chainColour hG e).obj a)) id fun D =>
      have ⟨b, hb⟩ := D.nonempty
      ⟨b, hb, Nat.lt_one_iff.1 b.2⟩)

end MainEquivalence
