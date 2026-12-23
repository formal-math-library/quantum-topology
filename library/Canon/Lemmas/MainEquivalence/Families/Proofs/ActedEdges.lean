import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.MainEquivalence.Families.ActedPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.ReadEnds

/-!
# Universal edges over an arrow with an action

A group acts on a functor to operators whose source has an initial and a terminal object, and all
positions go to one output.  Then the operation of the whole arrow, at the unit of the group, is
initial.  So an edge of a family over it with universal values is read at chains over the operations
of the action as a universal arrow.

## Main definitions and results

* `SatakeTheory.MainEquivalence.Deck.wholeArrow`: the whole arrow.
* `SatakeTheory.MainEquivalence.Deck.isInitialWhole`: its operation is initial.
* `SatakeTheory.MainEquivalence.Deck.isUniversalOver_wholeArrow`
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open InfinityCat.SegalFibration (mapHo)
open SatakeTheory.HeckeKernel (pairLift)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence.Deck

/-- **The whole arrow**, at the unit of the group. -/
@[reducible]
def wholeArrow (G : Type) [Group G] {S : Type w} [Category.{0} S] {e₀ : S} (he₀ : IsInitial e₀)
    (e₁ : S) : ComposableArrows (Deck.{w} G × S) 1 :=
  ComposableArrows.mk₁ (Prod.mkHom (𝟙 (⟨1⟩ : Deck.{w} G)) (he₀.to e₁))

section

variable {G : Type} [Group G] {S O : Type w} [Category.{0} S] [Category.{0} O] {F : S ⥤ O}
  (A : Action G F) {π : O ⥤ FinPtd.{w}} {e₀ e₁ : S} (he₀ : IsInitial e₀) (he₁ : IsTerminal e₁)
  {r₁ : Fin (π.obj (F.obj e₁)).card}
  (hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
    InfinityCat.positionMap π ((A.act σ).app e ≫ F.map (he₁.from e)) r = some r₁)

/-- **The operation of the whole arrow is initial** when all positions go to its output. -/
def isInitialWhole : IsInitial (outputOperation (Ψ := functor A) π (wholeArrow G he₀ e₁) 0 r₁) :=
  IsInitial.ofUniqueHom (fun ρ =>
    { pre := (⟨ρ.src.1.elem, one_mul _⟩, he₀.to ρ.src.2)
      post := (⟨ρ.tgt.1.elem⁻¹, mul_inv_cancel _⟩, he₁.from ρ.tgt.2)
      fac := Prod.ext (Subsingleton.elim _ _) (he₀.hom_ext _ _)
      map_root := hr _ _ _ }) fun _ _ =>
    Operation.Hom.ext (Prod.ext (Subsingleton.elim _ _) (he₀.hom_ext _ _))
      (Prod.ext (Subsingleton.elim _ _) (he₁.hom_ext _ _))

end

variable {k : Type u} [Field k] [CharZero k] {P Q : ClassicalPrestack k} {O S D : Type (u + 1)}
  [Category.{0} O] [Category.{0} S] [Category.{0} D] {C : Type (u + 1)} [Category.{u} C]
  {G : Type} [Group G] {F : S ⥤ O} {A : Action G F} {π : O ⥤ FinPtd.{u + 1}} {e₀ e₁ : S}
  {he₀ : IsInitial e₀} {he₁ : IsTerminal e₁} {r₁ : Fin (π.obj (F.obj e₁)).card}
  {hr : ∀ (σ : G) (e : S) (r : Fin (π.obj (F.obj e)).card),
    InfinityCat.positionMap π ((A.act σ).app e ≫ F.map (he₁.from e)) r = some r₁}
  {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {Φ : Operation (functor A ⋙ π) × P.obj ⥤ C}
  (hΦ : Φ ⋙ p = (Operation.along (functor A) π).prod P.p) {T : D ⥤ Deck.{u + 1} G × S}
  {Φ' : Operation ((T ⋙ functor A) ⋙ π) × Q.obj ⥤ C}
  (hΦ' : Φ' ⋙ p = (Operation.along (T ⋙ functor A) π).prod Q.p)
  {q : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  (hT : (Operation.along T (functor A ⋙ π)).prod (𝟭 P.obj) ⋙ Φ = (𝟭 _).prod q.toFunctor ⋙ Φ')

include hlift hfac hW hT in
/-- **Universal edges over the whole arrow** are read as universal arrows over the reading of their
end on another prestack. -/
theorem isUniversalOver_wholeArrow
    (hE : ∀ (h : Q.toBasedCategory ⥤ᵇ
        (outputFibre hlift hfac (Ψ := functor A) (wholeArrow G he₀ e₁) 1 r₁).toBasedCategory)
      (w : toOperationFibre hlift hfac hΦ (outputOperation π (wholeArrow G he₀ e₁) 1 r₁) =
        q.comp h),
      IsPointEquivalence (pairLift (toOperationFibre hlift hfac hΦ
          (outputOperation π (wholeArrow G he₀ e₁) 0 r₁)) q
        (p := operationTransport p hlift hfac ((Operation.along (functor A) π).map
          ((isInitialWhole A he₀ he₁ hr).to _))) (q := h)
          (toOperationFibreMap hlift hfac hΦ ((isInitialWhole A he₀ he₁ hr).to _) ≫ eqToHom w)))
    (hb : IsUniversallyLeftAdjointable (deRhamMap (operationTransport p hlift hfac
      ((Operation.along (functor A) π).map ((isInitialWhole A he₀ he₁ hr).to
        (outputOperation π (wholeArrow G he₀ e₁) 1 r₁))))))
    {b : FinPtd.{u + 1}} {φ : b ⟶ FinPtd.of.{u + 1} 1}
    (hφ : wholeArrow G he₀ e₁ ⋙ functor A ⋙ π = ComposableArrows.mk₁ φ)
    {x y : (pullback (nerveMap (functor A)) (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :
        SSet.{u + 1}) _⦋0⦌} (e : Edge x y)
    (he : (pullback.fst (nerveMap (functor A)) (correspondenceFamily.proj _ _ _)).app _ e.edge =
      wholeArrow G he₀ e₁)
    (hu : IsUniversalEdge _ _ _ ((pullback.snd (nerveMap (functor A))
      (correspondenceFamily.proj _ _ _)).app _ e.edge))
    {z : (pullback (nerveMap (T ⋙ functor A)) (correspondenceFamily.proj
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :
        SSet.{u + 1}) _⦋0⦌}
    (hz : (alongOperators ω a T).app _ z = y)
    {x' : ((truncation 2).obj (valueTensor P.deRham).total).HomotopyCategory}
    {y' : ((truncation 2).obj (valueTensor Q.deRham).total).HomotopyCategory}
    (hx' : x' = HomotopyCategory.mk ((chainReading hc hΦ).app _ x))
    (hy' : y' = HomotopyCategory.mk ((chainReading hc hΦ').app _ z))
    {t : x' ⟶ (mapHo (pullValues (deRhamMap q))).obj y'}
    (ht : t ≍ HomotopyCategory.homMk (e.map (chainReading hc hΦ)).toTruncated) :
    LanglandsSpectral.IsUniversalOver (valuePositions P.deRham) (valuePositions Q.deRham)
      (mapHo (pullValues (deRhamMap q))) φ (𝟙 _) t := by
  obtain ⟨⟨τ, s, hs⟩, hx⟩ : ∃ x, (pullback.snd (nerveMap (functor A))
    (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).app _ e.edge = x := ⟨_, rfl⟩
  have hτ := CorrespondenceSimplex.fst_comp (moduleFamilyProj k) e.edge
  rw [hx] at hu hτ
  have hτ' : wholeArrow G he₀ e₁ ⋙ functor A = τ :=
    (congrArg (· ⋙ functor A) he).symm.trans hτ
  subst hτ'
  exact isUniversalOver_chainReading_along hlift hfac hc hW hΦ hΦ' hT hs e he hx r₁ hz (hu r₁)
    (isInitialWhole A he₀ he₁ hr) hE hb hφ hx' hy' ht

end SatakeTheory.MainEquivalence.Deck

end
