import Canon.Lemmas.MainEquivalence.Families.Proofs.NaturalColours

/-!
# Readings at colours

The readings of the sheaves on the spaces over the operations of Hecke actions at tuples of colours
depend only on the colours of these sheaves.

## Main results

* `SatakeTheory.MainEquivalence.isIso_read_of_isIso_keepColours`
-/

universe u

open CategoryTheory Limits SSet Simplicial AlgebraicGeometry ClassicalLanglands DerivedGeometry
  HopfAlgebra InfinityCat LanglandsTheory LanglandsStatement SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hL in
/-- **Readings at colours** depend only on the colours. -/
theorem isIso_read_of_isIso_keepColours {ρ : HeckeOperation.{u}} {Y : RootTuple ρ}
    (hY : ∀ s, ∃ a, HeckeActionOperad.algebraEmbedding.toFun Y.tuple.whole a = Y.tuple.position s)
    {x y : ((truncation 2).obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})).HomotopyCategory}
    {e : x ⟶ y} (he : IsIso ((mapHo (globalAutomorphicFamily.keepColours χ hχ)).map e)) (h₁ h₂)
    (h : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsHomLift
      ((RootTuple.operator ρ).map (𝟙 Y)) e) :
    IsIso (((ImagedReadings.ofFamily (hlift := hlift) (hfac := hfac) (isPullback_globalChains χ hχ)
      hF hA (globalAutomorphicFamily χ hχ).ι rfl).read ρ).map
        (⟨𝟙 Y, e, h⟩ : (⟨Y, x, h₁⟩ : BaseChange _ _) ⟶ ⟨Y, y, h₂⟩)) := by
  obtain ⟨U, -, h'⟩ := exists_read_eq_restrictBase (hlift := hlift) (hfac := hfac) hF hL hA ρ
  let κ := (atColours ρ).ι ⋙ RootTuple.operator ρ
  let g : (⟨⟨Y, hY⟩, x, h₁⟩ : BaseChange κ (indexFunctor (globalAutomorphicFamily.proj χ hχ))) ⟶
      ⟨⟨Y, hY⟩, y, h₂⟩ := ⟨𝟙 _, e, h⟩
  have : IsIso ((restrictBase (globalAutomorphicFamily.keepColours_proj χ hχ) κ).map g) :=
    BaseChange.isIso_of_isIso _ (IsIso.id _) he
  exact (NatIso.isIso_map_iff (eqToIso h') g).2
    (inferInstanceAs (IsIso (U.map ((restrictBase _ κ).map g))))

end SatakeTheory.MainEquivalence

end
