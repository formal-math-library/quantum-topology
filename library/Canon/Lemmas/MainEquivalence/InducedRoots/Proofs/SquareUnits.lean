import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RootProducts
import Canon.Lemmas.MainEquivalence.InducedRoots.SquareUnits

/-!
# One unit compares the squares of products of canonical roots

Over a map from a chain on the curve to one on discs with one run of steps, the products of the
canonical root of the run with the ratios of a line have squares, which are the ratios of another
line up to one unit.

## Main results

* `MainEquivalence.existsUnique_isSquareUnit`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory
open SatakeTheory.Tori (bunHopfMap)
open scoped TensorProduct

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F : AdjointForm k H}

set_option backward.isDefEq.respectTransparency false in
/-- The square of the canonical root of a run, over the algebra of the chain. -/
theorem exists_square_spinorRoot (A : ChainPoint.{u, w} X (hopfGroup k H))
    (hA : hasSpinorChart 𝒜 F A) (D : RootSet A.operation) :
    ∃ q : ((spinorRoot hH 𝒜 F).obj ⟨A, hA⟩).root D ⊗[A.algebra]
        ((spinorRoot hH 𝒜 F).obj ⟨A, hA⟩).root D →ₗ[A.algebra] A.RunDet D,
      Function.Bijective q ∧ ∀ t, ((spinorRoot hH 𝒜 F).obj ⟨A, hA⟩).square D t = q t := by
  have := hA.choose_spec.subsingleton
  exact ⟨((hA.choose_spec.toSpinorSpace hH).square hH D).map,
    ((hA.choose_spec.toSpinorSpace hH).square hH D).bijective, fun _ => rfl⟩

variable [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')] {hH' : IsReductive k H'} {π : H →ₐc[k] H'}
  {F' : AdjointForm k H'} {R L' : StackLine (bunStack X (hopfGroup k H'))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
  {P : ObjectProperty (ChainPoint.{u, w} X (hopfGroup k H'))}
  {hP : ∀ B, P B → hasSpinorCharts π 𝒜 F F' B} {M : RootProduct hH hH' R hP}
  {χ : RatioFamily.{u, w} L} {χ' : RatioFamily.{u, w} L'}
  {A : GlobalChain.{u, w} X (hopfGroup k H')} {B : ColourChain.{u, w} X (hopfGroup k H')}
  [Subsingleton (RootSet B.chain.operation)]

/-- For one run of steps it is enough to compare the squares there. -/
theorem isSquareUnit_iff (D : RootSet B.chain.operation) {f : CrossChain A B} {hB : P B.chain}
    {v : (B.chain.algebra)ˣ} :
    IsSquareUnit i M χ χ' f hB v ↔
      ∀ (c : f.LineRatio L' D.before D.after rfl rfl)
        (r r' : f.LineRatio R D.before D.after rfl rfl)
        (t : chartedLine hH' (hP _ hB) D ⊗[B.chain.algebra] chartedLine hH' (hP _ hB) D),
        (chartedColour hH' (hP _ hB)).square D t = χ' f D c →
          (inducedRootColour hH (hP _ hB)).square D
              (TensorProduct.map (M.mul f hB D r) (M.mul f hB D r') t) =
            (v : B.chain.algebra) • χ (crossMap (inducedGlobal π A) (induced π B.chain) f) D
              (lineRatio i (inducedGlobal π A) (induced π B.chain) f D.before D.after rfl rfl
                (tensorRatio f c (tensorRatio f r r'))) := by
  refine ⟨fun h => h.square_eq D, fun h => ⟨fun D' => ?_⟩⟩
  have e : D' = D := Subsingleton.elim _ _
  subst e
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- **One unit compares the squares** of products of canonical roots with the ratios of lines. -/
theorem existsUnique_isSquareUnit [Nonempty (RootSet B.chain.operation)] (hχ : IsDetRatio χ)
    (hχ' : IsDetRatio χ') (f : CrossChain A B) (hB : P B.chain) :
    ∃! v : (B.chain.algebra)ˣ, IsSquareUnit i M χ χ' f hB v := by
  obtain ⟨D⟩ := ‹Nonempty (RootSet B.chain.operation)›
  have hL (K : StackLine (bunStack X (hopfGroup k H'))) (n : ChainNode B.chain.operation) hn :
      Module.Invertible A.algebra (f.cutLine K n hn) := K.invertible (f.cutPoint n hn)
  obtain ⟨q, hq, h₁⟩ : ∃ q : chartedLine hH' (hP _ hB) D ⊗[B.chain.algebra]
      chartedLine hH' (hP _ hB) D →ₗ[B.chain.algebra] B.chain.RunDet D, Function.Bijective q ∧
        ∀ t, (chartedColour hH' (hP _ hB)).square D t = q t :=
    exists_square_spinorRoot B.chain (hP _ hB).1 D
  obtain ⟨q', hq', h₂⟩ : ∃ q : inducedLine hH (hP _ hB) D ⊗[B.chain.algebra]
      inducedLine hH (hP _ hB) D →ₗ[B.chain.algebra]
        (inducedColour (induced π B.chain)).chain.RunDet D, Function.Bijective q ∧
          ∀ t, (inducedRootColour hH (hP _ hB)).square D t = q t :=
    exists_square_spinorRoot (inducedColour (induced π B.chain)).chain (hP _ hB).2 D
  have hψ : Submodule.span _ (Set.range
      ((χ (crossMap (inducedGlobal π A) (induced π B.chain) f) D).comp (lineRatio i
        (inducedGlobal π A) (induced π B.chain) f D.before D.after rfl rfl).toLinearMap)) = ⊤ :=
    (congrArg (Submodule.span B.chain.algebra)
      ((lineRatio i (inducedGlobal π A) (induced π B.chain) f D.before D.after rfl
        rfl).surjective.range_comp _)).trans
          (hχ.span_range (crossMap (inducedGlobal π A) (induced π B.chain) f) D)
  have := LanglandsSpectral.invertible_runDet_chainPoint hH
    (inducedColour (induced π B.chain)).chain D
  exact (existsUnique_congr fun v => (isSquareUnit_iff i D).trans <| forall_congr' fun c =>
    forall_congr' fun r => forall_congr' fun r' => forall_congr' fun t =>
      imp_congr ⟨(h₁ t).symm.trans, (h₁ t).trans⟩ ⟨(h₂ _).symm.trans, (h₂ _).trans⟩).2 <|
    existsUnique_square_eq_smul hq hq'.surjective (hχ'.span_range f D) (M.span_mul f hB D) hψ

end MainEquivalence
