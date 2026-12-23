import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FunctorExists
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.LeviSatakeMaps
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RadicalLines

/-!
# The Langlands functor of the centraliser of a cocharacter

Let `M` be the centraliser of a dominant cocharacter of a reductive group `G`.  For every Satake
functor of `G` there is a Langlands functor of `M` whose Satake functor belongs to it.

## Main result

* `SatakeTheory.MainEquivalence.exists_leviLanglandsFunctor`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  ClassicalLanglands HopfAlgebra SatakeTheory.Parabolic SatakeTheory.CoarseFunctor SatakeTheory.Tori
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ]

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd A B : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]

/-- **The Langlands functor of the centraliser of a dominant cocharacter `μ`**, with a Satake
functor that belongs to one of the whole group for a Borel subgroup for which `-μ` is dominant. -/
theorem exists_leviLanglandsFunctor (hG : HopfAlgebra.IsReductive k H)
    {P : HopfAlgebra.Pinning k H Λ} (hGd : HopfAlgebra.IsReductive k Hd)
    {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {BG BM : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    {L : StackLine (bunStack X (hopfGroup k H))} (hL : IsDetLine L)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {l : Module.Dual ℤ Λ →+ ℤ}
    {π : Hd →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD : IsLeviDatum Pd.torus l π ι ρ ζ) {ηM : classifyingPoints k B ⟶ BM.obj}
    (hηM : IsClassifyingStack k B ηM) {μ : Λ →+ ℤ} (hμ : P.IsDominant μ)
    {Pd' : HopfAlgebra.Pinning k B (Module.Dual ℤ Λ)} (hdual' : (leviPinning hG P hμ).IsDual Pd')
    (hPd' : Pd'.torus.comp (ι.comp π) = Pd.torus)
    -- the other Borel subgroup
    {I Y : Type u} [Finite I] [AddCommGroup Y] {D : RootDatum I Λ Y} [D.IsReduced]
    (R : RootDecomposition P.torus D) {b : D.Base} (hb₀ : ∀ j ∈ b.support, μ (D.root j) ≤ 0)
    (hb : leviBorelTorus hG (R.toBorelTorus P.isMaximalTorus b) μ =
      leviBorelTorus hG P.toBorelTorus μ) :
    ∃ (Qd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ))
      (L' : StackLine (bunStack X (hopfGroup k (H ⧸ fixedIdeal (innerAction P.torus) μ))))
      (S' : representationFamily X BM ⟶
        (automorphicFamily k (H ⧸ fixedIdeal (innerAction P.torus) μ) X : SSet.{u + 1}))
      (coeff' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (point k))
      (c' : (LanglandsStatement.halfTwisted L' : SSet.{u + 1}) ⟶ QCoh (localSystems X BM))
      (e' : StableHomotopy (isStableCategory_qcoh (localSystems X BM)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L'))
      (hp : ∀ a ∈ fixedIdeal (innerAction (R.toPinning P.isMaximalTorus b).torus) (-μ),
        Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal (innerAction P.torus) μ) a = 0),
      Qd.torus = Pd.torus ∧ (R.toPinning P.isMaximalTorus b).IsDual Qd ∧ IsDetLine L' ∧
        IsSatakeMap (leviPinning hG P hμ).toBorelTorus Pd'.toBorelTorus ηM S' ∧
        IsLeviSatake (R.toPinning P.isMaximalTorus b) (leviPinning hG P hμ) (-μ)
          (Bialgebra.Quotient.mkBialgHom (R := k) _) Qd Pd' η ηM θ S S' ∧
        IsVacuumCoefficient (leviPinning hG P hμ) θ coeff' ∧ SSet.PreservesSmallColimits.{u} c' ∧
        HasLanglandsLaws ηM S' coeff' c' ∧
        Nonempty (e' ⊣ StableHomotopy.map (isStableCategory_halfTwisted L')
          (isStableCategory_qcoh (localSystems X BM)) c') ∧
        Nonempty (StackLine.Iso
          (L'.tensor ((radicalLine _ hp hθ).tensor (radicalLine _ hp hθ)))
          (L.pullback (bunHopfMap X (Bialgebra.Quotient.mkBialgHom (R := k)
            (fixedIdeal (innerAction P.torus) μ))))) := by
  have hM := isReductive_levi hG P.toBorelTorus μ
  have := hD.connectedSpace
  have hp : RingHom.ker (Bialgebra.Quotient.mkBialgHom (R := k)
      (fixedIdeal (innerAction P.torus) μ)) =
        fixedIdeal (innerAction (R.toPinning P.isMaximalTorus b).torus) (-μ) :=
    Ideal.mk_ker.trans (show fixedIdeal (innerAction P.torus) (-μ) =
      fixedIdeal (innerAction P.torus) μ by simp [fixedIdeal]).symm
  have h := exists_isLeviSatake hG hGd hdual hη hθ hθω hS hD hηM hμ hdual' hPd' R hb₀ hb
  obtain ⟨Qd, S', hQt, hQ, hS', hSS⟩ := h
  have h₁ := exists_langlandsFunctor_of_isSatakeMap hM (hD.isReductive (P := Pd.toBorelTorus) hGd)
    hθ hθω hηM hS'
  obtain ⟨L', coeff', c', e', hL', hcoeff', hc₁, hc₂, hadj'⟩ := h₁
  exact ⟨Qd, L', S', coeff', c', e', fun a ha => RingHom.mem_ker.1 (hp ▸ ha), hQt, hQ, hL', hS',
    hSS, hcoeff', hc₁, hc₂, hadj', nonempty_tensor_radicalLine_iso hG
      (R.toPinning P.isMaximalTorus b).toBorelTorus hθ hθω _
      (injective_map_of_surjective Ideal.Quotient.mk_surjective)
      (mem_idealLie_iff_of_ker_eq Ideal.Quotient.mk_surjective hp) hL hL'⟩

end SatakeTheory.MainEquivalence

end
