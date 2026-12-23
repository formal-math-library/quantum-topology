import Canon.Lemmas.MainEquivalence.DeepBundles.LeviTypeOpen
import Canon.Lemmas.MainEquivalence.DeepBundles.MemberKernels
import Canon.Lemmas.MainEquivalence.DeepBundles.PositiveReductions

/-!
# Isomorphisms of families of deep bundles keep the positive part

Two families of bundles under a Levi subgroup of one large type, with isomorphic induced bundles,
have the same reductions to the parabolic subgroup of the positive roots.

## Main results

* `HopfAlgebra.CellDatum.HasLeviType.exists_familyAlong`
-/

noncomputable section

universe u

open ClassicalLanglands.BunG CurveField LanglandsSpectral PositiveGradedBialgebra
  SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

namespace HopfAlgebra.CellDatum

variable {k H X ι Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X]
  [AddCommGroup Y] [Finite ι] [Module.Finite ℤ X] [Module.Free ℤ X] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] (R : RootDecomposition D.torus D.P) {b : D.P.Base} {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {J : Set b.support} {l : X →+ ℤ}
  (hJ : ∀ j ∈ J, l (D.P.root j) < 0) (hJ' : ∀ j ∉ J, l (D.P.root j) = 0)
  {F : Type u} [Field F] [Algebra k F] [IsCurveField k F] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))

include R hJ hJ' hψ hδ

/-- **Isomorphisms of families of deep bundles keep the positive part.** -/
theorem HasLeviType.exists_familyAlong {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] {θ : b.support → ℤ}
    {W W' : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C A}
    (hW : HasLeviType V J δ (genus k F) θ W) (hW' : HasLeviType V J δ (genus k F) θ W')
    {T : TwoChartTorsor H C A}
    {E : TwoChartTorsor (H ⧸ attractorIdeal (innerAction D.torus) (-l)) C A}
    (e : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal _ (-l))) T E)
    (q : FamilyAlong (inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal _ l)) E W)
    (r' : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) (fixedIdeal _ l)) T W') :
    ∃ q' : FamilyAlong (inclusionHom (k := k) (attractorIdeal_neg_le_fixedIdeal _ l)) E W',
      q'.hom₀.toAlgHom.comp e.hom₀.toAlgHom = r'.hom₀.toAlgHom ∧
        q'.hom₁.toAlgHom.comp e.hom₁.toAlgHom = r'.hom₁.toAlgHom :=
  exists_familyAlong_comp_eq_of_members (fun _ ↦ rfl) Ideal.Quotient.mk_surjective e r'
    fun x _ _ _ _ ε w' e' r'' ↦ by
      obtain ⟨W₁, ⟨w⟩⟩ := W.exists_hom x
      obtain ⟨q', -⟩ := q.exists_familyAlong_hom ε w
      exact HasLeviType.apply_eq_zero R V hJ hJ' hψ hδ (hW.of_hom hJ hJ' w) (hW'.of_hom hJ hJ' w')
        e' q' r''

end HopfAlgebra.CellDatum
