import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SplitLimits
import Canon.Lemmas.MainEquivalence.Regular.PairSlices
import Canon.Lemmas.MainEquivalence.Regular.RegularCovectors
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.CrystalPairs

/-!
# Covectors near a split pair of least degree

A split pair of a crystal consists of a torus bundle and differentials for the simple roots. We
take a pair of least degree and a covector of the crystal whose form agrees with the pair in
weights at least 2, on a bundle that the pair gives by an automorphism of positive weight. The
frames of the bundle at the generic point in which the form has this shape give split pairs of the
same crystal, so none of them has a smaller degree. Hence the covector lies in the slice of the
pair, also where the differentials have zeros.

## Main results

* `SatakeTheory.MainEquivalence.exists_mem_extensions_commutator_of_degree_le`: the derivation whose
  brackets double the form.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicSet ClassicalLanglands
  ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor CurveField HopfAlgebra
  KaehlerDifferential LanglandsSpectral LanglandsStatement RightComodule TensorProduct
  DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation
open HopfAlgebra.AffineTorsor (translateLeft unit verticalValue)
open Multiplicative (ofAdd)

/-- The degree of a split pair as a sum over the places. -/
theorem CurveField.SplitPair.degree_eq_finsum {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [CharZero k] [IsCurveField k K] {M ι : Type*} [AddCommGroup M] {α : ι → M}
    (p : SplitPair k K α) (ρ : M) : p.degree ρ = ∑ᶠ y, p.divisor y ρ :=
  (finsum_eq_sum_of_support_subset _ fun y hy ↦ Finsupp.mem_support_iff.2 fun h ↦
    hy (by rw [h]; rfl)).symm

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {ι : Type u}
  [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b : D.P.Base}
  {P : BorelTorus k H Λ} {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}
  {l : ι → Module.Dual k w.curve.A} {T₀ : TwoChartTorsor H w.curve k}
  {τ₀ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₀}
  {τ₁ : AffineTorsor.Hom (Algebra.ofId k _) (unit k H) T₀.P₁}
  (hT : translateLeft (overlapPoint D w.point k) (T₀.ι₁.mapTrivialisation τ₁) =
    T₀.ι₀.mapTrivialisation τ₀) {e : Module.End k T₀.P}
  (he : e = (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀)
    ((Int.castAddHom (k ⊗[k] w.curve.A)).comp (-D.level b), 0)).1)
  (hl : ∀ j, l j ≠ 0 ↔ b.height j = 1) {f : Module.Dual k (Module.End k T₀.P)}
  (hf : ∀ c a, f (cellDerivation D (T₀.ι₀.mapTrivialisation τ₀) (c, a)).1 =
    ∑ j, l j (Algebra.TensorProduct.lid k w.curve.A (a j)))
  {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)

include hT he hl hf in
/-- **A covector near a split pair of least degree** has a derivation on both charts with the
leading term of the pair whose brackets double the form. -/
theorem exists_mem_extensions_commutator_of_degree_le (hG : IsReductive k H)
    (hD : Function.Surjective D.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    {p : RootPair X D b} (hp : w.IsPair l p)
    (hmin : ∀ q ∈ splitPairs D b α, p.degree (-b.twoRho) ≤ q.degree (-b.twoRho))
    {θ : AffineTorsor.Hom (AlgHom.id k (k ⊗[k] w.curve.A)) T₀.P T₀.P}
    (hθ : θ.toAlgHom.toLinearMap - 1 ∈ e.raising 1)
    {τ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of k)).asOver (Spec (.of k)))} {q₀ : (T₀.twist θ).P₀.torsor.tot ⟶ τ.tot}
    {q₁ : (T₀.twist θ).P₁.torsor.tot ⟶ τ.tot} (hτ : IsRealisation τ (T₀.twist θ) q₀ q₁)
    {ξ : (T₀.twist θ).AdjointForm} {m : Module.Dual k (Module.End k T₀.P)}
    (hα : IsCovectorOf α
      (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀.twist θ, q₀, q₁, hτ⟩) ξ hμ))
    (hξ : ∀ (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t),
        IsNilpotentAt ht
          (AdjointForm.covector (b := ⟨.of k k, τ⟩) (B := ⟨T₀.twist θ, q₀, q₁, hτ⟩) ξ hμ))
    (hm : ∀ κ η, (∀ a, κ.1 a = -η a) → m η = ξ.toFun κ)
    (hmf : ∀ v ∈ verticalDerivations T₀.P, v ∈ e.raising 2 → m v = f v) :
    ∃ x ∈ extensions T₀.ι₀, x ∈ extensions (T₀.twist θ).ι₁ ∧ x - e ∈ e.raising 1 ∧
      ∀ v ∈ verticalDerivations T₀.P, m (x.commutator v) = 2 * m v := by
  classical
  have hψ := isFunctionField_ofOverlap w.cover
  have : IsDedekindDomain (k ⊗[k] w.curve.A₀) := w.cover.isDedekindDomain₀ k
  have : IsDedekindDomain (k ⊗[k] w.curve.A₁) := w.cover.isDedekindDomain₁ k
  let s : (T₀.twist θ).RationalPoint (FunctionField.ofOverlap w.cover) :=
    ⟨(FunctionField.ofOverlap w.cover).comp (trivialSection (T₀.ι₀.mapTrivialisation τ₀)),
      fun a ↦ congrArg (FunctionField.ofOverlap w.cover)
        (trivialSection_algebraMap (T₀.ι₀.mapTrivialisation τ₀) a)⟩
  obtain ⟨Φ, hΦ, hd, h₁, h₀⟩ := exists_differential_twist he hl hf hμ hτ hm hmf (s := s) rfl
  obtain ⟨η, hη⟩ := exists_form_ne_zero k (FunctionField X)
  obtain ⟨σ, hσ⟩ := exists_coadjointValue_smul_eq hη Φ
  obtain ⟨β, hβ, hβd⟩ := exists_borelForm_twist hψ hT he hθ (s := s) rfl
  refine exists_mem_extensions_commutator_of_vertical hψ he hm (s := s) rfl hΦ
    (s.exists_vertical_lie_eq hψ hG hD hη hσ (hd.isNilpotentCoadjoint hξ hη hσ) h₁ h₀ hβ
      (fun i hi ↦ two_pos.trans_eq (b.coroot'_twoRho hi).symm) fun q hq hΦq b' hb' β' hβ' ↦ ?_)
  -- the form in the moved frame gives a split pair of the crystal
  obtain ⟨p', hp', -, h⟩ := hd.exists_isCovectorAt (g := q)
    (η := fun i ↦ if b.height i = 1 then Φ ((D.isRootHom i).rootTangent _) else 0) hev hb'
    (fun c a ↦ (hΦq c a).trans (by simp only [Finset.sum_filter, smul_ite, smul_zero]))
    (fun i hi ↦ if_neg fun h ↦ hi (show 0 < b.height i by omega))
    (fun i hi ↦ by
      rw [if_pos (b.height_one_of_mem_support hi)]
      exact h₁ i (b.height_one_of_mem_support hi)) hβ'
  have h₂ := hmin p' (hα.exists_isSplitCovector hG hD hb' h)
  have h₃ (χ : Λ) : p'.degree χ = β'.degree χ := by
    rw [p'.degree_eq_finsum, hp']
    exact finsum_neg_distrib _
  have h₄ (χ : Λ) : p.degree χ = β.degree χ := by
    rw [p.degree_eq_finsum, hβd, ← finsum_neg_distrib]
    exact finsum_congr fun y ↦ (hp.divisor_apply y χ).trans (finsum_neg_distrib _)
  rwa [h₃, h₄, map_neg, map_neg, neg_le_neg_iff] at h₂

end SatakeTheory.MainEquivalence
