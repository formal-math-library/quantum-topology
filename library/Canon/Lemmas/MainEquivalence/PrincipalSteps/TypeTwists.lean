import Canon.Lemmas.MainEquivalence.DeepBundles.TwistEquivalence
import Canon.Lemmas.MainEquivalence.DeepCoweights.TwistedTypes
import Canon.Lemmas.MainEquivalence.Reduced.LeviReduction
import Canon.Lemmas.MainEquivalence.Reduced.TwistedDegrees
import Canon.Lemmas.MainEquivalence.Reduction.UniversalSmooth
import Canon.Lemmas.MainEquivalence.Transversality.RegularPoints

/-!
# Twists of the bundles of one type

A coweight that vanishes on the simple roots where a deep bundle does not reach its bounds moves the
bounds. The bundle comes from the centraliser of the coweight, and there it is the twist of a bundle
with the bounds before the move.

## Main results

* `HopfAlgebra.CellDatum.HasDegrees.of_familyAlong`: degrees of induced bundles.
* `HopfAlgebra.CellDatum.exists_forall_divisorTwist`: deep bundles are twists.
-/

noncomputable section

universe u

open AlgebraicSet CurveField HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCurve)

/-- Inverse twists. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.twist_twist {k H R : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] {C : TwoChartCurve k} (T : TwoChartTorsor H C R)
    {θ θ' : AffineTorsor.Hom (AlgHom.id k _) T.P T.P}
    (h : ∀ a, θ'.toAlgHom (θ.toAlgHom a) = a) : (T.twist θ).twist θ' = T :=
  congrArg (fun i ↦ ({ T with ι₁ := i } : TwoChartTorsor H C R))
    (AffineTorsor.Hom.ext (AlgHom.ext fun a ↦ h (T.ι₁.toAlgHom a)))

namespace HopfAlgebra.CellDatum

variable {k H F Λ : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup Λ] [AddCommGroup Y] [Field F] [Algebra k F] {D : CellDatum k H ι Λ Y} {b : D.P.Base}
  {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F}

/-- Induced bundles have the degrees of the bundle. -/
theorem HasDegrees.of_familyAlong {L : Type u} [CommRing L] [HopfAlgebra k L] {φ : H →ₐc[k] L}
    {W : TwoChartTorsor L C k} {μ : Λ →+ ℤ} (h : D.HasDegrees b φ ψ W μ)
    {T : TwoChartTorsor H C k} (r : FamilyAlong φ T W) :
    D.HasDegrees b (BialgHom.id k H) ψ T μ := by
  obtain ⟨w, β, m, rfl, hm⟩ := h
  refine ⟨w.map r, β, β.point, rfl, fun x ↦ ⟨rfl, ?_⟩⟩
  rw [← (hm x).1, ← RationalPoint.map_act]
  exact (hm x).2.map

variable [IsAlgClosed k] [IsCurveField k F]

/-- Bundles under the centraliser of a coweight are twists by it. -/
theorem HasDegrees.exists_divisorTwist_eq {δ : ℕ}
    (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) {ν μ : Λ →+ ℤ}
    {U : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) ν) C k}
    (h : D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ U μ) :
    ∃ W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) ν) C k, W.divisorTwist = U ∧
      D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ W (μ - δ • ν) := by
  have hz : IsCentralPoint (torusPoint
      (leviTorus D.torus ν : H ⧸ fixedIdeal (innerAction D.torus) ν →ₐ[k] AddMonoidAlgebra k Λ)
      (SatakeTheory.Parabolic.cocharacterPoint (-ν) k)) :=
    isCentralPoint_torusPoint_of_forall _ _ fun x hx ↦ by
      change LaurentPolynomial.T (-ν x) = 1
      rw [hx, neg_zero, LaurentPolynomial.T_zero]
  refine ⟨U.twist (hz.torsorHom _ (Algebra.TensorProduct.includeRight.comp C.coordinatePowers)),
    ?_, ?_⟩
  · refine U.twist_twist fun a ↦ MainEquivalence.torsorHom_torsorHom hz _ ?_ _ _ a
    rw [← torusPoint_mul]
    refine (congrArg _ (MonoidHom.ext fun x ↦ ?_)).trans (torusPoint_one _)
    change LaurentPolynomial.T (ν x.toAdd) * LaurentPolynomial.T (-ν x.toAdd) = 1
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  · have := h.twist hδ hz rfl
    rwa [smul_neg, ← sub_eq_add_neg] at this

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Finite ι]
  [Module.Finite ℤ Λ] [D.P.IsReduced] (hψ : TwoChartCurve.IsFunctionField ψ) (hH : IsReductive k H)
  {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ} {κ : Fin r → H}
  {χ : Fin r → Λ} (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) {δ : ℕ}
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))

include hψ hH hκ hκχ hδ

/-- **Deep bundles are twists** of bundles with other bounds. -/
theorem exists_forall_divisorTwist : ∃ N : ℚ, ∀ {J : Set b.support} {θ : b.support → ℤ}
      {d : Fin r → ℤ} {ν : Λ →+ ℤ}, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      (∀ j : b.support, 0 ≤ ν (D.P.root j)) → (∀ j ∉ J, ν (D.P.root j) = 0) →
      ∀ T : TwoChartTorsor H C k, D.HasDegreesLE V κ δ (genus k F)
        (fun i ↦ θ i + δ * ν ((V i).weight 0)) (fun a ↦ d a + δ * ν (χ a)) T →
      (∀ j ∈ J, ¬ T.LineDegreeLE (V j).c δ (genus k F) (θ j + δ * ν ((V j).weight 0) - 1)) →
      ∃ (W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) ν) C k)
        (T₀ : TwoChartTorsor H C k) (μ : Λ →+ ℤ),
        Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T₀ W) ∧
        Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T W.divisorTwist) ∧
        D.HasDegrees b (BialgHom.id k H) ψ T₀ μ ∧ μ ∈ D.degreeSet V χ (genus k F) J θ d ∧
        D.HasDegreesLE V κ δ (genus k F) θ d T₀ := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨N₁, hN₁⟩ := exists_forall_degree_mem V hψ hδ hH hκ hκχ
  obtain ⟨N₂, hN₂⟩ := exists_forall_lt_root V (c := 2 * genus k F) (by positivity) (2 * genus k F)
  obtain ⟨N₃, hN₃⟩ := exists_forall_lineDegreeLE_iff hψ hδ V
  refine ⟨max (max N₁ N₂) (max N₃ 0), fun {J θ d ν} hθ hν hνJ T hT hTJ ↦ ?_⟩
  have hN i : N₁ ≤ ∑ j, weightMatrix V i j * θ j ∧ N₂ ≤ ∑ j, weightMatrix V i j * θ j ∧
      N₃ ≤ ∑ j, weightMatrix V i j * θ j ∧ 0 ≤ ∑ j, weightMatrix V i j * θ j := by
    simpa only [max_le_iff, and_assoc] using hθ i
  have hθ' i : ∑ j, weightMatrix V i j * θ j ≤
      ∑ j, weightMatrix V i j * (θ j + δ * ν ((V j).weight 0) : ℤ) := by
    have h1 : (0 : ℚ) ≤ δ * ν (D.P.root i) :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hν i)
    rw [eq_sum_weightMatrix V, Finset.mul_sum] at h1
    refine (le_add_of_nonneg_right h1).trans_eq ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  obtain ⟨s, β, hs, hβ⟩ := hN₁ J _ _ (fun i ↦ (hN i).1.trans (hθ' i)) T hT hTJ
  have hν' (j) (hj : j ∈ b.support) : (-ν) (D.P.root j) ≤ 0 := neg_nonpos.2 (hν ⟨j, hj⟩)
  have hroot := hN₂ (J := {j | 0 < ν (D.P.root j)}) (l := -ν) (fun j hj ↦ neg_neg_of_pos hj)
    (fun j hj ↦ neg_eq_zero.2 (le_antisymm (not_lt.1 hj) (hν j))) _
    (fun i ↦ (hN i).2.1.trans (hθ' i)) β.degree hβ.1 hβ.2.1
    fun j hj ↦ hβ.2.2.1 j (by_contra fun h ↦ hj.ne' (hνJ j h))
  have hU := RationalPoint.exists_levi hψ hs (fun i hi ↦ hi.apply_root_nonpos hν') fun i hi ↦ by
    have := hroot i hi
    omega
  have key {I I' : Ideal H} [I.IsHopfIdeal k] [I'.IsHopfIdeal k] (h : I = I')
      (hI : ∃ U : TwoChartTorsor (H ⧸ I) C k,
        Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T U) ∧
        D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ U β.degree) :
      ∃ U : TwoChartTorsor (H ⧸ I') C k,
        Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) T U) ∧
        D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ U β.degree := by
    subst h
    exact hI
  obtain ⟨U, hTU, hU⟩ := key (I' := fixedIdeal (innerAction D.torus) ν) (by simp [fixedIdeal]) hU
  obtain ⟨W, rfl, hW⟩ := hU.exists_divisorTwist_eq hδ
  have : Algebra.FinitePresentation k (H ⧸ fixedIdeal (innerAction D.torus) ν) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨T₀, ⟨e⟩⟩ := nonempty_familyAlong (Bialgebra.Quotient.mkBialgHom (R := k) _) W
  have hT₀ := hW.of_familyAlong e
  have hμ := sub_mem_degreeSet V (fun i ↦ (hN i).2.2.2) hνJ hβ
  refine ⟨W, T₀, _, ⟨e⟩, hTU, hT₀, hμ, ?_⟩
  obtain ⟨w, β₀, m, hdeg, hm⟩ := hT₀
  rw [← hdeg] at hμ
  have hw (x) : (w.act (β₀.point x)).IsRegularAt x := (hm x).1 ▸ (hm x).2
  exact (hasDegreesLE_iff V hψ hw hδ hκ hκχ).2
    ⟨(hN₃ θ (fun i ↦ (hN i).2.2.1) T₀ w β₀ hw hμ.1).1.2 hμ.2.1, hμ.2.2.2⟩

end HopfAlgebra.CellDatum

end
