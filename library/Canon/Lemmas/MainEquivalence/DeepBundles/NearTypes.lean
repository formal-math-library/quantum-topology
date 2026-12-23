import Canon.Lemmas.MainEquivalence.DeepBundles.InverseMaps
import Canon.Lemmas.MainEquivalence.DeepBundles.PointMembers
import Canon.Lemmas.MainEquivalence.DeepCoweights.DeepEntries
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothInduced
import Canon.Lemmas.MainEquivalence.PrincipalSteps.TypeTwists
import Canon.MainEquivalence.DegreePart
import Canon.MainEquivalence.LeviBundle

/-!
# Bundles near a deep one have one deep type

Let `M` be the Levi subgroup of a one-parameter group `l` with negative values at the simple roots
in `J` and zero at the others. The bundles for `M` whose degrees are near those of a large multiple
of `l`, and fixed for the highest weights in `J`, have one deep type.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_hasLeviType_of_hasDegrees`: deep types from degrees.
* `HopfAlgebra.CellDatum.exists_forall_exists_hasLeviType`: the common type.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open AlgebraicGeometry AlgebraicSet CurveField ClassicalLanglands ClassicalLanglands.BunG
open LanglandsTheory.BunPicard LanglandsSpectral LanglandsStatement MainEquivalence
open PositiveGradedBialgebra SatakeTheory.Parabolic TensorProduct
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace HopfAlgebra.CellDatum

variable {k H Λ ι Y F : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι Λ Y}
  [D.P.IsReduced] {b : D.P.Base} [Field F] [Algebra k F] [IsCurveField k F] {δ : ℕ}
  {J : Set b.support} {l : Λ →+ ℤ} (hJ : ∀ j ∈ J, l (D.P.root j) < 0)
  (hJ' : ∀ j ∉ J, l (D.P.root j) = 0) {n : b.support → ℕ}
  (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ} {κ : Fin r → H} {χ : Fin r → Λ}
  (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
  (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1)

section Families

variable {C : TwoChartCurve k} {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ)
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k))))

include hψ hδ hJ hJ' hκ hκχ in
/-- **Bundles under a Levi subgroup with degrees near a deep type** have this type. -/
theorem exists_forall_hasLeviType_of_hasDegrees {B : ℤ} (hB : 0 ≤ B) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {W : TwoChartTorsor (H ⧸ fixedIdeal (innerAction D.torus) l) C k} {μ : Λ →+ ℤ},
        D.HasDegrees b (Bialgebra.Quotient.mkBialgHom (R := k) _) ψ W μ →
        (∀ i ∈ b.support, -B ≤ μ (D.P.root i)) → (∀ i, μ ((V i).weight 0) ≤ θ i) →
        (∀ j ∈ J, μ ((V j).weight 0) = θ j) → HasLeviType V J δ (genus k F) θ W ∧
          ∀ {T : TwoChartTorsor H C k} (_ : FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
            (fixedIdeal (innerAction D.torus) l)) T W),
            D.HasDegreesLE V κ δ (genus k F) θ (fun a ↦ μ (χ a)) T := by
  obtain ⟨N, hN⟩ := exists_forall_lt_sub_weight V hB (2 * genus k F + δ)
  refine ⟨N, fun θ hθ W μ h hμ hμθ hμJ ↦ ?_⟩
  have h₁ := hN θ hθ μ hμ hμθ
  refine ⟨h.hasLeviType hψ hδ hJ hJ' V hμJ fun j _ ↦ h₁ j, fun {T} r ↦ ?_⟩
  obtain ⟨s, β, m, rfl, hm⟩ := h.of_familyAlong r
  have hs (x) : (s.act (β.point x)).IsRegularAt x := (hm x).1 ▸ (hm x).2
  refine (hasDegreesLE_iff V hψ hs hδ hκ hκχ).2 ⟨fun i ↦
    (V i).lineDegreeLE_of_degree_le hψ hs hδ i.2 (hμθ i) fun p hp ↦ ?_, fun _ ↦ rfl⟩
  have := h₁ i p hp
  omega

end Families

omit [IsAlgClosed k] [CharZero k] [D.P.IsReduced] in
/-- Degrees of simple roots in terms of those of highest weights. -/
theorem exists_neg_le_root (hl : ∀ i ∈ b.support, l (D.P.root i) ≤ 0) (B : ℤ) :
    ∃ B' : ℤ, 0 ≤ B' ∧ ∀ (m : ℕ) (μ : Λ →+ ℤ),
      (∀ i, |μ ((V i).weight 0) + m * l ((V i).weight 0)| ≤ B) →
        ∀ i ∈ b.support, -B' ≤ μ (D.P.root i) := by
  have := Fintype.ofFinite ι
  obtain ⟨K, hK⟩ := exists_nat_ge (∑ i, ∑ j, |weightMatrix V i j| * |(B : ℚ)|)
  refine ⟨K, Int.natCast_nonneg K, fun m μ hμ i hi ↦ ?_⟩
  have h₁ : (μ (D.P.root i) + m * l (D.P.root i) : ℚ) =
      ∑ j, weightMatrix V ⟨i, hi⟩ j * (μ ((V j).weight 0) + m * l ((V j).weight 0)) := by
    rw [eq_sum_weightMatrix V μ ⟨i, hi⟩, eq_sum_weightMatrix V l ⟨i, hi⟩, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h₂ : |(μ (D.P.root i) + m * l (D.P.root i) : ℚ)| ≤ K := by
    rw [h₁]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      ((Finset.single_le_sum (f := fun i ↦ ∑ j, |weightMatrix V i j| * |(B : ℚ)|)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
          (Finset.mem_univ (⟨i, hi⟩ : b.support))).trans hK))
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact_mod_cast (hμ j).trans (le_abs_self B)
  have h₃ : (m * l (D.P.root i) : ℚ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (by exact_mod_cast hl i hi)
  have h₄ : -(K : ℚ) ≤ μ (D.P.root i) := by
    have := (abs_le.1 h₂).1
    linarith
  exact_mod_cast h₄

variable [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {ψ : k ⊗[k] C.toTwoChartCurve.A →ₐ[k] F}
  (hψ : TwoChartCurve.IsFunctionField ψ)
  (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.toTwoChartCurve.coord k))))

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

include hψ hδ hJ hJ' hκ hκχ in
/-- **Deep types of points of the stack** of bundles under a Levi subgroup, from their degrees. -/
theorem exists_forall_hasLeviType_of_degreePart {B : ℤ} (hB : 0 ≤ B) :
    ∃ N : ℚ, ∀ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) →
      ∀ {E : BunPoint X (leviGroup (innerAction D.torus) l)} {μ : Λ →+ ℤ},
        Function.Bijective (algebraMap k E.algebra) →
        D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k)
          (fixedIdeal (innerAction D.torus) l)) C ψ {μ} E →
        (∀ i ∈ b.support, -B ≤ μ (D.P.root i)) → (∀ i, μ ((V i).weight 0) ≤ θ i) →
        (∀ j ∈ J, μ ((V j).weight 0) = θ j) →
        HasLeviType V J δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ (fun a ↦ μ (χ a))
            (restriction C (leviBundle E)).family := by
  obtain ⟨N, hN⟩ := exists_forall_hasLeviType_of_hasDegrees hJ hJ' V hκ hκχ hψ hδ hB
  refine ⟨N, fun θ hθ E μ hE h hμ hμθ hμJ ↦ ?_⟩
  obtain ⟨W, _, rfl, hW, ⟨w⟩⟩ := h
  obtain ⟨hW₁, hW₂⟩ := hN θ hθ hW hμ hμθ hμJ
  refine ⟨hW₁.of_hom hJ hJ' w, ?_⟩
  obtain ⟨f, hf⟩ := exists_algHom_bijective hE
  have hf' : f.comp (Algebra.ofId k E.algebra) = AlgHom.id k k := Subsingleton.elim _ _
  have hf'' : (Algebra.ofId k E.algebra).comp f = AlgHom.id k E.algebra := AlgHom.ext fun x ↦ hf.1
    (DFunLike.congr_fun hf' (f x))
  let E₁ := (inducedFunctor X (leviToParabolic (innerAction D.torus) l)).obj E
  let G := restriction C (leviBundle E)
  obtain ⟨r₁⟩ : Nonempty (FamilyAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction D.torus) l)) G.family (restriction C E₁).family) :=
    nonempty_familyAlong_inducedFunctor _ G
  obtain ⟨r₂⟩ : Nonempty (FamilyAlong (inclusionHom (k := k)
    (attractorIdeal_le_fixedIdeal (innerAction D.torus) l)) (restriction C E₁).family
      (restriction C E).family) :=
    nonempty_familyAlong_inducedFunctor _ _
  obtain ⟨w'⟩ := w.nonempty_symm (g := f) hf'
  obtain ⟨T, ⟨hT⟩⟩ := G.family.exists_hom f
  obtain ⟨r, -⟩ := (r₁.trans r₂).exists_familyAlong_hom hT w'
  obtain ⟨t⟩ := hT.nonempty_symm (g := Algebra.ofId k E.algebra) hf''
  exact (hW₂ r).of_hom hκ t

include hψ hδ hJ hJ' hκ hκχ in
/-- **Bundles near a deep one have one deep type**: the degrees are near `-m l`, and those of the
highest weights in `J` are given. -/
theorem exists_forall_exists_hasLeviType (N : ℚ) (B : ℤ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ e : b.support → ℤ,
      (∀ j ∈ J, |e j + m * l ((V j).weight 0)| ≤ B) →
      ∃ θ : b.support → ℤ, (∀ i, N ≤ ∑ j, weightMatrix V i j * θ j) ∧ (∀ j ∈ J, θ j = e j) ∧
        ∀ {E : BunPoint X (leviGroup (innerAction D.torus) l)} {μ : Λ →+ ℤ},
        Function.Bijective (algebraMap k E.algebra) →
        D.degreePart b (Bialgebra.Quotient.mkBialgHom (R := k)
          (fixedIdeal (innerAction D.torus) l)) C ψ {μ} E →
        (∀ i, |μ ((V i).weight 0) + m * l ((V i).weight 0)| ≤ B) →
        (∀ j ∈ J, μ ((V j).weight 0) = e j) →
        HasLeviType V J δ (genus k F) θ (restriction C E).family ∧
          D.HasDegreesLE V κ δ (genus k F) θ (fun a ↦ μ (χ a))
            (restriction C (leviBundle E)).family := by
  classical
  obtain ⟨B', hB', hB⟩ := exists_neg_le_root (D := D) (l := l) V (fun i hi ↦ by
    by_cases h : (⟨i, hi⟩ : b.support) ∈ J
    exacts [(hJ _ h).le, (hJ' _ h).le]) B
  obtain ⟨N', hN'⟩ := exists_forall_hasLeviType_of_degreePart hJ hJ' V hκ hκχ hψ hδ hB'
  have hA (i : b.support) : (Matrix.of (weightMatrix V)).mulVec
      (fun i ↦ -(l ((V i).weight 0) : ℚ)) i = -l (D.P.root i) := by
    rw [eq_sum_weightMatrix V l i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ mul_neg _ _
  obtain ⟨m₀, hm₀⟩ := MainEquivalence.exists_deep_eq (A := Matrix.of (weightMatrix V))
    (fun v ↦ nonneg_of_weightMatrix V) (J := J) (w := fun i ↦ -(l ((V i).weight 0) : ℚ))
    (fun j hj ↦ by
      rw [hA]
      have := hJ j hj
      exact_mod_cast (by omega : 1 ≤ -l (D.P.root j)))
    (fun j hj ↦ by rw [hA, hJ' j hj, Int.cast_zero, neg_zero]) (max N N') |(B : ℚ)|
  refine ⟨m₀, fun m hm e he ↦ ?_⟩
  obtain ⟨θ, hθ, hle, hθJ⟩ := hm₀ m hm (fun i ↦ if i ∈ J then e i else |B| - m * l ((V i).weight 0))
    fun i ↦ by
      simp only [mul_neg, sub_neg_eq_add]
      split_ifs with h
      · exact_mod_cast (he i h).trans (le_abs_self B)
      · push_cast
        rw [sub_add_cancel, abs_abs]
  refine ⟨θ, fun i ↦ (le_max_left _ _).trans (hθ i), fun j hj ↦ (hθJ j hj).trans (if_pos hj),
    fun {E μ} hE h hμ hμJ ↦ ?_⟩
  exact hN' θ (fun i ↦ (le_max_right _ _).trans (hθ i)) hE h (hB m μ hμ) (fun i ↦ by
    refine le_trans ?_ (hle i)
    dsimp only
    split_ifs with h
    · exact (hμJ i h).le
    · have := (abs_le.1 (hμ i)).2
      have := le_abs_self B
      omega) fun j hj ↦ (hμJ j hj).trans ((hθJ j hj).trans (if_pos hj)).symm

end HopfAlgebra.CellDatum

end
