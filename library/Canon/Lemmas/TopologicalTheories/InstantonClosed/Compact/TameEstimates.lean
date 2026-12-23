/-
Products and elliptic estimates in the jet norms with a top coefficient that is the same in every
order.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra

/-!
# Estimates tame in the order

In a high order a product is bounded, with one coefficient for all orders, by the high order of
one factor and the third of the other, plus a multiple of the product of the order before; and a
system of Dirac type gains an order with one coefficient for all orders, up to the order before.
So an iteration that contracts in a low order stays bounded in every order.

* `FarTopology.InstantonClosed.exists_jetNorm_bilin_tame`: the products.
* `FarTopology.InstantonClosed.exists_jetNorm_succ_le_tame`: the systems.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Filter MeasureTheory Manifold Module

noncomputable section

namespace FarTopology.InstantonClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [BoundarylessManifold I M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ V']
  [FiniteDimensional ℝ W] [T2Space M] in
/-- A jet norm of a product, through the products with the derivatives of the factors. -/
theorem jetNorm_succ_bilin_le (he : IsLocalFrameOn I E ∞ e univ) (β : V →L[ℝ] V' →L[ℝ] W) (k : ℕ)
    {f : M → V} {g : M → V'} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) :
    jetNorm e (k + 1) (fun x => β (f x) (g x)) ≤ meanNorm e (fun x => β (f x) (g x)) +
      ((∑ i, jetNorm e k (fun x => β (frameDeriv e i f x) (g x))) +
        ∑ i, jetNorm e k (fun x => β (f x) (frameDeriv e i g x))) := by
  rw [← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [frameDeriv_bilin' β hf hg]
  exact jetNorm_add_le he k (contMDiff_bilin β (contMDiff_frameDeriv' he i hf) hg)
    (contMDiff_bilin β hf (contMDiff_frameDeriv' he i hg))

omit [BoundarylessManifold I M] [CompactSpace M] [T2Space M] [FiniteDimensional ℝ V] in
/-- The derivatives of a function sum to at most the next order. -/
theorem sum_jetNorm_frameDeriv_le (k : ℕ) (f : M → V) :
    ∑ i, jetNorm e k (frameDeriv e i f) ≤ jetNorm e (k + 1) f :=
  le_add_of_nonneg_left ENNReal.toReal_nonneg

omit [FiniteDimensional ℝ W] in
/-- **Products are tame.**  From the fourth order on the top coefficient of a product does not
depend on the order. -/
theorem exists_jetNorm_bilin_tame [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (hE : finrank ℝ E = 3) (β : V →L[ℝ] V' →L[ℝ] W) : ∃ A : ℝ, 0 ≤ A ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f → ∀ g : M → V', ContMDiff I 𝓘(ℝ, V') ∞ g →
        jetNorm e (k + 4) (fun x => β (f x) (g x)) ≤
          A * (jetNorm e (k + 4) f * jetNorm e 3 g + jetNorm e 3 f * jetNorm e (k + 4) g) +
            C * (jetNorm e (k + 3) f * jetNorm e (k + 3) g) := by
  obtain ⟨A, hA, hAb⟩ := exists_jetNorm_bilin_le he hE β 3 (by norm_num)
  refine ⟨A, hA, fun k => ?_⟩
  induction k with
  | zero =>
    refine ⟨A, hA, fun f hf g hg => (jetNorm_succ_bilin_le he β 3 hf hg).trans ?_⟩
    have h1 : ∑ i, jetNorm e 3 (fun x => β (frameDeriv e i f x) (g x)) ≤
        A * (jetNorm e 4 f * jetNorm e 3 g) := by
      refine (Finset.sum_le_sum fun i _ => hAb _ (contMDiff_frameDeriv' he i hf) _ hg).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sum_jetNorm_frameDeriv_le 3 f)
        (jetNorm_nonneg 3 g)) hA
    have h2 : ∑ i, jetNorm e 3 (fun x => β (f x) (frameDeriv e i g x)) ≤
        A * (jetNorm e 3 f * jetNorm e 4 g) := by
      refine (Finset.sum_le_sum fun i _ => hAb _ hf _ (contMDiff_frameDeriv' he i hg)).trans ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sum_jetNorm_frameDeriv_le 3 g)
        (jetNorm_nonneg 3 f)) hA
    have h3 := (meanNorm_le_jetNorm (e := e) 3 _).trans (hAb f hf g hg)
    linarith
  | succ k ih =>
    obtain ⟨C, hC, hCb⟩ := ih
    obtain ⟨D, hD, hDb⟩ := exists_jetNorm_bilin_le he hE β (k + 4) (by omega)
    set n : ℝ := (Fintype.card ι : ℝ)
    refine ⟨D + 2 * n * (A + C), by positivity, fun f hf g hg =>
      (jetNorm_succ_bilin_le he β (k + 4) hf hg).trans ?_⟩
    set F := jetNorm e (k + 4) f
    set G := jetNorm e (k + 4) g
    have hF : 0 ≤ F := jetNorm_nonneg _ _
    have hG : 0 ≤ G := jetNorm_nonneg _ _
    have h3f : jetNorm e 3 f ≤ F := jetNorm_mono (by omega) f
    have h3g : jetNorm e 3 g ≤ G := jetNorm_mono (by omega) g
    have hlf : ∀ i, jetNorm e 3 (frameDeriv e i f) ≤ F := fun i =>
      (jetNorm_frameDeriv_le 3 f i).trans (jetNorm_mono (by omega) f)
    have hlg : ∀ i, jetNorm e 3 (frameDeriv e i g) ≤ G := fun i =>
      (jetNorm_frameDeriv_le 3 g i).trans (jetNorm_mono (by omega) g)
    have hf' : ∀ i, jetNorm e (k + 3) (frameDeriv e i f) ≤ F := fun i =>
      jetNorm_frameDeriv_le (k + 3) f i
    have hg' : ∀ i, jetNorm e (k + 3) (frameDeriv e i g) ≤ G := fun i =>
      jetNorm_frameDeriv_le (k + 3) g i
    have hf3 : jetNorm e (k + 3) f ≤ F := jetNorm_mono (by omega) f
    have hg3 : jetNorm e (k + 3) g ≤ G := jetNorm_mono (by omega) g
    have h1 : ∑ i, jetNorm e (k + 4) (fun x => β (frameDeriv e i f x) (g x)) ≤
        A * (jetNorm e (k + 5) f * jetNorm e 3 g) + n * ((A + C) * (F * G)) := by
      refine (Finset.sum_le_sum (g := fun i => A * (jetNorm e (k + 4) (frameDeriv e i f) *
        jetNorm e 3 g) + (A + C) * (F * G)) fun i _ => ?_).trans ?_
      · refine (hCb _ (contMDiff_frameDeriv' he i hf) _ hg).trans ?_
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul (hlf i) (le_refl G) hG hF) hA,
          mul_le_mul_of_nonneg_left (mul_le_mul (hf' i) hg3 (jetNorm_nonneg _ _) hF) hC]
      · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (sum_jetNorm_frameDeriv_le (k + 4) f) (jetNorm_nonneg 3 g)) hA) le_rfl
    have h2 : ∑ i, jetNorm e (k + 4) (fun x => β (f x) (frameDeriv e i g x)) ≤
        A * (jetNorm e 3 f * jetNorm e (k + 5) g) + n * ((A + C) * (F * G)) := by
      refine (Finset.sum_le_sum (g := fun i => A * (jetNorm e 3 f *
        jetNorm e (k + 4) (frameDeriv e i g)) + (A + C) * (F * G)) fun i _ => ?_).trans ?_
      · refine (hCb _ hf _ (contMDiff_frameDeriv' he i hg)).trans ?_
        nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul (le_refl F) (hlg i)
            (jetNorm_nonneg _ _) hF) hA,
          mul_le_mul_of_nonneg_left (mul_le_mul hf3 (hg' i) (jetNorm_nonneg _ _) hF) hC]
      · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_jetNorm_frameDeriv_le (k + 4) g) (jetNorm_nonneg 3 f)) hA) le_rfl
    have h0 := (meanNorm_le_jetNorm (e := e) (k + 4) _).trans (hDb f hf g hg)
    linarith

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The elliptic estimate is tame**: one coefficient gains one derivative in every order, up to
a multiple of the order before. -/
theorem exists_jetNorm_succ_le_tame [DecidableEq ι] (he : IsLocalFrameOn I E ∞ e univ)
    {σ : ι → P →L[ℝ] P} (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {Y : M → P →L[ℝ] P} (hY : ContMDiff I 𝓘(ℝ, P →L[ℝ] P) ∞ Y) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → P, ContMDiff I 𝓘(ℝ, P) ∞ u →
      jetNorm e (m + 1) u ≤ K * jetNorm e m (systemApply σ Y e u) + C * jetNorm e m u := by
  obtain ⟨K, hK, hK0⟩ := jetNorm_succ_le_of_diracType he hskew hcl hY 0
  refine ⟨K, hK, fun m => ?_⟩
  induction m with
  | zero => exact ⟨K, hK, fun u hu => (hK0 u hu).trans_eq (mul_add _ _ _)⟩
  | succ m ih =>
    obtain ⟨C, hC, hCb⟩ := ih
    choose Z Y' hZ hY' hcomm using fun j => exists_firstOrder_commutator he (σ := σ) hY j
    choose B hB hB' using fun j => exists_jetNorm_firstOrder_le he m (hZ j) (hY' j)
    refine ⟨1 + ∑ j, (K * B j + C), add_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
      add_nonneg (mul_nonneg hK (hB j)) hC), fun u hu => ?_⟩
    have hs := contMDiff_systemApply he (σ := σ) hY hu
    have hj : ∀ j, jetNorm e (m + 1) (frameDeriv e j u) ≤
        K * jetNorm e m (frameDeriv e j (systemApply σ Y e u)) +
          (K * B j + C) * jetNorm e (m + 1) u := fun j => by
      refine (hCb _ (contMDiff_frameDeriv' he j hu)).trans ?_
      rw [hcomm j u hu]
      have h1 := (jetNorm_add_le he m (contMDiff_frameDeriv' he j hs)
        (contMDiff_firstOrder he (hZ j) (hY' j) hu)).trans (add_le_add le_rfl (hB' j u hu))
      have h2 := jetNorm_frameDeriv_le (e := e) m u j
      nlinarith [mul_le_mul_of_nonneg_left h1 hK, mul_le_mul_of_nonneg_left h2 hC]
    have h0 := (meanNorm_le_jetNorm (e := e) (m + 1) u)
    have hsum : ∑ j, jetNorm e (m + 1) (frameDeriv e j u) ≤
        K * jetNorm e (m + 1) (systemApply σ Y e u) +
          (∑ j, (K * B j + C)) * jetNorm e (m + 1) u := by
      refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (sum_jetNorm_frameDeriv_le m _) hK) le_rfl
    show meanNorm e u + _ ≤ _
    linarith

end FarTopology.InstantonClosed

end
