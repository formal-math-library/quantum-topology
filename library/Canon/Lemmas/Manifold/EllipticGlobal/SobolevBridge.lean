/-
The Sobolev spaces of sections through the sizes of an atlas.
-/
import Canon.Lemmas.Manifold.EllipticPatch.Atlas
import Canon.Lemmas.Manifold.SobolevSection.FiniteModel
import Canon.Lemmas.Manifold.SobolevSection.Pairing

/-!
# Sobolev spaces and the sizes of an atlas

If the size of order `k` bounds the `L²` norm of every test operator of order at most `k` and is
bounded by those of finitely many, then the elements of the Sobolev space are the limits of the
sequences of smooth sections that are Cauchy in the size, and convergence in it is convergence in
the size.

## Main definitions

* `EllipticPatch.Atlas.MeasuresSobolev`: the two comparisons.

## Main results

* `EllipticPatch.Atlas.MeasuresSobolev.exists_dominatingFamily`: a finite dominating family.
* `EllipticPatch.Atlas.MeasuresSobolev.tendsto_toSobolevSections_iff`: convergence.
* `EllipticPatch.Atlas.MeasuresSobolev.exists_cauchy_tendsto`: sequential density.
* `EllipticPatch.Atlas.MeasuresSobolev.exists_tendsto_of_cauchy`: completeness.
-/

open Bundle MeasureTheory Filter Manifold
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))
  {𝕜 : Type*} [RCLike 𝕜]

/-- The norm of a smooth function in `L²` is its `L²` norm. -/
theorem enorm_smoothFunToL2 (u : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) :
    ‖smoothFunToL2 g u‖ₑ = eLpNorm u.1 2 (Riemannian.volumeMeasure g) := by
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (coeFn_smoothFunToL2 g u)

end Manifold

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

variable (g 𝕜 F V) in
/-- The size of order `k` is equivalent to the `L²` norms of the test operators of order at most
`k`. -/
structure Atlas.MeasuresSobolev (A : Atlas n M) (k : ℕ) : Prop where
  /-- Every test operator is bounded by the size. -/
  eLpNorm_le : ∀ P : SobolevTestOperator n 𝕜 F V k, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ s, eLpNorm (P.1 s).1 2 (Riemannian.volumeMeasure g) ≤ C * A.size k s
  /-- The size is bounded by finitely many test operators. -/
  exists_size_le : ∃ (N : ℕ) (Q : Fin N → SobolevTestOperator n 𝕜 F V k) (C : ℝ≥0∞), C ≠ ⊤ ∧
    ∀ s, A.size k s ≤ C * ∑ a, eLpNorm ((Q a).1 s).1 2 (Riemannian.volumeMeasure g)

variable {A : Atlas n M} {k : ℕ}

/-- Finitely many test operators dominate all others. -/
theorem Atlas.MeasuresSobolev.exists_dominatingFamily (h : A.MeasuresSobolev 𝕜 F V g k) :
    ∃ (N : ℕ) (Q : Fin N → SobolevTestOperator n 𝕜 F V k),
      ∀ P : SobolevTestOperator n 𝕜 F V k, ∃ c : ℝ, ∀ s,
        ‖smoothFunToL2 g (P.1 s)‖ ≤ c * ∑ a, ‖smoothFunToL2 g ((Q a).1 s)‖ := by
  obtain ⟨N, Q, C, hC, hQ⟩ := h.exists_size_le
  refine ⟨N, Q, fun P => ?_⟩
  obtain ⟨C', hC', hP⟩ := h.eLpNorm_le P
  refine ⟨(C' * C).toReal, fun s => ?_⟩
  have hle := (hP s).trans (mul_le_mul' le_rfl (hQ s))
  simp only [← enorm_smoothFunToL2, ← mul_assoc] at hle
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC' hC)
    (ENNReal.sum_ne_top.2 fun _ _ => enorm_ne_top)) hle
  simpa [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ => enorm_ne_top] using this

variable [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- Convergence to zero in the Sobolev space is convergence to zero in the size. -/
theorem Atlas.MeasuresSobolev.tendsto_toSobolevSections_zero_iff
    (h : A.MeasuresSobolev 𝕜 F V g k) {β : Type*} {l : Filter β}
    {s : β → contMDiffSections (𝓡 n) 𝕜 F V} :
    Tendsto (fun j => toSobolevSections g k (s j)) l (𝓝 0) ↔
      Tendsto (fun j => A.size k (s j)) l (𝓝 0) := by
  simp only [tendsto_subtype_rng, ZeroMemClass.coe_zero, tendsto_pi_nhds, Pi.zero_apply,
    toSobolevSections_apply, tendsto_iff_edist_tendsto_0 (y := (0 : Lp 𝕜 2 _)),
    edist_zero_right, enorm_smoothFunToL2]
  constructor
  · intro hs
    obtain ⟨N, Q, C, hC, hQ⟩ := h.exists_size_le
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      fun j => hQ (s j)
    simpa using ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun a _ => hs (Q a))
      (Or.inr hC)
  · intro hs P
    obtain ⟨C, hC, hP⟩ := h.eLpNorm_le P
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      fun j => hP (s j)
    simpa using ENNReal.Tendsto.const_mul hs (Or.inr hC)

/-- Convergence to a smooth section in the Sobolev space is convergence in the size. -/
theorem Atlas.MeasuresSobolev.tendsto_toSobolevSections_iff
    (h : A.MeasuresSobolev 𝕜 F V g k) {β : Type*} {l : Filter β}
    {s : β → contMDiffSections (𝓡 n) 𝕜 F V} {t : contMDiffSections (𝓡 n) 𝕜 F V} :
    Tendsto (fun j => toSobolevSections g k (s j)) l (𝓝 (toSobolevSections g k t)) ↔
      Tendsto (fun j => A.size k (s j - t)) l (𝓝 0) := by
  rw [← tendsto_sub_nhds_zero_iff, ← h.tendsto_toSobolevSections_zero_iff]
  simp only [map_sub]

/-- A sequence of smooth sections that converges in the Sobolev space is Cauchy in the size. -/
theorem Atlas.MeasuresSobolev.cauchy_of_tendsto (h : A.MeasuresSobolev 𝕜 F V g k)
    {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V} {u : sobolevSections g 𝕜 F V k}
    (hs : Tendsto (fun j => toSobolevSections g k (s j)) atTop (𝓝 u)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (s a - s b) ≤ ε := by
  have h0 : Tendsto (fun p : ℕ × ℕ => toSobolevSections g k (s p.1 - s p.2))
      (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [map_sub, sub_self, Function.comp_def] using
      (hs.comp tendsto_fst).sub (hs.comp tendsto_snd)
  intro ε hε
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    (ENNReal.tendsto_nhds_zero.1 (h.tendsto_toSobolevSections_zero_iff.1 h0) ε hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hP.and hQ)
  exact ⟨N, fun a ha b hb => hPQ (hN a ha).1 (hN b hb).2⟩

/-- Every element of the Sobolev space is the limit of smooth sections forming a Cauchy sequence
in the size. -/
theorem Atlas.MeasuresSobolev.exists_cauchy_tendsto (h : A.MeasuresSobolev 𝕜 F V g k)
    (u : sobolevSections g 𝕜 F V k) :
    ∃ s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V,
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (s a - s b) ≤ ε) ∧
        Tendsto (fun j => toSobolevSections g k (s j)) atTop (𝓝 u) := by
  obtain ⟨N, Q, hQ⟩ := h.exists_dominatingFamily
  obtain ⟨s, hs⟩ := exists_seq_tendsto_toSobolevSections g Q hQ u
  exact ⟨s, h.cauchy_of_tendsto hs, hs⟩

/-- A sequence of smooth sections that is Cauchy in the size converges in the Sobolev space. -/
theorem Atlas.MeasuresSobolev.exists_tendsto_of_cauchy (h : A.MeasuresSobolev 𝕜 F V g k)
    {s : ℕ → contMDiffSections (𝓡 n) 𝕜 F V}
    (hs : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, A.size k (s a - s b) ≤ ε) :
    ∃ u, Tendsto (fun j => toSobolevSections g k (s j)) atTop (𝓝 u) := by
  have h1 : Tendsto (fun p : ℕ × ℕ => A.size k (s p.1 - s p.2)) (atTop ×ˢ atTop) (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.2 fun ε hε => by
      obtain ⟨N, hN⟩ := hs ε hε
      filter_upwards [(eventually_ge_atTop N).prod_mk (eventually_ge_atTop N)] with p hp
      exact hN p.1 hp.1 p.2 hp.2
  have := completeSpace_sobolevSections (𝕜 := 𝕜) (F := F) (V := V) g k
  have : IsUniformAddGroup (sobolevSections g 𝕜 F V k) :=
    (sobolevSections g 𝕜 F V k).toAddSubgroup.isUniformAddGroup
  refine cauchySeq_tendsto_of_complete (cauchy_map_iff'.2 ?_)
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  have h0 := (h.tendsto_toSobolevSections_zero_iff.2 h1).neg
  simpa only [neg_zero, ← map_neg, neg_sub, map_sub, Function.comp_def] using h0

end EllipticPatch
