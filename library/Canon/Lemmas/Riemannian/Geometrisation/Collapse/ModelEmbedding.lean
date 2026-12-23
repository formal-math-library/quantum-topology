/-
Embeddings of a pointed limit that respect balls.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostIsometricBall
import Canon.Lemmas.Riemannian.Geometrisation.HopfRinow
import Canon.Lemmas.Riemannian.Geometrisation.PointedEmbeddings

/-!
# Embeddings of the limit at the base points

Eventually a compact subset of a complete pointed limit lies in the domain of a diffeomorphism
onto an open set of the approximating manifold that, up to a given radius, covers each ball about
the base point by a ball of about twice the radius and carries balls into balls of about twice
their radius (`Riemannian.IsChartPointedLimit.exists_embedding_balls`).
-/

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

namespace Riemannian.IsChartPointedLimit

variable {κ : Type*} {n : ℕ} {H : Type*} [TopologicalSpace H]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) H] [IsManifold (𝓡 n) ∞ H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {gM : ℕ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {x : ℕ → M}
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : H => TangentSpace (𝓡 n) x)} {p : H}
  {e : κ → OpenPartialHomeomorph H (EuclideanSpace ℝ (Fin n))}
  {ψ : ℕ → κ → OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M}

/-- **Embeddings that respect balls.** -/
theorem exists_embedding_balls (h : IsChartPointedLimit gM x g p e ψ) [T2Space H] [T2Space M]
    (hg : IsComplete g) {K : Set H} (hK : IsCompact K) (a : ℝ) :
    ∀ᶠ i in atTop, ∃ Φ : OpenPartialHomeomorph H M, K ⊆ Φ.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ Φ.symm Φ.target ∧
      ball g p (2 * (|a| + 2)) ⊆ Φ.source ∧
      (∀ b ≤ |a|, ball (gM i) (x i) b ⊆ Φ '' ball g p (2 * (|b| + 2))) ∧
      ∀ b ≤ |a|, ∀ q ∈ ball g p b, Φ q ∈ ball (gM i) (x i) (2 * b + 1) := by
  let _ : RiemannianBundle (fun x : H => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set R := 2 * (|a| + 2) with hR
  have hR0 : 0 < R := by positivity
  set L : Set H := {y | Manifold.riemannianEDist (𝓡 n) p y ≤ ENNReal.ofReal R}
  have hL : IsCompact L := isCompact_setOf_riemannianEDist_le g hg p R
  have hball : ∀ b, ball g p b =
      {y | Manifold.riemannianEDist (𝓡 n) p y < ENNReal.ofReal b} := fun b => rfl
  have hpL : p ∈ L := by
    show Manifold.riemannianEDist (𝓡 n) p p ≤ _
    rw [Manifold.riemannianEDist_self]
    exact bot_le
  obtain ⟨F, U, -, hKU, hΦ, hiso, -, hbase, -⟩ := h.exists_embeddings (hK.union hL)
  filter_upwards [hΦ, hiso (1 / 2) (by norm_num), hbase (Or.inr hpL) (1 / 2) (by norm_num)]
    with i hΦi hiso' hbi
  obtain ⟨Φ, hΦf, hΦs, hΦc, hΦc'⟩ := hΦi
  rw [← hΦf] at hiso' hbi
  subst hΦs
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(gM i).toRiemannianMetric⟩
  have hsub : L ⊆ Φ.source := subset_union_right.trans hKU
  have hnn : ∀ y v, 0 ≤ g.inner y v v := fun y v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos y v hv).le
  have hexp : ∀ y ∈ Φ.source, ∀ v, (1 / 2 : ℝ) ^ 2 * g.inner y v v ≤
      (gM i).inner (Φ y) (mfderiv (𝓡 n) (𝓡 n) Φ y v) (mfderiv (𝓡 n) (𝓡 n) Φ y v) :=
    fun y hy v => le_trans (by nlinarith [hnn y v]) (hiso' y hy v).1
  have hcon : ∀ y ∈ Φ.source, ∀ v, Global.comapForm (gM i) Φ y v v ≤
      (2 : ℝ) ^ 2 * g.inner y v v := fun y hy v => by
    have h2 := (hiso' y hy v).2
    have h3 := hnn y v
    show (gM i).inner (Φ y) (mfderiv (𝓡 n) (𝓡 n) Φ y v) (mfderiv (𝓡 n) (𝓡 n) Φ y v) ≤ _
    linarith
  have hbi' : Manifold.riemannianEDist (𝓡 n) (x i) (Φ p) < ENNReal.ofReal (1 / 2) := hbi
  refine ⟨Φ, subset_union_left.trans hKU, hΦc, hΦc', fun y hy => hsub (le_of_lt (α := ℝ≥0∞) hy),
    fun b hb z hz => ?_, fun b hb q hq => ?_⟩
  · rcases le_or_gt b 0 with hb0 | hb0
    · have hz0 : Manifold.riemannianEDist (𝓡 n) (x i) z < ENNReal.ofReal b := hz
      rw [ENNReal.ofReal_of_nonpos hb0] at hz0
      exact absurd hz0 not_lt_bot
    set S := 2 * (|b| + 2) with hS
    have hSR : ENNReal.ofReal S ≤ ENNReal.ofReal R :=
      ENNReal.ofReal_le_ofReal (by rw [hS, hR, abs_of_pos hb0]; linarith)
    have hz' : Manifold.riemannianEDist (𝓡 n) (Φ p) z <
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal S := by
      refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle (y := x i))
        (lt_of_lt_of_le (ENNReal.add_lt_add (Manifold.riemannianEDist_comm.trans_lt hbi') hz) ?_)
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) hb0.le]
      exact ENNReal.ofReal_le_ofReal (by rw [hS, abs_of_pos hb0]; linarith)
    obtain ⟨q, hq, hqz⟩ := exists_preimage_of_riemannianEDist_lt (g := g) (h := gM i) (p := p)
      (R := ENNReal.ofReal S) hΦc (c := 1 / 2) (by norm_num) hexp
      (isCompact_setOf_riemannianEDist_le g hg p S) (fun y hy => hsub (le_trans (α := ℝ≥0∞) hy hSR))
      (fun y hy => hy.le) hz'
    exact ⟨q, hq, hqz⟩
  · rcases le_or_gt b 0 with hb0 | hb0
    · rw [hball, ENNReal.ofReal_of_nonpos hb0] at hq
      exact (ENNReal.not_lt_zero hq).elim
    have hbR : b ≤ R := by linarith [abs_nonneg a, hR]
    have hle := riemannianEDist_map_le (g := g) (h := gM i) (p := p) (R := ENNReal.ofReal R)
      hΦc (C := 2) (by norm_num) hcon
      (fun y hy => hsub hy.le) (lt_of_lt_of_le hq (ENNReal.ofReal_le_ofReal hbR))
    refine lt_of_le_of_lt (Manifold.riemannianEDist_triangle (y := Φ p))
      (lt_of_lt_of_le (ENNReal.add_lt_add hbi'
        (lt_of_le_of_lt hle ((ENNReal.mul_lt_mul_iff_right (by simp) ENNReal.ofReal_ne_top).2 hq))) ?_)
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

end Riemannian.IsChartPointedLimit
