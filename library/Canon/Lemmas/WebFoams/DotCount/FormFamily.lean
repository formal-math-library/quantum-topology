/-
Smooth families of one-forms of a bifold bundle through a sequence.
-/
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.WebFoams.DotCount.FastFamily

/-!
# Smooth families of one-forms through a sequence

One-forms of a bifold bundle have their supports in one compact subset of the regular part and tend
to zero with all derivatives.  Then a subsequence lies on a smooth family with one real parameter,
which is zero at the time zero.

## Main results

* `WebFoams.exists_isOneForm_family`
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb GaugeAnalysis

noncomputable section

namespace WebFoams

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- **Smooth families through sequences of one-forms.**  For a compact subset `L` of an open set `O`
off the singular set there are finitely many compact sets in charts over `O` with this property.
One-forms with supports in `L`, which tend to zero on these sets with all derivatives, have a
subsequence on a smooth family. -/
theorem exists_isOneForm_family [T2Space M] (A : BifoldAtlas n I M S) {L O : Set M}
    (hL : IsCompact L) (hO : IsOpen O) (hLO : L ⊆ O) (hOS : Disjoint O S) :
    ∃ J : Finset (A.Index × Set (Coord n)),
      (∀ j ∈ J, IsCompact j.2 ∧ j.2 ⊆ A.domain j.1 ∩ A.chart j.1 ⁻¹' O) ∧
      ∀ (P : BifoldBundle A) (D : ℕ → FrameOneForm A), (∀ k, P.IsOneForm (D k)) →
        (∀ k i x, A.chart i x ∉ L → D k i x = 0) →
        (∀ j ∈ J, ∀ μ m, ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ j.2,
          ‖iteratedFDeriv ℝ m (fun x => D k j.1 x μ) x‖ ≤ ε) →
        ∃ (φ : ℕ → ℕ) (B : ℝ → FrameOneForm A), StrictMono φ ∧ B 0 = 0 ∧
          (∀ k, B (2⁻¹ ^ k) = D (φ k)) ∧ (∀ t, P.IsOneForm (B t)) ∧
            ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord n => B p.1 i p.2 μ) (univ ×ˢ A.domain i) := by
  classical
  have hO' (i : A.Index) : IsOpen (A.domain i ∩ A.chart i ⁻¹' O) :=
    (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hO
  have h1 (p : L) : ∃ (i : A.Index) (x : Coord n) (f : ContDiffBump x), A.chart i x = p ∧
      closedBall x f.rOut ⊆ A.domain i ∩ A.chart i ⁻¹' O := by
    obtain ⟨i, x, hx, hp⟩ := A.exists_chart p
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 ((hO' i).mem_nhds ⟨hx, by
      rw [mem_preimage, hp]
      exact hLO p.2⟩)
    exact ⟨i, x, ⟨r / 2, r, by positivity, by linarith⟩, hp, h⟩
  choose i x f hx hf using h1
  obtain ⟨s, hs⟩ := hL.elim_finite_subcover (fun p => A.chart (i p) '' ball (x p) (f p).rIn)
    (fun p => A.isOpen_image _ _ isOpen_ball (((ball_subset_ball (f p).rIn_lt_rOut.le).trans
      ball_subset_closedBall).trans ((hf p).trans inter_subset_left)))
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, x ⟨p, hp⟩, mem_ball_self (f ⟨p, hp⟩).rIn_pos, hx ⟨p, hp⟩⟩
  have hf' (p : L) : tsupport (f p) ⊆ A.domain (i p) ∩ A.chart (i p) ⁻¹' O :=
    (f p).tsupport_eq.trans_subset (hf p)
  refine ⟨s.image fun p => (i p, tsupport (f p)), fun j hj => ?_, fun P D hD hDL h0 => ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨(f p).hasCompactSupport, hf' p⟩
  obtain ⟨β, κ, hβ, hβ', hκ, hβ1, hβ0⟩ := exists_bumps
  have hD' (p : L) (μ : Fin n) (k : ℕ) : ContDiffOn ℝ ∞ (fun y => D k (i p) y μ)
      (A.domain (i p) ∩ A.chart (i p) ⁻¹' O) :=
    ((hD k).1 (i p) μ).mono inter_subset_left
  obtain ⟨φ, hφ, h⟩ := exists_contDiff_tsum hβ hβ'
    (G := fun (j : s × Fin n) k y => f j.1 y • D k (i j.1) y j.2)
    (fun j k => contDiff_smul_of_tsupport_subset (f j.1).contDiff (hO' _) (hf' j.1) (hD' j.1 j.2 k))
    fun j m ε hε => eventually_norm_iteratedFDeriv_cut_le (f j.1).contDiff
      (f j.1).hasCompactSupport (hO' _) (hf' j.1) (hD' j.1 j.2)
        (h0 _ (Finset.mem_image_of_mem _ j.1.2) j.2) m hε
  have hs' (p : s) (ν : Fin n) (t : ℝ) (y : Coord n) :
      ∑' k, β k t • f p y • D (φ k) (i p) y ν = β (κ t) t • f p y • D (φ (κ t)) (i p) y ν :=
    tsum_eq_single (κ t) fun k hk => by
      rw [hκ t k hk, zero_smul_end3]
  refine ⟨φ, fun t => β (κ t) t • D (φ (κ t)), hφ, ?_, fun k => ?_,
    fun t => isOneForm_smul _ (hD _), fun l μ => ?_⟩
  · beta_reduce
    rw [hβ0]
    exact funext fun _ => funext fun _ => funext fun _ => zero_smul_end3 _
  · have h1 : κ (2⁻¹ ^ k) = k := by
      by_contra h
      exact one_ne_zero ((hβ1 k).symm.trans (hκ _ k (Ne.symm h)))
    beta_reduce
    rw [h1, hβ1]
    exact funext fun _ => funext fun _ => funext fun _ => one_smul ℝ (_ : End3)
  rintro ⟨t, y⟩ ⟨-, hy⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hyL : A.chart l y ∈ L
  · obtain ⟨p, hp, z, hz, hzy⟩ := mem_iUnion₂.1 (hs hyL)
    have hzp := (hf p (ball_subset_closedBall (ball_subset_ball (f p).rIn_lt_rOut.le hz))).1
    obtain ⟨U, ψ, hU, hyU, hUl, rfl, hψU, hψ, hψc⟩ := A.exists_lift l (i p) y hy z hzp hzy.symm
    have hl : A.IsLift l (i p) U ψ := ⟨hU, hUl, hψU, hψ, hψc⟩
    obtain ⟨g, hg, hge⟩ := exists_frameChange P hl hyU (not_not.1 fun h =>
      disjoint_left.1 hOS (hLO hyL) ((A.chart_mem_iff l y hy).2 h))
    have hψy : ContDiffAt ℝ ∞ ψ y := hψ.contDiffAt (hU.mem_nhds hyU)
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => star (g q.2) *
        ((∑ ν, jacobian ψ q.2 ν μ • ∑' k, β k q.1 • f p (ψ q.2) • D (φ k) (i p) (ψ q.2) ν) *
          g q.2)) (t, y) := by
      have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => g q.2) (t, y) :=
        hg.comp (t, y) contDiffAt_snd
      have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × Coord n => (q.1, ψ q.2)) (t, y) :=
        contDiffAt_fst.prodMk (hψy.comp (t, y) contDiffAt_snd)
      refine ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp (t, y) h2).mul
        ((ContDiffAt.sum fun ν _ => ?_).mul h2)
      exact ((contDiffAt_jacobian hψy ν μ).comp (t, y) contDiffAt_snd).smul
        ((h (⟨p, hp⟩, ν)).contDiffAt.comp (t, y) h3)
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ z in 𝓝 y, ψ z ∈ ball (x p) (f p).rIn :=
      hψy.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hge.and h2)] with q ⟨⟨hqU, hqf, hqg⟩, hq⟩
    have h3 := (hD (φ (κ q.1))).2.2.2 l (i p) U ψ hl q.2 hqU hqf μ
    have h4 (ν : Fin n) : ∑' k, β k q.1 • f p (ψ q.2) • D (φ k) (i p) (ψ q.2) ν =
        β (κ q.1) q.1 • D (φ (κ q.1)) (i p) (ψ q.2) ν := by
      rw [hs' ⟨p, hp⟩, (f p).one_of_mem_closedBall (ball_subset_closedBall hq)]
      exact congrArg (β (κ q.1) q.1 • ·) (one_smul ℝ (_ : End3))
    rw [← hqg] at h3
    simp only [h4, smul_comm _ (β (κ q.1) q.1), ← Finset.smul_sum, smul_mul_end3, mul_smul_end3, h3]
    rw [← mul_assoc, hqg, (isRotation_lift P hl hqU hqf).1, one_mul]
    rfl
  · refine (contDiffAt_const (c := (0 : End3))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      (((A.continuousOn_chart l).isOpen_inter_preimage (A.isOpen_domain l)
        hL.isClosed.isOpen_compl).mem_nhds ⟨hy, hyL⟩)] with q hq
    have h1 : D (φ (κ q.1)) l q.2 μ = 0 := congrFun (hDL (φ (κ q.1)) l q.2 hq.2) μ
    exact (congrArg (β (κ q.1) q.1 • ·) h1).trans (smul_zero (M := ℝ) (A := End3) _)

end WebFoams
