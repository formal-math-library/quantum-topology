/-
A sublevel with tunnels grows from a smaller sublevel by handles of index one.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelCut
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.BasedSides.Glue
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm
import Canon.Lemmas.Port.Manifold.LocalExtremum
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Normal

/-!
# Low heights from tunnels

Let `k` be regular between the levels `0` and `c`.  The sublevel `k ≤ c` with tunnels attached grows
from the sublevel `k ≤ 0` by one handle of index one for each tunnel: a function that rises with `k`
is continued over each tunnel by the standard saddle.

## Main results

* `RefinedNotions.exists_isLowHeight_of_isTunnelCharts`: the low height.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open Bridge Canon HandleCalculus Manifold3 Manifold3.TunnelFilling FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality (differential_pos_of_neg)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The standard saddle falls along the axis. -/
private def saddle (y : E3) : ℝ := y 0 ^ 2 + y 1 ^ 2 - y 2 ^ 2

private theorem hasFDerivAt_saddle (y : E3) :
    HasFDerivAt saddle (∑ l, ![2 * y 0, 2 * y 1, -2 * y 2] l •
      (EuclideanSpace.proj l : E3 →L[ℝ] ℝ)) y := by
  have hp : ∀ l, HasFDerivAt (fun z : E3 => z l) (EuclideanSpace.proj l : E3 →L[ℝ] ℝ) y :=
    fun l => (EuclideanSpace.proj l : E3 →L[ℝ] ℝ).hasFDerivAt
  refine ((((hp 0).pow 2).add ((hp 1).pow 2)).sub ((hp 2).pow 2)).congr_fderiv ?_
  ext v
  simp [Fin.sum_univ_three]
  ring

private theorem contDiff_saddle : ContDiff ℝ ∞ saddle := by
  unfold saddle
  fun_prop

private theorem fderiv_saddle_pos {y : E3} (hy : y ≠ 0) :
    0 < fderiv ℝ saddle y (branchField y) := by
  have h1 : fderiv ℝ saddle y (branchField y) = 2 * ‖y‖ ^ 2 := by
    rw [(hasFDerivAt_saddle y).fderiv, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, branchField]
    ring
  rw [h1]
  have := norm_pos_iff.2 hy
  positivity

private theorem fderiv_fderiv_saddle (y u v : E3) :
    fderiv ℝ (fderiv ℝ saddle) y u v = ∑ l, (![2, 2, -2] : Fin 3 → ℝ) l * u l * v l := by
  rw [fderiv_fderiv_eq_of_coordinates (G := fun l y => ![2 * y 0, 2 * y 1, -2 * y 2] l)
    (G' := fun l => (![2, 2, -2] : Fin 3 → ℝ) l • (EuclideanSpace.proj l : E3 →L[ℝ] ℝ))
    (.of_forall hasFDerivAt_saddle)]
  · simp
  · intro l
    fin_cases l
    · exact (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    · exact (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul 2
    · exact (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul (-2)

/-- Along the common zero level of two functions which grow together, one rises with the other. -/
private theorem fderiv_pos_of_neg {a b : E3 → ℝ} {y v : E3} (ha : DifferentiableAt ℝ a y)
    (hb : DifferentiableAt ℝ b y) (ha0 : a y = 0) (hb0 : b y = 0)
    (hsign : ∀ᶠ z in 𝓝 y, a z < 0 → b z ≤ 0) (hreg : fderiv ℝ b y ≠ 0)
    (hv : 0 < fderiv ℝ a y v) : 0 < fderiv ℝ b y v := by
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ b y u ≠ 0 := by
    by_contra! hall
    exact hreg (ContinuousLinearMap.ext hall)
  have hd : ∀ {a : E3 → ℝ} {v}, differential (𝓡 3) 𝓘(ℝ, ℝ) a y v = fderiv ℝ a y v := fun {a v} =>
    DFunLike.congr_fun mfderiv_eq_fderiv v
  rw [← hd] at hu hv ⊢
  exact differential_pos_of_neg ha.mdifferentiableAt hb.mdifferentiableAt ha0 hb0 hsign hu hv

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {k h : M → ℝ} {c : ℝ} {t : ℕ} {φ : Fin t → E3 → M}

/-- A smooth function that is the standard saddle in the ball of radius two of each tunnel. -/
private theorem exists_saddle (hφ : ∀ j, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ j) ∧ Injective (φ j))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))) :
    ∃ g : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ j, ∀ y ∈ closedBall (0 : E3) 2,
      g (φ j y) = saddle y := by
  set K : Set M := ⋃ j, φ j '' closedBall (0 : E3) 2
  have hK : IsClosed K := (isCompact_iUnion fun j => (isCompact_closedBall (0 : E3) 2).image
    (hφ j).1.contMDiff.continuous).isClosed
  have hconv : ∀ x, Convex ℝ {s | ∀ j, ∀ y ∈ closedBall (0 : E3) 2, φ j y = x → s = saddle y} :=
    fun x s hs s' hs' a b _ _ hab j y hy hx => by
      rw [hs j y hy hx, hs' j y hy hx, ← add_smul, hab, one_smul]
  refine (exists_contMDiffMap_forall_mem_convex_of_local (𝓡 3) (n := ⊤) hconv fun x => ?_).elim
    fun g hg => ⟨g, g.contMDiff, fun j y hy => hg (φ j y) j y hy rfl⟩
  · by_cases hx : ∃ j, x ∈ range (φ j)
    · obtain ⟨j, hj⟩ := hx
      refine ⟨range (φ j), (hφ j).1.isOpenMap.isOpen_range.mem_nhds hj,
        saddle ∘ invFunOn (φ j) univ, ?_, ?_⟩
      · rintro _ ⟨y, rfl⟩
        exact (contDiff_saddle.contMDiff.contMDiffAt.comp _ (contMDiffAt_invFunOn_of_injOn
          isOpen_univ (hφ j).2.injOn (mem_univ y) ((hφ j).1 y)).1).contMDiffWithinAt
      · rintro _ ⟨y, rfl⟩ i z - hz
        obtain rfl : i = j := by
          by_contra hij
          exact disjoint_left.1 (hd hij) ⟨z, hz⟩ ⟨y, rfl⟩
        rw [(hφ i).2 hz]
        exact congrArg saddle ((hφ i).2.injOn.leftInvOn_invFunOn (mem_univ y))
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds fun h => hx ?_, fun _ => 0, contMDiffOn_const, ?_⟩
      · obtain ⟨j, y, -, rfl⟩ := mem_iUnion.1 h
        exact ⟨j, y, rfl⟩
      · rintro _ hy j y hyb rfl
        exact (hy (mem_iUnion.2 ⟨j, y, hyb, rfl⟩)).elim

/-- **Low heights from tunnels.** -/
theorem exists_isLowHeight_of_isTunnelCharts (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hc : 0 < c)
    (hkreg : ∀ x, 0 ≤ k x → k x ≤ c → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0)
    (hφ : IsTunnelCharts {x | k x ≤ c} φ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hhreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hN : ∀ x, 0 ≤ h x ↔ k x ≤ c ∨ ∃ j, x ∈ φ j '' tunnelModel) : ∃ f, IsLowHeight k h f := by
  obtain ⟨hφ1, hφd, hφS⟩ := hφ
  obtain ⟨g, hg, hgφ⟩ := exists_saddle hφ1 hφd
  have hφs : ∀ j, ContMDiff (𝓡 3) (𝓡 3) ∞ (φ j) := fun j => (hφ1 j).1.contMDiff
  have hbij : ∀ j y, Bijective (mfderiv (𝓡 3) (𝓡 3) (φ j) y) := fun j y =>
    ((hφ1 j).1 y).mfderivToContinuousLinearEquiv (by simp) |>.bijective
  have hcomp : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ j y v,
      differential (𝓡 3) 𝓘(ℝ, ℝ) u (φ j y) (mfderiv (𝓡 3) (𝓡 3) (φ j) y v) =
        fderiv ℝ (u ∘ φ j) y v := fun {u} hu j y v => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (hu.mdifferentiable (by simp) _)
      ((hφs j).mdifferentiable (by simp) y)]
    rfl
  have hsm : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ j, ContDiff ℝ ∞ (u ∘ φ j) :=
    fun {u} hu j => (hu.comp (hφs j)).contDiff
  have hreg : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ j y,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u (φ j y) ≠ 0 → fderiv ℝ (u ∘ φ j) y ≠ 0 := fun {u} hu j y h0 h1 =>
    h0 (ContinuousLinearMap.ext fun v => by
      obtain ⟨v, rfl⟩ := (hbij j y).2 v
      exact (hcomp hu j y v).trans (DFunLike.congr_fun h1 v))
  obtain ⟨w, hw⟩ : ∃ w : Fin t → E3 → E3, ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ j y,
      differential (𝓡 3) 𝓘(ℝ, ℝ) u (φ j y) (w j y) = fderiv ℝ (u ∘ φ j) y (branchField y) :=
    ⟨fun j y => mfderiv (𝓡 3) (𝓡 3) (φ j) y (branchField y), fun hu j y => hcomp hu j y _⟩
  have hkS : ∀ j y, k (φ j y) ≤ c ↔ 1 ≤ |y 2| := fun j y => Set.ext_iff.1 (hφS j) y
  -- at its edge the branches leave the sublevel
  have hz : ∀ y : E3, HasFDerivAt (fun z : E3 => 1 - z 2 ^ 2)
      (-((2 * y 2) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ))) y := fun y => by
    have h1 := ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).hasFDerivAt (x := y)).pow 2
    refine (h1.const_sub 1).congr_fderiv ?_
    ext v
    simp
  have hzpos : ∀ y : E3, |y 2| = 1 → 0 < fderiv ℝ (fun z : E3 => 1 - z 2 ^ 2) y (branchField y) :=
    fun y hy => by
      have h1 : y 2 * y 2 = 1 := by rw [← abs_mul_abs_self, hy, one_mul]
      rw [(hz y).fderiv]
      simp [branchField]
      linarith
  have hedge : ∀ j y, |y 2| = 1 → 0 < fderiv ℝ (k ∘ φ j) y (branchField y) := fun j y hy => by
    have hy2 : 1 - y 2 ^ 2 = 0 := by rw [← sq_abs, hy]; norm_num
    have h1 : k (φ j y) = c := by
      refine ((hkS j y).2 hy.ge).eq_of_not_lt fun hlt => ?_
      have h2 : IsLocalMax (fun z : E3 => 1 - z 2 ^ 2) y := by
        filter_upwards [(hsm hk j).continuous.continuousAt.eventually_lt_const hlt] with z hz
        have := (one_le_sq_iff_one_le_abs _).2 ((hkS j z).1 (le_of_lt hz))
        rw [hy2]
        linarith
      have h3 := hzpos y hy
      rw [h2.fderiv_eq_zero] at h3
      exact lt_irrefl _ h3
    have h2 : fderiv ℝ (fun z => k (φ j z) - c) y = fderiv ℝ (k ∘ φ j) y := fderiv_sub_const c
    rw [← h2]
    refine fderiv_pos_of_neg (hz y).differentiableAt
      (((hsm hk j).differentiable (by simp) y).sub_const c) hy2 (sub_eq_zero.2 h1)
      (.of_forall fun z hz => ?_) (h2 ▸ hreg hk j y (hkreg _ (h1 ▸ hc.le) h1.le)) (hzpos y hy)
    exact sub_nonpos.2 ((hkS j z).2 ((one_le_sq_iff_one_le_abs _).1 (by linarith)))
  -- the branches leave it in a band about the edge
  have hbf : Continuous branchField := by
    unfold branchField
    fun_prop
  set Q : Set M := ⋃ j, φ j '' (closedBall 0 2 ∩
    {y | |y 2| ≤ 1 ∧ fderiv ℝ (k ∘ φ j) y (branchField y) ≤ 0})
  have hQ : IsCompact Q := isCompact_iUnion fun j => ((isCompact_closedBall (0 : E3) 2).inter_right
    ((isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const).inter
      (isClosed_le ((((hsm hk j).continuous_fderiv (by simp))).clm_apply hbf)
        continuous_const))).image (hφs j).continuous
  obtain ⟨b, hcb, hb⟩ := hQ.exists_forall_le' hk.continuous.continuousOn (a := c) fun x hx => by
    obtain ⟨j, y, ⟨-, hy1, hy2⟩, rfl⟩ := mem_iUnion.1 hx
    exact not_le.1 fun hle => (hedge j y (hy1.antisymm ((hkS j y).1 hle))).not_ge hy2
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x => k x - g x)
    (hk.continuous.sub hg.continuous).continuousOn
  obtain ⟨α, hcα, hαb⟩ := exists_between hcb
  obtain ⟨β, hαβ, hβb⟩ := exists_between hαb
  obtain ⟨F, hF, hF1, hF2, hF3⟩ := exists_join hk (contMDiff_const.add hk) hg (α := α) (β := β)
    (f := fun x => -B + k x) hαβ fun x _ _ => by
      have := (le_abs_self _).trans (hB x (mem_univ x))
      linarith
  have hFk : ∀ x, k x < α → F =ᶠ[𝓝 x] fun y => -B + k y := fun x hx =>
    (hk.continuous.continuousAt.eventually_lt_const hx).mono fun y hy => hF1 y hy.le
  have hFg : ∀ x, β < k x → F =ᶠ[𝓝 x] fun y => 0 + g y := fun x hx =>
    (hk.continuous.continuousAt.eventually_const_lt hx).mono fun y hy =>
      (hF2 y hy.le).trans (zero_add _).symm
  have hgs : ∀ j, ∀ y ∈ ball (0 : E3) 2, g ∘ φ j =ᶠ[𝓝 y] saddle := fun j y hy =>
    eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => hgφ j z (ball_subset_closedBall hz)
  have hball : ∀ y ∈ tunnelPiece, y ∈ ball (0 : E3) 2 := fun y hy => by
    have h1 := sq_add_sq_lt_one_of_mem_tunnelPiece hy
    have h2 : y 2 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hy.2
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg y) zero_le_two, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    linarith
  -- so the function rises along the branches
  have hrise : ∀ j, ∀ y ∈ tunnelPiece, y ≠ 0 →
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) F (φ j y) (w j y) := fun j y hy hy0 => by
    have h1 : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g (φ j y) (w j y) := by
      rw [hw hg, (hgs j y (hball y hy)).fderiv_eq]
      exact fderiv_saddle_pos hy0
    rcases lt_or_ge β (k (φ j y)) with h2 | h2
    · rwa [(isCritical_congr_const_add hg (hFg _ h2)).1]
    · have h3 : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k (φ j y) (w j y) := by
        rw [hw hk]
        by_contra! h3
        exact (hb _ (mem_iUnion.2 ⟨j, y, ⟨ball_subset_closedBall (hball y hy), le_of_lt hy.2, h3⟩,
          rfl⟩)).not_gt (h2.trans_lt hβb)
      have h4 := (isCritical_congr_const_add (c := -B) (F := fun x => -B + k x) hk
        (x := φ j y) (.of_forall fun _ => rfl)).1
      rcases lt_or_ge (k (φ j y)) α with h5 | h5
      · rwa [(isCritical_congr_const_add hk (hFk _ h5)).1]
      · exact (hF3 _ h5 h2).2.2 _ h3 (h4 ▸ h3) h1
  have hkx : ∀ x, 0 ≤ k x → k x ≤ c → ∃ v : E3, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x v :=
    fun x h0 h1 => by
      obtain ⟨u, hu⟩ : ∃ u : E3, differential (𝓡 3) 𝓘(ℝ, ℝ) k x u ≠ 0 := by
        by_contra! hall
        exact hkreg x h0 h1 (ContinuousLinearMap.ext hall)
      rcases hu.lt_or_gt with h2 | h2
      · exact ⟨-u, lt_of_lt_of_eq (neg_pos.2 h2) (map_neg _ u).symm⟩
      · exact ⟨u, h2⟩
  have htun : ∀ x, 0 ≤ h x → c < k x → ∃ j, ∃ y ∈ tunnelPiece, φ j y = x := fun x hx hkx => by
    obtain ⟨j, y, hy, rfl⟩ := ((hN x).1 hx).resolve_left hkx.not_ge
    exact ⟨j, y, ⟨hy, not_le.1 fun h1 => hkx.not_ge ((hkS j y).2 h1)⟩, rfl⟩
  refine ⟨F, hF, fun x hx => ?_, fun x hx => ?_, fun x hkx0 hhx hcx => ?_⟩
  · obtain ⟨v, hv⟩ := hkx x hx.ge (hx ▸ hc.le)
    refine ⟨v, hv, ?_⟩
    rwa [(isCritical_congr_const_add hk (hFk x (hx ▸ hc.trans hcα))).1]
  · rcases le_or_gt (k x) c with h1 | h1
    · have h2 : k x = c := h1.eq_of_not_lt fun hl => hhreg x hx <| IsLocalMin.mfderiv_eq_zero' <| by
        filter_upwards [hk.continuous.continuousAt.eventually_lt_const hl] with y hy
        exact hx.trans_le ((hN y).2 (.inl hy.le))
      obtain ⟨v, hv⟩ := hkx x (h2 ▸ hc.le) h1
      refine ⟨v, ?_, ?_⟩
      · have h3 := (isCritical_congr_const_add (c := -c) (F := fun y => -c + k y) hk (x := x)
          (.of_forall fun _ => rfl)).1
        have hn : ∀ v : E3, differential (𝓡 3) 𝓘(ℝ, ℝ) (-h) x v =
            -differential (𝓡 3) 𝓘(ℝ, ℝ) h x v := fun v => by
          rw [differential, mfderiv_neg]
          rfl
        obtain ⟨u, hu⟩ : ∃ u : E3, differential (𝓡 3) 𝓘(ℝ, ℝ) h x u ≠ 0 := by
          by_contra! hall
          exact hhreg x hx (ContinuousLinearMap.ext hall)
        have h4 := differential_pos_of_neg (f := fun y => -c + k y) (k := -h)
          ((contMDiff_const.add hk).mdifferentiable (by simp) x)
          (hh.neg.mdifferentiable (by simp) x) (by rw [h2]; ring) (by simp [hx])
          (.of_forall fun y hy => neg_nonpos.2 ((hN y).2 (.inl (by linarith))))
          ((hn u).trans_ne (neg_ne_zero.2 hu)) (h3 ▸ hv)
        rw [hn] at h4
        exact neg_pos.1 h4
      · rwa [(isCritical_congr_const_add hk (hFk x (h2 ▸ hcα))).1]
    · obtain ⟨j, y, hy, rfl⟩ := htun x hx.ge h1
      have hd0 : tunnelDefect y = 0 := (mem_tunnelModel_iff.1 hy.1).eq_of_not_lt fun hlt =>
        hreg hh j y (hhreg _ hx) <| IsLocalMin.fderiv_eq_zero <| by
          filter_upwards [contDiff_tunnelDefect.continuous.continuousAt.eventually_lt_const hlt]
            with z hz
          exact hx.trans_le ((hN _).2 (.inr ⟨j, z, mem_tunnelModel_iff.2 hz.le, rfl⟩))
      refine ⟨w j y, ?_, hrise j y hy ?_⟩
      · have h2 : fderiv ℝ (-(h ∘ φ j)) y = -fderiv ℝ (h ∘ φ j) y := fderiv_neg
        have h3 := fderiv_pos_of_neg (contDiff_tunnelDefect.differentiable (by simp) y)
          ((hsm hh j).differentiable (by simp) y).neg hd0 (by simp [hx]) (.of_forall fun z hz =>
            neg_nonpos.2 ((hN _).2 (.inr ⟨j, z, mem_tunnelModel_iff.2 hz.le, rfl⟩)))
          (h2 ▸ neg_ne_zero.2 (hreg hh j y (hhreg _ hx))) (fderiv_tunnelDefect_pos hd0)
        rw [h2] at h3
        rw [hw hh]
        exact neg_pos.1 h3
      · rintro rfl
        norm_num [tunnelDefect, Real.smoothTransition.zero] at hd0
  · rcases le_or_gt (k x) c with h1 | h1
    · obtain ⟨v, hv⟩ := hkx x hkx0.le h1
      rw [← (isCritical_congr_const_add hk (hFk x (h1.trans_lt hcα))).1] at hv
      exact absurd (DFunLike.congr_fun hcx.2 v) hv.ne'
    · obtain ⟨j, y, hy, rfl⟩ := htun x hhx.le h1
      have hy0 : y = 0 := by
        by_contra hy0
        exact absurd (DFunLike.congr_fun hcx.2 _) (hrise j y hy hy0).ne'
      subst hy0
      have h2 : β < k (φ j 0) := hβb.trans_le (hb _ (mem_iUnion.2 ⟨j, 0, ⟨by simp, by simp, by
        rw [show branchField 0 = 0 by ext l; fin_cases l <;> simp [branchField], map_zero]⟩, rfl⟩))
      have h3 : F ∘ φ j =ᶠ[𝓝 0] saddle := by
        filter_upwards [(hφs j).continuous.continuousAt.eventually (hFg _ h2), hgs j 0 (hball 0 hy)]
          with z h4 h5
        rw [comp_apply, h4, zero_add]
        exact h5
      refine isNondegenerate_isLow_of_param isOpen_univ (hφs j).contMDiffOn (hφ1 j).2.injOn
        (fun y _ => hbij j y) hF (mem_univ 0) h3 ?_ (fun l => ?_) (fderiv_fderiv_saddle 0)
        ⟨0, 1, by decide, two_pos, two_pos⟩
      · rw [(hasFDerivAt_saddle 0).fderiv]
        simp [Fin.sum_univ_three]
      · fin_cases l <;> simp

end RefinedNotions

end
