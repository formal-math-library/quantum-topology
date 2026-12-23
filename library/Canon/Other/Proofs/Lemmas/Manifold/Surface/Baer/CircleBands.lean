import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Position
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Coordinates about one circle of a necklace

Turning a band of a necklace round by half turns and mirroring its coordinates gives bands in
which every vertex and every quarter next to the circle can be put at the same place: the
necklace is there the middle line together with the fibres at the whole and half turns.

## Main definitions

* `Canon.Necklace.IsCircleBand`: the band of a circle moved by half turns and mirrors.

## Main results

* `Canon.Necklace.IsCircleBand.mem_graph_iff`: the necklace in these coordinates.
* `Canon.Necklace.IsCircleBand.isCrossing_axis`, `Canon.Necklace.IsCircleBand.isCrossing_fibre`:
  transversal crossings of the middle line and of the fibres.
* `Canon.Necklace.IsCircleBand.exists_coord_axis`, `Canon.Necklace.IsCircleBand.exists_coord_fibre`:
  crossings read in these coordinates.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Necklace

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {n : ℕ}
  {N : Necklace F n}

variable (N) in
/-- `e` is the band of the circle `i` read after half turns and changes of sign of both
coordinates. -/
def IsCircleBand (e : ℝ × ℝ → F) (i : ZMod n) : Prop :=
  ∃ ε η : ℝ, ∃ m : ℤ, (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
    ∀ q, e q = N.band i (ε * q.1 + m / 2, η * q.2)

/-- The sine of a turn moved by half turns and mirrored vanishes at the same places. -/
theorem sin_flip_eq_zero_iff {ε x : ℝ} (hε : ε = 1 ∨ ε = -1) (m : ℤ) :
    Real.sin (2 * π * (ε * x + m / 2)) = 0 ↔ Real.sin (2 * π * x) = 0 := by
  rw [show 2 * π * (ε * x + m / 2) = ε * (2 * π * x) + m * π by ring, Real.sin_add_int_mul_pi]
  rcases hε with rfl | rfl <;> simp [neg_one_zpow_eq_ite] <;> split_ifs <;> simp

namespace IsCircleBand

variable {e : ℝ × ℝ → F} {i : ZMod n} (he : N.IsCircleBand e i)
include he

/-- It is a band. -/
theorem isAnnularBand : IsAnnularBand (𝓡 2) e := by
  obtain ⟨ε, η, m, hε, hη, he⟩ := he
  have hb := N.isAnnularBand i
  set L : ℝ × ℝ → ℝ × ℝ := fun q => (ε * q.1 + m / 2, η * q.2)
  have hL : ∀ q, HasFDerivAt L ((ε • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (η • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
    ((hasFDerivAt_fst.const_mul ε).add_const _).prodMk (hasFDerivAt_snd.const_mul η)
  rw [show e = N.band i ∘ L from funext he]
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  refine ⟨hb.contMDiff.comp (ContDiff.contMDiff (by fun_prop)), fun x s => ?_, fun p q h => ?_,
    fun q => ?_⟩
  · rcases hε with rfl | rfl
    · show N.band i (1 * (x + 1) + m / 2, η * s) = N.band i (1 * x + m / 2, η * s)
      rw [← hb.periodic (1 * x + m / 2)]
      congr 2
      ring
    · show N.band i (-1 * (x + 1) + m / 2, η * s) = N.band i (-1 * x + m / 2, η * s)
      rw [← hb.periodic (-1 * (x + 1) + m / 2)]
      congr 2
      ring
  · obtain ⟨h2, k, h1⟩ := hb.injective_mod _ _ h
    simp only [L] at h1 h2
    refine ⟨?_, ?_⟩
    · linear_combination η * h2 - (p.2 - q.2) * hη2
    · rcases hε with rfl | rfl
      · exact ⟨k, by linarith⟩
      · exact ⟨-k, by push_cast; linarith⟩
  · rw [mfderiv_comp q ((hb.contMDiff.mdifferentiable (by simp)) _)
      (hL q).hasMFDerivAt.mdifferentiableAt, (hL q).hasMFDerivAt.mfderiv]
    refine (hb.bijective_mfderiv _).comp (Function.bijective_iff_has_inverse.2
      ⟨fun v : ℝ × ℝ => (ε * v.1, η * v.2), fun v => ?_, fun v => ?_⟩) <;>
    · refine Prod.ext ?_ ?_
      · show ε * (ε * v.1) = v.1
        rw [← mul_assoc, hε2, one_mul]
      · show η * (η * v.2) = v.2
        rw [← mul_assoc, hη2, one_mul]

/-- Its middle line runs along the circle. -/
theorem apply_mem_core (x : ℝ) : e (x, 0) ∈ N.core i := by
  obtain ⟨ε, η, m, -, -, he⟩ := he
  exact ⟨ε * x + m / 2, by simp [he]⟩

/-- Its circle is met in the middle only. -/
theorem mem_core_self_iff [T2Space F] (x y : ℝ) : e (x, y) ∈ N.core i ↔ y = 0 := by
  obtain ⟨ε, η, m, -, hη, hee⟩ := id he
  refine ⟨fun h => ?_, fun h => h ▸ he.apply_mem_core x⟩
  rw [hee, N.mem_band_iff] at h
  have h2 : ∀ d : ℤ, (d = 1 ∨ d = -1) → i ≠ i + d := fun d hd e => by
    have h5 : (d : ZMod n) = 0 := by linear_combination -e
    have h6 : |d| = 1 := by rcases hd with rfl | rfl <;> rfl
    have h7 := dvd_abs _ _ |>.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h5)
    rw [h6] at h7
    have := Int.le_of_dvd one_pos h7
    have := N.four_le
    omega
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · rcases hη with rfl | rfl <;> simpa using h
  · exact absurd (h.trans (by push_cast; ring)) (h2 (-1) (.inr rfl))
  · exact absurd (h.trans (by push_cast; ring)) (h2 1 (.inl rfl))

/-- In it the necklace is the middle line with the fibres at whole and half turns. -/
theorem mem_graph_iff (x y : ℝ) :
    e (x, y) ∈ N.graph ↔ y = 0 ∨ Real.sin (2 * π * x) = 0 := by
  obtain ⟨ε, η, m, hε, hη, he⟩ := he
  have h : ∀ b, N.height b (N.band i (ε * x + m / 2, η * y)) = 0 ↔
      (b = N.plane i ∧ y = 0) ∨ (b = !N.plane i ∧ Real.sin (2 * π * x) = 0) := fun b => by
    rcases eq_or_ne b (N.plane i) with rfl | hb
    · rw [← sign_eq_zero_iff, N.sign_height, sign_eq_zero_iff]
      rcases hη with rfl | rfl <;> simp
    · rw [Bool.eq_not.2 hb, ← sign_eq_zero_iff, N.sign_height_not, sign_eq_zero_iff,
        sin_flip_eq_zero_iff hε]
      simp
  rw [N.mem_graph_iff, he]
  simp only [h]
  exact ⟨fun ⟨b, hb⟩ => hb.imp And.right And.right,
    fun hb => hb.elim (fun h => ⟨_, .inl ⟨rfl, h⟩⟩) fun h => ⟨_, .inr ⟨rfl, h⟩⟩⟩

/-- A curve reaching height zero with non-zero speed off the fibres crosses the circle. -/
theorem isCrossing_axis {u : ℝ → F} {t : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ∞ γ t)
    (hu : u =ᶠ[𝓝 t] e ∘ γ) (h0 : (γ t).2 = 0) (hd : deriv (fun s => (γ s).2) t ≠ 0)
    (hs : Real.sin (2 * π * (γ t).1) ≠ 0) : N.IsCrossing u t i := by
  obtain ⟨ε, η, m, hε, hη, he⟩ := he
  refine ⟨fun s => (ε * (γ s).1 + m / 2, η * (γ s).2), ?_, hu.trans (.of_forall fun s => he _),
    by simp [h0], ?_, (sin_flip_eq_zero_iff hε m).not.2 hs⟩
  · exact ((contDiffAt_const.mul hγ.fst).add contDiffAt_const).prodMk
      (contDiffAt_const.mul hγ.snd)
  · show deriv (fun s => η * (γ s).2) t ≠ 0
    rw [deriv_const_mul _ (hγ.snd.differentiableAt (by simp))]
    exact mul_ne_zero (by rcases hη with rfl | rfl <;> norm_num) hd

/-- A crossing of the circle read in the band. -/
theorem exists_coord_axis {u : ℝ → F} {t : ℝ} (hu : N.IsCrossing u t i) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ γ t ∧ u =ᶠ[𝓝 t] e ∘ γ ∧ (γ t).2 = 0 ∧
      deriv (fun s => (γ s).2) t ≠ 0 ∧ Real.sin (2 * π * (γ t).1) ≠ 0 := by
  obtain ⟨ε, η, m, hε, hη, he⟩ := he
  obtain ⟨γ, hγ, hu, h0, hd, hs⟩ := hu
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hη2 : η * η = 1 := by rcases hη with rfl | rfl <;> norm_num
  refine ⟨fun s => (ε * ((γ s).1 - m / 2), η * (γ s).2), ?_, ?_, by simp [h0], ?_, ?_⟩
  · exact (contDiffAt_const.mul (hγ.fst.sub contDiffAt_const)).prodMk
      (contDiffAt_const.mul hγ.snd)
  · filter_upwards [hu] with s hs
    rw [hs, comp_apply, comp_apply, he]
    congr 1
    exact Prod.ext (by simp [← mul_assoc, hε2]) (by simp [← mul_assoc, hη2])
  · show deriv (fun s => η * (γ s).2) t ≠ 0
    rw [deriv_const_mul _ (hγ.snd.differentiableAt (by simp))]
    exact mul_ne_zero (by rcases hη with rfl | rfl <;> norm_num) hd
  · refine (sin_flip_eq_zero_iff hε m).not.1 ?_
    rw [← mul_assoc, hε2, one_mul, sub_add_cancel]
    exact hs

variable [T2Space F]

/-- The fibre at the origin lies on a neighbour of the circle. -/
theorem exists_fibre : ∃ j, (j = i - 1 ∨ j = i + 1) ∧ N.plane j = !N.plane i ∧
    (∀ y, e (0, y) ∈ N.core j) ∧ ∀ y, y ≠ 0 → ∀ k, e (0, y) ∈ N.core k → k = j := by
  obtain ⟨ε, η, m, -, hη, he⟩ := he
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hne : ∀ {y : ℝ}, y ≠ 0 → η * y ≠ 0 := fun hy => mul_ne_zero hη0 hy
  have hpar : ∀ a b : ℤ, (a : ℝ) = 1 / 2 + b → False := fun a b h => by
    have h' : ((2 * a : ℤ) : ℝ) = ((1 + 2 * b : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h'
    omega
  obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := m.even_or_odd
  · refine ⟨i - 1, .inl rfl, N.plane_sub_one i, fun y => ?_, fun y hy l hl => ?_⟩
    · rw [he, N.mem_band_iff]
      exact .inr (.inl ⟨⟨k, by push_cast; ring⟩, rfl⟩)
    · rw [he, N.mem_band_iff] at hl
      rcases hl with ⟨h, -⟩ | ⟨-, h⟩ | ⟨⟨b, h⟩, -⟩
      · exact absurd h (hne hy)
      · exact h
      · exact (hpar k b (by push_cast at h; linarith)).elim
  · refine ⟨i + 1, .inr rfl, N.plane_add_one i, fun y => ?_, fun y hy l hl => ?_⟩
    · rw [he, N.mem_band_iff]
      exact .inr (.inr ⟨⟨k, by push_cast; ring⟩, rfl⟩)
    · rw [he, N.mem_band_iff] at hl
      rcases hl with ⟨h, -⟩ | ⟨⟨b, h⟩, -⟩ | ⟨-, h⟩
      · exact absurd h (hne hy)
      · exact (hpar b k (by push_cast at h; linarith)).elim
      · exact h

/-- Near a point of the fibre at the origin the band of the neighbour is a change of coordinates
which keeps the fibre at height zero and changes the height with the turn. -/
theorem exists_fibre_transition {j : ZMod n} {y : ℝ} (hy : e (0, y) ∈ N.core j) (hy0 : y ≠ 0) :
    ∃ φ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ φ (0, y) ∧
      (∀ᶠ q in 𝓝 (0, y), e q = N.band j (φ q)) ∧ (φ (0, y)).2 = 0 ∧
      Real.sin (2 * π * (φ (0, y)).1) ≠ 0 ∧
      (fderiv ℝ φ (0, y) (0, 1)).2 = 0 ∧ (fderiv ℝ φ (0, y) (1, 0)).2 ≠ 0 := by
  obtain ⟨j', hj', hpl, hcore, huniq⟩ := he.exists_fibre
  obtain rfl := huniq y hy0 j hy
  obtain ⟨s₀, hs₀⟩ := id hy
  have hbj := N.isAnnularBand j
  have hl := hbj.isLocalDiffeomorph (s₀, 0)
  set L := hl.localInverse
  set φ : ℝ × ℝ → ℝ × ℝ := fun q => L (e q)
  have hb := he.isAnnularBand
  simp only at hs₀
  have hLs : N.band j (s₀, 0) ∈ L.source := hl.localInverse_mem_source
  have hφ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ (0, y) :=
    (hs₀ ▸ hl.localInverse_contMDiffAt).comp _ (hb.contMDiff _)
  have hφy : φ (0, y) = (s₀, 0) := by
    show L (e (0, y)) = _
    rw [← hs₀]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have heq : ∀ᶠ q in 𝓝 ((0 : ℝ), y), e q = N.band j (φ q) := by
    filter_upwards [hb.contMDiff.continuous.continuousAt.eventually_mem
      (L.open_source.mem_nhds (hs₀ ▸ hLs))] with q hq
    exact (hl.localInverse_right_inv hq).symm
  have hd : HasFDerivAt φ (fderiv ℝ φ (0, y)) (0, y) :=
    ((contMDiffAt_iff_contDiffAt.1 hφ).differentiableAt (by simp)).hasFDerivAt
  have hbij : Bijective (fderiv ℝ φ (0, y)) := by
    have h1 := hb.bijective_mfderiv (0, y)
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, y) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (N.band j) (φ (0, y))).comp (fderiv ℝ φ (0, y)) := by
      rw [show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, y) =
          mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (N.band j ∘ φ) (0, y) from Filter.EventuallyEq.mfderiv_eq heq]
      exact (mfderiv_comp (0, y) (hbj.contMDiff.mdifferentiable (by simp) _)
        hd.hasMFDerivAt.mdifferentiableAt).trans (by rw [hd.hasMFDerivAt.mfderiv]; rfl)
    have hinj : Injective (fderiv ℝ φ (0, y)) := fun v w h => h1.1 (by
      rw [h2]
      exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (N.band j) (φ (0, y))) h)
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ φ (0, y) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ))).1 hinj⟩
  have hvert : ∀ᶠ s in 𝓝 y, (φ (0, s)).2 = 0 := by
    filter_upwards [(Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually heq] with s hs
    have h : N.band j (φ (0, s)) ∈ N.core j := hs ▸ hcore s
    rw [← Prod.mk.eta (p := φ (0, s)), N.mem_band_iff] at h
    have h4 : ∀ d : ℤ, (d = 1 ∨ d = -1) → j ≠ j + d := fun d hd e => by
      have h5 : (d : ZMod n) = 0 := by linear_combination -e
      have h6 : |d| = 1 := by rcases hd with rfl | rfl <;> rfl
      have h7 := dvd_abs _ _ |>.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h5)
      rw [h6] at h7
      have := Int.le_of_dvd one_pos h7
      have := N.four_le
      omega
    rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd (h.trans (by push_cast; ring)) (h4 (-1) (.inr rfl))
    · exact absurd (h.trans (by push_cast; ring)) (h4 1 (.inl rfl))
  have h01 : (fderiv ℝ φ (0, y) (0, 1)).2 = 0 := by
    have h := hasFDerivAt_snd.comp_hasDerivAt (f := fun s => φ (0, s)) y
      (hd.comp_hasDerivAt (f := fun s : ℝ => ((0 : ℝ), s)) y
        ((hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)))
    exact h.unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hvert)
  refine ⟨φ, contMDiffAt_iff_contDiffAt.1 hφ, heq, by rw [hφy], fun h0 => ?_, h01, fun h10 => ?_⟩
  · rw [hφy] at h0
    obtain ⟨m, hm | hm⟩ := sin_two_pi_mul_eq_zero_iff.1 h0
    · have h' : e (0, y) ∈ N.core (j - 1) :=
        hs₀ ▸ N.mem_band_iff.2 (.inr (.inl ⟨⟨m, hm⟩, rfl⟩))
      have hpj := congrArg N.plane (huniq y hy0 _ h')
      rw [N.plane_sub_one] at hpj
      cases hb : N.plane j <;> simp [hb] at hpj
    · have h' : e (0, y) ∈ N.core (j + 1) :=
        hs₀ ▸ N.mem_band_iff.2 (.inr (.inr ⟨⟨m, hm⟩, rfl⟩))
      have hpj := congrArg N.plane (huniq y hy0 _ h')
      rw [N.plane_add_one] at hpj
      cases hb : N.plane j <;> simp [hb] at hpj
  · obtain ⟨v, hv⟩ := hbij.2 (0, 1)
    have := congrArg Prod.snd hv
    rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul,
      map_smul] at this
    simp [h01, h10] at this

/-- A curve passing the fibre at the origin off the middle with non-zero horizontal speed crosses
the neighbour. -/
theorem isCrossing_fibre {u : ℝ → F} {t : ℝ} {γ : ℝ → ℝ × ℝ} (hγ : ContDiffAt ℝ ∞ γ t)
    (hu : u =ᶠ[𝓝 t] e ∘ γ) (h0 : (γ t).1 = 0) (hd : deriv (fun s => (γ s).1) t ≠ 0)
    (hy : (γ t).2 ≠ 0) {j : ZMod n} (hj : u t ∈ N.core j) : N.IsCrossing u t j := by
  have hγt : γ t = ((0 : ℝ), (γ t).2) := Prod.ext h0 rfl
  rw [hu.self_of_nhds, comp_apply, hγt] at hj
  obtain ⟨φ, hφ, heq, hφ0, hsin, h01, h10⟩ := he.exists_fibre_transition hj hy
  rw [← hγt] at hφ heq hφ0 hsin h01 h10
  refine ⟨φ ∘ γ, hφ.comp t hγ, ?_, hφ0, ?_, hsin⟩
  · filter_upwards [hu, hγ.continuousAt.eventually heq] with s h1 h2
    rw [h1, comp_apply, h2]; rfl
  · have hγd := (hγ.differentiableAt (by simp)).hasDerivAt
    have h : HasDerivAt (fun s => (φ (γ s)).2) (fderiv ℝ φ (γ t) (deriv γ t)).2 t :=
      hasFDerivAt_snd.comp_hasDerivAt (f := fun s => φ (γ s)) t
        ((hφ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγd)
    show deriv (fun s => (φ (γ s)).2) t ≠ 0
    rw [h.deriv,
      show deriv γ t = (deriv γ t).1 • ((1 : ℝ), (0 : ℝ)) + (deriv γ t).2 • ((0 : ℝ), (1 : ℝ))
      by simp, map_add, map_smul, map_smul]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h01, mul_zero, add_zero]
    refine mul_ne_zero ?_ h10
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt (f := γ) t hγd
    exact fun h0 => hd (h1.deriv.trans h0)

/-- A crossing of the neighbour at the fibre at the origin, read in the band. -/
theorem exists_coord_fibre {u : ℝ → F} {t : ℝ} {j : ZMod n} (hu : N.IsCrossing u t j) {y : ℝ}
    (hy : u t = e (0, y)) :
    ∃ γ : ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ γ t ∧ u =ᶠ[𝓝 t] e ∘ γ ∧ γ t = (0, y) ∧
      deriv (fun s => (γ s).1) t ≠ 0 := by
  have hy0 : y ≠ 0 := fun h => by
    obtain ⟨j', -, hpl, hcore, -⟩ := he.exists_fibre
    have h1 : u t ∈ N.core i := by rw [hy, h]; exact he.apply_mem_core 0
    have h2 : u t ∈ N.core j' := by rw [hy]; exact hcore y
    rw [hu.mem_core_iff] at h1 h2
    rw [h2, ← h1] at hpl
    cases h : N.plane i <;> simp [h] at hpl
  have hyj : e (0, y) ∈ N.core j := hy ▸ hu.mem_core_iff.2 rfl
  obtain ⟨φ, hφ, heq, hφ0, -, h01, -⟩ := he.exists_fibre_transition hyj hy0
  obtain ⟨γ, hγ, hu', h0, hd, -⟩ := hu
  have hl := he.isAnnularBand.isLocalDiffeomorph (0, y)
  set L := hl.localInverse
  have hut : u t = e (0, y) := hy
  have hc : ContDiffAt ℝ ∞ (fun s => L (N.band j (γ s))) t := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp t (g := L) ?_
      ((N.isAnnularBand j).contMDiff.contMDiffAt.comp t (contMDiffAt_iff_contDiffAt.2 hγ)))
    rw [show N.band j (γ t) = e (0, y) from hu'.self_of_nhds.symm.trans hut]
    exact hl.localInverse_contMDiffAt
  have h0' : L (N.band j (γ t)) = (0, y) := by
    rw [show N.band j (γ t) = e (0, y) from hu'.self_of_nhds.symm.trans hut]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hev : u =ᶠ[𝓝 t] e ∘ fun s => L (N.band j (γ s)) := by
    filter_upwards [hu', ((N.isAnnularBand j).contMDiff.continuous.continuousAt.comp
      hγ.continuousAt).eventually_mem (L.open_source.mem_nhds (by
        rw [show (N.band j ∘ γ) t = e (0, y) from hu'.self_of_nhds.symm.trans hut]
        exact hl.localInverse_mem_source))] with s h1 h2
    rw [h1, comp_apply, comp_apply]
    exact (hl.localInverse_right_inv h2).symm
  refine ⟨_, hc, hev, h0', fun hzero => hd ?_⟩
  -- the height in the band of the neighbour is that of the transition
  set c : ℝ → ℝ × ℝ := fun s => L (N.band j (γ s))
  have hcd := (hc.differentiableAt (by simp)).hasDerivAt
  have hφt : HasFDerivAt φ (fderiv ℝ φ (c t)) (c t) := by
    rw [show c t = (0, y) from h0']
    exact (hφ.differentiableAt (by simp)).hasFDerivAt
  have hφc : ∀ᶠ s in 𝓝 t, φ (c s) = γ s ∨ (φ (c s)).2 = (γ s).2 := by
    filter_upwards [(hc.continuousAt).eventually (show ∀ᶠ q in 𝓝 (c t), e q = N.band j (φ q) by
      rw [show c t = (0, y) from h0']; exact heq), hev, hu'] with s h1 h2 h3
    refine .inr ?_
    rw [comp_apply] at h2 h3
    exact ((N.isAnnularBand j).injective_mod _ _ (h1.symm.trans (h2.symm.trans h3))).1
  have h : HasDerivAt (fun s => (φ (c s)).2) (fderiv ℝ φ (c t) (deriv c t)).2 t :=
    hasFDerivAt_snd.comp_hasDerivAt (f := fun s => φ (c s)) t (hφt.comp_hasDerivAt t hcd)
  have hγ2 : (fun s => (γ s).2) =ᶠ[𝓝 t] fun s => (φ (c s)).2 := hφc.mono fun s hs =>
    hs.elim (fun e => by show _ = (φ (c s)).2; rw [e]) Eq.symm
  rw [hγ2.deriv_eq, h.deriv]
  have hc1 : (deriv c t).1 = 0 :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := c t)).comp_hasDerivAt (f := c) t hcd).deriv.symm.trans hzero
  rw [show deriv c t = (deriv c t).1 • ((1 : ℝ), (0 : ℝ)) + (deriv c t).2 • ((0 : ℝ), (1 : ℝ))
      by simp, map_add, map_smul, map_smul, hc1, show c t = (0, y) from h0']
  simp [h01]

end IsCircleBand

end Canon.Necklace

end
