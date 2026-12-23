/-
The basic neighbourhoods of a closed submanifold are neighbourhoods.
-/
import Canon.Published5.SubmanifoldTranslation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The basic neighbourhoods of a closed submanifold are neighbourhoods

In the space of closed submanifolds of a finite-dimensional real vector space `V` the submanifolds
that agree, on a compact set, with the image of an embedding of `M` close to the inclusion form a
neighbourhood of `M`. The reason is that a submanifold `Q` near a submanifold `P` near `M` is near
`M`: the displacement of `P` to `Q`, cut off far away, can be added to the embedding of `M`.

## Main results

* `Published5.exists_localRetraction`: near its points a submanifold is a smooth retract.
* `Published5.exists_lipschitz`: small vectors along a submanifold have a small Lipschitz constant.
* `Published5.basicNhd_mem_nhds`: the basic neighbourhoods are neighbourhoods.
-/

open Set Filter Topology HigherBord
open scoped ContDiff NNReal

namespace Published5

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ}

/-- **Near each of its points a submanifold is a smooth retract** of the space. -/
theorem exists_localRetraction {M : Set V} (hM : IsSubmanifold d M) {x : V} (hx : x ∈ M) :
    ∃ s : V → V, ContDiffAt ℝ 1 s x ∧ s x = x ∧ ∀ᶠ z in 𝓝 x, s z ∈ M ∧ (z ∈ M → s z = z) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨c, F, -, hF, hsurj, U, hU, hxU, hMU⟩ := hM x hx
  obtain ⟨R, hR⟩ :=
    (fderiv ℝ F x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  set L := fderiv ℝ F x
  have hLR : ∀ w, L (R w) = w := fun w => DFunLike.congr_fun hR w
  have hmem : ∀ z ∈ U, z ∈ M ↔ F z = 0 := fun z hz => by
    have := Set.ext_iff.1 hMU z
    simpa [hz] using this
  -- a chart in which the submanifold is the kernel of `L`
  let H : V → V := fun z => z - x + R (F z - L (z - x))
  have hLH : ∀ z, L (H z) = F z := fun z => by simp [H, hLR]
  have hH : ContDiffAt ℝ 1 H x := by
    have : ContDiff ℝ 1 F := hF.of_le (by simp)
    fun_prop
  have hHx : H x = 0 := by simp [H, (hmem x hxU).1 hx]
  have hd : HasFDerivAt H ((ContinuousLinearEquiv.refl ℝ V : V ≃L[ℝ] V) : V →L[ℝ] V) x := by
    have h1 : HasFDerivAt (fun z => z - x) (ContinuousLinearMap.id ℝ V) x :=
      (hasFDerivAt_id x).sub_const x
    have h2 : HasFDerivAt F L x := (hF.differentiable (by simp) x).hasFDerivAt
    refine (h1.add (R.hasFDerivAt.comp x (h2.sub (L.hasFDerivAt.comp x h1)))).congr_fderiv ?_
    ext v
    simp
  -- the projection to the kernel of `L`
  let P : V → V := fun w => w - R (L w)
  have hP : Continuous P := by fun_prop
  have hPx : P (H x) = H x := by simp [P, hHx]
  let e := hH.toOpenPartialHomeomorph H hd one_ne_zero
  have hs : ContDiffAt ℝ 1 (fun z => e.symm (P (H z))) x := by
    have h1 : ContDiffAt ℝ 1 e.symm (P (H x)) := by
      rw [hPx]
      exact hH.to_localInverse hd one_ne_zero
    have h2 : ContDiffAt ℝ 1 (fun z => P (H z)) x := by fun_prop
    exact h1.comp x h2
  have hxe : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have hsx : e.symm (P (H x)) = x := by
    rw [hPx]
    exact e.left_inv hxe
  refine ⟨_, hs, hsx, ?_⟩
  have h1 : ∀ᶠ z in 𝓝 x, P (H z) ∈ e.target := by
    refine (hP.continuousAt.comp hH.continuousAt).eventually (e.open_target.mem_nhds ?_)
    show P (H x) ∈ e.target
    rw [hPx]
    exact e.map_source hxe
  have h2 : ∀ᶠ z in 𝓝 x, e.symm (P (H z)) ∈ U :=
    hs.continuousAt.eventually (hU.mem_nhds (show e.symm (P (H x)) ∈ U by rwa [hsx]))
  filter_upwards [h1, h2, e.open_source.mem_nhds hxe, hU.mem_nhds hxU] with z h1 h2 h3 h4
  refine ⟨(hmem _ h2).2 ?_, fun hz => ?_⟩
  · rw [← hLH]
    have : H (e.symm (P (H z))) = P (H z) := e.right_inv h1
    rw [this]
    simp [P, hLR]
  · have : P (H z) = H z := by simp [P, hLH, (hmem z h4).1 hz]
    rw [this]
    exact e.left_inv h3

/-- The vectors `φ` along the set `M` are smaller than `η` together with their first derivatives. -/
def IsSmallAlong (M : Set V) (η : ℝ) (φ : V → V) : Prop :=
  ∀ y ∈ M, ‖φ y‖ ≤ η ∧ ∃ h : V → V, DifferentiableAt ℝ h y ∧ φ =ᶠ[𝓝[M] y] h ∧ ‖fderiv ℝ h y‖ ≤ η

/-- Near a point of a submanifold small vectors along it have a small Lipschitz constant. -/
theorem exists_lipschitz_near {M : Set V} (hM : IsSubmanifold d M) {x : V} (hx : x ∈ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 x, ∀ (η : ℝ) (φ : V → V), IsSmallAlong M η φ →
      ∀ y ∈ U, ∀ z ∈ U, y ∈ M → z ∈ M → ‖φ y - φ z‖ ≤ C * η * ‖y - z‖ := by
  obtain ⟨s, hs, hsx, hsM⟩ := exists_localRetraction hM hx
  have h1 : ∀ᶠ z in 𝓝 x, ‖fderiv ℝ s z‖ ≤ ‖fderiv ℝ s x‖ + 1 := by
    have : ContinuousAt (fderiv ℝ s) x := hs.continuousAt_fderiv one_ne_zero
    exact (this.norm.eventually_lt_const (lt_add_one _)).mono fun z hz => hz.le
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1
    (hsM.and (h1.and (hs.eventually (by simp))))
  refine ⟨‖fderiv ℝ s x‖ + 1, by positivity, Metric.ball x r, Metric.ball_mem_nhds x hr,
    fun η φ hφ y hy z hz hyM hzM => ?_⟩
  have hd : ∀ z ∈ Metric.ball x r, DifferentiableAt ℝ (fun z => φ (s z)) z ∧
      ‖fderiv ℝ (fun z => φ (s z)) z‖ ≤ (‖fderiv ℝ s x‖ + 1) * η := fun z hz => by
    obtain ⟨⟨hzM, -⟩, hsz, hsd⟩ := hrs z hz
    obtain ⟨-, h, hh, hφh, hb⟩ := hφ _ hzM
    have ht : Tendsto s (𝓝 z) (𝓝[M] (s z)) := tendsto_nhdsWithin_iff.2 ⟨hsd.continuousAt,
      (Metric.isOpen_ball.eventually_mem hz).mono fun z' hz' => (hrs z' hz').1.1⟩
    have h2 : HasFDerivAt (fun z => φ (s z)) ((fderiv ℝ h (s z)).comp (fderiv ℝ s z)) z :=
      (hh.hasFDerivAt.comp z (hsd.differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
        (ht.eventually hφh)
    refine ⟨h2.differentiableAt, h2.fderiv ▸ ?_⟩
    calc _ ≤ ‖fderiv ℝ h (s z)‖ * ‖fderiv ℝ s z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ η * (‖fderiv ℝ s x‖ + 1) := by
        gcongr
        exact (norm_nonneg _).trans hb
      _ = _ := mul_comm _ _
  have h3 := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hd z hz).1)
    (fun z hz => (hd z hz).2) hz hy
  rwa [(hrs y hy).1.2 hyM, (hrs z hz).1.2 hzM] at h3

/-- **Small vectors along a compact part of a submanifold have a small Lipschitz constant.** -/
theorem exists_lipschitz {M : Set V} (hM : IsSubmanifold d M) {K : Set V} (hK : IsCompact K)
    (hKM : K ⊆ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ) (φ : V → V), IsSmallAlong M η φ →
      ∀ y ∈ K, ∀ z ∈ K, ‖φ y - φ z‖ ≤ C * η * ‖y - z‖ := by
  suffices ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ) (φ : V → V), IsSmallAlong M η φ → ∀ p ∈ K ×ˢ K, p.1 ∈ M →
      p.2 ∈ M → ‖φ p.1 - φ p.2‖ ≤ C * η * ‖p.1 - p.2‖ by
    obtain ⟨C, hC, h⟩ := this
    exact ⟨C, hC, fun η φ hφ y hy z hz => h η φ hφ (y, z) ⟨hy, hz⟩ (hKM hy) (hKM hz)⟩
  refine (hK.prod hK).induction_on (p := fun U => ∃ C : ℝ, 0 ≤ C ∧ ∀ (η : ℝ) (φ : V → V),
    IsSmallAlong M η φ → ∀ p ∈ U, p.1 ∈ M → p.2 ∈ M → ‖φ p.1 - φ p.2‖ ≤ C * η * ‖p.1 - p.2‖)
    ⟨0, le_rfl, fun _ _ _ p hp => absurd hp (notMem_empty p)⟩
    (fun U U' hU ⟨C, hC, h⟩ => ⟨C, hC, fun η φ hφ p hp => h η φ hφ p (hU hp)⟩) ?_ ?_
  · rintro U U' ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨max C C', hC.trans (le_max_left _ _), fun η φ hφ p hp h1 h2 => ?_⟩
    have hη : 0 ≤ η := (norm_nonneg _).trans (hφ _ h1).1
    rcases hp with hp | hp
    · exact (h η φ hφ p hp h1 h2).trans (by gcongr; exact le_max_left _ _)
    · exact (h' η φ hφ p hp h1 h2).trans (by gcongr; exact le_max_right _ _)
  · rintro ⟨y₀, z₀⟩ ⟨hy₀, -⟩
    by_cases h : y₀ = z₀
    · obtain rfl := h
      obtain ⟨C, hC, U, hU, hCU⟩ := exists_lipschitz_near hM (hKM hy₀)
      exact ⟨U ×ˢ U, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hU hU), C, hC,
        fun η φ hφ p hp => hCU η φ hφ p.1 hp.1 p.2 hp.2⟩
    · have hc : 0 < ‖y₀ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
      have hev : ∀ᶠ p : V × V in 𝓝 (y₀, z₀), ‖y₀ - z₀‖ / 2 < ‖p.1 - p.2‖ :=
        (by fun_prop : Continuous fun p : V × V => ‖p.1 - p.2‖).continuousAt.eventually
          (lt_mem_nhds (half_lt_self hc))
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hev, 4 / ‖y₀ - z₀‖, by positivity,
        fun η φ hφ p hp h1 h2 => ?_⟩
      have hη : 0 ≤ η := (norm_nonneg _).trans (hφ _ h1).1
      have hp' : ‖y₀ - z₀‖ / 2 < ‖p.1 - p.2‖ := hp
      calc ‖φ p.1 - φ p.2‖ ≤ η + η := (norm_sub_le _ _).trans (add_le_add (hφ _ h1).1 (hφ _ h2).1)
        _ = 4 / ‖y₀ - z₀‖ * η * (‖y₀ - z₀‖ / 2) := by field_simp; ring
        _ ≤ _ := by gcongr

section Displacement

variable {M : Set V} {χ : V → ℝ} {j : M → V}

open Classical in
/-- The displacement of the points of `M` by the map `j`, multiplied by the function `χ`. Outside
`M` it is zero. -/
noncomputable def displacement (χ : V → ℝ) (j : M → V) (y : V) : V :=
  if h : y ∈ M then χ y • (j ⟨y, h⟩ - y) else 0

omit [FiniteDimensional ℝ V] in
/-- The displacement at a point of `M`. -/
theorem displacement_of_mem {y : V} (hy : y ∈ M) :
    displacement χ j y = χ y • (j ⟨y, hy⟩ - y) := dif_pos hy

omit [FiniteDimensional ℝ V] in
/-- The displacement vanishes where the function does. -/
theorem displacement_of_eq_zero {y : V} (hy : χ y = 0) : displacement χ j y = 0 := by
  unfold displacement
  split_ifs <;> simp [hy]

omit [FiniteDimensional ℝ V] in
/-- The displacement by a map close to the inclusion is locally the restriction of a small smooth
map. -/
theorem exists_eventuallyEq_displacement (hχ : ContDiff ℝ ∞ χ) {k : ℕ} {C : ℝ}
    (hC : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i χ z‖ ≤ C) {δ : ℝ}
    (hj : IsNearInclusion M k (fun _ => δ) j) {y : V} (hy : y ∈ M) :
    ∃ h : V → V, ContDiff ℝ ∞ h ∧ displacement χ j =ᶠ[𝓝[M] y] h ∧
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i h y‖ ≤ 2 ^ k * C * δ := by
  obtain ⟨g, hg, hgj, hb⟩ := hj ⟨y, hy⟩
  refine ⟨fun z => χ z • g z, hχ.smul hg, ?_, fun i hi => ?_⟩
  · refine (eventually_nhds_subtype_iff M ⟨y, hy⟩ fun z => displacement χ j z = χ z • g z).1 ?_
    filter_upwards [hgj] with z hz
    rw [displacement_of_mem z.2, hz]
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by omega) y)
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (hb 0 (by omega)).le
    calc _ ≤ ∑ p ∈ Finset.range (i + 1), (i.choose p : ℝ) * ‖iteratedFDeriv ℝ p χ y‖ *
          ‖iteratedFDeriv ℝ (i - p) g y‖ := norm_iteratedFDeriv_smul_le hχ hg y (mod_cast le_top)
      _ ≤ ∑ p ∈ Finset.range (i + 1), (i.choose p : ℝ) * C * δ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_range.1 hp
        gcongr
        · exact hC p (by omega) y
        · exact (hb (i - p) (by omega)).le
      _ = 2 ^ i * C * δ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose i
      _ ≤ _ := by
        gcongr
        exact one_le_two

end Displacement

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- An embedding remains one when vectors with a small Lipschitz constant are added to it. -/
theorem isEmbedding_add {X : Type*} [TopologicalSpace X] {j : X → V} (hj : IsEmbedding j)
    {φ : V → V} (h : ∀ x x', ‖φ (j x) - φ (j x')‖ ≤ 1 / 2 * ‖j x - j x'‖) :
    IsEmbedding fun x => j x + φ (j x) := by
  have h1 : LipschitzWith 1 fun y : range j => φ y := by
    refine LipschitzWith.of_dist_le_mul ?_
    rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (h x x').trans (by linarith [norm_nonneg (j x - j x')])
  have h2 : AntilipschitzWith 2 fun y : range j => (y : V) + φ y := by
    refine AntilipschitzWith.of_le_mul_dist ?_
    rintro ⟨_, x, rfl⟩ ⟨_, x', rfl⟩
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h3 : ‖j x - j x'‖ ≤ ‖j x + φ (j x) - (j x' + φ (j x'))‖ + ‖φ (j x) - φ (j x')‖ := by
      calc _ = ‖(j x + φ (j x) - (j x' + φ (j x'))) - (φ (j x) - φ (j x'))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    push_cast
    linarith [h x x']
  exact (h2.isEmbedding (continuous_subtype_val.add h1.continuous)).comp hj.toHomeomorph.isEmbedding

omit [FiniteDimensional ℝ V] in
/-- The derivatives of a small displacement followed by another one. -/
theorem norm_iteratedFDeriv_add_comp_lt {g h : V → V} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    {k : ℕ} {x : V} {a η : ℝ} (ha : a ≤ 1) (hga : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ < a)
    (hhη : ∀ i ≤ k, ‖iteratedFDeriv ℝ i h (x + g x)‖ ≤ η) {i : ℕ} (hi : i ≤ k) :
    ‖iteratedFDeriv ℝ i (fun z => g z + h (z + g z)) x‖ < a + k.factorial * η * 2 ^ k := by
  have hη : 0 ≤ η := (norm_nonneg _).trans (hhη 0 (by omega))
  let f : V → V := fun z => z + g z
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hg
  have hfi : ∀ p, 1 ≤ p → p ≤ i → ‖iteratedFDeriv ℝ p f x‖ ≤ 2 ^ p := fun p hp hpi => by
    change ‖iteratedFDeriv ℝ p (id + g) x‖ ≤ 2 ^ p
    rw [iteratedFDeriv_add_apply contDiff_id.contDiffAt (hg.contDiffAt.of_le (mod_cast le_top))]
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hp
    calc _ ≤ (1 : ℝ) + 1 := (norm_add_le _ _).trans
          (add_le_add (norm_iteratedFDeriv_succ_id_le p _) ((hga _ (hpi.trans hi)).le.trans ha))
      _ ≤ 2 ^ (p + 1) := by
        rw [one_add_one_eq_two]
        exact le_self_pow₀ one_le_two (by omega)
  have hhf : ‖iteratedFDeriv ℝ i (h ∘ f) x‖ ≤ k.factorial * η * 2 ^ k := by
    refine (norm_iteratedFDeriv_comp_le hh hf (mod_cast le_top) _
      (fun p hp => hhη p (hp.trans hi)) hfi).trans ?_
    gcongr
    exact one_le_two
  change ‖iteratedFDeriv ℝ i (g + h ∘ f) x‖ < _
  rw [iteratedFDeriv_add_apply (hg.contDiffAt.of_le (mod_cast le_top))
    ((hh.comp hf).contDiffAt.of_le (mod_cast le_top))]
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hga i hi) hhf)

/-- **The submanifolds near one near `M` are near `M`.** -/
theorem exists_basicNhd_subset (M : ClosedSubmanifold (univ : Set V) d) {K : Set V}
    (hK : IsCompact K) (k : ℕ) {ε : M.1 → ℝ} (hεc : Continuous ε) (hε : ∀ x, 0 < ε x) :
    ∃ (K₁ : Set V) (ε₁ : M.1 → ℝ), IsCompact K₁ ∧ Continuous ε₁ ∧ (∀ x, 0 < ε₁ x) ∧
      ∀ P ∈ M.basicNhd K₁ k ε₁, ∃ δ : ℝ, 0 < δ ∧
        P.basicNhd K (k + 1) (fun _ => δ) ⊆ M.basicNhd K k ε := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : V)
  let χ : ContDiffBump (0 : V) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_le hχ χ.hasCompactSupport (k + 1)
  have hMc : IsClosed M.1 := closure_subset_iff_isClosed.1 (by simpa using M.2.2.1)
  obtain ⟨m, hm, hmε⟩ := (hMc.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : V) (R + 4))).exists_forall_le' hεc.continuousOn fun y _ => hε y
  refine ⟨Metric.closedBall 0 (R + 3), fun x => min 1 (ε x / 2), isCompact_closedBall _ _,
    continuous_const.min (hεc.div_const 2), fun x => lt_min one_pos (half_pos (hε _)), ?_⟩
  rintro P ⟨j, ⟨hje, -, hji⟩, hjn, hPj⟩
  have hPc : IsClosed P.1 := closure_subset_iff_isClosed.1 (by simpa using P.2.2.1)
  obtain ⟨C', hC'0, hC'⟩ := exists_lipschitz P.2.2.2
    ((isCompact_closedBall (0 : V) (R + 3)).inter_left hPc) inter_subset_left
  -- the bound for the displacements
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3, hδ4⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ 2 ^ (k + 1) * C * δ < 1 / 2 ∧
      C' * (2 ^ (k + 1) * C * δ) < 1 / 2 ∧
      k.factorial * (2 ^ (k + 1) * C * δ) * 2 ^ k < m / 2 := by
    have hlim : ∀ (f : ℝ → ℝ) (b : ℝ), Continuous f → f 0 = 0 → 0 < b → ∀ᶠ δ in 𝓝[>] 0, f δ < b :=
      fun f b hf h0 hb => nhdsWithin_le_nhds
        (hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0]))
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    exact (hpos.and
      ((hlim (fun δ => δ) 1 continuous_id rfl one_pos).and
      ((hlim (fun δ => 2 ^ (k + 1) * C * δ) (1 / 2) (by fun_prop) (by simp) (by norm_num)).and
      ((hlim (fun δ => C' * (2 ^ (k + 1) * C * δ)) (1 / 2) (by fun_prop) (by simp)
        (by norm_num)).and
      (hlim (fun δ => k.factorial * (2 ^ (k + 1) * C * δ) * 2 ^ k) (m / 2) (by fun_prop)
        (by simp) (half_pos hm)))))).exists
  refine ⟨δ, hδ, ?_⟩
  rintro Q ⟨j', ⟨-, -, -⟩, hjn', hQj⟩
  set η := 2 ^ (k + 1) * C * δ
  have hη : 0 ≤ η := by positivity
  set φ := displacement χ j'
  have hφ0 : ∀ y, R + 2 ≤ ‖y‖ → φ y = 0 := fun y hy => displacement_of_eq_zero
    (χ.zero_of_le_dist (by rwa [dist_zero_right]))
  have hmem : ∀ x, ‖j x‖ ≤ R + 3 → j x ∈ P.1 := fun x hx =>
    (hPj ▸ ⟨mem_range_self x, mem_closedBall_zero_iff.2 hx⟩ :
      j x ∈ P.1 ∩ Metric.closedBall 0 (R + 3)).1
  have hjd : ∀ x, ‖j x - x‖ < 1 := fun x => by
    obtain ⟨g, -, hgj, hb⟩ := hjn x
    rw [← hgj.self_of_nhds, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (hb 0 (by omega)).trans_le (min_le_left _ _)
  have hloc : ∀ y ∈ P.1, ∃ h : V → V, ContDiff ℝ ∞ h ∧ φ =ᶠ[𝓝[P.1] y] h ∧
      ∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i h y‖ ≤ η := fun y hy =>
    exists_eventuallyEq_displacement hχ hC hjn' hy
  have hsmall : IsSmallAlong P.1 η φ := fun y hy => by
    obtain ⟨h, hh, hφh, hb⟩ := hloc y hy
    refine ⟨?_, h, hh.differentiable (by simp) y, hφh, ?_⟩
    · rw [hφh.self_of_nhdsWithin hy, ← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
      exact hb 0 (by omega)
    · rw [← norm_iteratedFDeriv_one]
      exact hb 1 (by omega)
  have hφη : ∀ y, ‖φ y‖ ≤ η := fun y => by
    by_cases hy : y ∈ P.1
    · exact (hsmall y hy).1
    · rwa [show φ y = 0 from dif_neg hy, norm_zero]
  have hlip₀ : ∀ x x', ‖j x‖ ≤ R + 3 → ‖φ (j x) - φ (j x')‖ ≤ 1 / 2 * ‖j x - j x'‖ :=
    fun x x' h => by
      by_cases h' : ‖j x'‖ ≤ R + 3
      · refine (hC' η φ hsmall _ ⟨hmem x h, mem_closedBall_zero_iff.2 h⟩ _
          ⟨hmem x' h', mem_closedBall_zero_iff.2 h'⟩).trans ?_
        gcongr
      · rw [hφ0 (j x') (by linarith), sub_zero]
        by_cases h2 : R + 2 ≤ ‖j x‖
        · rw [hφ0 _ h2, norm_zero]
          positivity
        · have h3 := norm_sub_norm_le (j x') (j x)
          rw [norm_sub_rev] at h3
          linarith [hφη (j x)]
  have hlip : ∀ x x', ‖φ (j x) - φ (j x')‖ ≤ 1 / 2 * ‖j x - j x'‖ := fun x x' => by
    by_cases h : ‖j x‖ ≤ R + 3
    · exact hlip₀ x x' h
    by_cases h' : ‖j x'‖ ≤ R + 3
    · rw [norm_sub_rev, norm_sub_rev (j x)]
      exact hlip₀ x' x h'
    · rw [hφ0 (j x) (by linarith), hφ0 (j x') (by linarith), sub_zero, norm_zero]
      positivity
  have hx : ∀ x, ∃ h : V → V, ContDiff ℝ ∞ h ∧ (∀ᶠ z in 𝓝 x, φ (j z) = h (j z)) ∧ ∃ η' : ℝ,
      (∀ i ≤ k + 1, ‖iteratedFDeriv ℝ i h (j x)‖ ≤ η') ∧ η' ≤ 1 / 2 ∧
        k.factorial * η' * 2 ^ k ≤ ε x / 2 := fun x => by
    by_cases h : ‖j x‖ < R + 3
    · obtain ⟨h', hh, hφh, hb⟩ := hloc _ (hmem x h.le)
      have ht : Tendsto j (𝓝 x) (𝓝[P.1] (j x)) := tendsto_nhdsWithin_iff.2
        ⟨hje.continuous.continuousAt, (hje.continuous.norm.continuousAt.eventually_lt_const h).mono
          fun z hz => hmem z (le_of_lt hz)⟩
      refine ⟨h', hh, ht.eventually hφh, η, hb, hδ2.le, hδ4.le.trans ?_⟩
      have hxm : m ≤ ε x := hmε x (mem_closedBall_zero_iff.2 (by
        have h2 := norm_sub_norm_le (x : V) (j x)
        rw [norm_sub_rev] at h2
        linarith [hjd x]))
      linarith
    · refine ⟨fun _ => 0, contDiff_const, ?_, 0, fun i _ => ?_, by norm_num, ?_⟩
      · exact (hje.continuous.norm.continuousAt.eventually
          (lt_mem_nhds (show R + 2 < ‖j x‖ by linarith))).mono fun z hz => hφ0 _ (le_of_lt hz)
      · simp [iteratedFDeriv_fun_zero]
      · rw [mul_zero, zero_mul]
        exact (half_pos (hε x)).le
  refine ⟨fun x => j x + φ (j x), ⟨isEmbedding_add hje hlip, subset_univ _, fun x => ?_⟩,
    fun x => ?_, ?_⟩
  · obtain ⟨g, hg, hgj, hgi⟩ := hji x
    obtain ⟨h, hh, hφh, η', hb, hη', -⟩ := hx x
    refine ⟨fun z => g z + h (g z), hg.add (hh.comp hg), ?_, fun v hv hv0 => hgi v hv ?_⟩
    · filter_upwards [hgj, hφh] with z hz hz'
      rw [hz, hz']
    · have hd : HasFDerivAt (fun z => g z + h (g z))
          (fderiv ℝ g x + (fderiv ℝ h (g x)).comp (fderiv ℝ g x)) (x : V) :=
        (hg.differentiable (by simp) _).hasFDerivAt.add
          ((hh.differentiable (by simp) _).hasFDerivAt.comp (x : V)
            (hg.differentiable (by simp) _).hasFDerivAt)
      rw [hd.fderiv] at hv0
      have h1 : fderiv ℝ g x v = -(fderiv ℝ h (g x) (fderiv ℝ g x v)) :=
        eq_neg_of_add_eq_zero_left hv0
      have h2 : ‖fderiv ℝ h (g x)‖ ≤ 1 / 2 := by
        rw [hgj.self_of_nhds, ← norm_iteratedFDeriv_one]
        exact (hb 1 (by omega)).trans hη'
      have h3 : ‖fderiv ℝ g x v‖ ≤ 1 / 2 * ‖fderiv ℝ g x v‖ := by
        calc _ = ‖fderiv ℝ h (g x) (fderiv ℝ g x v)‖ := by conv_lhs => rw [h1, norm_neg]
          _ ≤ _ := (fderiv ℝ h (g x)).le_of_opNorm_le h2 _
      exact norm_le_zero_iff.1 (by linarith [norm_nonneg (fderiv ℝ g x v)])
  · obtain ⟨g, hg, hgj, hgb⟩ := hjn x
    obtain ⟨h, hh, hφh, η', hb, -, hη'⟩ := hx x
    refine ⟨fun z => g z + h (z + g z), hg.add (hh.comp (contDiff_id.add hg)), ?_, fun i hi => ?_⟩
    · filter_upwards [hgj, hφh] with z hz hz'
      rw [hz, add_sub_cancel, hz']
      abel
    · have hjx : (x : V) + g x = j x := by rw [hgj.self_of_nhds, add_sub_cancel]
      refine (norm_iteratedFDeriv_add_comp_lt hg hh (min_le_left _ _) hgb
        (fun i hi => by rw [hjx]; exact hb i (by omega)) hi).trans_le ?_
      linarith [min_le_right 1 (ε x / 2)]
  · have hone : ∀ y (hy : y ∈ P.1), ‖y‖ ≤ R + 1 → y + φ y = j' ⟨y, hy⟩ := fun y hy h => by
      rw [show φ y = _ from displacement_of_mem hy,
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h), one_smul, add_sub_cancel]
    ext q
    constructor
    · rintro ⟨hqQ, hqK⟩
      obtain ⟨⟨y, rfl⟩, -⟩ : q ∈ range j' ∩ K := hQj ▸ ⟨hqQ, hqK⟩
      have hy : ‖(y : V)‖ ≤ R + 1 := by
        obtain ⟨g, -, hgj, hb⟩ := hjn' y
        have h1 := hb 0 (by omega)
        rw [norm_iteratedFDeriv_zero, hgj.self_of_nhds] at h1
        have h2 := norm_sub_norm_le (y : V) (j' y)
        rw [norm_sub_rev] at h2
        linarith [mem_closedBall_zero_iff.1 (hKR hqK)]
      obtain ⟨⟨x, hx⟩, -⟩ : (y : V) ∈ range j ∩ Metric.closedBall 0 (R + 3) :=
        hPj ▸ ⟨y.2, mem_closedBall_zero_iff.2 (by linarith)⟩
      refine ⟨⟨x, ?_⟩, hqK⟩
      show j x + φ (j x) = j' y
      rw [hx]
      exact hone y y.2 hy
    · rintro ⟨⟨x, rfl⟩, hqK⟩
      have h1 : ‖j x‖ ≤ R + 1 := by
        have h2 := mem_closedBall_zero_iff.1 (hKR hqK)
        have h3 := norm_sub_le (j x + φ (j x)) (φ (j x))
        rw [add_sub_cancel_right] at h3
        linarith [hφη (j x)]
      have h2 := hone _ (hmem x (by linarith)) h1
      have h3 : j x + φ (j x) ∈ range j' ∩ K := ⟨⟨_, h2.symm⟩, hqK⟩
      rwa [← hQj] at h3

/-- **The basic neighbourhoods of a closed submanifold are neighbourhoods.** -/
theorem basicNhd_mem_nhds (M : ClosedSubmanifold (univ : Set V) d) {K : Set V} (hK : IsCompact K)
    (k : ℕ) {ε : M.1 → ℝ} (hεc : Continuous ε) (hε : ∀ x, 0 < ε x) :
    M.basicNhd K k ε ∈ @nhds (SubmanifoldSpace (univ : Set V) d) _ M := by
  refine (mem_nhds_iff (X := SubmanifoldSpace (univ : Set V) d)).2
    ⟨{N : ClosedSubmanifold (univ : Set V) d | ∃ (K' : Set V) (k' : ℕ) (ε' : N.1 → ℝ),
      IsCompact K' ∧ Continuous ε' ∧ (∀ x, 0 < ε' x) ∧ N.basicNhd K' k' ε' ⊆ M.basicNhd K k ε},
      ?_, ?_, ?_⟩
  · rintro N ⟨K', k', ε', -, -, hε', hN⟩
    exact hN (self_mem_basicNhd N K' k' hε')
  · rintro N ⟨K', k', ε', hK', hεc', hε', hN⟩
    obtain ⟨K₁, ε₁, hK₁, hεc₁, hε₁, h⟩ := exists_basicNhd_subset N hK' k' hεc' hε'
    refine ⟨K₁, k', ε₁, hK₁, subset_univ _, hεc₁, hε₁, fun P hP => ?_⟩
    obtain ⟨δ, hδ, hP'⟩ := h P hP
    exact ⟨K', k' + 1, fun _ => δ, hK', continuous_const, fun _ => hδ, hP'.trans hN⟩
  · exact ⟨K, k, ε, hK, hεc, hε, subset_rfl⟩

end Published5
