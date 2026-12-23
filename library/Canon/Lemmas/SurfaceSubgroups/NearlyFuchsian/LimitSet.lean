/-
The group of an equivariant nearly isometric frame map and its limit set.
-/
import Canon.Hyperbolic.LimitSet
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.Growth
import Canon.Lemmas.SurfaceSubgroups.NearlyFuchsian.HighPoint

/-!
# The limit set of an almost equivariant nearly isometric frame map

Let `K` be a set of real frames, `ρ` an assignment of complex matrices to them, and `Φ` a nearly
isometric frame map with `Φ (k n) ≈ ρ k · Φ n`.  If `K` is discrete, the matrices `ρ k` form a
properly discontinuous family and only `±1` act trivially; if moreover every frame is at bounded
distance from `K`, the limit set of their group is the circle of end points.
-/

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace OnePoint
open scoped MatrixGroups Matrix.Norms.Frobenius

noncomputable section

namespace SurfaceSubgroups.NearlyFuchsian

/-- A constant cannot tend to a point at infinity. -/
theorem not_tendsto_const_idealNhds {α : Type*} {l : Filter α} [l.NeBot] (x : UpperHalfSpace)
    (w : OnePoint ℂ) : ¬Tendsto (fun _ => x) l (idealNhds w) := by
  intro h
  unfold idealNhds at h
  rw [tendsto_comap_iff] at h
  have := tendsto_nhds_unique tendsto_const_nhds h
  induction w using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ this
  | coe z =>
    rw [OnePoint.map_some] at this
    exact x.t_pos.ne' (congrArg Prod.snd (OnePoint.coe_injective this))

variable {η : ℝ} {Φ : SL(2, ℝ) → SL(2, ℂ)} (hΦ : IsNearlyFrameMap Φ η) (hη : η ≤ 1 / 1000)
  {K : Set SL(2, ℝ)} {ρ : SL(2, ℝ) → SL(2, ℂ)}
  (hρ : ∀ k ∈ K, ∀ n, SignNear ((Φ (k * n))⁻¹ * ρ k * Φ n) 1 η)

include hΦ hη hρ

omit hΦ in
theorem size_rho_rel_le {k : SL(2, ℝ)} (hk : k ∈ K) :
    size ((Φ k)⁻¹ * ρ k) ≤ 2 * size (Φ 1) := by
  have h := (hρ k hk 1).size_le
  rw [mul_one] at h
  have e : (Φ k)⁻¹ * ρ k = (Φ k)⁻¹ * ρ k * Φ 1 * (Φ 1)⁻¹ := by group
  rw [e]
  refine (size_mul_le _ _).trans ?_
  rw [size_inv]
  exact mul_le_mul_of_nonneg_right (by linarith [size_one_le (𝕜 := ℂ)]) (size_nonneg _)

omit hρ in
/-- The coordinate change to the end of a rotated ray is bounded. -/
theorem size_endFrame_le (θ : ℝ) :
    size (Φ (rotation θ) * lower (endCoord Φ (rotation θ))) ≤ 5 * size (Φ 1) := by
  have h1 : size ((Φ 1)⁻¹ * Φ (rotation θ)) ≤ 3 := by
    refine (size_rel_le hΦ hη ?_).trans ?_ <;> rw [inv_one, one_mul] <;>
      linarith [size_rotation_le θ]
  have e : Φ (rotation θ) = Φ 1 * ((Φ 1)⁻¹ * Φ (rotation θ)) := by group
  rw [e]
  refine (size_mul_le _ _).trans ((mul_le_mul ((size_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left h1 (size_nonneg _))) (size_lower_le
      ((norm_endCoord_le hΦ hη _).trans (by linarith))) (size_nonneg _)
    (mul_nonneg (size_nonneg _) (by norm_num))).trans ?_)
  linarith [size_nonneg (Φ 1)]

/-- Only finitely many of the matrices `ρ k` are bounded. -/
theorem finite_setOf_size_rho_le (hfin : ∀ B, {k ∈ K | size k ≤ B}.Finite) (B : ℝ) :
    {k ∈ K | size (ρ k) ≤ B}.Finite := by
  set c := (2 * (9 * (2 * size (Φ 1)))) ^ 2 * (5 * size (Φ 1) * B) ^ 2
  refine (hfin (32 * c)).subset fun k ⟨hk, hkB⟩ => ⟨hk, ?_⟩
  obtain ⟨θ, N, hn, hp⟩ := exists_height_ge hΦ hη k (size_rho_rel_le hη hρ hk)
  rw [smul_smul] at hp
  have h1 := size_one_le (𝕜 := ℝ)
  have hs : 0 < size (Φ 1) := lt_of_lt_of_le one_pos (one_le_size _)
  have h2 := hp.trans ((t_smul_basePoint_le _).trans (pow_le_pow_left₀ (size_nonneg _)
    ((size_mul_le _ _).trans (mul_le_mul ((size_inv _).trans_le (size_endFrame_le hΦ hη θ)) hkB
      (size_nonneg _) (by positivity))) 2))
  rw [div_le_iff₀ (by positivity)] at h2
  have h5 : (5 : ℝ) ^ N ≤ 15 ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
  refine hn.trans (mul_le_mul_of_nonneg_left (h5.trans ?_) (by norm_num))
  simp only [c]
  linarith

/-- The matrices `ρ k` move only finitely many closed balls back to themselves. -/
theorem finite_setOf_inter (hfin : ∀ B, {k ∈ K | size k ≤ B}.Finite) (c : UpperHalfSpace)
    (r : ℝ) : {k ∈ K | (moebius (ρ k) '' Metric.closedBall c r ∩
      Metric.closedBall c r).Nonempty}.Finite := by
  refine (finite_setOf_size_rho_le hΦ hη hρ hfin
    (Real.sqrt (2 * Real.cosh (2 * dist basePoint c + 2 * r)))).subset fun k hk => ⟨hk.1, ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  have := normSq_entries_le_of_inter (ρ k) c r hk.2
  simp only [Complex.normSq_eq_norm_sq] at this
  rwa [size_sq]

/-- Only `±1` can act trivially on hyperbolic space. -/
theorem eq_one_or_neg_one {k : SL(2, ℝ)} (hk : k ∈ K) (h : moebius (ρ k) = 1) :
    k = 1 ∨ k = -1 := by
  have hfix : ∀ p, moebiusAtInfinity (ρ k) p = p := fun p => by
    rcases (moebius_eq_one_iff _).1 h with e | e <;> rw [e]
    · simp [moebiusAtInfinity]
    · induction p using OnePoint.rec with
      | infty => simp [moebiusAtInfinity, smul_infty_eq_ite]
      | coe z => simp [moebiusAtInfinity, smul_some_eq_ite]
  have hm : ∀ m : SL(2, ℝ), (m⁻¹ * k * m) 1 0 = 0 := fun m => by
    rw [mul_assoc]
    refine (endPoint_eq_iff hΦ hη).1 ?_
    rw [← moebiusAtInfinity_endPoint hΦ hη m (hρ k hk), hfix]
  have h0 := hm 1
  simp at h0
  have h1 := hm (rotation (Real.pi / 2))
  obtain ⟨L, L00, L01, L10, L11⟩ : ∃ L : SL(2, ℝ),
      L 0 0 = 1 ∧ L 0 1 = 0 ∧ L 1 0 = 1 ∧ L 1 1 = 1 :=
    ⟨⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩, by simp⟩
  have h2 := hm L
  obtain ⟨r00, r01, r10, r11⟩ := rotation_apply (Real.pi / 2)
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, r00, r01, r10, r11, L00, L01, L10,
    L11] at h1 h2
  simp [h0] at h1 h2
  have hd := det_eq_one k
  have hdd : k 0 0 = k 1 1 := by linarith
  rw [h1, zero_mul, sub_zero, hdd, ← sq] at hd
  rcases sq_eq_one_iff.1 hd with e | e
  · exact Or.inl (by ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, hdd, e])
  · exact Or.inr (by ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, hdd, e])

/-- The limit set of the group of the matrices `ρ k` is the circle of end points. -/
theorem limitSet_eq (hfin : ∀ B, {k ∈ K | size k ≤ B}.Finite)
    (hcc : ∃ B, ∀ m : SL(2, ℝ), ∃ k ∈ K, size (k⁻¹ * m) ≤ B)
    (H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hH : (H : Set (UpperHalfSpace ≃ᵢ UpperHalfSpace)) = (fun k => moebius (ρ k)) '' K) :
    limitSet H = Set.range (endPoint Φ) := by
  have hHk : ∀ γ, γ ∈ H ↔ ∃ k ∈ K, moebius (ρ k) = γ := fun γ => by
    rw [← SetLike.mem_coe, hH]; rfl
  refine Set.Subset.antisymm (fun p hp => ?_) ?_
  · set f : SL(2, ℝ) → UpperHalfSpace := fun k => ρ k • basePoint
    have hne : ((idealNhds p).comap f ⊓ 𝓟 K).NeBot := by
      refine inf_principal_neBot_iff.2 fun s hs => ?_
      obtain ⟨t, ht, hts⟩ := hs
      have hp₀ : ∃ᶠ x in idealNhds p, ∃ γ ∈ H, γ (UpperHalfSpace.mk 0 1 one_pos) = x := hp
      obtain ⟨x, ⟨γ, hγ, hx⟩, hxt⟩ := (hp₀.and_eventually ht).exists
      obtain ⟨k, hk, rfl⟩ := (hHk γ).1 hγ
      refine ⟨k, hts (show f k ∈ t from ?_), hk⟩
      rw [show f k = x from hx]
      exact hxt
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le ((idealNhds p).comap f ⊓ 𝓟 K)
    have hUp : Tendsto f U (idealNhds p) := (tendsto_comap.mono_left (hU.trans inf_le_left))
    have hUK : K ∈ (U : Filter SL(2, ℝ)) :=
      (hU.trans inf_le_right) (mem_principal_self K)
    have hUinf : ∀ B, ∀ᶠ k in (U : Filter SL(2, ℝ)), B < size k := by
      intro B
      by_contra hB
      have h1 : {k | size k ≤ B} ∈ (U : Filter SL(2, ℝ)) := by
        filter_upwards [Ultrafilter.eventually_not.2 hB] with k hk using le_of_not_gt hk
      obtain ⟨k₀, -, hk₀⟩ := Ultrafilter.eq_pure_of_finite_mem (hfin B)
        (Filter.inter_mem hUK h1)
      refine not_tendsto_const_idealNhds (l := (pure k₀ : Filter SL(2, ℝ))) (f k₀) p ?_
      rw [hk₀, Ultrafilter.coe_pure] at hUp
      exact hUp.congr' (Filter.eventually_pure.2 rfl)
    choose! θ N hN hp' using fun k (hk : k ∈ K) =>
      exists_height_ge hΦ hη k (size_rho_rel_le hη hρ hk)
    set M := fun k => Φ (rotation (θ k)) * lower (endCoord Φ (rotation (θ k)))
    have hc : IsCompact {g : SL(2, ℂ) | size g ≤ 5 * size (Φ 1)} := by
      convert isCompact_setOf_normSq_entries_le ((5 * size (Φ 1)) ^ 2) using 1
      ext g
      simp only [Set.mem_ofPred_eq, Complex.normSq_eq_norm_sq, ← size_sq]
      exact (sq_le_sq₀ (size_nonneg _) (by have := size_nonneg (Φ 1); positivity)).symm
    obtain ⟨g, -, hg⟩ := hc.ultrafilter_le_nhds (U.map M)
      (le_principal_iff.2 (Ultrafilter.mem_map.2 (Eventually.of_forall fun k =>
        size_endFrame_le hΦ hη (θ k))))
    have hgt : Tendsto M U (𝓝 g) := hg
    have hht : Tendsto (fun k => g⁻¹ * M k) U (𝓝 1) := by
      have h := ((continuous_const_mul g⁻¹).tendsto g).comp hgt
      rwa [inv_mul_cancel] at h
    have hheight : Tendsto (fun k => ((M k)⁻¹ • f k).t) U atTop := by
      rw [tendsto_atTop]
      intro b
      set c := (2 * (9 * (2 * size (Φ 1)))) ^ 2
      filter_upwards [hUinf (32 * (|b| * c)), hUK] with k hk hkK
      refine le_trans ?_ (hp' k hkK)
      have hs : 0 < size (Φ 1) := lt_of_lt_of_le one_pos (one_le_size _)
      rw [le_div_iff₀ (by positivity)]
      have := hk.trans_le (hN k hkK)
      have h5 : (5 : ℝ) ^ N k ≤ 15 ^ N k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg _ : 0 ≤ c)]
    have h2 := ((tendsto_smul_idealNhds g ∞).comp (tendsto_smul_idealNhds_infty hht hheight))
    have e : p = tip g := by
      refine eq_of_tendsto_idealNhds hUp (h2.congr fun k => ?_)
      simp only [Function.comp_apply, smul_smul, f]
      group
    rw [e]
    obtain ⟨γ, hγ, hrange⟩ := exists_embedding_circle hΦ hη
    have hclosed : IsClosed (Set.range (endPoint Φ)) :=
      hrange ▸ (isCompact_range hγ.continuous).isClosed
    exact hclosed.mem_of_tendsto ((continuous_tip.tendsto g).comp hgt)
      (Eventually.of_forall fun k => ⟨rotation (θ k), rfl⟩)
  · rintro _ ⟨m, rfl⟩
    obtain ⟨θ, hθ⟩ := exists_rotation_mul_eq m
    obtain ⟨B, hB⟩ := hcc
    obtain ⟨C, hC⟩ := exists_size_rel_le hΦ hη B
    rw [endPoint_congr hΦ hη hθ]
    set r := rotation θ
    choose k hk hkB using fun N : ℕ => hB (r * stretch ^ N)
    set M := Φ r * lower (endCoord Φ r)
    have hheight : Tendsto (fun N => (M⁻¹ • (ρ (k N) • basePoint)).t) atTop atTop := by
      have hb : ∀ N, size ((Φ (r * stretch ^ N))⁻¹ * ρ (k N)) ≤ C * (2 * size (Φ 1)) := fun N => by
        have e : (Φ (r * stretch ^ N))⁻¹ * ρ (k N) =
            ((Φ (k N))⁻¹ * Φ (r * stretch ^ N))⁻¹ * ((Φ (k N))⁻¹ * ρ (k N)) := by group
        rw [e]
        refine (size_mul_le _ _).trans (mul_le_mul ?_ (size_rho_rel_le hη hρ (hk N))
          (size_nonneg _) (le_trans (size_nonneg _) (hC _ _ (hkB N))))
        rw [size_inv]
        exact hC _ _ (hkB N)
      refine tendsto_atTop_mono (fun N => height_ge hΦ hη r N (hb N)) ?_
      exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 15)).atTop_div_const
        (by
          have h1 := (one_le_size _).trans (hb 0)
          positivity)
    have h2 := (tendsto_smul_idealNhds M ∞).comp
      (tendsto_idealNhds_infty_of_t hheight)
    have h3 : Tendsto (fun N => ρ (k N) • basePoint) atTop (idealNhds (endPoint Φ r)) :=
      h2.congr fun N => by simp [smul_smul]
    exact h3.frequently (Eventually.of_forall fun N =>
      ⟨_, (hHk _).2 ⟨k N, hk N, rfl⟩, rfl⟩).frequently

end SurfaceSubgroups.NearlyFuchsian

end
