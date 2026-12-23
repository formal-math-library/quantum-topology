/-
A solvable operator plus a term that is bounded on high orders of its scale is solvable.
-/
import Canon.Lemmas.SpectralFlow.RegularScale.Regularity

/-!
# Bounded perturbations of solvable operators

Let `D` be solvable on `S` and let the points of its completion that lie in every order of the
scale be smooth.  If a symmetric map `K` is bounded on order zero and on every order from some
order `k` on, `D + K` is solvable: above a wide window of the spectrum of `D` the equation
`(D + K - μ) q = g` is a contraction both on order zero and on any given high order, so its
solution in order zero lies in that order.  No bound of `K` on intermediate orders is used.

## Main results

* `FarTopology.InstantonClosed.exists_windowInverse`: the inverse off a window.
* `FarTopology.InstantonClosed.solvableOperator_add_of_isScaleBounded`: the perturbed operator is
  solvable.
-/

open Module Filter Topology UniformSpace SpectralFlow SpectralFlow.SolvableOperator
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : End ℝ S}
  (hD : SolvableOperator D)

/-- The extension of a map bounded between two orders obeys the same bound. -/
theorem norm_scaleMap_le {a b : ℕ} {P : S →ₗ[ℝ] S} (hP : hD.IsScaleBounded a b P) {C : ℝ}
    (hC : ∀ u, ‖(hD.shiftEquiv ^ b) (P u)‖ ≤ C * ‖(hD.shiftEquiv ^ a) u‖) (x : Completion S) :
    ‖scaleMap hP x‖ ≤ C * ‖x‖ := by
  refine (hD.denseRange_embed a).induction_on x
    (isClosed_le (scaleMap hP).continuous.norm (continuous_const.mul continuous_norm)) fun u => ?_
  rw [scaleMap_embed, norm_embed, norm_embed]
  exact hC u

/-- **The inverse off a window.**  For a window of radius `N` about `μ` there is a symmetric
inverse of `D - μ` on the orthogonal complement of its spectral subspace, of norm at most `N⁻¹`
in every order of the scale. -/
theorem exists_windowInverse (μ : ℝ) {N : ℝ} (hN : 0 < N) :
    ∃ (W : Submodule ℝ S) (R : End ℝ S), FiniteDimensional ℝ W ∧ (∀ w ∈ W, D w ∈ W) ∧
      (∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) ∧ (∀ u, R u ∈ Wᗮ) ∧
      (∀ u, D (R u) - μ • R u - u ∈ W) ∧
      ∀ n u, ‖(hD.shiftEquiv ^ n) (R u)‖ ≤ N⁻¹ * ‖(hD.shiftEquiv ^ n) u‖ := by
  set W := spectralSubspace (D.toPMap ⊤) (Set.Icc (μ - N) (μ + N)) with hW
  have hfin : FiniteDimensional ℝ W :=
    hD.toRegularOperator.finiteDimensional_spectralSubspace (μ - N) (μ + N)
  obtain ⟨m, hm, hm0, hb⟩ := hD.toRegularOperator.exists_lt_norm_sub_of_orthogonal μ N
  have hmpos : 0 < m := hN.trans hm
  have hker : ∀ z, D z = μ • z → z ∈ W := fun z hz =>
    eigenspace_le_spectralSubspace _
      (show μ ∈ Set.Icc (μ - N) (μ + N) from ⟨by linarith, by linarith⟩)
      (mem_eigenspace_toPMap_iff.mpr hz)
  set A : End ℝ S := D - μ • LinearMap.id with hA
  have hAv : ∀ v, A v = D v - μ • v := fun v => by simp [hA]
  have hAW : ∀ v ∈ W, A v ∈ W := fun v hv => by
    rw [hAv]
    exact sub_mem (apply_mem_spectralSubspace hv) (Submodule.smul_mem _ _ hv)
  have hsym : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫ := fun u v => by
    simp only [hAv, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hD.isSymmetric u v]
  have hperp : ∀ u ∈ Wᗮ, A u ∈ Wᗮ := fun u hu =>
    (Submodule.mem_orthogonal' _ _).mpr fun z hz => by
      rw [hsym]
      exact Submodule.inner_left_of_mem_orthogonal (hAW z hz) hu
  have hbij : Function.Bijective (A.restrict hperp) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun u hu => Subtype.ext ?_, fun f => ?_⟩
    · have h0 : A u.1 = 0 := congrArg Subtype.val hu
      have h := hb _ u.2
      rw [← hAv, h0, norm_zero] at h
      exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hmpos)
    · obtain ⟨u, hu, -⟩ := hD.exists_apply_sub_eq μ (f := f.1) fun z hz =>
        Submodule.inner_left_of_mem_orthogonal (hker z hz) f.2
      obtain ⟨p, hp, q, hq, rfl⟩ := W.exists_add_mem_mem_orthogonal u
      refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
      show A q = f.1
      rw [← hAv, map_add] at hu
      have hmem : A p ∈ Wᗮ := by
        rw [show A p = f.1 - A q by rw [← hu, add_sub_cancel_right]]
        exact Submodule.sub_mem _ f.2 (hperp q hq)
      have h0 : A p = 0 := inner_self_eq_zero.mp
        (Submodule.inner_right_of_mem_orthogonal (hAW p hp) hmem)
      rwa [h0, zero_add] at hu
  set e := LinearEquiv.ofBijective _ hbij
  set R : End ℝ S :=
    Wᗮ.subtype ∘ₗ e.symm.toLinearMap ∘ₗ Wᗮ.orthogonalProjectionOnto.toLinearMap
  have hRmem : ∀ u, R u ∈ Wᗮ := fun u => (e.symm (Wᗮ.orthogonalProjectionOnto u)).2
  have hval : ∀ u, A (R u) = (Wᗮ.orthogonalProjectionOnto u : S) := fun u =>
    congrArg Subtype.val (e.apply_symm_apply (Wᗮ.orthogonalProjectionOnto u))
  have hdiff : ∀ u, A (R u) - u ∈ W := fun u => by
    rw [hval]
    have hp := W.starProjection_add_starProjection_orthogonal u
    rw [show (Wᗮ.orthogonalProjectionOnto u : S) - u = -(W.orthogonalProjectionOnto u : S) from by
      rw [sub_eq_iff_eq_add, neg_add_eq_sub]; exact eq_sub_of_add_eq' hp]
    exact W.neg_mem (W.orthogonalProjectionOnto u).2
  have hRsym : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫ := fun u v => by
    have e1 : ⟪R u, A (R v) - v⟫ = 0 := Submodule.inner_left_of_mem_orthogonal (hdiff v) (hRmem u)
    have e2 : ⟪A (R u) - u, R v⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (hdiff u) (hRmem v)
    rw [inner_sub_right, sub_eq_zero] at e1
    rw [inner_sub_left, sub_eq_zero] at e2
    rw [← e1, ← e2, hsym]
  have hS : ∀ u, ‖R u‖ ≤ N⁻¹ * ‖u‖ := fun u => by
    have h := hb _ (hRmem u)
    rw [← hAv, hval] at h
    have h2 : m * ‖R u‖ ≤ ‖u‖ := h.trans
      ((Wᗮ.orthogonalProjectionOnto.le_of_opNorm_le Wᗮ.orthogonalProjectionOnto_norm_le u).trans_eq
        (one_mul _))
    rw [← div_eq_inv_mul, le_div_iff₀ hN, mul_comm]
    exact (mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)).trans h2
  have hcomm : ∀ u, hD.shiftEquiv (R u) = R (hD.shiftEquiv u) := by
    intro u
    have hshiftW : ∀ z ∈ W, hD.shiftEquiv z ∈ W := fun z hz => by
      rw [shiftEquiv_apply]
      exact sub_mem (apply_mem_spectralSubspace hz) (Submodule.smul_mem _ _ hz)
    have hshiftP : ∀ z ∈ Wᗮ, hD.shiftEquiv z ∈ Wᗮ := fun z hz =>
      (Submodule.mem_orthogonal' _ _).mpr fun w hw => by
        rw [inner_shiftEquiv]
        exact Submodule.inner_left_of_mem_orthogonal (hshiftW w hw) hz
    have hAs : ∀ z, A (hD.shiftEquiv z) = hD.shiftEquiv (A z) := fun z => by
      simp only [hAv, map_sub, map_smul, apply_shiftEquiv]
    set d := hD.shiftEquiv (R u) - R (hD.shiftEquiv u) with hd
    have hd1 : d ∈ Wᗮ := Submodule.sub_mem _ (hshiftP _ (hRmem u)) (hRmem _)
    have hd2 : A d ∈ W := by
      rw [hd, map_sub, hAs, show hD.shiftEquiv (A (R u)) - A (R (hD.shiftEquiv u)) =
        hD.shiftEquiv (A (R u) - u) - (A (R (hD.shiftEquiv u)) - hD.shiftEquiv u) by
          rw [map_sub]; abel]
      exact sub_mem (hshiftW _ (hdiff u)) (hdiff _)
    have h0 : A d = 0 := inner_self_eq_zero.mp
      (Submodule.inner_right_of_mem_orthogonal hd2 (hperp d hd1))
    have h := hb d hd1
    rw [← hAv, h0, norm_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hmpos))
  refine ⟨W, R, hfin, fun w hw => apply_mem_spectralSubspace hw, hRsym, hRmem, fun u => hAv (R u) ▸ hdiff u, fun n => ?_⟩
  have hpow : ∀ u, (hD.shiftEquiv ^ n) (R u) = R ((hD.shiftEquiv ^ n) u) := by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro u
      rw [pow_succ, LinearEquiv.mul_apply, LinearEquiv.mul_apply, hcomm, ih]
  intro u
  rw [hpow]
  exact hS _

/-- Weak solutions in order zero of the perturbed equation lie in every high order. -/
theorem mem_range_inclusion_pow_of_weak {K : End ℝ S} (hK : ∀ u v, ⟪K u, v⟫ = ⟪u, K v⟫)
    (hK0 : hD.IsScaleBounded 0 0 K) {n : ℕ} (hKn : hD.IsScaleBounded n n K) (μ : ℝ) (f : S)
    {h : Completion S}
    (hweak : ∀ v : S, ⟪h, ((D v + K v - μ • v : S) : Completion S)⟫ = ⟪f, v⟫) :
    h ∈ (hD.inclusion ^ n).range := by
  obtain ⟨C₀, hC₀⟩ := id hK0
  obtain ⟨C, hC⟩ := id hKn
  set N := |C₀| + |C| + 1 with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨W, R, hW, hDW, hRsym, hRperp, hRdiff, hRb⟩ := exists_windowInverse hD μ hN0
  have hR : ∀ k, hD.IsScaleBounded k k R := fun k => ⟨N⁻¹, hRb k⟩
  set ι : Completion S →L[ℝ] Completion S := hD.inclusion ^ n
  have hι : ∀ u, ι (hD.embed n u) = hD.embed 0 u := fun u => by
    simpa only [zero_add] using hD.inclusion_pow_embed 0 n u
  set R₀ := scaleMap (hR 0)
  set Rn := scaleMap (hR n)
  set K₀ := scaleMap hK0
  set Kn := scaleMap hKn
  have hcR : ∀ x, ι (Rn x) = R₀ (ι x) := fun x => by
    refine DFunLike.congr_fun (f := ι.comp Rn) (g := R₀.comp ι)
      (ext_embed (hT := hD) (m := n) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, Rn, R₀, scaleMap_embed, hι]
  have hcK : ∀ x, ι (Kn x) = K₀ (ι x) := fun x => by
    refine DFunLike.congr_fun (f := ι.comp Kn) (g := K₀.comp ι)
      (ext_embed (hT := hD) (m := n) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, Kn, K₀, scaleMap_embed, hι]
  -- the finite-dimensional part of the solution
  have hWc : IsClosed ((W.map (hD.embed 0) : Submodule ℝ (Completion S)) : Set (Completion S)) :=
    Submodule.closed_of_finiteDimensional _
  obtain ⟨_, ⟨w, hw, rfl⟩, q, hq, hsum⟩ :=
    (W.map (hD.embed 0)).exists_add_mem_mem_orthogonal h
  set g := f - K w with hg
  -- the other part is the fixed point
  have hfix : q = R₀ (hD.embed 0 g) - R₀ (K₀ q) := by
    refine sub_eq_zero.mp ((hD.denseRange_embed 0).eq_zero_of_inner_left ℝ fun v => ?_)
    have hc0 : ∀ u, hD.embed 0 u = (u : Completion S) := fun u => hD.embed_zero u
    have hqW : ∀ z ∈ W, ⟪q, (z : Completion S)⟫ = 0 := fun z hz =>
      Submodule.inner_left_of_mem_orthogonal (Submodule.mem_map.mpr ⟨z, hz, hc0 z⟩) hq
    have hsR : ∀ x, ⟪R₀ x, (v : Completion S)⟫ = ⟪x, (R v : Completion S)⟫ := fun x => by
      refine (hD.denseRange_embed 0).induction_on x (isClosed_eq
        (R₀.continuous.inner continuous_const) (continuous_id.inner continuous_const)) fun u => ?_
      rw [scaleMap_embed, hc0, hc0, Completion.inner_coe, Completion.inner_coe, hRsym]
    have hsK : ∀ x, ⟪K₀ x, (R v : Completion S)⟫ = ⟪x, (K (R v) : Completion S)⟫ := fun x => by
      refine (hD.denseRange_embed 0).induction_on x (isClosed_eq
        (K₀.continuous.inner continuous_const) (continuous_id.inner continuous_const)) fun u => ?_
      rw [scaleMap_embed, hc0, hc0, Completion.inner_coe, Completion.inner_coe, hK]
    have hw1 := hweak (R v)
    have hsplit : ((D (R v) + K (R v) - μ • R v : S) : Completion S) =
        ((D (R v) - μ • R v - v : S) : Completion S) + (v : Completion S) +
          (K (R v) : Completion S) := by
      rw [← Completion.coe_add, ← Completion.coe_add]
      congr 1
      abel
    rw [hsplit, inner_add_right, inner_add_right, hsum, inner_add_left, inner_add_left,
      inner_add_left, hqW _ (hRdiff v), hc0 w] at hw1
    have e1 : ⟪(w : Completion S), ((D (R v) - μ • R v - v : S) : Completion S)⟫ +
        ⟪(w : Completion S), (v : Completion S)⟫ = 0 := by
      rw [← inner_add_right, ← Completion.coe_add, Completion.inner_coe, sub_add_cancel]
      have hAw : D w - μ • w ∈ W := sub_mem (hDW w hw) (W.smul_mem μ hw)
      rw [inner_sub_right, real_inner_smul_right, ← hD.isSymmetric w (R v), ← real_inner_smul_left,
        ← inner_sub_left]
      exact Submodule.inner_right_of_mem_orthogonal hAw (hRperp v)
    rw [inner_sub_left, inner_sub_left, hc0 v, hsR, hsR, hsK, hc0 g, Completion.inner_coe]
    simp only [Completion.inner_coe] at hw1 e1
    rw [hg, inner_sub_left, hK]
    linarith
  -- the fixed point in order `n`
  have hnR : ∀ x, ‖Rn x‖ ≤ N⁻¹ * ‖x‖ := norm_scaleMap_le hD (hR n) (hRb n)
  have hnR0 : ∀ x, ‖R₀ x‖ ≤ N⁻¹ * ‖x‖ := norm_scaleMap_le hD (hR 0) (hRb 0)
  have hnK : ∀ x, ‖Kn x‖ ≤ |C| * ‖x‖ := norm_scaleMap_le hD hKn fun u =>
    (hC u).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  have hnK0 : ∀ x, ‖K₀ x‖ ≤ |C₀| * ‖x‖ := norm_scaleMap_le hD hK0 fun u =>
    (hC₀ u).trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (norm_nonneg _))
  have hlt : ‖-(Rn.comp Kn)‖ < 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (M := N⁻¹ * |C|) (by positivity)
      fun x => ?_).trans_lt ?_
    · rw [neg_apply, norm_neg, ContinuousLinearMap.comp_apply, mul_assoc]
      exact (hnR _).trans (mul_le_mul_of_nonneg_left (hnK x) (inv_nonneg.mpr hN0.le))
    · rw [← div_eq_inv_mul, div_lt_one hN0]
      linarith [abs_nonneg C₀]
  set U := Units.oneSub (R := Completion S →L[ℝ] Completion S) (-(Rn.comp Kn)) hlt
  set y := (↑U⁻¹ : Completion S →L[ℝ] Completion S) (Rn (hD.embed n g)) with hy
  have hyfix : y + Rn (Kn y) = Rn (hD.embed n g) := by
    have h1 : (U : Completion S →L[ℝ] Completion S) y = Rn (hD.embed n g) := by
      rw [hy, ← mul_apply_eq_comp, Units.mul_inv]
      rfl
    simpa [U] using h1
  have hz : ι y + R₀ (K₀ (ι y)) = R₀ (hD.embed 0 g) := by
    rw [← hcK, ← hcR, ← map_add, hyfix, hcR, hι]
  have hd : ι y - q + R₀ (K₀ (ι y - q)) = 0 := by
    rw [map_sub, map_sub, sub_add_sub_comm, hz, sub_eq_zero]
    exact sub_eq_iff_eq_add.mp hfix.symm
  have hzero : ι y - q = 0 := by
    rw [← norm_le_zero_iff]
    have h1 : ‖ι y - q‖ ≤ N⁻¹ * |C₀| * ‖ι y - q‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hd, norm_neg]
      rw [mul_assoc]
      exact (hnR0 _).trans (mul_le_mul_of_nonneg_left (hnK0 _) (inv_nonneg.mpr hN0.le))
    have h2 : N⁻¹ * |C₀| < 1 := by
      rw [← div_eq_inv_mul, div_lt_one hN0]
      linarith [abs_nonneg C]
    nlinarith [norm_nonneg (ι y - q)]
  refine ⟨hD.embed n w + y, ?_⟩
  show ι (hD.embed n w + y) = h
  rw [map_add, hι, sub_eq_zero.mp hzero, hsum]

/-- **A solvable operator plus a term bounded on order zero and on high orders is solvable.** -/
theorem solvableOperator_add_of_isScaleBounded {K : End ℝ S} (hK : ∀ u v, ⟪K u, v⟫ = ⟪u, K v⟫)
    (hK0 : hD.IsScaleBounded 0 0 K) {k : ℕ} (hKk : ∀ n, k ≤ n → hD.IsScaleBounded n n K)
    (hsmooth : ∀ x : Completion S, (∀ n, x ∈ (hD.inclusion ^ n).range) →
      ∃ p : S, (p : Completion S) = x) :
    SolvableOperator (D + K) := by
  have hsrc : ∀ (μ : ℝ) (f : S) (u : ℕ → S), CauchySeq u →
      (∀ v, Tendsto (fun n => ⟪u n, (D + K) v - μ • v⟫) atTop (𝓝 ⟪f, v⟫)) →
        ∃ a, Tendsto u atTop (𝓝 a) := by
    intro μ f u hu hv
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
      ((Completion.uniformContinuous_coe S).comp_cauchySeq hu)
    obtain ⟨p, hp⟩ := hsmooth x fun n => by
      obtain ⟨z, hz⟩ := mem_range_inclusion_pow_of_weak hD hK hK0
        (hKk (n + k) (Nat.le_add_left k n)) μ f (h := x) fun v => by
          refine tendsto_nhds_unique (hx.inner (𝕜 := ℝ) tendsto_const_nhds) ((hv v).congr fun i => ?_)
          simp [Completion.inner_coe]
      exact ⟨(hD.inclusion ^ k) z, by rw [← hz, pow_add]; rfl⟩
    refine ⟨p, ?_⟩
    rw [← hp] at hx
    exact (Completion.isUniformInducing_coe S).isInducing.tendsto_nhds_iff.mpr hx
  refine
    { isSymmetric := fun a b => by
        simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hK, hD.isSymmetric a b]
      exists_cauchySeq_subseq := fun C u hu hTu => ?_
      exists_tendsto := fun μ u hu h => hsrc μ 0 u hu (by simpa using h)
      exists_tendsto_source := hsrc }
  obtain ⟨C₀, hC₀⟩ := hK0
  refine hD.exists_cauchySeq_subseq (max C (C + |C₀| * |C|)) u
    (fun n => (hu n).trans (le_max_left _ _)) fun n => le_trans ?_ (le_max_right _ _)
  have h1 : D (u n) = (D + K) (u n) - K (u n) := by simp
  rw [h1]
  refine (norm_sub_le _ _).trans (add_le_add (hTu n) ?_)
  have h2 : ‖K (u n)‖ ≤ C₀ * ‖u n‖ := by simpa using hC₀ (u n)
  exact h2.trans (mul_le_mul (le_abs_self _) ((hu n).trans (le_abs_self C)) (norm_nonneg _)
    (abs_nonneg _))

end FarTopology.InstantonClosed
