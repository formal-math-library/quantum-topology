import Canon.Lemmas.EulerStructure.Correspondence.HopfExtension
import Canon.Lemmas.Manifold.SignedZeros.Homotopy
import Canon.Lemmas.Manifold.SignedZeros.PositiveCharts

/-!
# Removing the zeros in a ball

Let a map from an oriented manifold to Euclidean space of the same dimension be a constant, not
zero, outside a compact set of interior points.  If its zeros lie in one chart, they can be removed
by a change of the map there: their number, with signs, is zero.

## Main results

* `SignedZeros.exists_forall_ne_zero_of_chart`
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace SignedZeros

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A map that is constant off a compact set has no zeros, counted with signs. -/
theorem hasZeroNumber_zero {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : X → OpenPartialHomeomorph X E}
    (hκ : IsOrientedAtlas κ) {f : X → E} (hf : Continuous f) {K : Set X} (hK : IsCompact K) {v : E}
    (hv : v ≠ 0) (h : ∀ x ∉ K, f x = v) : HasZeroNumber κ univ f 0 := by
  have h0 : HasZeroNumber κ univ (fun _ => v) 0 := by
    have h1 := hκ.hasZeroNumber_of_regular (V := univ) (f := fun _ => v) isOpen_univ
      (by simp [hv]) fun x _ hx => (hv hx).elim
    rwa [count, preimage_const_of_notMem (by simpa using hv), inter_empty, finsum_mem_empty] at h1
  have h1 := hκ.hasZeroNumber_of_homotopy (Ω := univ) (F := fun t x => (1 - t) • v + t • f x)
    (n := 0) isOpen_univ (by fun_prop) ?_ (by simpa using h0)
  · simpa using h1
  · refine (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK |>.of_isClosed_subset ?_ fun q hq =>
      ⟨hq.2.1, by_contra fun hq' => hv ?_⟩
    · simp only [mem_univ, true_and]
      exact (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · simpa [h _ hq', ← add_smul] using hq.2.2

/-- **The zeros in a ball can be removed**, if there are no others. -/
theorem exists_forall_ne_zero_of_positive [T2Space M] (hn : n ≠ 0) (het : e.target = univ)
    (he : o.IsPositiveChart e) (hei : ∀ x ∈ e.source, I.IsInteriorPoint x)
    {f : M → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) {K : Set M} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, I.IsInteriorPoint x) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hfv : ∀ x ∉ K, f x = v) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ x, f x = 0 → x ∈ e.symm '' ball 0 r) :
    ∃ f' : M → EuclideanSpace ℝ (Fin n), Continuous f' ∧ (∀ x, f' x ≠ 0) ∧
      ∀ x ∉ e.symm '' ball 0 r, f' x = f x := by
  classical
  -- oriented charts of the interior
  let U : TopologicalSpace.Opens M := ⟨I.interior M, I.isOpen_interior (n := ∞) (by simp)⟩
  choose φ hφ hφs using fun x : U => Manifold.Orientation.exists_isPositiveChart hn o x.2
  let φ' : U → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := fun x =>
    if x.1 ∈ e.source then e else φ x
  have hφ' : ∀ x : U, x.1 ∈ e.source → φ' x = e := fun x hx => if_pos hx
  let κ : U → OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin n)) := fun x =>
    (φ' x).subtypeRestr ⟨x⟩
  have hκ : IsOrientedAtlas κ := Manifold.Orientation.isOrientedAtlas_subtypeRestr (o := o)
    (fun x => by
      by_cases hx : x.1 ∈ e.source
      · rwa [hφ' x hx]
      · simpa only [φ', if_neg hx] using hφ x) fun x => by
      by_cases hx : x.1 ∈ e.source
      · rwa [hφ' x hx]
      · simpa only [φ', if_neg hx] using hφs x
  -- the number of zeros
  obtain ⟨C, ε, hC, -, hCz, hε, hcount⟩ := hasZeroNumber_zero hκ (f := fun x : U => f x)
    (K := Subtype.val ⁻¹' K) (by fun_prop)
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (fun x hx => ⟨⟨x, hKi x hx⟩, rfl⟩) |>.2 hK) hv fun x hx => hfv x hx
  -- the map in the chart
  have hes : ∀ p, e.symm p ∈ e.source := fun p => e.map_target (het ▸ mem_univ p)
  have hee : ∀ p, e (e.symm p) = p := fun p => e.right_inv (het ▸ mem_univ p)
  have hec : Continuous e.symm := continuousOn_univ.1 (het ▸ e.continuousOn_symm)
  let j : EuclideanSpace ℝ (Fin n) → U := fun p => ⟨e.symm p, hei _ (hes p)⟩
  have hj : Continuous j := hec.subtype_mk _
  have hji : Function.Injective j := fun p q h => by
    rw [← hee p, ← hee q]
    exact congrArg (fun x : U => e x) h
  obtain ⟨r', ⟨hr', hr'r⟩, hz⟩ := exists_pos_lt_subset_ball hr
    (isClosed_singleton.preimage (hf.comp hec)) (s := (f ∘ e.symm) ⁻¹' {0}) fun p hp => by
      obtain ⟨q, hq, hqp⟩ := h0 _ hp
      rwa [← hee p, ← hqp, hee]
  obtain ⟨r₂, hr₂', hr₂⟩ := exists_between hr'r
  obtain ⟨r₁, hr₁', hr₁⟩ := exists_between hr₂
  obtain ⟨r₀, hr₀', hr₀⟩ := exists_between hr₁
  -- a smooth map near it, with regular zeros
  let T := C ∪ j '' closedBall 0 r₀
  have hT : IsCompact T := hC.union ((isCompact_closedBall _ _).image hj)
  let B : Set U := Subtype.val ⁻¹' (e.source ∩ e ⁻¹' ball 0 r')
  have hB : IsOpen B := (e.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
  have hfB : ∀ x : U, f x = 0 → x ∈ interior C ∩ B := fun x hx => by
    refine ⟨hCz x trivial hx, ?_⟩
    obtain ⟨p, -, hp⟩ := h0 _ hx
    refine ⟨hp ▸ hes p, ?_⟩
    rw [mem_preimage, ← hp, hee]
    exact hz (by simpa [hp] using hx)
  obtain ⟨m, hm, hmf⟩ := exists_pos_le_norm (f := fun x : U => f x)
    (hT.diff (isOpen_interior.inter hB)) (fun x _ => by fun_prop) fun x hx h => hx.2 (hfB x h)
  obtain ⟨g, hg, hgr, hgf⟩ := hκ.exists_smooth_regular hT (f := fun x : U => f x)
    (fun x _ => by fun_prop) (lt_min hε hm)
  have hgB : ∀ x ∈ T, g x = 0 → x ∈ interior C ∩ B := fun x hx h => by
    by_contra hx'
    have h1 := (hgf x hx).trans_le (min_le_right _ _)
    rw [h, zero_sub, norm_neg] at h1
    exact h1.not_ge (hmf x ⟨hx, hx'⟩)
  have hjT : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀, j p ∈ T := fun p hp =>
    .inr ⟨p, hp, rfl⟩
  have hκj : ∀ p, κ (j p) = e.subtypeRestr ⟨j p⟩ := fun p =>
    congrArg (fun χ => OpenPartialHomeomorph.subtypeRestr χ _) (hφ' (j p) (hes p))
  have hκs : ∀ p, (κ (j p)).symm = j := fun p => funext fun q => by
    rw [hκj]
    have h := (e.subtypeRestr ⟨j p⟩).left_inv (x := j q) (by simpa using hes q)
    rwa [show e.subtypeRestr ⟨j p⟩ (j q) = q from hee q] at h
  have hκp : ∀ p, κ (j p) (j p) = p := fun p => by
    rw [hκj]
    exact hee p
  have hsign : ∀ p, jacobianSign κ g (j p) = SignType.sign (fderiv ℝ (g ∘ j) p).det := fun p => by
    rw [jacobianSign, hκs, hκp]
  have hG : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀, DifferentiableAt ℝ (g ∘ j) p :=
    fun p hp => by
      have h := hg _ (hjT p hp)
      rw [SmoothAt, hκs, hκp] at h
      exact h.differentiableAt (by simp)
  have hb₂ : closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂ ⊆ closedBall 0 r₀ :=
    closedBall_subset_closedBall (hr₁'.trans hr₀').le
  have hgj : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₀, g (j p) = 0 →
      j p ∈ interior C ∧ p ∈ ball 0 r' := fun p hp h => by
    have h1 := hgB _ (hjT p hp) h
    exact ⟨h1.1, by simpa [j, hee] using h1.2.2⟩
  have hsum : ∑ᶠ p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ ∩ (g ∘ j) ⁻¹' {0},
      (SignType.sign (fderiv ℝ (g ∘ j) p).det : ℤ) = 0 := by
    rw [← hcount g (fun x hx => hg x (.inl hx)) (fun x hx => hgr x (.inl hx)) fun x hx =>
      (hgf x (.inl hx)).trans_le (min_le_left _ _)]
    refine finsum_mem_eq_of_bijOn j ⟨fun p hp => ?_, hji.injOn, fun x hx => ?_⟩
      fun p _ => (hsign p).symm
    · exact ⟨interior_subset (hgj p (hb₂ (ball_subset_closedBall hp.1)) hp.2).1, hp.2⟩
    · have h := (hgB x (.inl hx.1) hx.2).2
      have hx' : j (e x) = x := Subtype.ext (e.left_inv h.1)
      refine ⟨e x, ⟨ball_subset_ball hr₂'.le h.2, ?_⟩, hx'⟩
      rw [mem_preimage, Function.comp_apply, hx']
      exact hx.2
  obtain ⟨G, hGc, hG0, C', hC', hC'c, hGe⟩ := EulerVect.exists_forall_ne_zero_closedBall
    (hr'.trans hr₂') (F := g ∘ j)
    (fun p hp => (hG p (hb₂ hp)).continuousAt.continuousWithinAt)
    (fun p hp h => (mem_ball.1 (hgj p (hb₂ (sphere_subset_closedBall hp)) h).2).not_ge
      (hr₂'.le.trans_eq (mem_sphere.1 hp).symm))
    (fun p hp h => ⟨hG p (hb₂ (ball_subset_closedBall hp)), fun h' =>
      hgr _ (hjT p (hb₂ (ball_subset_closedBall hp))) h (by rw [hsign, h', sign_zero]; rfl)⟩) hsum
  -- the two maps are joined between the spheres
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun p => max 0 (min 1 ((r₁ - ‖p‖) / (r₁ - r₂)))
  have hρ : Continuous ρ := by fun_prop
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p =>
    f (e.symm p) + ρ p • (G p - f (e.symm p))
  have hρI : ∀ p, ρ p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have h12 : 0 < r₁ - r₂ := sub_pos.2 hr₁'
  have hF₁ : ∀ p ∉ closedBall 0 r₁, F p = f (e.symm p) := fun p hp => by
    have h : ρ p = 0 := by
      refine max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ h12.le))
      rw [mem_closedBall_zero_iff, not_le] at hp
      linarith
    simp [F, h]
  have hGC : ∀ p, r₂ ≤ ‖p‖ → p ∉ C' := fun p hp h => (mem_ball_zero_iff.1 (hC' h)).not_ge hp
  have hGc' : ∀ p ∈ ball 0 r₀, ContinuousAt G p := fun p hp => by
    rcases lt_or_ge ‖p‖ r₂ with h | h
    · exact hGc.continuousAt (closedBall_mem_nhds_of_mem (by simpa using h))
    · refine (hG p (ball_subset_closedBall hp)).continuousAt.congr ?_
      filter_upwards [hC'c.isClosed.isOpen_compl.mem_nhds (hGC p h)] with q hq
      exact (hGe q hq).symm
  have hF : Continuous F := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p ∈ ball 0 r₀
    · have h := hGc' p hp
      fun_prop
    · refine ((hf.comp hec).continuousAt (x := p)).congr ?_
      filter_upwards [(isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
        (ε := r₁)).isOpen_compl.mem_nhds fun h => hp (closedBall_subset_ball hr₀' h)] with q hq
      exact (hF₁ q hq).symm
  have hF0 : ∀ p, F p ≠ 0 := fun p h => by
    rcases le_or_gt ‖p‖ r₂ with h2 | h2
    · have h1 : ρ p = 1 := by
        have : 1 ≤ (r₁ - ‖p‖) / (r₁ - r₂) := (one_le_div h12).2 (by linarith)
        simp [ρ, min_eq_left this]
      exact hG0 p (by simpa using h2) (by simpa [F, h1] using h)
    · have hp : p ∉ ball 0 r' := fun hp => (hr₂'.trans h2).not_gt (by simpa using hp)
      by_cases h1 : p ∈ closedBall 0 r₁
      · have hT' := hjT p (closedBall_subset_closedBall hr₀'.le h1)
        have h3 := hmf _ ⟨hT', fun h => hp (by simpa [j, hee] using h.2.2)⟩
        have h4 := (hgf _ hT').trans_le (min_le_right _ _)
        have h5 : f (e.symm p) = -(ρ p • (g (j p) - f (e.symm p))) := by
          rw [← show G p = g (j p) from hGe p (hGC p h2.le)]
          exact eq_neg_of_add_eq_zero_left h
        have h6 := congrArg norm h5
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (hρI p).1] at h6
        have h7 := mul_le_of_le_one_left (norm_nonneg (g (j p) - f (e.symm p))) (hρI p).2
        exact absurd (h3.trans (h6.le.trans h7)) h4.not_ge
      · exact hp (hz (by simpa [hF₁ p h1] using h))
  have hout : ∀ x ∉ e.symm '' closedBall 0 r₁, (if x ∈ e.source then F (e x) else f x) = f x :=
    fun x hx => by
      split_ifs with h
      · rw [hF₁ _ fun h' => hx ⟨e x, h', e.left_inv h⟩, e.left_inv h]
      · rfl
  refine ⟨fun x => if x ∈ e.source then F (e x) else f x, continuous_iff_continuousAt.2 fun x => ?_,
    fun x => ?_, fun x hx => hout x fun h => hx (image_mono (closedBall_subset_ball hr₁) h)⟩
  · by_cases hx : x ∈ e.source
    · refine (hF.continuousAt.comp (e.continuousAt hx)).congr ?_
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact (if_pos hy).symm
    · refine hf.continuousAt.congr ?_
      filter_upwards [((isCompact_closedBall _ _).image hec).isClosed.isOpen_compl.mem_nhds
        (show x ∉ e.symm '' closedBall 0 r₁ from fun ⟨p, _, hp⟩ => hx (hp ▸ hes p))] with y hy
      exact (hout y hy).symm
  · dsimp only
    split_ifs with h
    · exact hF0 _
    · intro h'
      obtain ⟨p, -, hp⟩ := h0 x h'
      exact h (hp ▸ hes p)

/-- **The zeros in a ball can be removed**, if there are no others. -/
theorem exists_forall_ne_zero_of_chart [T2Space M] (hn : n ≠ 0) (o : Manifold.Orientation I M)
    (het : e.target = univ) (he : ContMDiffOn I (𝓡 n) ∞ e e.source)
    (he' : ContMDiff (𝓡 n) I ∞ e.symm) (hei : ∀ x ∈ e.source, I.IsInteriorPoint x)
    {f : M → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) {K : Set M} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, I.IsInteriorPoint x) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (hfv : ∀ x ∉ K, f x = v) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ x, f x = 0 → x ∈ e.symm '' ball 0 r) :
    ∃ f' : M → EuclideanSpace ℝ (Fin n), Continuous f' ∧ (∀ x, f' x ≠ 0) ∧
      ∀ x ∉ e.symm '' ball 0 r, f' x = f x := by
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_isPositiveChart_transHomeomorph hn o he
    he'.contMDiffOn (by
      rw [← e.symm_image_target_eq_source, het]
      exact isPreconnected_univ.image _ he'.continuous.continuousOn)
  have h : (e.transHomeomorph R.toHomeomorph).symm '' ball 0 r = e.symm '' ball 0 r := by
    refine (image_comp e.symm R.symm (ball 0 r)).trans ?_
    simp
  rw [← h] at h0 ⊢
  exact exists_forall_ne_zero_of_positive hn (by simp [het]) hR hei hf hK hKi hv hfv hr h0

end SignedZeros
