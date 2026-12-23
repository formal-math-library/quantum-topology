/-
The cells where a coordinate of a simplicial complex is the largest, after a small change.
-/
import Canon.Lemmas.Brouwer.Simplex
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The cells of the largest coordinates

The points of a simplicial complex at which the barycentric coordinate of a vertex is the largest
form the closed dual cell of the vertex.  The barycentric coordinates may be changed a little, for
instance to make them smooth on a manifold: if the new functions still grow towards their vertices,
a homeomorphism that keeps every simplex carries the cells of the new functions to the dual cells.

The homeomorphism is given by a formula.  At the vertices whose coordinates are not small its ratios
of coordinates are those of the exponentials of the new functions, and the small coordinates are
made still smaller.

## Main definitions

* `AbstractSimplicialComplex.cellPoint`: the formula.

## Main results

* `AbstractSimplicialComplex.exists_forall_homeomorph_cellPoint`: it gives homeomorphisms.
* `AbstractSimplicialComplex.forall_cellPoint_le_iff`: they carry the cells to the dual cells.
-/

open Set Filter Topology

/-- A continuous function that is larger soon after every point increases. -/
theorem lt_of_forall_eventually_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Ico a b, ∀ᶠ u in 𝓝[>] t, f t < f u) : f a < f b := by
  obtain ⟨c, hc, hac⟩ := ((h a ⟨le_rfl, hab⟩).and (Ioo_mem_nhdsGT hab)).exists
  refine hc.trans_le (IsClosed.Icc_subset_of_forall_exists_gt (a := c) (b := b)
    (s := {t | f c ≤ f t}) ?_ (le_refl (f c)) (fun t ht u hu => ?_) ⟨hac.2.le, le_rfl⟩)
  · rw [inter_comm]
    exact (hf.mono (Icc_subset_Icc_left hac.1.le)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Ici
  · obtain ⟨z, hz, hz'⟩ := ((h t ⟨hac.1.le.trans ht.2.1, ht.2.2⟩).and
      (Ioc_mem_nhdsGT (mem_Ioi.1 hu))).exists
    exact ⟨z, ht.1.trans hz.le, hz'⟩

namespace AbstractSimplicialComplex

variable {ι : Type*} [Fintype ι]

/-- A quadratic form that is positive in the directions of `P` is positive in all directions if a
large multiple of the squares of the other coordinates is added. -/
theorem exists_eventually_forall_pos [DecidableEq ι] {L₀ : (ι → ℝ) →L[ℝ] ι → ℝ} {P : Finset ι}
    (h : ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 → (∀ v ∉ P, c v = 0) → 0 < ∑ v, c v * L₀ c v) :
    ∃ k₀ : ℝ, ∀ᶠ L in 𝓝 L₀, ∀ k, k₀ ≤ k → ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 →
      0 < ∑ v ∈ P, c v * L c v + k * ∑ v ∈ Pᶜ, c v ^ 2 := by
  let S : Set (ι → ℝ) := {c | ∑ v, c v = 0} ∩ Metric.sphere 0 1
  have hS : IsCompact S :=
    (isCompact_sphere _ _).inter_left (isClosed_eq (by fun_prop) (by fun_prop))
  let U (k : ℕ) : Set (ι → ℝ) := {c | 0 < ∑ v ∈ P, c v * L₀ c v + k * ∑ v ∈ Pᶜ, c v ^ 2}
  have hmem {k : ℕ} {c : ι → ℝ} :
      c ∈ U k ↔ 0 < ∑ v ∈ P, c v * L₀ c v + k * ∑ v ∈ Pᶜ, c v ^ 2 := Iff.rfl
  have hr (c : ι → ℝ) : 0 ≤ ∑ v ∈ Pᶜ, c v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hU : S ⊆ ⋃ k, U k := fun c hc => by
    rcases (hr c).eq_or_lt' with h0 | h0
    · have hc0 : ∀ v ∉ P, c v = 0 := fun v hv => by
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun v _ => sq_nonneg (c v)).1 h0 v
          (Finset.mem_compl.2 hv)
      have h1 := h c (fun h => by simp [h] at hc; exact absurd hc.2 (by simp)) hc.1 hc0
      refine mem_iUnion.2 ⟨0, hmem.2 ?_⟩
      rwa [h0, mul_zero, add_zero, Finset.sum_subset (Finset.subset_univ P)
        (fun v _ hv => by rw [hc0 v hv, zero_mul])]
    · obtain ⟨k, hk⟩ := exists_nat_gt (-(∑ v ∈ P, c v * L₀ c v) / ∑ v ∈ Pᶜ, c v ^ 2)
      rw [div_lt_iff₀ h0] at hk
      exact mem_iUnion.2 ⟨k, hmem.2 (by linarith)⟩
  have hdir : Directed (· ⊆ ·) U := directed_of_isDirected_le fun k k' hk c hc => by
    have h3 : (k : ℝ) ≤ k' := Nat.cast_le.2 hk
    exact hmem.2 (by nlinarith [hr c, hmem.1 hc])
  obtain ⟨k₀, hk₀⟩ := hS.elim_directed_cover U
    (fun k => isOpen_lt continuous_const (by fun_prop)) hU hdir
  have := hS.eventually_forall_of_forall_eventually (x₀ := L₀)
    (P := fun L c => 0 < ∑ v ∈ P, c v * L c v + k₀ * ∑ v ∈ Pᶜ, c v ^ 2) fun c hc =>
      (isOpen_lt (f := fun _ => (0 : ℝ)) (g := fun p : ((ι → ℝ) →L[ℝ] ι → ℝ) × (ι → ℝ) =>
        ∑ v ∈ P, p.2 v * p.1 p.2 v + k₀ * ∑ v ∈ Pᶜ, p.2 v ^ 2) continuous_const
        (by fun_prop)).mem_nhds (x := (L₀, c)) (hk₀ hc)
  refine ⟨k₀, ?_⟩
  filter_upwards [this] with L hL k hk c hc hc'
  have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 := hL (‖c‖⁻¹ • c) ⟨by simp [← Finset.mul_sum, hc'], by simp [norm_smul, hn.ne']⟩
  have h3 : ∑ v ∈ P, (‖c‖⁻¹ • c) v * L (‖c‖⁻¹ • c) v + k₀ * ∑ v ∈ Pᶜ, (‖c‖⁻¹ • c) v ^ 2 =
      ‖c‖⁻¹ ^ 2 * (∑ v ∈ P, c v * L c v + k₀ * ∑ v ∈ Pᶜ, c v ^ 2) := by
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun v _ => by ring
  rw [h3] at h1
  have h4 := pos_of_mul_pos_right h1 (by positivity)
  nlinarith [hr c]

/-- The same for the derivatives of a function on a closed simplex, with one number for all
points. -/
theorem exists_hasFDerivWithinAt_forall_pos [DecidableEq ι] {s : Finset ι} {G : (ι → ℝ) → ι → ℝ}
    (hG : ContDiffOn ℝ 1 G (closedFace s)) {e θ : ℝ} (hθ : e < θ)
    (hpos : ∀ x ∈ closedFace s, ∀ L : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivWithinAt G L (closedFace s) x →
      ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 → (∀ v, c v ≠ 0 → e < x v) → 0 < ∑ v, c v * L c v) :
    ∃ k₀ : ℝ, ∀ k, k₀ ≤ k → ∀ x ∈ closedFace s, ∃ L : (ι → ℝ) →L[ℝ] ι → ℝ,
      HasFDerivWithinAt G L (closedFace s) x ∧ ∀ P : Finset ι, (∀ v ∈ P, θ ≤ x v) →
        ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 →
          0 < ∑ v ∈ P, c v * L c v + k * ∑ v ∈ Pᶜ, c v ^ 2 := by
  have key : ∃ k₀ : ℝ, ∀ x ∈ closedFace s, x ∈ closedFace s → ∃ L : (ι → ℝ) →L[ℝ] ι → ℝ,
      HasFDerivWithinAt G L (closedFace s) x ∧ ∀ P : Finset ι, (∀ v ∈ P, θ ≤ x v) →
        ∀ k, k₀ ≤ k → ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 →
          0 < ∑ v ∈ P, c v * L c v + k * ∑ v ∈ Pᶜ, c v ^ 2 := by
    refine (isCompact_closedFace s).induction_on (p := fun t => ∃ k₀ : ℝ, ∀ x ∈ t,
      x ∈ closedFace s → ∃ L : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivWithinAt G L (closedFace s) x ∧
        ∀ P : Finset ι, (∀ v ∈ P, θ ≤ x v) → ∀ k, k₀ ≤ k → ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 →
          0 < ∑ v ∈ P, c v * L c v + k * ∑ v ∈ Pᶜ, c v ^ 2) ⟨0, by simp⟩
      (fun t t' htt' ⟨k₀, h⟩ => ⟨k₀, fun x hx => h x (htt' hx)⟩)
      (fun t t' ⟨k₀, h⟩ ⟨k₁, h'⟩ => ⟨max k₀ k₁, fun x hx hxs => hx.elim
        (fun hx => (h x hx hxs).imp fun L hL => ⟨hL.1, fun P hP k hk =>
          hL.2 P hP k ((le_max_left _ _).trans hk)⟩)
        fun hx => (h' x hx hxs).imp fun L hL => ⟨hL.1, fun P hP k hk =>
          hL.2 P hP k ((le_max_right _ _).trans hk)⟩⟩) fun x hx => ?_
    obtain ⟨u, hu, -, -, D, hD, hDc⟩ := (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0)
      (by simp)).1 (by simpa using hG x hx)
    rw [insert_eq_of_mem hx] at hu
    have hDc' : Tendsto D (𝓝[closedFace s] x) (𝓝 (D x)) := hDc.continuousWithinAt
    have h (P : Finset ι) : ∃ k₀ : ℝ, ∀ᶠ y in 𝓝[closedFace s] x, (∀ v ∈ P, θ ≤ y v) → ∀ k, k₀ ≤ k →
        ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 →
          0 < ∑ v ∈ P, c v * D y c v + k * ∑ v ∈ Pᶜ, c v ^ 2 := by
      by_cases hP : ∀ v ∈ P, e < x v
      · obtain ⟨k₀, hk₀⟩ := exists_eventually_forall_pos (L₀ := D x) (P := P) fun c hc hc' hc0 =>
          hpos x hx _ (hD x (mem_of_mem_nhdsWithin hx hu)) c hc hc' fun v hv =>
            hP v (not_imp_comm.1 (hc0 v) hv)
        exact ⟨k₀, (hDc'.eventually hk₀).mono fun y hy _ => hy⟩
      · push Not at hP
        obtain ⟨v, hv, hxv⟩ := hP
        have : ∀ᶠ y in 𝓝[closedFace s] x, y v < θ :=
          ((continuous_apply v).continuousWithinAt (x := x)).eventually_lt_const (hxv.trans_lt hθ)
        exact ⟨0, this.mono fun y hy h => absurd (h v hv) (not_le.2 hy)⟩
    choose k₀ hk₀ using h
    obtain ⟨K, hK⟩ := (finite_range k₀).bddAbove
    refine ⟨_, inter_mem hu (eventually_all.2 hk₀), K, fun y hy hys => ⟨D y, hD y hy.1,
      fun P hP k hk => hy.2 P hP k ((hK (mem_range_self P)).trans hk)⟩⟩
  exact key.imp fun k₀ h k hk x hx => (h x hx hx).imp fun L hL => ⟨hL.1, fun P hP => hL.2 P hP k hk⟩

/-- On the inside of a simplex the logarithms of the weights are strictly monotone. -/
theorem sum_mul_min_lt [DecidableEq ι] {s : Finset ι} {G : (ι → ℝ) → ι → ℝ} {k θ ρ : ℝ}
    (hG : ∀ x ∈ closedFace s, ∃ L : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivWithinAt G L (closedFace s) x ∧
      ∀ P : Finset ι, (∀ v ∈ P, θ ≤ x v) → ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 →
        0 < ∑ v ∈ P, c v * L c v + k * ∑ v ∈ Pᶜ, c v ^ 2) (hk : 0 < k) (hρ : 0 < ρ)
    (hθ : ∀ x ∈ closedFace s, ∀ v, 0 < x v → G x v ≤ k * Real.log (x v / ρ) → θ ≤ x v)
    {x y : ι → ℝ} (hx : x ∈ closedFace s) (hy : y ∈ closedFace s) (hxs : ∀ v ∈ s, 0 < x v)
    (hys : ∀ v ∈ s, 0 < y v) (hxy : x ≠ y) :
    ∑ v ∈ s, (y v - x v) * min (G x v) (k * Real.log (x v / ρ)) <
      ∑ v ∈ s, (y v - x v) * min (G y v) (k * Real.log (y v / ρ)) := by
  let c := y - x
  let p (t : ℝ) : ι → ℝ := x + t • c
  have hp {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ closedFace s := by
    have := convex_closedFace s hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    convert this using 1
    simp only [p, c]
    module
  have hps {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v : ι} (hv : v ∈ s) : 0 < p t v := by
    have h : p t v = (1 - t) * x v + t * y v := by simp [p, c]; ring
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa [h] using hxs v hv
    · rw [h]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (hxs v hv).le)
        (mul_pos h0 (hys v hv))
  have hGc : ContinuousOn G (closedFace s) := fun z hz => (hG z hz).choose_spec.1.continuousWithinAt
  have hpc : Continuous p := by fun_prop
  let F (t : ℝ) (v : ι) : ℝ := min (G (p t) v) (k * Real.log (p t v / ρ))
  suffices h : ∑ v ∈ s, c v * F 0 v < ∑ v ∈ s, c v * F 1 v by
    simpa [F, p, c] using h
  refine lt_of_forall_eventually_lt (f := fun t => ∑ v ∈ s, c v * F t v) one_pos ?_ fun t ht => ?_
  · refine continuousOn_finsetSum _ fun v hv => continuousOn_const.mul
      (continuous_min.comp_continuousOn (ContinuousOn.prodMk ?_ ?_))
    · exact (continuous_apply v).comp_continuousOn (hGc.comp hpc.continuousOn fun t ht => hp ht)
    · exact continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun t ht =>
        (div_pos (hps ht hv) hρ).ne')
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
  obtain ⟨L, hL, hpos⟩ := hG (p t) (hp ht')
  have hc0 : c ≠ 0 := fun h => hxy (sub_eq_zero.1 h).symm
  have hcs : ∑ v, c v = 0 := by
    simp [c, hx.1.2, hy.1.2]
  have hcv {v : ι} (hv : v ∉ s) : c v = 0 := by simp [c, hx.2 v hv, hy.2 v hv]
  have hslope {f : ℝ → ℝ} {a : ℝ} (h : HasDerivWithinAt f a (Icc 0 1) t) (ha : 0 < a) :
      ∀ᶠ u in 𝓝[>] t, f t < f u := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 (h.mono
      (fun u hu => ⟨ht.1.trans hu.1.le, hu.2.le⟩ : Ioo t 1 ⊆ Icc 0 1))
    rw [nhdsWithin_Ioo_eq_nhdsGT ht.2] at h1
    filter_upwards [h1.eventually_const_lt ha, self_mem_nhdsWithin] with u hu htu
    rw [slope_def_field] at hu
    have := (div_pos_iff_of_pos_right (sub_pos.2 htu)).1 hu
    linarith
  have hGd (v : ι) : HasDerivWithinAt (fun u => G (p u) v) (L c v) (Icc 0 1) t := by
    have h1 : HasDerivWithinAt p c (Icc 0 1) t := by
      simpa [p] using (((hasDerivAt_id t).smul_const c).const_add x).hasDerivWithinAt (s := Icc 0 1)
    have h2 := hL.comp_hasDerivWithinAt t h1 (fun u hu => hp hu)
    exact hasDerivWithinAt_pi.1 h2 v
  have hRd {v : ι} (hv : v ∈ s) :
      HasDerivWithinAt (fun u => k * Real.log (p u v / ρ)) (k * (c v / p t v)) (Icc 0 1) t := by
    have h1 : HasDerivAt (fun u => p u v / ρ) (c v / ρ) t := by
      have := ((((hasDerivAt_id t).mul_const (c v)).const_add (x v)).div_const ρ)
      simpa [p] using this
    have h2 := (h1.log (div_pos (hps ht' hv) hρ).ne').const_mul k
    rw [div_div_div_cancel_right₀ hρ.ne'] at h2
    exact h2.hasDerivWithinAt
  have hP (P : Finset ι) (hPs : P ⊆ s) (hPθ : ∀ v ∈ P, θ ≤ p t v) : ∀ᶠ u in 𝓝[>] t,
      ∑ v ∈ P, c v * G (p t) v + ∑ v ∈ s \ P, c v * (k * Real.log (p t v / ρ)) <
        ∑ v ∈ P, c v * G (p u) v + ∑ v ∈ s \ P, c v * (k * Real.log (p u v / ρ)) := by
    refine hslope ((HasDerivWithinAt.fun_sum fun v _ => (hGd v).const_mul (c v)).add
      (HasDerivWithinAt.fun_sum fun v hv => (hRd (Finset.mem_sdiff.1 hv).1).const_mul (c v))) ?_
    have h1 := hpos P hPθ c hc0 hcs
    have h2 : ∑ v ∈ Pᶜ, c v ^ 2 = ∑ v ∈ s \ P, c v ^ 2 := by
      refine (Finset.sum_subset (fun v hv => Finset.mem_compl.2 (Finset.mem_sdiff.1 hv).2)
        fun v hv hv' => ?_).symm
      rw [hcv fun h => hv' (Finset.mem_sdiff.2 ⟨h, Finset.mem_compl.1 hv⟩), zero_pow two_ne_zero]
    refine h1.trans_le (add_le_add_right ?_ _)
    rw [h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have h3 := hps ht' (Finset.mem_sdiff.1 hv).1
    have h4 : p t v ≤ 1 := (Finset.single_le_sum (fun w _ => (hp ht').1.1 w)
      (Finset.mem_univ v)).trans_eq (hp ht').1.2
    have h5 : c v * (k * (c v / p t v)) = k * (c v ^ 2 / p t v) := by ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (le_div_self (sq_nonneg _) h3 h4) hk.le
  have hcases {v : ι} (hv : v ∈ s) : ∀ᶠ u in 𝓝[>] t,
      F t v = G (p t) v ∧ F u v = G (p u) v ∨
        F t v = k * Real.log (p t v / ρ) ∧ F u v = k * Real.log (p u v / ρ) := by
    have hle : 𝓝[>] t ≤ 𝓝[Icc 0 1] t := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT ht.2]
      exact nhdsWithin_mono _ fun u hu => ⟨ht.1.trans hu.1.le, hu.2.le⟩
    have h1 := (hGd v).continuousWithinAt.tendsto.mono_left hle
    have h2 := (hRd hv).continuousWithinAt.tendsto.mono_left hle
    rcases lt_trichotomy (G (p t) v) (k * Real.log (p t v / ρ)) with h | h | h
    · exact (h1.eventually_lt h2 h).mono fun u hu => .inl ⟨min_eq_left h.le, min_eq_left hu.le⟩
    · refine Eventually.of_forall fun u => ?_
      rcases le_total (G (p u) v) (k * Real.log (p u v / ρ)) with h' | h'
      · exact .inl ⟨min_eq_left h.le, min_eq_left h'⟩
      · exact .inr ⟨min_eq_right h.ge, min_eq_right h'⟩
    · exact (h2.eventually_lt h1 h).mono fun u hu => .inr ⟨min_eq_right h.le, min_eq_right hu.le⟩
  filter_upwards [eventually_all.2 fun P : Finset ι => eventually_imp_distrib_left.2 fun hPs =>
    eventually_imp_distrib_left.2 (hP P hPs), (Finset.eventually_all s).2 fun v hv => hcases hv]
    with u hu hu'
  let P := s.filter fun v => F t v = G (p t) v ∧ F u v = G (p u) v
  have h1 := hu P (Finset.filter_subset _ _) fun v hv => by
    obtain ⟨hv, h, -⟩ := Finset.mem_filter.1 hv
    exact hθ _ (hp ht') v (hps ht' hv) (min_eq_left_iff.1 h)
  have h2 (r : ℝ) (hr : r = t ∨ r = u) : ∑ v ∈ s, c v * F r v =
      ∑ v ∈ P, c v * G (p r) v + ∑ v ∈ s \ P, c v * (k * Real.log (p r v / ρ)) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset _ s : P ⊆ s), add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun v hv => ?_
    · have := (Finset.mem_filter.1 hv).2
      rcases hr with rfl | rfl
      exacts [by rw [this.1], by rw [this.2]]
    · have h := (hu' v (Finset.mem_sdiff.1 hv).1).resolve_left fun h =>
        (Finset.mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, h⟩)
      rcases hr with rfl | rfl
      exacts [by rw [h.1], by rw [h.2]]
  rw [h2 t (.inl rfl), h2 u (.inr rfl)]
  exact h1

/-- The weight of a vertex at the point `x` of a simplex, for the numbers `g` of the vertices. -/
noncomputable def cellWeight (k : ℕ) (r : ℝ) (g x : ι → ℝ) (v : ι) : ℝ :=
  min (Real.exp (g v)) ((x v / r) ^ k)

/-- The point of a simplex with barycentric coordinates in the ratio of the weights. -/
noncomputable def cellPoint (k : ℕ) (r : ℝ) (g x : ι → ℝ) (v : ι) : ℝ :=
  cellWeight k r g x v / ∑ w, cellWeight k r g x w

section cellPoint

variable {k : ℕ} {r : ℝ} {g x : ι → ℝ}

/-- The weights are not negative. -/
theorem cellWeight_nonneg (hr : 0 < r) (hx : x ∈ stdSimplex ℝ ι) (v : ι) :
    0 ≤ cellWeight k r g x v :=
  le_min (Real.exp_pos _).le (pow_nonneg (div_nonneg (hx.1 v) hr.le) k)

/-- A vertex has the weight zero when its coordinate is zero. -/
theorem cellWeight_eq_zero_iff (hk : k ≠ 0) (hr : 0 < r) (hx : x ∈ stdSimplex ℝ ι) {v : ι} :
    cellWeight k r g x v = 0 ↔ x v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [cellWeight, h, hk, (Real.exp_pos _).le]⟩
  by_contra h0
  exact (lt_min (Real.exp_pos (g v)) (pow_pos (div_pos ((hx.1 v).lt_of_ne' h0) hr) k)).ne' h

/-- Some weight is positive. -/
theorem sum_cellWeight_pos (hk : k ≠ 0) (hr : 0 < r) (hx : x ∈ stdSimplex ℝ ι) :
    0 < ∑ v, cellWeight k r g x v := by
  refine (Finset.sum_nonneg fun v _ => cellWeight_nonneg hr hx v).lt_of_ne' fun h => ?_
  have h1 : ∑ v, x v = 0 := Finset.sum_eq_zero fun v hv => (cellWeight_eq_zero_iff hk hr hx).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => cellWeight_nonneg hr hx v).1 h v hv)
  exact one_ne_zero (hx.2.symm.trans h1)

/-- The new point is in the simplex. -/
theorem cellPoint_mem_stdSimplex (hk : k ≠ 0) (hr : 0 < r) (hx : x ∈ stdSimplex ℝ ι) :
    cellPoint k r g x ∈ stdSimplex ℝ ι :=
  ⟨fun v => div_nonneg (cellWeight_nonneg hr hx v) (sum_cellWeight_pos hk hr hx).le, by
    simp only [cellPoint]
    rw [← Finset.sum_div, div_self (sum_cellWeight_pos hk hr hx).ne']⟩

/-- The new point is in the same faces. -/
theorem cellPoint_eq_zero_iff (hk : k ≠ 0) (hr : 0 < r) (hx : x ∈ stdSimplex ℝ ι) {v : ι} :
    cellPoint k r g x v = 0 ↔ x v = 0 := by
  rw [cellPoint, div_eq_zero_iff, cellWeight_eq_zero_iff hk hr hx,
    or_iff_left (sum_cellWeight_pos hk hr hx).ne']

/-- The coordinates of the new point are ordered as the weights. -/
theorem cellPoint_le_iff (hk : k ≠ 0) (hr : 0 < r) (hx : x ∈ stdSimplex ℝ ι) {v w : ι} :
    cellPoint k r g x v ≤ cellPoint k r g x w ↔ cellWeight k r g x v ≤ cellWeight k r g x w :=
  div_le_div_iff_of_pos_right (sum_cellWeight_pos hk hr hx)

end cellPoint

/-- The largest coordinates of the new point are those of the largest numbers. -/
theorem forall_cellPoint_le_iff {k : ℕ} {e : ℝ} {g x : ι → ℝ} (hk : k ≠ 0) (he : 0 < e)
    (hke : Real.exp 2 ≤ (4 / 3) ^ k) (hx : x ∈ stdSimplex ℝ ι) (h4 : ∃ w, 4 * e ≤ x w)
    (hg : ∀ v, |g v - x v| < e) {v : ι} :
    (∀ w, cellPoint k (3 * e / 2) g x w ≤ cellPoint k (3 * e / 2) g x v) ↔ ∀ w, g w ≤ g v := by
  have hr : 0 < 3 * e / 2 := by positivity
  have hx1 (v : ι) : x v ≤ 1 :=
    (Finset.single_le_sum (fun w _ => hx.1 w) (Finset.mem_univ v)).trans_eq hx.2
  simp only [cellPoint_le_iff hk hr hx]
  obtain ⟨u, hu⟩ := h4
  have key {v : ι} (h : ∀ w, g w ≤ g v) : cellWeight k (3 * e / 2) g x v = Real.exp (g v) := by
    refine min_eq_left ((Real.exp_le_exp.2 ?_).trans
      (hke.trans (pow_le_pow_left₀ (by norm_num) ?_ k)))
    · linarith [(abs_lt.1 (hg v)).2, hx1 v, hx1 u]
    · rw [le_div_iff₀ hr]
      linarith [(abs_lt.1 (hg v)).2, (abs_lt.1 (hg u)).1, h u]
  refine ⟨fun h => ?_, fun h w => ?_⟩
  · obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ g ⟨u, Finset.mem_univ u⟩
    have h1 := (key fun w => hm w (Finset.mem_univ w)).symm.trans_le ((h m).trans (min_le_left _ _))
    exact fun w => (hm w (Finset.mem_univ w)).trans (Real.exp_le_exp.1 h1)
  · rw [key h]
    exact (min_le_left _ _).trans (Real.exp_le_exp.2 (h w))

/-- The new point determines the old one on the inside of a simplex. -/
theorem eq_of_cellPoint_eq [DecidableEq ι] {s : Finset ι} {G : (ι → ℝ) → ι → ℝ} {k : ℕ} {e : ℝ}
    (hk : k ≠ 0) (he : 0 < e)
    (hG : ∀ x ∈ closedFace s, ∃ L : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivWithinAt G L (closedFace s) x ∧
      ∀ P : Finset ι, (∀ v ∈ P, 5 * e / 4 ≤ x v) → ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 →
        0 < ∑ v ∈ P, c v * L c v + k * ∑ v ∈ Pᶜ, c v ^ 2)
    (hke : e ≤ k * Real.log (6 / 5)) (hge : ∀ x ∈ closedFace s, ∀ v, |G x v - x v| < e)
    {x y : ι → ℝ} (hx : x ∈ closedFace s) (hy : y ∈ closedFace s) (hxs : ∀ v ∈ s, 0 < x v)
    (hys : ∀ v ∈ s, 0 < y v)
    (h : cellPoint k (3 * e / 2) (G x) x = cellPoint k (3 * e / 2) (G y) y) : x = y := by
  have hr : 0 < 3 * e / 2 := by positivity
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  by_contra hxy
  have h1 := sum_mul_min_lt hG hk' hr (fun z hz v hv h => ?_) hx hy hxs hys hxy
  · have hw {z : ι → ℝ} {v : ι} (hz : 0 < z v) : cellWeight k (3 * e / 2) (G z) z v =
        Real.exp (min (G z v) (k * Real.log (z v / (3 * e / 2)))) := by
      rw [Real.exp_monotone.map_min, Real.exp_nat_mul, Real.exp_log (div_pos hz hr), cellWeight]
    have hsum {z : ι → ℝ} (hz : z ∈ closedFace s) : 0 < ∑ w, cellWeight k (3 * e / 2) (G z) z w :=
      sum_cellWeight_pos hk hr hz.1
    have h2 {v : ι} (hv : v ∈ s) : min (G y v) (k * Real.log (y v / (3 * e / 2))) =
        min (G x v) (k * Real.log (x v / (3 * e / 2))) +
          (Real.log (∑ w, cellWeight k (3 * e / 2) (G y) y w) -
            Real.log (∑ w, cellWeight k (3 * e / 2) (G x) x w)) := by
      have h3 := congrArg Real.log (congrFun h v)
      rw [cellPoint, cellPoint, hw (hxs v hv), hw (hys v hv), Real.log_div (Real.exp_pos _).ne'
        (hsum hx).ne', Real.log_div (Real.exp_pos _).ne' (hsum hy).ne', Real.log_exp,
        Real.log_exp] at h3
      linarith
    have h4 {z : ι → ℝ} (hz : z ∈ closedFace s) : ∑ v ∈ s, z v = 1 :=
      (Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hz.2 v hv).trans hz.1.2
    refine h1.ne' ((Finset.sum_congr rfl fun v hv => by rw [h2 hv, mul_add]).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, h4 hx, h4 hy, sub_self,
      zero_mul, add_zero]
  · by_contra! h2
    have h3 : Real.log (z v / (3 * e / 2)) < Real.log (5 / 6) :=
      Real.log_lt_log (div_pos hv hr) (by rw [div_lt_iff₀ hr]; linarith)
    have h4 : Real.log (5 / 6) = -Real.log (6 / 5) := by
      rw [← Real.log_inv]
      norm_num
    have h5 := (abs_lt.1 (hge z hz v)).1
    nlinarith

/-- **The cells of nearly barycentric coordinates.** The functions `g v` on a simplicial complex
differ little from the barycentric coordinates and grow on every simplex towards their vertices, in
the directions of the large coordinates. Then there are homeomorphisms that map every simplex to
itself and the points where `g v` is the largest of the functions to those where the barycentric
coordinate of `v` is the largest. -/
theorem exists_forall_homeomorph_cellPoint (K : AbstractSimplicialComplex ι)
    {g : K.stdRealization → ι → ℝ} (hgc : Continuous g) {e : ℝ} (he : 0 < e)
    (hge : ∀ x v, |g x v - x.1 v| < e)
    (hg : ∀ s ∈ K.faces, ∃ G : (ι → ℝ) → ι → ℝ,
      (∀ x : K.stdRealization, x.1 ∈ closedFace s → G x.1 = g x) ∧ ContDiffOn ℝ 1 G (closedFace s) ∧
      ∀ x ∈ closedFace s, ∀ L : (ι → ℝ) →L[ℝ] ι → ℝ, HasFDerivWithinAt G L (closedFace s) x →
        ∀ c : ι → ℝ, c ≠ 0 → ∑ v, c v = 0 → (∀ v, c v ≠ 0 → e < x v) → 0 < ∑ v, c v * L c v) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ h : K.stdRealization ≃ₜ K.stdRealization,
      ∀ x, (h x).1 = cellPoint k (3 * e / 2) (g x) x.1 := by
  classical
  have hr : 0 < 3 * e / 2 := by positivity
  choose! G hGg hG hpos using hg
  have hθ : e < 5 * e / 4 := by linarith
  have h1 (s : Finset ι) (hs : s ∈ K.faces) :=
    exists_hasFDerivWithinAt_forall_pos (hG s hs) hθ (hpos s hs)
  choose! k₁ hk₁ using h1
  obtain ⟨k₂, hk₂⟩ := (finite_range k₁).bddAbove
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max k₂ (e / Real.log (6 / 5)))
  refine ⟨k₀, fun k hk => ?_⟩
  have hlog : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hkk : max k₂ (e / Real.log (6 / 5)) < k := hk₀.trans_le (Nat.cast_le.2 hk)
  have hke : e ≤ k * Real.log (6 / 5) := ((div_lt_iff₀ hlog).1 ((le_max_right _ _).trans_lt hkk)).le
  have hk0 : k ≠ 0 := fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hke
    exact he.not_ge hke
  have hGe {s : Finset ι} (hs : s ∈ K.faces) (x : ι → ℝ) (hx : x ∈ closedFace s) (v : ι) :
      |G s x v - x v| < e := by
    rw [hGg s hs ⟨x, closedFace_subset_realization K hs hx⟩ hx]
    exact hge _ v
  have hmem {s : Finset ι} {u x : ι → ℝ} (hx : x ∈ closedFace s) :
      cellPoint k (3 * e / 2) u x ∈ closedFace s :=
    ⟨cellPoint_mem_stdSimplex hk0 hr hx.1, fun v hv =>
      (cellPoint_eq_zero_iff hk0 hr hx.1).2 (hx.2 v hv)⟩
  let f (x : K.stdRealization) : K.stdRealization := ⟨cellPoint k (3 * e / 2) (g x) x.1, by
    obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
    exact closedFace_subset_realization K hs (hmem hx)⟩
  have hf : Continuous f := by
    have hw (v : ι) :
        Continuous fun x : K.stdRealization => cellWeight k (3 * e / 2) (g x) x.1 v :=
      (Real.continuous_exp.comp ((continuous_apply v).comp hgc)).min
        ((((continuous_apply v).comp continuous_subtype_val).div_const _).pow k)
    exact (continuous_pi fun v => (hw v).div (continuous_finsetSum _ fun w _ => hw w) fun x =>
      (sum_cellWeight_pos hk0 hr (realization_subset_stdSimplex K x.2)).ne').subtype_mk _
  have hinj : Function.Injective f := fun x y hxy => by
    have hxy' : cellPoint k (3 * e / 2) (g x) x.1 = cellPoint k (3 * e / 2) (g y) y.1 :=
      congrArg Subtype.val hxy
    have hx := realization_subset_stdSimplex K x.2
    have hy := realization_subset_stdSimplex K y.2
    have h0 (v : ι) : x.1 v = 0 ↔ y.1 v = 0 := by
      rw [← cellPoint_eq_zero_iff hk0 hr hx (g := g x), hxy', cellPoint_eq_zero_iff hk0 hr hy]
    let s : Finset ι := Finset.univ.filter fun v => x.1 v ≠ 0
    have hs : s ∈ K.faces := by
      obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
      refine (K.isRelLowerSet_faces ht).2 (fun v hv =>
        mem_of_mem_closedFace_of_ne_zero hxt (Finset.mem_filter.1 hv).2) ?_
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      exact one_ne_zero (hx.2.symm.trans (Finset.sum_eq_zero fun v hv => not_not.1 (h hv)))
    have hxs : x.1 ∈ closedFace s := ⟨hx, fun v hv => by simpa [s] using hv⟩
    have hys : y.1 ∈ closedFace s := ⟨hy, fun v hv => (h0 v).1 (hxs.2 v hv)⟩
    have hv {v : ι} (hv : v ∈ s) : x.1 v ≠ 0 := (Finset.mem_filter.1 hv).2
    refine Subtype.ext (eq_of_cellPoint_eq hk0 he (hk₁ s hs k
      ((hk₂ (mem_range_self s)).trans ((le_max_left _ _).trans hkk.le))) hke (hGe hs) hxs hys
      (fun v h => (hx.1 v).lt_of_ne' (hv h))
      (fun v h => (hy.1 v).lt_of_ne' (mt (h0 v).2 (hv h))) ?_)
    rw [hGg s hs x hxs, hGg s hs y hys, hxy']
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨s, hs, hy⟩ := mem_iUnion₂.1 y.2
    have hw (v : ι) : ContinuousOn (fun x => cellWeight k (3 * e / 2) (G s x) x v)
        (closedFace s) :=
      continuous_min.comp_continuousOn ((Real.continuous_exp.comp_continuousOn
        ((continuous_apply v).comp_continuousOn (hG s hs).continuousOn)).prodMk (by fun_prop))
    obtain ⟨x, hx, h⟩ := surjOn_closedFace (f := fun x => cellPoint k (3 * e / 2) (G s x) x)
      (continuousOn_pi.2 fun v => (hw v).div (continuousOn_finsetSum _ fun w _ => hw w)
        fun x hx => (sum_cellWeight_pos hk0 hr hx.1).ne')
      (fun x hx => hmem hx) (fun x hx v => (cellPoint_eq_zero_iff hk0 hr hx.1).2) hy
    exact ⟨⟨x, closedFace_subset_realization K hs hx⟩, Subtype.ext
      ((congrArg (fun u => cellPoint k (3 * e / 2) u x) (hGg s hs ⟨x, _⟩ hx)).symm.trans h)⟩
  exact ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩), fun x => rfl⟩

end AbstractSimplicialComplex
