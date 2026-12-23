/-
Paths whose velocity decays away from two distant times break into two.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ChainJets
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.JetCompactness

/-!
# Paths with two centres of decay

Let paths from one connection have velocities that, with all derivatives, decay exponentially away
from two times whose distance tends to infinity.  A subsequence, moved to each of the two times,
converges with all derivatives to a path with ends, the late end of the first being the early end
of the second, and is uniformly near the two spliced, with all derivatives.

## Main results

* `FarTopology.InstantonClosed.exists_subseq_broken_of_decay`: the two limits and the closeness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- A curve whose velocity decays away from two times moves little on an interval at distance `K`
from both. -/
theorem norm_sub_le_of_two_centres {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {C δ K p q s t : ℝ} (hδ : 0 < δ) (hf : ∀ u, HasDerivAt f (f' u) u)
    (hb : ∀ u, ‖f' u‖ ≤ C * (Real.exp (-δ * |u - p|) + Real.exp (-δ * |u - q|))) (hst : s ≤ t)
    (hp : p + K ≤ s ∨ t + K ≤ p) (hq : q + K ≤ s ∨ t + K ≤ q) :
    ‖f t - f s‖ ≤ 4 * C / δ * Real.exp (-δ * K) := by
  have hC : 0 ≤ C := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans (hb 0))
    (add_pos (Real.exp_pos (-δ * |0 - p|)) (Real.exp_pos (-δ * |0 - q|)))
  have hone : ∀ c, (c + K ≤ s ∨ t + K ≤ c) → ∀ u ∈ Icc s t, Real.exp (-δ * |u - c|) ≤
      Real.exp (-δ * K) * (Real.exp (-δ * (u - s)) + Real.exp (-δ * (t - u))) := by
    intro c hc u hu
    rw [mul_add, ← Real.exp_add, ← Real.exp_add]
    rcases hc with hc | hc
    · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by nlinarith [le_abs_self (u - c), hu.1]))
        (Real.exp_pos _).le
    · exact le_add_of_nonneg_of_le (Real.exp_pos _).le
        (Real.exp_le_exp.2 (by nlinarith [neg_le_abs (u - c), hu.2]))
  refine (norm_sub_le_of_exp_bound (C := 2 * C * Real.exp (-δ * K)) (δ := δ) (K := 0) (a := s)
    (b := t) (by positivity) hδ le_rfl (fun u _ => hf u) (fun u hu => (hb u).trans
      ((mul_le_mul_of_nonneg_left (add_le_add (hone p hp u hu) (hone q hq u hu)) hC).trans_eq
        (by ring))) ⟨by simp, by simpa using hst⟩ ⟨by simpa using hst, by simp⟩).trans_eq ?_
  rw [mul_zero, Real.exp_zero]
  ring

/-- A curve whose velocity decays away from two times stays within a multiple of the decay
constant of each of its values. -/
theorem norm_sub_le_of_two_centres' {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' : ℝ → V} {C δ p q : ℝ} (hδ : 0 < δ) (hpq : p ≤ q)
    (hf : ∀ u, HasDerivAt f (f' u) u)
    (hb : ∀ u, ‖f' u‖ ≤ C * (Real.exp (-δ * |u - p|) + Real.exp (-δ * |u - q|))) (s t : ℝ) :
    ‖f t - f s‖ ≤ 16 * C / δ := by
  have h0 : ∀ {a b}, a ≤ b → (p ≤ a ∨ b ≤ p) → (q ≤ a ∨ b ≤ q) →
      ‖f b - f a‖ ≤ 4 * C / δ := fun {a b} hab hp hq => by
    simpa using norm_sub_le_of_two_centres (K := 0) hδ hf hb hab (by simpa using hp)
      (by simpa using hq)
  have hq : ‖f q - f p‖ ≤ 4 * C / δ := h0 hpq (Or.inl le_rfl) (Or.inr le_rfl)
  have h : ∀ u, ‖f u - f p‖ ≤ 8 * C / δ := fun u => by
    have hC : 0 ≤ 4 * C / δ := (norm_nonneg _).trans hq
    have e : 8 * C / δ = 2 * (4 * C / δ) := by ring
    rcases le_total u p with hu | hu
    · rw [norm_sub_rev]
      linarith [h0 hu (Or.inr le_rfl) (Or.inr hpq)]
    rcases le_total u q with hu' | hu'
    · linarith [h0 hu (Or.inl le_rfl) (Or.inr hu')]
    · linarith [h0 hu' (Or.inl hpq) (Or.inl le_rfl),
        norm_sub_le_norm_sub_add_norm_sub (f u) (f q) (f p)]
  have := norm_sub_le_norm_sub_add_norm_sub (f t) (f p) (f s)
  rw [norm_sub_rev (f p)] at this
  have e : 16 * C / δ = 2 * (8 * C / δ) := by ring
  linarith [h t, h s]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth path moved in time is smooth. -/
theorem isSmoothPath_comp_add {A : ℝ → Form M} (hA : IsSmoothPath A) (c : ℝ) :
    IsSmoothPath fun t => A (t + c) := fun i =>
  (hA i).comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The velocities of a path moved in time are the velocities moved in time. -/
theorem iterate_formVelocity_comp_add (A : ℝ → Form M) (c : ℝ) (j : ℕ) :
    formVelocity^[j] (fun t => A (t + c)) = fun t => formVelocity^[j] A (t + c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext t a x
    exact deriv_comp_add_const (fun s => formVelocity^[j] A s a x) c t

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- **The ends of a path whose velocity decays** exponentially with all derivatives on the line. -/
theorem exists_ends_of_decay {A : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) {δ : ℝ} (hδ : 0 < δ) {C : ℕ → List (Fin 3) → ℝ}
    (hdec : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] A t i) x‖ ≤
      C j w * Real.exp (-δ * |t|)) :
    ∃ η η' : Form M, IsConnection η ∧ IsConnection η' ∧
      IsExpSmall e (Iic 0) (fun t => (0, A t - η)) ∧
      IsExpSmall e (Ici 0) (fun t => (0, A t - η')) := by
  have hv : ∀ w i x s t, s ≤ t → (0 ≤ s ∨ t ≤ 0) → ‖e.iteratedDeriv w (A t i) x -
      e.iteratedDeriv w (A s i) x‖ ≤ 2 * C 0 w / δ * Real.exp (-δ * (if 0 ≤ s then s else -t)) := by
    intro w i x s t hst h
    refine (norm_sub_le_of_two_centres (C := C 0 w / 2) (p := 0) (q := 0) hδ
      (fun u => (hasDerivAt_iteratedDeriv_family e (hA i) w u x)) (fun u => ?_) hst ?_ ?_).trans_eq
      (by ring)
    · exact (hdec 0 w u i x).trans_eq (by simp only [sub_zero]; ring)
    all_goals split_ifs with h0 <;> simp_all
  have hexp : ∀ w, Tendsto (fun m : ℕ => 2 * C 0 w / δ * Real.exp (-δ * m)) atTop (𝓝 0) :=
    fun w => by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (neg_neg_of_pos hδ))).const_mul (2 * C 0 w / δ)
  have hend : ∀ (σ : ℝ) (S : Set ℝ), (∀ m : ℕ, σ * m ∈ S) → σ ^ 2 = 1 →
      (∀ t ∈ S, 0 ≤ σ * t) → ∃ η, IsConnection η ∧ IsExpSmall e S (fun t => (0, A t - η)) := by
    intro σ S hS hσ hsign
    have habs : ∀ t ∈ S, |t| = σ * t := fun t ht => by
      rw [← abs_of_nonneg (hsign t ht), abs_mul]
      rcases sq_eq_one_iff.1 hσ with h | h <;> simp [h]
    have hvar : ∀ w i x, ∀ s ∈ S, ∀ t ∈ S, σ * s ≤ σ * t → ‖e.iteratedDeriv w (A t i) x -
        e.iteratedDeriv w (A s i) x‖ ≤ 2 * C 0 w / δ * Real.exp (-δ * (σ * s)) := by
      intro w i x s hs t ht hle
      have h1 := hsign s hs
      rcases sq_eq_one_iff.1 hσ with rfl | rfl
      · simp only [one_mul] at hle h1 ⊢
        simpa [if_pos h1] using hv w i x s t hle (Or.inl h1)
      · simp only [neg_mul, one_mul] at hle h1 ⊢
        rw [norm_sub_rev]
        have h2 := hv w i x t s (by linarith) (Or.inr (by linarith))
        rcases le_or_gt 0 t with h3 | h3
        · obtain rfl : s = t := by linarith
          obtain rfl : s = 0 := by linarith
          simpa using h2
        · simpa [if_neg (not_le.2 h3)] using h2
    have hcau : ∀ w i x, ∃ l, Tendsto (fun m : ℕ => e.iteratedDeriv w (A (σ * m) i) x) atTop
        (𝓝 l) := fun w i x => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0
      (fun N : ℕ => 2 * (2 * C 0 w / δ * Real.exp (-δ * N))) (fun n m N hn hm => by
        have hσN : ∀ k : ℕ, σ * (σ * k) = k := fun k => by rw [← mul_assoc, ← sq, hσ, one_mul]
        have h1 := hvar w i x _ (hS N) _ (hS n) (by rw [hσN, hσN]; exact_mod_cast hn)
        have h2 := hvar w i x _ (hS N) _ (hS m) (by rw [hσN, hσN]; exact_mod_cast hm)
        rw [hσN, ← dist_eq_norm] at h1 h2
        linarith [dist_triangle_right (e.iteratedDeriv w (A (σ * n) i) x)
          (e.iteratedDeriv w (A (σ * m) i) x) (e.iteratedDeriv w (A (σ * N) i) x)])
      (by simpa using (hexp w).const_mul 2))
    choose l hl using hcau
    obtain ⟨η, hη, hηA, -⟩ := exists_isExpSmall_of_limits hA hA' hδ (S := S)
      (s := fun m : ℕ => σ * m) (C := fun w => 2 * C 0 w / δ) hS
      (tendsto_natCast_atTop_atTop.congr fun m => by
        rw [habs _ (hS m), ← mul_assoc, ← sq, hσ, one_mul])
      (fun w i x => ⟨l w i x, fun t ht => by
        rw [habs t ht, norm_sub_rev]
        refine le_of_tendsto (((hl w i x).sub tendsto_const_nhds).norm) ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (σ * t))]
          with m hm
        exact hvar w i x t ht _ (hS m) (by rwa [← mul_assoc σ σ, ← sq, hσ, one_mul])⟩)
      (fun j w => ⟨C j w, fun t _ => hdec j w t⟩)
    exact ⟨η, hη, hηA⟩
  obtain ⟨η, hη, h⟩ := hend (-1) (Iic 0) (fun m => by simp) (by norm_num)
    fun t ht => by simpa using ht
  obtain ⟨η', hη', h'⟩ := hend 1 (Ici 0) (fun m => by simp) (by norm_num)
    fun t ht => by simpa using ht
  exact ⟨η, η', hη, hη', h, h'⟩

variable {α : Form M} {A : ℕ → ℝ → Form M} {p q : ℕ → ℝ} {δ : ℝ} {C : ℕ → List (Fin 3) → ℝ}

/-- **Breaking into two.**  Paths from one connection with velocities decaying, with all
derivatives, away from two times whose distance tends to infinity have a subsequence which, moved
to each time, converges with all derivatives to paths with a common end, and which is uniformly
near the two spliced. -/
theorem exists_subseq_broken_of_decay (hα : IsConnection α) (hs : ∀ n, IsSmoothPath (A n))
    (hc : ∀ n t, IsConnection (A n t))
    (hstart : ∀ n, IsExpSmall e (Iic 0) fun t => (0, A n t - α)) (hpq : ∀ n, p n ≤ q n)
    (hsep : Tendsto (fun n => q n - p n) atTop atTop) (hδ : 0 < δ)
    (hdec : ∀ n j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤
      C j w * (Real.exp (-δ * |t - p n|) + Real.exp (-δ * |t - q n|))) :
    ∃ (φ : ℕ → ℕ) (L L' : ℝ → Form M) (η γ : Form M), StrictMono φ ∧ IsConnection η ∧
      IsConnection γ ∧ IsSmoothPath L ∧ IsSmoothPath L' ∧ (∀ t, IsConnection (L t)) ∧
      (∀ t, IsConnection (L' t)) ∧
      IsExpSmall e (Iic 0) (fun t => (0, L t - α)) ∧
      IsExpSmall e (Ici 0) (fun t => (0, L t - η)) ∧
      IsExpSmall e (Iic 0) (fun t => (0, L' t - η)) ∧
      IsExpSmall e (Ici 0) (fun t => (0, L' t - γ)) ∧
      (∀ j w i K, TendstoUniformlyOn
        (fun n (s : ℝ × M) => e.iteratedDeriv w
          (formVelocity^[j] (A (φ n)) (s.1 + p (φ n)) i) s.2)
        (fun s => e.iteratedDeriv w (formVelocity^[j] L s.1 i) s.2) atTop (Iic K ×ˢ univ)) ∧
      (∀ j w i K, TendstoUniformlyOn
        (fun n (s : ℝ × M) => e.iteratedDeriv w
          (formVelocity^[j] (A (φ n)) (s.1 + q (φ n)) i) s.2)
        (fun s => e.iteratedDeriv w (formVelocity^[j] L' s.1 i) s.2) atTop (Ici K ×ˢ univ)) ∧
      ∀ j w, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t i x,
        ‖e.iteratedDeriv w (formVelocity^[j] (A (φ n)) (t + (p (φ n) + q (φ n)) / 2) i) x -
          e.iteratedDeriv w (formVelocity^[j]
            (fun s => preglue η L L' ((q (φ n) - p (φ n)) / 2) s) t i) x‖ ≤ ε := by
  have hd : ∀ n j w i x t, HasDerivAt
      (fun s => e.iteratedDeriv w (formVelocity^[j] (A n) s i) x)
      (e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x) t := fun n j w i x t =>
    (hasDerivAt_iteratedDeriv_family e (isSmoothPath_formVelocity_iterate (hs n) j i) w t
      x).congr_deriv (by simp only [Function.iterate_succ_apply']; rfl)
  have hC : ∀ j w, 0 ≤ C j w := fun j w => by
    obtain ⟨x⟩ : Nonempty M := inferInstance
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact (norm_nonneg _).trans (hdec 0 j w 0 0 x))
      (add_pos (Real.exp_pos (-δ * |0 - p 0|)) (Real.exp_pos (-δ * |0 - q 0|)))
  have hmove := fun n j w i x (K s t : ℝ) => norm_sub_le_of_two_centres (K := K) (s := s) (t := t)
    hδ (hd n j w i x) fun u => hdec n j w u i x
  -- the bounds of all jets
  have hbound : ∀ j w, ∃ B, ∀ n t i x, ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x‖ ≤ B := by
    rintro (_ | j) w
    · choose D hD using fun i => isCompact_univ.exists_bound_of_continuousOn
        (e.contMDiff_iteratedDeriv w (hα i).1).continuous.continuousOn
      refine ⟨∑ i, |D i| + 16 * C 0 w / δ, fun n t i x => ?_⟩
      have h1 : ‖e.iteratedDeriv w (A n t i) x - e.iteratedDeriv w (α i) x‖ ≤ 16 * C 0 w / δ := by
        refine le_of_tendsto ((tendsto_const_nhds.sub (tendsto_iteratedDeriv_of_isExpSmall
          (fun t i => (hc n t i).1)
          hα (S := Iic 0) (s := id) (Iic_mem_atBot 0) tendsto_abs_atBot_atTop
            (hstart n) w i x)).norm)
          (Eventually.of_forall fun s => ?_)
        exact norm_sub_le_of_two_centres' hδ (hpq n) (hd n 0 w i x)
          (fun u => hdec n 0 w u i x) s t
      have h3 := (hD i x trivial).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun i => |D i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
      simp only [Function.iterate_zero_apply]
      linarith [norm_le_norm_add_norm_sub' (e.iteratedDeriv w (A n t i) x)
        (e.iteratedDeriv w (α i) x)]
    · refine ⟨2 * C j w, fun n t i x => (hdec n j w t i x).trans ?_⟩
      have : ∀ r : ℝ, Real.exp (-δ * |r|) ≤ 1 := fun r =>
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg r))
      nlinarith [this (t - p n), this (t - q n), hC j w]
  choose B hB using hbound
  -- the two limits
  have hcomp : ∀ (c : ℕ → ℝ) n j w t i x,
      e.iteratedDeriv w (formVelocity^[j] (fun s => A n (s + c n)) t i) x =
        e.iteratedDeriv w (formVelocity^[j] (A n) (t + c n) i) x := fun c n j w t i x => by
    rw [iterate_formVelocity_comp_add]
  obtain ⟨φ₁, L, hφ₁, hL, hwin⟩ := exists_subseq_tendstoUniformlyOn_jets (e := e)
    (A := fun n t => A n (t + p n)) (fun n => isSmoothPath_comp_add (hs n) _) fun K j w =>
      ⟨B j w, fun n t _ i x => by rw [hcomp]; exact hB j w n _ i x⟩
  obtain ⟨φ₂, L', hφ₂, hL', hwin'⟩ := exists_subseq_tendstoUniformlyOn_jets (e := e)
    (A := fun n t => A (φ₁ n) (t + q (φ₁ n))) (fun n => isSmoothPath_comp_add (hs _) _)
    fun K j w => ⟨B j w, fun n t _ i x => by
      rw [iterate_formVelocity_comp_add]; exact hB j w _ _ i x⟩
  set φ := φ₁ ∘ φ₂ with hφdef
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hw : ∀ K j w i, TendstoUniformlyOn (fun n (s : ℝ × M) => e.iteratedDeriv w
      (formVelocity^[j] (A (φ n)) (s.1 + p (φ n)) i) s.2)
      (fun s => e.iteratedDeriv w (formVelocity^[j] L s.1 i) s.2) atTop
      (Icc (-K) K ×ˢ univ) := fun K j w i => by
    simp only [← hcomp p]
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    exact hφ₂.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 (hwin K j w i) ε hε)
  have hw' : ∀ K j w i, TendstoUniformlyOn (fun n (s : ℝ × M) => e.iteratedDeriv w
      (formVelocity^[j] (A (φ n)) (s.1 + q (φ n)) i) s.2)
      (fun s => e.iteratedDeriv w (formVelocity^[j] L' s.1 i) s.2) atTop
      (Icc (-K) K ×ˢ univ) := fun K j w i => by
    simp only [← hcomp q]
    exact hwin' K j w i
  have hpt : ∀ j w i t x, Tendsto (fun n => e.iteratedDeriv w
      (formVelocity^[j] (A (φ n)) (t + p (φ n)) i) x) atTop
      (𝓝 (e.iteratedDeriv w (formVelocity^[j] L t i) x)) := fun j w i t x =>
    (hw |t| j w i).tendsto_at (x := (t, x)) ⟨⟨neg_abs_le _, le_abs_self _⟩, mem_univ _⟩
  have hpt' : ∀ j w i t x, Tendsto (fun n => e.iteratedDeriv w
      (formVelocity^[j] (A (φ n)) (t + q (φ n)) i) x) atTop
      (𝓝 (e.iteratedDeriv w (formVelocity^[j] L' t i) x)) := fun j w i t x =>
    (hw' |t| j w i).tendsto_at (x := (t, x)) ⟨⟨neg_abs_le _, le_abs_self _⟩, mem_univ _⟩
  have hsep' := hsep.comp hφ.tendsto_atTop
  have hfar : ∀ t : ℝ, Tendsto (fun n => Real.exp (-δ * |t + p (φ n) - q (φ n)|)) atTop (𝓝 0) ∧
      Tendsto (fun n => Real.exp (-δ * |t + q (φ n) - p (φ n)|)) atTop (𝓝 0) := fun t => by
    have ha : ∀ {f : ℕ → ℝ}, Tendsto f atTop atTop →
        Tendsto (fun n => Real.exp (-δ * |f n|)) atTop (𝓝 0) := fun hf =>
      Real.tendsto_exp_atBot.comp ((tendsto_abs_atTop_atTop.comp hf).const_mul_atTop_of_neg
        (neg_neg_of_pos hδ))
    refine ⟨(ha (tendsto_atTop_add_const_left _ (-t) hsep')).congr fun n => ?_,
      (ha (tendsto_atTop_add_const_left _ t hsep')).congr fun n => ?_⟩
    · rw [← abs_neg]; congr 3; simp only [Function.comp_apply]; ring
    · congr 3; simp only [Function.comp_apply]; ring
  have hLdec : ∀ j w t i x, ‖e.iteratedDeriv w (formVelocity^[j + 1] L t i) x‖ ≤
      C j w * Real.exp (-δ * |t|) ∧ ‖e.iteratedDeriv w (formVelocity^[j + 1] L' t i) x‖ ≤
        C j w * Real.exp (-δ * |t|) := fun j w t i x => by
    refine ⟨le_of_tendsto_of_tendsto' (hpt (j + 1) w i t x).norm
        (by simpa using ((tendsto_const_nhds (x := Real.exp (-δ * |t|))).add
          (hfar t).1).const_mul (C j w))
        fun n => (hdec (φ n) j w _ i x).trans_eq (by ring_nf),
      le_of_tendsto_of_tendsto' (hpt' (j + 1) w i t x).norm
        (by simpa using ((hfar t).2.add
          (tendsto_const_nhds (x := Real.exp (-δ * |t|)))).const_mul (C j w))
        fun n => (hdec (φ n) j w _ i x).trans_eq (by ring_nf)⟩
  have hconn : ∀ {F : ℝ → Form M} {c : ℕ → ℝ}, IsSmoothPath F → (∀ i t x, Tendsto
      (fun n => A (φ n) (t + c (φ n)) i x) atTop (𝓝 (F t i x))) → ∀ t, IsConnection (F t) :=
    fun hF h t i => ⟨contMDiff_slice (hF i) t, fun x => tendsto_nhds_unique
      ((Quaternion.continuous_re.tendsto _).comp (h i t x))
      (tendsto_const_nhds.congr fun n => ((hc (φ n) _ i).2 x).symm)⟩
  have hLc := hconn hL fun i t x => hpt 0 [] i t x
  have hL'c := hconn hL' fun i t x => hpt' 0 [] i t x
  obtain ⟨α', η, hα', hη, hLα, hLη⟩ :=
    exists_ends_of_decay hL hLc hδ fun j w t i x => (hLdec j w t i x).1
  obtain ⟨η', γ, hη', hγ, hL'η, hL'γ⟩ :=
    exists_ends_of_decay hL' hL'c hδ fun j w t i x => (hLdec j w t i x).2
  have hend := fun {F : ℝ → Form M} (hF : ∀ t, IsConnection (F t)) {ζ : Form M}
      (hζ : IsConnection ζ) =>
    And.intro
      (fun (h : IsExpSmall e (Iic 0) fun t => (0, F t - ζ)) =>
        tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hF t i).1) hζ (S := Iic 0) (s := id)
          (Iic_mem_atBot 0) tendsto_abs_atBot_atTop h)
      (fun (h : IsExpSmall e (Ici 0) fun t => (0, F t - ζ)) =>
        tendsto_iteratedDeriv_of_isExpSmall (fun t i => (hF t i).1) hζ (S := Ici 0) (s := id)
          (Ici_mem_atTop 0) tendsto_abs_atTop_atTop h)
  have hsmall : ∀ c : ℝ, Tendsto (fun K => c * Real.exp (-δ * K)) atTop (𝓝 0) := fun c => by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul c
  -- the variation outside and between the two times
  have hvl : ∀ n j w i x K t, 0 ≤ K → t ≤ p n - K →
      ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (A n) (p n - K) i) x‖ ≤
          4 * C j w / δ * Real.exp (-δ * K) := fun n j w i x K t hK ht => by
    rw [norm_sub_rev]
    exact hmove n j w i x K t (p n - K) ht (Or.inr (by linarith))
      (Or.inr (by linarith [hpq n]))
  have hvr : ∀ n j w i x K t, 0 ≤ K → q n + K ≤ t →
      ‖e.iteratedDeriv w (formVelocity^[j] (A n) t i) x -
        e.iteratedDeriv w (formVelocity^[j] (A n) (q n + K) i) x‖ ≤
          4 * C j w / δ * Real.exp (-δ * K) := fun n j w i x K t hK ht =>
    hmove n j w i x K (q n + K) t ht (Or.inl (by linarith [hpq n])) (Or.inl le_rfl)
  -- the first path starts at the start
  obtain rfl : α = α' := funext fun i => funext fun x => by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨K, hK, hKα, hKε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((tendsto_neg_atTop_atBot.eventually (Metric.tendsto_nhds.1
        ((hend hLc hα').1 hLα [] i x) (ε / 2) (half_pos hε))).and
        ((hsmall (4 * C 0 [] / δ)).eventually (gt_mem_nhds (half_pos hε))))).exists
    have h1 : dist (α i x) (L (-K) i x) ≤ 4 * C 0 [] / δ * Real.exp (-δ * K) := by
      refine le_of_tendsto' (tendsto_const_nhds.dist (hpt 0 [] i (-K) x)) fun n => ?_
      refine le_of_tendsto ((tendsto_iteratedDeriv_of_isExpSmall
        (fun t i => (hc (φ n) t i).1) hα (S := Iic 0)
        (s := id) (Iic_mem_atBot 0) tendsto_abs_atBot_atTop (hstart (φ n)) [] i x).dist
          tendsto_const_nhds) ?_
      filter_upwards [eventually_le_atBot (p (φ n) - K)] with t ht
      rw [dist_eq_norm]
      have := hvl (φ n) 0 [] i x K t hK ht
      rw [neg_add_eq_sub]
      exact this
    have h2 : dist (L (-K) i x) (α' i x) < ε / 2 := hKα
    linarith [dist_triangle (α i x) (L (-K) i x) (α' i x)]
  -- the two paths meet
  obtain rfl : η = η' := funext fun i => funext fun x => by
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨K, hK, hK1, hK2, hK3⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((Metric.tendsto_nhds.1 ((hend hLc hη).2 hLη [] i x) (ε / 3) (by positivity)).and
      ((tendsto_neg_atTop_atBot.eventually (Metric.tendsto_nhds.1
        ((hend hL'c hη').1 hL'η [] i x) (ε / 3) (by positivity))).and
        ((hsmall (4 * C 0 [] / δ)).eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))))
      ).exists
    have h1 : dist (L K i x) (L' (-K) i x) ≤ 4 * C 0 [] / δ * Real.exp (-δ * K) := by
      refine le_of_tendsto ((hpt 0 [] i K x).dist (hpt' 0 [] i (-K) x)) ?_
      filter_upwards [hsep'.eventually (eventually_ge_atTop (2 * K))] with n hn
      simp only [Function.comp_apply] at hn
      rw [dist_eq_norm, norm_sub_rev]
      exact hmove (φ n) 0 [] i x K (K + p (φ n)) (-K + q (φ n)) (by linarith)
        (Or.inl (by linarith)) (Or.inr (by linarith))
    have h2 : dist (L K i x) (η i x) < ε / 3 := hK1
    have h3 : dist (L' (-K) i x) (η' i x) < ε / 3 := hK2
    rw [dist_comm] at h2
    linarith [dist_triangle4 (η i x) (L K i x) (L' (-K) i x) (η' i x)]
  -- uniform convergence on half lines
  have hleftU : ∀ j w i K, TendstoUniformlyOn (fun n (s : ℝ × M) => e.iteratedDeriv w
      (formVelocity^[j] (A (φ n)) (s.1 + p (φ n)) i) s.2)
      (fun s => e.iteratedDeriv w (formVelocity^[j] L s.1 i) s.2) atTop (Iic K ×ˢ univ) := by
    intro j w i K
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨R, hR, hRK, hRε⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop K).and
      ((hsmall (4 * C j w / δ)).eventually (ge_mem_nhds (show 0 < ε / 4 by positivity))))).exists
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hw R j w i) (ε / 4) (by positivity)] with n hn
    rintro ⟨t, x⟩ ⟨ht, -⟩
    by_cases htR : -R ≤ t
    · exact (hn (t, x) ⟨⟨htR, le_trans ht hRK⟩, mem_univ _⟩).trans_le (by linarith)
    have hv : ∀ m, dist (e.iteratedDeriv w (formVelocity^[j] (A (φ m)) (t + p (φ m)) i) x)
        (e.iteratedDeriv w (formVelocity^[j] (A (φ m)) (-R + p (φ m)) i) x) ≤ ε / 4 := fun m => by
      rw [dist_eq_norm, neg_add_eq_sub]
      exact (hvl (φ m) j w i x R _ hR (by linarith [not_le.1 htR])).trans hRε
    have h1 := le_of_tendsto' ((hpt j w i t x).dist (hpt j w i (-R) x)) hv
    have h2 := hn (-R, x) ⟨⟨le_rfl, neg_le_self hR⟩, mem_univ _⟩
    have h3 := hv n
    rw [dist_comm] at h3
    refine (dist_triangle4 _ (e.iteratedDeriv w (formVelocity^[j] L (-R) i) x)
      (e.iteratedDeriv w (formVelocity^[j] (A (φ n)) (-R + p (φ n)) i) x) _).trans_lt ?_
    linarith
  have hrightU : ∀ j w i K, TendstoUniformlyOn (fun n (s : ℝ × M) => e.iteratedDeriv w
      (formVelocity^[j] (A (φ n)) (s.1 + q (φ n)) i) s.2)
      (fun s => e.iteratedDeriv w (formVelocity^[j] L' s.1 i) s.2) atTop (Ici K ×ˢ univ) := by
    intro j w i K
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨R, hR, hRK, hRε⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      ((eventually_ge_atTop (-K)).and ((hsmall (4 * C j w / δ)).eventually
        (ge_mem_nhds (show 0 < ε / 4 by positivity))))).exists
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hw' R j w i) (ε / 4) (by positivity)] with n hn
    rintro ⟨t, x⟩ ⟨ht, -⟩
    by_cases htR : t ≤ R
    · exact (hn (t, x) ⟨⟨by linarith [mem_Ici.1 ht], htR⟩, mem_univ _⟩).trans_le (by linarith)
    have hv : ∀ m, dist (e.iteratedDeriv w (formVelocity^[j] (A (φ m)) (t + q (φ m)) i) x)
        (e.iteratedDeriv w (formVelocity^[j] (A (φ m)) (R + q (φ m)) i) x) ≤ ε / 4 := fun m => by
      rw [dist_eq_norm, add_comm R]
      exact (hvr (φ m) j w i x R _ hR (by linarith [not_le.1 htR])).trans hRε
    have h1 := le_of_tendsto' ((hpt' j w i t x).dist (hpt' j w i R x)) hv
    have h2 := hn (R, x) ⟨⟨neg_le_self hR, le_rfl⟩, mem_univ _⟩
    have h3 := hv n
    rw [dist_comm] at h3
    refine (dist_triangle4 _ (e.iteratedDeriv w (formVelocity^[j] L' R i) x)
      (e.iteratedDeriv w (formVelocity^[j] (A (φ n)) (R + q (φ n)) i) x) _).trans_lt ?_
    linarith
  refine ⟨φ, L, L', η, γ, hφ, hη, hγ, hL, hL', hLc, hL'c, hLα, hLη, hL'η, hL'γ, hleftU, hrightU,
    fun j w ε hε => ?_⟩
  -- near the spliced path
  set T : ℕ → ℝ := fun n => (q (φ n) - p (φ n)) / 2 with hT
  set X : ℕ → ℝ → Form M := fun n t => A (φ n) (t + (p (φ n) + q (φ n)) / 2) with hX
  have hXs : ∀ n, IsSmoothPath (X n) := fun n => isSmoothPath_comp_add (hs _) _
  have hv : ∀ {F : ℝ → Form M}, IsSmoothPath F → ∀ (j : ℕ) (t : ℝ) i x,
      _root_.iteratedDeriv j (fun s => e.iteratedDeriv w (F s i) x) t =
        e.iteratedDeriv w (formVelocity^[j] F t i) x := fun hF j t i x =>
    congrFun (iteratedDeriv_iteratedDeriv_velocity e hF w i x j) t
  have hvX : ∀ n (j : ℕ) (t : ℝ) i x,
      _root_.iteratedDeriv j (fun s => e.iteratedDeriv w (X n s i) x) t =
        e.iteratedDeriv w (formVelocity^[j] (A (φ n)) (t + (p (φ n) + q (φ n)) / 2) i) x :=
    fun n j t i x => by rw [hv (hXs n), hX, iterate_formVelocity_comp_add]
  have hTtop : Tendsto T atTop atTop := hsep'.atTop_div_const two_pos
  have hflim : ∀ (k : ℕ), ∀ ε > 0, ∀ᶠ r in atTop, ∀ s : Fin 3 × M,
      ‖_root_.iteratedDeriv k (fun t => e.iteratedDeriv w (L t s.1) s.2 -
        e.iteratedDeriv w (η s.1) s.2) r‖ ≤ ε := fun k ε hε =>
    eventually_jet_sub_const_le (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hL hη hLη k w hε
  have hl : ∀ (k : ℕ) K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ≤ K, ∀ s : Fin 3 × M,
      ‖_root_.iteratedDeriv k (fun r => e.iteratedDeriv w (X n r s.1) s.2) (t - T n) -
        _root_.iteratedDeriv k (fun r => e.iteratedDeriv w (L r s.1) s.2) t‖ ≤ ε := by
    intro k K ε hε
    filter_upwards [eventually_all.2 fun i =>
      Metric.tendstoUniformlyOn_iff.1 (hleftU k w i K) ε hε] with n hn t ht s
    rw [hvX, hv hL, show t - T n + (p (φ n) + q (φ n)) / 2 = t + p (φ n) by simp only [hT]; ring,
      ← dist_eq_norm, dist_comm]
    exact (hn s.1 (t, s.2) ⟨ht, mem_univ _⟩).le
  obtain hneck := exists_neck_of_decay
    (b := fun s : Fin 3 × M => e.iteratedDeriv w (η s.1) s.2)
    (f := fun s t => e.iteratedDeriv w (L t s.1) s.2)
    (B := fun n s t => e.iteratedDeriv w (X n t s.1) s.2) (T := T)
    (fun n s => (contDiff_time (contMDiff_iteratedDeriv_family e (hXs n s.1) w) s.2).differentiable
      (by simp))
    (fun ε hε => (eventually_atTop.1 (hflim 0 ε hε)).imp fun K hK r hr s => by
      simpa using hK r hr s)
    (fun K ε hε => (hl 0 K ε hε).mono fun n hn s => by simpa using hn K le_rfl s)
    (fun k => ⟨C k w, δ, 0, hC k w, hδ, Eventually.of_forall fun n t ht s => by
      rw [hvX]
      refine (hdec (φ n) k w _ s.1 s.2).trans_eq ?_
      obtain ⟨ht1, ht2⟩ := ht
      simp only [hT] at ht1 ht2 ⊢
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      congr 3 <;> ring⟩)
  have key := eventually_iteratedDeriv_sub_splice_le
    (b := fun s : Fin 3 × M => e.iteratedDeriv w (η s.1) s.2)
    (f := fun s t => e.iteratedDeriv w (L t s.1) s.2)
    (f' := fun s t => e.iteratedDeriv w (L' t s.1) s.2)
    (B := fun n s t => e.iteratedDeriv w (X n t s.1) s.2) (T := T)
    (fun s => contDiff_time (contMDiff_iteratedDeriv_family e (hL s.1) w) s.2)
    (fun s => contDiff_time (contMDiff_iteratedDeriv_family e (hL' s.1) w) s.2)
    hflim
    (fun k ε hε => eventually_jet_sub_const_le (Iic_mem_atBot 0) tendsto_abs_atBot_atTop hL' hη
      hL'η k w hε)
    hTtop hl
    (fun k K ε hε => by
      filter_upwards [eventually_all.2 fun i =>
        Metric.tendstoUniformlyOn_iff.1 (hrightU k w i K) ε hε] with n hn t ht s
      rw [hvX, hv hL', show t + T n + (p (φ n) + q (φ n)) / 2 = t + q (φ n) by
        simp only [hT]; ring, ← dist_eq_norm, dist_comm]
      exact (hn s.1 (t, s.2) ⟨ht, mem_univ _⟩).le)
    (fun k ε hε => hneck k hε) j hε
  filter_upwards [key] with n hn t i x
  rw [← hv (isSmoothPath_preglue hη hL hL' _),
    funext fun s => iteratedDeriv_preglue hη hL hL' _ s w i x, ← hvX]
  exact hn t (i, x)

end FarTopology.InstantonClosed

end
