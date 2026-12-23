import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Secant

/-!
# Pushing points inside disjoint convex cells

A convex cell is cut out by finitely many affine functions. Pushing a point of the cell to another
one, linearly on the cone over each face, gives a piecewise affine homeomorphism of space that
moves nothing outside the cell; pushes in disjoint cells can be made at once.

## Main definitions

* `Canon.pushWeight`: the share of the distinguished point at a point of a cell.

## Main results

* `Canon.exists_pointPushes`: pushes in disjoint cells.
-/

open Set
open scoped Topology

namespace Canon

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The share of `q` at `x` in the cone over the faces of the cell cut out by `l`; zero outside
the cell. -/
noncomputable def pushWeight (l : ι → E →ᴬ[ℝ] ℝ) (q x : E) : ℝ :=
  max 0 (Finset.univ.inf' Finset.univ_nonempty fun i => l i x / l i q)

/-- A share is not negative. -/
theorem pushWeight_nonneg (l : ι → E →ᴬ[ℝ] ℝ) (q x : E) : 0 ≤ pushWeight l q x := le_max_left _ _

/-- Off the open cell the share is zero. -/
theorem pushWeight_eq_zero {l : ι → E →ᴬ[ℝ] ℝ} {q x : E} (hq : ∀ i, 0 < l i q)
    (h : ∃ i, l i x ≤ 0) : pushWeight l q x = 0 := by
  obtain ⟨i, hi⟩ := h
  exact max_eq_left ((Finset.inf'_le _ (Finset.mem_univ i)).trans
    (div_nonpos_of_nonpos_of_nonneg hi (hq i).le))

/-- In the closed cell the share is at most each ratio. -/
theorem pushWeight_mul_le {l : ι → E →ᴬ[ℝ] ℝ} {q x : E} (hq : ∀ i, 0 < l i q) {i : ι}
    (hx : 0 ≤ l i x) : pushWeight l q x * l i q ≤ l i x :=
  (le_div_iff₀ (hq i)).1
    (max_le (div_nonneg hx (hq i).le) (Finset.inf'_le _ (Finset.mem_univ i)))

/-- In the closed cell the share is the greatest number below all the ratios. -/
theorem pushWeight_eq {l : ι → E →ᴬ[ℝ] ℝ} {q x : E} (hq : ∀ i, 0 < l i q) {t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ i, t * l i q ≤ l i x) (heq : ∃ i, l i x = t * l i q) : pushWeight l q x = t := by
  obtain ⟨i, hi⟩ := heq
  refine le_antisymm (max_le ht ((Finset.inf'_le _ (Finset.mem_univ i)).trans ?_))
    (le_max_of_le_right (Finset.le_inf' _ _ fun j _ => (le_div_iff₀ (hq j)).2 (hle j)))
  rw [hi, mul_div_cancel_right₀ _ (hq i).ne']

/-- The value of an affine function at a translated point. -/
theorem affine_apply_add_smul_sub (f : E →ᴬ[ℝ] ℝ) (x q q' : E) (c : ℝ) :
    f (x + c • (q' - q)) = f x + c * (f q' - f q) := by
  rw [add_comm x, ← vadd_eq_add, f.map_vadd, map_smul]
  have h : f.contLinear (q' - q) = f q' - f q := by
    have := f.contLinear_map_vsub q' q
    simpa [vsub_eq_sub] using this
  rw [h, smul_eq_mul, vadd_eq_add, add_comm]

/-- Pushing a point keeps its share and stays in the cell. -/
theorem pushWeight_push {l : ι → E →ᴬ[ℝ] ℝ} {q q' x : E} (hq : ∀ i, 0 < l i q)
    (hq' : ∀ i, 0 < l i q') (hx : ∀ i, 0 < l i x) :
    pushWeight l q' (x + pushWeight l q x • (q' - q)) = pushWeight l q x ∧
      ∀ i, 0 < l i (x + pushWeight l q x • (q' - q)) := by
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i => l i x / l i q
  have ht : pushWeight l q x = l i₀ x / l i₀ q := by
    rw [pushWeight, hi₀, max_eq_right (div_nonneg (hx i₀).le (hq i₀).le)]
  have hpos : 0 < pushWeight l q x := ht ▸ div_pos (hx i₀) (hq i₀)
  have hle : ∀ i, pushWeight l q x * l i q ≤ l i x := fun i => pushWeight_mul_le hq (hx i).le
  set t := pushWeight l q x
  refine ⟨pushWeight_eq hq' hpos.le (fun i => ?_) ⟨i₀, ?_⟩, fun i => ?_⟩
  · rw [affine_apply_add_smul_sub]
    nlinarith [hle i]
  · rw [affine_apply_add_smul_sub, ht]
    field_simp [(hq i₀).ne']
    ring
  · rw [affine_apply_add_smul_sub]
    nlinarith [hle i, mul_pos hpos (hq' i)]

/-- The share is piecewise affine. -/
theorem isPiecewiseAffineOn_pushWeight (l : ι → E →ᴬ[ℝ] ℝ) (q : E) :
    IsPiecewiseAffineOn (pushWeight l q) univ := by
  have key := Finset.inf'_induction (p := fun f : E → ℝ => IsPiecewiseAffineOn f univ)
    Finset.univ_nonempty (fun (i : ι) (x : E) => l i x / l i q) (fun f hf g hg => hf.min hg)
    fun i _ => ((isPiecewiseAffineOn_continuousAffineMap ((l i q)⁻¹ • l i) univ).congr fun x _ => by
      simp [div_eq_inv_mul])
  refine ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.const ℝ E (0 : ℝ))
    univ).max key).congr fun x _ => ?_
  simp [pushWeight, Finset.inf'_apply]

variable {κ : Type*} [Fintype κ]

/-- Pushes in disjoint cells. -/
noncomputable def pushes (l : κ → ι → E →ᴬ[ℝ] ℝ) (q q' : κ → E) (x : E) : E :=
  x + ∑ k, pushWeight (l k) (q k) x • (q' k - q k)

/-- Pushes are piecewise affine. -/
theorem isPiecewiseAffineOn_pushes (l : κ → ι → E →ᴬ[ℝ] ℝ) (q q' : κ → E) :
    IsPiecewiseAffineOn (pushes l q q') univ := by
  have h : ∀ o : Option κ, IsPiecewiseAffineOn (fun x => o.elim x
      fun k => pushWeight (l k) (q k) x • (q' k - q k)) univ := by
    rintro (_ | k)
    · exact (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) univ).congr
        fun x _ => rfl
    · exact (isPiecewiseAffineOn_pushWeight (l k) (q k)).smul_vector _
  exact (isPiecewiseAffineOn_sum Finset.univ fun o _ => h o).congr fun x _ => by
    simp [pushes, Fintype.sum_option]

variable {l : κ → ι → E →ᴬ[ℝ] ℝ} {q q' : κ → E}

/-- Off all the cells nothing moves. -/
theorem pushes_eq_self (hq : ∀ k i, 0 < l k i (q k)) {x : E} (hx : ∀ k, ∃ i, l k i x ≤ 0) :
    pushes l q q' x = x := by
  simp [pushes, pushWeight_eq_zero (hq _) (hx _)]

/-- In a cell only its own point is pushed. -/
theorem pushes_eq_push (hq : ∀ k i, 0 < l k i (q k))
    (hdisj : ∀ x j k, (∀ i, 0 < l j i x) → (∀ i, 0 < l k i x) → j = k) {x : E} {k : κ}
    (hx : ∀ i, 0 ≤ l k i x) :
    pushes l q q' x = x + pushWeight (l k) (q k) x • (q' k - q k) := by
  classical
  by_cases hin : ∀ i, 0 < l k i x
  · rw [pushes, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp)]
    rw [pushWeight_eq_zero (hq j) ?_, zero_smul]
    by_contra h
    push Not at h
    exact hj (hdisj x j k h hin)
  · push Not at hin
    rw [pushWeight_eq_zero (hq k) hin, zero_smul, add_zero]
    by_cases h : ∀ j, ∃ i, l j i x ≤ 0
    · exact pushes_eq_self hq h
    · exfalso
      push Not at h
      obtain ⟨j, hj⟩ := h
      obtain ⟨i, hi⟩ := hin
      have hopen : IsOpen {y : E | ∀ i, 0 < l j i y} := by
        rw [ofPred_forall]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (l j i).continuous
      have hlim : Filter.Tendsto (fun t : ℝ => x + t • (q k - x)) (𝓝[>] 0) (𝓝 x) := by
        have : Continuous fun t : ℝ => x + t • (q k - x) := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨t, ht, ht1, ht0⟩ := ((hlim.eventually (hopen.mem_nhds hj)).and
        ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)).and
          self_mem_nhdsWithin)).exists
      have hk : ∀ i, 0 < l k i (x + t • (q k - x)) := fun i => by
        rw [affine_apply_add_smul_sub]
        nlinarith [hx i, hq k i, mul_pos (show (0 : ℝ) < t from ht0) (hq k i)]
      exact (hj i).not_ge (hdisj _ j k ht hk ▸ hi)

/-- Pushing back undoes pushing. -/
theorem pushes_pushes (hq : ∀ k i, 0 < l k i (q k)) (hq' : ∀ k i, 0 < l k i (q' k))
    (hdisj : ∀ x j k, (∀ i, 0 < l j i x) → (∀ i, 0 < l k i x) → j = k) (x : E) :
    pushes l q' q (pushes l q q' x) = x := by
  by_cases h : ∀ k, ∃ i, l k i x ≤ 0
  · rw [pushes_eq_self hq h, pushes_eq_self hq' h]
  push Not at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨h1, h2⟩ := pushWeight_push (hq k) (hq' k) hk
  rw [pushes_eq_push hq hdisj fun i => (hk i).le, pushes_eq_push hq' hdisj fun i => (h2 i).le,
    h1, add_assoc, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero, add_zero]

/-- **Pushes in disjoint bounded cells form a piecewise affine homeomorphism of space.** -/
theorem exists_pointPushes (hq : ∀ k i, 0 < l k i (q k)) (hq' : ∀ k i, 0 < l k i (q' k))
    (hdisj : ∀ x j k, (∀ i, 0 < l j i x) → (∀ i, 0 < l k i x) → j = k)
    (hbdd : ∀ k, Bornology.IsBounded {x | ∀ i, 0 < l k i x}) :
    ∃ G : E ≃ₜ E, ⇑G = pushes l q q' ∧ ⇑G.symm = pushes l q' q ∧
      IsPiecewiseAffineOn G univ ∧ IsPiecewiseAffineOn G.symm univ ∧
      (∀ x, (∀ k, ∃ i, l k i x ≤ 0) → G x = x) ∧ ∃ R : ℝ, ∀ x, R < ‖x‖ → G x = x := by
  have hc : ∀ a b : κ → E, Continuous (pushes l a b) := fun a b =>
    continuousOn_univ.1 (isPiecewiseAffineOn_pushes l a b).1
  let G : E ≃ₜ E :=
    { toFun := pushes l q q'
      invFun := pushes l q' q
      left_inv := pushes_pushes hq hq' hdisj
      right_inv := pushes_pushes hq' hq hdisj
      continuous_toFun := hc q q'
      continuous_invFun := hc q' q }
  obtain ⟨R, hR⟩ := (Bornology.isBounded_iUnion.2 hbdd).subset_closedBall 0
  refine ⟨G, rfl, rfl, isPiecewiseAffineOn_pushes l q q', isPiecewiseAffineOn_pushes l q' q,
    fun x hx => pushes_eq_self hq hx, R, fun x hx => pushes_eq_self hq ?_⟩
  by_contra h
  push Not at h
  obtain ⟨k, hk⟩ := h
  exact hx.not_ge (by simpa using hR (mem_iUnion.2 ⟨k, hk⟩))

end Canon
