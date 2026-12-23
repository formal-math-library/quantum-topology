/-
Two nearby preimages of an isometric immersion of a ball force many preimages of nearby points.
-/
import Canon.Lemmas.Riemannian.Geometrisation.InjectivityRadius.Sheet
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two nearby preimages give many

In Cheeger's lemma a short geodesic loop at a point generates a local group of isometries of the
ball in the tangent space, without fixed points.  An element of finite order in it would have one,
the minimum of the sum of the squared norms along the orbit, which is strictly convex on a small
ball as the Christoffel symbols are bounded.  So the first `N` iterates are different.

* `Riemannian.IsBranched.strictConvexOn_normSq`: the squared norm of a lift is strictly convex
  along segments.
* `Riemannian.IsBranched.exists_preimages`: if two points of a small ball have one image, all
  points of a larger ball have at least `N` preimages.
-/

open Set Filter Metric Topology
open scoped ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

namespace Riemannian.IsBranched

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {F : E → M} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {R K : ℝ}

/-- The squared norm of a lift with small values is strictly convex along segments. -/
theorem strictConvexOn_normSq (h : IsBranched F g R)
    (hK : ∀ y ∈ ball (0 : E) R, ∀ v, ‖christoffel g y v v‖ ≤ K * ‖v‖ ^ 2) (hK0 : 0 ≤ K)
    {τ : E → E} {U : Set E} (hU : IsOpen U) (hUR : U ⊆ ball 0 R) (hτc : ContinuousOn τ U)
    (hτR : MapsTo τ U (ball 0 R)) (hτF : ∀ y ∈ U, F (τ y) = F y) {c v : E} (hv : v ≠ 0)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, c + t • v ∈ U) {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖τ (c + t • v)‖ ≤ B) (hBK : 25 * (B * K) ≤ 1) :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) fun t => ‖τ (c + t • v)‖ ^ 2 := by
  set ℓ : ℝ → E := fun t => c + t • v
  have hℓ : ∀ t, HasDerivAt ℓ v t := fun t =>
    (((hasDerivAt_id t).smul_const v).const_add c).congr_deriv (one_smul ℝ v)
  have hτ := fun t (ht : t ∈ Icc (0 : ℝ) 1) =>
    h.exists_eq_transition hU hUR hτc hτR hτF (hseg t ht)
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => τ (ℓ s)) (fderiv ℝ τ (ℓ t) v) t :=
    fun t ht => ((hτ t ht).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hℓ t)
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => fderiv ℝ τ (ℓ s) v)
      (fderiv ℝ (fderiv ℝ τ) (ℓ t) v v) t := fun t ht => by
    have e : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (ℓ t)) (ℓ t) :=
      (((hτ t ht).1.fderiv_right (m := 1) (by
        show (1 + 1 : WithTop ℕ∞) ≤ _
        exact WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)).hasFDerivAt
    simpa using (e.comp_hasDerivAt t (hℓ t)).clm_apply (hasDerivAt_const t v)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => ‖τ (ℓ s)‖ ^ 2)
      (2 * ⟪τ (ℓ t), fderiv ℝ τ (ℓ t) v⟫) t := fun t ht => (hd1 t ht).norm_sq
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  have hnear : deriv (fun s => ‖τ (ℓ s)‖ ^ 2) =ᶠ[𝓝 t]
      fun s => 2 * ⟪τ (ℓ s), fderiv ℝ τ (ℓ s) v⟫ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (hd s (Ioo_subset_Icc_self hs)).deriv
  have ht' := Ioo_subset_Icc_self ht
  show 0 < deriv^[2] (fun s => ‖τ (ℓ s)‖ ^ 2) t
  rw [Function.iterate_succ_apply, Function.iterate_one, hnear.deriv_eq,
    (((hd1 t ht').inner ℝ (hd2 t ht')).const_mul 2).deriv]
  set A := fderiv ℝ τ (ℓ t) v
  set S := fderiv ℝ (fderiv ℝ τ) (ℓ t) v v
  have hmem := hUR (hseg t ht')
  have hA := h.norm_le_norm_fderiv hmem (hτR (hseg t ht')) (hτ t ht').2 v
  have hA' := fun w => (h.norm_le_norm_fderiv hmem (hτR (hseg t ht')) (hτ t ht').2 w).2
  have hS : ‖S‖ ≤ 6 * K * ‖v‖ ^ 2 := by
    have e := fderiv_christoffel h.isMetricOn h.isMetricOn hmem (hτR (hseg t ht'))
      ((hτ t ht').1.of_le (WithTop.coe_le_coe.2 le_top)) (hτ t ht').2 v v
    have e' : S = fderiv ℝ τ (ℓ t) (christoffel g (ℓ t) v v) - christoffel g (τ (ℓ t)) A A := by
      rw [e]
      abel
    rw [e']
    have e1 := (hA' (christoffel g (ℓ t) v v)).trans
      (mul_le_mul_of_nonneg_left (hK _ hmem v) zero_le_two)
    have e2 := (hK _ (hτR (hseg t ht')) A).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg A) hA.2 2) hK0)
    have e3 := norm_sub_le (fderiv ℝ τ (ℓ t) (christoffel g (ℓ t) v v))
      (christoffel g (τ (ℓ t)) A A)
    rw [mul_pow] at e2
    linarith
  have hin : -(B * (6 * K * ‖v‖ ^ 2)) ≤ ⟪τ (ℓ t), S⟫ := by
    refine le_trans (neg_le_neg ?_) (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
    exact mul_le_mul (hB t ht') hS (norm_nonneg _) ((norm_nonneg _).trans (hB t ht'))
  rw [real_inner_self_eq_norm_sq]
  have hv0 : 0 < ‖v‖ ^ 2 := by positivity
  have hA2 : ‖v‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 := by
    calc ‖v‖ ^ 2 ≤ (2 * ‖A‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hA.1 2
      _ = 4 * ‖A‖ ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right hBK hv0.le]

/-- **Two preimages in a small ball give `N` in a large one.** -/
theorem exists_preimages [T2Space M] (h : IsBranched F g R)
    (hK : ∀ y ∈ ball (0 : E) R, ∀ v, ‖christoffel g y v v‖ ≤ K * ‖v‖ ^ 2) (hK0 : 0 ≤ K)
    {r ι : ℝ} {N : ℕ} (hr : 8 * r ≤ R) (hιr : 32 * N ^ 2 * ι ≤ r)
    (hιK : 4800 * N ^ 2 * ι * K ≤ 1) {a b : E} (ha : ‖a‖ < ι) (hb : ‖b‖ < ι) (hab : a ≠ b)
    (hF : F a = F b) {y : E} (hy : ‖y‖ ≤ 2 * r) :
    ∃ f : Fin N → E, Function.Injective f ∧ ∀ i, f i ∈ ball (0 : E) R ∧ F (f i) = F y := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hι : 0 < ι := (norm_nonneg a).trans_lt ha
  have hNι : ι ≤ N * ι := le_mul_of_one_le_left hι.le hN1
  have hNι2 : N * ι ≤ N ^ 2 * ι := by nlinarith
  have hr0 : 0 < r := by linarith
  have h0R : (0 : E) ∈ ball (0 : E) R := mem_ball_self (by linarith)
  -- the first iterate
  obtain ⟨σ, hσb, hσc, hσR, hσF, hσn⟩ := h.exists_sheet (a := b) (z := a) (ρ := 2 * ι)
    (by positivity) (fun w hw => by
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_add_norm_sub' w b, norm_sub_rev w b]) (by linarith) hF
  have h0b : (0 : E) ∈ ball b (2 * ι) := by
    rw [mem_ball_iff_norm, zero_sub, norm_neg]
    linarith
  set z₁ := σ 0
  have hz₁n : ‖z₁‖ ≤ 3 * ι := by
    have := hσn 0 h0b
    rw [zero_sub, norm_neg] at this
    linarith [norm_le_norm_add_norm_sub' z₁ a, norm_sub_rev z₁ a]
  have hz₁F : F z₁ = F 0 := hσF 0 h0b
  have hz₁0 : z₁ ≠ 0 := fun h0 => hab <| by
    have := h.eqOn (convex_ball b (2 * ι)).isPreconnected hσc continuousOn_id hσR
      (fun w hw => by
        rw [mem_ball_iff_norm] at hw
        show w ∈ ball (0 : E) R
        rw [mem_ball_zero_iff]
        linarith [norm_le_norm_add_norm_sub' w b, norm_sub_rev w b])
      (fun w hw => hσF w hw) h0b h0 (mem_ball_self (by positivity : (0 : ℝ) < 2 * ι))
    rwa [hσb, id_eq] at this
  -- the sheets
  set P := 3 * r with hP
  have hPR : ball (0 : E) P ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hex : ∀ z : E, ∃ τ : E → E, ‖z‖ ≤ 8 * N * ι → F z = F 0 → τ 0 = z ∧
      ContinuousOn τ (ball 0 P) ∧ MapsTo τ (ball 0 P) (ball 0 R) ∧
      (∀ w ∈ ball 0 P, F (τ w) = F w) ∧ ∀ w ∈ ball 0 P, ‖τ w - z‖ ≤ 2 * ‖w‖ := fun z => by
    by_cases hz : ‖z‖ ≤ 8 * N * ι ∧ F z = F 0
    · obtain ⟨τ, h1, h2, h3, h4, h5⟩ := h.exists_sheet (a := 0) (z := z) (ρ := P) (by positivity)
        hPR (by linarith [hz.1]) hz.2
      exact ⟨τ, fun _ _ => ⟨h1, h2, h3, h4, fun w hw => by simpa using h5 w hw⟩⟩
    · exact ⟨id, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
  choose S hS using hex
  set Z : ℕ → E := fun i => Nat.rec 0 (fun _ z => S z z₁) i
  have hz₁P : z₁ ∈ ball (0 : E) P := mem_ball_zero_iff.2 (by linarith)
  have hZ : ∀ i ≤ N, ‖Z i‖ ≤ 8 * i * ι ∧ F (Z i) = F 0 := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨by simp [Z], rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hi)
      have hiN : (i : ℝ) ≤ N := Nat.cast_le.2 (Nat.le_of_succ_le hi)
      obtain ⟨-, -, -, h4, h5⟩ := hS (Z i) (h1.trans (by nlinarith)) h2
      refine ⟨?_, (h4 z₁ hz₁P).trans hz₁F⟩
      show ‖S (Z i) z₁‖ ≤ _
      push_cast
      linarith [norm_le_norm_add_norm_sub' (S (Z i) z₁) (Z i), h5 z₁ hz₁P,
        norm_sub_rev (S (Z i) z₁) (Z i)]
  have hT : ∀ i ≤ N, S (Z i) 0 = Z i ∧ ContinuousOn (S (Z i)) (ball 0 P) ∧
      MapsTo (S (Z i)) (ball 0 P) (ball 0 R) ∧ (∀ w ∈ ball 0 P, F (S (Z i) w) = F w) ∧
      ∀ w ∈ ball 0 P, ‖S (Z i) w - Z i‖ ≤ 2 * ‖w‖ := fun i hi => by
    have hiN : (i : ℝ) ≤ N := Nat.cast_le.2 hi
    exact hS (Z i) ((hZ i hi).1.trans (by nlinarith)) (hZ i hi).2
  -- two sheets agree once they agree at one point
  have hagree : ∀ i ≤ N, ∀ j ≤ N, ∀ w ∈ ball (0 : E) P, S (Z i) w = S (Z j) w →
      Z i = Z j := fun i hi j hj w hw he => by
    have := h.eqOn (convex_ball 0 P).isPreconnected (hT i hi).2.1 (hT j hj).2.1
      (hT i hi).2.2.1 (hT j hj).2.2.1
      (fun u hu => ((hT i hi).2.2.2.1 u hu).trans ((hT j hj).2.2.2.1 u hu).symm) hw he
      (mem_ball_self (by positivity : (0 : ℝ) < P))
    rwa [(hT i hi).1, (hT j hj).1] at this
  -- no iterate comes back
  have hback : ∀ k, 0 < k → k ≤ N → Z k ≠ 0 := by
    intro k hk hkN hZk
    set ρ := 16 * (N : ℝ) ^ 2 * ι with hρ
    have hρP : ∀ w : E, ‖w‖ ≤ ρ → w ∈ ball (0 : E) P := fun w hw =>
      mem_ball_zero_iff.2 (by linarith [hρ])
    have hSn : ∀ i ≤ N, ∀ w : E, ‖w‖ ≤ ρ → ‖S (Z i) w‖ ≤ 3 * ρ := fun i hi w hw => by
      have hiN : (i : ℝ) ≤ N := Nat.cast_le.2 hi
      have := (hT i hi).2.2.2.2 w (hρP w hw)
      nlinarith [norm_le_norm_add_norm_sub' (S (Z i) w) (Z i), (hZ i hi).1,
        norm_sub_rev (S (Z i) w) (Z i), hρ]
    set f : E → ℝ := fun w => ∑ i ∈ Finset.range k, ‖S (Z i) w‖ ^ 2
    have hik : ∀ i ∈ Finset.range k, i ≤ N := fun i hi =>
      (Finset.mem_range.1 hi).le.trans hkN
    have hfc : ContinuousOn f (closedBall 0 ρ) := continuousOn_finsetSum _ fun i hi =>
      ((hT i (hik i hi)).2.1.mono fun w hw => hρP w (mem_closedBall_zero_iff.1 hw)).norm.pow 2
    have hρ0 : 0 ≤ ρ := by positivity
    obtain ⟨c, hc, hmin⟩ := (isCompact_closedBall (0 : E) ρ).exists_isMinOn
      ⟨0, mem_closedBall_self hρ0⟩ hfc
    rw [mem_closedBall_zero_iff] at hc
    -- shifting the orbit
    set P' := 5 / 4 * r with hP'
    have hc' : c ∈ ball (0 : E) P' := mem_ball_zero_iff.2 (by
      linarith [hρ])
    have h1 : (1 : ℕ) ≤ N := hN
    have hS1P : MapsTo (S (Z 1)) (ball 0 P') (ball 0 P) := fun w hw => by
      rw [mem_ball_zero_iff] at hw ⊢
      have := (hT 1 h1).2.2.2.2 w (mem_ball_zero_iff.2 (by linarith))
      have e1 : ‖Z 1‖ ≤ 8 * ι := by simpa using (hZ 1 h1).1
      linarith [norm_le_norm_add_norm_sub' (S (Z 1) w) (Z 1), norm_sub_rev (S (Z 1) w) (Z 1)]
    have hZ0 : EqOn (S 0) id (ball 0 P) := by
      have := hT 0 (Nat.zero_le N)
      exact h.eqOn (convex_ball 0 P).isPreconnected this.2.1 continuousOn_id this.2.2.1
        (fun w hw => hPR hw) (fun w hw => this.2.2.2.1 w hw) (mem_ball_self (by positivity))
        this.1
    have hZ1 : Z 1 = z₁ := hZ0 hz₁P
    have hshift : ∀ i, i + 1 ≤ N → EqOn (fun w => S (Z i) (S (Z 1) w)) (S (Z (i + 1)))
        (ball 0 P') := fun i hi => by
      have hi' : i ≤ N := Nat.le_of_succ_le hi
      have hsub : ball (0 : E) P' ⊆ ball 0 P := ball_subset_ball (by linarith)
      refine h.eqOn (convex_ball 0 P').isPreconnected
        ((hT i hi').2.1.comp ((hT 1 h1).2.1.mono hsub) hS1P) ((hT (i + 1) hi).2.1.mono hsub)
        (fun w hw => (hT i hi').2.2.1 (hS1P hw)) (fun w hw => (hT (i + 1) hi).2.2.1 (hsub hw))
        (fun w hw => ((hT i hi').2.2.2.1 _ (hS1P hw)).trans
          (((hT 1 h1).2.2.2.1 w (hsub hw)).trans ((hT (i + 1) hi).2.2.2.1 w (hsub hw)).symm))
        (mem_ball_self (by positivity)) ?_
      show S (Z i) (S (Z 1) 0) = S (Z (i + 1)) 0
      rw [(hT 1 h1).1, (hT (i + 1) hi).1, hZ1]
    have hfinv : f (S (Z 1) c) = f c := by
      show ∑ i ∈ Finset.range k, ‖S (Z i) (S (Z 1) c)‖ ^ 2 = _
      rw [Finset.sum_congr rfl fun i hi => by
        rw [show S (Z i) (S (Z 1) c) = S (Z (i + 1)) c from
          hshift i ((Nat.succ_le_of_lt (Finset.mem_range.1 hi)).trans hkN) hc']]
      have e := (Finset.sum_range_succ' (fun i => ‖S (Z i) c‖ ^ 2) k).symm.trans
        (Finset.sum_range_succ (fun i => ‖S (Z i) c‖ ^ 2) k)
      have e0 : S (Z k) c = S (Z 0) c := by rw [hZk]; rfl
      rw [e0] at e
      exact add_right_cancel e
    set c' := S (Z 1) c
    have hc'ρ : ‖c'‖ ≤ ρ := by
      have hf0 : f 0 ≤ ρ ^ 2 := by
        calc f 0 ≤ ∑ _i ∈ Finset.range k, (8 * N * ι) ^ 2 := Finset.sum_le_sum fun i hi => by
              rw [(hT i (hik i hi)).1]
              exact pow_le_pow_left₀ (norm_nonneg _) ((hZ i (hik i hi)).1.trans (by
                nlinarith [(Nat.cast_le (α := ℝ)).2 (hik i hi)])) 2
          _ = k * (8 * N * ι) ^ 2 := by simp
          _ ≤ ρ ^ 2 := by
              have hkN' : (k : ℝ) ≤ N := Nat.cast_le.2 hkN
              have h3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
              nlinarith [mul_le_mul_of_nonneg_right hkN' (sq_nonneg (8 * N * ι)),
                mul_le_mul_of_nonneg_right h3 (sq_nonneg ι),
                mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) 4) (sq_nonneg ι)]
      have hle : ‖c'‖ ^ 2 ≤ f c' := by
        have : ‖S (Z 0) c'‖ ^ 2 ≤ f c' := Finset.single_le_sum
          (fun i _ => sq_nonneg ‖S (Z i) c'‖) (Finset.mem_range.2 hk)
        rwa [show S (Z 0) c' = c' from hZ0 (hS1P hc')] at this
      exact le_of_pow_le_pow_left₀ two_ne_zero hρ0
        ((hle.trans (hfinv.le.trans (hmin (mem_closedBall_self hρ0)))).trans hf0)
    by_cases hcc : c' = c
    · refine hz₁0 ?_
      rw [← hZ1]
      exact (hagree 1 h1 0 (Nat.zero_le N) c (hρP c hc)
        (hcc.trans (hZ0 (hρP c hc)).symm))
    -- otherwise the middle point is better
    set v := c' - c
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ‖c + t • v‖ ≤ ρ := fun t ht => mem_closedBall_zero_iff.1
      ((convex_closedBall (0 : E) ρ).add_smul_sub_mem (mem_closedBall_zero_iff.2 hc)
        (mem_closedBall_zero_iff.2 hc'ρ) ht)
    have hlt : ∀ i ∈ Finset.range k, ‖S (Z i) (c + (1 / 2 : ℝ) • v)‖ ^ 2 <
        (‖S (Z i) c‖ ^ 2 + ‖S (Z i) c'‖ ^ 2) / 2 := fun i hi => by
      have hi' := hik i hi
      have := (h.strictConvexOn_normSq hK hK0 isOpen_ball hPR (hT i hi').2.1 (hT i hi').2.2.1
        (hT i hi').2.2.2.1 (sub_ne_zero.2 hcc) (fun t ht => hρP _ (hmem t ht))
        (fun t ht => hSn i hi' _ (hmem t ht)) (by
          nlinarith [hρ])).2
        (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_ne_one
        (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul] at this
      rw [show c + v = c' by simp [v]] at this
      linarith
    have hsum : f (c + (1 / 2 : ℝ) • v) < (f c + f c') / 2 := by
      refine (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hk⟩ hlt).trans_eq ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [hfinv] at hsum
    linarith [isMinOn_iff.1 hmin _
      (mem_closedBall_zero_iff.2 (hmem (1 / 2) ⟨by norm_num, by norm_num⟩))]
  -- distinct iterates
  have hdis : ∀ i j, i < j → j ≤ N → Z i ≠ Z j := by
    intro i
    induction i with
    | zero => exact fun j hj hjN he => hback j hj hjN he.symm
    | succ i ih =>
      intro j hj hjN he
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact ih j (by omega) (by omega) (hagree i (by omega) j (by omega) z₁ hz₁P he)
  have hyP : y ∈ ball (0 : E) P := mem_ball_zero_iff.2 (by linarith)
  refine ⟨fun i => S (Z i) y, fun i j he => ?_, fun i =>
    ⟨(hT i i.2.le).2.2.1 hyP, (hT i i.2.le).2.2.2.1 y hyP⟩⟩
  have := hagree i i.2.le j j.2.le y hyP he
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · exact absurd this (hdis i j hij j.2.le)
  · exact Fin.ext hij
  · exact absurd this.symm (hdis j i hij i.2.le)

end Riemannian.IsBranched
