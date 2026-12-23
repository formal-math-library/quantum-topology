/-
A Lipschitz isotopy extension theorem for the solid torus.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Isotopies in the solid torus

A path of embeddings of a compact space in the inside of the solid torus `S¹ × D²` is followed by
homeomorphisms of the solid torus, when the displacements are locally Lipschitz functions of the
positions. The points of `S¹ × ℂ` are moved by vectors of `ℝ × ℂ`: the first coordinate turns the
circle.
-/

open Set Metric Filter Topology

namespace Published3.TubeIsotopy

/-! ### The distance in `S¹ × ℂ` -/

/-- The distance on the circle is that of the plane. -/
theorem dist_circle (a b : Circle) : dist a b = ‖(a : ℂ) - b‖ := dist_eq_norm (a : ℂ) b

/-- The distance of two points of the circle that are given by their angles. -/
theorem dist_exp (a b : ℝ) :
    dist (Circle.exp a) (Circle.exp b) = 2 * |Real.sin ((a - b) / 2)| := by
  have h : (Circle.exp a : ℂ) - Circle.exp b =
      Circle.exp b * (Complex.exp (Complex.I * (a - b : ℝ)) - 1) := by
    rw [mul_sub, mul_one, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [dist_circle, h, norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp_I_mul_ofReal_sub_one,
    norm_mul, Real.norm_ofNat, Real.norm_eq_abs]

/-- The exponential map of the circle does not increase distances. -/
theorem dist_exp_le (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) ≤ |a - b| := by
  have h := Real.abs_sin_le_abs (x := (a - b) / 2)
  rw [abs_div, abs_two] at h
  rw [dist_exp]
  linarith

/-- On short arcs the exponential map does not decrease distances much. -/
theorem abs_sub_le_dist_exp {a b : ℝ} (h : |a - b| ≤ Real.pi) :
    |a - b| ≤ 2 * dist (Circle.exp a) (Circle.exp b) := by
  have h2 := Real.mul_abs_le_abs_sin (x := (a - b) / 2) (by
    rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two, show 2 / Real.pi * (|a - b| / 2) = |a - b| / Real.pi by field_simp,
    div_le_iff₀ Real.pi_pos] at h2
  rw [dist_exp]
  nlinarith [Real.pi_le_four, abs_nonneg (Real.sin ((a - b) / 2))]

/-- Two points that are moved by different vectors. -/
theorem dist_move_le (x y : Circle × ℂ) (v u : ℝ × ℂ) :
    dist (x.1 * Circle.exp v.1, x.2 + v.2) (y.1 * Circle.exp u.1, y.2 + u.2) ≤
      dist x y + dist v u := by
  refine max_le ?_ ?_
  · have h1 : dist (x.1 * Circle.exp v.1) (y.1 * Circle.exp u.1) ≤
        dist x.1 y.1 + dist (Circle.exp v.1) (Circle.exp u.1) := by
      simp only [dist_circle, Circle.coe_mul]
      have h2 : (x.1 : ℂ) * Circle.exp v.1 - y.1 * Circle.exp u.1 =
          (x.1 - y.1) * Circle.exp v.1 + y.1 * (Circle.exp v.1 - Circle.exp u.1) := by ring
      rw [h2]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, one_mul]
    exact h1.trans (add_le_add (le_max_left _ _)
      ((dist_exp_le _ _).trans ((Real.dist_eq _ _).symm.trans_le (le_max_left _ _))))
  · exact (dist_add_add_le _ _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Small Lipschitz displacements are homeomorphisms of `S¹ × ℂ`. -/
theorem exists_homeomorph_of_lipschitzWith {f : Circle × ℂ → ℝ × ℂ}
    (hf : LipschitzWith (1 / 2) f) : ∃ F : Circle × ℂ ≃ₜ Circle × ℂ,
      ∀ x, F x = (x.1 * Circle.exp (f x).1, x.2 + (f x).2) := by
  set G : Circle × ℂ → Circle × ℂ := fun x => (x.1 * Circle.exp (f x).1, x.2 + (f x).2) with hG
  have hfd (x y) : dist (f x) (f y) ≤ 1 / 2 * dist x y := by simpa using hf.dist_le_mul x y
  have hanti : AntilipschitzWith 2 G := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    have h := dist_move_le (G x) (G y) (-f x) (-f y)
    have h1 (z) : ((G z).1 * Circle.exp (-f z).1, (G z).2 + (-f z).2) = z := by
      refine Prod.ext ?_ ?_
      · simp [hG, mul_assoc]
      · simp [hG]
    rw [h1, h1, dist_neg_neg] at h
    have h2 := hfd x y
    push_cast
    linarith
  have hsurj : Function.Surjective G := by
    intro y
    have hc : ContractingWith (1 / 2)
        (fun x => (y.1 * Circle.exp (-f x).1, y.2 + (-f x).2) : Circle × ℂ → Circle × ℂ) := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
      refine (dist_move_le y y (-f x) (-f x')).trans ?_
      rw [dist_self, zero_add, dist_neg_neg]
      exact hf.dist_le_mul x x'
    obtain ⟨x, hx⟩ : ∃ x : Circle × ℂ, (y.1 * Circle.exp (-f x).1, y.2 + (-f x).2) = x :=
      ⟨_, hc.fixedPoint_isFixedPt⟩
    refine ⟨x, ?_⟩
    have h1 : G x = ((y.1 * Circle.exp (-f x).1) * Circle.exp (f x).1,
        y.2 + (-f x).2 + (f x).2) := by
      rw [Prod.ext_iff] at hx
      exact Prod.ext (congrArg (· * Circle.exp (f x).1) hx.1.symm)
        (congrArg (· + (f x).2) hx.2.symm)
    rw [h1]
    refine Prod.ext ?_ ?_
    · simp [mul_assoc]
    · simp
  have hGc : Continuous G := by
    have := hf.continuous
    fun_prop
  set e := Equiv.ofBijective G ⟨hanti.injective, hsurj⟩
  exact ⟨⟨e, hGc, (hanti.to_rightInverse e.right_inv).continuous⟩, fun x => rfl⟩

/-- Displacements of the points of a set that are small and Lipschitz in the position are followed
by a homeomorphism of `S¹ × ℂ` that fixes the points outside of the solid torus. -/
theorem exists_homeomorph_of_displacement {P : Type*} {u δ : P → ℝ × ℂ}
    (h1 : ∀ p, ‖δ p‖ ≤ 1 / 4 * (1 - ‖(u p).2‖))
    (h2 : ∀ p q, dist (δ p) (δ q) ≤
      1 / 4 * dist (Circle.exp (u p).1, (u p).2) (Circle.exp (u q).1, (u q).2)) :
    ∃ F : Circle × ℂ ≃ₜ Circle × ℂ, (∀ x, 1 ≤ ‖x.2‖ → F x = x) ∧
      ∀ p, F (Circle.exp (u p).1, (u p).2) = (Circle.exp (u p + δ p).1, (u p + δ p).2) := by
  classical
  set E : P → Circle × ℂ := fun p => (Circle.exp (u p).1, (u p).2)
  set f : Circle × ℂ → ℝ × ℂ := fun x => if h : ∃ p, E p = x then δ h.choose else 0 with hf
  have hfE (p) : f (E p) = δ p := by
    have h : ∃ q, E q = E p := ⟨p, rfl⟩
    rw [hf]
    simp only [h, dite_true]
    refine dist_le_zero.1 ((h2 _ _).trans_eq ?_)
    change 1 / 4 * dist (E h.choose) (E p) = 0
    rw [h.choose_spec, dist_self, mul_zero]
  have hf0 {x} (h : ¬ ∃ p, E p = x) : f x = 0 := by simp only [hf, h, dite_false]
  have key (x y) (hx : x ∈ range E ∪ {x | 1 ≤ ‖x.2‖}) (hy : y ∈ range E ∪ {x | 1 ≤ ‖x.2‖}) :
      dist (f x) (f y) ≤ 1 / 4 * dist x y := by
    have h3 (p) (y : Circle × ℂ) (hy : 1 ≤ ‖y.2‖) : ‖δ p‖ ≤ 1 / 4 * dist (E p) y := by
      refine (h1 p).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      refine le_trans ?_ (le_max_right _ _)
      rw [dist_comm, dist_eq_norm]
      exact (sub_le_sub_right hy _).trans (norm_sub_norm_le _ _)
    by_cases hx' : ∃ p, E p = x <;> by_cases hy' : ∃ p, E p = y
    · obtain ⟨p, rfl⟩ := hx'
      obtain ⟨q, rfl⟩ := hy'
      rw [hfE, hfE]
      exact h2 p q
    · obtain ⟨p, rfl⟩ := hx'
      rw [hfE, hf0 hy', dist_zero_right]
      exact h3 p y (hy.resolve_left hy')
    · obtain ⟨q, rfl⟩ := hy'
      rw [hfE, hf0 hx', dist_zero_left, dist_comm]
      exact h3 q x (hx.resolve_left hx')
    · rw [hf0 hx', hf0 hy', dist_self]
      positivity
  have ext (g : ℝ × ℂ → ℝ) (hg : ∀ a b, dist (g a) (g b) ≤ dist a b) :
      ∃ k : Circle × ℂ → ℝ, LipschitzWith (1 / 4) k ∧
        EqOn (fun x => g (f x)) k (range E ∪ {x | 1 ≤ ‖x.2‖}) :=
    (LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
      (hg _ _).trans (by simpa using key x y hx hy)).extend_real
  obtain ⟨k1, hk1, he1⟩ := ext (fun a => a.1) fun a b => le_max_left _ _
  obtain ⟨k2, hk2, he2⟩ := ext (fun a => a.2.re) fun a b => by
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le (le_max_right _ _))
  obtain ⟨k3, hk3, he3⟩ := ext (fun a => a.2.im) fun a b => by
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((dist_eq_norm _ _).symm.trans_le (le_max_right _ _))
  have hk : LipschitzWith (1 / 2) fun x => ((k1 x, ⟨k2 x, k3 x⟩) : ℝ × ℂ) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e1 := hk1.dist_le_mul x y
    have e2 := hk2.dist_le_mul x y
    have e3 := hk3.dist_le_mul x y
    push_cast at e1 e2 e3 ⊢
    rw [Real.dist_eq] at e1 e2 e3
    refine max_le ?_ ?_
    · change dist (k1 x) (k1 y) ≤ _
      rw [Real.dist_eq]
      linarith [dist_nonneg (x := x) (y := y)]
    · rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.sub_im]
      linarith
  obtain ⟨F, hF⟩ := exists_homeomorph_of_lipschitzWith hk
  have hF' (x) (hx : x ∈ range E ∪ {x | 1 ≤ ‖x.2‖}) :
      F x = (x.1 * Circle.exp (f x).1, x.2 + (f x).2) := by
    rw [hF, ← he1 hx, ← he2 hx, ← he3 hx]
  refine ⟨F, fun x hx => ?_, fun p => ?_⟩
  · rw [hF' x (Or.inr hx)]
    have h0 : f x = 0 := by
      by_cases h : ∃ p, E p = x
      · obtain ⟨p, rfl⟩ := h
        rw [hfE]
        refine norm_le_zero_iff.1 ((h1 p).trans ?_)
        have : 1 ≤ ‖(u p).2‖ := hx
        linarith
      · exact hf0 h
    simp [h0]
  · refine (hF' _ (Or.inl ⟨p, rfl⟩)).trans ?_
    rw [hfE]
    exact Prod.ext (Circle.exp_add _ _).symm rfl

/-- A homeomorphism of `S¹ × ℂ` that fixes the points outside of the solid torus restricts to a
homeomorphism of the solid torus. -/
theorem exists_restrict {F : Circle × ℂ ≃ₜ Circle × ℂ} (hF : ∀ x, 1 ≤ ‖x.2‖ → F x = x) :
    ∃ G : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1,
      ∀ x, ((G x).1, ((G x).2 : ℂ)) = F (x.1, x.2) := by
  have h (F : Circle × ℂ ≃ₜ Circle × ℂ) (hF : ∀ x, 1 ≤ ‖x.2‖ → F x = x)
      (x : Circle × closedBall (0 : ℂ) 1) : (F (x.1, x.2)).2 ∈ closedBall (0 : ℂ) 1 := by
    by_contra hx
    rw [mem_closedBall_zero_iff, not_le] at hx
    have h1 := F.injective (hF _ hx.le)
    rw [h1] at hx
    exact hx.not_ge (mem_closedBall_zero_iff.1 x.2.2)
  have hF' (x) (hx : 1 ≤ ‖x.2‖) : F.symm x = x := F.symm_apply_eq.2 (hF x hx).symm
  exact ⟨{  toFun := fun x => ((F (x.1, x.2)).1, ⟨(F (x.1, x.2)).2, h F hF x⟩)
            invFun := fun x => ((F.symm (x.1, x.2)).1, ⟨(F.symm (x.1, x.2)).2, h F.symm hF' x⟩)
            left_inv := fun x => by simp
            right_inv := fun x => by simp
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun x => rfl⟩

/-- **Lipschitz isotopy extension.** A path of embeddings of a compact space in the inside of the
solid torus `S¹ × D²`, given in coordinates of `ℝ × ℂ`, is followed by a homeomorphism of the solid
torus when the displacements have bounded speed and are locally Lipschitz in the positions. -/
theorem exists_homeomorph_of_isotopy {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {u : ℝ → P → ℝ × ℂ} {C : ℝ} (hu : ∀ s ∈ Icc (0 : ℝ) 1, Continuous (u s))
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ‖(u s p).2‖ < 1)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective fun p => (Circle.exp (u s p).1, (u s p).2))
    (hspeed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, ‖u t p - u s p‖ ≤ C * |t - s|)
    (hloc : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ∃ K, ∀ᶠ x in 𝓝 (p, p), ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u t x.1 - u s x.1) (u t x.2 - u s x.2) ≤ K * |t - s| * dist (u s x.1) (u s x.2)) :
    ∃ F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1,
      ∀ p x, x.1 = Circle.exp (u 0 p).1 → (x.2 : ℂ) = (u 0 p).2 →
        (F x).1 = Circle.exp (u 1 p).1 ∧ ((F x).2 : ℂ) = (u 1 p).2 := by
  set E : ℝ → P → Circle × ℂ := fun s p => (Circle.exp (u s p).1, (u s p).2)
  have hE (s) (hs : s ∈ Icc (0 : ℝ) 1) : Continuous (E s) := by
    have := hu s hs
    fun_prop
  have glob (s) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ K, ∀ x : P × P, x ∈ univ → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (u t x.1 - u s x.1) (u t x.2 - u s x.2) ≤
        K * (|t - s| * dist (E s x.1) (E s x.2)) := by
    refine isCompact_univ.induction_on (p := fun T => ∃ K, ∀ x : P × P, x ∈ T →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (u t x.1 - u s x.1) (u t x.2 - u s x.2) ≤
        K * (|t - s| * dist (E s x.1) (E s x.2))) ⟨0, fun x hx => hx.elim⟩ ?_ ?_ ?_
    · rintro T T' hT ⟨K, hK⟩
      exact ⟨K, fun x hx => hK x (hT hx)⟩
    · rintro T T' ⟨K, hK⟩ ⟨K', hK'⟩
      refine ⟨max K K', fun x hx t ht => ?_⟩
      have h0 : 0 ≤ |t - s| * dist (E s x.1) (E s x.2) := by positivity
      rcases hx with hx | hx
      · exact (hK x hx t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
      · exact (hK' x hx t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
    · rintro ⟨a, b⟩ -
      rw [nhdsWithin_univ]
      by_cases hab : a = b
      · subst hab
        obtain ⟨K, hK⟩ := hloc s hs a
        have h2 : ∀ᶠ x : P × P in 𝓝 (a, a), |(u s x.1).1 - (u s x.2).1| < Real.pi := by
          have h3 : Continuous fun x : P × P => |(u s x.1).1 - (u s x.2).1| := by
            have := hu s hs
            fun_prop
          refine h3.continuousAt.eventually_lt_const ?_
          simp [Real.pi_pos]
        refine ⟨_, hK.and h2, max K 0 * 2, fun x hx t ht => (hx.1 t ht).trans ?_⟩
        have h4 : dist (u s x.1) (u s x.2) ≤ 2 * dist (E s x.1) (E s x.2) := by
          refine max_le ?_ ?_
          · rw [Real.dist_eq]
            exact (abs_sub_le_dist_exp hx.2.le).trans
              (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
          · have : dist (u s x.1).2 (u s x.2).2 ≤ dist (E s x.1) (E s x.2) := le_max_right _ _
            linarith [dist_nonneg (x := E s x.1) (y := E s x.2)]
        calc K * |t - s| * dist (u s x.1) (u s x.2)
            ≤ max K 0 * |t - s| * dist (u s x.1) (u s x.2) := by
              gcongr
              exact le_max_left _ _
          _ ≤ max K 0 * |t - s| * (2 * dist (E s x.1) (E s x.2)) := by gcongr
          _ = _ := by ring
      · have h2 : 0 < dist (E s a) (E s b) := dist_pos.2 fun h => hab (hinj s hs h)
        have h3 : ∀ᶠ x : P × P in 𝓝 (a, b),
            dist (E s a) (E s b) / 2 < dist (E s x.1) (E s x.2) := by
          have h4 : Continuous fun x : P × P => dist (E s x.1) (E s x.2) := by
            have := hE s hs
            fun_prop
          exact h4.continuousAt.eventually_const_lt (by simpa using h2)
        refine ⟨_, h3, 4 * C / dist (E s a) (E s b), fun x hx t ht => ?_⟩
        have h5 : dist (u t x.1 - u s x.1) (u t x.2 - u s x.2) ≤ 2 * (C * |t - s|) := by
          rw [dist_eq_norm]
          refine (norm_sub_le _ _).trans ?_
          linarith [hspeed s hs t ht x.1, hspeed s hs t ht x.2]
        have h6 : 0 ≤ C * |t - s| := (norm_nonneg _).trans (hspeed s hs t ht x.1)
        have h7 : dist (E s a) (E s b) / 2 < dist (E s x.1) (E s x.2) := hx
        refine h5.trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        nlinarith
  have hR : ∃ F : Circle × ℂ ≃ₜ Circle × ℂ, (∀ x, 1 ≤ ‖x.2‖ → F x = x) ∧
      ∀ p, F (E 0 p) = E 1 p := by
    refine isPreconnected_Icc.induction₂ (fun s t => ∃ F : Circle × ℂ ≃ₜ Circle × ℂ,
      (∀ x, 1 ≤ ‖x.2‖ → F x = x) ∧ ∀ p, F (E s p) = E t p) ?_ ?_ ?_
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    · intro s hs
      obtain ⟨K, hK⟩ := glob s hs
      obtain ⟨ε, hε, hε'⟩ := isCompact_univ.exists_forall_le' (f := fun p => 1 - ‖(u s p).2‖)
        (by have := hu s hs; fun_prop) (a := 0) fun p _ => sub_pos.2 (h1 s hs p)
      have h2 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, K * |t - s| < 1 / 4 := by
        have h3 : Continuous fun t => K * |t - s| := by fun_prop
        exact nhdsWithin_le_nhds (h3.continuousAt.eventually_lt_const (by simp))
      have h3 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] s, C * |t - s| < 1 / 4 * ε := by
        have h3 : Continuous fun t => C * |t - s| := by fun_prop
        exact nhdsWithin_le_nhds (h3.continuousAt.eventually_lt_const (by simpa using hε))
      filter_upwards [h2, h3, self_mem_nhdsWithin] with t h2 h3 ht
      obtain ⟨F, hF, hF'⟩ := exists_homeomorph_of_displacement (u := u s)
        (δ := fun p => u t p - u s p)
        (fun p => (hspeed s hs t ht p).trans (h3.le.trans
          (mul_le_mul_of_nonneg_left (hε' p (mem_univ _)) (by norm_num))))
        (fun p q => (hK (p, q) (mem_univ _) t ht).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h2.le dist_nonneg))
      refine ⟨F, hF, fun p => (hF' p).trans ?_⟩
      rw [add_sub_cancel]
    · rintro r s t - - - ⟨F, hF, hF'⟩ ⟨G, hG, hG'⟩
      refine ⟨F.trans G, fun x hx => ?_, fun p => ?_⟩
      · rw [Homeomorph.trans_apply, hF x hx, hG x hx]
      · rw [Homeomorph.trans_apply, hF', hG']
    · rintro s t - - ⟨F, hF, hF'⟩
      exact ⟨F.symm, fun x hx => F.symm_apply_eq.2 (hF x hx).symm,
        fun p => F.symm_apply_eq.2 (hF' p).symm⟩
  obtain ⟨F, hF, hF'⟩ := hR
  obtain ⟨G, hG⟩ := exists_restrict hF
  refine ⟨G, fun p x hx hx' => ?_⟩
  have h := hG x
  rw [hx, hx', hF', Prod.ext_iff] at h
  exact h

/-! ### Lipschitz paths of functions -/

/-- The functions `h s` on `P` are bounded and Lipschitz, and they depend on the time `s` in a
Lipschitz way, as functions of this kind. -/
def IsLipschitzPath {P A : Type*} [PseudoMetricSpace P] [NormedRing A] (h : ℝ → P → A) : Prop :=
  ∃ C : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q, ‖h s p‖ ≤ C ∧
    ‖h t p - h s p‖ ≤ C * |t - s| ∧ ‖h s p - h s q‖ ≤ C * dist p q ∧
      ‖h t p - h s p - (h t q - h s q)‖ ≤ C * |t - s| * dist p q

namespace IsLipschitzPath

variable {P A : Type*} [PseudoMetricSpace P] [NormedRing A] {h k : ℝ → P → A}

/-- Bounded Lipschitz functions that do not depend on the time. -/
theorem of_lipschitz {f : P → A} {C : ℝ} (h1 : ∀ p, ‖f p‖ ≤ C)
    (h2 : ∀ p q, ‖f p - f q‖ ≤ C * dist p q) : IsLipschitzPath fun _ => f := by
  refine ⟨C, fun s _ t _ p q => ?_⟩
  have h0 : 0 ≤ C := (norm_nonneg _).trans (h1 p)
  refine ⟨h1 p, ?_, h2 p q, ?_⟩
  · rw [sub_self, norm_zero]
    positivity
  · rw [sub_self, sub_self, sub_self, norm_zero]
    positivity

/-- Lipschitz functions of the time. -/
theorem of_time {f : ℝ → A} {C : ℝ} (h1 : ∀ s ∈ Icc (0 : ℝ) 1, ‖f s‖ ≤ C)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f s‖ ≤ C * |t - s|) :
    IsLipschitzPath fun s (_ : P) => f s := by
  refine ⟨C, fun s hs t ht p q => ?_⟩
  have h0 : 0 ≤ C := (norm_nonneg _).trans (h1 s hs)
  refine ⟨h1 s hs, h2 s hs t ht, ?_, ?_⟩
  · rw [sub_self, norm_zero]
    positivity
  · rw [sub_self, norm_zero]
    positivity

protected theorem add (hh : IsLipschitzPath h) (hk : IsLipschitzPath k) :
    IsLipschitzPath fun s p => h s p + k s p := by
  obtain ⟨C, hC⟩ := hh
  obtain ⟨D, hD⟩ := hk
  refine ⟨C + D, fun s hs t ht p q => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hC s hs t ht p q
  obtain ⟨b1, b2, b3, b4⟩ := hD s hs t ht p q
  refine ⟨(norm_add_le _ _).trans (add_le_add a1 b1), ?_, ?_, ?_⟩
  · rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a2 b2)
  · rw [add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a3 b3)
  · rw [add_sub_add_comm, add_sub_add_comm, add_sub_add_comm, add_mul, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a4 b4)

protected theorem mul (hh : IsLipschitzPath h) (hk : IsLipschitzPath k) :
    IsLipschitzPath fun s p => h s p * k s p := by
  obtain ⟨C, hC⟩ := hh
  obtain ⟨D, hD⟩ := hk
  refine ⟨4 * (C * D), fun s hs t ht p q => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hC s hs t ht p q
  obtain ⟨b1, b2, b3, b4⟩ := hD s hs t ht p q
  obtain ⟨a1', a2', -, -⟩ := hC s hs t ht q p
  obtain ⟨b1', -, b3', -⟩ := hD t ht s hs p q
  have c0 : 0 ≤ C := (norm_nonneg _).trans a1
  have d0 : 0 ≤ D := (norm_nonneg _).trans b1
  have hab {x y : A} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ a * b :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have e0 : 0 ≤ C * D := mul_nonneg c0 d0
  refine ⟨(hab a1 b1).trans (by linarith), ?_, ?_, ?_⟩
  · rw [show h t p * k t p - h s p * k s p =
      (h t p - h s p) * k t p + h s p * (k t p - k s p) by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (hab a2 b1') (hab a1 b2)).trans ?_)
    nlinarith [mul_nonneg e0 (abs_nonneg (t - s))]
  · rw [show h s p * k s p - h s q * k s q =
      (h s p - h s q) * k s p + h s q * (k s p - k s q) by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (hab a3 b1) (hab a1' b3)).trans ?_)
    nlinarith [mul_nonneg e0 (dist_nonneg (x := p) (y := q))]
  · rw [show h t p * k t p - h s p * k s p - (h t q * k t q - h s q * k s q) =
      (h t p - h s p - (h t q - h s q)) * k t p + (h t q - h s q) * (k t p - k t q) +
      ((h s p - h s q) * (k t p - k s p) + h s q * (k t p - k s p - (k t q - k s q))) by
        noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (hab a4 b1') (hab a2' b3'))) ((norm_add_le _ _).trans
      (add_le_add (hab a3 b2) (hab a1' b4)))).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg e0 (abs_nonneg (t - s))) (dist_nonneg (x := p) (y := q))]

/-- The inverses of positive functions that are bounded below. -/
protected theorem inv {h : ℝ → P → ℝ} (hh : IsLipschitzPath h) {c : ℝ} (hc : 0 < c)
    (hc' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, c ≤ h s p) : IsLipschitzPath fun s p => (h s p)⁻¹ := by
  obtain ⟨C, hC⟩ := hh
  have hb {s} (hs : s ∈ Icc (0 : ℝ) 1) (p) : ‖(h s p)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv, Real.norm_of_nonneg (hc.le.trans (hc' s hs p))]
    exact inv_anti₀ hc (hc' s hs p)
  have h0 {s} (hs : s ∈ Icc (0 : ℝ) 1) (p) : h s p ≠ 0 := (hc.trans_le (hc' s hs p)).ne'
  have hd : 0 ≤ c⁻¹ := by positivity
  refine ⟨c⁻¹ + C * c⁻¹ ^ 2 + 2 * C ^ 2 * c⁻¹ ^ 3, fun s hs t ht p q => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hC s hs t ht p q
  obtain ⟨-, a2', -, -⟩ := hC s hs t ht q p
  obtain ⟨-, -, a3', -⟩ := hC t ht s hs p q
  have c0 : 0 ≤ C := (norm_nonneg _).trans a1
  have h2 : 0 ≤ |t - s| := abs_nonneg _
  have h3 : 0 ≤ dist p q := dist_nonneg
  have hab {x y : ℝ} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x * y‖ ≤ a * b :=
    (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have e {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : x⁻¹ - y⁻¹ = -((x - y) * x⁻¹ * y⁻¹) := by
    field_simp
    ring
  have b3 : ‖(h s p)⁻¹ - (h s q)⁻¹‖ ≤ C * dist p q * c⁻¹ * c⁻¹ := by
    rw [e (h0 hs p) (h0 hs q), norm_neg]
    exact hab (hab a3 (hb hs p)) (hb hs q)
  have b3' : ‖(h t p)⁻¹ - (h t q)⁻¹‖ ≤ C * dist p q * c⁻¹ * c⁻¹ := by
    rw [e (h0 ht p) (h0 ht q), norm_neg]
    exact hab (hab a3' (hb ht p)) (hb ht q)
  have f1 : 0 ≤ C * c⁻¹ ^ 2 := by positivity
  have f2 : 0 ≤ C ^ 2 * c⁻¹ ^ 3 := by positivity
  refine ⟨(hb hs p).trans (by linarith), ?_, b3.trans ?_, ?_⟩
  · rw [e (h0 ht p) (h0 hs p), norm_neg]
    refine (hab (hab a2 (hb ht p)) (hb hs p)).trans ?_
    nlinarith [mul_nonneg f2 h2, mul_nonneg hd h2]
  · nlinarith [mul_nonneg f2 h3, mul_nonneg hd h3]
  · rw [e (h0 ht p) (h0 hs p), e (h0 ht q) (h0 hs q),
      show ∀ a b c x y z : ℝ, -(a * b * c) - -(x * y * z) =
        -((a - x) * b * c + (x * (b - y) * c + x * y * (c - z))) by intros; ring, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add (hab (hab a4 (hb ht p)) (hb hs p))
      ((norm_add_le _ _).trans (add_le_add (hab (hab a2' b3') (hb hs p))
        (hab (hab a2' (hb ht q)) b3)))).trans ?_)
    nlinarith [mul_nonneg (mul_nonneg hd h2) h3]

/-- The points of the circle with given angles. -/
protected theorem exp {h : ℝ → P → ℝ} (hh : IsLipschitzPath h) :
    IsLipschitzPath fun s p => (Circle.exp (h s p) : ℂ) := by
  obtain ⟨C, hC⟩ := hh
  refine ⟨1 + C + C ^ 2, fun s hs t ht p q => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hC s hs t ht p q
  obtain ⟨-, a2', -, -⟩ := hC s hs t ht q p
  have c0 : 0 ≤ C := (norm_nonneg _).trans a1
  have h1 (a b : ℝ) : ‖(Circle.exp a : ℂ) - Circle.exp b‖ ≤ ‖a - b‖ := by
    rw [← dist_circle]
    exact dist_exp_le a b
  have h2 : 0 ≤ |t - s| := abs_nonneg _
  have h3 : 0 ≤ dist p q := dist_nonneg
  refine ⟨by rw [Circle.norm_coe]; nlinarith, (h1 _ _).trans (a2.trans ?_),
    (h1 _ _).trans (a3.trans ?_), ?_⟩
  · gcongr
    nlinarith
  · gcongr
    nlinarith
  · have h4 (p) : (Circle.exp (h t p) : ℂ) - Circle.exp (h s p) =
        Circle.exp (h s p) * (Circle.exp (h t p - h s p) - Circle.exp 0) := by
      rw [mul_sub, ← Circle.coe_mul, ← Circle.coe_mul, ← Circle.exp_add, ← Circle.exp_add,
        add_sub_cancel, add_zero]
    rw [h4, h4, show ∀ a b c d e : ℂ, a * (b - e) - c * (d - e) = (a - c) * (b - e) + c * (b - d)
      by intros; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
    have h5 : ‖(Circle.exp (h t p - h s p) : ℂ) - Circle.exp 0‖ ≤ C * |t - s| :=
      (h1 _ _).trans (by rwa [sub_zero])
    have h6 := mul_le_mul ((h1 _ _).trans a3) h5 (norm_nonneg _) (by positivity)
    refine (add_le_add h6 ((h1 _ _).trans a4)).trans ?_
    nlinarith [mul_nonneg h2 h3]

/-- Real functions as complex ones. -/
protected theorem ofReal {h : ℝ → P → ℝ} (hh : IsLipschitzPath h) :
    IsLipschitzPath fun s p => (h s p : ℂ) := by
  obtain ⟨C, hC⟩ := hh
  refine ⟨C, fun s hs t ht p q => ?_⟩
  simpa only [← Complex.ofReal_sub, Complex.norm_real] using hC s hs t ht p q

end IsLipschitzPath

/-- **Lipschitz isotopies of tubes.** Finitely many disjoint copies of a compact space in the inside
of the solid torus, which move in a Lipschitz way and whose parameters are Lipschitz functions of
the positions, are followed by a homeomorphism of the solid torus. -/
theorem exists_homeomorph_of_isLipschitzPath {ι Q : Type*} [Finite ι] [MetricSpace Q]
    [CompactSpace Q] {θ : ι → ℝ → Q → ℝ} {w : ι → ℝ → Q → ℂ} (hθ : ∀ i, IsLipschitzPath (θ i))
    (hw : ∀ i, IsLipschitzPath (w i)) (h1 : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ‖w i s p‖ < 1)
    (hanti : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ K, ∀ p q,
      dist p q ≤ K * dist (θ i s p, w i s p) (θ i s q, w i s q))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j p q, Circle.exp (θ i s p) = Circle.exp (θ j s q) →
      w i s p = w j s q → i = j ∧ θ i s p = θ j s q) :
    ∃ F : Circle × closedBall (0 : ℂ) 1 ≃ₜ Circle × closedBall (0 : ℂ) 1,
      ∀ i p x, x.1 = Circle.exp (θ i 0 p) → (x.2 : ℂ) = w i 0 p →
        (F x).1 = Circle.exp (θ i 1 p) ∧ ((F x).2 : ℂ) = w i 1 p := by
  choose C hC using hθ
  choose D hD using hw
  obtain ⟨E, hE⟩ := (finite_range fun i => max (C i) (D i)).bddAbove
  have hE' (i) : C i ≤ E ∧ D i ≤ E := max_le_iff.1 (hE ⟨i, rfl⟩)
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  set u : ℝ → ι × Q → ℝ × ℂ := fun s p => (θ p.1 s p.2, w p.1 s p.2) with hu
  have hlip (s) (hs : s ∈ Icc (0 : ℝ) 1) (i p q) :
      dist (u s (i, p)) (u s (i, q)) ≤ E * dist p q := by
    obtain ⟨-, -, a3, -⟩ := hC i s hs s hs p q
    obtain ⟨-, -, b3, -⟩ := hD i s hs s hs p q
    rw [← dist_eq_norm] at a3 b3
    exact max_le (a3.trans (mul_le_mul_of_nonneg_right (hE' i).1 dist_nonneg))
      (b3.trans (mul_le_mul_of_nonneg_right (hE' i).2 dist_nonneg))
  have hc (s) (hs : s ∈ Icc (0 : ℝ) 1) : Continuous (u s) := by
    rw [continuous_prod_of_discrete_left]
    exact fun i => (LipschitzWith.of_dist_le' (hlip s hs i)).continuous
  refine (exists_homeomorph_of_isotopy (u := u) (C := E) hc (fun s hs p => h1 p.1 s hs p.2)
    (fun s hs => ?_) (fun s hs t ht p => ?_) (fun s hs p => ?_)).imp fun F hF i p => hF (i, p)
  · rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    obtain ⟨rfl, h2⟩ := hinj s hs i j p q (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)
    obtain ⟨K, hK⟩ := hanti i s hs
    have h3 := hK p q
    rw [h2, show w i s p = w i s q from congrArg Prod.snd hpq, dist_self, mul_zero] at h3
    rw [dist_le_zero.1 h3]
  · obtain ⟨-, a2, -, -⟩ := hC p.1 s hs t ht p.2 p.2
    obtain ⟨-, b2, -, -⟩ := hD p.1 s hs t ht p.2 p.2
    exact max_le (a2.trans (mul_le_mul_of_nonneg_right (hE' _).1 (abs_nonneg _)))
      (b2.trans (mul_le_mul_of_nonneg_right (hE' _).2 (abs_nonneg _)))
  · obtain ⟨K, hK⟩ := hanti p.1 s hs
    have h2 : ∀ᶠ x : (ι × Q) × ι × Q in 𝓝 (p, p), x.1.1 = p.1 ∧ x.2.1 = p.1 := by
      have h3 : Continuous fun x : (ι × Q) × ι × Q => (x.1.1, x.2.1) := by fun_prop
      exact (h3.continuousAt (x := (p, p)).eventually_mem
        ((isOpen_discrete {(p.1, p.1)}).mem_nhds rfl)).mono fun x hx => Prod.ext_iff.1 hx
    refine ⟨E * K, h2.mono fun x hx t ht => ?_⟩
    obtain ⟨⟨i, a⟩, j, b⟩ := x
    obtain ⟨rfl, rfl⟩ := hx
    obtain ⟨a1, -, -, a4⟩ := hC p.1 s hs t ht a b
    obtain ⟨-, -, -, b4⟩ := hD p.1 s hs t ht a b
    have h3 : 0 ≤ |t - s| * dist a b := by positivity
    have h4 : dist (u t (p.1, a) - u s (p.1, a)) (u t (p.1, b) - u s (p.1, b)) ≤
        E * (|t - s| * dist a b) := by
      rw [mul_assoc, ← dist_eq_norm] at a4 b4
      exact max_le (a4.trans (mul_le_mul_of_nonneg_right (hE' _).1 h3))
        (b4.trans (mul_le_mul_of_nonneg_right (hE' _).2 h3))
    have h5 : 0 ≤ E * |t - s| :=
      mul_nonneg (((norm_nonneg _).trans a1).trans (hE' _).1) (abs_nonneg _)
    refine h4.trans ?_
    rw [← mul_assoc, mul_right_comm E K, mul_assoc (E * |t - s|)]
    exact mul_le_mul_of_nonneg_left (hK a b) h5

end Published3.TubeIsotopy
