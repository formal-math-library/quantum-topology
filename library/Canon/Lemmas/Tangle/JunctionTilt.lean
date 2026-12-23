/-
Tilting the arcs of a tangle, and of the two factors of a product at once, until they are
transversal to the faces at their end points.
-/
import Canon.Lemmas.Tangle.MapImage
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Making the ends of the factors of a product transversal

An arc of a tangle may be tangent to the face of the box on which it ends, and an arc of a
product may be tangent to the level at which the two factors are joined.  A vertical shear
`(x, y, z) ↦ (x, y, z + l g (x, y, z))` with a small factor `l`, where `g` is, near each end
point, the linear function whose gradient is the horizontal velocity of the arc there, with the
sign that pushes the arc into its box, removes these tangencies (this is the construction of
`Canon.Lemmas.Tangle.TransversalEnds`).  At a common end point of the two factors of a product
the arc of one factor arrives where the arc of the other factor leaves, so one function `g`
pushes both factors into their boxes, and the sheared factors still have a product.

## Main definitions and results

* `TangleB.exists_linearField`: a smooth Lipschitz function that is a prescribed linear function
  of the horizontal coordinates near each of finitely many points.
* `TangleB.inSign`: the sign for which the velocity of an arc at an end point, multiplied by it,
  does not point out of the box.
* `TangleB.exists_isCarriedBy_shear`: small vertical shears by a function that pushes the arcs
  inwards carry the tangle, and make its ends transversal.
* `TangleB.IsProduct.exists_pushField_of_weight`: one function pushes both factors of a product
  into their boxes; the weight `θ` of the `y`-coordinate is `1` for tangles and `0` for framed
  tangles, whose framing vector `(0, -1, 0)` at the end points the shear must keep.
* `TangleB.IsProduct.exists_transversal`: the factors of a product and the product are fixed-end
  isotopic to tangles with transversal ends that form a product.
-/

open Set Filter Topology
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Functions that are linear near given points -/

/-- For finitely many points `E e` of space and pairs of numbers `U e` there is a smooth
Lipschitz function on space that vanishes at the points and whose derivative along a curve
through `E e` is the product of `U e` with the horizontal velocity of the curve: near `E e`
the function is `(U e).1 (x - x(e)) + (U e).2 (y - y(e))`. -/
theorem exists_linearField {ι : Type*} [Fintype ι] {E : ι → ℝ × ℝ × ℝ}
    (hE : Function.Injective E) (U : ι → ℝ × ℝ) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p q, |g p - g q| ≤ C * dist p q) ∧ (∀ e, g (E e) = 0) ∧
      ∀ e (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ), DifferentiableAt ℝ γ t → γ t = E e →
        deriv (fun s => g (γ s)) t = (U e).1 * (deriv γ t).1 + (U e).2 * (deriv γ t).2.1 := by
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_forall_le_dist_of_injective hE
  -- bump functions with disjoint supports around the points
  let φ : ∀ e, ContDiffBump (E e) := fun e => ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let ψx : ι → ℝ × ℝ × ℝ → ℝ := fun e p => φ e p * (p.1 - (E e).1)
  let ψy : ι → ℝ × ℝ × ℝ → ℝ := fun e p => φ e p * (p.2.1 - (E e).2.1)
  let g : ℝ × ℝ × ℝ → ℝ := fun p => ∑ e, ((U e).1 * ψx e p + (U e).2 * ψy e p)
  have hψx : ∀ e, ContDiff ℝ ∞ (ψx e) := fun e =>
    (φ e).contDiff.mul (contDiff_fst.sub contDiff_const)
  have hψy : ∀ e, ContDiff ℝ ∞ (ψy e) := fun e =>
    (φ e).contDiff.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
  -- near a point only its own piece is left
  have hlocal : ∀ e p, dist p (E e) < δ / 4 →
      g p = (U e).1 * (p.1 - (E e).1) + (U e).2 * (p.2.1 - (E e).2.1) := by
    intro e p hp
    have hone : φ e p = 1 := (φ e).one_of_mem_closedBall (Metric.mem_closedBall.2 hp.le)
    have hzero : ∀ e', e' ≠ e → φ e' p = 0 := by
      intro e' hne
      refine (φ e').zero_of_le_dist ?_
      have h2 := hsep e e' hne.symm
      have h3 := dist_triangle_left (E e) (E e') p
      change δ / 2 ≤ dist p (E e')
      linarith
    change ∑ e', ((U e').1 * ψx e' p + (U e').2 * ψy e' p) = _
    rw [Finset.sum_eq_single e]
    · change (U e).1 * (φ e p * (p.1 - (E e).1)) + (U e).2 * (φ e p * (p.2.1 - (E e).2.1)) = _
      rw [hone, one_mul, one_mul]
    · intro e' _ hne
      change (U e').1 * (φ e' p * (p.1 - (E e').1)) +
        (U e').2 * (φ e' p * (p.2.1 - (E e').2.1)) = 0
      rw [hzero e' hne]
      ring
    · exact fun h => absurd (Finset.mem_univ e) h
  refine ⟨g, ?_, ?_, fun e => ?_, fun e γ t hγ hγe => ?_⟩
  · exact ContDiff.sum fun e _ => (contDiff_const.mul (hψx e)).add (contDiff_const.mul (hψy e))
  · -- the Lipschitz bound
    have hLx : ∀ e, ∃ K : NNReal, LipschitzWith K (ψx e) := fun e =>
      ContDiff.lipschitzWith_of_hasCompactSupport (φ e).hasCompactSupport.mul_right (hψx e)
        (by simp)
    have hLy : ∀ e, ∃ K : NNReal, LipschitzWith K (ψy e) := fun e =>
      ContDiff.lipschitzWith_of_hasCompactSupport (φ e).hasCompactSupport.mul_right (hψy e)
        (by simp)
    choose Kx hKx using hLx
    choose Ky hKy using hLy
    refine ⟨∑ e, (|(U e).1| * Kx e + |(U e).2| * Ky e),
      Finset.sum_nonneg fun e _ => add_nonneg (mul_nonneg (abs_nonneg _) (Kx e).2)
        (mul_nonneg (abs_nonneg _) (Ky e).2), fun p q => ?_⟩
    have hterm : ∀ e, |((U e).1 * ψx e p + (U e).2 * ψy e p) -
        ((U e).1 * ψx e q + (U e).2 * ψy e q)| ≤
        (|(U e).1| * Kx e + |(U e).2| * Ky e) * dist p q := by
      intro e
      have hx : |ψx e p - ψx e q| ≤ Kx e * dist p q := by
        rw [← Real.dist_eq]
        exact (hKx e).dist_le_mul p q
      have hy : |ψy e p - ψy e q| ≤ Ky e * dist p q := by
        rw [← Real.dist_eq]
        exact (hKy e).dist_le_mul p q
      have e1 : ((U e).1 * ψx e p + (U e).2 * ψy e p) -
          ((U e).1 * ψx e q + (U e).2 * ψy e q) =
          (U e).1 * (ψx e p - ψx e q) + (U e).2 * (ψy e p - ψy e q) := by
        ring
      rw [e1]
      calc |(U e).1 * (ψx e p - ψx e q) + (U e).2 * (ψy e p - ψy e q)|
          ≤ |(U e).1 * (ψx e p - ψx e q)| + |(U e).2 * (ψy e p - ψy e q)| :=
            abs_add_le _ _
        _ = |(U e).1| * |ψx e p - ψx e q| + |(U e).2| * |ψy e p - ψy e q| := by
            rw [abs_mul, abs_mul]
        _ ≤ |(U e).1| * (Kx e * dist p q) + |(U e).2| * (Ky e * dist p q) :=
            add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
        _ = (|(U e).1| * Kx e + |(U e).2| * Ky e) * dist p q := by ring
    calc |g p - g q|
        = |∑ e, (((U e).1 * ψx e p + (U e).2 * ψy e p) -
            ((U e).1 * ψx e q + (U e).2 * ψy e q))| := by
          rw [Finset.sum_sub_distrib]
      _ ≤ ∑ e, |((U e).1 * ψx e p + (U e).2 * ψy e p) -
            ((U e).1 * ψx e q + (U e).2 * ψy e q)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e, (|(U e).1| * Kx e + |(U e).2| * Ky e) * dist p q :=
          Finset.sum_le_sum fun e _ => hterm e
      _ = (∑ e, (|(U e).1| * Kx e + |(U e).2| * Ky e)) * dist p q := by rw [Finset.sum_mul]
  · rw [hlocal e (E e) (by rw [dist_self]; positivity), sub_self, sub_self]
    ring
  · have hd : HasDerivAt γ (deriv γ t) t := hγ.hasDerivAt
    obtain ⟨hx, hy, -⟩ := hasDerivAt_coords hd
    have hnear : ∀ᶠ s in 𝓝 t, dist (γ s) (E e) < δ / 4 := by
      have := hd.continuousAt.eventually_mem
        (Metric.ball_mem_nhds (γ t) (by positivity : 0 < δ / 4))
      rw [hγe] at this
      exact this
    have heq : (fun s => g (γ s)) =ᶠ[𝓝 t] fun s =>
        (U e).1 * ((γ s).1 - (E e).1) + (U e).2 * ((γ s).2.1 - (E e).2.1) :=
      hnear.mono fun s hs => hlocal e _ hs
    have hd' : HasDerivAt (fun s => (U e).1 * ((γ s).1 - (E e).1) +
        (U e).2 * ((γ s).2.1 - (E e).2.1))
        ((U e).1 * (deriv γ t).1 + (U e).2 * (deriv γ t).2.1) t :=
      ((hx.sub_const _).const_mul _).add ((hy.sub_const _).const_mul _)
    rw [heq.deriv_eq, hd'.deriv]

/-! ### Shears that push the arcs into the box -/

open Classical in
/-- The inward sign at an end point of an arc: `1` at an initial point on the bottom face and at
a final point on the top face, `-1` at an initial point on the top face and at a final point on
the bottom face.  The derivative of the height along the arc at the end point, multiplied by
this sign, is nonnegative. -/
noncomputable def inSign (S : TangleB a c) (e : Fin a × Bool) : ℝ :=
  (if (S.endPoint e).2.2 = 0 then 1 else -1) * (if e.2 then -1 else 1)

/-- The inward sign is `1` or `-1`. -/
theorem inSign_mul_self (S : TangleB a c) (e : Fin a × Bool) : S.inSign e * S.inSign e = 1 := by
  unfold inSign
  split_ifs <;> norm_num

/-- The inward sign at an initial point on the bottom face is `1`. -/
theorem inSign_false_of_bot (S : TangleB a c) {i : Fin a} (h : (S.arc i 0).2.2 = 0) :
    S.inSign (i, false) = 1 := by
  simp [inSign, endPoint, h]

/-- The inward sign at an initial point on the top face is `-1`. -/
theorem inSign_false_of_top (S : TangleB a c) {i : Fin a} (h : (S.arc i 0).2.2 = S.height) :
    S.inSign (i, false) = -1 := by
  simp [inSign, endPoint, h, S.height_pos.ne']

/-- The inward sign at a final point on the bottom face is `-1`. -/
theorem inSign_true_of_bot (S : TangleB a c) {i : Fin a} (h : (S.arc i 1).2.2 = 0) :
    S.inSign (i, true) = -1 := by
  simp [inSign, endPoint, h]

/-- The inward sign at a final point on the top face is `1`. -/
theorem inSign_true_of_top (S : TangleB a c) {i : Fin a} (h : (S.arc i 1).2.2 = S.height) :
    S.inSign (i, true) = 1 := by
  simp [inSign, endPoint, h, S.height_pos.ne']

/-- **Small vertical shears that push the arcs inwards carry a tangle.**  Let `g` be a smooth
Lipschitz function on space that vanishes at the end points of the arcs of `S` and whose
derivative along each arc at an end point, multiplied by the inward sign, is nonnegative, and
positive if the arc is tangent to the face there.  Then for all small `l > 0` the shears
`(x, y, z) ↦ (x, y, z + u l g (x, y, z))`, `0 ≤ u ≤ 1`, carry `S`, and the vertical velocity of
the sheared arcs for `u = 1` does not vanish at the end points. -/
theorem exists_isCarriedBy_shear (S : TangleB a c) {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ p q, |g p - g q| ≤ C * dist p q)
    (h0 : ∀ e, g (S.endPoint e) = 0)
    (hD : ∀ e : Fin a × Bool,
      0 ≤ S.inSign e * deriv (fun t => g (S.arc e.1 t)) (if e.2 then 1 else 0) ∧
      ((deriv (S.arc e.1) (if e.2 then 1 else 0)).2.2 = 0 →
        0 < S.inSign e * deriv (fun t => g (S.arc e.1 t)) (if e.2 then 1 else 0))) :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l ∈ Ioc 0 l₀,
      (∀ u ∈ Icc (0 : ℝ) 1, S.IsCarriedBy fun p => (p.1, p.2.1, p.2.2 + u * l * g p)) ∧
      ∀ e : Fin a × Bool, (deriv (S.arc e.1) (if e.2 then 1 else 0)).2.2 +
        l * deriv (fun t => g (S.arc e.1 t)) (if e.2 then 1 else 0) ≠ 0 := by
  have hg0 : ∀ i, g (S.arc i 0) = 0 := fun i => h0 (i, false)
  have hg1 : ∀ i, g (S.arc i 1) = 0 := fun i => h0 (i, true)
  have hD0 : ∀ i, 0 ≤ S.inSign (i, false) * deriv (fun t => g (S.arc i t)) 0 ∧
      ((deriv (S.arc i) 0).2.2 = 0 →
        0 < S.inSign (i, false) * deriv (fun t => g (S.arc i t)) 0) := fun i => hD (i, false)
  have hD1 : ∀ i, 0 ≤ S.inSign (i, true) * deriv (fun t => g (S.arc i t)) 1 ∧
      ((deriv (S.arc i) 1).2.2 = 0 →
        0 < S.inSign (i, true) * deriv (fun t => g (S.arc i t)) 1) := fun i => hD (i, true)
  -- smoothness of the heights and of the push along the components
  have hzA : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (S.arc i t).2.2 := fun i =>
    (contDiff_snd.comp contDiff_snd).comp (S.arc_contDiff i)
  have hβA : ∀ i, ContDiff ℝ ∞ fun t : ℝ => g (S.arc i t) := fun i =>
    hg.comp (S.arc_contDiff i)
  have hzC : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (S.circle j t).2.2 := fun j =>
    (contDiff_snd.comp contDiff_snd).comp (S.circle_contDiff j)
  have hβC : ∀ j, ContDiff ℝ ∞ fun t : ℝ => g (S.circle j t) := fun j =>
    hg.comp (S.circle_contDiff j)
  have hrev : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.2 := contDiff_const.sub contDiff_snd
  have hvel : ∀ i t, HasDerivAt (S.arc i) (deriv (S.arc i) t) t := fun i t =>
    (((S.arc_contDiff i).differentiable (by simp)) t).hasDerivAt
  have hzd : ∀ i t, deriv (fun τ => (S.arc i τ).2.2) t = (deriv (S.arc i) t).2.2 :=
    fun i t => (hasDerivAt_coords (hvel i t)).2.2.deriv
  have r1 : ∀ i, deriv (fun t => (S.arc i (1 - t)).2.2) 0 = -(deriv (S.arc i) 1).2.2 := by
    intro i
    have := deriv_comp_const_sub (f := fun τ => (S.arc i τ).2.2) (a := 1) (x := 0)
    rw [this, sub_zero, hzd]
  have r2 : ∀ i, deriv (fun t => g (S.arc i (1 - t))) 0 =
      -deriv (fun t => g (S.arc i t)) 1 := by
    intro i
    have := deriv_comp_const_sub (f := fun τ => g (S.arc i τ)) (a := 1) (x := 0)
    rw [this, sub_zero]
  -- the initial halves of the arcs
  have hstart : ∀ i, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2), 0 < (S.arc i t).2.2 + l * g (S.arc i t) ∧
        (S.arc i t).2.2 + l * g (S.arc i t) < S.height) ∧
      deriv (fun t => (S.arc i t).2.2) 0 + l * deriv (fun t => g (S.arc i t)) 0 ≠ 0 := by
    intro i
    obtain ⟨l₀, hl₀, H⟩ := exists_pos_forall_mem_Ioo_add_mul
      (z := fun _ t => (S.arc i t).2.2) (β := fun _ t => g (S.arc i t))
      (h := S.height) ((hzA i).comp contDiff_snd) ((hβA i).comp contDiff_snd)
      (fun s hs t ht => by
        have hb := S.arc_mem_openBox i t ⟨ht.1, by linarith [ht.2]⟩
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
      S.height_pos (fun s hs => hg0 i) (by
        rcases (S.arc_zero_mem i).2.2.2 with hb | ht
        · have hs := S.inSign_false_of_bot hb
          have hd := hD0 i
          rw [hs, one_mul] at hd
          refine Or.inl fun s hs => ⟨hb, hd.1, fun hz0 => ?_⟩
          beta_reduce at hz0
          rw [hzd] at hz0
          exact hd.2 hz0
        · have hs := S.inSign_false_of_top ht
          have hd := hD0 i
          rw [hs] at hd
          refine Or.inr fun s hs => ⟨ht, by linarith [hd.1], fun hz0 => ?_⟩
          beta_reduce at hz0
          rw [hzd] at hz0
          linarith [hd.2 hz0])
    filter_upwards [Ioc_mem_nhdsGT hl₀] with l hl using H l hl 0 ⟨le_rfl, zero_le_one⟩
  -- the final halves of the arcs
  have hfinal : ∀ i, ∀ᶠ l in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        0 < (S.arc i (1 - t)).2.2 + l * g (S.arc i (1 - t)) ∧
          (S.arc i (1 - t)).2.2 + l * g (S.arc i (1 - t)) < S.height) ∧
      deriv (fun t => (S.arc i (1 - t)).2.2) 0 +
        l * deriv (fun t => g (S.arc i (1 - t))) 0 ≠ 0 := by
    intro i
    obtain ⟨l₀, hl₀, H⟩ := exists_pos_forall_mem_Ioo_add_mul
      (z := fun _ t => (S.arc i (1 - t)).2.2) (β := fun _ t => g (S.arc i (1 - t)))
      (h := S.height) ((hzA i).comp hrev) ((hβA i).comp hrev) (fun s hs t ht => by
        have hb := S.arc_mem_openBox i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩)
      S.height_pos (fun s hs => by rw [sub_zero]; exact hg1 i) (by
        rcases (S.arc_one_mem i).2.2.2 with hb | ht
        · have hs := S.inSign_true_of_bot hb
          have hd := hD1 i
          rw [hs] at hd
          refine Or.inl fun s hs => ⟨by rw [sub_zero]; exact hb, ?_, fun hz0 => ?_⟩
          · rw [r2]
            linarith [hd.1]
          · beta_reduce at hz0 ⊢
            rw [r1, neg_eq_zero] at hz0
            rw [r2]
            linarith [hd.2 hz0]
        · have hs := S.inSign_true_of_top ht
          have hd := hD1 i
          rw [hs, one_mul] at hd
          refine Or.inr fun s hs => ⟨by rw [sub_zero]; exact ht, ?_, fun hz0 => ?_⟩
          · rw [r2]
            linarith [hd.1]
          · beta_reduce at hz0 ⊢
            rw [r1, neg_eq_zero] at hz0
            rw [r2]
            linarith [hd.2 hz0])
    filter_upwards [Ioc_mem_nhdsGT hl₀] with l hl using H l hl 0 ⟨le_rfl, zero_le_one⟩
  -- the closed curves
  have hcirc : ∀ j, ∀ᶠ l in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (S.circle j t).2.2 + l * g (S.circle j t) ∧
        (S.circle j t).2.2 + l * g (S.circle j t) < S.height := by
    intro j
    have hpos : ∀ t : ℝ, 0 < (S.circle j t).2.2 := fun t =>
      (S.circle_mem_openBox j t).2.2.2.2.1
    have hlt : ∀ t : ℝ, 0 < S.height - (S.circle j t).2.2 := fun t => by
      have := (S.circle_mem_openBox j t).2.2.2.2.2
      linarith
    obtain ⟨l₁, hl₁, H₁⟩ := exists_pos_forall_add_mul_pos_of_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (Z := fun t : ℝ => (S.circle j t).2.2) (B := fun t : ℝ => g (S.circle j t))
      (hzC j).continuous (hβC j).continuous (fun t _ => (hpos t).le)
      (fun t _ h0 => absurd h0 (hpos t).ne')
    obtain ⟨l₂, hl₂, H₂⟩ := exists_pos_forall_add_mul_pos_of_isCompact
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      (Z := fun t : ℝ => S.height - (S.circle j t).2.2) (B := fun t : ℝ => -g (S.circle j t))
      (continuous_const.sub (hzC j).continuous) (hβC j).continuous.neg
      (fun t _ => (hlt t).le) (fun t _ h0 => absurd h0 (hlt t).ne')
    filter_upwards [Ioc_mem_nhdsGT (lt_min hl₁ hl₂)] with l hl t ht
    have a1 := H₁ l ⟨hl.1, hl.2.trans (min_le_left _ _)⟩ t ht
    have a2 := H₂ l ⟨hl.1, hl.2.trans (min_le_right _ _)⟩ t ht
    exact ⟨a1, by linarith⟩
  -- the size of the push
  have hsmall : ∀ᶠ l in 𝓝[>] (0 : ℝ), l * C < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (C + 1) by positivity)] with l hl
    have h2 := hl.2
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [hl.1]
  obtain ⟨l₀, hl₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((eventually_all.2 hstart).and
    ((eventually_all.2 hfinal).and ((eventually_all.2 hcirc).and hsmall)))
  refine ⟨l₀, hl₀, fun l hl => ?_⟩
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hsub hl
  have hlpos : 0 < l := hl.1
  refine ⟨fun u hu => ?_, ?_⟩
  · have hk0 : 0 ≤ u * l := mul_nonneg hu.1 hlpos.le
    have hkC : u * l * C < 1 := by nlinarith [mul_nonneg hlpos.le hC0, hu.2]
    have hconv : ∀ {x y : ℝ}, 0 < x ∧ x < S.height → 0 < x + l * y ∧ x + l * y < S.height →
        0 < x + u * l * y ∧ x + u * l * y < S.height := by
      intro x y hx hy
      have := (convex_Ioo 0 S.height).add_smul_sub_mem (show x ∈ Ioo 0 S.height from hx)
        (show x + l * y ∈ Ioo 0 S.height from hy) hu
      have e : x + u • (x + l * y - x) = x + u * l * y := by rw [smul_eq_mul]; ring
      rw [e] at this
      exact this
    have harc : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (S.arc i t).2.2 + u * l * g (S.arc i t) ∧
        (S.arc i t).2.2 + u * l * g (S.arc i t) < S.height := by
      intro i t ht
      have hb := S.arc_mem_openBox i t ht
      refine hconv ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩ ?_
      rcases le_or_gt t (1 / 2) with h | h
      · exact (hl1 i).1 t ⟨ht.1, h⟩
      · have := (hl2 i).1 (1 - t) ⟨by linarith [ht.2], by linarith⟩
        rwa [sub_sub_cancel] at this
    have hcircle : ∀ j t, 0 < (S.circle j t).2.2 + u * l * g (S.circle j t) ∧
        (S.circle j t).2.2 + u * l * g (S.circle j t) < S.height := by
      intro j t
      have hb := S.circle_mem_openBox j t
      refine hconv ⟨hb.2.2.2.2.1, hb.2.2.2.2.2⟩ ?_
      have e : S.circle j t = S.circle j (Int.fract t) := by
        conv_lhs => rw [← Int.fract_add_floor t]
        exact S.circle_add_int j _ _
      rw [e]
      exact hl3 j _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have hlip : ∀ p q, |u * l * g p - u * l * g q| ≤ u * l * C * dist p q := by
      intro p q
      rw [← mul_sub, abs_mul, abs_of_nonneg hk0]
      calc u * l * |g p - g q| ≤ u * l * (C * dist p q) :=
            mul_le_mul_of_nonneg_left (hC p q) hk0
        _ = u * l * C * dist p q := by ring
    have hΨs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + u * l * g p) :=
      contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).add (contDiff_const.mul hg)))
    obtain ⟨P, hPw, hPh, hPa, hPc⟩ := exists_shear S (k := fun p => u * l * g p)
      (contDiff_const.mul hg) (mul_nonneg hk0 hC0) hkC hlip harc hcircle
      (fun i => by rw [hg0 i, mul_zero]) (fun i => by rw [hg1 i, mul_zero])
    have hchain : ∀ {γ : ℝ → ℝ × ℝ × ℝ} (_ : ContDiff ℝ ∞ γ) (t : ℝ),
        deriv (fun s => (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + u * l * g p)) (γ s)) t =
          fderiv ℝ (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + u * l * g p)) (γ t)
            (deriv γ t) := by
      intro γ hγ t
      have h1 : HasDerivAt γ (deriv γ t) t := ((hγ.differentiable (by simp)) t).hasDerivAt
      exact (((hΨs.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t h1).deriv
    refine ⟨hΨs, fun p _ q _ hpq => ?_, fun q hq => ?_, fun p hp hbox => ?_, fun i => ?_,
      fun i => ?_⟩
    · obtain ⟨e1, e23⟩ := Prod.mk.inj hpq
      obtain ⟨e2, e3⟩ := Prod.mk.inj e23
      have hd : dist p q = |p.2.2 - q.2.2| := by
        rw [Prod.dist_eq, Prod.dist_eq, e1, e2, dist_self, dist_self, Real.dist_eq]
        simp
      have h3 := hlip p q
      rw [hd] at h3
      have h4 : |p.2.2 - q.2.2| = |u * l * g p - u * l * g q| := by
        rw [show p.2.2 - q.2.2 = -(u * l * g p - u * l * g q) by linarith, abs_neg]
      have h5 : |p.2.2 - q.2.2| = 0 := by nlinarith [abs_nonneg (p.2.2 - q.2.2)]
      have e3' : p.2.2 = q.2.2 := sub_eq_zero.1 (abs_eq_zero.1 h5)
      exact Prod.ext e1 (Prod.ext e2 e3')
    · rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, hk, rfl⟩
      · rw [map_smul]
        refine smul_ne_zero hk.ne' ?_
        have h1 := P.arc_deriv_ne_zero i t ht
        have e : P.arc i = fun s => (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + u * l * g p))
            (S.arc i s) := funext (hPa i)
        rw [e, hchain (S.arc_contDiff i)] at h1
        exact h1
      · rw [map_smul]
        refine smul_ne_zero hk.ne' ?_
        have h1 := P.circle_deriv_ne_zero j t
        have e : P.circle j = fun s => (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 + u * l * g p))
            (S.circle j s) := funext (hPc j)
        rw [e, hchain (S.circle_contDiff j)] at h1
        exact h1
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        rcases ht.1.eq_or_lt with h0' | h0'
        · exfalso
          rw [← h0'] at b5 b6
          rcases (S.arc_zero_mem i).2.2.2 with hz | hz <;> linarith
        · rcases ht.2.eq_or_lt with h1' | h1'
          · exfalso
            rw [h1'] at b5 b6
            rcases (S.arc_one_mem i).2.2.2 with hz | hz <;> linarith
          · exact ⟨b1, b2, b3, b4, (harc i t ⟨h0', h1'⟩).1, (harc i t ⟨h0', h1'⟩).2⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨b1, b2, b3, b4, (hcircle j t).1, (hcircle j t).2⟩
    · show ((S.arc i 0).1, (S.arc i 0).2.1, (S.arc i 0).2.2 + u * l * g (S.arc i 0)) = S.arc i 0
      rw [hg0 i, mul_zero, add_zero]
    · show ((S.arc i 1).1, (S.arc i 1).2.1, (S.arc i 1).2.2 + u * l * g (S.arc i 1)) = S.arc i 1
      rw [hg1 i, mul_zero, add_zero]
  · rintro ⟨i, b⟩
    cases b
    · have := (hl1 i).2
      rw [hzd] at this
      exact this
    · have := (hl2 i).2
      rw [r1, r2] at this
      intro hzero
      apply this
      show -(deriv (S.arc i) 1).2.2 + l * -deriv (fun t => g (S.arc i t)) 1 = 0
      have hzero' : (deriv (S.arc i) 1).2.2 + l * deriv (fun t => g (S.arc i t)) 1 = 0 := hzero
      linarith

/-- The vertical velocity of an arc of the image of a tangle under a map that changes the
heights by `l G`. -/
theorem IsCarriedBy.deriv_image_arc_snd_snd {S : TangleB a c} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hc : S.IsCarriedBy Φ) {G : ℝ × ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) {l : ℝ}
    (hΦ : ∀ p, (Φ p).2.2 = p.2.2 + l * G p) (i : Fin a) (τ : ℝ) :
    (deriv (hc.image.arc i) τ).2.2 =
      (deriv (S.arc i) τ).2.2 + l * deriv (fun t => G (S.arc i t)) τ := by
  have h1 : HasDerivAt (hc.image.arc i) (deriv (hc.image.arc i) τ) τ :=
    (((hc.image.arc_contDiff i).differentiable (by simp)) τ).hasDerivAt
  have h2 : HasDerivAt (S.arc i) (deriv (S.arc i) τ) τ :=
    (((S.arc_contDiff i).differentiable (by simp)) τ).hasDerivAt
  have h3 : HasDerivAt (fun t => G (S.arc i t)) (deriv (fun t => G (S.arc i t)) τ) τ :=
    (((hG.comp (S.arc_contDiff i)).differentiable (by simp)) τ).hasDerivAt
  have e : (fun t => (hc.image.arc i t).2.2) = fun t => (S.arc i t).2.2 + l * G (S.arc i t) :=
    funext fun t => hΦ _
  have h4 := (hasDerivAt_coords h1).2.2
  rw [e] at h4
  exact h4.unique ((hasDerivAt_coords h2).2.2.add (h3.const_mul l))

/-! ### The factors of a product -/

section Product

variable {a₁ c₁ a₂ c₂ : ℕ} {S₁ : TangleB a₁ c₁} {S₂ : TangleB a₂ c₂} {T : TangleB a c}

/-- **A push field for the two factors of a product, with a weight.**  For every number `θ`
there is a smooth Lipschitz function `g` on space that vanishes at the end points of the lower
factor and, moved down by the height of the lower factor, at those of the upper factor, and
that is, near each of these points, up to a positive factor and the inward sign of the arc `α`
that ends there, the linear function `x'(α) x + θ y'(α) y` of the horizontal coordinates, where
`(x'(α), y'(α))` is the horizontal velocity of `α` at the end point: this is the derivative of
`g` along every curve through the point.  At a common end point of the two factors one arc
arrives and the other leaves, in the same direction, so that one function serves both. -/
theorem IsProduct.exists_pushField_of_weight (h : IsProduct S₁ S₂ T) (θ : ℝ) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p q, |g p - g q| ≤ C * dist p q) ∧
      (∀ e, g (S₂.endPoint e) = 0) ∧
      (∀ (e : Fin a₂ × Bool) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ), DifferentiableAt ℝ γ t →
        γ t = S₂.endPoint e → ∃ k : ℝ, 0 < k ∧
          S₂.inSign e * deriv (fun s => g (γ s)) t =
            k * ((deriv (S₂.arc e.1) (if e.2 then 1 else 0)).1 * (deriv γ t).1 +
              θ * ((deriv (S₂.arc e.1) (if e.2 then 1 else 0)).2.1 * (deriv γ t).2.1))) ∧
      (∀ e, g (S₁.endPoint e + (0, 0, S₂.height)) = 0) ∧
      ∀ (e : Fin a₁ × Bool) (γ : ℝ → ℝ × ℝ × ℝ) (t : ℝ), DifferentiableAt ℝ γ t →
        γ t = S₁.endPoint e + (0, 0, S₂.height) → ∃ k : ℝ, 0 < k ∧
          S₁.inSign e * deriv (fun s => g (γ s)) t =
            k * ((deriv (S₁.arc e.1) (if e.2 then 1 else 0)).1 * (deriv γ t).1 +
              θ * ((deriv (S₁.arc e.1) (if e.2 then 1 else 0)).2.1 * (deriv γ t).2.1)) := by
  classical
  have hp₁ := S₁.height_pos
  have hp₂ := S₂.height_pos
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ × ℝ, v = (0, 0, S₂.height) := ⟨_, rfl⟩
  have hvz : ∀ p : ℝ × ℝ × ℝ, (p + v).2.2 = p.2.2 + S₂.height := fun p => by rw [hv]; rfl
  -- the velocities at the end points
  obtain ⟨V₂, hV₂⟩ : ∃ V₂ : Fin a₂ × Bool → ℝ × ℝ × ℝ,
      ∀ e, V₂ e = deriv (S₂.arc e.1) (if e.2 then 1 else 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Fin a₁ × Bool → ℝ × ℝ × ℝ,
      ∀ e, V₁ e = deriv (S₁.arc e.1) (if e.2 then 1 else 0) := ⟨_, fun _ => rfl⟩
  have hτ : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hmem₂ : ∀ e, (S₂.endPoint e, V₂ e) ∈ S₂.orientedCarrier := fun e => by
    have := S₂.mem_orientedCarrier_arc e.1 (hτ e.2) one_pos
    rw [one_smul] at this
    rw [hV₂]
    exact this
  have hmem₁ : ∀ e, (S₁.endPoint e, V₁ e) ∈ S₁.orientedCarrier := fun e => by
    have := S₁.mem_orientedCarrier_arc e.1 (hτ e.2) one_pos
    rw [one_smul] at this
    rw [hV₁]
    exact this
  -- the points: the end points of the lower factor, and the upper end points of the upper one
  obtain ⟨E, hEl, hEr⟩ : ∃ E : (Fin a₂ × Bool) ⊕
      {e : Fin a₁ × Bool // (S₁.endPoint e).2.2 = S₁.height} → ℝ × ℝ × ℝ,
      (∀ e, E (Sum.inl e) = S₂.endPoint e) ∧ ∀ e, E (Sum.inr e) = S₁.endPoint e.1 + v :=
    ⟨Sum.elim S₂.endPoint fun e => S₁.endPoint e.1 + v, fun _ => rfl, fun _ => rfl⟩
  have hE : Function.Injective E := by
    rintro (e | e) (e' | e') hee
    · rw [hEl, hEl] at hee
      rw [S₂.endPoint_injective hee]
    · exfalso
      rw [hEl, hEr] at hee
      have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hee
      simp only [hvz, e'.2] at h1
      rcases (S₂.endPoint_mem_endLines e).2.2.2 with h2 | h2 <;> linarith
    · exfalso
      rw [hEl, hEr] at hee
      have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hee
      simp only [hvz, e.2] at h1
      rcases (S₂.endPoint_mem_endLines e').2.2.2 with h2 | h2 <;> linarith
    · rw [hEr, hEr] at hee
      rw [Subtype.ext (S₁.endPoint_injective (add_right_cancel hee))]
  obtain ⟨U, hUl, hUr⟩ : ∃ U : (Fin a₂ × Bool) ⊕
      {e : Fin a₁ × Bool // (S₁.endPoint e).2.2 = S₁.height} → ℝ × ℝ,
      (∀ e, U (Sum.inl e) = (S₂.inSign e * (V₂ e).1, θ * (S₂.inSign e * (V₂ e).2.1))) ∧
      ∀ e, U (Sum.inr e) =
        (S₁.inSign e.1 * (V₁ e.1).1, θ * (S₁.inSign e.1 * (V₁ e.1).2.1)) :=
    ⟨Sum.elim (fun e => (S₂.inSign e * (V₂ e).1, θ * (S₂.inSign e * (V₂ e).2.1)))
      fun e => (S₁.inSign e.1 * (V₁ e.1).1, θ * (S₁.inSign e.1 * (V₁ e.1).2.1)),
      fun _ => rfl, fun _ => rfl⟩
  obtain ⟨g, hg, hlip, hgE, hgD⟩ := exists_linearField hE U
  refine ⟨g, hg, hlip, fun e => by rw [← hEl]; exact hgE _, fun e γ t hγ hγt => ?_, fun e => ?_,
    fun e γ t hγ hγt => ?_⟩
  · refine ⟨1, one_pos, ?_⟩
    rw [hgD (Sum.inl e) γ t hγ (by rw [hEl]; exact hγt), hUl, ← hV₂]
    have := S₂.inSign_mul_self e
    linear_combination ((V₂ e).1 * (deriv γ t).1 + θ * ((V₂ e).2.1 * (deriv γ t).2.1)) * this
  · rw [← hv]
    rcases (S₁.endPoint_mem_endLines e).2.2.2 with hz | hz
    · obtain ⟨i', he₂⟩ := h.exists_endPoint_eq_add e.1 e.2 hz
      rw [← hv] at he₂
      rw [← he₂, ← hEl]
      exact hgE _
    · rw [← hEr ⟨e, hz⟩]
      exact hgE _
  · rw [← hv] at hγt
    rw [← hV₁]
    rcases (S₁.endPoint_mem_endLines e).2.2.2 with hz | hz
    · -- a lower end point of the upper factor: an end point of the lower factor
      obtain ⟨i, b⟩ := e
      obtain ⟨i', he₂⟩ := h.exists_endPoint_eq_add i b hz
      rw [← hv] at he₂
      have hD : deriv (fun s => g (γ s)) t =
          (U (Sum.inl (i', !b))).1 * (deriv γ t).1 + (U (Sum.inl (i', !b))).2 * (deriv γ t).2.1 :=
        hgD (Sum.inl (i', !b)) γ t hγ (by rw [hEl, he₂]; exact hγt)
      -- the two velocities at the common end point are positive multiples of each other
      obtain ⟨-, -, hy, -⟩ := S₁.endPoint_mem_endLines (i, b)
      have hp : S₁.endPoint (i, b) = ((S₁.endPoint (i, b)).1, 0, 0) :=
        Prod.ext rfl (Prod.ext hy hz)
      have hq : S₁.endPoint (i, b) + v = ((S₁.endPoint (i, b)).1, 0, S₂.height) := by
        rw [hp, hv]
        exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
      have m1 : (((S₁.endPoint (i, b)).1, 0, S₂.height), V₁ (i, b)) ∈ S₂.orientedCarrier :=
        (h.ends_iff _ _).1 (hp ▸ hmem₁ (i, b))
      have m2 : (((S₁.endPoint (i, b)).1, 0, S₂.height), V₂ (i', !b)) ∈ S₂.orientedCarrier := by
        rw [← hq, ← he₂]
        exact hmem₂ _
      obtain ⟨k, hk, ek⟩ := S₂.exists_pos_smul_eq_of_mem_orientedCarrier m2 m1
      have hsgn : S₁.inSign (i, b) * S₂.inSign (i', !b) = 1 := by
        have hz₂ : (S₂.endPoint (i', !b)).2.2 ≠ 0 := by
          rw [he₂, hvz, hz, zero_add]
          exact hp₂.ne'
        unfold inSign
        rw [if_pos hz, if_neg hz₂]
        cases b <;> simp
      have hk' : k⁻¹ * k = 1 := inv_mul_cancel₀ hk.ne'
      refine ⟨k⁻¹, inv_pos.2 hk, ?_⟩
      rw [hD, hUl, ek]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination ((V₂ (i', !b)).1 * (deriv γ t).1 +
        θ * ((V₂ (i', !b)).2.1 * (deriv γ t).2.1)) * hsgn -
        ((V₂ (i', !b)).1 * (deriv γ t).1 + θ * ((V₂ (i', !b)).2.1 * (deriv γ t).2.1)) * hk'
    · -- an upper end point of the upper factor
      refine ⟨1, one_pos, ?_⟩
      rw [hgD (Sum.inr ⟨e, hz⟩) γ t hγ (by rw [hEr]; exact hγt), hUr]
      have := S₁.inSign_mul_self e
      linear_combination ((V₁ e).1 * (deriv γ t).1 + θ * ((V₁ e).2.1 * (deriv γ t).2.1)) * this

/-- **A push field for the two factors of a product.**  There is a smooth Lipschitz function `g`
on space that vanishes at the end points of the lower factor and, moved down by the height of
the lower factor, at those of the upper factor, and whose derivative along every arc of either
factor at an end point, multiplied by the inward sign, is nonnegative, and positive if the arc
is tangent to the face there.  At a common end point of the two factors one arc arrives and the
other leaves, in the same direction, so that the function that pushes the lower factor into its
box pushes the upper factor into its box. -/
theorem IsProduct.exists_pushField (h : IsProduct S₁ S₂ T) :
    ∃ g : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ g ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p q, |g p - g q| ≤ C * dist p q) ∧
      (∀ e, g (S₂.endPoint e) = 0) ∧
      (∀ e : Fin a₂ × Bool,
        0 ≤ S₂.inSign e * deriv (fun t => g (S₂.arc e.1 t)) (if e.2 then 1 else 0) ∧
        ((deriv (S₂.arc e.1) (if e.2 then 1 else 0)).2.2 = 0 →
          0 < S₂.inSign e * deriv (fun t => g (S₂.arc e.1 t)) (if e.2 then 1 else 0))) ∧
      (∀ e, g (S₁.endPoint e + (0, 0, S₂.height)) = 0) ∧
      ∀ e : Fin a₁ × Bool,
        0 ≤ S₁.inSign e *
          deriv (fun t => g (S₁.arc e.1 t + (0, 0, S₂.height))) (if e.2 then 1 else 0) ∧
        ((deriv (S₁.arc e.1) (if e.2 then 1 else 0)).2.2 = 0 →
          0 < S₁.inSign e *
            deriv (fun t => g (S₁.arc e.1 t + (0, 0, S₂.height))) (if e.2 then 1 else 0)) := by
  obtain ⟨g, hg, hlip, hz₂, hD₂, hz₁, hD₁⟩ := h.exists_pushField_of_weight 1
  have hτ : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hsq : ∀ w : ℝ × ℝ × ℝ, 0 ≤ w.1 * w.1 + 1 * (w.2.1 * w.2.1) := fun w => by
    rw [one_mul]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hsqpos : ∀ w : ℝ × ℝ × ℝ, w ≠ 0 → w.2.2 = 0 → 0 < w.1 * w.1 + 1 * (w.2.1 * w.2.1) := by
    intro w hw hz
    have := sq_add_sq_pos_of_ne_zero hw hz
    nlinarith
  refine ⟨g, hg, hlip, hz₂, fun e => ?_, hz₁, fun e => ?_⟩
  · obtain ⟨k, hk, hkd⟩ := hD₂ e (S₂.arc e.1) _
      ((S₂.arc_contDiff e.1).differentiable (by simp)).differentiableAt rfl
    rw [hkd]
    exact ⟨mul_nonneg hk.le (hsq _), fun hz =>
      mul_pos hk (hsqpos _ (S₂.arc_deriv_ne_zero e.1 _ (hτ e.2)) hz)⟩
  · obtain ⟨k, hk, hkd⟩ := hD₁ e (fun t => S₁.arc e.1 t + (0, 0, S₂.height)) _
      ((((S₁.arc_contDiff e.1).differentiable (by simp)).differentiableAt).add_const _) rfl
    have hderiv : deriv (fun t => S₁.arc e.1 t + (0, 0, S₂.height)) (if e.2 then 1 else 0) =
        deriv (S₁.arc e.1) (if e.2 then 1 else 0) := deriv_add_const _
    rw [hderiv] at hkd
    rw [hkd]
    exact ⟨mul_nonneg hk.le (hsq _), fun hz =>
      mul_pos hk (hsqpos _ (S₁.arc_deriv_ne_zero e.1 _ (hτ e.2)) hz)⟩

/-- **The factors of a product can be made transversal to the faces together.**  Let `T` be a
product of `S₁` and `S₂`.  Then `S₁`, `S₂` and `T` are fixed-end isotopic to tangles `S₁'`, `S₂'`
and `T'` such that `T'` is a product of `S₁'` and `S₂'` and no arc of `S₁'` or `S₂'` is tangent,
at an end point, to the face of the box on which it ends. -/
theorem IsProduct.exists_transversal (h : IsProduct S₁ S₂ T) :
    ∃ (S₁' : TangleB a₁ c₁) (S₂' : TangleB a₂ c₂) (T' : TangleB a c),
      S₁.FixedEndIsotopic S₁' ∧ S₂.FixedEndIsotopic S₂' ∧ T.FixedEndIsotopic T' ∧
      IsProduct S₁' S₂' T' ∧
      (∀ i, (deriv (S₁'.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₁'.arc i) 1).2.2 ≠ 0) ∧
      ∀ i, (deriv (S₂'.arc i) 0).2.2 ≠ 0 ∧ (deriv (S₂'.arc i) 1).2.2 ≠ 0 := by
  obtain ⟨g, hg, ⟨C, hC0, hC⟩, hz₂, hD₂, hz₁, hD₁⟩ := h.exists_pushField
  have hg₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => g (p + (0, 0, S₂.height)) :=
    hg.comp (contDiff_id.add contDiff_const)
  obtain ⟨l₂, hl₂, hS₂⟩ := exists_isCarriedBy_shear S₂ hg hC0 hC hz₂ hD₂
  obtain ⟨l₁, hl₁, hS₁⟩ := exists_isCarriedBy_shear S₁ hg₁ hC0
    (fun p q => by
      have := hC (p + (0, 0, S₂.height)) (q + (0, 0, S₂.height))
      rwa [dist_add_right] at this) hz₁ hD₁
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = min l₁ l₂ := ⟨_, rfl⟩
  have hlm₁ : l ∈ Ioc 0 l₁ := ⟨hl ▸ lt_min hl₁ hl₂, hl ▸ min_le_left _ _⟩
  have hlm₂ : l ∈ Ioc 0 l₂ := ⟨hl ▸ lt_min hl₁ hl₂, hl ▸ min_le_right _ _⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ∀ u p, H u p = (p.1, p.2.1, p.2.2 + u * l * g p) := ⟨_, fun _ _ => rfl⟩
  have hHs : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2 := by
    have e : (fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) =
        fun p : ℝ × (ℝ × ℝ × ℝ) => (p.2.1, p.2.2.1, p.2.2.2 + p.1 * l * g p.2) :=
      funext fun p => hH _ _
    rw [e]
    exact (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add
          ((contDiff_fst.mul contDiff_const).mul (hg.comp contDiff_snd))))
  have hH0 : ∀ p, H 0 p = p := fun p => by
    rw [hH]
    simp
  have hc₂ : ∀ u ∈ Icc (0 : ℝ) 1, S₂.IsCarriedBy (H u) := fun u hu => by
    have e : H u = fun p => (p.1, p.2.1, p.2.2 + u * l * g p) := funext fun p => hH u p
    rw [e]
    exact (hS₂ l hlm₂).1 u hu
  have hconj : ∀ u p, H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height) =
      (p.1, p.2.1, p.2.2 + u * l * g (p + (0, 0, S₂.height))) := by
    intro u p
    rw [hH]
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    show (p + (0, 0, S₂.height)).2.2 + u * l * g (p + (0, 0, S₂.height)) - S₂.height = _
    have : (p + (0, 0, S₂.height)).2.2 = p.2.2 + S₂.height := rfl
    rw [this]
    ring
  have hc₁ : ∀ u ∈ Icc (0 : ℝ) 1,
      S₁.IsCarriedBy fun p => H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height) := fun u hu => by
    have e : (fun p => H u (p + (0, 0, S₂.height)) - (0, 0, S₂.height)) =
        fun p => (p.1, p.2.1, p.2.2 + u * l * g (p + (0, 0, S₂.height))) :=
      funext fun p => hconj u p
    rw [e]
    exact (hS₁ l hlm₁).1 u hu
  obtain ⟨T', hT, hi₁, hi₂, hprod⟩ := h.exists_fixedEndIsotopic_image hHs hH0 hc₂ hc₁
  refine ⟨_, _, T', hi₁, hi₂, hT, hprod, fun i => ?_, fun i => ?_⟩
  · have key : ∀ τ, (deriv ((hc₁ 1 ⟨zero_le_one, le_rfl⟩).image.arc i) τ).2.2 =
        (deriv (S₁.arc i) τ).2.2 +
          l * deriv (fun t => g (S₁.arc i t + (0, 0, S₂.height))) τ :=
      fun τ => (hc₁ 1 ⟨zero_le_one, le_rfl⟩).deriv_image_arc_snd_snd hg₁
        (fun p => by rw [hconj]; ring) i τ
    rw [key, key]
    exact ⟨(hS₁ l hlm₁).2 (i, false), (hS₁ l hlm₁).2 (i, true)⟩
  · have key : ∀ τ, (deriv ((hc₂ 1 ⟨zero_le_one, le_rfl⟩).image.arc i) τ).2.2 =
        (deriv (S₂.arc i) τ).2.2 + l * deriv (fun t => g (S₂.arc i t)) τ :=
      fun τ => (hc₂ 1 ⟨zero_le_one, le_rfl⟩).deriv_image_arc_snd_snd hg
        (fun p => by rw [hH]; ring) i τ
    rw [key, key]
    exact ⟨(hS₂ l hlm₂).2 (i, false), (hS₂ l hlm₂).2 (i, true)⟩

end Product

end TangleB
