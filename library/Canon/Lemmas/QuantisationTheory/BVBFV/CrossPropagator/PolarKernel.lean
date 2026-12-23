/-
Boundary kernels in polar coordinates around a point of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.FlatComposite

/-!
# Boundary kernels in polar coordinates

A boundary kernel with one point on the seam is, in polar coordinates `(ρ, a, θ)` of the difference
`ρ θ` from the seam point `a`, a form `Φ` which is Lipschitz down to `ρ = 0`, vanishes on the face
`θ 0 = 0` on velocities along it, and whose fibre part at `ρ = 0` is invariant under the reflection
`-mirror` of the horizontal directions.  So its values are bounded by the height times the sizes of
velocities with small vertical parts, and its fibre values, symmetrised by the reflection, by the
height.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.polarDomain`: the coordinates.
* `QuantisationTheory.BVBFV.CrossPropagator.IsPolarKernel`: the hypotheses on a kernel.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.IsPolarKernel.abs_le_height`
* `QuantisationTheory.BVBFV.CrossPropagator.IsPolarKernel.abs_symmetrised_le`
* `QuantisationTheory.BVBFV.CrossPropagator.IsPolarKernel.abs_apply_sub_le`

This file contains lemmas and auxiliary definitions only.
-/

open Metric Set Function

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ}

/-- Radius, seam point and direction in the upper half-space. -/
abbrev PolarVector (n : ℕ) : Type :=
  ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (n + 1)))

/-- The coordinates near the seam point `z₀`. -/
def polarDomain (ε : ℝ) (z₀ : EuclideanSpace ℝ (Fin n)) : Set (PolarVector n) :=
  Icc 0 ε ×ˢ (closedBall z₀ ε ×ˢ {θ | ‖θ‖ = 1 ∧ 0 ≤ θ 0})

/-- **A boundary kernel in polar coordinates.** -/
structure IsPolarKernel (Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ) (ε : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n)) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  bound : ∀ p ∈ polarDomain ε z₀, ‖Φ p‖ ≤ L
  lipschitz : ∀ p ∈ polarDomain ε z₀, ∀ q ∈ polarDomain ε z₀, ‖Φ p - Φ q‖ ≤ L * ‖p - q‖
  face : ∀ p ∈ polarDomain ε z₀, p.2.2 0 = 0 → ∀ u, (∀ i, (u i).2.2 0 = 0) → Φ p u = 0
  even : ∀ b ∈ closedBall z₀ ε, ∀ θ, ‖θ‖ = 1 → 0 ≤ θ 0 →
    ∀ w : Fin n → EuclideanSpace ℝ (Fin (n + 1)),
      Φ (0, (b, -mirror θ)) (fun i => (0, (0, mirror (w i)))) =
        Φ (0, (b, θ)) fun i => (0, (0, w i))

/-! ### Lengths -/

/-- The square of the length by height and horizontal part. -/
theorem norm_sq_height_horizontal (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖v‖ ^ 2 = v 0 ^ 2 + ‖horizontal v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs,
    horizontal_apply]

/-- The mirror keeps lengths. -/
@[simp] theorem norm_mirror (v : EuclideanSpace ℝ (Fin (n + 1))) : ‖mirror v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, mirror_zero, mirror_succ, norm_neg]

/-- The inclusion of the seam keeps lengths. -/
@[simp] theorem norm_seamInclusion (z : EuclideanSpace ℝ (Fin n)) : ‖seamInclusion z‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

/-- The vertical vector has length one. -/
@[simp] theorem norm_normalVector : ‖(normalVector : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  simp [normalVector]

/-- A height is at most the length. -/
theorem abs_apply_zero_le (v : EuclideanSpace ℝ (Fin (n + 1))) : |v 0| ≤ ‖v‖ :=
  (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le v 0)

/-- A horizontal part is no longer than the vector. -/
theorem norm_horizontal_le (v : EuclideanSpace ℝ (Fin (n + 1))) : ‖horizontal v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_height_horizontal v]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A direction of small height is near the unit vector of its horizontal part. -/
theorem norm_sub_faceDirection_le {θ : EuclideanSpace ℝ (Fin (n + 1))} (hθ : ‖θ‖ = 1)
    (h0 : 0 ≤ θ 0) (h1 : θ 0 < 1 / 2) :
    ‖horizontal θ‖ ≠ 0 ∧ ‖θ - seamInclusion (‖horizontal θ‖⁻¹ • horizontal θ)‖ ≤ 2 * θ 0 := by
  have h := norm_sq_height_horizontal θ
  rw [hθ, one_pow] at h
  set x := ‖horizontal θ‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have hxne : x ≠ 0 := fun hz => by rw [hz] at h; nlinarith
  have hxpos : 0 < x := lt_of_le_of_ne hx0 hxne.symm
  have hx1 : x ≤ 1 := by nlinarith
  refine ⟨hxne, ?_⟩
  rw [show θ - seamInclusion (x⁻¹ • horizontal θ) =
      θ 0 • normalVector + seamInclusion (horizontal θ - x⁻¹ • horizontal θ) by
    rw [map_sub, ← add_sub_assoc, ← eq_height_add_horizontal]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_normalVector, norm_seamInclusion, Real.norm_of_nonneg h0, mul_one,
    show horizontal θ - x⁻¹ • horizontal θ = (1 - x⁻¹) • horizontal θ by rw [sub_smul, one_smul],
    norm_smul, Real.norm_eq_abs, ← hx, ← abs_of_nonneg hx0, ← abs_mul, abs_of_nonneg hx0,
    sub_mul, one_mul, inv_mul_cancel₀ hxne, abs_of_nonpos (by linarith)]
  nlinarith

/-! ### Alternating maps on sums with multiples of one vector -/

/-- An alternating map sees one multiple of a common vector at most. -/
theorem map_add_smul_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin n]→L[ℝ] ℝ) (r : Fin n → E) (c : Fin n → ℝ) (x : E) :
    f (fun i => r i + c i • x) = f r + ∑ i, c i * f (update r i x) := by
  classical
  have h0 := f.map_add_univ (fun i => c i • x) r
  rw [show ((fun i => c i • x) + r) = fun i => r i + c i • x from
    funext fun i => add_comm _ _] at h0
  rw [h0]
  have hsingle : ∀ i, c i * f (update r i x) =
      f (({i} : Finset (Fin n)).piecewise (fun i => c i • x) r) := fun i => by
    rw [Finset.piecewise_singleton, f.map_update_smul, smul_eq_mul]
  simp only [hsingle]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n))), Finset.piecewise_empty,
    add_comm]
  congr 1
  refine Eq.trans ?_ (Finset.sum_map Finset.univ
    ⟨fun i => ({i} : Finset (Fin n)), Finset.singleton_injective⟩
    fun s => f (s.piecewise (fun i => c i • x) r))
  refine (Finset.sum_subset (fun s hs => ?_) fun s hs hs' => ?_).symm
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hs
    exact Finset.mem_erase.2 ⟨Finset.singleton_ne_empty i, Finset.mem_univ _⟩
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 hs).1
  obtain ⟨i, hi⟩ := hne
  obtain ⟨j, hj, hji⟩ : ∃ j ∈ s, j ≠ i := by
    by_contra! hcon
    exact hs' (Finset.mem_map.2 ⟨i, Finset.mem_univ _, (Finset.eq_singleton_iff_unique_mem.2
      ⟨hi, hcon⟩).symm⟩)
  set v := s.piecewise (fun i => c i • x) r
  have hvi : v i = c i • x := Finset.piecewise_eq_of_mem _ _ _ hi
  have hvj : v j = c j • x := Finset.piecewise_eq_of_mem _ _ _ hj
  have e1 : v = update (update v i (c i • x)) j (c j • x) := by
    rw [← hvi, update_eq_self, ← hvj, update_eq_self]
  rw [e1, f.map_update_smul, update_comm hji.symm, f.map_update_smul,
    f.map_eq_zero_of_eq _ (i := i) (j := j)
      (by simp [hji]) hji.symm, smul_zero, smul_zero]

variable {Φ : PolarVector n → PolarVector n [⋀^Fin n]→L[ℝ] ℝ} {ε : ℝ}
  {z₀ : EuclideanSpace ℝ (Fin n)} {L : ℝ}

/-- A vector less its vertical part. -/
def facePart (u : PolarVector n) : PolarVector n :=
  (u.1, (u.2.1, seamInclusion (horizontal u.2.2)))

/-- The vertical vector among the coordinates. -/
def verticalVector : PolarVector n :=
  (0, (0, normalVector))

/-- A vector is its part along the face and its vertical part. -/
theorem facePart_add (u : PolarVector n) : facePart u + u.2.2 0 • verticalVector = u := by
  refine Prod.ext (by simp [facePart, verticalVector]) (Prod.ext
    (by simp [facePart, verticalVector]) ?_)
  simp only [facePart, verticalVector, Prod.snd_add, Prod.smul_snd]
  exact (add_comm _ _).trans (eq_height_add_horizontal u.2.2).symm

/-- The part along the face is no longer. -/
theorem norm_facePart_le (u : PolarVector n) : ‖facePart u‖ ≤ ‖u‖ := by
  refine max_le (le_max_left _ _) ((max_le (le_max_left _ _) ?_).trans (le_max_right _ _))
  refine le_trans ?_ (le_max_right _ _)
  show ‖seamInclusion (horizontal u.2.2)‖ ≤ ‖u.2.2‖
  rw [norm_seamInclusion, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_height_horizontal]
  exact le_add_of_nonneg_left (sq_nonneg _)

namespace IsPolarKernel

variable (h : IsPolarKernel Φ ε z₀ L)
include h

/-- **A kernel is bounded by the height** on velocities with small vertical parts. -/
theorem abs_le_height {p : PolarVector n} (hp : p ∈ polarDomain ε z₀) {u : Fin n → PolarVector n}
    {s : Fin n → ℝ} {η : ℝ} (hη : 0 ≤ η) (hθ : p.2.2 0 ≤ η) (hs : ∀ i, ‖u i‖ ≤ s i)
    (hv : ∀ i, |(u i).2.2 0| ≤ η * s i) :
    |Φ p u| ≤ (4 + n) * L * η * ∏ i, s i := by
  classical
  have hs0 : ∀ i, 0 ≤ s i := fun i => (norm_nonneg _).trans (hs i)
  have hP : 0 ≤ ∏ i, s i := Finset.prod_nonneg fun i _ => hs0 i
  have hb : ∀ q ∈ polarDomain ε z₀, |Φ q u| ≤ L * ∏ i, s i := fun q hq =>
    ((Φ q).le_opNorm u).trans (mul_le_mul (h.bound q hq)
      (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hs i)
      (Finset.prod_nonneg fun i _ => norm_nonneg _) h.nonneg)
  have hLP : 0 ≤ L * η * ∏ i, s i := mul_nonneg (mul_nonneg h.nonneg hη) hP
  obtain ⟨hρ, ha, hθ1, hθ0⟩ := hp
  rcases le_or_gt (1 / 2) (p.2.2 0) with hbig | hsmall
  · refine (hb p ⟨hρ, ha, hθ1, hθ0⟩).trans ?_
    have : L * (∏ i, s i) * 1 ≤ L * (∏ i, s i) * (2 * η) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h.nonneg hP)
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hne, hnear⟩ := norm_sub_faceDirection_le hθ1 hθ0 hsmall
  set θ' := seamInclusion (‖horizontal p.2.2‖⁻¹ • horizontal p.2.2)
  have hq : (p.1, (p.2.1, θ')) ∈ polarDomain ε z₀ := ⟨hρ, ha, by
    simp [θ', norm_smul, hne], by simp [θ']⟩
  have hdiff : |Φ p u - Φ (p.1, (p.2.1, θ')) u| ≤ L * (2 * η) * ∏ i, s i := by
    rw [← ContinuousAlternatingMap.sub_apply]
    refine ((Φ p - Φ _).le_opNorm u).trans (mul_le_mul
      ((h.lipschitz p ⟨hρ, ha, hθ1, hθ0⟩ _ hq).trans
      (mul_le_mul_of_nonneg_left ?_ h.nonneg)) (Finset.prod_le_prod (fun i _ => norm_nonneg _)
        fun i _ => hs i) (Finset.prod_nonneg fun i _ => norm_nonneg _)
      (mul_nonneg h.nonneg (by linarith)))
    exact max_le (by simpa using by linarith) (max_le (by simpa using by linarith)
      (hnear.trans (by linarith)))
  have hterm : ∀ i, |(u i).2.2 0 * Φ (p.1, (p.2.1, θ'))
      (update (fun j => facePart (u j)) i verticalVector)| ≤ L * η * ∏ j, s j := fun i => by
    have he : ‖(verticalVector : PolarVector n)‖ ≤ 1 := by simp [verticalVector]
    have hrest : ∀ j, ‖update (fun j => facePart (u j)) i verticalVector j‖ ≤ update s i 1 j :=
      fun j => by
        rcases eq_or_ne j i with rfl | hne
        · simpa using he
        · simpa [hne] using (norm_facePart_le _).trans (hs j)
    rw [abs_mul]
    refine (mul_le_mul (hv i) (((Φ _).le_opNorm _).trans (mul_le_mul (h.bound _ hq)
      (Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hrest j)
      (Finset.prod_nonneg fun j _ => norm_nonneg _) h.nonneg)) (abs_nonneg _)
      (mul_nonneg hη (hs0 i))).trans_eq ?_
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    ring
  have hface : |Φ (p.1, (p.2.1, θ')) u| ≤ n * (L * η * ∏ j, s j) := by
    conv_lhs => rw [show u = fun i => facePart (u i) + (u i).2.2 0 • verticalVector from
      funext fun i => (facePart_add (u i)).symm]
    rw [map_add_smul_const, h.face _ hq (by simp [θ']) _ (fun i => by simp [facePart]), zero_add]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hterm i).trans_eq ?_)
    simp
  have := abs_sub_abs_le_abs_sub (Φ p u) (Φ (p.1, (p.2.1, θ')) u)
  linarith

/-- **The symmetrised fibre values are bounded by the height.** -/
theorem abs_symmetrised_le {b : EuclideanSpace ℝ (Fin n)} (hε : 0 ≤ ε) (hb : b ∈ closedBall z₀ ε)
    {θ : EuclideanSpace ℝ (Fin (n + 1))} (hθ : ‖θ‖ = 1) (hθ0 : 0 ≤ θ 0)
    (w : Fin n → EuclideanSpace ℝ (Fin (n + 1))) :
    |Φ (0, (b, θ)) (fun i => (0, (0, w i))) + Φ (0, (b, θ)) (fun i => (0, (0, mirror (w i))))| ≤
      4 * L * θ 0 * ∏ i, ‖w i‖ := by
  classical
  set f : (Fin n → EuclideanSpace ℝ (Fin (n + 1))) → Fin n → PolarVector n :=
    fun w i => (0, (0, w i))
  have hdom : ∀ {θ}, ‖θ‖ = 1 → 0 ≤ θ 0 → (0, (b, θ)) ∈ polarDomain ε z₀ := fun h1 h2 =>
    ⟨⟨le_rfl, hε⟩, hb, h1, h2⟩
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), ‖((0, (0, x)) : PolarVector n)‖ = ‖x‖ :=
    fun x => by simp [Prod.norm_def]
  have hP : 0 ≤ ∏ i, ‖w i‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hb' : ∀ {T : PolarVector n [⋀^Fin n]→L[ℝ] ℝ} {M : ℝ}, ‖T‖ ≤ M →
      |T (f w) + T (f fun i => mirror (w i))| ≤ 2 * M * ∏ i, ‖w i‖ := fun {T M} hT => by
    have h1 : ∀ v, |T (f v)| ≤ M * ∏ i, ‖v i‖ := fun v =>
      (T.le_opNorm _).trans (le_of_eq_of_le (by simp [f, hnorm])
        (mul_le_mul_of_nonneg_right hT (Finset.prod_nonneg fun i _ => norm_nonneg _)))
    have h2 := h1 fun i => mirror (w i)
    simp only [norm_mirror] at h2
    linarith [abs_add_le (T (f w)) (T (f fun i => mirror (w i))), h1 w]
  rcases le_or_gt (1 / 2) (θ 0) with hbig | hsmall
  · refine (hb' (h.bound _ (hdom hθ hθ0))).trans ?_
    nlinarith [mul_nonneg h.nonneg hP]
  obtain ⟨hne, hnear⟩ := norm_sub_faceDirection_le hθ hθ0 hsmall
  set θ' := seamInclusion (‖horizontal θ‖⁻¹ • horizontal θ)
  have hq : (0, (b, θ')) ∈ polarDomain ε z₀ :=
    hdom (by simp [θ', norm_smul, hne]) (by simp [θ'])
  -- on the face only the terms with one vertical vector are left, and they change their sign
  have hsplit : ∀ v, Φ (0, (b, θ')) (f v) = ∑ i, v i 0 * Φ (0, (b, θ'))
      (update (fun j => f (fun k => seamInclusion (horizontal (v k))) j) i verticalVector) :=
    fun v => by
      conv_lhs => rw [show f v = fun i => facePart (f v i) + (f v i).2.2 0 • verticalVector from
        funext fun i => (facePart_add _).symm]
      rw [map_add_smul_const, h.face _ hq (by simp [θ']) _ (fun i => by simp [facePart]), zero_add]
      rfl
  have hface : Φ (0, (b, θ')) (f w) + Φ (0, (b, θ')) (f fun i => mirror (w i)) = 0 := by
    have hh : ∀ i, horizontal (mirror (w i)) = horizontal (w i) := fun i => by ext k; simp
    rw [hsplit w, hsplit fun i => mirror (w i), ← Finset.sum_add_distrib]
    simp [hh]
  have key := hb' (T := Φ (0, (b, θ)) - Φ (0, (b, θ'))) (M := L * (2 * θ 0))
    ((h.lipschitz _ (hdom hθ hθ0) _ hq).trans (mul_le_mul_of_nonneg_left
      (max_le (by simpa using hθ0) (max_le (by simpa using hθ0) hnear)) h.nonneg))
  simp only [ContinuousAlternatingMap.sub_apply] at key
  rw [show Φ (0, (b, θ)) (f w) - Φ (0, (b, θ')) (f w) +
    (Φ (0, (b, θ)) (f fun i => mirror (w i)) - Φ (0, (b, θ')) (f fun i => mirror (w i))) =
      Φ (0, (b, θ)) (f w) + Φ (0, (b, θ)) (f fun i => mirror (w i)) by linarith] at key
  linarith

/-- Values at two points and velocities. -/
theorem abs_apply_sub_le {p q : PolarVector n} (hp : p ∈ polarDomain ε z₀)
    (hq : q ∈ polarDomain ε z₀) {u v : Fin n → PolarVector n} {B : ℝ} (hu : ‖u‖ ≤ B)
    (hv : ‖v‖ ≤ B) :
    |Φ p u - Φ q v| ≤ L * (B ^ n * ‖p - q‖ + n * B ^ (n - 1) * ‖u - v‖) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hu
  have h1 : |Φ p u - Φ q u| ≤ L * ‖p - q‖ * B ^ n := by
    rw [← ContinuousAlternatingMap.sub_apply]
    refine ((Φ p - Φ q).le_opNorm u).trans (mul_le_mul (h.lipschitz p hp q hq) ?_
      (Finset.prod_nonneg fun i _ => norm_nonneg _) (mul_nonneg h.nonneg (norm_nonneg _)))
    refine (Finset.prod_le_prod (fun i _ => norm_nonneg _)
      fun i _ => (norm_le_pi_norm u i).trans hu).trans_eq ?_
    simp
  have h2 : |Φ q u - Φ q v| ≤ L * n * B ^ (n - 1) * ‖u - v‖ := by
    refine ((Φ q).norm_image_sub_le u v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [Fintype.card_fin]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h.bound q hq) (Nat.cast_nonneg n))
      (pow_le_pow_left₀ (le_max_of_le_left (norm_nonneg _)) (max_le hu hv) _)
      (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _) (mul_nonneg h.nonneg (Nat.cast_nonneg n))
  linarith [abs_sub_le (Φ p u) (Φ q u) (Φ q v)]

end IsPolarKernel

end QuantisationTheory.BVBFV.CrossPropagator

end
