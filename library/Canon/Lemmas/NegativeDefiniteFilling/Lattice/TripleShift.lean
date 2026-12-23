/-
The degree shift of a two-handle triple with negative definite intersection form.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.SchurSquare
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.Signature
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.TripleShift.Basic

/-!
# The shift of a negative definite triple

Let `P` be `n` triply periodic domains that span all rationally and have a negative definite
matrix `M` of intersection numbers, and let every circle of the second and the third family have a
point next to which both sides are off the triple.  Then the intersection numbers depend only on
the values off the circles, the signature is `-n`, the square of a class of triangles is
`l M⁻¹ l` for values `l` of its Chern pairing, and the number `(c₁² - 2 χ - 3 σ) / 4` is
`(c₁² + n) / 4`, at most `n / 4`.

## Main results

* `FloerAnalysis.NegDefTriple.signature_eq`: the signature is `-n`.
* `FloerAnalysis.NegDefTriple.square_eq`: the square is `l M⁻¹ l`.
* `FloerAnalysis.NegDefTriple.shift_eq`: the shift is `(c₁² + n) / 4` with `c₁² ≤ 0`.
-/

open scoped Manifold Topology Matrix
open Set Filter Matrix HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The curve `γ` has a point outside `others` next to which points of both of its sides, as near
as one likes, lie in `U`. -/
def HasFreePoint (U others : Set S) (γ : Circle → S) : Prop :=
  ∃ s, γ s ∉ others ∧ ∃ᶠ r : ℝ in 𝓝[>] 0,
    (chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) + r * (Complex.I * velocity γ s)) ∈ U ∧
      (chartAt ℂ (γ s)).symm (chartAt ℂ (γ s) (γ s) - r * (Complex.I * velocity γ s)) ∈ U

/-- The jump across a curve with a free point depends only on the values on `U`. -/
theorem HasCircleJump.eq_of_eqOn {U others : Set S} {γ : Circle → S} (hγ : HasFreePoint U others γ)
    {P P' : S → ℤ} {k k' : ℤ} (h : HasCircleJump P others γ k)
    (h' : HasCircleJump P' others γ k') (he : EqOn P P' U) : k = k' := by
  obtain ⟨s, hs, hfree⟩ := hγ
  obtain ⟨r, ⟨hp, hm⟩, hk, hk'⟩ := (hfree.and_eventually ((h s hs).and (h' s hs))).exists
  rw [← hk, ← hk', he hp, he hm]

/-- Jumps are linear in the function. -/
theorem HasCircleJump.sum {ι : Type*} [Fintype ι] {others : Set S} {γ : Circle → S}
    {P : ι → S → ℤ} {k : ι → ℤ} (w : ι → ℤ) (h : ∀ i, HasCircleJump (P i) others γ (k i)) :
    HasCircleJump (fun p => ∑ i, w i * P i p) others γ (∑ i, w i * k i) := by
  intro s hs
  filter_upwards [eventually_all.2 fun i => h i s hs] with r hr
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hr i]

variable [RiemannSurface S] {a b c : Fin d → Circle → S} {z : S}

/-- Boundaries are linear in the domain. -/
theorem HasPeriodicBoundary.sum {ι : Type*} [Fintype ι] {P : ι → S → ℤ} {ja jb jc : ι → Fin d → ℤ}
    (w : ι → ℤ) (h : ∀ i, HasPeriodicBoundary a b c z (P i) (ja i) (jb i) (jc i)) :
    HasPeriodicBoundary a b c z (fun p => ∑ i, w i * P i p) (fun j => ∑ i, w i * ja i j)
      (fun j => ∑ i, w i * jb i j) (fun j => ∑ i, w i * jc i j) :=
  ⟨fun x hx y hy => Finset.sum_congr rfl fun i _ => by rw [(h i).1 x hx y hy],
    Finset.sum_eq_zero fun i _ => by rw [(h i).2.1, mul_zero],
    fun j => HasCircleJump.sum w fun i => (h i).2.2.1 j,
    fun j => HasCircleJump.sum w fun i => (h i).2.2.2.1 j,
    fun j => HasCircleJump.sum w fun i => (h i).2.2.2.2 j⟩

/-- Every circle of the second and of the third family has a free point. -/
def HasFreeSides (a b c : Fin d → Circle → S) : Prop :=
  (∀ i, HasFreePoint (offTriple a b c)
      (otherCircles b (Manifold3.circleSet a ∪ Manifold3.circleSet c) i) (b i)) ∧
    ∀ i, HasFreePoint (offTriple a b c)
      (otherCircles c (Manifold3.circleSet a ∪ Manifold3.circleSet b) i) (c i)

/-- With free sides the intersection number is that of any two boundaries of domains with the same
values off the circles. -/
theorem HasIntersectionPairing.eq_sum (hS : HasFreeSides a b c) {P P' R R' : S → ℤ} {q : ℤ}
    (h : HasIntersectionPairing a b c z P P' q) {ja jb jc ja' jb' jc' : Fin d → ℤ}
    (hR : HasPeriodicBoundary a b c z R ja jb jc)
    (hR' : HasPeriodicBoundary a b c z R' ja' jb' jc')
    (he : EqOn P R (offTriple a b c)) (he' : EqOn P' R' (offTriple a b c)) :
    q = ∑ i, ∑ j, jb i * jc' j * algebraicIntersection (b i) (c j) := by
  obtain ⟨_, kb, _, _, _, kc', hP, hP', rfl⟩ := h
  have eb : kb = jb := funext fun i => (hP.2.2.2.1 i).eq_of_eqOn (hS.1 i) (hR.2.2.2.1 i) he
  have ec : kc' = jc' := funext fun i => (hP'.2.2.2.2 i).eq_of_eqOn (hS.2 i) (hR'.2.2.2.2 i) he'
  rw [eb, ec]

/-- An intersection number is the pairing of two boundaries by the matrix of the crossings. -/
theorem sum_sum_eq_dotProduct (u v : Fin d → ℤ) :
    ∑ i, ∑ j, u i * v j * algebraicIntersection (b i) (c j) =
      u ⬝ᵥ intersectionMatrix b c *ᵥ v := by
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The intersection numbers are bilinear in the values off the circles. -/
theorem HasIntersectionPairing.eq_linearCombination (hS : HasFreeSides a b c) {ι : Type*}
    [Fintype ι] {P : ι → S → ℤ} {M : Matrix ι ι ℤ} (hP : ∀ i, IsTriplyPeriodicDomain a b c z (P i))
    (hM : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)) (w w' : ι → ℤ)
    {R R' : S → ℤ} {q m m' : ℤ} (h : HasIntersectionPairing a b c z R R' q)
    (hR : ∀ p ∈ offTriple a b c, m * R p = ∑ i, w i * P i p)
    (hR' : ∀ p ∈ offTriple a b c, m' * R' p = ∑ i, w' i * P i p) :
    m * m' * q = w ⬝ᵥ M *ᵥ w' := by
  choose ja jb jc hb using hP
  obtain ⟨ka, kb, kc, ka', kb', kc', hk, hk', rfl⟩ := h
  have eb : m • kb = ∑ i, w i • jb i := funext fun l => by
    have h1 : HasCircleJump (fun p => m * R p) _ (b l) (m * kb l) := fun s hs => by
      filter_upwards [hk.2.2.2.1 l s hs] with r hr
      rw [← mul_sub, hr]
    simpa using h1.eq_of_eqOn (hS.1 l) ((HasPeriodicBoundary.sum w hb).2.2.2.1 l) hR
  have ec : m' • kc' = ∑ i, w' i • jc i := funext fun l => by
    have h1 : HasCircleJump (fun p => m' * R' p) _ (c l) (m' * kc' l) := fun s hs => by
      filter_upwards [hk'.2.2.2.2 l s hs] with r hr
      rw [← mul_sub, hr]
    simpa using h1.eq_of_eqOn (hS.2 l) ((HasPeriodicBoundary.sum w' hb).2.2.2.2 l) hR'
  have hMv : ∀ i j, M i j = jb i ⬝ᵥ intersectionMatrix b c *ᵥ jc j := fun i j => by
    rw [← sum_sum_eq_dotProduct]
    exact (hM i j).eq_sum hS (hb i) (hb j) (fun _ _ => rfl) fun _ _ => rfl
  calc m * m' * ∑ k, ∑ l, kb k * kc' l * algebraicIntersection (b k) (c l)
      = (m • kb) ⬝ᵥ intersectionMatrix b c *ᵥ (m' • kc') := by
        rw [sum_sum_eq_dotProduct, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          smul_eq_mul]
        ring
    _ = ∑ i, ∑ j, w i * (M i j * w' j) := by
        rw [eb, ec, sum_dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_dotProduct, mulVec_sum, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mulVec_smul, dotProduct_smul, smul_eq_mul, hMv i j]
        ring
    _ = w ⬝ᵥ M *ᵥ w' := by simp only [dotProduct, mulVec, Finset.mul_sum]

/-- The domains `P` have the negative definite matrix `M` of intersection numbers and span all
triply periodic domains rationally, and the circles have free sides. -/
structure NegDefTriple (a b c : Fin d → Circle → S) (z : S) {n : ℕ} (P : Fin n → S → ℤ)
    (M : Matrix (Fin n) (Fin n) ℤ) : Prop where
  /-- The circles have free sides. -/
  free : HasFreeSides a b c
  /-- The domains are triply periodic. -/
  periodic : ∀ i, IsTriplyPeriodicDomain a b c z (P i)
  /-- They span rationally. -/
  span : ∀ R, IsTriplyPeriodicDomain a b c z R →
    ∃ (m : ℤ) (r : Fin n → ℤ), m ≠ 0 ∧ ∀ p ∈ offTriple a b c, m * R p = ∑ i, r i * P i p
  /-- Their intersection numbers are the entries of `M`. -/
  pairing : ∀ i j, HasIntersectionPairing a b c z (P i) (P j) (M i j)
  /-- The form is negative definite. -/
  negDef : (-(M.map (Int.cast : ℤ → ℚ))).PosDef

namespace NegDefTriple

variable {n : ℕ} {P : Fin n → S → ℤ} {M : Matrix (Fin n) (Fin n) ℤ} (H : NegDefTriple a b c z P M)
include H

/-- The domains are independent off the circles. -/
theorem eq_zero_of_sum_eq_zero {x : Fin n → ℚ}
    (hx : ∀ p ∈ offTriple a b c, ∑ k, x k * (P k p : ℚ) = 0) : x = 0 := by
  classical
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hN0 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose w hw using hN
  have hw' : ∀ k, (w k : ℚ) = (N : ℤ) * x k := fun k => by
    simpa [zsmul_eq_mul] using hw k
  have hsum : ∀ p ∈ offTriple a b c, ∑ k, w k * P k p = 0 := fun p hp => by
    have : ((∑ k, w k * P k p : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [hw', mul_assoc, ← Finset.mul_sum, hx p hp, mul_zero]
    exact_mod_cast this
  have hz : ∀ l, (M *ᵥ w) l = 0 := fun l => by
    have h1 := (H.pairing l l).eq_linearCombination H.free H.periodic H.pairing (m := 1) (m' := 1)
      (Pi.single l 1) (Pi.single l 1 + w) (fun p _ => by simp [Pi.single_apply])
      (fun p hp => by simp [add_mul, Finset.sum_add_distrib, Pi.single_apply, hsum p hp])
    rw [mulVec_add, dotProduct_add, single_dotProduct, single_dotProduct, mulVec_single] at h1
    simp at h1
    linarith
  have hMw : M.map (Int.cast : ℤ → ℚ) *ᵥ (fun k => (w k : ℚ)) = 0 := funext fun l => by
    have := congrArg (Int.cast : ℤ → ℚ) (hz l)
    simpa [mulVec, dotProduct] using this
  have hw0 : (fun k => (w k : ℚ)) = 0 := by
    have := congrArg ((M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ·) hMw
    simpa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_of_negDef H.negDef)] using this
  exact funext fun k => (mul_eq_zero.1 ((hw' k).symm.trans (congrFun hw0 k))).resolve_left
    (Int.cast_ne_zero.2 hN0)

/-- **The signature of a negative definite triple is minus the rank.** -/
theorem signature_eq {σ : ℤ} (hσ : IsTripleSignature a b c z σ) : σ = -(n : ℤ) := by
  obtain ⟨N, P', M', hP', hspan, hM', rfl⟩ := hσ
  choose m r hm hr using fun i => H.span _ (hP' i)
  choose μ s hμ hs using fun j => hspan _ (H.periodic j)
  set Q : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  set T : Matrix (Fin n) (Fin N) ℚ := of fun k i => (r i k : ℚ) / (m i : ℚ) with hT
  have hm' : ∀ i, (m i : ℚ) ≠ 0 := fun i => Int.cast_ne_zero.2 (hm i)
  have hQ : (-Q).PosDef := by
    have := negDef_map_ratCast H.negDef
    rwa [Matrix.map_map, show ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = Int.cast from
      funext fun x => Rat.cast_intCast x] at this
  have hG : M'.map (Int.cast : ℤ → ℝ) = (T.map Rat.cast)ᵀ * Q * T.map Rat.cast := by
    ext i k
    have hi : (m i : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hm i)
    have hk : (m k : ℝ) ≠ 0 := Int.cast_ne_zero.2 (hm k)
    have h := congrArg (Int.cast : ℤ → ℝ)
      ((hM' i k).eq_linearCombination H.free H.periodic H.pairing (r i) (r k) (hr i) (hr k))
    simp only [dotProduct, mulVec, Finset.mul_sum] at h
    push_cast at h
    refine mul_left_cancel₀ (mul_ne_zero hi hk) ?_
    simp only [Matrix.map_apply]
    rw [h]
    simp only [hT, Q, Matrix.mul_apply, transpose_apply, of_apply, Matrix.map_apply,
      Finset.mul_sum, Finset.sum_mul, Rat.cast_div, Rat.cast_intCast]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  set W : Matrix (Fin n) (Fin N) ℚ := of fun j i => (s j i : ℚ) with hW
  have hTW : T * Wᵀ = diagonal fun j => (μ j : ℚ) := by
    ext k j
    refine sub_eq_zero.1 (congrFun (H.eq_zero_of_sum_eq_zero (x := fun k =>
      (T * Wᵀ) k j - diagonal (fun j => (μ j : ℚ)) k j) fun p hp => ?_) k)
    have h1 : ∀ i, (P' i p : ℚ) = ∑ k, T k i * (P k p : ℚ) := fun i => by
      have := congrArg (Int.cast : ℤ → ℚ) (hr i p hp)
      push_cast at this
      simp only [hT, of_apply, div_mul_eq_mul_div, ← Finset.sum_div, ← this]
      field_simp [hm' i]
    have h2 : (μ j : ℚ) * P j p = ∑ i, (s j i : ℚ) * P' i p := by exact_mod_cast hs j p hp
    simp only [h1, Finset.mul_sum] at h2
    rw [Finset.sum_comm] at h2
    simp only [sub_mul, Finset.sum_sub_distrib, diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, h2, sub_eq_zero, Matrix.mul_apply,
      Finset.sum_mul, transpose_apply, hW, of_apply]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hrank : (T.map (Rat.cast : ℚ → ℝ)).rank = Fintype.card (Fin n) := by
    refine le_antisymm (rank_le_card_height _) ?_
    have hd : T.map (Rat.cast : ℚ → ℝ) * (W.map Rat.cast)ᵀ = diagonal fun j => (μ j : ℝ) := by
      rw [transpose_map.symm, show (Rat.cast : ℚ → ℝ) = Rat.castHom ℝ from rfl, ← Matrix.map_mul,
        hTW, diagonal_map (map_zero _)]
      simp
    have hu : IsUnit (diagonal fun j => (μ j : ℝ)) := by
      rw [isUnit_iff_isUnit_det, det_diagonal]
      exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun j _ => Int.cast_ne_zero.2 (hμ j))
    rw [← rank_of_isUnit _ hu, ← hd]
    exact rank_mul_le_left _ _
  rw [hG, signature_transpose_mul_mul_of_negDef hQ hrank, Fintype.card_fin]

variable [Nonempty S] {x y v : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}

/-- **The square of a class of triangles of a negative definite triple** is that of the values of
its Chern pairing on the domains for the inverse form. -/
theorem square_eq {q : ℚ} (hq : HasTriangleChernSquare z ψ q) :
    ∃ l : Fin n → ℤ, (∀ i, HasTriangleChernPairing z ψ (P i) (l i)) ∧
      q = (fun i => (l i : ℚ)) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (l i : ℚ) := by
  classical
  obtain ⟨R, m, Q, hm, hQ, hl, rfl⟩ := hq
  obtain ⟨k, w, hk, hw⟩ := H.span R <| by
    obtain ⟨ja, jb, jc, -, -, -, h, -⟩ := hQ
    exact ⟨ja, jb, jc, h⟩
  choose l hl hlp using fun i => hl (P i) (H.periodic i)
  refine ⟨l, hl, ?_⟩
  have hQ' : k * k * Q = w ⬝ᵥ M *ᵥ w :=
    hQ.eq_linearCombination H.free H.periodic H.pairing w w hw hw
  have hl' : ∀ i, k * (m * l i) = (Mᵀ *ᵥ w) i := fun i => by
    have := (hlp i).eq_linearCombination H.free H.periodic H.pairing (m' := 1) w (Pi.single i 1) hw
      fun p _ => by simp [Pi.single_apply]
    rw [mul_one, dotProduct_mulVec, dotProduct_single, mul_one] at this
    rw [this, mulVec_transpose]
  have hMs : Mᵀ = M := by
    ext i j
    have h := H.negDef.isHermitian.apply i j
    simpa using h
  rw [hMs] at hl'
  have hMw : M.map (Int.cast : ℤ → ℚ) *ᵥ (fun i => (w i : ℚ)) =
      ((k * m : ℤ) : ℚ) • fun i => (l i : ℚ) := funext fun i => by
    have := congrArg (Int.cast : ℤ → ℚ) ((hl' i).symm.trans (mul_assoc _ _ _).symm)
    simpa [mulVec, dotProduct] using this
  have hkm : ((k * m : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (mul_ne_zero hk hm.ne')
  rw [← dotProduct_inv_mulVec_unique (isUnit_det_of_negDef H.negDef) hkm hMw]
  have hQq : (k : ℚ) * k * Q =
      (fun i => (w i : ℚ)) ⬝ᵥ M.map (Int.cast : ℤ → ℚ) *ᵥ fun i => (w i : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hQ'
    simpa [mulVec, dotProduct] using this
  rw [← hQq]
  have : (k : ℚ) ≠ 0 := Int.cast_ne_zero.2 hk
  push_cast
  field_simp

/-- The square of a class of triangles of a negative definite triple is not positive. -/
theorem square_nonpos {q : ℚ} (hq : HasTriangleChernSquare z ψ q) : q ≤ 0 := by
  obtain ⟨l, -, rfl⟩ := H.square_eq hq
  exact dotProduct_inv_mulVec_nonpos H.negDef _

/-- **The degree shift of a negative definite triple** on `n` components is `(c₁² + n) / 4`. -/
theorem shift_eq {r : ℚ} (hr : HasTriangleShift z n ψ r) :
    ∃ q, HasTriangleChernSquare z ψ q ∧ q ≤ 0 ∧ r = (q + n) / 4 := by
  obtain ⟨-, q, σ, hq, hσ, rfl⟩ := hr
  refine ⟨q, hq, H.square_nonpos hq, ?_⟩
  rw [H.signature_eq hσ]
  push_cast
  ring

end NegDefTriple

end FloerAnalysis
