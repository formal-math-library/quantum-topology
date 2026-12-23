/-
A pair of neighbouring strands slides past one strand in the braid representation.
-/
import Canon.Lemmas.StrandChord.BraidRep

/-!
# The slide of a pair past one strand

Let `(Φ, r)` be a braiding pair and write `g i` for the element `Φ_i⁻¹ * (r_i * s_i) * Φ_i` of the
generator number `i`, where `Φ_i` is `Φ` with its first strand cabled along the strands below
`i`.  The two letters `g i * g (i + 1)` carry the pair of the strands `i + 1`, `i + 2` to the
places `i`, `i + 1`.  By the pentagon and the hexagon relation

`Φ_(i+1) * g i * g (i + 1) = C * (s_i * s_(i+1)) * Φ_i`,

where `C` is a product of elements cabled along maps that send `i + 1` and `i + 2` to one strand:
two associators with a doubled strand and `r` with a doubled strand.

* `StrandChord.IsBraidingPair.hexagon_second`: the second form of the hexagon relation.
* `StrandChord.BraidRep.slideCore`: the element `C`.
* `StrandChord.BraidRep.inl_mul_gen_mul_gen`: the slide.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct

variable {R : Type*} [CommRing R] {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
  {r : (CompletedChordAlgebra R (Fin 2))ˣ}

/-- The hexagon relation with the single strand first and the doubled strand after it, in the
form used for the slide of a pair: the image of the hexagon relation under the exchange of the
two strands of the pair. -/
theorem IsBraidingPair.hexagon_second (h : IsBraidingPair R Φ r)
    (hskew : pullU R ![some 2, some 1, some 0] Φ = Φ⁻¹) :
    Φ * pullU R ![some 0, some 1, none] r * (pullU R ![some 1, some 0, some 2] Φ)⁻¹ *
        pullU R ![some 0, none, some 1] r * pullU R ![some 2, some 0, some 1] Φ =
      pullU R ![some 0, some 1, some 1] r := by
  have hex := congrArg (pullU R ![some 0, some 2, some 1]) h.hexagon
  rw [map_mul, map_mul, map_mul, map_mul,
    pullU_pullU_eq R _ _ ![some 2, some 1, some 0] (by decide),
    pullU_pullU_eq R _ _ ![some 0, some 1, some 1] (by decide),
    pullU_pullU_eq R _ _ ![some 0, some 1, none] (by decide),
    pullU_pullU_eq R _ _ ![some 1, some 2, some 0] (by decide),
    pullU_pullU_eq R _ _ ![some 0, none, some 1] (by decide), hskew] at hex
  have e1 : pullU R ![some 1, some 2, some 0] Φ = (pullU R ![some 1, some 0, some 2] Φ)⁻¹ := by
    rw [← map_inv, ← hskew]
    exact (pullU_pullU_eq R _ _ _ (by decide) Φ).symm
  have e2 : pullU R ![some 0, some 2, some 1] Φ = (pullU R ![some 2, some 0, some 1] Φ)⁻¹ := by
    rw [← map_inv, ← hskew]
    exact (pullU_pullU_eq R _ _ _ (by decide) Φ).symm
  rw [e1, e2, mul_inv_eq_iff_eq_mul, inv_mul_eq_iff_eq_mul] at hex
  rw [hex]
  group

namespace BraidRep

open Braid BraidGroup

variable (n : ℕ) (i : ℕ)

/-- The map of strands under the associator of `slideCore` that stands above the crossing: the
strands below `i` over `0`, the strand `i + 1` and the strand `i + 2` over `2`, `i` over `1`. -/
def slideTop : Fin n → Option (Fin 3) := fun c =>
  (place n i c).bind ![some 0, some 1, some 2, some 2]

/-- The map of strands under `r` in `slideCore`: the strand `i` over `0`, the strands `i + 1`
and `i + 2` over `1`. -/
def slideMid : Fin n → Option (Fin 2) := fun c =>
  (place n i c).bind ![none, some 0, some 1, some 1]

/-- The map of strands under the associator of `slideCore` that stands below the crossing: the
strands below `i` over `0`, the strands `i + 1`, `i + 2` over `1`, and `i` over `2`. -/
def slideBot : Fin n → Option (Fin 3) := fun c =>
  (place n i c).bind ![some 0, some 2, some 1, some 1]

/-- The product `Φ^(<i, i, (i+1)(i+2))⁻¹ * r^(i, (i+1)(i+2)) * Φ^(<i, (i+1)(i+2), i)` that
remains on top when a pair slides past the strand `i`. -/
noncomputable def slideCore (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (r : (CompletedChordAlgebra R (Fin 2))ˣ) : (CompletedChordAlgebra R (Fin n))ˣ :=
  (pullU R (slideTop n i) Φ)⁻¹ * pullU R (slideMid n i) r * pullU R (slideBot n i) Φ

/-- **The slide of a pair past one strand.** -/
theorem inl_mul_gen_mul_gen (h : IsBraidingPair R Φ r)
    (hskew : pullU R ![some 2, some 1, some 0] Φ = Φ⁻¹) (a b : Fin (n - 1))
    (hab : a.val + 1 = b.val) :
    (inl (pullU R (cab n b.val) Φ) :
        (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n)) *
        gen Φ r n a * gen Φ r n b =
      inl (slideCore n a.val Φ r) * inr (adjSwap n a * adjSwap n b) *
        inl (pullU R (cab n a.val) Φ) := by
  have hs := place_adjSwap n a
  have ht := place_adjSwap_succ n a b hab
  have cs := permAut_pullU_of_comp (R := R) (place n a.val) (adjSwap n a) (Equiv.swap 1 2) hs
  have ct := permAut_pullU_of_comp (R := R) (place n a.val) (adjSwap n b) (Equiv.swap 2 3) ht
  set P := pullU R (place n a.val) with hP
  have ea : pullU R (cab n a.val) Φ = P (pullU R ![some 0, some 1, some 2, none] Φ) := by
    rw [hP, pullU_pullU_eq R _ _ _ (place_bind_cab n a.val)]
  have eb : pullU R (cab n b.val) Φ = P (pullU R ![some 0, some 0, some 1, some 2] Φ) := by
    rw [hP, pullU_pullU_eq R _ _ _ (place_bind_cab_succ n a.val), hab]
  have ex : pullU R (pair n a.val) r = P (pullU R ![none, some 0, some 1, none] r) := by
    rw [hP, pullU_pullU_eq R _ _ _ (place_bind_pair n a.val)]
  have ey : pullU R (pair n b.val) r = P (pullU R ![none, none, some 0, some 1] r) := by
    rw [hP, pullU_pullU_eq R _ _ _ (place_bind_pair_succ n a.val), hab]
  have core : slideCore n a.val Φ r =
      P ((pullU R ![some 0, some 1, some 2, some 2] Φ)⁻¹ *
        pullU R ![none, some 0, some 1, some 1] r * pullU R ![some 0, some 2, some 1, some 1] Φ) := by
    rw [hP, map_mul, map_mul, map_inv, pullU_pullU, pullU_pullU, pullU_pullU]
    rfl
  apply SemidirectProduct.ext
  · simp only [gen, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      map_one, one_mul, mul_one, map_mul, MulAut.one_apply, inv_one]
    rw [ea, eb, ex, ey, core, MulAut.mul_apply]
    simp only [← map_inv, cs, ct, ← map_mul]
    refine congrArg P ?_
    simp only [map_inv]
    have pent := h.pentagon
    have hc1 := (commute_pullU_double_one Φ r).eq
    have hc2' : Commute (permAut R (Fin 4) (Equiv.swap 1 2)
        (pullU R ![some 0, some 1, some 2, some 2] Φ))
        (permAut R (Fin 4) (Equiv.swap 1 2) (pullU R ![none, none, some 0, some 1] r)) :=
      (commute_pullU_double_two Φ r).map (permAut R (Fin 4) (Equiv.swap 1 2))
    have hex := congrArg (pullU R ![none, some 0, some 1, some 2]) (h.hexagon_second hskew)
    rw [map_mul, map_mul, map_mul, map_mul, map_inv,
      pullU_pullU_eq R _ _ ![none, some 0, some 1, none] (by decide),
      pullU_pullU_eq R _ _ ![none, some 1, some 0, some 2] (by decide),
      pullU_pullU_eq R _ _ ![none, some 0, none, some 1] (by decide),
      pullU_pullU_eq R _ _ ![none, some 2, some 0, some 1] (by decide),
      pullU_pullU_eq R _ _ ![none, some 0, some 1, some 1] (by decide)] at hex
    have fA := permAut_pullU_eq R (Equiv.swap (1 : Fin 4) 2) ![none, some 0, some 1, some 2]
      ![none, some 1, some 0, some 2] (by decide) Φ
    have fR := permAut_pullU_eq R (Equiv.swap (1 : Fin 4) 2) ![none, none, some 0, some 1]
      ![none, some 0, none, some 1] (by decide) r
    have fU : permAut R (Fin 4) (Equiv.swap 1 2) (permAut R (Fin 4) (Equiv.swap 2 3)
        (pullU R ![none, some 0, some 1, some 2] Φ)) = pullU R ![none, some 2, some 0, some 1] Φ := by
      rw [permAut_pullU_eq R (Equiv.swap (2 : Fin 4) 3) _ ![none, some 0, some 2, some 1]
        (by decide), permAut_pullU_eq R (Equiv.swap (1 : Fin 4) 2) _
          ![none, some 2, some 0, some 1] (by decide)]
    have fW : permAut R (Fin 4) (Equiv.swap 1 2) (permAut R (Fin 4) (Equiv.swap 2 3)
        (pullU R ![some 0, some 1, some 1, some 2] Φ)) =
        pullU R ![some 0, some 2, some 1, some 1] Φ := by
      rw [permAut_pullU_eq R (Equiv.swap (2 : Fin 4) 3) _ ![some 0, some 1, some 2, some 1]
        (by decide), permAut_pullU_eq R (Equiv.swap (1 : Fin 4) 2) _
          ![some 0, some 2, some 1, some 1] (by decide)]
    have fW1 := permAut_pullU_eq R (Equiv.swap (1 : Fin 4) 2) ![some 0, some 1, some 1, some 2]
      ![some 0, some 1, some 1, some 2] (by decide) Φ
    have fV2 := permAut_pullU_eq R (Equiv.swap (2 : Fin 4) 3) ![some 0, some 1, some 2, some 2]
      ![some 0, some 1, some 2, some 2] (by decide) Φ
    set a₀ := pullU R ![some 0, some 1, some 2, none] Φ
    set b₀ := pullU R ![some 0, some 0, some 1, some 2] Φ
    set w₁ := pullU R ![some 0, some 1, some 1, some 2] Φ
    set w₂ := pullU R ![some 0, some 1, some 2, some 2] Φ
    set u := pullU R ![none, some 0, some 1, some 2] Φ
    set x := pullU R ![none, some 0, some 1, none] r
    set y := pullU R ![none, none, some 0, some 1] r
    set σ := permAut R (Fin 4) (Equiv.swap 1 2)
    set τ := permAut R (Fin 4) (Equiv.swap 2 3)
    have hb : b₀ = w₂⁻¹ * u * w₁ * a₀ := by
      rw [mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc u]
      exact pent.symm
    rw [hb]
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, fA, fR, fU, fW, fW1, fV2]
    rw [← hex]
    have k1 : w₁ * x * w₁⁻¹ = x := by rw [hc1, mul_inv_cancel_right]
    have k2 : σ w₂ * pullU R ![none, some 0, none, some 1] r * (σ w₂)⁻¹ =
        pullU R ![none, some 0, none, some 1] r := by
      rw [← fR, hc2'.eq, mul_inv_cancel_right]
    conv_rhs => rw [← k1, ← k2]
    group
  · simp only [gen, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, SemidirectProduct.inv_right, inv_one, one_mul, mul_one]

end BraidRep

end StrandChord
