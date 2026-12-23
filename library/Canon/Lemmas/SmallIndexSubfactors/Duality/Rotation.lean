import Canon.Lemmas.SmallIndexSubfactors.Duality.ReflectionSquare

/-!
# The rotation of a level of a standard λ-lattice

The reflection about `k` followed by the inverse of the shift brings `A 0 k` back to `A 0 k` for
even `k`, and to `A 1 (k + 1)`, the `k`-th level of the dual lattice, for odd `k`. This is the
rotation by half a turn of the `k`-box spaces, or the duality of the bimodules, read as a star
anti-isomorphism; at even `k` it is an involution.

## Main results

* `SmallIndexSubfactors.rotation`: the rotation; `rotation_mul`, `rotation_star`, `tr_rotation`.
* `SmallIndexSubfactors.rotation_rotation`: at an even level it is an involution.
* `SmallIndexSubfactors.rotation_succ_of_even`, `rotation_succ_of_odd`: one level up.
* `SmallIndexSubfactors.rotation_succ_of_mem_one`: on `A 1 (k + 1)` at even `k` it is the rotation
  of the dual lattice.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

variable (L) in
/-- The rotation of level `k`: the element whose `k / 2`-fold shift is the reflection about
`k`. -/
noncomputable def rotation (k : ℕ) (x : 𝔄) : 𝔄 :=
  Function.invFun L.shift^[k / 2] (reflect L k x)

/-- The reflection of `x` has an inverse image under the iterated shift in the level or in that
of the dual. -/
theorem exists_iterate_shift_eq_reflect (k : ℕ) (x : 𝔄) :
    ∃ w ∈ L.alg (k % 2) (k % 2 + k), L.shift^[k / 2] w = reflect L k x :=
  exists_iterate_shift_eq (k / 2) (L.alg_mono _ _ _ _ (by omega) (by omega) (reflect_mem k x))

/-- The defining property of the rotation. -/
theorem iterate_shift_rotation (k : ℕ) (x : 𝔄) :
    L.shift^[k / 2] (rotation L k x) = reflect L k x := by
  obtain ⟨w, -, hw⟩ := exists_iterate_shift_eq_reflect (L := L) k x
  exact Function.invFun_eq ⟨w, hw⟩

/-- The defining property determines the rotation. -/
theorem rotation_eq {k : ℕ} {x w : 𝔄} (h : L.shift^[k / 2] w = reflect L k x) :
    rotation L k x = w :=
  iterate_shift_injective (k / 2) ((iterate_shift_rotation k x).trans h.symm)

/-- The rotation of level `k` lands in `A 0 k` for even `k` and in `A 1 (k + 1)` for odd `k`. -/
theorem rotation_mem (k : ℕ) (x : 𝔄) : rotation L k x ∈ L.alg (k % 2) (k % 2 + k) := by
  obtain ⟨w, hwm, hw⟩ := exists_iterate_shift_eq_reflect (L := L) k x
  rwa [rotation_eq hw]

/-- At an even level the rotation stays in the level. -/
theorem rotation_mem_of_even {k : ℕ} (hk : Even k) (x : 𝔄) : rotation L k x ∈ L.alg 0 k := by
  have := Nat.even_iff.1 hk
  exact L.alg_mono _ _ _ _ (by omega) (by omega) (rotation_mem k x)

/-- At an odd level the rotation lands in the level of the dual lattice. -/
theorem rotation_mem_of_odd {k : ℕ} (hk : Odd k) (x : 𝔄) :
    rotation L k x ∈ L.alg 1 (k + 1) := by
  have := Nat.odd_iff.1 hk
  exact L.alg_mono _ _ _ _ (by omega) (by omega) (rotation_mem k x)

/-- The rotation is homogeneous. -/
theorem rotation_smul (k : ℕ) (c : ℂ) (x : 𝔄) : rotation L k (c • x) = c • rotation L k x :=
  rotation_eq (by rw [iterate_shift_smul, iterate_shift_rotation, map_smul])

/-- The iterates of the shift are additive. -/
theorem iterate_shift_add (i : ℕ) (x y : 𝔄) :
    L.shift^[i] (x + y) = L.shift^[i] x + L.shift^[i] y := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply, shift_add, ih]

/-- The rotation is additive. -/
theorem rotation_add (k : ℕ) (x y : 𝔄) :
    rotation L k (x + y) = rotation L k x + rotation L k y :=
  rotation_eq (by rw [iterate_shift_add, iterate_shift_rotation, iterate_shift_rotation, map_add])

variable (L) in
/-- The rotation as a linear map. -/
noncomputable def rotationLinear (k : ℕ) : 𝔄 →ₗ[ℂ] 𝔄 where
  toFun := rotation L k
  map_add' := rotation_add k
  map_smul' := rotation_smul k

/-- The rotation fixes `0`. -/
theorem rotation_zero (k : ℕ) : rotation L k (0 : 𝔄) = 0 :=
  (rotationLinear L k).map_zero

/-- The rotation reverses products. -/
theorem rotation_mul (hst : L.IsStandard) {k : ℕ} {x y : 𝔄} (hx : x ∈ L.alg 0 k)
    (hy : y ∈ L.alg 0 k) : rotation L k (x * y) = rotation L k y * rotation L k x :=
  rotation_eq (by
    rw [iterate_shift_mul, iterate_shift_rotation, iterate_shift_rotation, reflect_mul hst hx hy])

/-- The rotation commutes with the involution. -/
theorem rotation_star (hst : L.IsStandard) {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    rotation L k (star x) = star (rotation L k x) :=
  rotation_eq (by rw [iterate_shift_star, iterate_shift_rotation, reflect_star hst hx])

/-- The rotation preserves the trace. -/
theorem tr_rotation {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) : L.tr (rotation L k x) = L.tr x := by
  rw [← tr_iterate_shift (k / 2) (rotation L k x), iterate_shift_rotation, tr_reflect hx]

/-- The rotation is injective on `A 0 k`. -/
theorem eq_of_rotation_eq {k : ℕ} {x x' : 𝔄} (hx : x ∈ L.alg 0 k) (hx' : x' ∈ L.alg 0 k)
    (h : rotation L k x = rotation L k x') : x = x' :=
  eq_of_reflect_eq hx hx' (by
    rw [← iterate_shift_rotation, h, iterate_shift_rotation])

/-- The rotation maps `A 0 k` onto the level of the lattice or of its dual. -/
theorem exists_rotation_eq {k : ℕ} {w : 𝔄} (hw : w ∈ L.alg (k % 2) (k % 2 + k)) :
    ∃ x ∈ L.alg 0 k, rotation L k x = w := by
  obtain ⟨x, hx, h⟩ := exists_reflect_eq (L := L) (k := k) (w := L.shift^[k / 2] w)
    (L.alg_mono _ _ _ _ (by omega) (by omega) ((iterate_shift_mem_iff (k / 2)).2 hw))
  exact ⟨x, hx, rotation_eq h.symm⟩

/-- At an even level the rotation is an involution. -/
theorem rotation_rotation (hst : L.IsStandard) {k : ℕ} (hk : Even k) {x : 𝔄}
    (hx : x ∈ L.alg 0 k) : rotation L k (rotation L k x) = x :=
  rotation_eq (reflect_eq_iterate_shift_of_reflect hst
    (Nat.two_mul_div_two_of_even hk).symm hx (rotation_mem_of_even hk x)
    (iterate_shift_rotation k x).symm).symm

/-- An element of `A 0 k`, `k` odd, has the same rotation at level `k + 1`. -/
theorem rotation_succ_of_odd {k : ℕ} (hk : Odd k) {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    rotation L (k + 1) x = rotation L k x := by
  have := Nat.odd_iff.1 hk
  refine rotation_eq ?_
  rw [reflect_succ hx, show (k + 1) / 2 = k / 2 + 1 by omega, Function.iterate_succ_apply',
    iterate_shift_rotation]

/-- An element of `A 0 k`, `k` even, has the shifted rotation at level `k + 1`. -/
theorem rotation_succ_of_even {k : ℕ} (hk : Even k) {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    rotation L (k + 1) x = L.shift (rotation L k x) := by
  have := Nat.even_iff.1 hk
  refine rotation_eq ?_
  rw [reflect_succ hx, show (k + 1) / 2 = k / 2 by omega, ← Function.iterate_succ_apply,
    Function.iterate_succ_apply', iterate_shift_rotation]

/-- An element of `A 0 k` has the shifted rotation two levels up. -/
theorem rotation_add_two {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    rotation L (k + 2) x = L.shift (rotation L k x) := by
  have hx' : x ∈ L.alg 0 (k + 1) := L.mem_alg_zero_of_le (by omega) hx
  rcases Nat.even_or_odd k with hk | hk
  · rw [rotation_succ_of_odd hk.add_one hx', rotation_succ_of_even hk hx]
  · rw [rotation_succ_of_even hk.add_one hx', rotation_succ_of_odd hk hx]

/-- The shift of the dual lattice is that of the lattice. -/
theorem coe_dual_shift (x : L.dualCarrier) :
    ((L.dual.shift x : L.dualCarrier) : 𝔄) = L.shift (x : 𝔄) := by
  obtain ⟨n, hn⟩ := L.dual.exists_mem_alg x
  obtain ⟨hy, he⟩ := isShift_shift (L := L.dual) hn
  have hy' : ((L.dual.shift x : L.dualCarrier) : 𝔄) ∈ L.alg 3 (0 + n + 2 + 1) := hy
  have hn' : (x : 𝔄) ∈ L.alg 1 (n + 1) := hn
  have he' := congrArg (fun z : L.dualCarrier => (z : 𝔄)) he
  simp only [MulMemClass.coe_mul, coe_dual_asc] at he'
  exact (shift_eq (i := 1) (m := n) (L.alg_mono _ _ _ _ le_rfl (by omega) hn')
    ⟨L.alg_mono _ _ _ _ le_rfl (by omega) hy', he'⟩).symm

/-- The iterated shift of the dual lattice is that of the lattice. -/
theorem coe_dual_iterate_shift (i : ℕ) (x : L.dualCarrier) :
    ((L.dual.shift^[i] x : L.dualCarrier) : 𝔄) = L.shift^[i] (x : 𝔄) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, ih, coe_dual_shift, Function.iterate_succ_apply]

/-- On `A 1 (k + 1)`, `k` even, the rotation of level `k + 1` is the rotation of level `k` of the
dual lattice. -/
theorem rotation_succ_of_mem_one {k : ℕ} (hk : Even k) {x : L.dualCarrier}
    (hx : x ∈ L.dual.alg 0 k) :
    rotation L (k + 1) (x : 𝔄) = ((rotation L.dual k x : L.dualCarrier) : 𝔄) := by
  have := Nat.even_iff.1 hk
  refine rotation_eq ?_
  rw [show (k + 1) / 2 = k / 2 by omega, ← coe_dual_iterate_shift, iterate_shift_rotation,
    reflect_succ_of_mem_one hx]

/-- At level `m + 2` the rotation sends `e (m + 1)` to `e 1` or, at an odd level, to `e 2`. -/
theorem rotation_e_pred (m : ℕ) : rotation L (m + 2) (L.e (m + 1)) = L.e (m % 2 + 1) :=
  rotation_eq (by
    rw [iterate_shift_e _ (by omega), reflect_e_pred]
    congr 1
    omega)

end SmallIndexSubfactors
