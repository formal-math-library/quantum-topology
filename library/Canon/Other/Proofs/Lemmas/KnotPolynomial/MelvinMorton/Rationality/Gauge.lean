import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Rationality.Basic

/-!
# The gauge between the two normalisations of a crossing

With a height function on the edges the weight of a labelling in `A` and `Z` is a power of
`A⁴ Z⁻⁴` times its weight in `Q = A⁴` and `T = Z⁴`: on a flow the differences of the heights,
weighted by the labels, add up to zero.

## Main results

* `Canon.MelvinMorton.sum_sign_mul_eq_zero`
* `Canon.MelvinMorton.colourStateWeight_eq_normStateWeight`
-/

noncomputable section

open Finset

namespace Canon.MelvinMorton

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The balanced binomial coefficient at `A ^ 2` is the Gaussian one at `A ^ 4`, shifted. -/
theorem qBinom_sq_eq_gaussian (A : Rˣ) : ∀ n k : ℕ,
    qBinom (A ^ 2) n k = ((A ^ (-2 * (k : ℤ) * ((n : ℤ) - k)) : Rˣ) : R) *
      gaussian ((A ^ (4 : ℤ) : Rˣ) : R) n k
  | _, 0 => by simp [gaussian_zero_right]
  | 0, k + 1 => by simp [gaussian, qBinom_zero_succ]
  | n + 1, k + 1 => by
    have h1 : ((A ^ 2) ^ ((k : ℤ) + 1) * A ^ (-2 * ((k + 1 : ℕ) : ℤ) * ((n : ℤ) - (k + 1 : ℕ))) :
        Rˣ) = A ^ (-2 * ((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - (k + 1 : ℕ))) *
          (A ^ (4 : ℤ)) ^ (k + 1) := by
      rw [← zpow_natCast A 2, ← zpow_mul, ← zpow_natCast (A ^ (4 : ℤ)), ← zpow_mul, ← zpow_add,
        ← zpow_add]
      congr 1
      push_cast
      ring
    have h2 : ((A ^ 2) ^ ((k : ℤ) - n) * A ^ (-2 * (k : ℤ) * ((n : ℤ) - k)) : Rˣ) =
        A ^ (-2 * ((k + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - (k + 1 : ℕ))) := by
      rw [← zpow_natCast A 2, ← zpow_mul, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [qBinom_succ_succ, qBinom_sq_eq_gaussian A n (k + 1), qBinom_sq_eq_gaussian A n k, gaussian,
      ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, h1, h2, Units.val_mul,
      Units.val_pow_eq_pow_val]
    ring

variable {D : LinkDiagram} {p : Fin D.numCrossings × Bool → ℤ}

/-- On a flow the differences of the heights, weighted by the labels, add up to zero. -/
theorem sum_sign_mul_eq_zero (hp : IsHeight D p) {l : Fin D.numCrossings × Bool → ℕ}
    (hl : IsFlow D l) :
    ∑ c, D.sign c * ((l (c, true) : ℤ) - l (c, false) +
      ((l (c, false) - l (D.nextVisit (c, false)) : ℕ) : ℤ)) = 0 := by
  have hpair : ∀ f : Fin D.numCrossings × Bool → ℤ, ∑ v, f v = ∑ c, (f (c, true) + f (c, false)) :=
    fun f => by rw [Fintype.sum_prod_type]; simp
  have h := Equiv.sum_comp D.nextVisit fun v => p v * (l v : ℤ)
  rw [hpair, hpair, ← sub_eq_zero, ← sum_sub_distrib] at h
  rw [← neg_eq_zero, ← sum_neg_distrib, ← h]
  refine sum_congr rfl fun c _ => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hp c
  obtain ⟨hle, hsum⟩ := hl c
  rw [h₁, h₂, Nat.cast_sub hle]
  have hsum' : (l (D.nextVisit (c, true)) : ℤ) =
      l (c, false) + l (c, true) - l (D.nextVisit (c, false)) := by omega
  rw [hsum', ← h₃]
  ring

variable (A Z : Rˣ)

/-- An entry in `A` and `Z` is that in `Q = A⁴` and `T = Z⁴` up to the gauge of the heights. -/
theorem colourEntry_eq_normEntry (pos : Bool) (a b k : ℕ) :
    colourEntry A Z pos a b k =
      (((Z ^ (-2 : ℤ) * A ^ (2 : ℤ)) ^ (if pos then 1 else -1 : ℤ) *
        (Z ^ (2 : ℤ) * A ^ (2 : ℤ)) ^
          (-((if pos then 1 else -1 : ℤ) * ((b : ℤ) - a + k))) : Rˣ) : R) *
        normEntry (A ^ (4 : ℤ)) (Z ^ (4 : ℤ)) pos a b k := by
  have hcomb : ∀ x y x' y' : ℤ, (Z ^ x * A ^ y) * (Z ^ x' * A ^ y') =
      Z ^ (x + x') * A ^ (y + y') := fun x y x' y' => by
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]
  set ρ : Rˣ := stepUnit (Z ^ (4 : ℤ)) pos with hρ
  have hfac : ∀ i : ℕ, loweringFactor A Z pos a i =
      ((Z ^ (if pos then 2 else -2 : ℤ) * A ^ (-(2 * ((i : ℤ) - a))) : Rˣ) : R) *
        ((ρ : R) * (((Z ^ (4 : ℤ) * (A ^ (4 : ℤ)) ^ ((i : ℤ) - a) : Rˣ) : R) - 1)) := fun i => by
    rw [loweringFactor, ← zpow_mul]
    generalize (i : ℤ) - a = x
    cases pos
    · have e : (Z ^ (-2 : ℤ) * A ^ (-(2 * x))) * (Z ^ (4 : ℤ) * A ^ (4 * x)) =
          Z ^ (2 : ℤ) * A ^ (2 * x) := by
        rw [hcomb]; norm_num; ring_nf
      have e' := congrArg Units.val e
      simp only [hρ, stepUnit, Bool.false_eq_true, if_false, Units.val_neg, Units.val_one,
        Units.val_mul] at e' ⊢
      linear_combination e'
    · have e₁ : (Z ^ (2 : ℤ) * A ^ (-(2 * x))) * (Z ^ (4 : ℤ))⁻¹ =
          Z ^ (-2 : ℤ) * A ^ (-(2 * x)) := by
        rw [mul_right_comm, ← zpow_neg, ← zpow_add]; norm_num
      have e₂ : (Z ^ (-2 : ℤ) * A ^ (-(2 * x))) * (Z ^ (4 : ℤ) * A ^ (4 * x)) =
          Z ^ (2 : ℤ) * A ^ (2 * x) := by
        rw [hcomb]; norm_num; ring_nf
      have e₁' := congrArg Units.val e₁
      have e₂' := congrArg Units.val e₂
      simp only [hρ, stepUnit, if_true, one_mul, Units.val_mul] at e₁' e₂' ⊢
      linear_combination -e₂' - (((Z ^ (4 : ℤ) : Rˣ) : R) * ((A ^ (4 * x) : Rˣ) : R) - 1) * e₁'
  rw [colourEntry, normEntry, prod_congr rfl fun i _ => hfac i, prod_mul_distrib,
    qBinom_sq_eq_gaussian]
  have hprod : ∀ j : ℕ, ∏ i ∈ range j,
      ((Z ^ (if pos then 2 else -2 : ℤ) * A ^ (-(2 * ((i : ℤ) - a))) : Rˣ) : R) =
        ((Z ^ ((if pos then 2 else -2 : ℤ) * j) *
          A ^ (2 * (a : ℤ) * j - (j : ℤ) * ((j : ℤ) - 1)) : Rˣ) : R) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ, ih, ← Units.val_mul, mul_mul_mul_comm, ← zpow_add, ← zpow_add]
      congr 3 <;> push_cast <;> ring
  rw [hprod]
  have htri : 2 * (((k + 1).choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by
    have h := Nat.add_one_mul_choose_eq k 1
    rw [Nat.choose_one_right] at h
    have h' : 2 * (k + 1).choose 2 = k * (k + 1) := by linarith
    exact_mod_cast h'
  have key : (leadingUnit Z pos ^ ((a : ℤ) + b + 1) * A ^ entryShift pos a b k : Rˣ) *
        A ^ (-2 * (k : ℤ) * ((a : ℤ) - k)) *
        (Z ^ ((if pos then 2 else -2 : ℤ) * k) * A ^ (2 * (a : ℤ) * k - (k : ℤ) * ((k : ℤ) - 1))) =
      (Z ^ (-2 : ℤ) * A ^ (2 : ℤ)) ^ (if pos then 1 else -1 : ℤ) *
        (Z ^ (2 : ℤ) * A ^ (2 : ℤ)) ^ (-((if pos then 1 else -1 : ℤ) * ((b : ℤ) - a + k))) *
        ((Z ^ (4 : ℤ)) ^ ((if pos then -1 else 1 : ℤ) * ((a : ℤ) - k)) *
          (A ^ (4 : ℤ)) ^ entryPower pos a b k) := by
    simp only [leadingUnit, mul_zpow, ← zpow_mul]
    rw [mul_assoc _ (A ^ entryShift pos a b k) (A ^ (-2 * (k : ℤ) * ((a : ℤ) - k))), ← zpow_add,
      hcomb, hcomb, hcomb]
    cases pos
    · simp only [entryShift, entryPower, Bool.false_eq_true, if_false]
      congr 2 <;> ring
    · simp only [entryShift, entryPower, if_true]
      congr 2 <;> linarith
  have key' := congrArg (fun u : Rˣ => (u : R)) key
  simp only [Units.val_mul] at key' ⊢
  linear_combination (gaussian ((A ^ (4 : ℤ) : Rˣ) : R) a k *
    ∏ i ∈ range k, (ρ : R) * (((Z ^ (4 : ℤ) * (A ^ (4 : ℤ)) ^ ((i : ℤ) - a) : Rˣ) : R) - 1)) * key'

/-- The weight of a crossing in `A` and `Z` is that in `Q = A⁴` and `T = Z⁴` up to the gauge of the
heights. -/
theorem colourWeight_eq_normCrossing (pos : Bool) (u l u' l' : ℕ) :
    colourWeight A Z pos u l u' l' =
      (((Z ^ (-2 : ℤ) * A ^ (2 : ℤ)) ^ (if pos then 1 else -1 : ℤ) *
        (Z ^ (2 : ℤ) * A ^ (2 : ℤ)) ^
          (-((if pos then 1 else -1 : ℤ) * ((u : ℤ) - l + (l - l' : ℕ)))) : Rˣ) : R) *
        normCrossing (A ^ (4 : ℤ)) (Z ^ (4 : ℤ)) pos u l u' l' := by
  rw [colourWeight, normCrossing]
  by_cases h : l' ≤ l ∧ l' + u' = l + u
  · rw [if_pos h, if_pos h]
    exact colourEntry_eq_normEntry A Z pos l u _
  · rw [if_neg h, if_neg h, mul_zero]

/-- A labelling that is no flow has weight zero in `Q` and `T`. -/
theorem normStateWeight_eq_zero (Q T : Rˣ) (s : Fin D.numCrossings × Bool → ℤ)
    (v₀ : Fin D.numCrossings × Bool) {l : Fin D.numCrossings × Bool → ℕ} (h : ¬ IsFlow D l) :
    normStateWeight Q T D s v₀ l = 0 := by
  obtain ⟨c, hc⟩ := not_forall.1 h
  rw [normStateWeight, LinkDiagram.stateWeight, prod_eq_zero (mem_univ c), zero_mul]
  exact if_neg hc

/-- A ring map takes an entry in `Q` and `T` to the entry at their images. -/
theorem map_normEntry (φ : R →+* S) (Q T : Rˣ) (pos : Bool) (a b k : ℕ) :
    φ (normEntry Q T pos a b k) =
      normEntry (Units.map φ.toMonoidHom Q) (Units.map φ.toMonoidHom T) pos a b k := by
  have hz : ∀ (u : Rˣ) (m : ℤ), φ (u ^ m : Rˣ) = ((Units.map φ.toMonoidHom u ^ m : Sˣ) : S) :=
    fun u m => by rw [← map_zpow]; rfl
  have hs : φ (stepUnit T pos : R) = (stepUnit (Units.map φ.toMonoidHom T) pos : S) := by
    cases pos <;> simp [stepUnit, ← map_inv]
  simp only [normEntry, map_mul, map_prod, map_sub, map_one, map_gaussian, Units.val_mul, hz, hs]
  rfl

/-- A ring map takes a weight in `Q` and `T` to the weight at their images. -/
theorem map_normStateWeight (φ : R →+* S) (Q T : Rˣ) (s : Fin D.numCrossings × Bool → ℤ)
    (v₀ : Fin D.numCrossings × Bool) (l : Fin D.numCrossings × Bool → ℕ) :
    φ (normStateWeight Q T D s v₀ l) =
      normStateWeight (Units.map φ.toMonoidHom Q) (Units.map φ.toMonoidHom T) D s v₀ l := by
  rw [normStateWeight, normStateWeight, LinkDiagram.stateWeight, LinkDiagram.stateWeight,
    map_mul, map_prod, map_prod]
  refine congrArg₂ _ (prod_congr rfl fun c _ => ?_) (prod_congr rfl fun v _ => ?_)
  · rw [normCrossing, normCrossing]
    split_ifs
    · exact map_normEntry φ Q T _ _ _ _
    · exact map_zero φ
  · rcases eq_or_ne v v₀ with rfl | h
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne h, ← map_zpow]
      rfl

/-- With a height function the weight in `A` and `Z` is a power of `A⁴ Z⁻⁴` times that in
`Q = A⁴` and `T = Z⁴`. -/
theorem colourStateWeight_eq_normStateWeight (hp : IsHeight D p)
    (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool) {e : ℤ}
    (he : 2 * e = D.writhe + ∑ v ∈ univ.erase v₀, s v) (l : Fin D.numCrossings × Bool → ℕ) :
    colourStateWeight D A Z s v₀ l = ((((Z ^ (4 : ℤ))⁻¹ * A ^ (4 : ℤ)) ^ e : Rˣ) : R) *
      normStateWeight (A ^ (4 : ℤ)) (Z ^ (4 : ℤ)) D s v₀ l := by
  by_cases hl : IsFlow D l
  swap
  · rw [colourStateWeight_eq_zero _ _ s hl, normStateWeight_eq_zero _ _ s v₀ hl, mul_zero]
  set U : Rˣ := Z ^ (-2 : ℤ) * A ^ (2 : ℤ)
  set G : Rˣ := Z ^ (2 : ℤ) * A ^ (2 : ℤ)
  have hedge : ∀ v ∈ univ.erase v₀,
      Function.update (fun v => edgeWeight A Z (s v)) v₀ 1 v (l v) =
        ((U ^ s v : Rˣ) : R) * Function.update
          (fun v (a : ℕ) => (((A ^ (4 : ℤ)) ^ (s v * a) : Rˣ) : R)) v₀ 1 v (l v) := fun v hv => by
    rw [Function.update_of_ne (ne_of_mem_erase hv), Function.update_of_ne (ne_of_mem_erase hv),
      edgeWeight, ← Units.val_mul]
    congr 1
    simp only [U, mul_zpow, ← zpow_mul, mul_assoc, ← zpow_add]
    congr 2 <;> ring
  have hU : (U ^ (2 * e) : Rˣ) = ((Z ^ (4 : ℤ))⁻¹ * A ^ (4 : ℤ)) ^ e := by
    rw [zpow_mul]
    congr 1
    simp only [U, mul_zpow, ← zpow_mul, ← zpow_neg]
    congr 2
  rw [colourStateWeight, normStateWeight, LinkDiagram.stateWeight, LinkDiagram.stateWeight,
    ← mul_prod_erase univ (fun v => Function.update (fun v => edgeWeight A Z (s v)) v₀ 1 v (l v))
      (mem_univ v₀),
    ← mul_prod_erase univ (fun v => Function.update
      (fun v (a : ℕ) => (((A ^ (4 : ℤ)) ^ (s v * a) : Rˣ) : R)) v₀ 1 v (l v)) (mem_univ v₀),
    Function.update_self, Function.update_self, Pi.one_apply, one_mul, one_mul,
    prod_congr rfl hedge, prod_mul_distrib, prod_val_zpow,
    prod_congr rfl fun c _ => colourWeight_eq_normCrossing A Z (D.isPositive c) (l (c, true))
      (l (c, false)) (l (D.nextVisit (c, true))) (l (D.nextVisit (c, false))),
    prod_mul_distrib]
  simp only [Units.val_mul, prod_mul_distrib, prod_val_zpow, sum_neg_distrib]
  have h0 := sum_sign_mul_eq_zero hp hl
  simp only [LinkDiagram.sign] at h0
  rw [h0, neg_zero, zpow_zero, Units.val_one, mul_one,
    show ∑ c, (if D.isPositive c then 1 else -1 : ℤ) = D.writhe from rfl]
  have hconst : ((U ^ D.writhe : Rˣ) : R) * ((U ^ ∑ v ∈ univ.erase v₀, s v : Rˣ) : R) =
      ((((Z ^ (4 : ℤ))⁻¹ * A ^ (4 : ℤ)) ^ e : Rˣ) : R) := by
    rw [← hU, he, zpow_add, Units.val_mul]
  rw [← hconst]
  ring

end Canon.MelvinMorton

end
