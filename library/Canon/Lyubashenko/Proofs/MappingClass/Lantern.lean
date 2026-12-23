/-
The wide twist of a lantern from the chain relation.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Moves
import Canon.Surface.Wajnryb.Proofs.Words

/-!
# The twist round three holes

Let `y 1, …, y 6` be a chain, let `y 0` cross only `y 4`, and let the three-chain relation hold.
An element `E` that commutes with `y 0, …, y 5`, braids with `y 6` and completes the lantern of
`y 0` and its two conjugates is the conjugate of `y 0` by Wajnryb's widening word. The sixth power
of the product up the chain moves `y 0` to its other circle, and this replaces the lantern.

## Main results

* `Lyubashenko.MappingClass.IsLanternChain.widen_eq`
-/

open Braid Surface.Wajnryb

namespace Lyubashenko.MappingClass

variable {G : Type*} [Group G]

/-- A chain of six with an extra member crossing the fourth, and the relation of three. -/
structure IsLanternChain (y : ℕ → G) : Prop where
  /-- Neighbours braid. -/
  braid : ∀ i, 1 ≤ i → i < 6 → Braids (y i) (y (i + 1))
  /-- The others commute. -/
  comm : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ 6 → Commute (y i) (y j)
  /-- The extra member crosses the fourth. -/
  braid_zero : Braids (y 0) (y 4)
  /-- The extra member misses the others. -/
  comm_zero : ∀ i, 1 ≤ i → i ≤ 6 → i ≠ 4 → Commute (y 0) (y i)
  /-- The chain relation of three. -/
  chain : (y 1 * y 2 * y 3) ^ 4 = y 0 * otherWord y

/-- The generators of the braid group on seven strands. -/
private abbrev S (i : Fin 6) : BraidGroup 7 := BraidGroup.σ i

/-- A power of a product from the moves of its last factor through the others. -/
private theorem pow_of_steps {M : Type*} [Monoid M] {p u : M} {D : ℕ → M} {n : ℕ} (h0 : D 0 = 1)
    (hD : ∀ k < n, D k * u = p * D (k + 1)) : u ^ n = p ^ n * D n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [pow_succ, ih fun k hk => hD k (Nat.lt_succ_of_lt hk), mul_assoc, hD n (Nat.lt_succ_self n),
      ← mul_assoc, ← pow_succ]

/-- The members downwards from a top one. -/
private def down (t : ℕ) : ℕ → BraidGroup 7
  | 0 => 1
  | k + 1 => down t k * S ⟨(t - k) % 6, Nat.mod_lt _ (by norm_num)⟩

private theorem braid_steps :
    (∀ k < 6, down 5 k * (S 0 * S 1 * S 2 * S 3 * S 4 * S 5) =
      S 0 * S 1 * S 2 * S 3 * S 4 * down 5 (k + 1)) ∧
    (∀ k < 5, down 4 k * (S 0 * S 1 * S 2 * S 3 * S 4) =
      S 0 * S 1 * S 2 * S 3 * down 4 (k + 1)) ∧
    (∀ k < 4, down 3 k * (S 0 * S 1 * S 2 * S 3) = S 0 * S 1 * S 2 * down 3 (k + 1)) := by
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
    interval_cases k <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

private theorem braid_seven_pow :
    let M := S 3 * S 2 * S 1 * S 0 * S 0 * S 1 * S 2 * S 3
    (S 0 * S 1 * S 2 * S 3 * S 4 * S 5) ^ 7 =
      (S 0 * S 1 * S 2) ^ 4 * M * (S 4 * M * S 4) * (S 5 * S 4 * M * S 4 * S 5) := by
  intro M
  have e5 : down 5 6 = S 5 * S 4 * S 3 * S 2 * S 1 * S 0 := by simp only [down, one_mul]; rfl
  have e4 : down 4 5 = S 4 * S 3 * S 2 * S 1 * S 0 := by simp only [down, one_mul]; rfl
  have e3 : down 3 4 = S 3 * S 2 * S 1 * S 0 := by simp only [down, one_mul]; rfl
  rw [pow_succ, pow_of_steps rfl braid_steps.1, e5,
    pow_succ (S 0 * S 1 * S 2 * S 3 * S 4), pow_of_steps rfl braid_steps.2.1, e4,
    pow_succ (S 0 * S 1 * S 2 * S 3), pow_of_steps rfl braid_steps.2.2, e3]
  simp only [M, mul_assoc]

private theorem braid_seven_powers :
    let U := S 0 * S 1 * S 2 * S 3 * S 4 * S 5
    let M := S 3 * S 2 * S 1 * S 0 * S 0 * S 1 * S 2 * S 3
    let W := (S 0 * S 1 * S 2) ^ 4
    U ^ 4 * ((S 2)⁻¹ * (S 1)⁻¹ * (S 3)⁻¹ * (S 2)⁻¹ * ((S 4)⁻¹ * (S 5)⁻¹ * (S 3)⁻¹ * (S 4)⁻¹) *
      (S 0 * S 1 * S 2 * S 3)) = M * W ∧
    U * U = S 1 * S 2 * S 0 * S 1 * (S 3 * S 4 * S 2 * S 3) * (S 4 * S 4 * S 5 * S 4) ∧
    W * M = M * W := by
  refine ⟨?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

private theorem braid_seven_pulls :
    let u := S 3 * S 4 * S 2 * S 3
    let m := S 1 * S 2 * S 0 * S 1
    S 2 * u = u * S 4 ∧ S 2 * (m * u) = m * u * S 0 ∧ S 3 * (m * u) = m * u * S 1 ∧
      S 4 * (m * u) = m * u * S 2 ∧
      S 5 * (m * u) = m * u * (S 5 * S 4 * S 3 * (S 5 * S 4)⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine braid_eq_of_reducedAction ?_ <;> decide +kernel

namespace IsLanternChain

variable {y : ℕ → G} (h : IsLanternChain y)
include h

/-- The braid homomorphism of the chain. -/
def hom : BraidGroup 7 →* G :=
  BraidGroup.lift (n := 7) (fun i => y (i.val + 1))
    (fun i j hij => (h.comm _ _ (by omega) (by omega) (by have := j.isLt; omega)).eq)
    (fun i j hij => by
      rw [← hij]
      exact h.braid (i.val + 1) (by omega) (by have := j.isLt; omega))

/-- The braid homomorphism sends the generators to the members. -/
private theorem hom_S :
    h.hom (S 0) = y 1 ∧ h.hom (S 1) = y 2 ∧ h.hom (S 2) = y 3 ∧ h.hom (S 3) = y 4 ∧
      h.hom (S 4) = y 5 ∧ h.hom (S 5) = y 6 :=
  ⟨BraidGroup.lift_σ (n := 7) _ _ _ 0, BraidGroup.lift_σ (n := 7) _ _ _ 1,
    BraidGroup.lift_σ (n := 7) _ _ _ 2, BraidGroup.lift_σ (n := 7) _ _ _ 3,
    BraidGroup.lift_σ (n := 7) _ _ _ 4, BraidGroup.lift_σ (n := 7) _ _ _ 5⟩

/-- The full twist of the first three commutes with the extra member. -/
theorem commute_zero_full : Commute (y 0) ((y 1 * y 2 * y 3) ^ 4) :=
  (((h.comm_zero 1 le_rfl (by omega) (by omega)).mul_right
    (h.comm_zero 2 (by omega) (by omega) (by omega))).mul_right
    (h.comm_zero 3 (by omega) (by omega) (by omega))).pow_right 4

/-- The other circle as a quotient. -/
theorem otherWord_eq : otherWord y = (y 0)⁻¹ * (y 1 * y 2 * y 3) ^ 4 := by
  rw [h.chain, inv_mul_cancel_left]

/-- The seventh power of the product up the chain carries the extra member to its other circle,
and so the wide word carries it where the third power does. -/
theorem cube_conj_zero :
    let U := y 1 * y 2 * y 3 * y 4 * y 5 * y 6
    let W := (y 3)⁻¹ * (y 2)⁻¹ * (y 4)⁻¹ * (y 3)⁻¹ * ((y 5)⁻¹ * (y 6)⁻¹ * (y 4)⁻¹ * (y 5)⁻¹) *
      (y 1 * y 2 * y 3 * y 4)
    W * y 0 * W⁻¹ = U ^ 3 * y 0 * (U ^ 3)⁻¹ := by
  intro U W
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.hom_S
  obtain ⟨h4, -, hWM⟩ := braid_seven_powers
  have h7 := braid_seven_pow
  replace h7 := congrArg h.hom h7
  replace h4 := congrArg h.hom h4
  replace hWM := congrArg h.hom hWM
  simp only [map_mul, map_inv, map_pow, e1, e2, e3, e4, e5, e6] at h7 h4 hWM
  set M := y 4 * y 3 * y 2 * y 1 * y 1 * y 2 * y 3 * y 4 with hM
  set F := (y 1 * y 2 * y 3) ^ 4 with hF
  set d := otherWord y with hd
  have m0 : M * y 0 * M⁻¹ = d := rfl
  have md : M * d * M⁻¹ = y 0 := by
    have hd' : d = (y 0)⁻¹ * F := h.otherWord_eq
    calc M * d * M⁻¹ = (M * y 0 * M⁻¹)⁻¹ * (M * F * M⁻¹) := by rw [hd']; group
      _ = ((y 0)⁻¹ * F)⁻¹ * F := by rw [m0, hd', conj_eq_of_mul_eq hWM.symm]
      _ = F⁻¹ * (y 0 * F) := by group
      _ = y 0 := by rw [h.commute_zero_full.eq, inv_mul_cancel_left]
  have fF : F * y 0 * F⁻¹ = y 0 := conj_eq_self h.commute_zero_full.symm
  have f0 : ∀ j, j = 5 ∨ j = 6 → y j * y 0 * (y j)⁻¹ = y 0 := fun j hj =>
    conj_eq_self (h.comm_zero j (by omega) (by omega) (by omega)).symm
  have fd : ∀ j, j = 5 ∨ j = 6 → y j * d * (y j)⁻¹ = d := fun j hj => by
    refine conj_eq_self ?_
    rw [hd, h.otherWord_eq]
    exact (h.comm_zero j (by omega) (by omega) (by omega)).symm.inv_right.mul_right
      ((((h.comm 1 j le_rfl (by omega) (by omega)).mul_left
        (h.comm 2 j (by omega) (by omega) (by omega))).mul_left
        (h.comm 3 j (by omega) (by omega) (by omega))).pow_left 4).symm
  have hU7 : U ^ 7 * y 0 * (U ^ 7)⁻¹ = d :=
    calc U ^ 7 * y 0 * (U ^ 7)⁻¹
        = F * (M * (y 5 * (M * (y 5 * (y 6 * (y 5 * (M * (y 5 * (y 6 * y 0 * (y 6)⁻¹) * (y 5)⁻¹) *
          M⁻¹) * (y 5)⁻¹) * (y 6)⁻¹) * (y 5)⁻¹) * M⁻¹) * (y 5)⁻¹) * M⁻¹) * F⁻¹ := by
          rw [show U ^ 7 = _ from h7]; group
      _ = d := by
          rw [f0 6 (.inr rfl), f0 5 (.inl rfl), m0, fd 5 (.inl rfl), fd 6 (.inr rfl),
            fd 5 (.inl rfl), md, f0 5 (.inl rfl), m0]
          refine conj_eq_self ?_
          rw [hd, h.otherWord_eq]
          exact h.commute_zero_full.symm.inv_right.mul_right (Commute.refl _)
  have hU4 : U ^ 4 * (W * y 0 * W⁻¹) * (U ^ 4)⁻¹ = d :=
    calc U ^ 4 * (W * y 0 * W⁻¹) * (U ^ 4)⁻¹ = U ^ 4 * W * y 0 * (U ^ 4 * W)⁻¹ := by group
      _ = M * (F * y 0 * F⁻¹) * M⁻¹ := by rw [show U ^ 4 * W = M * F from h4]; group
      _ = d := by rw [fF, m0]
  apply mul_left_cancel (a := U ^ 4)
  apply mul_right_cancel (b := (U ^ 4)⁻¹)
  rw [hU4, ← hU7]; group

/-- The square of the product up the chain carries the extra member to the shifted pair. -/
theorem sq_conj_zero :
    let U := y 1 * y 2 * y 3 * y 4 * y 5 * y 6
    U * U * y 0 * (U * U)⁻¹ = lanternWord y 0 := by
  intro U
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.hom_S
  have h2 := congrArg h.hom braid_seven_powers.2.1
  simp only [map_mul, e1, e2, e3, e4, e5, e6] at h2
  have hfix : y 5 * y 5 * y 6 * y 5 * y 0 * (y 5 * y 5 * y 6 * y 5)⁻¹ = y 0 := by
    have h5 := (h.comm_zero 5 (by omega) (by omega) (by omega)).symm
    exact conj_eq_self (((h5.mul_left h5).mul_left
      (h.comm_zero 6 (by omega) le_rfl (by omega)).symm).mul_left h5)
  calc U * U * y 0 * (U * U)⁻¹ = y 2 * y 3 * y 1 * y 2 * (y 4 * y 5 * y 3 * y 4) *
        (y 5 * y 5 * y 6 * y 5 * y 0 * (y 5 * y 5 * y 6 * y 5)⁻¹) *
          (y 2 * y 3 * y 1 * y 2 * (y 4 * y 5 * y 3 * y 4))⁻¹ := by
        rw [show U * U = _ from h2]; group
    _ = _ := by rw [hfix]; rfl

/-- How the pairs of the lantern lie to the members of the chain. -/
theorem pairs_commute :
    Commute (y 3) (lanternWord y 1) ∧ Commute (y 3) (lanternWord y 0) ∧
      Commute (y 4) (lanternWord y 0) ∧ Commute (y 5) (lanternWord y 0) ∧
      Braids (y 6) (lanternWord y 0) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h.hom_S
  obtain ⟨p1, p2, p3, p4, p5⟩ := braid_seven_pulls
  replace p1 := congrArg h.hom p1
  replace p2 := congrArg h.hom p2
  replace p3 := congrArg h.hom p3
  replace p4 := congrArg h.hom p4
  replace p5 := congrArg h.hom p5
  simp only [map_mul, map_inv, e1, e2, e3, e4, e5, e6] at p1 p2 p3 p4 p5
  have pull : ∀ {a c v : G}, a * v = v * c → v * c * v⁻¹ = a := fun h' => by
    rw [← h', mul_inv_cancel_right]
  have c0 : ∀ j, 1 ≤ j → j ≠ 4 → j ≤ 6 → Commute (y j) (y 0) := fun j a b c =>
    (h.comm_zero j a c b).symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := commute_conj (c0 5 (by omega) (by omega) (by omega)) (skipMover y)
    rwa [show skipMover y * y 5 * (skipMover y)⁻¹ = y 3 from pull p1] at this
  · have := commute_conj (c0 1 (by omega) (by omega) (by omega)) (shiftMover y)
    rwa [show shiftMover y * y 1 * (shiftMover y)⁻¹ = y 3 from pull p2] at this
  · have := commute_conj (c0 2 (by omega) (by omega) (by omega)) (shiftMover y)
    rwa [show shiftMover y * y 2 * (shiftMover y)⁻¹ = y 4 from pull p3] at this
  · have := commute_conj (c0 3 (by omega) (by omega) (by omega)) (shiftMover y)
    rwa [show shiftMover y * y 3 * (shiftMover y)⁻¹ = y 5 from pull p4] at this
  · have h0 := (Braids.conj h.braid_zero.symm (y 6 * y 5))
    rw [conj_eq_self ((c0 6 (by omega) (by omega) le_rfl).mul_left
      (c0 5 (by omega) (by omega) (by omega)))] at h0
    have h1 := h0.conj (shiftMover y)
    rwa [show shiftMover y * (y 6 * y 5 * y 4 * (y 6 * y 5)⁻¹) * (shiftMover y)⁻¹ = y 6 from
      pull p5] at h1

/-- **The wide twist.** An element that completes the lantern, commutes with the first members
and braids with the last is the conjugate of the extra member by the widening word. -/
theorem widen_eq {E : G} (hE : ∀ i, i ≤ 5 → Commute E (y i)) (hE6 : Braids E (y 6))
    (hL : y 0 * lanternWord y 1 * lanternWord y 0 = y 1 * y 3 * y 5 * E) :
    lanternWord y 2 = E := by
  obtain ⟨hK3, hB3, hB4, hB5, hB6⟩ := h.pairs_commute
  set K := lanternWord y 1 with hKdef
  set B := lanternWord y 0 with hBdef
  have c : ∀ i j, 1 ≤ i → i + 2 ≤ j → j ≤ 6 → Commute (y i) (y j) := h.comm
  have c0 := h.comm_zero
  -- the curve through the last loop
  set T := y 4 * y 5 * y 6 * (y 4 * y 5)⁻¹ with hT
  set Γ := y 0 * T * (y 0)⁻¹ with hΓ
  have hskip : (y 4 * y 5)⁻¹ * K * (y 4 * y 5) = y 3 * y 4 * y 0 * (y 3 * y 4)⁻¹ := by
    show (y 4 * y 5)⁻¹ * (skipMover y * y 0 * (skipMover y)⁻¹) * (y 4 * y 5) = _
    rw [skipMover]; group
  have hKT : Commute ((y 5)⁻¹ * K) T := by
    have hcomm : Commute ((y 4)⁻¹ * (y 3 * y 4 * y 0 * (y 3 * y 4)⁻¹)) (y 6) :=
      (c 4 6 (by omega) le_rfl le_rfl).inv_left.mul_left
        ((((c 3 6 (by omega) (by omega) le_rfl).mul_left (c 4 6 (by omega) le_rfl le_rfl)).mul_left
          (c0 6 (by omega) le_rfl (by omega))).mul_left
          ((c 3 6 (by omega) (by omega) le_rfl).mul_left
            (c 4 6 (by omega) le_rfl le_rfl)).inv_left)
    have := commute_conj hcomm (y 4 * y 5)
    rw [← hskip] at this
    have h4' : y 4 * y 5 * y 4 * (y 4 * y 5)⁻¹ = y 5 :=
      (congrArg (· * (y 4 * y 5)⁻¹) (h.braid 4 (by omega) (by omega))).trans (by group)
    convert this using 1
    rw [show y 4 * y 5 * ((y 4)⁻¹ * ((y 4 * y 5)⁻¹ * K * (y 4 * y 5))) * (y 4 * y 5)⁻¹ =
      (y 4 * y 5 * y 4 * (y 4 * y 5)⁻¹)⁻¹ * K by group, h4']
  have hTfix : ∀ i, i = 1 ∨ i = 2 → Commute (y i) T := fun i hi =>
    (((c i 4 (by omega) (by omega) (by omega)).mul_right
      (c i 5 (by omega) (by omega) (by omega))).mul_right
      (c i 6 (by omega) (by omega) le_rfl)).mul_right
        ((c i 4 (by omega) (by omega) (by omega)).mul_right
          (c i 5 (by omega) (by omega) (by omega))).inv_right
  -- the key exchange
  have hkey : E⁻¹ * Γ * E = B⁻¹ * (y 3 * T * (y 3)⁻¹) * B := by
    have hz : (y 0)⁻¹ * E * B⁻¹ * y 3 = (y 1)⁻¹ * ((y 5)⁻¹ * K) := by
      have hK : K = (y 0)⁻¹ * (y 1 * y 3 * y 5 * E) * B⁻¹ := by rw [← hL]; group
      have h0 : Commute (y 0) (y 1 * y 3 * y 5) :=
        ((c0 1 le_rfl (by omega) (by omega)).mul_right
          (c0 3 (by omega) (by omega) (by omega))).mul_right
          (c0 5 (by omega) (by omega) (by omega))
      calc (y 0)⁻¹ * E * B⁻¹ * y 3
          = ((y 0)⁻¹ * (y 1 * y 3 * y 5)⁻¹) * (y 1 * y 3 * y 5 * E) * B⁻¹ * y 3 := by group
        _ = (y 1 * y 3 * y 5)⁻¹ * ((y 0)⁻¹ * (y 1 * y 3 * y 5 * E) * B⁻¹) * y 3 := by
            rw [h0.inv_inv.eq]; group
        _ = (y 5)⁻¹ * (y 3)⁻¹ * (y 1)⁻¹ * (K * y 3) := by rw [← hK]; group
        _ = (y 5)⁻¹ * (y 3)⁻¹ * ((y 1)⁻¹ * y 3) * K := by rw [← hK3.eq]; group
        _ = ((y 5)⁻¹ * (y 1)⁻¹) * K := by
            rw [(c 1 3 le_rfl (by omega) (by omega)).inv_left.eq]; group
        _ = _ := by rw [((c 1 5 le_rfl (by omega) (by omega)).inv_inv).symm.eq]; group
    have hcm : Commute ((y 0)⁻¹ * E * B⁻¹ * y 3) T := by
      rw [hz]; exact (hTfix 1 (.inl rfl)).inv_left.mul_left hKT
    calc E⁻¹ * Γ * E = E⁻¹ * y 0 * (T * ((y 0)⁻¹ * E * B⁻¹ * y 3)) * (y 3)⁻¹ * B := by
          rw [hΓ]; group
      _ = E⁻¹ * y 0 * (((y 0)⁻¹ * E * B⁻¹ * y 3) * T) * (y 3)⁻¹ * B := by rw [hcm.eq]
      _ = _ := by group
  -- moved once more up the chain
  set U := y 1 * y 2 * y 3 * y 4 * y 5 * y 6 with hU
  have hUB : U * B * U⁻¹ = E⁻¹ * Γ * E := by
    have h6 : y 6 * B * (y 6)⁻¹ = B⁻¹ * y 6 * B :=
      calc y 6 * B * (y 6)⁻¹ = B⁻¹ * (B * y 6 * B) * (y 6)⁻¹ := by group
        _ = B⁻¹ * (y 6 * B * y 6) * (y 6)⁻¹ := by rw [hB6]
        _ = B⁻¹ * y 6 * B := by group
    have h345 : Commute (y 3 * y 4 * y 5) B⁻¹ :=
      ((hB3.mul_left hB4).mul_left hB5).inv_right
    have hfix : Commute (y 1 * y 2) (E⁻¹ * Γ * E) := by
      have hΓ' : ∀ i, i = 1 ∨ i = 2 → Commute (y i) Γ := fun i hi =>
        (((c0 i (by omega) (by omega) (by omega)).symm).mul_right (hTfix i hi)).mul_right
          ((c0 i (by omega) (by omega) (by omega)).symm.inv_right)
      refine Commute.mul_left ?_ ?_
      · exact ((hE 1 (by omega)).symm.inv_right.mul_right (hΓ' 1 (.inl rfl))).mul_right
          (hE 1 (by omega)).symm
      · exact ((hE 2 (by omega)).symm.inv_right.mul_right (hΓ' 2 (.inr rfl))).mul_right
          (hE 2 (by omega)).symm
    calc U * B * U⁻¹ = y 1 * y 2 * (y 3 * y 4 * y 5 * (y 6 * B * (y 6)⁻¹) *
          (y 3 * y 4 * y 5)⁻¹) * (y 1 * y 2)⁻¹ := by rw [hU]; group
      _ = y 1 * y 2 * ((y 3 * y 4 * y 5 * B⁻¹) * y 6 * (y 3 * y 4 * y 5 * B⁻¹)⁻¹) *
          (y 1 * y 2)⁻¹ := by rw [h6]; group
      _ = y 1 * y 2 * (B⁻¹ * (y 3 * T * (y 3)⁻¹) * B) * (y 1 * y 2)⁻¹ := by
          rw [h345.eq, hT]; group
      _ = _ := by rw [← hkey, conj_eq_self hfix]
  have h045 : Commute E (y 0 * y 4 * y 5) :=
    ((hE 0 (by omega)).mul_right (hE 4 (by omega))).mul_right (hE 5 le_rfl)
  have hE6' : E⁻¹ * y 6 * E = y 6 * E * (y 6)⁻¹ :=
    calc E⁻¹ * y 6 * E = E⁻¹ * (y 6 * E * y 6) * (y 6)⁻¹ := by group
      _ = E⁻¹ * (E * y 6 * E) * (y 6)⁻¹ := by rw [hE6]
      _ = _ := by group
  set W := (y 3)⁻¹ * (y 2)⁻¹ * (y 4)⁻¹ * (y 3)⁻¹ * ((y 5)⁻¹ * (y 6)⁻¹ * (y 4)⁻¹ * (y 5)⁻¹) *
      (y 1 * y 2 * y 3 * y 4) with hW
  have hUU : U * U * y 0 * (U * U)⁻¹ = B := h.sq_conj_zero
  have h3 : W * y 0 * W⁻¹ = U ^ 3 * y 0 * (U ^ 3)⁻¹ := h.cube_conj_zero
  calc lanternWord y 2 = (y 0 * y 4 * y 5 * y 6)⁻¹ * (W * y 0 * W⁻¹) *
        (y 0 * y 4 * y 5 * y 6) := by
        show widenMover y * y 0 * (widenMover y)⁻¹ = _
        rw [hW, widenMover]; group
    _ = (y 0 * y 4 * y 5 * y 6)⁻¹ * (U * (U * U * y 0 * (U * U)⁻¹) * U⁻¹) *
        (y 0 * y 4 * y 5 * y 6) := by rw [h3, pow_three]; group
    _ = (y 0 * y 4 * y 5 * y 6)⁻¹ * (E⁻¹ * (y 0 * y 4 * y 5) * y 6 *
        ((y 0 * y 4 * y 5)⁻¹ * E)) * (y 0 * y 4 * y 5 * y 6) := by
        rw [hUU, hUB, hΓ, hT]; group
    _ = (y 0 * y 4 * y 5 * y 6)⁻¹ * ((y 0 * y 4 * y 5) * (E⁻¹ * y 6 * E) *
        (y 0 * y 4 * y 5)⁻¹) * (y 0 * y 4 * y 5 * y 6) := by
        rw [h045.inv_left.eq, ← h045.inv_right.eq]; group
    _ = E := by rw [hE6']; group

end IsLanternChain

end Lyubashenko.MappingClass
