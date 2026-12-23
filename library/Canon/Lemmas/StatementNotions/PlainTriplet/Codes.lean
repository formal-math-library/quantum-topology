/-
Three parallel curves that cross pairwise, and the same without one of them.
-/
import Canon.Lemmas.StatementNotions.PlainTriplet.Value

/-!
# The data before and after the slide

* `StatementNotions.PlainTriplet.hexagon`: in genus two, the curves `0` of the three colours cross
  pairwise twice, the six crossings alternating, and the curves `1` meet nothing.
* `StatementNotions.PlainTriplet.bigon`: the same without the first curve of the first colour.

With functions on a group and its algebra the second contraction is `1` and the first is not when
a square of the group does not commute with an element of the subgroup of the bicharacter.
-/

open Coalgebra WithConv HopfAlgebra Trisection Module

noncomputable section

namespace StatementNotions.PlainTriplet

open HandleCalculus HandleCalculus.PlainPairings

/-- The curves `0` of the three colours are parallel and cross pairwise twice. -/
def hexagon : Code 2 where
  numAB := 2
  numBC := 2
  numCA := 2
  curveA := ![[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], []]
  curveB := ![[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], []]
  curveC := ![[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], []]
  signAB := ![1, -1]
  signBC := ![-1, 1]
  signCA := ![1, -1]
  curveA_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveB_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩
  curveC_once := ⟨by decide, by rintro (x | x) <;> fin_cases x <;> simp [List.ofFn_succ]⟩

/-- The curves `0` of the last two colours cross twice and nothing else crosses. -/
def bigon : Code 2 where
  numAB := 0
  numBC := 2
  numCA := 0
  curveA := ![[], []]
  curveB := ![[Sum.inr 0, Sum.inr 1], []]
  curveC := ![[Sum.inl 0, Sum.inl 1], []]
  signAB := ![]
  signBC := ![-1, 1]
  signCA := ![]
  curveA_once := ⟨by decide, by rintro (x | x) <;> exact x.elim0⟩
  curveB_once := ⟨by decide, by
    rintro (x | x)
    · exact x.elim0
    · fin_cases x <;> simp [List.ofFn_succ]⟩
  curveC_once := ⟨by decide, by
    rintro (x | x)
    · fin_cases x <;> simp [List.ofFn_succ]
    · exact x.elim0⟩

variable {G K : Type} [Group G] [Fintype G] [DecidableEq G] [CommGroup K] [Fintype K]
  [DecidableEq K] {χ : K → K → ℂ}

omit [Fintype G] in
theorem delta_one : delta G 1 = 1 :=
  (delta_single (G := G) 1).trans (if_pos rfl)

omit [DecidableEq K] in
/-- Two crossings of opposite signs cancel. -/
theorem contraction_bigon (ι : K →* G) :
    bigon.stateSum (pairing ι χ) (evalLast G) (evalFirst G) (delta G) (delta G) (average G) =
      1 := by
  rw [contraction_eq_sum bigon ι (fun _ => (0 : Fin 2)) (by decide)]
  have e : ∀ (s : Fin 2 → G) (v : Fin bigon.numAB → K), (if ∀ i, ((bigon.curveA i).map
      (Sum.elim (fun x => ι (v x) ^ (bigon.signAB x : ℤ))
        fun z => s ((fun _ => (0 : Fin 2)) (Sum.inr z : Fin bigon.numBC ⊕ Fin bigon.numCA)) ^
          (bigon.signCA z : ℤ))).prod = 1 then (1 : ℂ) else 0) *
      ∏ i, delta G ((bigon.curveB i).map (Sum.elim (fun x => idem ι χ (v x))
        fun y => MonoidAlgebra.single (s ((fun _ => (0 : Fin 2))
          (Sum.inl y : Fin bigon.numBC ⊕ Fin bigon.numCA)) ^ (bigon.signBC y : ℤ)) 1)).prod =
        1 := by
    intro s v
    have h1 := delta_one (G := G)
    have h2 := h1
    rw [MonoidAlgebra.one_def] at h2
    simp [bigon, Fin.forall_fin_two, Fin.prod_univ_two, MonoidAlgebra.single_mul_single, h1, h2]
  simp only [e]
  have h0 : bigon.numAB = 0 := rfl
  simp [h0]

omit [Fintype G] [DecidableEq G] [DecidableEq K] in
/-- Conjugation by a group element permutes the idempotents. -/
theorem single_mul_idem (ι : K →* G) {x : G} {σ : K ≃ K} (hσ : ∀ v, x * ι v = ι (σ v) * x)
    (hχ : ∀ v w, χ (σ v) (σ w) = χ v w) (v : K) :
    MonoidAlgebra.single x (1 : ℂ) * idem ι χ v =
      idem ι χ (σ v) * MonoidAlgebra.single x 1 := by
  rw [idem, idem, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
    ← σ.sum_comp fun w => χ (σ v) w • MonoidAlgebra.single (ι w) (1 : ℂ) * _]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  rw [hχ, mul_smul_comm, smul_mul_assoc, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, hσ]

omit [Fintype G] [DecidableEq K] in
/-- The coefficient of the unit in an idempotent. -/
theorem delta_idem (h : IsPerfect χ) {ι : K →* G} (hι : Function.Injective ι) (v : K) :
    delta G (idem ι χ v) = (Fintype.card K : ℂ)⁻¹ := by
  rw [idem, map_smul, map_sum, Finset.sum_eq_single 1]
  · rw [map_smul, map_one, ← MonoidAlgebra.one_def, delta_one, h.one_right]
    simp
  · intro w _ hw
    rw [map_smul, delta_single, if_neg fun e => hw (hι (e.trans (map_one ι).symm)), smul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The contraction of three parallel curves that cross pairwise is the part of all pairs formed
by those of an element whose square commutes with one of the subgroup. -/
theorem contraction_hexagon (h : IsPerfect χ) {ι : K →* G} (hι : Function.Injective ι)
    (hinv : IsInvariant ι χ) :
    hexagon.stateSum (pairing ι χ) (evalLast G) (evalFirst G) (delta G) (delta G)
      (average G) = ((Fintype.card G : ℂ)⁻¹ * (Fintype.card K : ℂ)⁻¹) *
        (Finset.univ.filter fun p : G × K => p.1 ^ 2 * ι p.2 = ι p.2 * p.1 ^ 2).card := by
  rw [contraction_eq_sum hexagon ι (fun _ => (0 : Fin 2)) (by decide)]
  have e : ∀ (s : Fin 2 → G) (v : Fin 2 → K), (if ∀ i, ((hexagon.curveA i).map
      (Sum.elim (fun x => ι (v x) ^ (hexagon.signAB x : ℤ))
        fun z => s ((fun _ => (0 : Fin 2)) (Sum.inr z : Fin hexagon.numBC ⊕ Fin hexagon.numCA)) ^
          (hexagon.signCA z : ℤ))).prod = 1 then (1 : ℂ) else 0) *
      ∏ i, delta G ((hexagon.curveB i).map (Sum.elim (fun x => idem ι χ (v x))
        fun y => MonoidAlgebra.single (s ((fun _ => (0 : Fin 2))
          (Sum.inl y : Fin hexagon.numBC ⊕ Fin hexagon.numCA)) ^ (hexagon.signBC y : ℤ)) 1)).prod =
        (if ι (v 0) * (s 0 * (ι (v 1))⁻¹ * (s 0)⁻¹) = 1 then 1 else 0) * delta G (idem ι χ (v 0) *
          (MonoidAlgebra.single (s 0)⁻¹ 1 * idem ι χ (v 1) * MonoidAlgebra.single (s 0) 1)) := by
    intro s v
    simp [hexagon, Fin.forall_fin_two, Fin.prod_univ_two, delta_one, mul_assoc]
  have hcond : ∀ (x : G) (w : K), ∑ u : K, (if ι u * (x * (ι w)⁻¹ * x⁻¹) = 1 then (1 : ℂ) else 0) *
      delta G (idem ι χ u * (MonoidAlgebra.single x⁻¹ 1 * idem ι χ w * MonoidAlgebra.single x 1)) =
        (Fintype.card K : ℂ)⁻¹ * if x ^ 2 * ι w = ι w * x ^ 2 then 1 else 0 := by
    intro x w
    obtain ⟨σ, hσ, hχ⟩ := hinv x
    have h1 : x * (ι w)⁻¹ * x⁻¹ = (ι (σ w))⁻¹ := by
      rw [show ι (σ w) = x * ι w * x⁻¹ by rw [hσ, mul_inv_cancel_right]]
      group
    have h2 : MonoidAlgebra.single x⁻¹ 1 * idem ι χ w * MonoidAlgebra.single x 1 =
        idem ι χ (σ.symm w) := by
      have := single_mul_idem ι hσ hχ (σ.symm w)
      rw [σ.apply_symm_apply] at this
      rw [mul_assoc, ← this, ← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel,
        one_mul, ← MonoidAlgebra.one_def, one_mul]
    have h3 : x ^ 2 * ι w = ι w * x ^ 2 ↔ σ w = σ.symm w := by
      rw [pow_two, mul_assoc, hσ, ← mul_assoc, hσ, mul_assoc, mul_left_inj, hι.eq_iff,
        σ.eq_symm_apply]
    rw [Finset.sum_eq_single (σ w), h1, h2, mul_inv_cancel, if_pos rfl, one_mul,
      idem_mul_idem h]
    · simp only [h3]
      split_ifs <;> simp [delta_idem h hι]
    · intro u _ hu
      rw [h1, if_neg fun e => hu (hι (mul_inv_eq_one.1 e)), zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : ∀ f : (Fin 2 → K) → ℂ, ∑ v, f v = ∑ w, ∑ u, f ![u, w] := fun f => by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (finTwoArrowEquiv K).symm.sum_comp]
    rfl
  have h3 : ∀ f : G → ℂ, ∑ s : Fin 2 → G, f (s 0) = Fintype.card G * ∑ x, f x := fun f => by
    rw [← (finTwoArrowEquiv G).symm.sum_comp, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  refine Eq.trans (congrArg _ (Finset.sum_congr rfl fun s _ => Eq.trans
    (Finset.sum_congr rfl fun v _ => e s v) ((h2 _).trans (Finset.sum_congr rfl fun w _ =>
      hcond (s 0) w)))) ?_
  rw [h3 fun x => ∑ w, (Fintype.card K : ℂ)⁻¹ * if x ^ 2 * ι w = ι w * x ^ 2 then 1 else 0,
    Finset.natCast_card_filter, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  have : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

/-- The contraction of the stabilising datum does not vanish. -/
theorem contraction_stabilising (h : IsPerfect χ) {ι : K →* G} (hι : Function.Injective ι) :
    Code.stabilising.stateSum (pairing ι χ) (evalLast G) (evalFirst G) (delta G) (delta G)
      (average G) = ((Fintype.card G : ℂ)⁻¹) ^ 3 := by
  rw [contraction_eq_sum Code.stabilising ι (Sum.elim ![1, 2] ![0, 2]) (by decide)]
  have e : ∀ (s : Fin 3 → G) (v : Fin 2 → K), (if ∀ i, ((Code.stabilising.curveA i).map
      (Sum.elim (fun x => ι (v x) ^ (Code.stabilising.signAB x : ℤ))
        fun z => s ((Sum.elim ![1, 2] ![0, 2] : Fin 2 ⊕ Fin 2 → Fin 3) (Sum.inr z)) ^
          (Code.stabilising.signCA z : ℤ))).prod = 1 then (1 : ℂ) else 0) *
      ∏ i, delta G ((Code.stabilising.curveB i).map (Sum.elim (fun x => idem ι χ (v x))
        fun y => MonoidAlgebra.single (s ((Sum.elim ![1, 2] ![0, 2] : Fin 2 ⊕ Fin 2 → Fin 3)
          (Sum.inl y)) ^ (Code.stabilising.signBC y : ℤ)) 1)).prod =
        (if ι (v 0) = s 0 ∧ v 1 = 1 ∧ s 2 = 1 then 1 else 0) *
          ((Fintype.card K : ℂ)⁻¹ * delta G (idem ι χ (v 1) * MonoidAlgebra.single (s 1) 1)) := by
    intro s v
    have hc : (ι (v 0) * (s 0)⁻¹ = 1 ∧ ι (v 1) = 1 ∧ s 2 = 1) ↔
        ι (v 0) = s 0 ∧ v 1 = 1 ∧ s 2 = 1 := by rw [mul_inv_eq_one, map_eq_one_iff ι hι]
    simp [Code.stabilising, Fin.forall_fin_succ, Fin.prod_univ_succ, delta_idem h hι, hc]
    split_ifs with h'
    · rw [h'.2.2, inv_one, ← MonoidAlgebra.one_def, delta_one, mul_one]
    · rfl
  have h1 : ∑ y : G, delta G (idem ι χ 1 * MonoidAlgebra.single y 1) = 1 := by
    have e1 : ∀ y : G, delta G (idem ι χ 1 * MonoidAlgebra.single y 1) =
        (Fintype.card K : ℂ)⁻¹ * ∑ w, if ι w * y = 1 then 1 else 0 := fun y => by
      simp only [idem, h.one_left, one_smul, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum,
        MonoidAlgebra.single_mul_single, mul_one, delta_single, smul_eq_mul]
    simp only [e1, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ w, ∑ y : G, (if ι w * y = 1 then (1 : ℂ) else 0) = 1 := fun w => by
      simp [mul_eq_one_iff_inv_eq]
    simp [e2]
  have h3 : ∀ f : G → G → G → ℂ, ∑ s : Fin 3 → G, f (s 0) (s 1) (s 2) =
      ∑ x, ∑ y, ∑ z, f x y z := fun f => by
    rw [← (Fin.consEquiv fun _ : Fin 3 => G).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (finTwoArrowEquiv G).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  have h2 : ∀ f : K → K → ℂ, ∑ v : Fin 2 → K, f (v 0) (v 1) = ∑ u, ∑ w, f u w := fun f => by
    rw [← (finTwoArrowEquiv K).symm.sum_comp, Fintype.sum_prod_type]
    rfl
  refine (mul_right_eq_self₀.2 (.inl ?_))
  refine Eq.trans (Finset.sum_congr rfl fun s _ => Eq.trans
    (Finset.sum_congr rfl fun v _ => e s v) (h2 fun u w => (if ι u = s 0 ∧ w = 1 ∧ s 2 = 1 then
      1 else 0) * ((Fintype.card K : ℂ)⁻¹ *
        delta G (idem ι χ w * MonoidAlgebra.single (s 1) 1)))) ?_
  refine (h3 fun x y z => ∑ u, ∑ w, (if ι u = x ∧ w = 1 ∧ z = 1 then
      1 else 0) * ((Fintype.card K : ℂ)⁻¹ *
        delta G (idem ι χ w * MonoidAlgebra.single y 1))).trans ?_
  have h4 : ∀ x y : G, ∑ z : G, ∑ u : K, ∑ w : K, (if ι u = x ∧ w = 1 ∧ z = 1 then (1 : ℂ)
      else 0) * ((Fintype.card K : ℂ)⁻¹ * delta G (idem ι χ w * MonoidAlgebra.single y 1)) =
        ∑ u, if ι u = x then
          (Fintype.card K : ℂ)⁻¹ * delta G (idem ι χ 1 * MonoidAlgebra.single y 1) else 0 := by
    intro x y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs with hu <;> simp [hu, ite_and]
  simp only [h4]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) h1
  rw [Finset.sum_comm]
  simp

end StatementNotions.PlainTriplet

end
