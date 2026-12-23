/-
Hopf pairings of functions on a finite group given by a bicharacter of a commutative subgroup.
-/
import Canon.Lemmas.HandleCalculus.CCC.PlainPairings

/-!
# The Hopf pairing of a bicharacter

Let `ι : K → G` be a homomorphism from a finite commutative group to a finite group and `χ` a
symmetric bicharacter of `K` that is not degenerate.  The elements
`e v = |K|⁻¹ ∑ w, χ (v, w) ι w` of the group algebra are orthogonal idempotents, and
`(f, f') ↦ ∑ v, f (ι v) f' (e v)` is a Hopf pairing of the functions on `G` with themselves.

## Main definitions and results

* `StatementNotions.PlainTriplet.idem`: the idempotents.
* `StatementNotions.PlainTriplet.pairing`: the pairing.
* `StatementNotions.PlainTriplet.isHopfPairing_pairing`: it is a Hopf pairing.
-/

open Coalgebra WithConv HopfAlgebra TensorProduct

noncomputable section

namespace StatementNotions.PlainTriplet

open HandleCalculus.PlainPairings (GroupAlg FunAlg)

variable {G K : Type} [Group G] [CommGroup K] [Fintype K]

/-- A symmetric bicharacter of a finite commutative group that is not degenerate. -/
structure IsPerfect (χ : K → K → ℂ) : Prop where
  /-- It is multiplicative in the second variable. -/
  mul_right : ∀ v w w', χ v (w * w') = χ v w * χ v w'
  /-- It is symmetric. -/
  symm : ∀ v w, χ v w = χ w v
  /-- Its sum over the second variable vanishes unless the first is trivial. -/
  sum_eq_zero : ∀ v, v ≠ 1 → ∑ w, χ v w = 0
  /-- Its values at the unit are one. -/
  one_right : ∀ v, χ v 1 = 1

/-- The idempotent of the element `v`. -/
def idem (ι : K →* G) (χ : K → K → ℂ) (v : K) : GroupAlg G :=
  (Fintype.card K : ℂ)⁻¹ • ∑ w, χ v w • MonoidAlgebra.single (ι w) (1 : ℂ)

variable {χ : K → K → ℂ}

namespace IsPerfect

variable (h : IsPerfect χ)

include h

theorem mul_left (v v' w : K) : χ (v * v') w = χ v w * χ v' w := by
  rw [h.symm, h.mul_right, h.symm w, h.symm w]

theorem one_left (w : K) : χ 1 w = 1 := by
  rw [h.symm, h.one_right]

theorem sum_eq [DecidableEq K] (v : K) :
    ∑ w, χ v w = if v = 1 then (Fintype.card K : ℂ) else 0 := by
  split_ifs with hv
  · subst hv
    simp [h.one_left]
  · exact h.sum_eq_zero v hv

theorem mul_inv (v w : K) : χ v w * χ v w⁻¹ = 1 := by
  rw [← h.mul_right, mul_inv_cancel, h.one_right]

theorem inv_inv (v w : K) : χ v⁻¹ w⁻¹ = χ v w := by
  have h1 := h.mul_inv v w
  have h2 : χ v w⁻¹ * χ v⁻¹ w⁻¹ = 1 := by
    rw [← h.mul_left, mul_inv_cancel, h.one_left]
  calc χ v⁻¹ w⁻¹ = χ v w * χ v w⁻¹ * χ v⁻¹ w⁻¹ := by rw [h1, one_mul]
    _ = χ v w := by rw [mul_assoc, h2, mul_one]

theorem inv_left (v w : K) : χ v⁻¹ w = χ v w⁻¹ := by
  rw [← h.inv_inv v⁻¹ w, _root_.inv_inv]

end IsPerfect

theorem card_ne_zero : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- The idempotents are orthogonal. -/
theorem idem_mul_idem [DecidableEq K] (h : IsPerfect χ) (ι : K →* G) (v v' : K) :
    idem ι χ v * idem ι χ v' = if v = v' then idem ι χ v else 0 := by
  have key : (∑ w, χ v w • MonoidAlgebra.single (ι w) (1 : ℂ)) *
      (∑ w, χ v' w • MonoidAlgebra.single (ι w) (1 : ℂ)) =
        ∑ u, (∑ w, χ v w * χ v' (w⁻¹ * u)) • MonoidAlgebra.single (ι u) (1 : ℂ) := by
    simp only [Finset.sum_mul_sum, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun w' => ?_
    simp [MonoidAlgebra.single_mul_single, mul_comm]
  have hs : ∀ u, ∑ w, χ v w * χ v' (w⁻¹ * u) =
      if v = v' then Fintype.card K * χ v' u else 0 := fun u => by
    have e : ∀ w, χ v w * χ v' (w⁻¹ * u) = χ v' u * χ (v * v'⁻¹) w := fun w => by
      rw [h.mul_right, h.mul_left, h.inv_left]
      ring
    simp only [e, ← Finset.mul_sum, h.sum_eq, mul_inv_eq_one]
    split_ifs <;> ring
  rw [idem, idem, smul_mul_smul_comm, key]
  simp only [hs]
  split_ifs with hv
  · subst hv
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    have := card_ne_zero (K := K)
    field_simp
  · simp

/-- The idempotents add up to the unit. -/
theorem sum_idem (h : IsPerfect χ) (ι : K →* G) : ∑ v, idem ι χ v = 1 := by
  classical
  simp only [idem, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ w, ∑ v, χ v w = if w = 1 then (Fintype.card K : ℂ) else 0 := fun w => by
    rw [← h.sum_eq]
    exact Finset.sum_congr rfl fun v _ => h.symm v w
  simp only [e, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq' Finset.univ (1 : K)]
  simp [MonoidAlgebra.one_def]

/-- The pairing of functions on `G` with themselves. -/
def pairing (ι : K →* G) (χ : K → K → ℂ) : FunAlg G →ₗ[ℂ] FunAlg G →ₗ[ℂ] ℂ :=
  ∑ v, (LinearMap.mul ℂ ℂ).compl₁₂ (Hopf.Dual.eval ℂ (GroupAlg G) (MonoidAlgebra.single (ι v) 1))
    (Hopf.Dual.eval ℂ (GroupAlg G) (idem ι χ v))

theorem pairing_apply (ι : K →* G) (f f' : FunAlg G) :
    pairing ι χ f f' = ∑ v, f (MonoidAlgebra.single (ι v) 1) * f' (idem ι χ v) := by
  simp [pairing, LinearMap.sum_apply]

/-- The value of the pairing as a double sum. -/
theorem pairing_eq_sum (ι : K →* G) (f f' : FunAlg G) :
    pairing ι χ f f' = (Fintype.card K : ℂ)⁻¹ * ∑ v, ∑ w,
      χ v w * (f (MonoidAlgebra.single (ι v) 1) * f' (MonoidAlgebra.single (ι w) 1)) := by
  rw [pairing_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [idem, map_smul, map_sum, smul_eq_mul, mul_left_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
  rw [map_smul, smul_eq_mul]
  ring

/-- The pairing is symmetric. -/
theorem pairing_symm (h : IsPerfect χ) (ι : K →* G) (f f' : FunAlg G) :
    pairing ι χ f f' = pairing ι χ f' f := by
  rw [pairing_eq_sum, pairing_eq_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_)
  rw [h.symm v w]
  ring

/-- The pairing with a function is the evaluation at an element of the group algebra. -/
theorem pairing_eq_eval (ι : K →* G) (f : FunAlg G) :
    pairing ι χ f = Hopf.Dual.eval ℂ (GroupAlg G)
      (∑ v, f (MonoidAlgebra.single (ι v) 1) • idem ι χ v) := by
  refine LinearMap.ext fun f' => ?_
  rw [pairing_apply, Hopf.Dual.eval_apply, map_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]

omit [Group G] in
/-- Functions are multiplied pointwise. -/
theorem mul_apply_single (f f' : FunAlg G) (g : G) :
    (f * f') (MonoidAlgebra.single g 1) =
      f (MonoidAlgebra.single g 1) * f' (MonoidAlgebra.single g 1) := by
  rw [Hopf.Dual.mul_apply f f' (Finset.univ : Finset Unit)
    (fun _ => MonoidAlgebra.single g 1) (fun _ => MonoidAlgebra.single g 1) (by simp)]
  simp

/-- **The pairing is a Hopf pairing.** -/
theorem isHopfPairing_pairing [Fintype G] (h : IsPerfect χ) (ι : K →* G) :
    IsHopfPairing (pairing ι χ) := by
  classical
  have hl : ∀ x y f, pairing ι χ (x * y) f = LinearMap.mul' ℂ ℂ
      (TensorProduct.map (pairing ι χ x) (pairing ι χ y) (comul f)) := fun x y f => by
    rw [pairing_eq_eval, pairing_eq_eval, pairing_eq_eval, Hopf.Dual.mul'_map_eval]
    refine Eq.trans ?_ (Hopf.Dual.dualDistrib_comul_tmul ℂ (GroupAlg G) f _ _).symm
    rw [Hopf.Dual.eval_apply, Finset.sum_mul_sum]
    refine congrArg f (Finset.sum_congr rfl fun v _ => ?_)
    simp [idem_mul_idem h, mul_apply_single, smul_smul, mul_comm]
  constructor
  · exact hl
  · intro x f f'
    have e : ∀ f, (pairing ι χ).flip f = pairing ι χ f := fun f =>
      LinearMap.ext fun x => pairing_symm h ι x f
    rw [pairing_symm h, hl, e, e]
  · intro f
    rw [pairing_eq_eval]
    refine congrArg f (Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (sum_idem h ι))
    simp [Hopf.Dual.one_apply]
  · intro f
    rw [pairing_symm h, pairing_eq_eval]
    refine congrArg f (Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (sum_idem h ι))
    simp [Hopf.Dual.one_apply]
  · intro x f
    have hS : ∀ (f : FunAlg G) (v : K), antipode ℂ f (MonoidAlgebra.single (ι v) 1) =
        f (MonoidAlgebra.single (ι v⁻¹) 1) := fun f v => by
      rw [map_inv]
      exact (Hopf.Dual.antipode_apply ℂ (GroupAlg G) f _).trans (by simp)
    rw [pairing_eq_sum, pairing_eq_sum]
    simp only [hS]
    refine congrArg _ (Fintype.sum_equiv (Equiv.inv K) _ _ fun v =>
      Fintype.sum_equiv (Equiv.inv K) _ _ fun w => ?_)
    simp [h.inv_inv]

/-- The bicharacter `χ` of `K` is invariant under conjugation by the elements of `G`. -/
def IsInvariant (ι : K →* G) (χ : K → K → ℂ) : Prop :=
  ∀ x : G, ∃ σ : K ≃ K, (∀ v, x * ι v = ι (σ v) * x) ∧ ∀ v w, χ (σ v) (σ w) = χ v w

open HandleCalculus.PlainPairings (evalFirst evalLast evalFirst_apply evalLast_apply) in
/-- With the two evaluations of functions at group elements an invariant bicharacter satisfies the
identity of three pairings in which the first legs of the first two algebras are paired. -/
theorem sum_legs_eq (ι : K →* G) (hinv : IsInvariant ι χ) [Fintype G] (a b : FunAlg G)
    (c : GroupAlg G) :
    (∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
      pairing ι χ ((ℛ ℂ a).left i) ((ℛ ℂ b).left j) *
        evalLast G ((ℛ ℂ b).right j) ((ℛ ℂ c).left l) *
        evalFirst G ((ℛ ℂ c).right l) ((ℛ ℂ a).right i)) =
    ∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index, ∑ l ∈ (ℛ ℂ c).index,
      pairing ι χ ((ℛ ℂ a).right i) ((ℛ ℂ b).right j) *
        evalLast G ((ℛ ℂ b).left j) ((ℛ ℂ c).right l) *
        evalFirst G ((ℛ ℂ c).left l) ((ℛ ℂ a).left i) := by
  have key : ∀ (f : FunAlg G) (u v : GroupAlg G),
      ∑ j ∈ (ℛ ℂ f).index, (ℛ ℂ f).left j u * (ℛ ℂ f).right j v = f (u * v) := fun f u v => by
    have e := congrArg (fun t => Hopf.Dual.dualDistrib ℂ (GroupAlg G) t (u ⊗ₜ v)) (ℛ ℂ f).eq
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply] at e
    exact e.trans (Hopf.Dual.dualDistrib_comul_tmul ℂ (GroupAlg G) f u v)
  let s : K → GroupAlg G := fun v => MonoidAlgebra.single (ι v) 1
  -- both sides as forms of `c`
  let ev : FunAlg G → GroupAlg G →ₗ[ℂ] ℂ := fun f => Hopf.Dual.linearEquiv ℂ (GroupAlg G) f
  let B₁ : GroupAlg G →ₗ[ℂ] GroupAlg G →ₗ[ℂ] ℂ := ∑ v, ∑ w, χ v w •
    (LinearMap.mul ℂ ℂ).compl₁₂ (ev b ∘ₗ LinearMap.mulLeft ℂ (s w))
      (ev a ∘ₗ LinearMap.mulLeft ℂ (s v))
  let B₂ : GroupAlg G →ₗ[ℂ] GroupAlg G →ₗ[ℂ] ℂ := ∑ v, ∑ w, χ v w •
    (LinearMap.mul ℂ ℂ).compl₁₂ (ev a ∘ₗ LinearMap.mulRight ℂ (s v))
      (ev b ∘ₗ LinearMap.mulRight ℂ (s w))
  have h₁ : ∀ y z, B₁ y z = ∑ v, ∑ w, χ v w * (b (s w * y) * a (s v * z)) := fun y z => by
    simp [B₁, ev, LinearMap.sum_apply]
  have h₂ : ∀ y z, B₂ y z = ∑ v, ∑ w, χ v w * (a (y * s v) * b (z * s w)) := fun y z => by
    simp [B₂, ev, LinearMap.sum_apply]
  have hB : TensorProduct.lift B₁ ∘ₗ comul = TensorProduct.lift B₂ ∘ₗ comul := by
    refine (MonoidAlgebra.basis G ℂ).ext fun x => ?_
    obtain ⟨σ, hσ, hχ⟩ := hinv x
    simp only [MonoidAlgebra.basis_apply, LinearMap.comp_apply, MonoidAlgebra.comul_single]
    simp only [CommSemiring.comul_apply, TensorProduct.map_tmul, TensorProduct.lift.tmul,
      MonoidAlgebra.lsingle_apply, h₁, h₂, s, MonoidAlgebra.single_mul_single, one_mul, hσ]
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hχ]
    ring
  -- sums over the legs of `a` and `b`
  have hsum : ∀ {I J : Type} (m : Finset I) (n : Finset J) (p : I → FunAlg G) (q : J → FunAlg G)
      (y : J → ℂ) (z : I → ℂ), ∑ i ∈ m, ∑ j ∈ n, pairing ι χ (p i) (q j) * y j * z i =
        (Fintype.card K : ℂ)⁻¹ * ∑ v, ∑ w, χ v w *
          ((∑ i ∈ m, p i (s v) * z i) * ∑ j ∈ n, q j (s w) * y j) := by
    intro I J m n p q y z
    have e : ∑ i ∈ m, ∑ j ∈ n, pairing ι χ (p i) (q j) * y j * z i =
        pairing ι χ (∑ i ∈ m, z i • p i) (∑ j ∈ n, y j • q j) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have e' : ∀ {I : Type} (m : Finset I) (p : I → FunAlg G) (z : I → ℂ) (x : GroupAlg G),
        (∑ i ∈ m, z i • p i : FunAlg G) x = ∑ i ∈ m, p i x * z i := fun m p z x => by
      rw [← Hopf.Dual.eval_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    rw [e, pairing_eq_sum]
    simp only [e', s]
  have hl : ∀ F : _ → _ → _ → ℂ, (∑ i ∈ (ℛ ℂ a).index, ∑ j ∈ (ℛ ℂ b).index,
      ∑ l ∈ (ℛ ℂ c).index, F i j l) = ∑ l ∈ (ℛ ℂ c).index, ∑ i ∈ (ℛ ℂ a).index,
        ∑ j ∈ (ℛ ℂ b).index, F i j l := fun F => by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm) Finset.sum_comm
  have hc := LinearMap.congr_fun hB c
  simp only [LinearMap.comp_apply] at hc
  rw [← (ℛ ℂ c).eq] at hc
  simp only [map_sum, TensorProduct.lift.tmul, h₁, h₂] at hc
  rw [hl, hl]
  simp only [evalFirst_apply, evalLast_apply, hsum, ← Finset.mul_sum]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_) (hc.trans (Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_)))
  · rw [key, key]
    ring
  · rw [← key a, ← key b]
    simp only [mul_comm]

end StatementNotions.PlainTriplet

end
