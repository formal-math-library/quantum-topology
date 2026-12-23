import Canon.Other.Proofs.Lemmas.Algebra.CompletedBaseChange
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Bridge

/-!
# Contractions of tensor powers of `U(g)` by the antipode

The antipode of `U(g)` is the antiautomorphism negating `g`. A tensor is contracted to an element of
`U(g)` by applying the identity or the antipode to its factors and multiplying them in order. Such
a contraction takes a comultiplied neighbour of two contracted legs to its counit.

## Main definitions

* `Canon.FiniteType.envelopingAntipode`, `Canon.FiniteType.legProduct`

## Main statements

* `contractRight_mul_comul`, `contractLeft_comul_mul`: the antipode laws for `Δ₀`.
* `contractMiddle_pairs`, `contractOuter_pairs`: contraction of products of placed pairs.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower MulOpposite

universe u

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g] {n : ℕ}

/-- A property of all scalars and all of `g` that sums and products keep holds on `U(g)`. -/
theorem enveloping_induction {P : UniversalEnvelopingAlgebra k g → Prop}
    (hr : ∀ r, P (algebraMap k (UniversalEnvelopingAlgebra k g) r))
    (hι : ∀ x, P (UniversalEnvelopingAlgebra.ι k x)) (ha : ∀ a b, P a → P b → P (a + b))
    (hm : ∀ a b, P a → P b → P (a * b)) (u : UniversalEnvelopingAlgebra k g) : P u := by
  obtain ⟨a, rfl⟩ : ∃ a, UniversalEnvelopingAlgebra.mkAlgHom k g a = u :=
    RingCon.mkₐ_surjective _ u
  induction a using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact hr r
  | ι x => exact hι x
  | mul a b h h' => rw [map_mul]; exact hm _ _ h h'
  | add a b h h' => rw [map_add]; exact ha _ _ h h'

variable (k g) in
/-- The negated inclusion of `g` in the opposite algebra of `U(g)`. -/
def opNegι : g →ₗ⁅k⁆ (UniversalEnvelopingAlgebra k g)ᵐᵒᵖ where
  toLinearMap := -((opLinearEquiv k).toLinearMap ∘ₗ (UniversalEnvelopingAlgebra.ι k).toLinearMap)
  map_lie' {x y} := by
    apply unop_injective
    simp [LieRing.of_associative_ring_bracket]

variable (k g) in
/-- The antipode of `U(g)`: the antiautomorphism that negates `g`. -/
def envelopingAntipode : (UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ
    (UniversalEnvelopingAlgebra.lift k (opNegι k g)).toLinearMap

theorem envelopingAntipode_one : envelopingAntipode k g 1 = 1 := by simp [envelopingAntipode]

theorem envelopingAntipode_algebraMap (r : k) :
    envelopingAntipode k g (algebraMap k (UniversalEnvelopingAlgebra k g) r) =
      algebraMap k (UniversalEnvelopingAlgebra k g) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, envelopingAntipode_one]

theorem envelopingAntipode_ι (x : g) :
    envelopingAntipode k g (UniversalEnvelopingAlgebra.ι k x) =
      -UniversalEnvelopingAlgebra.ι k x := by
  change unop (UniversalEnvelopingAlgebra.lift k (opNegι k g) _) = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

theorem envelopingAntipode_mul (a b : UniversalEnvelopingAlgebra k g) :
    envelopingAntipode k g (a * b) = envelopingAntipode k g b * envelopingAntipode k g a := by
  simp [envelopingAntipode]

theorem envelopingAntipode_antipode (a : UniversalEnvelopingAlgebra k g) :
    envelopingAntipode k g ((envelopingAntipode k g) a) = a := by
  refine enveloping_induction (P :=
      fun a ↦ envelopingAntipode k g ((envelopingAntipode k g) a) = a) (fun r ↦ ?_) (fun x ↦ ?_)
    (fun a b ha hb ↦ ?_) (fun a b ha hb ↦ ?_) a
  · simp [envelopingAntipode_algebraMap]
  · rw [envelopingAntipode_ι, map_neg, envelopingAntipode_ι, neg_neg]
  · simp [ha, hb]
  · simp [envelopingAntipode_mul, ha, hb]

/-- The product in order of the values of linear maps at the factors. -/
def legProduct (f : Fin n → (UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g) :
    EnvelopingPower k g n →ₗ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebraFin k n (UniversalEnvelopingAlgebra k g)).compLinearMap f)

theorem legProduct_tprod
    (f : Fin n → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g)
    (a : Fin n → UniversalEnvelopingAlgebra k g) :
    legProduct f (PiTensorProduct.tprod k a) = (List.ofFn fun i ↦ f i (a i)).prod := by
  simp [legProduct]

theorem legProduct_one
    {f : Fin n → UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g}
    (h : ∀ i, f i 1 = 1) : legProduct f 1 = 1 := by
  rw [show (1 : EnvelopingPower k g n) = PiTensorProduct.tprod k (fun _ ↦ 1) from rfl,
    legProduct_tprod]
  exact List.prod_eq_one fun x hx ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact h i

variable (k g) in
/-- `a ⊗ b ↦ a S(b)`. -/
abbrev contractRight : EnvelopingPower k g 2 →ₗ[k] UniversalEnvelopingAlgebra k g :=
  legProduct ![LinearMap.id, envelopingAntipode k g]

variable (k g) in
/-- `a ⊗ b ↦ S(a) b`. -/
abbrev contractLeft : EnvelopingPower k g 2 →ₗ[k] UniversalEnvelopingAlgebra k g :=
  legProduct ![envelopingAntipode k g, LinearMap.id]

variable (k g) in
/-- `a ⊗ b ⊗ c ↦ a S(b) c`. -/
abbrev contractMiddle : EnvelopingPower k g 3 →ₗ[k] UniversalEnvelopingAlgebra k g :=
  legProduct ![LinearMap.id, (envelopingAntipode k g), LinearMap.id]

variable (k g) in
/-- `a ⊗ b ⊗ c ↦ S(a) b S(c)`. -/
abbrev contractOuter : EnvelopingPower k g 3 →ₗ[k] UniversalEnvelopingAlgebra k g :=
  legProduct ![envelopingAntipode k g, LinearMap.id, envelopingAntipode k g]

/-- Multiplying a pure tensor by a leg on the right. -/
theorem tprod_mul_leg (a : Fin n → UniversalEnvelopingAlgebra k g) (i : Fin n) (x : g) :
    PiTensorProduct.tprod k a * leg i x =
      PiTensorProduct.tprod k (Function.update a i (a i * UniversalEnvelopingAlgebra.ι k x)) := by
  rw [leg_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Multiplying a pure tensor by a leg on the left. -/
theorem leg_mul_tprod (a : Fin n → UniversalEnvelopingAlgebra k g) (i : Fin n) (x : g) :
    leg i x * PiTensorProduct.tprod k a =
      PiTensorProduct.tprod k (Function.update a i (UniversalEnvelopingAlgebra.ι k x * a i)) := by
  rw [leg_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext j
  rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- A linear identity on tensor powers holds if it holds on pure tensors. -/
theorem eq_of_tprod {M : Type*} [AddCommGroup M] [Module k M]
    {φ ψ : EnvelopingPower k g n →ₗ[k] M}
    (h : ∀ a, φ (PiTensorProduct.tprod k a) = ψ (PiTensorProduct.tprod k a))
    (z : EnvelopingPower k g n) : φ z = ψ z :=
  LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext h)) z

theorem contractRight_mul_diag (z : EnvelopingPower k g 2) (x : g) :
    contractRight k g (z * ∑ i, leg i x) = 0 := by
  refine eq_of_tprod (φ := contractRight k g ∘ₗ LinearMap.mulRight k _) (ψ := 0) (fun a ↦ ?_) z
  simp [Fin.sum_univ_two, mul_add, tprod_mul_leg, legProduct_tprod, List.ofFn_succ,
    envelopingAntipode_mul, envelopingAntipode_ι, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

theorem contractLeft_diag_mul (z : EnvelopingPower k g 2) (x : g) :
    contractLeft k g ((∑ i, leg i x) * z) = 0 := by
  refine eq_of_tprod (φ := contractLeft k g ∘ₗ
    LinearMap.mulLeft k (∑ i, leg (k := k) (i : Fin 2) x)) (ψ := 0) (fun a ↦ ?_) z
  simp [Fin.sum_univ_two, add_mul, leg_mul_tprod, legProduct_tprod, List.ofFn_succ,
    envelopingAntipode_mul, envelopingAntipode_ι, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

/-- The comultiplied `g` in legs `0, 1` on the right is killed by `a ⊗ b ⊗ c ↦ a S(b) c`. -/
theorem contractMiddle_mul_pair (z : EnvelopingPower k g 3) (x : g) :
    contractMiddle k g (z * (leg 0 x + leg 1 x)) = 0 := by
  refine eq_of_tprod (φ := contractMiddle k g ∘ₗ LinearMap.mulRight k _) (ψ := 0) (fun a ↦ ?_) z
  simp [mul_add, tprod_mul_leg, legProduct_tprod, List.ofFn_succ, envelopingAntipode_mul,
    envelopingAntipode_ι, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

/-- The comultiplied `g` in legs `1, 2` on the left is killed by `a ⊗ b ⊗ c ↦ a S(b) c`. -/
theorem contractMiddle_pair_mul (z : EnvelopingPower k g 3) (x : g) :
    contractMiddle k g ((leg 1 x + leg 2 x) * z) = 0 := by
  refine eq_of_tprod (φ := contractMiddle k g ∘ₗ
    LinearMap.mulLeft k (leg (k := k) (1 : Fin 3) x + leg 2 x)) (ψ := 0) (fun a ↦ ?_) z
  simp [add_mul, leg_mul_tprod, legProduct_tprod, List.ofFn_succ, envelopingAntipode_mul,
    envelopingAntipode_ι, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

/-- The comultiplied `g` in legs `0, 1` on the left is killed by `a ⊗ b ⊗ c ↦ S(a) b S(c)`. -/
theorem contractOuter_pair_mul (z : EnvelopingPower k g 3) (x : g) :
    contractOuter k g ((leg 0 x + leg 1 x) * z) = 0 := by
  refine eq_of_tprod (φ := contractOuter k g ∘ₗ
    LinearMap.mulLeft k (leg (k := k) (0 : Fin 3) x + leg 1 x)) (ψ := 0) (fun a ↦ ?_) z
  simp [add_mul, leg_mul_tprod, legProduct_tprod, List.ofFn_succ, envelopingAntipode_mul,
    envelopingAntipode_ι, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

/-- The comultiplied `g` in legs `1, 2` on the right is killed by `a ⊗ b ⊗ c ↦ S(a) b S(c)`. -/
theorem contractOuter_mul_pair (z : EnvelopingPower k g 3) (x : g) :
    contractOuter k g (z * (leg 1 x + leg 2 x)) = 0 := by
  refine eq_of_tprod (φ := contractOuter k g ∘ₗ LinearMap.mulRight k _) (ψ := 0) (fun a ↦ ?_) z
  simp [mul_add, tprod_mul_leg, legProduct_tprod, List.ofFn_succ, envelopingAntipode_mul,
    envelopingAntipode_ι, mul_assoc, -UniversalEnvelopingAlgebra.ι_apply]

theorem contractMiddle_mul_diag (z : EnvelopingPower k g 3) (x : g) :
    contractMiddle k g (z * ∑ i, leg i x) =
      contractMiddle k g z * UniversalEnvelopingAlgebra.ι k x := by
  rw [Fin.sum_univ_three, mul_add, map_add, contractMiddle_mul_pair, zero_add]
  refine eq_of_tprod (φ := contractMiddle k g ∘ₗ LinearMap.mulRight k _)
    (ψ := LinearMap.mulRight k _ ∘ₗ contractMiddle k g) (fun a ↦ ?_) z
  simp [tprod_mul_leg, legProduct_tprod, List.ofFn_succ, mul_assoc,
    -UniversalEnvelopingAlgebra.ι_apply]

theorem contractMiddle_diag_mul (z : EnvelopingPower k g 3) (x : g) :
    contractMiddle k g ((∑ i, leg i x) * z) =
      UniversalEnvelopingAlgebra.ι k x * contractMiddle k g z := by
  rw [Fin.sum_univ_three, add_assoc, add_mul, map_add, contractMiddle_pair_mul, add_zero]
  refine eq_of_tprod (φ := contractMiddle k g ∘ₗ LinearMap.mulLeft k (leg (k := k) (0 : Fin 3) x))
    (ψ := LinearMap.mulLeft k (UniversalEnvelopingAlgebra.ι k x) ∘ₗ contractMiddle k g) (fun a ↦ ?_)
      z
  simp [leg_mul_tprod, legProduct_tprod, List.ofFn_succ, mul_assoc,
    -UniversalEnvelopingAlgebra.ι_apply]

/-- `a ⊗ b ↦ a S(b)` turns a coproduct on the right into the counit. -/
theorem contractRight_mul_comul (a : UniversalEnvelopingAlgebra k g) (z : EnvelopingPower k g 2) :
    contractRight k g
        (z * UniversalEnvelopingAlgebra.lift k (ComulTrivialisation.diag k g 2) a) =
      envelopingCounit k g a • contractRight k g z := by
  induction a using enveloping_induction generalizing z with
  | hr r => simp [Algebra.algebraMap_eq_smul_one]
  | hι x =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, ComulTrivialisation.diag_apply,
      contractRight_mul_diag]
    simp [envelopingCounit]
  | ha a b ha hb => simp [mul_add, add_smul, ha, hb]
  | hm a b ha hb =>
    rw [map_mul (UniversalEnvelopingAlgebra.lift k _), ← mul_assoc, hb, ha, map_mul, smul_smul,
      mul_comm]

/-- `a ⊗ b ↦ S(a) b` turns a coproduct on the left into the counit. -/
theorem contractLeft_comul_mul (a : UniversalEnvelopingAlgebra k g) (z : EnvelopingPower k g 2) :
    contractLeft k g
        (UniversalEnvelopingAlgebra.lift k (ComulTrivialisation.diag k g 2) a * z) =
      envelopingCounit k g a • contractLeft k g z := by
  induction a using enveloping_induction generalizing z with
  | hr r => simp [Algebra.algebraMap_eq_smul_one]
  | hι x =>
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, ComulTrivialisation.diag_apply,
      contractLeft_diag_mul]
    simp [envelopingCounit]
  | ha a b ha hb => simp [add_mul, add_smul, ha, hb]
  | hm a b ha hb =>
    rw [map_mul (UniversalEnvelopingAlgebra.lift k _), mul_assoc, ha, hb, map_mul, smul_smul]

/-- A linear map that kills on the right what a map of legs makes of the legs which another one
drops, and the second commutes with them, does not tell the two apart on the right. -/
theorem apply_mul_legMap_eq {a b : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (φ : EnvelopingPower k g b →ₗ[k] M) (f r : Fin b → Option (Fin a))
    (h : ∀ i x, legMap f (leg (k := k) i x) = legMap r (leg i x) ∨
      legMap r (leg (k := k) i x) = 0 ∧ (∀ z, φ (z * legMap f (leg i x)) = 0) ∧
        ∀ v, Commute (legMap f (leg (k := k) i x)) (legMap r v))
    (z : EnvelopingPower k g b) (u : EnvelopingPower k g a) :
    φ (z * legMap f u) = φ (z * legMap r u) := by
  suffices H : ∀ v, (∀ z, φ (z * legMap f v) = φ (z * legMap r v)) →
      ∀ z, φ (z * legMap f (u * v)) = φ (z * legMap r (u * v)) by
    simpa using H 1 (by simp) z
  have hu : u ∈ Algebra.adjoin k (Set.range fun p : Fin a × g ↦ leg (k := k) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨i, x⟩, rfl⟩ := hp
    intro v hv z
    dsimp only
    rw [map_mul (legMap f), map_mul (legMap r), ← mul_assoc, hv]
    rcases h i x with e | ⟨e, hk, hc⟩
    · rw [e, mul_assoc]
    · rw [mul_assoc, (hc v).eq, ← mul_assoc, hk, e, zero_mul, mul_zero, map_zero]
  | algebraMap c => exact fun v hv z ↦ by simp [Algebra.algebraMap_eq_smul_one, hv]
  | add u w _ _ hu hw =>
    intro v hv z
    simp only [add_mul, mul_add, map_add]
    rw [hu v hv z, hw v hv z]
  | mul u w _ _ hu hw => exact fun v hv ↦ by simpa [mul_assoc] using hu _ (hw v hv)

/-- The same on the left. -/
theorem apply_legMap_mul_eq {a b : ℕ} {M : Type*} [AddCommGroup M] [Module k M]
    (φ : EnvelopingPower k g b →ₗ[k] M) (f r : Fin b → Option (Fin a))
    (h : ∀ i x, legMap f (leg (k := k) i x) = legMap r (leg i x) ∨
      legMap r (leg (k := k) i x) = 0 ∧ (∀ z, φ (legMap f (leg i x) * z) = 0) ∧
        ∀ v, Commute (legMap f (leg (k := k) i x)) (legMap r v))
    (z : EnvelopingPower k g b) (u : EnvelopingPower k g a) :
    φ (legMap f u * z) = φ (legMap r u * z) := by
  suffices H : ∀ v, (∀ z, φ (legMap f v * z) = φ (legMap r v * z)) →
      ∀ z, φ (legMap f (v * u) * z) = φ (legMap r (v * u) * z) by
    simpa using H 1 (by simp) z
  have hu : u ∈ Algebra.adjoin k (Set.range fun p : Fin a × g ↦ leg (k := k) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨i, x⟩, rfl⟩ := hp
    intro v hv z
    dsimp only
    rw [map_mul (legMap f), map_mul (legMap r), mul_assoc, hv]
    rcases h i x with e | ⟨e, hk, hc⟩
    · rw [e, ← mul_assoc]
    · rw [← mul_assoc, ← (hc v).eq, mul_assoc, hk, e, mul_zero, zero_mul, map_zero]
  | algebraMap c => exact fun v hv z ↦ by simp [Algebra.algebraMap_eq_smul_one, hv]
  | add u w _ _ hu hw =>
    intro v hv z
    simp only [add_mul, mul_add, map_add]
    rw [hu v hv z, hw v hv z]
  | mul u w _ _ hu hw => exact fun v hv ↦ by simpa [mul_assoc] using hw _ (hu v hv)

/-- A coproduct in legs `0, 1` on the right becomes a counit under `a ⊗ b ⊗ c ↦ a S(b) c`. -/
theorem contractMiddle_mul_legMap (z : EnvelopingPower k g 3) (u : EnvelopingPower k g 2) :
    contractMiddle k g (z * legMap ![some (0 : Fin 2), some 0, some 1] u) =
      contractMiddle k g (z * legMap ![none, none, some (1 : Fin 2)] u) :=
  apply_mul_legMap_eq _ _ _ (fun i x ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have e : legMap ![some (0 : Fin 2), some 0, some 1] (leg (k := k) 0 x) =
          leg (0 : Fin 3) x + leg 1 x := by
        simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three]
      refine Or.inr ⟨by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three], ?_, ?_⟩
      · rw [e]; exact fun z ↦ contractMiddle_mul_pair z x
      · exact fun v ↦ by
          rw [e]
          exact (commute_legMap_leg _ (by decide) v x).add_left
            (commute_legMap_leg _ (by decide) v x)
    · exact Or.inl (by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three])) z u

/-- A coproduct in legs `1, 2` on the left becomes a counit under `a ⊗ b ⊗ c ↦ a S(b) c`. -/
theorem contractMiddle_legMap_mul (z : EnvelopingPower k g 3) (u : EnvelopingPower k g 2) :
    contractMiddle k g (legMap ![some (0 : Fin 2), some 1, some 1] u * z) =
      contractMiddle k g (legMap ![some (0 : Fin 2), none, none] u * z) :=
  apply_legMap_mul_eq _ _ _ (fun i x ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inl (by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three])
    · have e : legMap ![some (0 : Fin 2), some 1, some 1] (leg (k := k) 1 x) =
          leg (1 : Fin 3) x + leg 2 x := by
        simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three]
      refine Or.inr ⟨by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three], ?_, ?_⟩
      · rw [e]; exact fun z ↦ contractMiddle_pair_mul z x
      · exact fun v ↦ by
          rw [e]
          exact (commute_legMap_leg _ (by decide) v x).add_left
            (commute_legMap_leg _ (by decide) v x)) z u

/-- A coproduct in legs `0, 1` on the left becomes a counit under `a ⊗ b ⊗ c ↦ S(a) b S(c)`. -/
theorem contractOuter_legMap_mul (z : EnvelopingPower k g 3) (u : EnvelopingPower k g 2) :
    contractOuter k g (legMap ![some (0 : Fin 2), some 0, some 1] u * z) =
      contractOuter k g (legMap ![none, none, some (1 : Fin 2)] u * z) :=
  apply_legMap_mul_eq _ _ _ (fun i x ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · have e : legMap ![some (0 : Fin 2), some 0, some 1] (leg (k := k) 0 x) =
          leg (0 : Fin 3) x + leg 1 x := by
        simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three]
      refine Or.inr ⟨by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three], ?_, ?_⟩
      · rw [e]; exact fun z ↦ contractOuter_pair_mul z x
      · exact fun v ↦ by
          rw [e]
          exact (commute_legMap_leg _ (by decide) v x).add_left
            (commute_legMap_leg _ (by decide) v x)
    · exact Or.inl (by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three])) z u

/-- A coproduct in legs `1, 2` on the right becomes a counit under `a ⊗ b ⊗ c ↦ S(a) b S(c)`. -/
theorem contractOuter_mul_legMap (z : EnvelopingPower k g 3) (u : EnvelopingPower k g 2) :
    contractOuter k g (z * legMap ![some (0 : Fin 2), some 1, some 1] u) =
      contractOuter k g (z * legMap ![some (0 : Fin 2), none, none] u) :=
  apply_mul_legMap_eq _ _ _ (fun i x ↦ by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact Or.inl (by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three])
    · have e : legMap ![some (0 : Fin 2), some 1, some 1] (leg (k := k) 1 x) =
          leg (1 : Fin 3) x + leg 2 x := by
        simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three]
      refine Or.inr ⟨by simp [legMap_apply_leg, Finset.sum_filter, Fin.sum_univ_three], ?_, ?_⟩
      · rw [e]; exact fun z ↦ contractOuter_mul_pair z x
      · exact fun v ↦ by
          rw [e]
          exact (commute_legMap_leg _ (by decide) v x).add_left
            (commute_legMap_leg _ (by decide) v x)) z u

/-- A pair placed in the legs `1, 2` and one in `0, 1`, as pure tensors. -/
theorem legMap_tprod_pairs (a b : Fin 2 → UniversalEnvelopingAlgebra k g) :
    legMap ![none, some 0, some 1] (PiTensorProduct.tprod k a) =
        PiTensorProduct.tprod k ![1, a 0, a 1] ∧
      legMap ![some 0, some 1, none] (PiTensorProduct.tprod k b) =
        PiTensorProduct.tprod k ![b 0, b 1, 1] := by
  constructor
  on_goal 1 => rw [← placeLegs_eq_legMap ⟨![(1 : Fin 3), 2], by decide⟩ _ (by decide)]
  on_goal 2 => rw [← placeLegs_eq_legMap ⟨![(0 : Fin 3), 1], by decide⟩ _ (by decide)]
  all_goals
    rw [tprod_eq_prod_single]
    simp [-PiTensorProduct.singleAlgHom_apply, List.ofFn_succ, placeLegs]
    simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
      MonoidHom.mulSingle_apply]
    congr 1
    funext i
    fin_cases i <;> simp

/-- The contraction `a S(b) c` of two pairs placed in the legs `1, 2` and `0, 1`. -/
theorem contractMiddle_pairs (p q : EnvelopingPower k g 2) :
    contractMiddle k g (legMap ![none, some 0, some 1] p * legMap ![some 0, some 1, none] q) =
      contractRight k g q * contractLeft k g p := by
  refine eq_of_tprod (φ := contractMiddle k g ∘ₗ LinearMap.mulRight k _ ∘ₗ
    (legMap ![none, some 0, some 1]).toLinearMap)
    (ψ := LinearMap.mulLeft k _ ∘ₗ contractLeft k g) (fun a ↦ ?_) p
  refine eq_of_tprod (φ := contractMiddle k g ∘ₗ LinearMap.mulLeft k _ ∘ₗ
    (legMap ![some 0, some 1, none]).toLinearMap)
    (ψ := LinearMap.mulRight k _ ∘ₗ contractRight k g) (fun b ↦ ?_) q
  simp [(legMap_tprod_pairs a b).1, (legMap_tprod_pairs a b).2, legProduct_tprod, List.ofFn_succ,
    PiTensorProduct.tprod_mul_tprod, envelopingAntipode_mul, mul_assoc]

/-- The contraction `S(a) b S(c)` of two pairs placed in the legs `0, 1` and `1, 2`. -/
theorem contractOuter_pairs (p q : EnvelopingPower k g 2) :
    contractOuter k g (legMap ![some 0, some 1, none] p * legMap ![none, some 0, some 1] q) =
      contractLeft k g p * contractRight k g q := by
  refine eq_of_tprod (φ := contractOuter k g ∘ₗ LinearMap.mulRight k _ ∘ₗ
    (legMap ![some 0, some 1, none]).toLinearMap)
    (ψ := LinearMap.mulRight k _ ∘ₗ contractLeft k g) (fun a ↦ ?_) p
  refine eq_of_tprod (φ := contractOuter k g ∘ₗ LinearMap.mulLeft k _ ∘ₗ
    (legMap ![none, some 0, some 1]).toLinearMap)
    (ψ := LinearMap.mulLeft k _ ∘ₗ contractRight k g) (fun b ↦ ?_) q
  simp [(legMap_tprod_pairs b a).1, (legMap_tprod_pairs b a).2, legProduct_tprod, List.ofFn_succ,
    PiTensorProduct.tprod_mul_tprod, mul_assoc]

/-- `S(a) b` of a product with a pure tensor. -/
theorem contractLeft_mul_tprod (p : EnvelopingPower k g 2) (a :
    Fin 2 → UniversalEnvelopingAlgebra k g) :
    contractLeft k g (p * PiTensorProduct.tprod k a) = envelopingAntipode k g (a 0) * contractLeft k
      g p * a 1 := by
  refine eq_of_tprod (φ := contractLeft k g ∘ₗ LinearMap.mulRight k _)
    (ψ := LinearMap.mulRight k _ ∘ₗ LinearMap.mulLeft k _ ∘ₗ contractLeft k g) (fun b ↦ ?_) p
  simp [legProduct_tprod, List.ofFn_succ, PiTensorProduct.tprod_mul_tprod, envelopingAntipode_mul,
    mul_assoc]

/-- `a S(b)` of a product with a pure tensor. -/
theorem contractRight_tprod_mul (q : EnvelopingPower k g 2) (a :
    Fin 2 → UniversalEnvelopingAlgebra k g) :
    contractRight k g (PiTensorProduct.tprod k a * q) = a 0 * contractRight k g q *
      envelopingAntipode k g (a 1) := by
  refine eq_of_tprod (φ := contractRight k g ∘ₗ LinearMap.mulLeft k (PiTensorProduct.tprod k a))
    (ψ := LinearMap.mulRight k (envelopingAntipode k g (a 1)) ∘ₗ LinearMap.mulLeft k (a 0) ∘ₗ
      contractRight k g)
    (fun b ↦ ?_) q
  simp [legProduct_tprod, List.ofFn_succ, PiTensorProduct.tprod_mul_tprod, envelopingAntipode_mul,
    mul_assoc]

end Canon.FiniteType

end
