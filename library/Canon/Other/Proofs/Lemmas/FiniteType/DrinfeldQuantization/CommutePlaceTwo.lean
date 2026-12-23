import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.Twist
import Canon.Other.Proofs.Lemmas.FiniteType.TopologicallyFreeBraiding

/-!
# Invariant elements commute with the invariant tensor

For a symmetric invariant tensor `t` the sum `t₁₂ + t₂₁` differs from the image of the Casimir
element under the coproduct by central elements, so it commutes with every invariant element.
-/

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.EnvelopingPower

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {n : ℕ}

/-- The value of a tensor at two linear maps into an algebra. -/
def placeAt {B : Type*} [Ring B] [Algebra k B] (α β : g →ₗ[k] B) : g ⊗[k] g →ₗ[k] B :=
  TensorProduct.lift (((LinearMap.mul k B).comp α).compl₂ β)

theorem placeAt_tmul {B : Type*} [Ring B] [Algebra k B] (α β : g →ₗ[k] B) (x y : g) :
    placeAt α β (x ⊗ₜ y) = α x * β y :=
  rfl

theorem placeTwo_comm_apply {i j : Fin n} (h : i ≠ j) (s : g ⊗[k] g) :
    placeTwo (k := k) i j (TensorProduct.comm k g g s) = placeTwo j i s := by
  induction s with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | tmul x y =>
    rw [TensorProduct.comm_tmul, placeTwo_tmul, placeTwo_tmul]
    exact (commute_leg h y x).eq

/-- The product of an invariant tensor in one leg commutes with the elements of that leg. -/
theorem commute_placeTwo_self (j : Fin n) {t : g ⊗[k] g} (ht : IsQuasitriangularTensor t) (z : g) :
    Commute (leg (k := k) j z) (placeTwo j j t) := by
  have key : ∀ s : g ⊗[k] g, leg (k := k) j z * placeTwo j j s - placeTwo j j s * leg j z =
      placeTwo j j ⁅z, s⁆ := fun s ↦ by
    induction s with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, lie_add, mul_add, add_mul, ← ha, ← hb]
      abel
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, placeTwo_tmul, placeTwo_tmul,
        placeTwo_tmul, LieHom.map_lie, LieHom.map_lie]
      simp only [LieRing.of_associative_ring_bracket, sub_mul, mul_sub, mul_assoc]
      abel
  exact sub_eq_zero.1 ((key t).trans (by rw [ht.invariant, map_zero]))

theorem commute_leg_placeTwo_of_ne {i j : Fin n} (h : i ≠ j) (z : g) (t : g ⊗[k] g) :
    Commute (leg (k := k) i z) (placeTwo j j t) := by
  induction t with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_right hb
  | tmul x y => exact (commute_leg h z x).mul_right (commute_leg h z y)

/-- The product of an invariant tensor in one leg is central. -/
theorem commute_placeTwo_self_right (j : Fin n) {t : g ⊗[k] g} (ht : IsQuasitriangularTensor t)
    (u : EnvelopingPower k g n) : Commute u (placeTwo j j t) := by
  have hu : u ∈ Algebra.adjoin k (Set.range fun p : Fin n × g ↦ leg (k := k) p.1 p.2) := by
    rw [BraidedPair.adjoin_leg]; trivial
  induction hu using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨⟨i, z⟩, rfl⟩ := hp
    rcases eq_or_ne i j with rfl | h
    · exact commute_placeTwo_self i ht z
    · exact commute_leg_placeTwo_of_ne h z t
  | algebraMap r => exact Algebra.commutes r _
  | add u w _ _ hu hw => exact hu.add_left hw
  | mul u w _ _ hu hw => exact hu.mul_left hw

/-- An invariant element in two legs commutes with a symmetric invariant tensor. -/
theorem commute_placeTwo_of_isInvariant [Invertible (2 : k)] {t : g ⊗[k] g}
    (ht : IsQuasitriangularTensor t) {u : EnvelopingPower k g 2} (hu : IsInvariant u) :
    Commute u (placeTwo 0 1 t) := by
  let D : g →ₗ[k] EnvelopingPower k g 2 :=
    (leg (k := k) (0 : Fin 2)).toLinearMap + (leg (k := k) (1 : Fin 2)).toLinearMap
  have hD : ∀ s, Commute u (placeAt D D s) := fun s ↦ by
    induction s with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | tmul x y =>
      have hd : ∀ z, Commute u (D z) := fun z ↦ by
        have h := (hu z).symm
        rwa [Fin.sum_univ_two] at h
      exact (hd x).mul_right (hd y)
  have e : ∀ s : g ⊗[k] g, placeAt D D s = placeTwo 0 0 s + placeTwo 1 1 s +
      (placeTwo 0 1 s + placeTwo 1 0 s) := fun s ↦ by
    induction s with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | tmul x y =>
      simp only [placeAt_tmul, D, LinearMap.add_apply, LieHom.coe_toLinearMap, placeTwo_tmul,
        mul_add, add_mul]
      abel
  have hs : placeTwo (k := k) (1 : Fin 2) 0 t = placeTwo 0 1 t := by
    rw [← placeTwo_comm_apply (show (0 : Fin 2) ≠ 1 by decide), ht.symm]
  have h₁ := ((hD t).sub_right (commute_placeTwo_self_right 0 ht u)).sub_right
    (commute_placeTwo_self_right 1 ht u)
  have h₂ : placeAt D D t - placeTwo 0 0 t - placeTwo 1 1 t = (2 : k) • placeTwo 0 1 t := by
    rw [e, hs, two_smul]; abel
  rw [h₂] at h₁
  simpa [smul_smul] using h₁.smul_right (⅟(2 : k))

end Canon.FiniteType.EnvelopingPower
