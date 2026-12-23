/-
The hermitian form of the cup product on the normal spaces of the abelian representations.
-/
import Canon.Casson.Walker.CorrectionTerm
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.Walker.Perturbation.Curves
import Canon.Lemmas.Walker.Frames.Lagrangian
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The hermitian form on the normal spaces

Let `F` be a free group with the basis `B` of elements `a i`, `b i`, the group of a surface with one
boundary circle.  The normal space at a character `χ` of `F` consists of the crossed homomorphisms
of `F` into `ℂ`, on which `F` acts through `χ²`.  They are determined by their values on the basis,
which are arbitrary.  The hermitian form of the cup product is non-degenerate on this space for
every `χ`, and its matrix in the dual basis depends continuously on `χ`.

## Main statements

* `ComparisonTheorems.Walker.crossedHom`: the crossed homomorphism with given values on the basis.
* `ComparisonTheorems.Walker.eq_zero_of_hermitianForm_eq_zero`: the hermitian form is non-degenerate.
* `ComparisonTheorems.Walker.gramMatrix`: its matrix, which is hermitian, invertible and continuous.
-/

open Matrix
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {χ : F →* Circle} {a b : Fin g → F} {z w : F → ℂ}

/-- The square of a character, as a homomorphism to the complex numbers. -/
def squareCharacter (χ : F →* Circle) : F →* ℂ := (powMonoidHom 2).comp (Circle.coeHom.comp χ)

/-- The value of the square of a character. -/
theorem squareCharacter_apply (γ : F) : squareCharacter χ γ = (χ γ : ℂ) ^ 2 := rfl

/-- The square of a character has absolute value one. -/
theorem squareCharacter_mul_conj (γ : F) :
    squareCharacter χ γ * conj (squareCharacter χ γ) = 1 := by
  rw [squareCharacter_apply, map_pow, ← mul_pow, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul,
    mul_inv_cancel, Circle.coe_one, one_pow]

/-- The square of a character is trivial on the products of commutators. -/
theorem squareCharacter_commutatorProd (k : ℕ) (hk : k ≤ g) :
    squareCharacter χ (SU2Rep.commutatorProd a b k) = 1 := by
  induction k with
  | zero => simp [SU2Rep.commutatorProd]
  | succ k ih =>
    have h := SU2Rep.commutatorProd_succ a b ⟨k, hk⟩
    simp only at h
    rw [h, map_mul, ih (by omega), one_mul, map_mul, map_mul, map_mul, map_inv,
      map_inv]
    have h1 := character_ne_zero (squareCharacter χ) (a ⟨k, hk⟩)
    have h2 := character_ne_zero (squareCharacter χ) (b ⟨k, hk⟩)
    field_simp

/-- The cup form `B` of two crossed homomorphisms `z` and `w` is skew-hermitian up to the product of
their values on the boundary `R`: `B(z, w) + conj B(w, z) = z(R) conj w(R)`. -/
theorem cupForm_add_conj (hz : IsCrossed χ z) (hw : IsCrossed χ w) :
    cupForm a b χ z w + conj (cupForm a b χ w z) =
      z (SU2Rep.commutatorProd a b g) * conj (w (SU2Rep.commutatorProd a b g)) := by
  let f : ℕ → ℂ := fun k =>
    z (SU2Rep.commutatorProd a b k) * conj (w (SU2Rep.commutatorProd a b k))
  have hz' : ∀ γ δ, z (γ * δ) = z γ + squareCharacter χ γ * z δ := hz
  have hw' : ∀ γ δ, w (γ * δ) = w γ + squareCharacter χ γ * w δ := hw
  have hf0 : f 0 = 0 := by
    have h1 : z 1 = 0 := by simpa using hz 1 1
    simp [f, SU2Rep.commutatorProd, h1]
  have hsum : ∑ i : Fin g, (f (i + 1) - f i) = f g := by
    rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) g, Finset.sum_range_sub, hf0, sub_zero]
  change _ = f g
  rw [← hsum, cupForm, cupForm, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [f, cup, SU2Rep.commutatorProd_succ a b i]
  have hC := squareCharacter_commutatorProd (χ := χ) (a := a) (b := b) i i.2.le
  generalize SU2Rep.commutatorProd a b i = C at *
  have h1 := squareCharacter_mul_conj (χ := χ) (a i)
  have h2 := squareCharacter_mul_conj (χ := χ) (b i)
  have ha := character_ne_zero (squareCharacter χ) (a i)
  have hb := character_ne_zero (squareCharacter χ) (b i)
  simp only [← squareCharacter_apply]
  simp only [hz', hw', map_mul, hC, crossed_inv hz', crossed_inv hw',
    map_inv, one_mul]
  have e1 : conj (squareCharacter χ (a i)) = (squareCharacter χ (a i))⁻¹ :=
    eq_inv_of_mul_eq_one_right h1
  have e2 : conj (squareCharacter χ (b i)) = (squareCharacter χ (b i))⁻¹ :=
    eq_inv_of_mul_eq_one_right h2
  simp only [map_add, map_sub, map_mul, map_neg, map_inv₀, e1, e2, Complex.conj_conj, inv_inv]
  field_simp
  ring

/-- The action of the circle on the complex numbers by the squares, written multiplicatively. -/
def squareAction : Circle →* MulAut (Multiplicative ℂ) where
  toFun u :=
    { toFun := fun v => Multiplicative.ofAdd ((u : ℂ) ^ 2 * v.toAdd)
      invFun := fun v => Multiplicative.ofAdd (((u⁻¹ : Circle) : ℂ) ^ 2 * v.toAdd)
      left_inv := fun v => by
        change Multiplicative.ofAdd (((u⁻¹ : Circle) : ℂ) ^ 2 * ((u : ℂ) ^ 2 * v.toAdd)) = v
        rw [← mul_assoc, ← mul_pow, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_pow,
          one_mul]
        rfl
      right_inv := fun v => by
        change Multiplicative.ofAdd ((u : ℂ) ^ 2 * (((u⁻¹ : Circle) : ℂ) ^ 2 * v.toAdd)) = v
        rw [← mul_assoc, ← mul_pow, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_pow,
          one_mul]
        rfl
      map_mul' := fun v w => congrArg Multiplicative.ofAdd (mul_add _ _ _) }
  map_one' := by
    ext v
    change Multiplicative.ofAdd (((1 : Circle) : ℂ) ^ 2 * v.toAdd) = v
    rw [Circle.coe_one, one_pow, one_mul]
    rfl
  map_mul' u u' := by
    ext v
    change Multiplicative.ofAdd (((u * u' : Circle) : ℂ) ^ 2 * v.toAdd) =
      Multiplicative.ofAdd ((u : ℂ) ^ 2 * ((u' : ℂ) ^ 2 * v.toAdd))
    rw [Circle.coe_mul, mul_pow, mul_assoc]

variable {ι : Type*}

/-- The crossed homomorphism with the values `x` on a basis of a free group. -/
def crossedHom (B : FreeGroupBasis ι F) (χ : F →* Circle) (x : ι → ℂ) (γ : F) : ℂ :=
  (B.lift (fun i => (⟨Multiplicative.ofAdd (x i), χ (B i)⟩ :
    Multiplicative ℂ ⋊[squareAction] Circle)) γ).left.toAdd

/-- `crossedHom` is a crossed homomorphism. -/
theorem isCrossed_crossedHom (B : FreeGroupBasis ι F) (χ : F →* Circle) (x : ι → ℂ) :
    IsCrossed χ (crossedHom B χ x) := by
  intro γ δ
  set L := B.lift (fun i => (⟨Multiplicative.ofAdd (x i), χ (B i)⟩ :
    Multiplicative ℂ ⋊[squareAction] Circle)) with hL
  have hr : SemidirectProduct.rightHom.comp L = χ := B.ext_hom _ _ fun i => by simp [hL]
  have hr' : (L γ).right = χ γ := DFunLike.congr_fun hr γ
  change (L (γ * δ)).left.toAdd = (L γ).left.toAdd + (χ γ : ℂ) ^ 2 * (L δ).left.toAdd
  rw [map_mul, SemidirectProduct.mul_left, hr']
  rfl

/-- The values of `crossedHom` on the basis. -/
theorem crossedHom_basis (B : FreeGroupBasis ι F) (χ : F →* Circle) (x : ι → ℂ) (i : ι) :
    crossedHom B χ x (B i) = x i := by
  simp [crossedHom]

/-- A property of the elements of a free group holds for all of them if it holds for `1` and for the
elements of a basis, and if it passes to products and to inverses. -/
theorem basis_induction {p : F → Prop} (B : FreeGroupBasis ι F) (h1 : p 1) (hb : ∀ i, p (B i))
    (hm : ∀ γ δ, p γ → p δ → p (γ * δ)) (hi : ∀ γ, p γ → p γ⁻¹) (γ : F) : p γ := by
  have h : ∀ w : FreeGroup ι, p (B.repr.symm w) := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simpa using h1
    | of i => exact hb i
    | inv_of i h => rw [map_inv]; exact hi _ h
    | mul x y hx hy => rw [map_mul]; exact hm _ _ hx hy
  simpa using h (B.repr γ)

/-- A crossed homomorphism is determined by its values on a basis. -/
theorem isCrossed_ext (B : FreeGroupBasis ι F) (hz : IsCrossed χ z) (hw : IsCrossed χ w)
    (h : ∀ i, z (B i) = w (B i)) : z = w := by
  have h1 : ∀ {y : F → ℂ}, IsCrossed χ y → y 1 = 0 := fun hy => by simpa using hy 1 1
  funext γ
  refine basis_induction (p := fun γ => z γ = w γ) B ((h1 hz).trans (h1 hw).symm) h
    (fun γ δ hγ hδ => ?_) (fun γ hγ => ?_) γ
  · rw [hz, hw, hγ, hδ]
  · have e1 := hz γ⁻¹ γ
    have e2 := hw γ⁻¹ γ
    rw [inv_mul_cancel, h1 hz] at e1
    rw [inv_mul_cancel, h1 hw, ← hγ] at e2
    exact add_right_cancel (e1.symm.trans e2)

/-- A family of characters is continuous if it is so on a basis. -/
theorem continuous_character {X : Type*} [TopologicalSpace X] (B : FreeGroupBasis ι F)
    {χ : X → F →* Circle} (hχ : ∀ i, Continuous fun p => χ p (B i)) (γ : F) :
    Continuous fun p => χ p γ := by
  refine basis_induction (p := fun γ => Continuous fun p => χ p γ) B ?_ hχ (fun γ δ hγ hδ => ?_)
    (fun γ hγ => ?_) γ
  · simpa only [map_one] using continuous_const
  · simp only [map_mul]
    exact Continuous.mul hγ hδ
  · simp only [map_inv]
    exact Continuous.inv hγ

/-- A family of crossed homomorphisms is continuous if it is so on a basis. -/
theorem continuous_of_isCrossed {X : Type*} [TopologicalSpace X] (B : FreeGroupBasis ι F)
    {χ : X → F →* Circle} {z : X → F → ℂ} (hχ : ∀ i, Continuous fun p => χ p (B i))
    (hz : ∀ p, IsCrossed (χ p) (z p)) (h : ∀ i, Continuous fun p => z p (B i)) (γ : F) :
    Continuous fun p => z p γ := by
  have h1 : ∀ p, z p 1 = 0 := fun p => by simpa using hz p 1 1
  have hc := fun γ => (continuous_character B hχ γ)
  refine basis_induction (p := fun γ => Continuous fun p => z p γ) B ?_ h (fun γ δ hγ hδ => ?_)
    (fun γ hγ => ?_) γ
  · simpa only [h1] using continuous_const
  · simp only [hz _ γ δ]
    exact hγ.add (((continuous_subtype_val.comp (hc γ)).pow 2).mul hδ)
  · have e : ∀ p, z p γ⁻¹ = -(((χ p γ)⁻¹ : Circle) : ℂ) ^ 2 * z p γ := fun p => by
      have e1 := hz p γ⁻¹ γ
      rw [inv_mul_cancel, h1, map_inv] at e1
      linear_combination -e1
    simp only [e]
    exact ((continuous_subtype_val.comp (hc γ).inv).pow 2).neg.mul hγ

/-- The values of a crossed homomorphism on two successive products of commutators. -/
theorem crossed_commutatorProd_succ (hz : IsCrossed χ z) (i : Fin g) :
    z (SU2Rep.commutatorProd a b (i + 1)) = z (SU2Rep.commutatorProd a b i) +
      ((1 - squareCharacter χ (b i)) * z (a i) + (squareCharacter χ (a i) - 1) * z (b i)) := by
  have hz' : ∀ γ δ, z (γ * δ) = z γ + squareCharacter χ γ * z δ := hz
  rw [SU2Rep.commutatorProd_succ a b i, hz', squareCharacter_commutatorProd _ i.2.le, one_mul,
    crossed_commutator hz']

/-- The value of a crossed homomorphism on the boundary, the product of all commutators. -/
theorem crossed_commutatorProd (hz : IsCrossed χ z) :
    z (SU2Rep.commutatorProd a b g) = ∑ i : Fin g,
      ((1 - squareCharacter χ (b i)) * z (a i) + (squareCharacter χ (a i) - 1) * z (b i)) := by
  have h1 : z (SU2Rep.commutatorProd a b 0) = 0 := by
    have : z 1 = 0 := by simpa using hz 1 1
    simpa [SU2Rep.commutatorProd] using this
  have h2 := Finset.sum_range_sub (fun k => z (SU2Rep.commutatorProd a b k)) g
  rw [h1, sub_zero, ← Fin.sum_univ_eq_sum_range (fun k => z (SU2Rep.commutatorProd a b (k + 1)) -
    z (SU2Rep.commutatorProd a b k)) g] at h2
  rw [← h2]
  exact Finset.sum_congr rfl fun i _ => by
    rw [crossed_commutatorProd_succ hz i, add_sub_cancel_left]

/-- The hermitian form of crossed homomorphisms, computed with one cup product. -/
theorem hermitianForm_eq (hz : IsCrossed χ z) (hw : IsCrossed χ w) :
    hermitianForm a b χ z w = Complex.I * (cupForm a b χ z w -
      z (SU2Rep.commutatorProd a b g) * conj (w (SU2Rep.commutatorProd a b g)) / 2) := by
  have h := cupForm_add_conj (a := a) (b := b) hz hw
  rw [hermitianForm, ← h]
  ring

/-- **The hermitian form is non-degenerate** on the crossed homomorphisms, for every character. -/
theorem eq_zero_of_hermitianForm_eq_zero (B : FreeGroupBasis (Fin g ⊕ Fin g) F)
    (hz : IsCrossed χ z) (h : ∀ w, IsCrossed χ w →
      hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ z w = 0) : z = 0 := by
  set a : Fin g → F := fun i => B (Sum.inl i) with ha
  set b : Fin g → F := fun i => B (Sum.inr i) with hb
  set ρ := z (SU2Rep.commutatorProd a b g) with hρ
  have hz' : ∀ γ δ, z (γ * δ) = z γ + squareCharacter χ γ * z δ := hz
  -- the equation for a crossed homomorphism supported in one handle
  have key : ∀ (i : Fin g) (p q : ℂ),
      z (SU2Rep.commutatorProd a b i) * conj p -
        z (SU2Rep.commutatorProd a b i * a i * b i * (a i)⁻¹) *
          conj (squareCharacter χ (b i) * p) +
        z (SU2Rep.commutatorProd a b i * a i) * conj (squareCharacter χ (a i) * q) -
        z (SU2Rep.commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹)) * conj q -
        ρ * conj ((1 - squareCharacter χ (b i)) * p + (squareCharacter χ (a i) - 1) * q) / 2 =
          0 := by
    intro i p q
    let x : Fin g ⊕ Fin g → ℂ := Sum.elim (Pi.single i p) (Pi.single i q)
    have hw := isCrossed_crossedHom B χ x
    have hwa : ∀ j, crossedHom B χ x (a j) = if j = i then p else 0 := fun j => by
      rw [ha, crossedHom_basis]; simp [x, Pi.single_apply]
    have hwb : ∀ j, crossedHom B χ x (b j) = if j = i then q else 0 := fun j => by
      rw [hb, crossedHom_basis]; simp [x, Pi.single_apply]
    have e := h _ hw
    rw [hermitianForm_eq hz hw, mul_eq_zero, or_iff_right Complex.I_ne_zero,
      crossed_commutatorProd hw, Finset.sum_eq_single i, cupForm, Finset.sum_eq_single i] at e
    · simp only [cup, hwa, hwb] at e
      simp only [← squareCharacter_apply] at e
      have hC := squareCharacter_commutatorProd (χ := χ) (a := a) (b := b) i i.2.le
      have h1 := character_ne_zero (squareCharacter χ) (a i)
      have h2 := character_ne_zero (squareCharacter χ) (b i)
      have e1 : squareCharacter χ (SU2Rep.commutatorProd a b i * a i * b i * (a i)⁻¹) =
          squareCharacter χ (b i) := by
        rw [map_mul, map_mul, map_mul, hC, map_inv]; field_simp
      have e2 : squareCharacter χ (SU2Rep.commutatorProd a b i * a i) =
          squareCharacter χ (a i) := by rw [map_mul, hC, one_mul]
      have e3 : squareCharacter χ (SU2Rep.commutatorProd a b i *
          (a i * b i * (a i)⁻¹ * (b i)⁻¹)) = 1 := by
        rw [map_mul, map_mul, map_mul, map_mul, hC, map_inv, map_inv]; field_simp
      rw [hC, e1, e2, e3, one_mul, one_mul] at e
      exact e
    · intro j _ hj
      simp [cup, hwa, hwb, hj]
    · simp
    · intro j _ hj
      simp [hwa, hwb, hj]
    · simp
  -- its solution is a multiple of the direction of conjugation of the handle
  have sol : ∀ i : Fin g, z (a i) = (squareCharacter χ (a i) - 1) *
        (z (SU2Rep.commutatorProd a b i) - ρ / 2) ∧
      z (b i) = (squareCharacter χ (b i) - 1) * (z (SU2Rep.commutatorProd a b i) - ρ / 2) := by
    intro i
    have k1 := key i 1 0
    have k2 := key i 0 1
    have hC := squareCharacter_commutatorProd (χ := χ) (a := a) (b := b) i i.2.le
    have h1 := squareCharacter_mul_conj (χ := χ) (a i)
    have h2 := squareCharacter_mul_conj (χ := χ) (b i)
    have na := character_ne_zero (squareCharacter χ) (a i)
    have nb := character_ne_zero (squareCharacter χ) (b i)
    have c1 : conj (squareCharacter χ (a i)) = (squareCharacter χ (a i))⁻¹ :=
      eq_inv_of_mul_eq_one_right h1
    have c2 : conj (squareCharacter χ (b i)) = (squareCharacter χ (b i))⁻¹ :=
      eq_inv_of_mul_eq_one_right h2
    simp only [hz', map_mul, hC, crossed_inv hz', map_inv, one_mul, map_one, map_zero,
      mul_one, mul_zero, map_sub, c1, c2, add_zero, sub_zero, zero_add] at k1 k2
    generalize squareCharacter χ (a i) = α at *
    generalize squareCharacter χ (b i) = β at *
    generalize z (SU2Rep.commutatorProd a b i) = S at *
    generalize z (a i) = x at *
    generalize z (b i) = y at *
    have A : (β - 1) * (S - ρ / 2 + x) = α * y := by
      field_simp at k1
      linear_combination k1 / 2
    have A' : x - (α - 1) * (S - ρ / 2) = α * ((1 - β) * x + (α - 1) * y) := by
      field_simp at k2
      linear_combination k2 / 2
    have hx : x = (α - 1) * (S - ρ / 2) := by
      have e : β * (x - (α - 1) * (S - ρ / 2)) = 0 := by linear_combination A' - (α - 1) * A
      exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left nb)
    refine ⟨hx, mul_left_cancel₀ na ?_⟩
    rw [← A, hx]
    ring
  have hr : ∀ i : Fin g, (1 - squareCharacter χ (b i)) * z (a i) +
      (squareCharacter χ (a i) - 1) * z (b i) = 0 := fun i => by
    rw [(sol i).1, (sol i).2]; ring
  have hρ0 : ρ = 0 := by
    rw [hρ, crossed_commutatorProd hz]
    exact Finset.sum_eq_zero fun i _ => hr i
  have hS : ∀ k ≤ g, z (SU2Rep.commutatorProd a b k) = 0 := fun k => by
    induction k with
    | zero =>
      intro _
      have : z 1 = 0 := by simpa using hz 1 1
      simpa [SU2Rep.commutatorProd] using this
    | succ k ih =>
      intro hk
      have e := crossed_commutatorProd_succ (a := a) (b := b) hz ⟨k, hk⟩
      rw [hr, add_zero] at e
      exact e.trans (ih (by omega))
  have h0 : IsCrossed χ (0 : F → ℂ) := fun _ _ => by simp
  refine isCrossed_ext B hz h0 fun i => ?_
  rcases i with i | i
  · change z (a i) = 0
    rw [(sol i).1, hS i i.2.le, hρ0]; simp
  · change z (b i) = 0
    rw [(sol i).2, hS i i.2.le, hρ0]; simp

/-- The hermitian form of the cup product as a sesquilinear map, conjugate linear in its first
argument, which is the second one of `hermitianForm`. -/
def hermitianMap (a b : Fin g → F) (χ : F →* Circle) : (F → ℂ) →ₗ⋆[ℂ] (F → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun w z => hermitianForm a b χ z w)
    (fun w w' z => by
      simp only [hermitianForm, cupForm, cup, Pi.add_apply, map_add, mul_add, add_mul, map_sum,
        map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring)
    (fun c w z => by
      simp only [hermitianForm, cupForm, cup, Pi.smul_apply, smul_eq_mul, map_mul, map_sum,
        Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib, map_sub, map_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)
    (fun w z z' => by
      simp only [hermitianForm, cupForm, cup, Pi.add_apply, map_add, mul_add, add_mul, map_sum,
        map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring)
    (fun c w z => by
      simp only [hermitianForm, cupForm, cup, Pi.smul_apply, smul_eq_mul, map_mul, map_sum,
        Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib, map_sub, map_add, RingHom.id_apply,
        Complex.conj_conj]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring)

/-- A crossed homomorphism is the combination of those of the dual basis. -/
theorem crossedHom_eq_sum [Fintype ι] [DecidableEq ι] (B : FreeGroupBasis ι F) (χ : F →* Circle)
    (x : ι → ℂ) : crossedHom B χ x = ∑ k, x k • crossedHom B χ (Pi.single k 1) := by
  refine isCrossed_ext B (isCrossed_crossedHom B χ x) (fun γ δ => ?_) fun i => ?_
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      isCrossed_crossedHom B χ (Pi.single _ 1) γ δ, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp [crossedHom_basis, Pi.single_apply]

/-- The matrix of the hermitian form in the dual basis. -/
def gramMatrix (B : FreeGroupBasis (Fin g ⊕ Fin g) F) (χ : F →* Circle) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ :=
  Matrix.of fun l k => hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ
    (crossedHom B χ (Pi.single k 1)) (crossedHom B χ (Pi.single l 1))

/-- The hermitian form in terms of the values on the basis. -/
theorem hermitianForm_crossedHom (B : FreeGroupBasis (Fin g ⊕ Fin g) F) (χ : F →* Circle)
    (x y : Fin g ⊕ Fin g → ℂ) :
    hermitianForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ (crossedHom B χ x)
      (crossedHom B χ y) = star y ⬝ᵥ gramMatrix B χ *ᵥ x := by
  rw [crossedHom_eq_sum B χ x, crossedHom_eq_sum B χ y]
  change hermitianMap (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) χ _ _ = _
  simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    RingHom.id_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  change _ = star (y l) * (hermitianForm _ _ χ _ _ * x k)
  change x k * (conj (y l) * hermitianForm _ _ χ _ _) = _
  rw [RCLike.star_def]
  ring

/-- The hermitian form is hermitian. -/
theorem hermitianForm_conj (a b : Fin g → F) (χ : F →* Circle) (z w : F → ℂ) :
    conj (hermitianForm a b χ z w) = hermitianForm a b χ w z := by
  simp only [hermitianForm, map_mul, map_sub, map_div₀, Complex.conj_I, Complex.conj_conj,
    map_ofNat]
  ring

/-- The matrix of the hermitian form is hermitian. -/
theorem isHermitian_gramMatrix (B : FreeGroupBasis (Fin g ⊕ Fin g) F) (χ : F →* Circle) :
    (gramMatrix B χ).IsHermitian := by
  ext l k
  exact hermitianForm_conj _ _ _ _ _

/-- The matrix of the hermitian form is invertible. -/
theorem isUnit_gramMatrix (B : FreeGroupBasis (Fin g ⊕ Fin g) F) (χ : F →* Circle) :
    IsUnit (gramMatrix B χ) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun x hx => ?_
  have hx' : gramMatrix B χ *ᵥ x = 0 := hx
  have h := eq_zero_of_hermitianForm_eq_zero B (isCrossed_crossedHom B χ x) fun w hw => by
    have e : w = crossedHom B χ fun i => w (B i) :=
      isCrossed_ext B hw (isCrossed_crossedHom _ _ _) fun i =>
        (crossedHom_basis B χ (fun i => w (B i)) i).symm
    rw [e, hermitianForm_crossedHom, hx', dotProduct_zero]
  funext i
  rw [← crossedHom_basis B χ x i, h]
  rfl

/-- The matrix of the hermitian form depends continuously on the character. -/
theorem continuous_gramMatrix {X : Type*} [TopologicalSpace X]
    (B : FreeGroupBasis (Fin g ⊕ Fin g) F) {χ : X → F →* Circle}
    (hχ : ∀ i, Continuous fun p => χ p (B i)) : Continuous fun p => gramMatrix B (χ p) := by
  refine continuous_matrix fun l k => ?_
  have hc : ∀ x γ, Continuous fun p => crossedHom B (χ p) x γ := fun x γ =>
    continuous_of_isCrossed B hχ (fun p => isCrossed_crossedHom B (χ p) x)
      (fun i => by simpa only [crossedHom_basis] using continuous_const) γ
  have hs : ∀ γ, Continuous fun p => ((χ p γ : Circle) : ℂ) := fun γ =>
    continuous_subtype_val.comp (continuous_character B hχ γ)
  have hcup : ∀ x y, Continuous fun p => cupForm (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i))
      (χ p) (crossedHom B (χ p) x) (crossedHom B (χ p) y) := fun x y => by
    refine continuous_finsetSum _ fun i _ => ?_
    have : ∀ γ δ, Continuous fun p => cup (χ p) (crossedHom B (χ p) x) (crossedHom B (χ p) y) γ δ :=
      fun γ δ => (hc x γ).mul (Complex.continuous_conj.comp (((hs γ).pow 2).mul (hc y δ)))
    exact (((this _ _).sub (this _ _)).add (this _ _)).sub (this _ _)
  exact continuous_const.mul ((hcup _ _).sub (Complex.continuous_conj.comp (hcup _ _)))

/-- The matrix of the hermitian form at the trivial character. -/
theorem gramMatrix_one (B : FreeGroupBasis (Fin g ⊕ Fin g) F) :
    gramMatrix B 1 = fromBlocks 0 (-(Complex.I • 1)) (Complex.I • 1) 0 := by
  have hz : ∀ x : Fin g ⊕ Fin g → ℂ, ∀ γ δ, crossedHom B 1 x (γ * δ) =
      crossedHom B 1 x γ + crossedHom B 1 x δ := fun x γ δ => by
    simpa using isCrossed_crossedHom B 1 x γ δ
  have hinv : ∀ x : Fin g ⊕ Fin g → ℂ, ∀ γ, crossedHom B 1 x γ⁻¹ = -crossedHom B 1 x γ :=
    fun x γ => by
      have h1 : crossedHom B 1 x 1 = 0 := by simpa using hz x 1 1
      have h2 := hz x γ γ⁻¹
      rw [mul_inv_cancel, h1] at h2
      linear_combination -h2
  have hR : ∀ x : Fin g ⊕ Fin g → ℂ, ∀ k ≤ g, crossedHom B 1 x
      (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) k) = 0 := by
    intro x k
    induction k with
    | zero => intro _; simpa [SU2Rep.commutatorProd] using hz x 1 1
    | succ k ih =>
      intro hk
      have e := crossed_commutatorProd_succ (a := fun i => B (Sum.inl i))
        (b := fun i => B (Sum.inr i)) (isCrossed_crossedHom B 1 x) ⟨k, hk⟩
      simpa [squareCharacter_apply, ih (by omega)] using e
  ext l k
  rw [gramMatrix, Matrix.of_apply, hermitianForm_eq (isCrossed_crossedHom _ _ _)
    (isCrossed_crossedHom _ _ _), hR _ g le_rfl, cupForm]
  have : ∀ i : Fin g, crossedHom B 1 (Pi.single k 1)
      (SU2Rep.commutatorProd (fun i => B (Sum.inl i)) (fun i => B (Sum.inr i)) i) = 0 :=
    fun i => hR _ i i.2.le
  simp only [cup, hz, hinv, this, crossedHom_basis]
  rcases l with l | l <;> rcases k with k | k <;>
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- At the trivial character the normal space has a unitary frame. -/
theorem exists_frame_gramMatrix_one (B : FreeGroupBasis (Fin g ⊕ Fin g) F) :
    ∃ E : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ,
      Eᴴ * gramMatrix B 1 * E = splitForm (Fin g) := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h3 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by rw [← mul_inv, ← sq, h2]
  have h4 : star ((√2 : ℝ) : ℂ)⁻¹ = ((√2 : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv]; exact Complex.conj_ofReal _
  refine ⟨((√2 : ℝ) : ℂ)⁻¹ • fromBlocks 1 1 (Complex.I • 1) (-(Complex.I • 1)), ?_⟩
  rw [gramMatrix_one, conjTranspose_smul, h4, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    smul_smul, h3, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_smul]
  congr 1 <;> ext i j <;> by_cases h : i = j <;> simp [h, Matrix.one_apply] <;> ring_nf

end ComparisonTheorems.Walker
