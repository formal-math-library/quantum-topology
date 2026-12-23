import Canon.Lemmas.MainEquivalence.DeepBundles.Factorisation

/-!
# Groups with triangular coordinates

The elements of a unipotent group have coordinates such that a coordinate of a product is the sum of
those of the factors up to a function of the coordinates of lower level. If every coordinate is
uniquely a difference of coordinates of elements of two groups up to an element of a complement,
then every element is uniquely a product of elements of the two groups and one with coordinates in
the complements.

## Main definitions

* `MainEquivalence.IsTriangular`: triangular coordinates on a group.

## Main results

* `MainEquivalence.IsTriangular.existsUnique_factorisation`
-/

noncomputable section

namespace PositiveGradedBialgebra

/-- Maps that are triangular up to bijections are bijective. -/
theorem bijective_of_sub_eq {I : Type*} [Finite I] (ℓ : I → ℕ) {A B : I → Type*}
    [∀ i, AddCommGroup (B i)] {f : (∀ i, A i) → ∀ i, B i} {v : ∀ i, A i → B i}
    (hv : ∀ i, Function.Bijective (v i))
    (h : ∀ i x y, (∀ j, ℓ j < ℓ i → x j = y j) → f x i - f y i = v i (x i) - v i (y i)) :
    Function.Bijective f := by
  classical
  have hA (i : I) : Nonempty (A i) := ⟨((hv i).2 0).choose⟩
  refine bijective_of_triangular ℓ f (fun i x y hxy hi ↦ ?_) fun i x ↦ ?_
  · rw [← sub_eq_zero, h i x y hxy, hi, sub_self]
  · have hu (a : A i) : f (Function.update x i a) i = v i a + (f x i - v i (x i)) := by
      have := h i (Function.update x i a) x fun j hj ↦
        Function.update_of_ne (by rintro rfl; exact hj.false) _ _
      rw [Function.update_self, sub_eq_iff_eq_add] at this
      rw [this]
      abel
    rw [show (fun a ↦ f (Function.update x i a) i) = fun a ↦ v i a + (f x i - v i (x i)) from
      funext hu]
    exact (Equiv.addRight (f x i - v i (x i))).bijective.comp (hv i)

end PositiveGradedBialgebra

namespace MainEquivalence

open PositiveGradedBialgebra

/-- Coordinates of the elements of a group are triangular if every family of coordinates belongs to
one element and changes of the factors change a coordinate of the product by the sum, as long as the
coordinates of lower level stay the same. -/
structure IsTriangular {Γ D : Type*} [Group Γ] {M : D → Type*} [∀ d, AddCommGroup (M d)]
    (ℓ : D → ℕ) (x : Γ → ∀ d, M d) : Prop where
  bijective : Function.Bijective x
  map_one : x 1 = 0
  mul_sub_mul {d : D} {g g' h h' : Γ} (hg : ∀ e, ℓ e < ℓ d → x g e = x g' e)
    (hh : ∀ e, ℓ e < ℓ d → x h e = x h' e) :
    x (g * h) d - x (g' * h') d = (x g d - x g' d) + (x h d - x h' d)

variable {Γ Γ₀ Γ₁ D : Type*} [Group Γ] [Group Γ₁] {M M₀ M₁ : D → Type*}
  [∀ d, AddCommGroup (M d)] [∀ d, AddCommGroup (M₁ d)] {ℓ : D → ℕ} {x : Γ → ∀ d, M d}
  {x₀ : Γ₀ → ∀ d, M₀ d} {x₁ : Γ₁ → ∀ d, M₁ d}

/-- Products of elements with the same coordinates below a level have the same coordinates there. -/
theorem IsTriangular.mul_eq_mul (h : IsTriangular ℓ x) {d : D} {g g' u u' : Γ}
    (hg : ∀ e, ℓ e < ℓ d → x g e = x g' e) (hu : ∀ e, ℓ e < ℓ d → x u e = x u' e) (e : D)
    (he : ℓ e < ℓ d) : x (g * u) e = x (g' * u') e := by
  rw [← sub_eq_zero, h.mul_sub_mul (fun c hc ↦ hg c (hc.trans he)) fun c hc ↦ hu c (hc.trans he),
    hg e he, hu e he, sub_self, sub_self, add_zero]

/-- **Factorisation in a group with triangular coordinates**: if every coordinate is uniquely a
difference of coordinates of elements of two groups up to an element of a complement, then every
element is uniquely a product `l * s * r⁻¹` with `l` and `r` from the two groups and the coordinates
of `s` in the complements. -/
theorem IsTriangular.existsUnique_factorisation [Finite D] (h : IsTriangular ℓ x)
    (h₀ : Function.Bijective x₀) (h₁ : Function.Bijective x₁) {ι₀ : Γ₀ → Γ} {ι₁ : Γ₁ →* Γ}
    {r₀ : ∀ d, M₀ d → M d} {r₁ : ∀ d, M₁ d →+ M d} (hr₀ : ∀ g d, x (ι₀ g) d = r₀ d (x₀ g d))
    (hr₁ : ∀ g d, x (ι₁ g) d = r₁ d (x₁ g d)) {Y : D → Type*} {s : (∀ d, Y d) → Γ}
    {ε : ∀ d, Y d → M d} (hs : ∀ y d, x (s y) d = ε d (y d))
    (hb : ∀ d, Function.Bijective fun p : (M₀ d × M₁ d) × Y d ↦ r₀ d p.1.1 - r₁ d p.1.2 + ε d p.2)
    (g : Γ) : ∃! p : (∀ d, Y d) × Γ₀ × Γ₁, ι₀ p.2.1 * s p.1 = g * ι₁ p.2.2 := by
  let e₀ := Equiv.ofBijective x₀ h₀
  let e₁ := Equiv.ofBijective x₁ h₁
  let l (a : ∀ d, (M₀ d × M₁ d) × Y d) : Γ₀ := e₀.symm fun d ↦ (a d).1.1
  let m (a : ∀ d, (M₀ d × M₁ d) × Y d) : Γ₁ := e₁.symm fun d ↦ -(a d).1.2
  let y (a : ∀ d, (M₀ d × M₁ d) × Y d) (d : D) : Y d := (a d).2
  have hl (a d) : x (ι₀ (l a)) d = r₀ d (a d).1.1 := by
    rw [hr₀, show x₀ (l a) = fun d ↦ (a d).1.1 from e₀.apply_symm_apply _]
  have hm (a d) : x (ι₁ (m a)) d = -r₁ d (a d).1.2 := by
    rw [hr₁, show x₁ (m a) = fun d ↦ -(a d).1.2 from e₁.apply_symm_apply _, map_neg]
  let P (a : ∀ d, (M₀ d × M₁ d) × Y d) : Γ := ι₀ (l a) * s (y a) * ι₁ (m a)
  have hP : Function.Bijective P := by
    refine (Function.Bijective.of_comp_iff' h.bijective P).1 (bijective_of_sub_eq ℓ hb
      fun d a b hab ↦ ?_)
    have el : ∀ c, ℓ c < ℓ d → x (ι₀ (l a)) c = x (ι₀ (l b)) c := fun c hc ↦ by
      rw [hl, hl, hab c hc]
    have es : ∀ c, ℓ c < ℓ d → x (s (y a)) c = x (s (y b)) c := fun c hc ↦ by
      rw [hs, hs, show y a c = y b c from congrArg Prod.snd (hab c hc)]
    have em : ∀ c, ℓ c < ℓ d → x (ι₁ (m a)) c = x (ι₁ (m b)) c := fun c hc ↦ by
      rw [hm, hm, hab c hc]
    refine (h.mul_sub_mul (h.mul_eq_mul el es) em).trans ?_
    rw [h.mul_sub_mul el es, hl, hl, hm, hm, hs, hs]
    abel
  obtain ⟨a, ha, hu⟩ := hP.existsUnique g
  refine ⟨(y a, l a, (m a)⁻¹), ?_, fun ⟨z, u, v⟩ hp ↦ ?_⟩
  · change ι₀ (l a) * s (y a) = g * ι₁ (m a)⁻¹
    rw [map_inv, ← ha, mul_inv_cancel_right]
  · let b (d : D) : (M₀ d × M₁ d) × Y d := ((x₀ u d, -x₁ v⁻¹ d), z d)
    have hlb : l b = u := e₀.symm_apply_apply u
    have hmb : m b = v⁻¹ :=
      (congrArg e₁.symm (funext fun d ↦ neg_neg _)).trans (e₁.symm_apply_apply v⁻¹)
    have hb : P b = g := by
      change ι₀ (l b) * s z * ι₁ (m b) = g
      rw [hlb, hmb, map_inv, mul_inv_eq_iff_eq_mul]
      exact hp
    rw [← hu b hb, hlb, hmb, inv_inv]

end MainEquivalence
