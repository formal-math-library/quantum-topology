import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Gauge

/-!
# The holonomy of a small cocycle

A small multiplicative cocycle on a cover with connected nerve is the quotient of its products
along paths from a base index. These products turn each element of the group into a matrix, and
composing the two gives a homomorphism of the group into the isometries.

## Main results

* `Canon.CoreCover.edgeHom_pathWord`
* `Canon.CoreCover.IsSmall.primitive`
* `Canon.CoreCover.IsSmall.toIsometryEquiv_mul`
-/

noncomputable section

open Set
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

/-- The twist of a matrix is its conjugate by the isometry. -/
theorem UpperHalfSpace3.toIsometryEquiv_twist (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (C : SL(2, ℂ)) : toIsometryEquiv (twist γ C) = γ * toIsometryEquiv C * γ⁻¹ := by
  ext1 p
  obtain ⟨q, rfl⟩ := γ.surjective p
  show twist γ C • γ q = γ (C • γ⁻¹ (γ q))
  rw [twist_smul, IsometryEquiv.inv_apply_self]

namespace CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ}

/-- A primitive telescopes along paths. -/
theorem edgeHom_pathWord {u : baseTuples Γ g h c r 1 → Sl2} {b : Γ × V → SL(2, ℂ)}
    (hb : ∀ p q, Meets g h c r ![p, q] → edgeHom u (FreeGroup.of (p, q)) = b p * (b q)⁻¹)
    {x y : Γ × V} {P : List (Γ × V)} (hP : IsMeetingPath g h c r x y P) :
    edgeHom u (pathWord P) = b x * (b y)⁻¹ := by
  induction P generalizing x with
  | nil => simp [IsMeetingPath] at hP
  | cons p P ih =>
    obtain ⟨hc, hx, hy⟩ := hP
    obtain rfl : p = x := by simpa using hx
    cases P with
    | nil =>
      obtain rfl : p = y := by simpa using hy
      simp [pathWord_singleton]
    | cons q P =>
      rw [List.isChain_cons_cons] at hc
      rw [pathWord_cons_cons, map_mul, hb p q hc.1, ih ⟨hc.2, rfl, by simpa using hy⟩]
      group

/-- A function that agrees on meeting indices is constant when paths join all indices. -/
theorem eq_of_isMeetingPath {α : Type*} {f : Γ × V → α}
    (hf : ∀ p q, Meets g h c r ![p, q] → f p = f q) {x y : Γ × V} {P : List (Γ × V)}
    (hP : IsMeetingPath g h c r x y P) : f x = f y := by
  induction P generalizing x with
  | nil => simp [IsMeetingPath] at hP
  | cons p P ih =>
    obtain ⟨hc, hx, hy⟩ := hP
    obtain rfl : p = x := by simpa using hx
    cases P with
    | nil =>
      obtain rfl : p = y := by simpa using hy
      rfl
    | cons q P =>
      rw [List.isChain_cons_cons] at hc
      exact (hf p q hc.1).trans (ih ⟨hc.2, rfl, by simpa using hy⟩)

variable {u : baseTuples Γ g h c r 1 → Sl2} {x₀ : Γ × V} {R : Γ × V → List (Γ × V)}

/-- The products along chosen paths from the base index are the primitive of a small cocycle that
is trivial at the base index, and turn translations into twists up to the matrix of the element. -/
theorem IsSmall.primitive (hu : IsSmall u)
    (hflat : ∀ s, Meets g h c r s → edgeHom u (triangleWord s) = 1)
    (hR : ∀ y, IsMeetingPath g h c r x₀ y (R y))
    (hprim : ∀ a : Γ × V → Γ × V → SL(2, ℂ),
      (∀ x y z, Meets g h c r ![x, y, z] → a x y * a y z = a x z) →
        ∃ b : Γ × V → SL(2, ℂ), ∀ x y, Meets g h c r ![x, y] → a x y = b x * (b y)⁻¹) :
    (∀ p q, Meets g h c r ![p, q] → edgeHom u (FreeGroup.of (p, q)) =
      edgeHom u (pathWord (R p))⁻¹ * (edgeHom u (pathWord (R q))⁻¹)⁻¹) ∧
    edgeHom u (pathWord (R x₀)) = 1 ∧
    ∀ (γ : Γ) (x : Γ × V), edgeHom u (pathWord (R (γ * x₀.1, x₀.2))) =
      (edgeHom u (pathWord (R (γ * x.1, x.2)))⁻¹)⁻¹ *
        twist γ.1 (edgeHom u (pathWord (R x))⁻¹) := by
  obtain ⟨b, hb⟩ := hprim (fun p q => edgeHom u (FreeGroup.of (p, q))) fun x y z hs => by
    have h1 := hflat ![x, y, z] hs
    simp only [triangleWord, map_mul, map_inv, mul_inv_eq_one] at h1
    simpa using h1
  have hbR : ∀ y, edgeHom u (pathWord (R y))⁻¹ = b y * (b x₀)⁻¹ := fun y => by
    rw [map_inv, edgeHom_pathWord hb (hR y)]
    group
  have hedge : ∀ p q, Meets g h c r ![p, q] → edgeHom u (FreeGroup.of (p, q)) =
      edgeHom u (pathWord (R p))⁻¹ * (edgeHom u (pathWord (R q))⁻¹)⁻¹ := fun p q hpq => by
    rw [hbR, hbR, hb p q hpq]
    group
  have h0 : edgeHom u (pathWord (R x₀)) = 1 := by
    rw [edgeHom_pathWord hb (hR x₀), mul_inv_cancel]
  refine ⟨hedge, h0, fun γ x => ?_⟩
  set β : Γ × V → SL(2, ℂ) := fun y => edgeHom u (pathWord (R y))⁻¹
  have hconst : ∀ p q, Meets g h c r ![p, q] →
      (β (γ * p.1, p.2))⁻¹ * twist γ.1 (β p) = (β (γ * q.1, q.2))⁻¹ * twist γ.1 (β q) := by
    intro p q hpq
    have hpq' : Meets g h c r ![((γ * p.1, p.2) : Γ × V), (γ * q.1, q.2)] := by
      convert (meets_translate_iff γ ![p, q]).2 hpq using 1
      funext j
      fin_cases j <;> rfl
    have h1 : edgeHom u (FreeGroup.of ((γ * p.1, p.2), (γ * q.1, q.2))) =
        twist γ.1 (edgeHom u (FreeGroup.of (p, q))) := by
      rw [← edgeHom_translateWord hu, translateWord, FreeGroup.map.of]
    rw [hedge _ _ hpq', hedge p q hpq, map_mul, map_inv] at h1
    have h2 : β (γ * p.1, p.2) * (β (γ * q.1, q.2))⁻¹ =
        twist γ.1 (β p) * (twist γ.1 (β q))⁻¹ := by simpa only [β, map_inv] using h1
    exact inv_mul_eq_iff_eq_mul.2 (by rw [← mul_assoc, h2, inv_mul_cancel_right])
  show edgeHom u _ = (β (γ * x.1, x.2))⁻¹ * twist γ.1 (β x)
  rw [← eq_of_isMeetingPath hconst (hR x)]
  simp [β, h0]

/-- The matrices of the elements, composed with them, multiply as the elements do. -/
theorem IsSmall.toIsometryEquiv_mul (hu : IsSmall u)
    (hflat : ∀ s, Meets g h c r s → edgeHom u (triangleWord s) = 1)
    (hR : ∀ y, IsMeetingPath g h c r x₀ y (R y))
    (hprim : ∀ a : Γ × V → Γ × V → SL(2, ℂ),
      (∀ x y z, Meets g h c r ![x, y, z] → a x y * a y z = a x z) →
        ∃ b : Γ × V → SL(2, ℂ), ∀ x y, Meets g h c r ![x, y] → a x y = b x * (b y)⁻¹)
    (γ δ : Γ) :
    toIsometryEquiv (edgeHom u (pathWord (R ((γ * δ) * x₀.1, x₀.2)))) * (γ * δ).1 =
      toIsometryEquiv (edgeHom u (pathWord (R (γ * x₀.1, x₀.2)))) * γ.1 *
        (toIsometryEquiv (edgeHom u (pathWord (R (δ * x₀.1, x₀.2)))) * δ.1) := by
  obtain ⟨-, -, hK⟩ := hu.primitive hflat hR hprim
  have hmul : edgeHom u (pathWord (R ((γ * δ) * x₀.1, x₀.2))) =
      edgeHom u (pathWord (R (γ * x₀.1, x₀.2))) *
        twist γ.1 (edgeHom u (pathWord (R (δ * x₀.1, x₀.2)))) := by
    rw [hK γ (δ * x₀.1, x₀.2), map_inv (edgeHom u), map_inv (edgeHom u), inv_inv,
      map_inv (twist γ.1), inv_mul_cancel_right, mul_assoc γ δ]
  rw [hmul, map_mul, toIsometryEquiv_twist, Subgroup.coe_mul]
  group

end CoreCover

end Canon

end
