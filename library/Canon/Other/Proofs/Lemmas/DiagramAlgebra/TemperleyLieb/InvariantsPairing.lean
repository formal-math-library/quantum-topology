import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PairingLoops
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsMatchings
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Matchings of a row as pairings

A planar matching of a row of points is an involution of the points without fixed point. The
loops of a matching stacked with the reflection of another are those closed up by the two
involutions, and the loop value is transcendental with its parameter.
-/

noncomputable section

open Function Relation Sum

namespace Canon

namespace PlanarMatching

variable {n : ℕ}

/-- The other end of an arc in a row, as a point of the row. -/
theorem exists_partner_eq_inr (D : PlanarMatching 0 n) (x : Fin n) :
    ∃ y, D.partner (inr x) = inr y := by
  rcases h : D.partner (inr x) with i | y
  exacts [i.elim0, ⟨y, rfl⟩]

/-- The involution of the points of a row given by a matching. -/
def rowMap (D : PlanarMatching 0 n) (x : Fin n) : Fin n :=
  (exists_partner_eq_inr D x).choose

/-- The defining property of the involution of a row. -/
theorem partner_inr_eq (D : PlanarMatching 0 n) (x : Fin n) :
    D.partner (inr x) = inr (rowMap D x) :=
  (exists_partner_eq_inr D x).choose_spec

/-- The involution of a row is an involution. -/
theorem rowMap_involutive (D : PlanarMatching 0 n) : Involutive (rowMap D) := fun x =>
  inr_injective (by rw [← partner_inr_eq, ← partner_inr_eq, partner_partner] :
    (inr (rowMap D (rowMap D x)) : Fin 0 ⊕ Fin n) = inr x)

/-- The involution of a row has no fixed point. -/
theorem rowMap_ne (D : PlanarMatching 0 n) (x : Fin n) : rowMap D x ≠ x := fun h =>
  D.partner_ne (inr x) (by rw [partner_inr_eq, h])

/-- A matching of a row is determined by its involution. -/
theorem rowMap_injective : Injective (rowMap : PlanarMatching 0 n → Fin n → Fin n) :=
  fun D D' h => PlanarMatching.ext <| funext fun z => by
    rcases z with z | x
    · exact z.elim0
    · rw [partner_inr_eq, partner_inr_eq, h]

/-- The loops of a matching of a row stacked with the reflection of another. -/
theorem loopCount_reflect_eq_loops (D E : PlanarMatching 0 n) :
    D.loopCount E.reflect = Gluing.loops (rowMap D) (rowMap E) := by
  let r := EqvGen.setoid fun a b => rowMap D a = b ∨ rowMap E a = b
  let f : Fin 0 ⊕ (Fin n ⊕ Fin 0) → Fin n :=
    Sum.elim (fun z => z.elim0) (Sum.elim id fun z => z.elim0)
  have hf : ∀ a, inr (inl (f a)) = a := by
    rintro (z | x | z)
    exacts [z.elim0, rfl, z.elim0]
  have hl : ∀ x, D.lowerStep (k := 0) (inr (inl x)) = inr (inl (rowMap D x)) := fun x => by
    simp [lowerStep, partner_inr_eq]
  have hu : ∀ x, E.reflect.upperStep (n := 0) (inr (inl x)) = inr (inl (rowMap E x)) := fun x => by
    simp [upperStep, reflect_partner, partner_inr_eq]
  have hto : ∀ a b, stackSetoid D E.reflect a b → r (f a) (f b) := fun a b h => by
    induction h with
    | rel a b h =>
      refine .rel _ _ (h.imp (fun h => ?_) fun h => ?_) <;> rw [← hf a] at h
      · rw [hl] at h
        simp [← h, f]
      · rw [hu] at h
        simp [← h, f]
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂
  have hfrom : ∀ x y, r x y → stackSetoid D E.reflect (inr (inl x)) (inr (inl y)) := fun x y h => by
    induction h with
    | rel a b h =>
      refine .rel _ _ (h.imp (fun h => ?_) fun h => ?_)
      · rw [hl, h]
      · rw [hu, h]
    | refl a => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ i₁ i₂ => exact .trans _ _ _ i₁ i₂
  refine Nat.card_congr ((Equiv.subtypeUnivEquiv fun c x => x.elim
    (fun z => z.elim0) fun z => z.elim0).trans
    ⟨Quotient.map f hto, Quotient.map (fun x => inr (inl x)) hfrom, ?_, ?_⟩)
  · intro c
    induction c using Quotient.inductionOn with | h a => ?_
    simp [hf]
  · intro c
    induction c using Quotient.inductionOn with | h a => ?_
    simp [f]

end PlanarMatching

namespace TL

variable {K : Type*} [Field K]

/-- The loop value `-A² - A⁻²` is transcendental when `A` is. -/
theorem injective_aeval_loopValue_of_transcendental {A : Kˣ}
    (hA : Injective (Polynomial.aeval (R := ℤ) (A : K))) :
    Injective (Polynomial.aeval (R := ℤ) (-(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2)) := by
  let φ := LaurentPolynomial.eval₂ (algebraMap ℤ K) A
  have hφ : Injective φ := (injective_iff_map_eq_zero φ).2 fun f hf => by
    obtain ⟨m, f', hf'⟩ := LaurentPolynomial.exists_T_pow f
    have h := congrArg φ hf'
    rw [map_mul, hf, zero_mul, LaurentPolynomial.eval₂_toLaurent, ← Polynomial.aeval_def] at h
    rw [hA (h.trans (map_zero _).symm), map_zero] at hf'
    exact (LaurentPolynomial.isUnit_T (m : ℤ)).mul_left_eq_zero.1 hf'.symm
  refine fun p q h => Gluing.injective_aeval_loopValue (hφ ?_)
  simp only [Polynomial.aeval_def, Polynomial.hom_eval₂, RingHom.ext_int
    (φ.comp (algebraMap ℤ (LaurentPolynomial ℤ))) (algebraMap ℤ K)]
  have e : φ (-(LaurentPolynomial.T 2) - LaurentPolynomial.T (-2)) =
      -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 := by
    simp [φ, map_sub, map_neg, LaurentPolynomial.eval₂_T, zpow_neg, ← inv_pow]
  rw [e]
  exact h

end TL

end Canon
