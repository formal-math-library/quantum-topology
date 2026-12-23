/-
A faithful matrix representation from the frames of a star algebra with a faithful trace.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.TracialStarAlgebra
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Finite-dimensional star algebras with a faithful trace are matrix algebras

A finite-dimensional complex star algebra with a faithful positive trace has an injective, unital,
multiplicative map into a matrix algebra that carries the adjoint to the conjugate transpose: it
is a finite-dimensional C*-algebra.  In such an algebra a minimal projection is the same as a
non-zero projection with no projection strictly below it.
-/

noncomputable section

open Module
open scoped Matrix

namespace PlanarEmbedding

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [FiniteDimensional ℂ A] {τ : A →ₗ[ℂ] ℂ}

namespace IsPosTrace

/-- A projection is minimal exactly when it is not zero and the only projections `q` with
`p * q = q` are zero and itself. -/
theorem isMinimalProj_iff (hτ : IsPosTrace τ) {p : A} :
    IsMinimalProj p ↔ IsStarProjection p ∧ p ≠ 0 ∧
      ∀ q, IsStarProjection q → p * q = q → q = 0 ∨ q = p := by
  constructor
  · refine fun h => ⟨h.1, h.2.1, fun q hq hpq => h.eq_zero_or_eq hq.isIdempotentElem hpq ?_⟩
    have := congrArg star hpq
    rwa [star_mul, hq.isSelfAdjoint.star_eq, h.1.isSelfAdjoint.star_eq] at this
  · rintro ⟨hp, h0, h⟩
    refine ⟨hp, h0, fun x => ?_⟩
    by_contra! hx
    obtain ⟨u, hu, hu0, hne, hpu, -⟩ := hτ.exists_lt hp hx
    exact (h u hu hpu).elim hu0 hne

/-- A finite-dimensional star algebra with a faithful positive trace embeds, as a unital star
algebra, into a matrix algebra. -/
theorem exists_matrix_representation (hτ : IsPosTrace τ) :
    ∃ (m : ℕ) (π : A →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ), Function.Injective π ∧ π 1 = 1 ∧
      (∀ x y, π (x * y) = π x * π y) ∧ ∀ x, π (star x) = (π x)ᴴ := by
  classical
  obtain ⟨s, hs, hinj, hall⟩ := hτ.exists_reps
  choose θ hθ using fun j : s => hτ.exists_frame (P := (1 : A)) (IsStarProjection.one A) (hs j j.2)
  set I := Σ j : s, Fin (finrank ℂ (corner (1 : A) (j : A)))
  let t : I → A := fun a => θ a.1 a.2
  let r : I → A := fun a => (a.1 : A)
  have hr : ∀ a, IsMinimalProj (r a) := fun a => hs _ a.1.2
  have htr : ∀ a, τ (r a) ≠ 0 := fun a => hτ.map_ne_zero (hr a).1 (hr a).2.1
  have hrt : ∀ a, t a * r a = t a := fun a => ((hθ a.1).1 a.2).2
  have hrt' : ∀ a, r a * star (t a) = star (t a) := fun a => by
    have := congrArg star (hrt a)
    rwa [star_mul, (hr a).1.isSelfAdjoint.star_eq] at this
  have hsum : ∑ a, t a * star (t a) = 1 := by
    refine (Fintype.sum_sigma fun a : I => t a * star (t a)).trans ?_
    exact hτ.sum_frame_eq (IsStarProjection.one A) (r := fun j : s => (j : A))
      (fun j => hs j j.2) (fun j j' h => Subtype.ext (hinj j j.2 j' j'.2 h))
      (fun p hp => by obtain ⟨q, hq, h⟩ := hall p hp; exact ⟨⟨q, hq⟩, h⟩) hθ
      (fun j => Fintype.card_fin _)
  let f : I → I → A →ₗ[ℂ] ℂ := fun a b =>
    (τ (r a))⁻¹ • (τ ∘ₗ LinearMap.mulLeft ℂ (star (t a)) ∘ₗ LinearMap.mulRight ℂ (t b))
  have hf : ∀ a b x, f a b x = (τ (r a))⁻¹ * τ (star (t a) * x * t b) := fun a b x => by
    simp [f, mul_assoc]
  have key : ∀ a b x, star (t a) * x * t b = f a b x • r a := by
    intro a b x
    rw [hf]
    have hl : r a * (star (t a) * x * t b) = star (t a) * x * t b := by
      rw [← mul_assoc, ← mul_assoc, hrt']
    have hr' : star (t a) * x * t b * r b = star (t a) * x * t b := by rw [mul_assoc, hrt]
    by_cases hab : a.1 = b.1
    · obtain ⟨c, hc⟩ := (hr a).exists_smul hl (by
        rw [show r a = r b from congrArg Subtype.val hab, hr'])
      rw [hc, map_smul, smul_eq_mul, mul_comm c, ← mul_assoc, inv_mul_cancel₀ (htr a), one_mul]
    · have h0 := hτ.mul_mul_eq_zero_of_not_projEquiv (hr a) (hr b)
        (fun h => hab (Subtype.ext (hinj _ a.1.2 _ b.1.2 h))) (star (t a) * x * t b)
      rw [hl, hr'] at h0
      simp [h0]
  have hstar : ∀ a b x, f a b (star x) = star (f b a x) := by
    intro a b x
    have h1 := key a b (star x)
    have h2 := congrArg star (key b a x)
    rw [star_mul, star_mul, star_star, star_smul, (hr b).1.isSelfAdjoint.star_eq, ← mul_assoc,
      h1] at h2
    by_cases hab : a.1 = b.1
    · rw [show r b = r a from congrArg Subtype.val hab.symm] at h2
      exact smul_left_injective ℂ (hr a).2.1 h2
    · have h3 : r b * r a ≠ r a := fun he => by
        have h0 := hτ.mul_mul_eq_zero_of_not_projEquiv (hr b) (hr a)
          (fun h => hab (Subtype.ext (hinj _ b.1.2 _ a.1.2 h)).symm) 1
        rw [mul_one, he] at h0
        exact (hr a).2.1 h0
      have h0 : f a b (star x) • r a = (0 : A) := by
        have := hτ.mul_mul_eq_zero_of_not_projEquiv (hr a) (hr b)
          (fun h => hab (Subtype.ext (hinj _ a.1.2 _ b.1.2 h))) (star (t a) * star x * t b)
        rwa [← mul_assoc, ← mul_assoc, hrt', mul_assoc, hrt, h1] at this
      rw [(smul_eq_zero.1 h0).resolve_right (hr a).2.1]
      rw [h0, eq_comm, smul_eq_zero] at h2
      rw [h2.resolve_right (hr b).2.1]
  let e := Fintype.equivFin I
  let π₀ : A →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun x => Matrix.of fun a b => f a b x
      map_add' := fun x y => by ext a b; simp
      map_smul' := fun c x => by ext a b; simp }
  have hone : π₀ 1 = 1 := by
    ext a b
    refine smul_left_injective ℂ (hr a).2.1 ?_
    show f a b 1 • r a = (1 : Matrix I I ℂ) a b • r a
    rw [← key, mul_one]
    rcases eq_or_ne a b with rfl | hne
    · simp [t, r, (hθ a.1).2]
    · rw [Matrix.one_apply_ne hne, zero_smul]
      obtain ⟨j, i⟩ := a
      obtain ⟨j', i'⟩ := b
      by_cases hj : j = j'
      · subst hj
        simp only [t, (hθ j).2]
        rw [if_neg fun h => hne (by rw [h])]
      · have h0 := hτ.mul_mul_eq_zero_of_not_projEquiv (hs j j.2) (hs j' j'.2)
          (fun h => hj (Subtype.ext (hinj _ j.2 _ j'.2 h))) (star (θ j i) * θ j' i')
        have e₁ := hrt' ⟨j, i⟩
        have e₂ := hrt ⟨j', i'⟩
        simp only [t, r] at e₁ e₂ ⊢
        rwa [← mul_assoc, e₁, mul_assoc, e₂] at h0
  have hmul : ∀ x y, π₀ (x * y) = π₀ x * π₀ y := by
    intro x y
    ext a b
    refine smul_left_injective ℂ (hr a).2.1 ?_
    show f a b (x * y) • r a = (∑ c, f a c x * f c b y) • r a
    rw [← key, Finset.sum_smul]
    calc star (t a) * (x * y) * t b
        = star (t a) * x * (∑ c, t c * star (t c)) * (y * t b) := by
          rw [hsum, mul_one]; simp only [mul_assoc]
      _ = ∑ c, (f a c x * f c b y) • r a := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          calc star (t a) * x * (t c * star (t c)) * (y * t b)
              = star (t a) * x * t c * (star (t c) * y * t b) := by simp only [mul_assoc]
            _ = f c b y • (star (t a) * x * t c * r c) := by rw [key c b y, mul_smul_comm]
            _ = (f a c x * f c b y) • r a := by
                rw [show star (t a) * x * t c * r c = star (t a) * x * t c by
                  rw [mul_assoc, hrt], key a c x, smul_smul, mul_comm]
  have hinjπ : Function.Injective π₀ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h : ∀ a b, star (t a) * x * t b = 0 := fun a b => by
      rw [key, show f a b x = 0 from congrFun (congrFun hx a) b, zero_smul]
    calc x = (∑ a, t a * star (t a)) * x * ∑ b, t b * star (t b) := by
          rw [hsum, one_mul, mul_one]
      _ = ∑ a, ∑ b, t a * (star (t a) * x * t b) * star (t b) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [h]
  refine ⟨Fintype.card I, (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap ∘ₗ π₀,
    (Matrix.reindexLinearEquiv ℂ ℂ e e).injective.comp hinjπ, ?_, fun x y => ?_, fun x => ?_⟩
  · simp [hone]
  · simp [hmul, Matrix.submatrix_mul_equiv]
  · ext i j
    simp [π₀, hstar]

end IsPosTrace

end PlanarEmbedding

end
