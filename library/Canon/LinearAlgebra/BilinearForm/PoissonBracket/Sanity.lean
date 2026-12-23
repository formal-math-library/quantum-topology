/-
Tests for Poisson brackets at a point.
-/
import Canon.Geometry.Manifold.Symplectic.PoissonBracketAt
import Canon.LinearAlgebra.BilinearForm.PoissonBracket
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Ring

/-!
# Tests for `LinearMap.BilinForm.IsPoissonBracket`

* On the plane with `dx ∧ dy` the bracket of `x` and `y` is `1` and that of `y` and `x` is `-1`.
* Over a field in finite dimension a symplectic form gives exactly one value; the bracket is
  antisymmetric, vanishes on equal arguments and is linear in the first.
* The zero form and the inner product of the plane have no bracket at all.
* For the form and the differentials at a point of a manifold it is
  `Manifold.IsPoissonBracketAt`.
-/

namespace LinearMap.BilinForm.PoissonBracketSanity

open scoped Manifold ContDiff

/-- The plane has the form `dx ∧ dy`. -/
theorem exists_area : ∃ Ω : LinearMap.BilinForm ℚ (ℚ × ℚ),
    ∀ p q, Ω p q = p.1 * q.2 - p.2 * q.1 :=
  ⟨LinearMap.mk₂ ℚ (fun p q => p.1 * q.2 - p.2 * q.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring), fun _ _ => rfl⟩

/-- The form `dx ∧ dy` is alternating and nondegenerate. -/
theorem area_symplectic (Ω : LinearMap.BilinForm ℚ (ℚ × ℚ))
    (hΩ : ∀ p q, Ω p q = p.1 * q.2 - p.2 * q.1) : Ω.IsAlt ∧ Ω.Nondegenerate := by
  refine ⟨fun p => by rw [hΩ]; ring, ⟨fun p hp => ?_, fun p hp => ?_⟩⟩ <;>
  · have h1 := hp (0, 1)
    have h2 := hp (1, 0)
    simp [hΩ] at h1 h2
    exact Prod.ext h1 h2

/-- For `dx ∧ dy` the bracket `{x, y}` is `1`, and no other value. -/
theorem bracket_coord (Ω : LinearMap.BilinForm ℚ (ℚ × ℚ))
    (hΩ : ∀ p q, Ω p q = p.1 * q.2 - p.2 * q.1) (b : ℚ) :
    IsPoissonBracket Ω (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) b ↔ b = 1 := by
  constructor
  · rintro ⟨-, -, X, hX, rfl⟩
    simpa [hΩ] using hX (0, 1)
  · rintro rfl
    exact ⟨(area_symplectic Ω hΩ).1, (area_symplectic Ω hΩ).2, (1, 0), fun Y => by simp [hΩ], rfl⟩

/-- For `dx ∧ dy` the bracket `{y, x}` is `-1`. -/
theorem bracket_coord_swap (Ω : LinearMap.BilinForm ℚ (ℚ × ℚ))
    (hΩ : ∀ p q, Ω p q = p.1 * q.2 - p.2 * q.1) (b : ℚ) :
    IsPoissonBracket Ω (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ) b ↔ b = -1 := by
  constructor
  · rintro ⟨-, -, X, hX, rfl⟩
    have h : -X.2 = 1 := by simpa [hΩ] using hX (1, 0)
    simp only [LinearMap.snd_apply]
    rw [← h, neg_neg]
  · rintro rfl
    exact ⟨(area_symplectic Ω hΩ).1, (area_symplectic Ω hΩ).2, (0, -1), fun Y => by simp [hΩ],
      rfl⟩

/-- With the zero form there is no bracket, even with a constant function. -/
theorem zero_no_bracket (f h : ℚ × ℚ →ₗ[ℚ] ℚ) (b : ℚ) :
    ¬ IsPoissonBracket (0 : LinearMap.BilinForm ℚ (ℚ × ℚ)) f h b := by
  rintro ⟨-, hn, -⟩
  simpa using hn.1 ((1, 0) : ℚ × ℚ) fun _ => rfl

/-- The inner product of the plane, nondegenerate but symmetric, gives no bracket. -/
theorem symmetric_no_bracket (Ω : LinearMap.BilinForm ℚ (ℚ × ℚ))
    (hΩ : ∀ p q, Ω p q = p.1 * q.1 + p.2 * q.2) (f h : ℚ × ℚ →ₗ[ℚ] ℚ) (b : ℚ) :
    ¬ IsPoissonBracket Ω f h b := by
  rintro ⟨ha, -⟩
  have := ha (1, 0)
  simp [hΩ] at this

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
  {Ω : LinearMap.BilinForm R V} {df dg dh : V →ₗ[R] R} {b b' : R}

/-- There is at most one value. -/
theorem bracket_unique (hb : IsPoissonBracket Ω df dh b) (hb' : IsPoissonBracket Ω df dh b') :
    b = b' := by
  obtain ⟨-, hn, X, hX, rfl⟩ := hb
  obtain ⟨-, -, X', hX', rfl⟩ := hb'
  rw [sub_eq_zero.1 (hn.1 (X - X') fun Y => by simp [hX, hX'])]

/-- Over a field, in finite dimension, a symplectic form gives every pair exactly one value. -/
theorem existsUnique_bracket {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {Ω : LinearMap.BilinForm k W} (ha : Ω.IsAlt) (hn : Ω.Nondegenerate)
    (df dh : W →ₗ[k] k) : ∃! b, IsPoissonBracket Ω df dh b := by
  refine ⟨df ((Ω.toDual hn).symm dh), ⟨ha, hn, _, fun Y => ?_, rfl⟩, fun b hb => ?_⟩
  · exact apply_toDual_symm_apply dh Y
  · exact bracket_unique hb ⟨ha, hn, _, fun Y => apply_toDual_symm_apply dh Y, rfl⟩

/-- The bracket is antisymmetric: if `{f, h}` is `b` and `{h, f}` is `b'` then `b' = -b`. -/
theorem bracket_antisymm (hb : IsPoissonBracket Ω df dh b) (hb' : IsPoissonBracket Ω dh df b') :
    b' = -b := by
  obtain ⟨ha, -, X, hX, rfl⟩ := hb
  obtain ⟨-, -, X', hX', rfl⟩ := hb'
  rw [← hX, ← hX', LinearMap.BilinForm.IsAlt.neg_eq ha]

/-- The bracket of a function with itself is `0`. -/
theorem bracket_self (hb : IsPoissonBracket Ω df df b) : b = 0 := by
  obtain ⟨ha, -, X, hX, rfl⟩ := hb
  rw [← hX, ha]

/-- The bracket is linear in the first differential, so a derivation in the first function. -/
theorem bracket_add_smul (r : R) (hb : IsPoissonBracket Ω df dh b)
    (hb' : IsPoissonBracket Ω dg dh b') : IsPoissonBracket Ω (r • df + dg) dh (r * b + b') := by
  obtain ⟨ha, hn, X, hX, rfl⟩ := hb
  obtain ⟨-, -, X', hX', rfl⟩ := hb'
  have h : X = X' := sub_eq_zero.1 (hn.1 (X - X') fun Y => by simp [hX, hX'])
  exact ⟨ha, hn, X, hX, by simp [h]⟩

/-- At a point of a symplectic manifold it is `Manifold.IsPoissonBracketAt`. -/
theorem bracket_iff_isPoissonBracketAt {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[𝕜] 𝕜)
    (hσ : Manifold.IsSymplecticOver I σ) (f h : M → 𝕜) (x : M) (b : 𝕜)
    (hf : MDifferentiableAt I 𝓘(𝕜, 𝕜) f x) (hh : MDifferentiableAt I 𝓘(𝕜, 𝕜) h x)
    (Ω : LinearMap.BilinForm 𝕜 (TangentSpace I x)) (hΩ : ∀ X Y, Ω X Y = σ x ![X, Y])
    (df dh : TangentSpace I x →ₗ[𝕜] 𝕜) (hdf : ∀ Y, df Y = mfderiv I 𝓘(𝕜, 𝕜) f x Y)
    (hdh : ∀ Y, dh Y = mfderiv I 𝓘(𝕜, 𝕜) h x Y) :
    IsPoissonBracket Ω df dh b ↔ Manifold.IsPoissonBracketAt I σ f h x b := by
  have ha : Ω.IsAlt := fun X => by
    rw [hΩ]
    exact (σ x).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have hl : Ω.SeparatingLeft := fun X hX => hσ.nondegenerate x X fun Y => by rw [← hΩ]; exact hX Y
  have hn : Ω.Nondegenerate :=
    ⟨hl, fun X hX => hl X fun Y => by rw [← LinearMap.BilinForm.IsAlt.neg_eq ha, hX, neg_zero]⟩
  constructor
  · rintro ⟨-, -, X, hX, rfl⟩
    exact ⟨hσ, hf, hh, X, fun Y => by rw [← hΩ, hX, hdh], (hdf X).symm⟩
  · rintro ⟨-, -, -, X, hX, rfl⟩
    exact ⟨ha, hn, X, fun Y => by rw [hΩ, hdh]; exact hX Y, hdf X⟩

end LinearMap.BilinForm.PoissonBracketSanity
