import Canon.LinearAlgebra.Basis.Flag
import Mathlib.Algebra.Field.Rat

namespace Module.Basis.Sanity

open Submodule

/-- The standard basis `e₀, e₁` of `ℚ²` is adapted to the flag `ℚ² ⊃ ℚ e₀ ⊃ 0`.

See more: Clay Math. Proc. 4 (Milne, *Introduction to Shimura Varieties*), Aside 2.3, p. 281.
Catalogue: nt-def-basis-adapted-to-a-flag. -/
theorem isAdaptedTo_line_zero :
    (Pi.basisFun ℚ (Fin 2)).IsAdaptedTo ![ℚ ∙ (![1, 0] : Fin 2 → ℚ)] := by
  intro i
  fin_cases i
  refine ⟨(0 : Fin 2).succ, ?_⟩
  have he : (Pi.single 0 1 : Fin 2 → ℚ) = ![1, 0] := by
    ext j
    fin_cases j <;> simp
  rw [flag_succ, Pi.basisFun_apply]
  simp [he]

/-- The standard basis `e₀, e₁` of `ℚ²` is not adapted to the flag `ℚ² ⊃ ℚ e₁ ⊃ 0`: the line
`ℚ e₁` is spanned by a basis vector, but not by an initial segment of the basis.

See more: Clay Math. Proc. 4 (Milne, *Introduction to Shimura Varieties*), Aside 2.3, p. 281.
Catalogue: nt-def-basis-adapted-to-a-flag. -/
theorem not_isAdaptedTo_line_one :
    ¬ (Pi.basisFun ℚ (Fin 2)).IsAdaptedTo ![ℚ ∙ (![0, 1] : Fin 2 → ℚ)] := by
  intro h
  obtain ⟨k, hk⟩ := h 0
  simp only [Fin.isValue, Matrix.cons_val_fin_one] at hk
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : (![0, 1] : Fin 2 → ℚ) ∈ ℚ ∙ (![0, 1] : Fin 2 → ℚ) := mem_span_singleton_self _
    rw [← hk, flag_zero, mem_bot] at h1
    simpa using congrFun h1 1
  · have h0 : (Pi.basisFun ℚ (Fin 2)) 0 ∈ (Pi.basisFun ℚ (Fin 2)).flag k :=
      self_mem_flag _ (Fin.pos_iff_ne_zero.2 hk0)
    rw [hk, mem_span_singleton] at h0
    obtain ⟨a, ha⟩ := h0
    simpa [Pi.basisFun_apply] using congrFun ha 0

/-- A family of subspaces to which some basis is adapted is a chain.

See more: Clay Math. Proc. 4 (Milne, *Introduction to Shimura Varieties*), Aside 2.3, p. 281.
See more: Milne, *Introduction to Shimura Varieties*, Aside 2.3 (part), p. 24.
Catalogue: nt-def-basis-adapted-to-a-flag. -/
theorem isChain_range_of_isAdaptedTo {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {n : ℕ} {κ : Type*} (b : Basis (Fin n) K V) (F : κ → Submodule K V)
    (h : b.IsAdaptedTo F) : IsChain (· ≤ ·) (Set.range F) :=
  b.isChain_range_flag.mono (Set.range_subset_iff.2 h)

/-- Degenerate case: every basis is adapted to the trivial flag `⊥, ⊤`, since `⊥ = b.flag 0`
and `⊤ = b.flag (Fin.last n)`.

See more: Clay Math. Proc. 4 (Milne, *Introduction to Shimura Varieties*), Aside 2.3, p. 281.
Catalogue: nt-def-basis-adapted-to-a-flag. -/
theorem isAdaptedTo_bot_top {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {n : ℕ}
    (b : Basis (Fin n) R M) : b.IsAdaptedTo ![(⊥ : Submodule R M), ⊤] := by
  intro i
  fin_cases i
  · exact ⟨0, b.flag_zero⟩
  · exact ⟨Fin.last n, b.flag_last⟩

/-- `2 e₀` is not primordial in `ℚ²` relative to the standard basis: its support `{0}` is
minimal, but no coefficient is `1`.

Original citation: Milne, Class Field Theory, §Primordial.
See more: Wikipedia, Primordial element (algebra).
Catalogue: nt-def-primordial-element. -/
theorem not_isPrimordial_two_smul :
    ¬ (Pi.basisFun ℚ (Fin 2)).IsPrimordial ⊤ (![2, 0] : Fin 2 → ℚ) := by
  rintro ⟨-, -, -, i, hi⟩
  rw [Pi.basisFun_repr] at hi
  fin_cases i <;> norm_num at hi

/-- `e₀ + e₁` is not primordial in `ℚ²` relative to the standard basis: `e₀` is a nonzero
element whose support `{0}` is strictly smaller than `{0, 1}`.

Original citation: Milne, Class Field Theory, §Primordial.
See more: Wikipedia, Primordial element (algebra).
Catalogue: nt-def-primordial-element. -/
theorem not_isPrimordial_add :
    ¬ (Pi.basisFun ℚ (Fin 2)).IsPrimordial ⊤ (![1, 1] : Fin 2 → ℚ) := by
  rintro ⟨-, -, hmin, -⟩
  have hle : ((Pi.basisFun ℚ (Fin 2)).repr ![1, 0]).support ≤
      ((Pi.basisFun ℚ (Fin 2)).repr ![1, 1]).support := by
    intro i
    fin_cases i <;> simp [Finsupp.mem_support_iff]
  have h1 := hmin.2 ⟨![1, 0], mem_top, fun h => by simpa using congrFun h 0, rfl⟩ hle
    (show (1 : Fin 2) ∈ ((Pi.basisFun ℚ (Fin 2)).repr ![1, 1]).support by
      simp [Finsupp.mem_support_iff])
  simp [Finsupp.mem_support_iff] at h1

/-- In `W = span {e₀, e₁ + e₂} ⊆ ℚ³`, the element `e₁ + e₂` is primordial relative to the
standard basis, although `e₀ ∈ W` has a support of smaller cardinality: the only nonzero elements
of `W` supported in `{1, 2}` are the `c (e₁ + e₂)`, `c ≠ 0`.

Original citation: Milne, Class Field Theory, §Primordial.
See more: Wikipedia, Primordial element (algebra).
Catalogue: nt-def-primordial-element. -/
theorem isPrimordial_of_not_min_card :
    (Pi.basisFun ℚ (Fin 3)).IsPrimordial
      (span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 1]}) ![0, 1, 1] := by
  have hne : (![0, 1, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by simpa using congrFun h 1
  have hmem : (![0, 1, 1] : Fin 3 → ℚ) ∈ span ℚ {(![1, 0, 0] : Fin 3 → ℚ), ![0, 1, 1]} :=
    subset_span (by simp)
  refine ⟨hmem, hne, ⟨⟨_, hmem, hne, rfl⟩, ?_⟩, ⟨1, by simp⟩⟩
  rintro s ⟨w, hw, hw0, rfl⟩ hle
  obtain ⟨a, c, rfl⟩ := mem_span_pair.1 hw
  have ha : a = 0 := by
    by_contra ha
    have h0 := hle (show (0 : Fin 3) ∈ ((Pi.basisFun ℚ (Fin 3)).repr
        (a • ![1, 0, 0] + c • ![0, 1, 1])).support by simp [Finsupp.mem_support_iff, ha])
    simp [Finsupp.mem_support_iff] at h0
  subst ha
  have hc : c ≠ 0 := by
    rintro rfl
    exact hw0 (by simp)
  intro i hi
  fin_cases i <;> simp_all [Finsupp.mem_support_iff]

/-- Degenerate case: the zero subspace has no primordial element, since a primordial element is
a nonzero element of the subspace.

Original citation: Milne, Class Field Theory, §Primordial.
See more: Wikipedia, Primordial element (algebra).
Catalogue: nt-def-primordial-element. -/
theorem not_isPrimordial_bot {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (b : Basis ι K V) (w : V) : ¬ b.IsPrimordial ⊥ w := by
  rintro ⟨hw, hw0, -, -⟩
  exact hw0 ((mem_bot K).1 hw)

end Module.Basis.Sanity
