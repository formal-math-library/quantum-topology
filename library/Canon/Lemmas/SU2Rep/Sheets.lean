import Canon.SU2Rep.RepSpace
import Canon.SU2Rep.TraceCharts
import Canon.Lemmas.SU2Rep.Character
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The classes of representations of `Γ × ℤ` above an irreducible class of `Γ`

A representation of the product of a group `Γ` with an infinite cyclic group that is irreducible
on `Γ` sends the generator of the cyclic factor to `1` or to `-1`.  So exactly two classes of
`Γ × ℤ` restrict to a given irreducible class of `Γ`, and a sum over the classes that restrict
to it has two terms.  The trace functions take on the two classes the values that differ by the
sign of the cyclic factor.
-/

open Matrix

namespace SU2Rep

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- A class of `Γ` restricts along `f` to the class of `σ` exactly when it is the class of a
representation whose composite with `f` is `σ`. -/
theorem RepSpace.isRestriction_mk_right_iff (f : Γ' →* Γ) (y : RepSpace Γ)
    (σ : Γ' →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.IsRestriction f y (RepSpace.mk σ) ↔
      ∃ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, RepSpace.mk ρ = y ∧ ρ.comp f = σ := by
  constructor
  · rintro ⟨ρ, rfl, h⟩
    obtain ⟨g, hg⟩ := Quotient.exact h
    refine ⟨conj g ρ, Quotient.sound ((conjSetoid Γ).symm ⟨g, rfl⟩), ?_⟩
    rw [← hg]
    rfl
  · rintro ⟨ρ, rfl, rfl⟩
    exact ⟨ρ, rfl, rfl⟩

/-- No class of `Γ` restricts along the trivial homomorphism to an irreducible class: the
restriction is the class of the trivial representation. -/
theorem RepSpace.not_isRestriction_one_of_mem_irreducibleLocus (y : RepSpace Γ)
    (x : RepSpace Γ') (hx : x ∈ irreducibleLocus Γ') :
    ¬ RepSpace.IsRestriction (1 : Γ' →* Γ) y x := by
  rintro ⟨ρ, -, rfl⟩
  obtain ⟨σ, hσ, hirr⟩ := hx
  obtain ⟨g, hg⟩ := Quotient.exact hσ
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute σ).1 hirr
  apply hne
  have h1 : ∀ γ : Γ', σ γ = 1 := by
    intro γ
    have h2 : g * σ γ * g⁻¹ = (ρ.comp (1 : Γ' →* Γ)) γ := by
      rw [← hg]
      rfl
    have h3 : g * σ γ * g⁻¹ = 1 := by
      rw [h2]
      simp
    have h4 : σ γ = g⁻¹ * (g * σ γ * g⁻¹) * g := by group
    rw [h4, h3]
    group
  rw [h1 γ, h1 δ]

/-- The sum of a function over the classes of `Γ × ℤ` that restrict to the class of an
irreducible representation `ρ` of `Γ` has two terms: the two extensions of `ρ`, which send the
generator of the cyclic factor to `1` and to `-1`, have different classes, and every class above
is one of them. -/
theorem RepSpace.exists_finsum_isRestriction_inl (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (hρ : IsIrreducible ρ) :
    ∃ ρ₁ ρ₂ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ,
      ρ₁.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ ∧
      ρ₂.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ ∧
      ρ₁ (1, Multiplicative.ofAdd 1) = 1 ∧ (ρ₂ (1, Multiplicative.ofAdd 1)).1 = -1 ∧
      RepSpace.mk ρ₁ ≠ RepSpace.mk ρ₂ ∧
      ∀ F : RepSpace (Γ × Multiplicative ℤ) → ℝ,
        ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
            (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y (RepSpace.mk ρ)),
          F y = F (RepSpace.mk ρ₁) + F (RepSpace.mk ρ₂) := by
  obtain ⟨ρ₁, ρ₂, h1, h2, h3, h4, huniq⟩ := exists_extensions_prod_int ρ
    ((forall_invariant_iff_exists_not_commute ρ).1 hρ)
  have hne : RepSpace.mk ρ₁ ≠ RepSpace.mk ρ₂ := by
    intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    have h5 : g * ρ₁ (1, Multiplicative.ofAdd 1) * g⁻¹ = ρ₂ (1, Multiplicative.ofAdd 1) := by
      rw [← hg]
      rfl
    rw [h3, mul_one, mul_inv_cancel] at h5
    rw [← h5] at h4
    have h6 := congrFun (congrFun h4 0) 0
    have h7 : ((1 : specialUnitaryGroup (Fin 2) ℂ).1 0 0) = 1 := by
      show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
      simp
    rw [h7] at h6
    norm_num at h6
  refine ⟨ρ₁, ρ₂, h1, h2, h3, h4, hne, fun F => ?_⟩
  have hset : {y | RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y
      (RepSpace.mk ρ)} = {RepSpace.mk ρ₁, RepSpace.mk ρ₂} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      RepSpace.isRestriction_mk_right_iff]
    constructor
    · rintro ⟨σ, rfl, hσ⟩
      rcases huniq σ hσ with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
    · rintro (h | h)
      · exact ⟨ρ₁, h.symm, h1⟩
      · exact ⟨ρ₂, h.symm, h2⟩
  have h8 : ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
      (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y (RepSpace.mk ρ)), F y =
      ∑ᶠ y ∈ ({RepSpace.mk ρ₁, RepSpace.mk ρ₂} : Set (RepSpace (Γ × Multiplicative ℤ))), F y := by
    rw [← hset]
    rfl
  rw [h8, finsum_mem_pair hne]

/-- The identity representation of `SU(2)` is irreducible: the diagonal matrix with entries
`i`, `-i` and the matrix with rows `(0, 1)`, `(-1, 0)` do not commute. -/
theorem isIrreducible_id_su2 :
    IsIrreducible (MonoidHom.id (specialUnitaryGroup (Fin 2) ℂ)) := by
  refine (forall_invariant_iff_exists_not_commute _).2
    ⟨su2Mk Complex.I 0 (by simp), su2Mk 0 1 (by simp), ?_⟩
  intro h
  have h1 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 1) h
  simp [su2Mk] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

/-- A representation whose composite with a homomorphism is irreducible is irreducible. -/
theorem isIrreducible_of_comp (f : Γ' →* Γ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (h : IsIrreducible (ρ.comp f)) : IsIrreducible ρ := by
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute _).1 h
  exact (forall_invariant_iff_exists_not_commute ρ).2 ⟨f γ, f δ, hne⟩

/-- The product of `SU(2)` with an infinite cyclic group has two different classes of
irreducible representations: those of the two extensions of the identity representation. -/
theorem exists_ne_mem_irreducibleLocus :
    ∃ x₀ x₁ : RepSpace (specialUnitaryGroup (Fin 2) ℂ × Multiplicative ℤ),
      x₀ ≠ x₁ ∧ x₀ ∈ irreducibleLocus (specialUnitaryGroup (Fin 2) ℂ × Multiplicative ℤ) ∧
        x₁ ∈ irreducibleLocus (specialUnitaryGroup (Fin 2) ℂ × Multiplicative ℤ) := by
  obtain ⟨ρ₁, ρ₂, h1, h2, -, -, hne, -⟩ :=
    RepSpace.exists_finsum_isRestriction_inl _ isIrreducible_id_su2
  refine ⟨RepSpace.mk ρ₁, RepSpace.mk ρ₂, hne, ⟨ρ₁, rfl, ?_⟩, ⟨ρ₂, rfl, ?_⟩⟩
  · exact isIrreducible_of_comp (MonoidHom.inl _ _) ρ₁ (h1 ▸ isIrreducible_id_su2)
  · exact isIrreducible_of_comp (MonoidHom.inl _ _) ρ₂ (h2 ▸ isIrreducible_id_su2)

/-- An irreducible representation of the product of `Γ` with an infinite cyclic group restricts
to an irreducible representation of `Γ`: the cyclic factor is central, so two values that do not
commute have first components whose values do not commute. -/
theorem isIrreducible_comp_inl (ρ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ)
    (h : IsIrreducible ρ) : IsIrreducible (ρ.comp (MonoidHom.inl Γ (Multiplicative ℤ))) := by
  obtain ⟨a, b, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).1 h
  refine (forall_invariant_iff_exists_not_commute _).2 ⟨a.1, b.1, fun hc => hne ?_⟩
  have hc' : ρ (a.1, 1) * ρ (b.1, 1) = ρ (b.1, 1) * ρ (a.1, 1) := hc
  have e1 : a * b = (a.1, 1) * (b.1, 1) * (1, a.2 * b.2) := by
    ext <;> simp
  have e2 : b * a = (b.1, 1) * (a.1, 1) * (1, a.2 * b.2) := by
    ext <;> simp [mul_comm]
  rw [← map_mul, ← map_mul, e1, e2, map_mul, map_mul, map_mul, map_mul, hc']

/-! ### Sums over the two classes above an irreducible class -/

/-- Over an irreducible class of `Γ` there are two classes of `Γ × ℤ`: a constant `c` sums to
`2 c` over the classes above it. -/
theorem RepSpace.finsum_isRestriction_inl_const (c : ℝ) {x : RepSpace Γ}
    (hx : x ∈ irreducibleLocus Γ) :
    ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
      (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x), c = 2 * c := by
  obtain ⟨ρ, rfl, hρ⟩ := hx
  obtain ⟨ρ₁, ρ₂, -, -, -, -, -, hF⟩ := RepSpace.exists_finsum_isRestriction_inl ρ hρ
  rw [hF fun _ => c]
  ring

/-- The trace of an element `(γ, 1)` takes the same value on the two classes above an
irreducible class `x` of `Γ`, the value of the trace of `γ` at `x`: it sums to twice this value
over the classes above `x`. -/
theorem RepSpace.finsum_isRestriction_inl_trace_inl (γ : Γ) {x : RepSpace Γ}
    (hx : x ∈ irreducibleLocus Γ) :
    ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
      (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x),
        RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ) y = 2 * RepSpace.trace γ x := by
  obtain ⟨ρ, rfl, hρ⟩ := hx
  obtain ⟨ρ₁, ρ₂, h1, h2, -, -, -, hF⟩ := RepSpace.exists_finsum_isRestriction_inl ρ hρ
  rw [hF]
  have e1 : RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ) (RepSpace.mk ρ₁) =
      RepSpace.trace γ (RepSpace.mk ρ) := by
    show (Matrix.trace (ρ₁ (γ, 1)).1).re = (Matrix.trace (ρ γ).1).re
    rw [← h1]
    rfl
  have e2 : RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ) (RepSpace.mk ρ₂) =
      RepSpace.trace γ (RepSpace.mk ρ) := by
    show (Matrix.trace (ρ₂ (γ, 1)).1).re = (Matrix.trace (ρ γ).1).re
    rw [← h2]
    rfl
  rw [e1, e2]
  ring

/-- The trace of an element `(γ, t)` that winds once around the cyclic factor takes opposite
values on the two classes above an irreducible class of `Γ`: it sums to zero over the classes
above it. -/
theorem RepSpace.finsum_isRestriction_inl_trace_generator (γ : Γ) {x : RepSpace Γ}
    (hx : x ∈ irreducibleLocus Γ) :
    ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
      (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x),
        RepSpace.trace ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y = 0 := by
  obtain ⟨ρ, rfl, hρ⟩ := hx
  obtain ⟨ρ₁, ρ₂, h1, h2, h3, h4, -, hF⟩ := RepSpace.exists_finsum_isRestriction_inl ρ hρ
  rw [hF]
  have hsplit : ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) =
      (γ, 1) * (1, Multiplicative.ofAdd 1) := by
    simp
  have e1 : RepSpace.trace ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
      (RepSpace.mk ρ₁) = (Matrix.trace (ρ γ).1).re := by
    show (Matrix.trace (ρ₁ (γ, Multiplicative.ofAdd 1)).1).re = _
    rw [hsplit, map_mul, h3, mul_one, ← h1]
    rfl
  have e2 : RepSpace.trace ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
      (RepSpace.mk ρ₂) = -(Matrix.trace (ρ γ).1).re := by
    show (Matrix.trace (ρ₂ (γ, Multiplicative.ofAdd 1)).1).re = _
    rw [hsplit, map_mul, Submonoid.coe_mul, h4, ← h2]
    simp
  rw [e1, e2]
  ring

/-- The two classes above an irreducible class `x` of `Γ` are told apart by the trace of the
generator of the cyclic factor, which is `2` on one and `-2` on the other.  A function that takes
the value `G x` on the class above `x` where this trace is `s`, for `s = 2` or `s = -2`, and that
vanishes on the other one, sums to `G x` over the classes above `x`. -/
theorem RepSpace.finsum_isRestriction_inl_copy (s : ℝ) (hs : s = 2 ∨ s = -2)
    (G : RepSpace Γ → ℝ) (F : RepSpace (Γ × Multiplicative ℤ) → ℝ)
    (hF : ∀ (y : RepSpace (Γ × Multiplicative ℤ)) (x : RepSpace Γ),
      RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x →
        F y = if RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ) y = s
          then G x else 0)
    {x : RepSpace Γ} (hx : x ∈ irreducibleLocus Γ) :
    ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
      (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x), F y = G x := by
  obtain ⟨ρ, rfl, hρ⟩ := hx
  obtain ⟨ρ₁, ρ₂, h1, h2, h3, h4, -, hsum⟩ := RepSpace.exists_finsum_isRestriction_inl ρ hρ
  have t1 : RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
      (RepSpace.mk ρ₁) = 2 := by
    show (Matrix.trace (ρ₁ (1, Multiplicative.ofAdd 1)).1).re = 2
    rw [h3]
    simp
  have t2 : RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
      (RepSpace.mk ρ₂) = -2 := by
    show (Matrix.trace (ρ₂ (1, Multiplicative.ofAdd 1)).1).re = -2
    rw [h4]
    simp
  have f1 := hF (RepSpace.mk ρ₁) (RepSpace.mk ρ) ⟨ρ₁, rfl, by rw [h1]⟩
  have f2 := hF (RepSpace.mk ρ₂) (RepSpace.mk ρ) ⟨ρ₂, rfl, by rw [h2]⟩
  rw [t1] at f1
  rw [t2] at f2
  rw [hsum, f1, f2]
  rcases hs with rfl | rfl
  · norm_num
  · norm_num

/-- Two functions on the representation space that agree on the classes of irreducible
representations have the same integral with respect to a measure for which the classes of
reducible representations have measure zero. -/
theorem integral_congr_of_irreducibleLocus [MeasurableSpace (RepSpace Γ)]
    {ν : MeasureTheory.Measure (RepSpace Γ)} (hν : ν (irreducibleLocus Γ)ᶜ = 0)
    {F G : RepSpace Γ → ℝ} (h : ∀ x ∈ irreducibleLocus Γ, F x = G x) :
    ∫ x, F x ∂ν = ∫ x, G x ∂ν :=
  MeasureTheory.integral_congr_ae
    (MeasureTheory.measure_mono_null (fun x hx hx' => hx (h x hx')) hν)

end SU2Rep
