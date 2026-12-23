import Canon.NumberTheory.Automorphic.Adelic.Factorization

open MeasureTheory Matrix.GeneralLinearGroup
open scoped NumberField NumberField.AdeleRing ENNReal

noncomputable section

namespace AutomorphicForm

variable [MeasurableSpace (GL (Fin 2) 𝔸[ℚ])]
  {μ : Measure (Quotient (QuotientGroup.rightRel (gl2RationalCentre ℚ 𝔸[ℚ])))}

/-- For a finite measure `μ` on `G_ℚ Z_𝔸 \ G_𝔸`, the constant function `1` lies in `L²(1)`. -/
theorem one_mem_l2CentralCharacter_one [IsFiniteMeasure μ] :
    (fun _ => (1 : ℂ)) ∈ l2CentralCharacter ℚ 1 μ := by
  refine ⟨measurable_const, fun _ _ _ => rfl, fun a g => ?_, fun _ => 1, memLp_const 1,
    fun g => ?_⟩
  · simp only [MonoidHom.one_comp, MonoidHom.one_apply, Circle.coe_one, mul_one]
  · simp only [norm_one, le_refl]

/-- For a character `η ≠ 1` of the idèle class group of `ℚ`, the constant function `1` does not
lie in `L²(η)`, whatever the measure. -/
theorem one_not_mem_l2CentralCharacter_of_ne_one
    (η : 𝔸[ℚ]ˣ ⧸ (Units.map (algebraMap ℚ 𝔸[ℚ]).toMonoidHom).range →* Circle) (hη : η ≠ 1) :
    (fun _ => (1 : ℂ)) ∉ l2CentralCharacter ℚ η μ := by
  rintro ⟨-, -, h, -⟩
  refine hη (MonoidHom.ext fun x => ?_)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ x
  have h1 := h a 1
  simp only [MonoidHom.coe_comp, Function.comp_apply, mul_one] at h1
  rw [MonoidHom.one_apply, ← Circle.coe_inj, Circle.coe_one]
  exact h1.symm

/-- For a measure `μ` of infinite total mass on `G_ℚ Z_𝔸 \ G_𝔸`, the constant function `1` is not
square-integrable, so it does not lie in `L²(1)`. -/
theorem one_not_mem_l2CentralCharacter_one_of_measure_univ (hμ : μ Set.univ = ∞) :
    (fun _ => (1 : ℂ)) ∉ l2CentralCharacter ℚ 1 μ := by
  rintro ⟨-, -, -, Φ, hΦ, hle⟩
  have h1 : MemLp (fun _ => (1 : ℝ)) 2 μ :=
    hΦ.of_le aestronglyMeasurable_const (Filter.Eventually.of_forall fun q => by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      have := hle g
      simp only [norm_one] at this ⊢
      exact this.trans (Real.le_norm_self _))
  rcases (memLp_const_iff (by norm_num) (by norm_num)).1 h1 with h | h
  · exact one_ne_zero h
  · exact (hμ ▸ h).ne rfl

/-- Every `h ∈ L²(η)` satisfies `h(γ (a 0; 0 a) g) = η(a) h(g)` for `γ ∈ GL₂(ℚ)` and `a ∈ 𝔸^×`:
it is left `G_ℚ`-invariant and transforms under the centre by `η` (not `η⁻¹`). -/
theorem apply_map_mul_scalar_mul_of_mem
    {η : 𝔸[ℚ]ˣ ⧸ (Units.map (algebraMap ℚ 𝔸[ℚ]).toMonoidHom).range →* Circle}
    {h : GL (Fin 2) 𝔸[ℚ] → ℂ} (hh : h ∈ l2CentralCharacter ℚ η μ) (γ : GL (Fin 2) ℚ)
    (a : 𝔸[ℚ]ˣ) (g : GL (Fin 2) 𝔸[ℚ]) :
    h (map (algebraMap ℚ 𝔸[ℚ]) γ * (scalar (Fin 2) a * g)) =
      (η (QuotientGroup.mk' _ a) : ℂ) * h g := by
  obtain ⟨-, hΓ, hZ, -⟩ := hh
  exact (hΓ _ ⟨γ, rfl⟩ _).trans (hZ a g)

end AutomorphicForm

namespace MulAction

/-- `{0, 1}` is a fundamental set for `ℤ` acting on `ℤ` by translation: it meets every orbit,
and only the three translates by `-1, 0, 1` meet it. -/
theorem isFundamentalSet_zero_one :
    IsFundamentalSet (Multiplicative ℤ) ({0, 1} : Set ℤ) := by
  refine ⟨fun x => ⟨Multiplicative.ofAdd (-x), ?_⟩, ?_⟩
  · change -x + x ∈ ({0, 1} : Set ℤ)
    simp only [neg_add_cancel, Set.mem_insert_iff, true_or]
  · refine ((Set.toFinite ({-1, 0, 1} : Set ℤ)).image Multiplicative.ofAdd).subset ?_
    rintro γ ⟨x, hx, hγ⟩
    refine ⟨Multiplicative.toAdd γ, ?_, rfl⟩
    change Multiplicative.toAdd γ + x ∈ ({0, 1} : Set ℤ) at hγ
    generalize Multiplicative.toAdd γ = n at hγ ⊢
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hγ ⊢
    omega

/-- `ℤ` itself is not a fundamental set for `ℤ` acting on `ℤ` by translation: every translate of
`ℤ` meets `ℤ`, and there are infinitely many. -/
theorem not_isFundamentalSet_univ :
    ¬ IsFundamentalSet (Multiplicative ℤ) (Set.univ : Set ℤ) := fun h => by
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact Set.infinite_univ (h.finite_setOf_smul_mem.subset fun γ _ =>
    ⟨0, Set.mem_univ _, Set.mem_univ _⟩)

/-- The empty set is not a fundamental set for `ℤ` acting on `ℤ` by translation: it meets no
orbit. -/
theorem not_isFundamentalSet_empty :
    ¬ IsFundamentalSet (Multiplicative ℤ) (∅ : Set ℤ) := fun h => by
  obtain ⟨γ, hγ⟩ := h.exists_smul_mem 0
  simp only [Set.mem_empty_iff_false] at hγ

/-- For `ℤ` acting diagonally on `ℤ²` by translation (orbits indexed by `b - a`), the single point
`{(0, 0)}` meets one orbit but not all, so it is not a fundamental set, although only one
translate meets it. -/
theorem not_isFundamentalSet_singleton_prod :
    ¬ IsFundamentalSet (Multiplicative ℤ) ({(0, 0)} : Set (ℤ × ℤ)) := fun h => by
  obtain ⟨γ, hγ⟩ := h.exists_smul_mem (0, 1)
  change (Multiplicative.toAdd γ + 0, Multiplicative.toAdd γ + 1) ∈ ({(0, 0)} : Set (ℤ × ℤ))
    at hγ
  simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hγ
  omega

end MulAction

