/-
Existence and uniqueness of the Liouville measure on the representation space of a surface group.
-/
import Canon.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.SU2Rep.Liouville
import Canon.Lemmas.SU2Rep.GenusTwoVolume

/-!
# The Liouville measure exists and is unique

On the representation space of a group `Γ` with standard generators of genus `g` there is exactly
one measure `μ` with `SU2Rep.IsLiouvilleMeasure g μ`, and `SU2Rep.liouvilleMeasure g Γ` is this
measure.

* `SU2Rep.isLiouvilleMeasure_iff`: the condition in terms of the density of families.
* `SU2Rep.IsStandardGenerators.exists_isLiouvilleMeasure`: existence.
* `SU2Rep.IsLiouvilleMeasure.eq`: uniqueness.
* `SU2Rep.IsStandardGenerators.isLiouvilleMeasure_liouvilleMeasure`,
  `SU2Rep.isLiouvilleMeasure_iff_eq`: the Liouville measure is the measure with this property.
* `SU2Rep.IsStandardGenerators.liouvilleMeasure_family`: its value on the classes of a family.
* `SU2Rep.liouvilleMeasure_eq_zero`: it is zero for a group without standard generators.
* `SU2Rep.IsStandardGenerators.isSymplecticVolume_iff_eq_comap`: the measures on the irreducible
  locus with `SU2Rep.IsSymplecticVolume` are exactly `(4π²)^(3g-3)` times the restriction of the
  Liouville measure.
* `SU2Rep.liouvilleMeasure_genusTwoChart`, `SU2Rep.liouvilleMeasure_genusTwo_univ_pos`: in genus
  two the classes of the explicit family over a set `W` of parameters have the measure
  `16 / (4π²)³` times the volume of `W`, and the total mass is positive.
-/

open Matrix MeasureTheory
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-- The Liouville density is the symplectic density times `(4π²)^(-(3g-3))`. -/
theorem liouvilleDensity_eq_mul {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (τ : Fin (6 * g - 6) → cocycles ρ) :
    liouvilleDensity hab ρ τ =
      ((4 * Real.pi ^ 2) ^ (3 * g - 3))⁻¹ * symplecticDensity hab ρ τ := by
  unfold liouvilleDensity
  rw [div_eq_inv_mul]

section Measure

variable [MeasurableSpace (RepSpace Γ)]

/-- The condition of a Liouville measure in terms of the density of the families: the group has
standard generators, the classes of reducible representations have measure zero, and for all
standard generators the measure has the density `(4π²)^(-(3g-3))` times the symplectic density in
every smooth parametrisation of classes of irreducible representations by `6g - 6` parameters. -/
theorem isLiouvilleMeasure_iff (μ : Measure (RepSpace Γ)) :
    IsLiouvilleMeasure g μ ↔
      (∃ a b : Fin g → Γ, IsStandardGenerators a b) ∧ μ (irreducibleLocus Γ)ᶜ = 0 ∧
        ∀ a b : Fin g → Γ, IsStandardGenerators a b →
          HasFamilyDensity ((4 * Real.pi ^ 2) ^ (3 * g - 3))⁻¹ a b (6 * g - 6) μ := by
  unfold IsLiouvilleMeasure
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun hab => ?_
  rw [hasFamilyDensity_iff_symplecticDensity hab]
  simp only [liouvilleDensity_eq_mul]

/-- For given standard generators, a measure is a Liouville measure exactly when the classes of
reducible representations have measure zero and it has the density `(4π²)^(-(3g-3))` times the
symplectic density formed with these generators. -/
theorem IsStandardGenerators.isLiouvilleMeasure_iff {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (μ : Measure (RepSpace Γ)) :
    IsLiouvilleMeasure g μ ↔ μ (irreducibleLocus Γ)ᶜ = 0 ∧
      HasFamilyDensity ((4 * Real.pi ^ 2) ^ (3 * g - 3))⁻¹ a b (6 * g - 6) μ := by
  rw [SU2Rep.isLiouvilleMeasure_iff]
  constructor
  · rintro ⟨-, h0, h⟩
    exact ⟨h0, h a b hab⟩
  · rintro ⟨h0, h⟩
    exact ⟨⟨a, b, hab⟩, h0, fun a' b' hab' => h.of_isStandardGenerators hab hab'⟩

variable [BorelSpace (RepSpace Γ)]

/-- **Existence** of the Liouville measure on the representation space of a group with standard
generators. -/
theorem IsStandardGenerators.exists_isLiouvilleMeasure {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) : ∃ μ : Measure (RepSpace Γ), IsLiouvilleMeasure g μ := by
  obtain ⟨μ, h0, h⟩ := hab.exists_hasFamilyDensity ((4 * Real.pi ^ 2) ^ (3 * g - 3))⁻¹
  exact ⟨μ, (hab.isLiouvilleMeasure_iff μ).2 ⟨h0, h⟩⟩

/-- **Uniqueness** of the Liouville measure. -/
theorem IsLiouvilleMeasure.eq {μ₁ μ₂ : Measure (RepSpace Γ)} (h₁ : IsLiouvilleMeasure g μ₁)
    (h₂ : IsLiouvilleMeasure g μ₂) : μ₁ = μ₂ := by
  obtain ⟨a, b, hab⟩ := h₁.1
  have e₁ := (hab.isLiouvilleMeasure_iff μ₁).1 h₁
  have e₂ := (hab.isLiouvilleMeasure_iff μ₂).1 h₂
  exact hab.eq_of_hasFamilyDensity e₁.1 e₁.2 e₂.1 e₂.2

/-- The Liouville measure of a group with standard generators is a Liouville measure. -/
theorem IsStandardGenerators.isLiouvilleMeasure_liouvilleMeasure {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) : IsLiouvilleMeasure g (liouvilleMeasure g Γ) :=
  ((Classical.choose_spec (exists_liouvilleMeasure g Γ)).1 ⟨a, b, hab⟩).1

/-- A Liouville measure is the Liouville measure. -/
theorem IsLiouvilleMeasure.eq_liouvilleMeasure {μ : Measure (RepSpace Γ)}
    (h : IsLiouvilleMeasure g μ) : μ = liouvilleMeasure g Γ := by
  obtain ⟨a, b, hab⟩ := h.1
  exact h.eq hab.isLiouvilleMeasure_liouvilleMeasure

/-- On a group with standard generators, the Liouville measure is the only measure with the
property `IsLiouvilleMeasure`. -/
theorem IsStandardGenerators.isLiouvilleMeasure_iff_eq {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (μ : Measure (RepSpace Γ)) :
    IsLiouvilleMeasure g μ ↔ μ = liouvilleMeasure g Γ :=
  ⟨fun h => h.eq_liouvilleMeasure, fun h => h ▸ hab.isLiouvilleMeasure_liouvilleMeasure⟩

/-- The Liouville measure of a group without standard generators of genus `g` is zero. -/
theorem liouvilleMeasure_eq_zero (h : ∀ a b : Fin g → Γ, ¬ IsStandardGenerators a b) :
    liouvilleMeasure g Γ = 0 :=
  (Classical.choose_spec (exists_liouvilleMeasure g Γ)).2 fun ⟨a, b, hab⟩ => h a b hab

omit [Group Γ] [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] in
/-- The classes of reducible representations have Liouville measure zero. -/
theorem liouvilleMeasure_compl_irreducibleLocus (g : ℕ) (Γ : Type*) [Group Γ]
    [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] :
    liouvilleMeasure g Γ (irreducibleLocus Γ)ᶜ = 0 := by
  by_cases h : ∃ a b : Fin g → Γ, IsStandardGenerators a b
  · obtain ⟨a, b, hab⟩ := h
    exact hab.isLiouvilleMeasure_liouvilleMeasure.2.1
  · rw [liouvilleMeasure_eq_zero fun a b hab => h ⟨a, b, hab⟩]
    rfl

omit [Group Γ] [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] in
/-- Almost every class, for the Liouville measure, is the class of an irreducible
representation. -/
theorem ae_liouvilleMeasure_mem_irreducibleLocus (g : ℕ) (Γ : Type*) [Group Γ]
    [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] :
    ∀ᵐ x ∂liouvilleMeasure g Γ, x ∈ irreducibleLocus Γ :=
  (measure_eq_zero_iff_ae_notMem.1 (liouvilleMeasure_compl_irreducibleLocus g Γ)).mono
    fun _ hx => not_not.1 hx

/-- The Liouville measure of the set of classes parametrised injectively by a smooth family `ρ`
of irreducible representations on an open subset `V` of `ℝ^(6g-6)`, with parameter in a
measurable subset `W` of `V`: the integral over `W` of the density of the family formed with
standard generators `a`, `b`, divided by `(4π²)^(3g-3)`. -/
theorem IsStandardGenerators.liouvilleMeasure_family {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V) (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {W : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    liouvilleMeasure g Γ {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
      ∫⁻ x in W, ENNReal.ofReal (familyDensity a b ρ x / (4 * Real.pi ^ 2) ^ (3 * g - 3)) := by
  have h := ((hab.isLiouvilleMeasure_iff _).1 hab.isLiouvilleMeasure_liouvilleMeasure).2
  rw [h V ρ hV hρ hirr hinj W hWV hW]
  simp only [div_eq_inv_mul]

end Measure

section SymplecticVolume

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

omit [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] in
/-- The set of the classes of a family, as a subset of the irreducible locus, is the preimage of
the set of classes in the representation space. -/
theorem preimage_val_setOf_exists_mk {n : ℕ} (W : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (Subtype.val : irreducibleLocus Γ → RepSpace Γ) ⁻¹' {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
      {c : irreducibleLocus Γ | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} := rfl

omit [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] in
/-- The set of the classes of a family of irreducible representations, as a subset of the
representation space, is the image of the set of these classes in the irreducible locus. -/
theorem image_val_setOf_exists_mk {n : ℕ} {W : Set (EuclideanSpace ℝ (Fin n))}
    {ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hirr : ∀ x ∈ W, IsIrreducible (ρ x)) :
    (Subtype.val : irreducibleLocus Γ → RepSpace Γ) ''
        {c : irreducibleLocus Γ | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} =
      {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} := by
  ext c
  constructor
  · rintro ⟨c', ⟨x, hx, h⟩, rfl⟩
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨RepSpace.mk (ρ x), ρ x, rfl, hirr x hx⟩, ⟨x, hx, rfl⟩, rfl⟩

/-- **The symplectic volume is the Liouville measure up to the normalisation.**  On a group with
standard generators of genus `g`, a Borel measure `ν` on the irreducible locus is a symplectic
volume in the sense of `SU2Rep.IsSymplecticVolume`, the volume of the pairing of Goldman for the
form `B (X, Y) = -Re tr (X Y)` without normalisation, exactly when it is `(4π²)^(3g-3)` times the
restriction of the Liouville measure to the irreducible locus.  In particular a symplectic
volume exists and is unique. -/
theorem IsStandardGenerators.isSymplecticVolume_iff_eq_comap {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (ν : Measure (irreducibleLocus Γ)) :
    IsSymplecticVolume g ν ↔
      ν = ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) •
        (liouvilleMeasure g Γ).comap (Subtype.val : irreducibleLocus Γ → RepSpace Γ) := by
  have hK : (0 : ℝ) < (4 * Real.pi ^ 2) ^ (3 * g - 3) := by positivity
  have hC0 : ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) ≠ 0 := by
    simpa using hK
  have hCtop : ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hU : MeasurableSet (irreducibleLocus Γ) := hab.isOpen_irreducibleLocus.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : irreducibleLocus Γ → RepSpace Γ) :=
    MeasurableEmbedding.subtype_coe hU
  have hL := hab.isLiouvilleMeasure_liouvilleMeasure
  have hmul : ∀ (W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
      (d : EuclideanSpace ℝ (Fin (6 * g - 6)) → ℝ), (∀ x, 0 ≤ d x) →
      ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) *
        ∫⁻ x in W, ENNReal.ofReal (d x / (4 * Real.pi ^ 2) ^ (3 * g - 3)) =
      ∫⁻ x in W, ENNReal.ofReal (d x) := by
    intro W d hd
    rw [← lintegral_const_mul' _ _ hCtop]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_mul hK.le, mul_div_cancel₀ _ hK.ne']
  constructor
  · intro hν
    -- the measure `C⁻¹ • ν`, pushed to the representation space, is a Liouville measure
    have hμ' : IsLiouvilleMeasure g
        (((ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)))⁻¹ • ν).map Subtype.val) := by
      refine ⟨⟨a, b, hab⟩, ?_, ?_⟩
      · rw [Measure.map_apply measurable_subtype_coe hU.compl]
        have : (Subtype.val : irreducibleLocus Γ → RepSpace Γ) ⁻¹' (irreducibleLocus Γ)ᶜ = ∅ := by
          ext c
          simp
        rw [this, measure_empty]
      · intro a' b' hab' V ρ τ hV hρ hirr hinj hτ W hWV hW
        rw [Measure.map_apply measurable_subtype_coe
          (hab'.measurableSet_family hV hρ hirr hinj hWV hW), preimage_val_setOf_exists_mk,
          Measure.smul_apply, hν.2 a' b' hab' V ρ τ hV hρ hirr hinj hτ W hWV hW, smul_eq_mul]
        rw [← hmul W (fun x => symplecticDensity hab' (ρ x) (τ x))
          (fun x => Real.sqrt_nonneg _), ← mul_assoc, ENNReal.inv_mul_cancel hC0 hCtop, one_mul]
        rfl
    rw [← hμ'.eq_liouvilleMeasure, hemb.comap_map, smul_smul,
      ENNReal.mul_inv_cancel hC0 hCtop, one_smul]
  · rintro rfl
    refine ⟨⟨a, b, hab⟩, fun a' b' hab' V ρ τ hV hρ hirr hinj hτ W hWV hW => ?_⟩
    rw [Measure.smul_apply, hemb.comap_apply,
      image_val_setOf_exists_mk fun x hx => hirr x (hWV hx),
      hL.2.2 a' b' hab' V ρ τ hV hρ hirr hinj hτ W hWV hW, smul_eq_mul]
    exact hmul W (fun x => symplecticDensity hab' (ρ x) (τ x)) fun x => Real.sqrt_nonneg _

end SymplecticVolume

section GenusTwo

variable [MeasurableSpace (RepSpace GenusTwoGroup)] [BorelSpace (RepSpace GenusTwoGroup)]

/-- The Liouville measure of the genus two surface group gives the set of classes of the
representations of the explicit family with parameter in a measurable subset `W` of its domain
the measure `16 / (4π²)³` times the volume of `W`. -/
theorem liouvilleMeasure_genusTwoChart {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hW : W ⊆ genusTwoChartDomain) (hm : MeasurableSet W) :
    liouvilleMeasure 2 GenusTwoGroup {c | ∃ x ∈ W, c = RepSpace.mk (genusTwoChart x)} =
      ENNReal.ofReal (16 / (4 * Real.pi ^ 2) ^ 3) * volume W := by
  have h := ((isStandardGenerators_genusTwo.isLiouvilleMeasure_iff _).1
    isStandardGenerators_genusTwo.isLiouvilleMeasure_liouvilleMeasure).2
  rw [h.measure_genusTwoChart isStandardGenerators_genusTwo hW hm, div_eq_inv_mul]

/-- The total mass of the Liouville measure of the genus two surface group is positive. -/
theorem liouvilleMeasure_genusTwo_univ_pos : 0 < liouvilleMeasure 2 GenusTwoGroup Set.univ := by
  obtain ⟨x, r, -, hsub, hpos, -⟩ := exists_ball_subset_genusTwoChartDomain
  refine lt_of_lt_of_le ?_ (measure_mono (Set.subset_univ
    {c | ∃ y ∈ Metric.ball x r, c = RepSpace.mk (genusTwoChart y)}))
  rw [liouvilleMeasure_genusTwoChart hsub Metric.isOpen_ball.measurableSet]
  exact ENNReal.mul_pos (by simp; positivity) hpos.ne'

end GenusTwo

end SU2Rep
