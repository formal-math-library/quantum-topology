/-
The volume measure on the representation space of a surface group times `ℤ`: the central lifts
and the measure of the two sheets.
-/
import Canon.SU2Rep.CircleVolume
import Canon.SU2Rep.SheetIntegral
import Canon.Lemmas.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.SU2Rep.Sheets
import Canon.Lemmas.SU2Rep.RepSpaceTopology

/-!
# The central lifts and the volume measure on the representation space of `Γ × ℤ`

The central lift `ι_ε` from the representation space of `Γ` to that of `Γ × ℤ` is a closed
embedding; its image is the sheet on which the trace of the generator of `ℤ` is `2 ε`; the
classes of `Γ × ℤ` above an irreducible class `x` of `Γ` are `ι₁ x` and `ι₋₁ x`.  The volume
measure `ν = (ι₁)_* μ + (ι₋₁)_* μ` gives the image of a set `A` under a central lift the
Liouville measure of `A`, has total mass twice that of the Liouville measure, and the integral
of a function for `ν` is its sheet integral along the inclusion of `Γ`.
-/

open Matrix MeasureTheory

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-! ### The central extensions of a representation -/

/-- The matrix of `ε · 1`. -/
theorem coe_centralSign (ε : ℤˣ) :
    (centralSign ε).1 = ((ε : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- For the sign `1` the element `ε · 1` is the identity. -/
theorem centralSign_one : centralSign 1 = 1 :=
  Subtype.ext (by rw [coe_centralSign]; simp)

/-- The central extension on a pair `(γ, tⁿ)`. -/
theorem centralExtension_apply (ε : ℤˣ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ)
    (n : Multiplicative ℤ) :
    centralExtension ε ρ (γ, n) = ρ γ * centralSign ε ^ Multiplicative.toAdd n := by
  simp [centralExtension, MonoidHom.noncommCoprod_apply, zpowersHom_apply]

/-- The central extension of `ρ` is `ρ` on `Γ`. -/
theorem centralExtension_comp_inl (ε : ℤˣ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    (centralExtension ε ρ).comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ :=
  MonoidHom.noncommCoprod_comp_inl _ _ _

/-- The central extension sends the generator of `ℤ` to `ε · 1`. -/
theorem centralExtension_generator (ε : ℤˣ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    centralExtension ε ρ (1, Multiplicative.ofAdd 1) = centralSign ε := by
  rw [centralExtension_apply]
  simp

/-- A representation of `Γ × ℤ` that is `ρ` on `Γ` and sends the generator of `ℤ` to `ε · 1` is
the central extension of `ρ`. -/
theorem eq_centralExtension (ε : ℤˣ) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {σ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ}
    (h : σ.comp (MonoidHom.inl Γ (Multiplicative ℤ)) = ρ)
    (ht : σ (1, Multiplicative.ofAdd 1) = centralSign ε) : σ = centralExtension ε ρ := by
  have hinr : σ.comp (MonoidHom.inr Γ (Multiplicative ℤ)) =
      (centralExtension ε ρ).comp (MonoidHom.inr Γ (Multiplicative ℤ)) := by
    apply MonoidHom.ext_mint
    show σ (1, Multiplicative.ofAdd 1) = centralExtension ε ρ (1, Multiplicative.ofAdd 1)
    rw [ht, centralExtension_generator]
  ext1 ⟨γ, n⟩
  have e : ((γ, n) : Γ × Multiplicative ℤ) = (γ, 1) * (1, n) := by
    ext <;> simp
  have h1 : σ (γ, 1) = centralExtension ε ρ (γ, 1) := by
    have h2 := DFunLike.congr_fun h γ
    have h3 := DFunLike.congr_fun (centralExtension_comp_inl ε ρ) γ
    exact h2.trans h3.symm
  have h4 : σ (1, n) = centralExtension ε ρ (1, n) := DFunLike.congr_fun hinr n
  rw [e, map_mul, map_mul, h1, h4]

/-! ### The central lifts -/

/-- The central lift of the class of `ρ` is the class of the central extension of `ρ`. -/
theorem RepSpace.centralLift_mk (ε : ℤˣ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.centralLift ε (RepSpace.mk ρ) = RepSpace.mk (centralExtension ε ρ) :=
  rfl

/-- The central lift of a class restricts to the class along the inclusion of `Γ`. -/
theorem RepSpace.isRestriction_centralLift (ε : ℤˣ) (x : RepSpace Γ) :
    RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) (RepSpace.centralLift ε x) x := by
  induction x using Quotient.inductionOn with
  | _ ρ => exact ⟨centralExtension ε ρ, rfl, by rw [centralExtension_comp_inl]; rfl⟩

/-- The trace of `(γ, t)` on the central lift of a class is `ε` times the trace of `γ` on the
class. -/
theorem RepSpace.trace_centralLift (ε : ℤˣ) (γ : Γ) (x : RepSpace Γ) :
    RepSpace.trace ((γ, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
      (RepSpace.centralLift ε x) = ((ε : ℤ) : ℝ) * RepSpace.trace γ x := by
  induction x using Quotient.inductionOn with
  | _ ρ =>
    show (Matrix.trace (centralExtension ε ρ (γ, Multiplicative.ofAdd 1)).1).re =
      ((ε : ℤ) : ℝ) * (Matrix.trace (ρ γ).1).re
    rw [centralExtension_apply]
    have e : (ρ γ * centralSign ε ^ Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ))).1 =
        ((ε : ℤ) : ℂ) • (ρ γ).1 := by
      rw [toAdd_ofAdd, zpow_one]
      show (ρ γ).1 * (centralSign ε).1 = _
      rw [coe_centralSign, mul_smul_comm, mul_one]
    rw [e, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero]

/-- The trace of `(γ, 1)` on a central lift of a class is the trace of `γ` on the class. -/
theorem RepSpace.trace_inl_centralLift (ε : ℤˣ) (γ : Γ) (x : RepSpace Γ) :
    RepSpace.trace ((γ, 1) : Γ × Multiplicative ℤ) (RepSpace.centralLift ε x) =
      RepSpace.trace γ x := by
  induction x using Quotient.inductionOn with
  | _ ρ =>
    show (Matrix.trace (centralExtension ε ρ (γ, 1)).1).re = (Matrix.trace (ρ γ).1).re
    rw [centralExtension_apply]
    simp

/-- The trace of the generator of `ℤ` on the central lift with sign `ε` is `2 ε`. -/
theorem RepSpace.trace_generator_centralLift (ε : ℤˣ) (x : RepSpace Γ) :
    RepSpace.trace ((1, Multiplicative.ofAdd 1) : Γ × Multiplicative ℤ)
      (RepSpace.centralLift ε x) = 2 * ((ε : ℤ) : ℝ) := by
  rw [RepSpace.trace_centralLift]
  induction x using Quotient.inductionOn with
  | _ ρ =>
    show ((ε : ℤ) : ℝ) * (Matrix.trace (ρ 1).1).re = _
    rw [map_one]
    show ((ε : ℤ) : ℝ) * (Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℂ)).re = _
    simp [mul_comm]

/-- The two central lifts have no class in common. -/
theorem RepSpace.centralLift_one_ne_centralLift_neg_one (x x' : RepSpace Γ) :
    RepSpace.centralLift 1 x ≠
      (RepSpace.centralLift (-1) x' : RepSpace (Γ × Multiplicative ℤ)) := by
  intro h
  have h1 := RepSpace.trace_generator_centralLift (1 : ℤˣ) x
  have h2 := RepSpace.trace_generator_centralLift (-1 : ℤˣ) x'
  rw [h, h2] at h1
  norm_num at h1

/-- A central lift is injective. -/
theorem RepSpace.centralLift_injective (ε : ℤˣ) :
    Function.Injective (RepSpace.centralLift ε : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) := by
  intro x x' h
  induction x using Quotient.inductionOn with
  | _ ρ =>
    induction x' using Quotient.inductionOn with
    | _ ρ' =>
      obtain ⟨k, hk⟩ := Quotient.exact h
      refine Quotient.sound ⟨k, ?_⟩
      ext1 γ
      have h1 := DFunLike.congr_fun hk (γ, 1)
      have h2 : centralExtension ε ρ (γ, 1) = ρ γ := by
        rw [centralExtension_apply]
        simp
      have h3 : centralExtension ε ρ' (γ, 1) = ρ' γ := by
        rw [centralExtension_apply]
        simp
      rw [← h3, ← h1]
      show k * ρ γ * k⁻¹ = k * centralExtension ε ρ (γ, 1) * k⁻¹
      rw [h2]

/-- The class of `ρ` is irreducible exactly when `ρ` is. -/
theorem RepSpace.mk_mem_irreducibleLocus_iff (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    RepSpace.mk ρ ∈ irreducibleLocus Γ ↔ IsIrreducible ρ := by
  constructor
  · rintro ⟨σ, hσ, hirr⟩
    obtain ⟨k, rfl⟩ := Quotient.exact hσ
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute σ).1 hirr
    refine (forall_invariant_iff_exists_not_commute (conj k σ)).2 ⟨γ, δ, fun h => hne ?_⟩
    have h1 : k * σ γ * k⁻¹ * (k * σ δ * k⁻¹) = k * σ δ * k⁻¹ * (k * σ γ * k⁻¹) := h
    have h2 : σ γ * σ δ = k⁻¹ * (k * σ γ * k⁻¹ * (k * σ δ * k⁻¹)) * k := by group
    have h3 : σ δ * σ γ = k⁻¹ * (k * σ δ * k⁻¹ * (k * σ γ * k⁻¹)) * k := by group
    rw [h2, h3, h1]
  · exact fun h => ⟨ρ, rfl, h⟩

/-- A central lift of a class is irreducible exactly when the class is. -/
theorem RepSpace.centralLift_mem_irreducibleLocus_iff (ε : ℤˣ) (x : RepSpace Γ) :
    RepSpace.centralLift ε x ∈ irreducibleLocus (Γ × Multiplicative ℤ) ↔
      x ∈ irreducibleLocus Γ := by
  induction x using Quotient.inductionOn with
  | _ ρ =>
    show RepSpace.mk (centralExtension ε ρ) ∈ _ ↔ RepSpace.mk ρ ∈ _
    rw [RepSpace.mk_mem_irreducibleLocus_iff, RepSpace.mk_mem_irreducibleLocus_iff]
    constructor
    · intro h
      have h1 := isIrreducible_comp_inl _ h
      rwa [centralExtension_comp_inl] at h1
    · intro h
      refine isIrreducible_of_comp (MonoidHom.inl Γ (Multiplicative ℤ)) _ ?_
      rwa [centralExtension_comp_inl]

/-- The classes of `Γ × ℤ` above an irreducible class `x` of `Γ` are the two central lifts of
`x`: a sum over the classes that restrict to `x` is the sum of the values at `ι₁ x` and at
`ι₋₁ x`. -/
theorem RepSpace.finsum_isRestriction_inl_eq_centralLift {x : RepSpace Γ}
    (hx : x ∈ irreducibleLocus Γ) (F : RepSpace (Γ × Multiplicative ℤ) → ℝ) :
    ∑ᶠ (y : RepSpace (Γ × Multiplicative ℤ))
        (_ : RepSpace.IsRestriction (MonoidHom.inl Γ (Multiplicative ℤ)) y x), F y =
      F (RepSpace.centralLift 1 x) + F (RepSpace.centralLift (-1) x) := by
  obtain ⟨ρ, rfl, hρ⟩ := hx
  obtain ⟨ρ₁, ρ₂, h1, h2, h3, h4, -, hF⟩ := RepSpace.exists_finsum_isRestriction_inl ρ hρ
  have e1 : ρ₁ = centralExtension 1 ρ := eq_centralExtension 1 h1 (by rw [h3, centralSign_one])
  have e2 : ρ₂ = centralExtension (-1) ρ :=
    eq_centralExtension (-1) h2 (Subtype.ext (by rw [h4, coe_centralSign]; simp))
  rw [hF F, e1, e2]
  rfl

/-! ### Topology -/

attribute [local instance] homTopology

/-- The central extension depends continuously on the representation. -/
theorem continuous_centralExtension (ε : ℤˣ) :
    Continuous (centralExtension ε : (Γ →* specialUnitaryGroup (Fin 2) ℂ) →
      (Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ)) := by
  refine continuous_iInf_rng.2 fun p => continuous_induced_rng.2 ?_
  have e : ((fun σ : Γ × Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ => σ p) ∘
      centralExtension ε) =
      fun ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ =>
        ρ p.1 * centralSign ε ^ Multiplicative.toAdd p.2 := by
    funext ρ
    exact centralExtension_apply ε ρ p.1 p.2
  rw [e]
  exact (continuous_hom_apply p.1).mul continuous_const

/-- A central lift is continuous. -/
theorem RepSpace.continuous_centralLift (ε : ℤˣ) :
    Continuous (RepSpace.centralLift ε : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) :=
  continuous_coinduced_dom.2 (continuous_repSpaceMk.comp (continuous_centralExtension ε))

/-- A central lift is a closed embedding. -/
theorem RepSpace.isClosedEmbedding_centralLift (ε : ℤˣ) :
    Topology.IsClosedEmbedding
      (RepSpace.centralLift ε : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) := by
  have : CompactSpace (RepSpace Γ) := compactSpace_quotient isInducing_homTopology (conjSetoid Γ)
  have : T2Space (RepSpace (Γ × Multiplicative ℤ)) := t2Space_repSpace
  exact (RepSpace.continuous_centralLift ε).isClosedEmbedding (RepSpace.centralLift_injective ε)

/-! ### The volume measure -/

section Measure

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
  [MeasurableSpace (RepSpace (Γ × Multiplicative ℤ))]
  [BorelSpace (RepSpace (Γ × Multiplicative ℤ))]

/-- A central lift is a measurable embedding. -/
theorem RepSpace.measurableEmbedding_centralLift (ε : ℤˣ) :
    MeasurableEmbedding
      (RepSpace.centralLift ε : RepSpace Γ → RepSpace (Γ × Multiplicative ℤ)) :=
  (RepSpace.isClosedEmbedding_centralLift ε).measurableEmbedding

/-- The volume measure of a set is the sum of the Liouville measures of its preimages under the
two central lifts. -/
theorem circleVolumeMeasure_apply (g : ℕ) (s : Set (RepSpace (Γ × Multiplicative ℤ))) :
    circleVolumeMeasure g Γ s = liouvilleMeasure g Γ (RepSpace.centralLift 1 ⁻¹' s) +
      liouvilleMeasure g Γ (RepSpace.centralLift (-1) ⁻¹' s) := by
  unfold circleVolumeMeasure
  rw [Measure.add_apply, (RepSpace.measurableEmbedding_centralLift 1).map_apply,
    (RepSpace.measurableEmbedding_centralLift (-1)).map_apply]

/-- Each sheet carries the Liouville measure: the volume measure of the image of a set `A` of
classes of `Γ` under a central lift is the Liouville measure of `A`. -/
theorem circleVolumeMeasure_image_centralLift (g : ℕ) (ε : ℤˣ) (A : Set (RepSpace Γ)) :
    circleVolumeMeasure g Γ (RepSpace.centralLift ε '' A) = liouvilleMeasure g Γ A := by
  rw [circleVolumeMeasure_apply]
  have hsame : ∀ δ : ℤˣ, (RepSpace.centralLift δ : RepSpace Γ → _) ⁻¹'
      (RepSpace.centralLift δ '' A) = A :=
    fun δ => Set.preimage_image_eq A (RepSpace.centralLift_injective δ)
  have h1 : (RepSpace.centralLift 1 : RepSpace Γ → _) ⁻¹' (RepSpace.centralLift (-1) '' A) =
      ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x', -, h⟩
    exact RepSpace.centralLift_one_ne_centralLift_neg_one x x' h.symm
  have h2 : (RepSpace.centralLift (-1) : RepSpace Γ → _) ⁻¹' (RepSpace.centralLift 1 '' A) =
      ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x', -, h⟩
    exact RepSpace.centralLift_one_ne_centralLift_neg_one x' x h
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [hsame, h2, measure_empty, add_zero]
  · rw [hsame, h1, measure_empty, zero_add]

/-- The total mass of the volume measure is twice that of the Liouville measure. -/
theorem circleVolumeMeasure_univ (g : ℕ) :
    circleVolumeMeasure g Γ Set.univ = 2 * liouvilleMeasure g Γ Set.univ := by
  rw [circleVolumeMeasure_apply, Set.preimage_univ, Set.preimage_univ, two_mul]

/-- The classes of `Γ × ℤ` that are reducible on `Γ × ℤ` have volume measure zero. -/
theorem circleVolumeMeasure_compl_irreducibleLocus (g : ℕ) :
    circleVolumeMeasure g Γ (irreducibleLocus (Γ × Multiplicative ℤ))ᶜ = 0 := by
  have h : ∀ ε : ℤˣ, (RepSpace.centralLift ε : RepSpace Γ → _) ⁻¹'
      (irreducibleLocus (Γ × Multiplicative ℤ))ᶜ = (irreducibleLocus Γ)ᶜ := by
    intro ε
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff,
      RepSpace.centralLift_mem_irreducibleLocus_iff]
  rw [circleVolumeMeasure_apply, h, h, liouvilleMeasure_compl_irreducibleLocus, add_zero]

/-- The volume measure is zero when `Γ` has no standard generators of genus `g`. -/
theorem circleVolumeMeasure_eq_zero {g : ℕ} (h : ∀ a b : Fin g → Γ, ¬ IsStandardGenerators a b) :
    circleVolumeMeasure g Γ = 0 := by
  unfold circleVolumeMeasure
  rw [liouvilleMeasure_eq_zero h, Measure.map_zero, Measure.map_zero, add_zero]

/-- The integral of a function for the volume measure is its sheet integral along the inclusion
of `Γ` in `Γ × ℤ`: the integral over the classes of `Γ`, for the Liouville measure, of the sum
of the values on the classes above. -/
theorem integral_circleVolumeMeasure (g : ℕ) {F : RepSpace (Γ × Multiplicative ℤ) → ℝ}
    (hF : Integrable F (circleVolumeMeasure g Γ)) :
    ∫ y, F y ∂(circleVolumeMeasure g Γ) =
      RepSpace.sheetIntegral g (MonoidHom.inl Γ (Multiplicative ℤ)) F := by
  unfold circleVolumeMeasure at hF ⊢
  obtain ⟨h1, h2⟩ := integrable_add_measure.1 hF
  have m1 := (RepSpace.measurableEmbedding_centralLift (Γ := Γ) 1)
  have m2 := (RepSpace.measurableEmbedding_centralLift (Γ := Γ) (-1))
  rw [integral_add_measure h1 h2, m1.integral_map, m2.integral_map]
  unfold RepSpace.sheetIntegral RepSpace.sheetIntegral.ofMeasure
  rw [integral_congr_of_irreducibleLocus (liouvilleMeasure_compl_irreducibleLocus g Γ)
    (fun x hx => RepSpace.finsum_isRestriction_inl_eq_centralLift hx F)]
  exact (integral_add ((m1.integrable_map_iff).1 h1) ((m2.integrable_map_iff).1 h2)).symm

end Measure

/-! ### Genus two -/

section GenusTwo

variable [MeasurableSpace (RepSpace GenusTwoGroup)] [BorelSpace (RepSpace GenusTwoGroup)]
  [MeasurableSpace (RepSpace (GenusTwoGroup × Multiplicative ℤ))]
  [BorelSpace (RepSpace (GenusTwoGroup × Multiplicative ℤ))]

/-- A value in genus two: on each sheet, the volume measure of the set of the central lifts of
the classes of the explicit chart with parameter in a measurable subset `W` of its domain is
`16 / (4π²)³` times the volume of `W`. -/
theorem circleVolumeMeasure_genusTwoChart (ε : ℤˣ) {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hW : W ⊆ genusTwoChartDomain) (hm : MeasurableSet W) :
    circleVolumeMeasure 2 GenusTwoGroup
        {c | ∃ x ∈ W, c = RepSpace.centralLift ε (RepSpace.mk (genusTwoChart x))} =
      ENNReal.ofReal (16 / (4 * Real.pi ^ 2) ^ 3) * volume W := by
  have e : {c : RepSpace (GenusTwoGroup × Multiplicative ℤ) |
      ∃ x ∈ W, c = RepSpace.centralLift ε (RepSpace.mk (genusTwoChart x))} =
      RepSpace.centralLift ε '' {c | ∃ x ∈ W, c = RepSpace.mk (genusTwoChart x)} := by
    ext c
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [e, circleVolumeMeasure_image_centralLift, liouvilleMeasure_genusTwoChart hW hm]

end GenusTwo

end SU2Rep
