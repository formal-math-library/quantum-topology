/-
The representation space of a surface group in SU(2) as a space of conjugation orbits of tuples.
-/
import Canon.Lemmas.WittenVolume.GeneratingPair
import Canon.Lemmas.WittenVolume.OrbitMass
import Canon.Lemmas.WittenVolume.SU2Irreps
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.SU2Rep.SurfaceLocus
import Canon.Lemmas.SU2Rep.RepSpaceTopology
import Canon.Lemmas.SU2Rep.SU2
import Canon.Lemmas.SU2Rep.FiniteGroup

/-!
# Representations of a surface group as orbits of tuples

With standard generators the representation space of a surface group in `SU(2)` is the closed
set of conjugation orbits of the tuples in `SU(2) ^ (2 g)` with product of commutators `1`, and
the irreducible classes are those with two entries that do not commute.

## Main statements

* `SU2Rep.IsStandardGenerators.isClosedEmbedding_toOrbit`
* `SU2Rep.IsStandardGenerators.mul_liouvilleMeasure_univ_of_localLimit`: the mass of the Liouville
  measure from its local description by the commutator law.
-/

open Matrix MeasureTheory Filter Topology WittenVolume
open scoped ENNReal

noncomputable section

namespace SU2Rep


/-- `SU(2)` is a topological group. -/
theorem isTopologicalGroup_su2 : IsTopologicalGroup (specialUnitaryGroup (Fin 2) ℂ) :=
  { toContinuousMul := inferInstance
    toContinuousInv := ⟨continuous_inv_su2⟩ }

attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2
attribute [local instance] homTopology

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}

/-- The values of a representation at the generators. -/
def generatorTuple (a b : Fin g → Γ) (ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ)) : Fin g × Fin 2 →
    (specialUnitaryGroup (Fin 2) ℂ) :=
  uncurryPairs fun j => (ρ (a j), ρ (b j))

/-- The orbit of the values at the generators of a class of representations. -/
def toOrbit (a b : Fin g → Γ) : RepSpace Γ → ConjOrbits (Fin g × Fin 2)
    (specialUnitaryGroup (Fin 2) ℂ) :=
  Quotient.lift (fun ρ => conjOrbit (generatorTuple a b ρ)) fun ρ σ h => by
    obtain ⟨k, rfl⟩ := h
    refine Quotient.sound ⟨k, funext fun p => ?_⟩
    obtain ⟨j, i⟩ := p
    fin_cases i <;> rfl

/-- The relation of the surface group holds for the values at the generators. -/
theorem IsStandardGenerators.relator_generatorTuple (hab : IsStandardGenerators a b)
    (ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ)) : relator (generatorTuple a b ρ) g = 1 := by
  have h := congrArg ρ hab.commutatorProd_eq_one
  rw [map_one, map_commutatorProd] at h
  exact h

/-- A tuple with product of commutators `1` comes from a representation. -/
theorem IsStandardGenerators.exists_generatorTuple_eq (hab : IsStandardGenerators a b)
    (x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) (hx : relator x g = 1) : ∃ ρ,
        generatorTuple a b ρ = x := by
  obtain ⟨φ, hφ⟩ := hab.exists_hom (Sum.elim (fun j => x (j, 0)) fun j => x (j, 1)) (by
    rw [map_commutatorProd]
    simp only [FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr]
    exact hx)
  refine ⟨φ, funext fun p => ?_⟩
  obtain ⟨j, i⟩ := p
  have h₀ := hφ (FreeGroup.of (Sum.inl j))
  have h₁ := hφ (FreeGroup.of (Sum.inr j))
  simp only [FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr] at h₀ h₁
  fin_cases i
  exacts [h₀, h₁]

/-- A representation is irreducible when two of its values at the generators do not commute. -/
theorem IsStandardGenerators.mk_mem_irreducibleLocus_iff_generatorTuple
    (hab : IsStandardGenerators a b) (ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ)) :
    RepSpace.mk ρ ∈ irreducibleLocus Γ ↔
      ∃ p q, generatorTuple a b ρ p * generatorTuple a b ρ q ≠
        generatorTuple a b ρ q * generatorTuple a b ρ p := by
  rw [mk_mem_irreducibleLocus_iff]
  have hval : ∀ k : Fin g ⊕ Fin g, ∃ p, ρ (Sum.elim a b k) = generatorTuple a b ρ p := by
    rintro (j | j)
    exacts [⟨(j, 0), rfl⟩, ⟨(j, 1), rfl⟩]
  refine ⟨fun h => ?_, fun ⟨p, q, h⟩ => ?_⟩
  · obtain ⟨k, l, hkl⟩ := hab.exists_not_commute h
    obtain ⟨p, hp⟩ := hval k
    obtain ⟨q, hq⟩ := hval l
    exact ⟨p, q, hp ▸ hq ▸ hkl⟩
  · have hp : ∀ p, ∃ γ, generatorTuple a b ρ p = ρ γ := by
      rintro ⟨j, i⟩
      fin_cases i
      exacts [⟨a j, rfl⟩, ⟨b j, rfl⟩]
    obtain ⟨γ, hγ⟩ := hp p
    obtain ⟨δ, hδ⟩ := hp q
    exact (forall_invariant_iff_exists_not_commute ρ).2 ⟨γ, δ, hγ ▸ hδ ▸ h⟩

/-- The representation space is a closed subspace of the orbit space. -/
theorem IsStandardGenerators.isClosedEmbedding_toOrbit (hab : IsStandardGenerators a b) :
    IsClosedEmbedding (toOrbit a b) := by
  have : CompactSpace (RepSpace Γ) := compactSpace_quotient isInducing_homTopology (conjSetoid Γ)
  have hc : Continuous fun ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ) => conjOrbit (generatorTuple a
      b ρ) := by
    refine continuous_conjOrbit.comp (continuous_pi fun p => ?_)
    obtain ⟨j, i⟩ := p
    fin_cases i <;> exact continuous_hom_apply _
  refine Continuous.isClosedEmbedding (continuous_coinduced_dom.2 hc) fun c c' h => ?_
  induction c using Quotient.inductionOn with | _ ρ => ?_
  induction c' using Quotient.inductionOn with | _ σ => ?_
  obtain ⟨k, hk⟩ := Quotient.exact h
  refine Quotient.sound ⟨k, hab.hom_ext ?_⟩
  rintro (j | j)
  exacts [congrFun hk (j, 0), congrFun hk (j, 1)]

/-- The image of the representation space. -/
theorem IsStandardGenerators.range_toOrbit (hab : IsStandardGenerators a b) :
    Set.range (toOrbit a b) = conjOrbit '' {x | relator x g = 1} := by
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨c, rfl⟩
    induction c using Quotient.inductionOn with | _ ρ => ?_
    exact ⟨_, hab.relator_generatorTuple ρ, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨ρ, rfl⟩ := hab.exists_generatorTuple_eq x hx
    exact ⟨RepSpace.mk ρ, rfl⟩

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] [MeasurableSpace
    (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 2) ℂ))
      [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] [MeasurableSpace (ConjOrbits (Fin g × Fin 2)
      (specialUnitaryGroup (Fin 2) ℂ))]
  [BorelSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ))]

omit [MeasurableSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ))]
  [BorelSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ))] [MeasurableSpace
      (RepSpace Γ)]
  [BorelSpace (RepSpace Γ)] [μ.IsMulLeftInvariant] in
/-- Almost no pair of elements of `SU(2)` commutes. -/
theorem measure_commute_eq_zero : (μ.prod μ) {p : (specialUnitaryGroup (Fin 2) ℂ) ×
    (specialUnitaryGroup (Fin 2) ℂ) | p.1 * p.2 = p.2 * p.1} = 0 := by
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup_two
  refine measure_mono_null ?_ (measure_commutant_pair_eq_zero
    (ι := (specialUnitaryGroup (Fin 2) ℂ).subtype) continuous_subtype_val Subtype.val_injective μ)
  intro p hp
  have key : ∀ z : (specialUnitaryGroup (Fin 2) ℂ), z * p.1 = p.1 * z → z * p.2 = p.2 * z → (∃ h, z
      * h ≠ h * z) →
      ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M * p.1.1 = p.1.1 * M ∧ M * p.2.1 = p.2.1 * M ∧
        ∃ h : (specialUnitaryGroup (Fin 2) ℂ), M * h.1 ≠ h.1 * M := fun z h₁ h₂ ⟨h, hh⟩ =>
    ⟨z.1, congrArg Subtype.val h₁, congrArg Subtype.val h₂, h, fun e => hh (Subtype.ext e)⟩
  by_cases h1 : ∃ h, p.1 * h ≠ h * p.1
  · exact key p.1 rfl hp h1
  by_cases h2 : ∃ h, p.2 * h ≠ h * p.2
  · exact key p.2 (Eq.symm hp) rfl h2
  push Not at h1 h2
  obtain ⟨u, v, huv⟩ : ∃ u v : (specialUnitaryGroup (Fin 2) ℂ), u * v ≠ v * u :=
    ⟨diagI, rotJ, diagI_mul_rotJ_ne_rotJ_mul_diagI⟩
  exact key u (h1 u).symm (h2 u).symm ⟨v, huv⟩

/-- **The mass of the Liouville measure from local limits.**  If near the class of every
irreducible representation a multiple of the Liouville measure is the local limit of the laws
weighted by a central approximate unit, then this multiple has the mass
`∑ (n + 1) ^ (2 - 2 g)`. -/
theorem IsStandardGenerators.mul_liouvilleMeasure_univ_of_localLimit
    (hab : IsStandardGenerators a b) (hg : 2 ≤ g) (K : ℝ≥0∞) {χ : ℕ →
        (specialUnitaryGroup (Fin 2) ℂ) → ℝ}
    (hχ : IsApproxUnit atTop μ χ) (hcen : ∀ n k z, χ n (k * z * k⁻¹) = χ n z)
    (hloc : ∀ ρ : Γ →* (specialUnitaryGroup (Fin 2) ℂ), RepSpace.mk ρ ∈ irreducibleLocus Γ →
      ∃ O, IsOpen O ∧ conjOrbit (generatorTuple a b ρ) ∈ O ∧
        IsLocalLimit atTop (fun n => orbitLaw μ (χ n))
          (K • (liouvilleMeasure g Γ).map (toOrbit a b)) O) :
    K * liouvilleMeasure g Γ Set.univ =
      ENNReal.ofReal (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (2 * g)) := by
  have he := hab.isClosedEmbedding_toOrbit.measurableEmbedding
  have hsum : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff 1 (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)).2
      (Real.summable_nat_pow_inv.2 one_lt_two)
  set R : Set (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) :=
    conjOrbit '' {x | ∃ p q, x p * x q ≠ x q * x p} with hRdef
  have hRopen : IsOpen R := by
    refine isOpenMap_conjOrbit _ ?_
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun p => isOpen_iUnion fun q =>
      isOpen_ne_fun (by fun_prop) (by fun_prop)
  have hRmem : ∀ x : Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ), conjOrbit x ∈ R →
      ∃ p q, x p * x q ≠ x q * x p := by
    rintro x ⟨y, ⟨p, q, hpq⟩, hyx⟩
    obtain ⟨k, rfl⟩ := Quotient.exact hyx
    exact ⟨p, q, fun h => hpq (mul_left_cancel (a := k) (mul_right_cancel (b := k⁻¹)
      (by simpa [mul_assoc] using h)))⟩
  have h := WittenVolume.measure_univ_eq_of_orbit_limits μ (specialUnitaryGroup (Fin 2) ℂ).subtype
    continuous_subtype_val Subtype.val_injective (isIrrepSystem_binaryForms μ) hsum hg hχ hcen
    (E := {p | p.1 * p.2 = p.2 * p.1}) (isClosed_eq (by fun_prop) (by fun_prop))
    (measure_commute_eq_zero μ)
    (fun k p hp => by
      simp only [Set.mem_ofPred_eq] at hp ⊢
      calc k * p.1 * k⁻¹ * (k * p.2 * k⁻¹) = k * (p.1 * p.2) * k⁻¹ := by group
        _ = k * (p.2 * p.1) * k⁻¹ := by rw [hp]
        _ = k * p.2 * k⁻¹ * (k * p.1 * k⁻¹) := by group)
    hRopen (fun x _ h => ⟨x, ⟨_, _, h⟩, rfl⟩)
    (M := K • (liouvilleMeasure g Γ).map (toOrbit a b)) ?_ ?_ ?_
  · rw [← h, Measure.smul_apply, smul_eq_mul, he.map_apply, Set.preimage_univ]
  · rw [Measure.smul_apply, smul_eq_mul, he.map_apply]
    refine mul_eq_zero_of_right _ (measure_mono_null ?_
      (liouvilleMeasure_compl_irreducibleLocus g Γ))
    intro c hc hirr
    induction c using Quotient.inductionOn with | _ ρ => ?_
    exact hc ⟨_, (hab.mk_mem_irreducibleLocus_iff_generatorTuple ρ).1 hirr, rfl⟩
  · rw [Measure.smul_apply, smul_eq_mul, he.map_apply, ← hab.range_toOrbit,
      Set.preimage_compl, Set.preimage_range, Set.compl_univ, measure_empty, mul_zero]
  · intro x hx hxR
    obtain ⟨ρ, rfl⟩ := hab.exists_generatorTuple_eq x hx
    exact hloc ρ ((hab.mk_mem_irreducibleLocus_iff_generatorTuple ρ).2 (hRmem _ hxR))

end SU2Rep
