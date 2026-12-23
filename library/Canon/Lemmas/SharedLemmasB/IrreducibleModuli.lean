/-
The irreducible locus of the moduli space of flat SU(n)-connections, for n = 2 and trivial
central holonomy, and the irreducible locus of the representation space of the surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.SurfaceGroup
import Canon.Lemmas.WittenVolume.SU2Orbits
import Canon.QuantumRep.SUn.Moduli

/-!
# Two forms of the space of irreducible flat `SU(2)`-connections

The library has the space of irreducible flat connections on a closed surface twice: for a group
`Γ` with standard generators, as the locus `SU2Rep.irreducibleLocus Γ` of the classes of
representations of `Γ` in `SU(2)`, and for `SU(n)` and a central holonomy `exp (2 π i d / n)`, as
the locus `QuantumRep.SUn.irreducibleModuli g n d` of the classes of tuples of values on the
generators.  For `n = 2` and `d = 0` the values at standard generators identify the two.

## Main definitions and results

* `SharedLemmasB.IrreducibleModuli.homeomorph`: the representation space of a group with standard
  generators is the moduli space for `n = 2` and `d = 0`.
* `SharedLemmasB.IrreducibleModuli.image_irreducibleLocus`: it carries one irreducible locus onto the
  other.
-/

open Matrix FlatConnection QuantumRep.SUn SU2Rep

noncomputable section

namespace SharedLemmasB.IrreducibleModuli

attribute [local instance] homTopology

variable {g : ℕ}

/-- A tuple with the value `1` at the central generator. -/
def extend {G : Type*} [One G] (x : Fin g × Fin 2 → G) (k : Option (Fin g × Fin 2)) : G :=
  k.elim 1 x

/-- The central holonomy for `d = 0` is `1`. -/
theorem specialUnitaryCentre_zero (n : ℕ) : (specialUnitaryCentre n 0).1 = 1 := by
  refine Subtype.ext ?_
  simp [specialUnitaryCentre]

/-- The relations of the central extension, for a tuple with the value `1` at the centre. -/
theorem extend_mem_iff (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) :
    extend x ∈ centralHolonomyVariety g _ (specialUnitaryCentre 2 0) ↔
      WittenVolume.relator x g = 1 := by
  have hw : FreeGroup.lift (extend x) (FreeGroup.map some (FreeGroup.mk (surfaceWord g))) =
      WittenVolume.relator x g := by
    have h : (FreeGroup.lift (extend x)).comp (FreeGroup.map some) = FreeGroup.lift x :=
      FreeGroup.ext_hom _ _ fun y => by simp [extend]
    rw [← MonoidHom.comp_apply, h, FurtherTheory.Faithful.Marking.lift_surfaceWord,
      WittenVolume.relator, List.take_of_length_le (by simp), List.ofFn_eq_map]
    rfl
  constructor
  · rintro ⟨h, -⟩
    have h' := h _ (Set.mem_insert _ _)
    rw [map_mul, map_inv, hw, FreeGroup.lift_apply_of] at h'
    simpa [extend] using h'
  · intro h
    refine ⟨?_, (specialUnitaryCentre_zero 2).symm⟩
    rintro r (rfl | ⟨y, rfl⟩)
    · rw [map_mul, map_inv, hw, h, FreeGroup.lift_apply_of]
      simp [extend]
    · simp [extend]

variable {Γ : Type*} [Group Γ] {a b : Fin g → Γ}

/-- The values of a representation at standard generators, with the value `1` at the centre. -/
def toVariety (hab : IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    centralHolonomyVariety g _ (specialUnitaryCentre 2 0) :=
  ⟨extend (generatorTuple a b ρ), (extend_mem_iff _).2 (hab.relator_generatorTuple ρ)⟩

/-- The values at standard generators, for classes. -/
def toModuli (hab : IsStandardGenerators a b) : RepSpace Γ → SpecialUnitaryModuli g 2 0 :=
  Quotient.lift (fun ρ => Quotient.mk'' (toVariety hab ρ)) fun ρ σ h => by
    obtain ⟨k, rfl⟩ := h
    refine (Quotient.sound' (s₁ := MulAction.orbitRel _ _)
      ⟨ConjAct.toConjAct k, Subtype.ext (funext fun o => ?_)⟩).symm
    rcases o with _ | ⟨j, i⟩
    · simp [toVariety, extend]
    · fin_cases i <;> rfl

/-- Every tuple of the variety has the value `1` at the centre. -/
theorem extend_comp_some (x : centralHolonomyVariety g _ (specialUnitaryCentre 2 0)) :
    extend (x.1 ∘ some) = x.1 := by
  funext o
  rcases o with _ | p
  · exact (specialUnitaryCentre_zero 2).symm.trans x.2.2.symm
  · rfl

/-- The map of the classes is bijective. -/
theorem bijective_toModuli (hab : IsStandardGenerators a b) :
    Function.Bijective (toModuli hab) := by
  constructor
  · intro c c' h
    induction c using Quotient.inductionOn with | _ ρ => ?_
    induction c' using Quotient.inductionOn with | _ σ => ?_
    obtain ⟨k, hk⟩ := Quotient.exact h.symm
    refine Quotient.sound ⟨ConjAct.ofConjAct k, hab.hom_ext ?_⟩
    have hk' := fun o => congrFun (congrArg Subtype.val hk) o
    rintro (j | j)
    exacts [hk' (some (j, 0)), hk' (some (j, 1))]
  · intro c
    induction c using Quotient.inductionOn with | _ x => ?_
    have hx : WittenVolume.relator (x.1 ∘ some) g = 1 :=
      (extend_mem_iff _).1 ((extend_comp_some x).symm ▸ x.2)
    obtain ⟨ρ, hρ⟩ := hab.exists_generatorTuple_eq _ hx
    refine ⟨RepSpace.mk ρ, congrArg Quotient.mk'' (Subtype.ext ?_)⟩
    exact (congrArg extend hρ).trans (extend_comp_some x)

/-- The orbit of the values at the generators other than the centre. -/
def toOrbits : SpecialUnitaryModuli g 2 0 →
    WittenVolume.ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ) :=
  Quotient.lift (fun x => WittenVolume.conjOrbit (x.1 ∘ some)) fun x y h => by
    obtain ⟨k, rfl⟩ := h
    refine (Quotient.sound ?_).symm
    exact ⟨ConjAct.ofConjAct k, rfl⟩

/-- **The representation space is the moduli space** for `n = 2` and `d = 0`. -/
def homeomorph (hab : IsStandardGenerators a b) : RepSpace Γ ≃ₜ SpecialUnitaryModuli g 2 0 where
  toEquiv := Equiv.ofBijective (toModuli hab) (bijective_toModuli hab)
  continuous_toFun := by
    refine continuous_coinduced_dom.2 (continuous_quotient_mk'.comp
      (continuous_induced_rng.2 (continuous_pi fun o => ?_)))
    rcases o with _ | ⟨j, i⟩
    · exact continuous_const
    · fin_cases i <;> exact continuous_hom_apply _
  continuous_invFun := by
    have h : toOrbit a b = toOrbits ∘ toModuli hab := by
      funext c
      induction c using Quotient.inductionOn with | _ ρ => rfl
    have h' : toOrbit a b ∘ (Equiv.ofBijective _ (bijective_toModuli hab)).symm = toOrbits := by
      rw [h]
      funext y
      exact congrArg toOrbits ((Equiv.ofBijective _ (bijective_toModuli hab)).apply_symm_apply y)
    refine hab.isClosedEmbedding_toOrbit.isInducing.continuous_iff.2 ?_
    refine h' ▸ continuous_coinduced_dom.2 (WittenVolume.continuous_conjOrbit.comp
      (continuous_pi fun p => (continuous_apply (some p)).comp continuous_subtype_val))

/-- The point of the moduli space of a representation. -/
theorem homeomorph_mk (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    homeomorph hab (RepSpace.mk ρ) = Quotient.mk'' (toVariety hab ρ) :=
  rfl

/-- A subspace which a matrix of `SU(2)` carries into itself is carried into itself by the
inverse. -/
theorem inv_mulVec_mem {A : specialUnitaryGroup (Fin 2) ℂ} {W : Submodule ℂ (Fin 2 → ℂ)}
    (h : ∀ v ∈ W, A.1 *ᵥ v ∈ W) {v : Fin 2 → ℂ} (hv : v ∈ W) : (A⁻¹).1 *ᵥ v ∈ W := by
  have hA : (A⁻¹).1 = (A.1 0 0 + A.1 1 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A.1 := by
    have hdet : A.1.det = 1 := (mem_specialUnitaryGroup_iff.1 A.2).2
    have h1 : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
    have h2 : (A⁻¹).1 = A.1.adjugate := by
      rw [← one_mul (A⁻¹).1, ← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), ← hdet,
        ← adjugate_mul, mul_assoc, h1, mul_one]
    rw [h2, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hA, sub_mulVec, smul_mulVec, one_mulVec]
  exact W.sub_mem (W.smul_mem _ hv) (h v hv)

/-- A representation is irreducible exactly when the tuple of its values is. -/
theorem isIrreducible_toVariety_iff (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    FlatConnection.IsIrreducible (toVariety hab ρ).1 ↔ SU2Rep.IsIrreducible ρ := by
  refine ⟨fun h W hW => h.2 W fun o => ?_, fun h => ⟨two_pos, fun W hW => h W fun γ => ?_⟩⟩
  · rcases o with _ | ⟨j, i⟩
    · intro v hv
      simpa [toVariety, extend] using hv
    · fin_cases i
      exacts [hW (a j), hW (b j)]
  · obtain ⟨w, rfl⟩ := hab.1 γ
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of x =>
      rw [FreeGroup.lift_apply_of]
      rcases x with j | j
      exacts [hW (some (j, 0)), hW (some (j, 1))]
    | inv_of x h' =>
      rw [map_inv, map_inv]
      exact fun v hv => inv_mulVec_mem h' hv
    | mul x y hx hy =>
      intro v hv
      rw [map_mul, map_mul, Submonoid.coe_mul, ← mulVec_mulVec]
      exact hx _ (hy v hv)

/-- **The two irreducible loci agree.** -/
theorem image_irreducibleLocus (hab : IsStandardGenerators a b) :
    homeomorph hab '' irreducibleLocus Γ = irreducibleModuli g 2 0 := by
  ext y
  constructor
  · rintro ⟨_, ⟨ρ, rfl, hρ⟩, rfl⟩
    exact ⟨toVariety hab ρ, (isIrreducible_toVariety_iff hab ρ).2 hρ, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : WittenVolume.relator (x.1 ∘ some) g = 1 :=
      (extend_mem_iff _).1 ((extend_comp_some x).symm ▸ x.2)
    obtain ⟨ρ, hρ⟩ := hab.exists_generatorTuple_eq _ hx'
    have e : toVariety hab ρ = x :=
      Subtype.ext ((congrArg extend hρ).trans (extend_comp_some x))
    exact ⟨_, ⟨ρ, rfl, (isIrreducible_toVariety_iff hab ρ).1 (e.symm ▸ hx)⟩,
      congrArg Quotient.mk'' e⟩

end SharedLemmasB.IrreducibleModuli
