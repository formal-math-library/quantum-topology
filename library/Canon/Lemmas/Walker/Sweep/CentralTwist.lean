/-
Multiplication of SU(2)-representations by a character with values `1` and `-1`.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Walker.Perturbation.SmoothFamily

/-!
# Multiplication by a central character

A character `ε` of a group `Γ` with values `1` and `-1` acts on the representations of `Γ` in
`SU(2)` by multiplication.  This action commutes with conjugation, keeps irreducible representations
irreducible, and changes neither velocities nor normal vectors, as the adjoint action does not
change.

## Main definition

* `ComparisonTheorems.Walker.centralTwist hε`: multiplication by `ε`, as a permutation.

## Main results

* `ComparisonTheorems.Walker.IsStratifiedIsotopy.centralTwist`
* `ComparisonTheorems.Walker.normalVectors_centralMul`
-/

open Matrix SU2Rep
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {Γ G : Type*} [Group Γ] [Group G] {ε : Γ →* Circle}

/-- The values of the abelian representation of a character with values `1` and `-1`. -/
theorem coe_abelianRep_of_sq (hε : ε ^ 2 = 1) (γ : Γ) :
    (abelianRep ε γ).1 = (ε γ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : (ε γ)⁻¹ = ε γ := by
    rw [inv_eq_iff_mul_eq_one, ← pow_two]
    exact DFunLike.congr_fun hε γ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [abelianRep, Gauge.coe_torusSU2, h]

/-- These values are central. -/
theorem abelianRep_mul_comm (hε : ε ^ 2 = 1) (γ : Γ) (A : specialUnitaryGroup (Fin 2) ℂ) :
    abelianRep ε γ * A = A * abelianRep ε γ := by
  apply Subtype.ext
  simp only [Submonoid.coe_mul, coe_abelianRep_of_sq hε, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one]

/-- The product of a representation with a character with values `1` and `-1`. -/
def centralMul (hε : ε ^ 2 = 1) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Γ →* specialUnitaryGroup (Fin 2) ℂ where
  toFun γ := abelianRep ε γ * ρ γ
  map_one' := by simp
  map_mul' γ δ := by
    rw [map_mul, map_mul]
    exact Commute.mul_mul_mul_comm (abelianRep_mul_comm hε δ (ρ γ)) _ _

/-- The values of the product. -/
theorem centralMul_apply (hε : ε ^ 2 = 1) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) :
    centralMul hε ρ γ = abelianRep ε γ * ρ γ := rfl

/-- The matrices of the product. -/
theorem coe_centralMul_apply (hε : ε ^ 2 = 1) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Γ) :
    (centralMul hε ρ γ).1 = (ε γ : ℂ) • (ρ γ).1 := by
  rw [centralMul_apply, Submonoid.coe_mul, coe_abelianRep_of_sq hε, smul_mul_assoc, one_mul]

/-- Multiplying twice changes nothing. -/
theorem centralMul_centralMul (hε : ε ^ 2 = 1) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    centralMul hε (centralMul hε ρ) = ρ := by
  ext1 γ
  have h : abelianRep ε γ * abelianRep ε γ = 1 := by
    have h1 : ε γ * ε γ = 1 := (pow_two _).symm.trans (DFunLike.congr_fun hε γ)
    change Gauge.torusSU2 (ε γ) * Gauge.torusSU2 (ε γ) = 1
    rw [← map_mul, h1, map_one]
  rw [centralMul_apply, centralMul_apply, ← mul_assoc, h, one_mul]

/-- Multiplication by a character with values `1` and `-1`, as a permutation of the space of
representations. -/
def centralTwist (hε : ε ^ 2 = 1) : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) where
  toFun := centralMul hε
  invFun := centralMul hε
  left_inv := centralMul_centralMul hε
  right_inv := centralMul_centralMul hε

/-- Multiplication by `ε` commutes with conjugation. -/
theorem centralMul_conj (hε : ε ^ 2 = 1) (g : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    centralMul hε (SU2Rep.conj g ρ) = SU2Rep.conj g (centralMul hε ρ) := by
  ext1 γ
  change abelianRep ε γ * (g * ρ γ * g⁻¹) = g * (abelianRep ε γ * ρ γ) * g⁻¹
  rw [← mul_assoc, ← mul_assoc, abelianRep_mul_comm hε, mul_assoc g]

/-- Multiplication by `ε` keeps irreducible representations irreducible. -/
theorem isIrreducible_centralMul_iff (hε : ε ^ 2 = 1) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} :
    SU2Rep.IsIrreducible (centralMul hε ρ) ↔ SU2Rep.IsIrreducible ρ := by
  unfold SU2Rep.IsIrreducible
  refine forall_congr' fun W => imp_congr_left (forall_congr' fun γ => forall₂_congr fun v _ => ?_)
  rw [coe_centralMul_apply, smul_mulVec]
  exact W.smul_mem_iff (Circle.coe_ne_zero _)

/-- Multiplication by `ε` is smooth in the matrix entries. -/
theorem isSmoothFamily_centralMul (hε : ε ^ 2 = 1) :
    IsSmoothFamily fun (_ : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) => centralMul hε ρ := by
  refine fun γ => ⟨1, fun _ => γ, fun z => (ε γ : ℂ) • z.2 0,
    ((contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) (0 : Fin 1)).comp contDiff_snd).const_smul _,
    fun _ ρ => ?_⟩
  funext p q
  rw [coe_centralMul_apply]
  rfl

/-- A stratified isotopy read through multiplication by `ε` is one. -/
theorem IsStratifiedIsotopy.centralTwist
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    (hε : ε ^ 2 = 1) :
    IsStratifiedIsotopy fun t => Walker.centralTwist hε * Φ t * Walker.centralTwist hε := by
  obtain ⟨h0, hs, hs', hc, hr⟩ := hΦ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext1 ρ
    simp only [h0, mul_one]
    exact centralMul_centralMul hε ρ
  · exact (isSmoothFamily_centralMul hε).comp (hs.comp (isSmoothFamily_centralMul hε))
  · exact (isSmoothFamily_centralMul hε).comp (hs'.comp (isSmoothFamily_centralMul hε))
  · intro t g ρ
    change centralMul hε (Φ t (centralMul hε (SU2Rep.conj g ρ))) =
      SU2Rep.conj g (centralMul hε (Φ t (centralMul hε ρ)))
    rw [centralMul_conj, hc, centralMul_conj]
  · intro t ρ hρ
    change centralMul hε (Φ t (centralMul hε ρ)) = ρ
    rw [hr t _ (mt (isIrreducible_centralMul_iff hε).1 hρ), centralMul_centralMul]

/-! ### Normal vectors -/

/-- The product of abelian representations. -/
theorem centralMul_abelianRep (hε : ε ^ 2 = 1) (χ : Γ →* Circle) :
    centralMul hε (abelianRep χ) = abelianRep (ε * χ) := by
  ext1 γ
  change Gauge.torusSU2 (ε γ) * Gauge.torusSU2 (χ γ) = Gauge.torusSU2 (ε γ * χ γ)
  rw [map_mul]

/-- Multiplication by `ε` does not change the normal vectors. -/
theorem normalVectors_centralMul (hε : ε ^ 2 = 1) (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ))
    (χ : Γ →* Circle) :
    normalVectors (centralMul hε '' Q) (ε * χ) = normalVectors Q χ := by
  have key : ∀ (Q : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)) (χ : Γ →* Circle),
      normalVectors Q χ ⊆ normalVectors (centralMul hε '' Q) (ε * χ) := by
    rintro Q χ z ⟨ρ, X, hρ, h0, hX, hz⟩
    refine ⟨fun t => centralMul hε (ρ t), X, fun t => ⟨_, hρ t, rfl⟩, ?_, fun γ i j => ?_, hz⟩
    · exact (congrArg (centralMul hε) h0).trans (centralMul_abelianRep hε χ)
    · have h1 : ∀ t, centralMul hε (ρ t) γ * (centralMul hε (ρ 0) γ)⁻¹ = ρ t γ * (ρ 0 γ)⁻¹ := by
        intro t
        rw [centralMul_apply, centralMul_apply, abelianRep_mul_comm hε, abelianRep_mul_comm hε]
        group
      have h2 : ∀ t, (centralMul hε (ρ t) γ).1 * (centralMul hε (ρ 0) γ)⁻¹.1 =
          (ρ t γ).1 * (ρ 0 γ)⁻¹.1 := fun t => congrArg Subtype.val (h1 t)
      simp only [h2]
      exact hX γ i j
  refine Set.Subset.antisymm (fun z hz => ?_) (key Q χ)
  have h := key _ _ hz
  rwa [← Set.image_comp, show centralMul hε ∘ centralMul hε = id from
    funext (centralMul_centralMul hε), Set.image_id, ← mul_assoc, ← pow_two, hε, one_mul] at h

/-- Multiplication by `ε` keeps clean meetings clean. -/
theorem meetCleanly_centralMul_iff (hε : ε ^ 2 = 1)
    {Q Q' : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {χ : Γ →* Circle} :
    MeetCleanly (centralMul hε '' Q) (centralMul hε '' Q') (ε * χ) ↔ MeetCleanly Q Q' χ := by
  have h : ∀ γ, (((ε * χ) γ : Circle) : ℂ) ^ 2 = (χ γ : ℂ) ^ 2 := fun γ => by
    have h1 : ε γ ^ 2 = 1 := DFunLike.congr_fun hε γ
    rw [← Circle.coe_pow, MonoidHom.mul_apply, mul_pow, h1, one_mul, Circle.coe_pow]
  unfold MeetCleanly
  simp only [normalVectors_centralMul, h]

/-! ### Restrictions from a handlebody -/

/-- Multiplication and restriction along a homomorphism. -/
theorem centralMul_comp (j : Γ →* G) {η : G →* Circle} (hη : η ^ 2 = 1) (hε : η.comp j ^ 2 = 1)
    (σ : G →* specialUnitaryGroup (Fin 2) ℂ) :
    (centralMul hη σ).comp j = centralMul hε (σ.comp j) := rfl

/-- The representations that come from a handlebody, when the character comes from there too. -/
theorem movedRestrictions_centralMul {F : Type*} [Group F] (p : F →* Γ) (j : Γ →* G)
    {η : G →* Circle} (hη : η ^ 2 = 1) (hε : η.comp j ^ 2 = 1) (hε' : (η.comp j).comp p ^ 2 = 1)
    (φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    movedRestrictions p j (fun ρ => centralMul hε (φ (centralMul hε ρ))) =
      centralMul hε' '' movedRestrictions p j φ := by
  unfold movedRestrictions
  rw [← Set.range_comp]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨σ, rfl⟩
    exact ⟨centralMul hη σ, rfl⟩
  · rintro _ ⟨σ, rfl⟩
    refine ⟨centralMul hη σ, ?_⟩
    change (centralMul hε (φ (centralMul hε ((centralMul hη σ).comp j)))).comp p = _
    rw [centralMul_comp j hη hε, centralMul_centralMul]
    rfl

end ComparisonTheorems.Walker
