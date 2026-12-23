/-
The Liouville measure of the classes of a family of tuples.
-/
import Canon.Lemmas.WittenVolume.SU2Goldman
import Canon.Lemmas.WittenVolume.SU2Orbits

/-!
# The Liouville measure in a parametrisation by tuples

A smooth family of tuples in `SU(2)` with product of commutators `1`, with two entries that do not
commute and with distinct orbits, parametrises classes of irreducible representations; the
Liouville measure is the square root of the determinant of the cup product matrix of its right
derivatives, over `(4 π²) ^ (3 g - 3)`.

## Main statements

* `SU2Rep.IsStandardGenerators.map_toOrbit_liouvilleMeasure_image`
-/

open Matrix MeasureTheory Filter Topology WittenVolume SymplecticVolume
open scoped ENNReal ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace SU2Rep


attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2
attribute [local instance] homTopology

/-- An entry of a matrix as a continuous linear map. -/
def entryCLM (p q : Fin 2) : (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M p q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
  [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
  [MeasurableSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ))]
  [BorelSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ))]

/-- **The Liouville measure in a parametrisation by tuples.** -/
theorem IsStandardGenerators.map_toOrbit_liouvilleMeasure_image (hab : IsStandardGenerators a b)
    {V : Set (Fin (6 * g - 6) → ℝ)} (hV : IsOpen V)
    {y : (Fin (6 * g - 6) → ℝ) → Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)}
    (hy : ∀ i, ContDiffOn ℝ ∞ (fun u => (y u i : (Matrix (Fin 2) (Fin 2) ℂ))) V)
    (hrel : ∀ u ∈ V, relator (y u) g = 1)
    (hirr : ∀ u ∈ V, ∃ p q, y u p * y u q ≠ y u q * y u p)
    (hinj : Set.InjOn (fun u => conjOrbit (y u)) V) {D : (Fin (6 * g - 6) → ℝ) → ℝ}
    (hD : ∀ u ∈ V, ∃ H : Matrix ((Fin g × Fin 2) × Fin 3) (Fin (6 * g - 6)) ℝ,
      (∀ i k, fderiv ℝ (fun u' => (y u' i : (Matrix (Fin 2) (Fin 2) ℂ))) u (Pi.single k 1) =
        ofCoordCLM su2Basis (fun c => H (i, c) k) * (y u i : (Matrix (Fin 2) (Fin 2) ℂ))) ∧
      D u = Real.sqrt |(Hᵀ * cupMatrix
        (fun p => adMatrix mem_su2_iff_mem_lieAlgebra su2Basis (y u p)) * H).det|)
    {W : Set (Fin (6 * g - 6) → ℝ)} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    (liouvilleMeasure g Γ).map (toOrbit a b) ((fun u => conjOrbit (y u)) '' W) =
      ∫⁻ u in W, ENNReal.ofReal (D u / (4 * Real.pi ^ 2) ^ (3 * g - 3)) := by
  set L := EuclideanSpace.equiv (Fin (6 * g - 6)) ℝ with hL
  set B : EuclideanSpace ℝ (Fin (6 * g - 6)) → Fin g ⊕ Fin g → (specialUnitaryGroup (Fin 2) ℂ) :=
    fun x => Sum.elim (fun j => y (L x) (j, 0)) fun j => y (L x) (j, 1) with hB
  set ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* (specialUnitaryGroup (Fin 2) ℂ) := fun x =>
      hab.homOfTuple (B x) with hρ
  have hBrel : ∀ x ∈ L ⁻¹' V, FreeGroup.lift (B x) (commutatorProd
      (fun j : Fin g => FreeGroup.of (Sum.inl j)) (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)
      = 1 := fun x hx => by
    rw [map_commutatorProd]
    simp only [FreeGroup.lift_apply_of, hB, Sum.elim_inl, Sum.elim_inr]
    exact hrel _ hx
  have hval : ∀ x ∈ L ⁻¹' V, ∀ w, ρ x (FreeGroup.lift (Sum.elim a b) w) = FreeGroup.lift (B x) w :=
    fun x hx w => hab.homOfTuple_apply (hBrel x hx) w
  have hgen : ∀ x ∈ L ⁻¹' V, generatorTuple a b (ρ x) = y (L x) := fun x hx => funext fun p => by
    obtain ⟨j, i⟩ := p
    have h₀ := hval x hx (FreeGroup.of (Sum.inl j))
    have h₁ := hval x hx (FreeGroup.of (Sum.inr j))
    simp only [FreeGroup.lift_apply_of, hB, Sum.elim_inl, Sum.elim_inr] at h₀ h₁
    fin_cases i
    exacts [h₀, h₁]
  have hsmooth : ∀ (γ : Γ) (p q : Fin 2),
      ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) (L ⁻¹' V) := by
    intro γ p q
    obtain ⟨w, rfl⟩ := hab.1 γ
    refine ContDiffOn.congr (f := fun x => (FreeGroup.lift (B x) w).1 p q) ?_
      fun x hx => by rw [hval x hx]
    induction w using FreeGroup.induction_on generalizing p q with
    | C1 =>
      simp only [map_one]
      exact contDiffOn_const
    | of k =>
      simp only [FreeGroup.lift_apply_of]
      have h : ∀ i, ContDiffOn ℝ ∞ (fun x => (y (L x) i).1 p q) (L ⁻¹' V) := fun i =>
        ((entryCLM p q).contDiff.comp_contDiffOn (hy i)).comp L.contDiff.contDiffOn fun _ h => h
      rcases k with j | j
      exacts [h (j, 0), h (j, 1)]
    | inv_of k ih =>
      simp only [map_inv]
      exact contDiffOn_su2_inv ih p q
    | mul v w hv hw =>
      simp only [map_mul]
      exact contDiffOn_su2_mul hv hw p q
  have hirr' : ∀ x ∈ L ⁻¹' V, RepSpace.mk (ρ x) ∈ irreducibleLocus Γ := fun x hx =>
    (hab.mk_mem_irreducibleLocus_iff_generatorTuple _).2 (by rw [hgen x hx]; exact hirr _ hx)
  have hinj' : Set.InjOn (fun x => RepSpace.mk (ρ x)) (L ⁻¹' V) := fun x hx x' hx' h => by
    refine L.injective (hinj hx hx' ?_)
    have h' := congrArg (toOrbit a b) h
    simp only [← hgen x hx, ← hgen x' hx']
    exact h'
  have hset : toOrbit a b ⁻¹' ((fun u => conjOrbit (y u)) '' W) =
      {c | ∃ x ∈ L ⁻¹' W, c = RepSpace.mk (ρ x)} := by
    ext c
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨L.symm u, by simpa using hu, hab.isClosedEmbedding_toOrbit.injective ?_⟩
      show _ = conjOrbit (generatorTuple a b (ρ (L.symm u)))
      rw [hgen _ (by simpa using hWV hu), L.apply_symm_apply]
      exact h.symm
    · rintro ⟨x, hx, rfl⟩
      exact ⟨L x, hx, by
        show conjOrbit (y (L x)) = conjOrbit (generatorTuple a b (ρ x))
        rw [hgen x (hWV hx)]⟩
  rw [hab.isClosedEmbedding_toOrbit.measurableEmbedding.map_apply, hset,
    hab.liouvilleMeasure_family (hV.preimage L.continuous) hsmooth
      (fun x hx => mk_mem_irreducibleLocus_iff.1 (hirr' x hx)) hinj'
      (Set.preimage_mono hWV) (hW.preimage L.continuous.measurable)]
  have hLp : MeasurePreserving L := PiLp.volume_preserving_ofLp _
  rw [← hLp.setLIntegral_comp_preimage_emb L.toHomeomorph.measurableEmbedding]
  refine setLIntegral_congr_fun (hW.preimage L.continuous.measurable) fun x hx => ?_
  have hxV : x ∈ L ⁻¹' V := hWV hx
  obtain ⟨H, hH, hDH⟩ := hD _ (hWV hx)
  congr 2
  have hdiff : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun z => (ρ z γ).1 p q) x :=
    fun γ p q => ((hsmooth γ p q).contDiffAt
      ((hV.preimage L.continuous).mem_nhds hxV)).differentiableAt (by simp)
  rw [← symplecticDensity_eq_familyDensity hab ρ x
    (fun k => ⟨tangentCocycle ρ x k, tangentCocycle_mem_cocycles ρ hdiff k⟩) fun _ => rfl,
    symplecticDensity_eq_cupMatrix hab _ _ H ?_, hDH]
  · congr 6
    funext p
    rw [← hgen x hxV]
    obtain ⟨j, i⟩ := p
    fin_cases i <;> rfl
  intro k p
  have hp : ∀ z ∈ L ⁻¹' V, ρ z (generatorAt a b p) = y (L z) p := fun z hz => by
    obtain ⟨j, i⟩ := p
    rw [← hgen z hz]
    fin_cases i <;> rfl
  show (Matrix.of fun r s => fderiv ℝ (fun z => (ρ z (generatorAt a b p)).1 r s) x
    (EuclideanSpace.single k 1)) * (ρ x (generatorAt a b p))⁻¹.1 = _
  have hder : (Matrix.of fun r s => fderiv ℝ (fun z => (ρ z (generatorAt a b p)).1 r s) x
      (EuclideanSpace.single k 1)) = fderiv ℝ (fun u => (y u p : (Matrix (Fin 2) (Fin 2) ℂ))) (L x)
          (Pi.single k 1) := by
    ext r s
    rw [of_apply]
    have heq : (fun z => (ρ z (generatorAt a b p)).1 r s) =ᶠ[𝓝 x]
        fun z => entryCLM r s (y (L z) p : (Matrix (Fin 2) (Fin 2) ℂ)) := by
      filter_upwards [(hV.preimage L.continuous).mem_nhds hxV] with z hz
      rw [hp z hz]
      rfl
    have hd : DifferentiableAt ℝ (fun u => (y u p : (Matrix (Fin 2) (Fin 2) ℂ))) (L x) :=
      ((hy p).contDiffAt (hV.mem_nhds hxV)).differentiableAt (by simp)
    rw [heq.fderiv_eq, show fderiv ℝ (fun z => entryCLM r s (y (L z) p :
        (Matrix (Fin 2) (Fin 2) ℂ))) x =
      (entryCLM r s).comp ((fderiv ℝ (fun u => (y u p : (Matrix (Fin 2) (Fin 2) ℂ))) (L x)).comp
          L.toContinuousLinearMap)
      from ((entryCLM r s).hasFDerivAt.comp x (hd.hasFDerivAt.comp x L.hasFDerivAt)).fderiv]
    rfl
  rw [hder, hH p k, hp x hxV, Matrix.mul_assoc, ← Submonoid.coe_mul, mul_inv_cancel,
    Submonoid.coe_one, Matrix.mul_one]

end SU2Rep
