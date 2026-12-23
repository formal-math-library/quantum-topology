/-
The exchange for two isotopies of the representations of one handlebody.
-/
import Canon.Lemmas.Walker.Exchange.Number
import Canon.Lemmas.Walker.Perturbation.CentralMoved
import Canon.Lemmas.Walker.WallCrossing.AngleSign

/-!
# Two isotopies of the representations of one handlebody

Two stratified isotopies of the representations of a surface group move those that extend over the
first of two handlebodies.  The intersection number with those that extend over the second one,
corrected by the arguments of the normal vectors at the common abelian representations, is the same
after the first isotopy and after the second one.

## Main result

* `ComparisonTheorems.Walker.sub_sum_meetingAngle_eq`
-/

open Function Matrix Set SU2Rep
open scoped ContDiff Manifold Real

noncomputable section

namespace ComparisonTheorems.Walker

open Casson.IsCassonOrientation

variable {g m : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁] [Group G₂]

/-- **Two isotopies of the representations of one handlebody.**  The matrix `V k (t, s)` is that of
the normal vectors at the `k`-th common character after the first isotopy until the time `1 - t`,
the second one until the time `t` and the twists until the times `s`. -/
theorem sub_sum_meetingAngle_eq [HasTraceCharts G₁ (3 * g - 3)]
    [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts Γ (6 * g - 6)]
    {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j₁ : Γ →* G₁} {j₂ : Γ →* G₂}
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    {B : FreeGroupBasis (Fin g ⊕ Fin g) F} (ha : evenTerms c = fun i => B (.inl i))
    (hb : oddTerms c = fun i => B (.inr i)) (hp : Surjective p)
    (hpc : IsStandardGenerators (p ∘ evenTerms c) (p ∘ oddTerms c))
    (hj₁ : Surjective j₁) (hj₂ : Surjective j₂)
    (hdet : 0 < (homologyMatrix c x₁ x₂ (j₁.comp p) (j₂.comp p)).det)
    {o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₁)}
    {o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (irreducibleLocus G₂)}
    {oS : Manifold.Orientation (𝓡 (6 * g - 6)) (irreducibleLocus Γ)}
    (ho₁ : IsPresentationOrientation x₁ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁)
    (ho₂ : IsPresentationOrientation x₂ (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₂)
    (hoS : IsSymplecticOrientation (p ∘ evenTerms c) (p ∘ oddTerms c) oS)
    {Φ Φ' : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} (hΦ : IsStratifiedIsotopy Φ)
    (hΦ' : IsStratifiedIsotopy Φ') {T : Fin m → HandleCurve Γ g}
    (hT : ∀ j, (T j).IsPositive (p ∘ evenTerms c) (p ∘ oddTerms c)) (hTd : IsDetecting T)
    {κ : Type*} [Fintype κ] {χ : κ → Γ →* Circle} (hχ : Injective χ) {α : κ → G₁ →* Circle}
    {β : κ → G₂ →* Circle} (hα : ∀ k, (α k).comp j₁ = χ k) (hβ : ∀ k, (β k).comp j₂ = χ k)
    (hall : ∀ (η : Γ →* Circle) (σ : G₁ →* specialUnitaryGroup (Fin 2) ℂ)
      (τ : G₂ →* specialUnitaryGroup (Fin 2) ℂ), σ.comp j₁ = abelianRep η →
        τ.comp j₂ = abelianRep η → ∃ k, χ k = η)
    {v : κ → Additive F →+ ℝ} (hv : ∀ k, (χ k).comp p = character (v k))
    {V : κ → C(ℝ × (Fin m → ℝ), unitaryGroup (Fin g) ℂ)} {W : κ → unitaryGroup (Fin g) ℂ}
    (hV : ∀ k q, HasMatrix (evenTerms c) (oddTerms c) (v k) (V k q).1 (normalVectors
      (movedRestrictions p j₁ (twistProd T q.2 * (Φ' q.1 * Φ (1 - q.1)))) (character (v k))))
    (hW : ∀ k, HasMatrix (evenTerms c) (oddTerms c) (v k) (W k).1
      (normalVectors (movedRestrictions p j₂ id) (character (v k))))
    {A : κ → C(ℝ × (Fin m → ℝ), ℝ)} (hA : ∀ k q, unitaryDet (V k q) = Circle.exp (2 * π * A k q))
    {r₁ r₁' : irreducibleLocus G₁ → irreducibleLocus Γ}
    {r₂ : irreducibleLocus G₂ → irreducibleLocus Γ} (hr₁ : IsMovedRestriction j₁ (Φ 1) r₁)
    (hr₁' : IsMovedRestriction j₁ (Φ' 1) r₁') (hr₂ : IsMovedRestriction j₂ id r₂)
    (hcl : ∀ k, MeetCleanly (movedRestrictions p j₁ (Φ 1)) (movedRestrictions p j₂ id)
      (character (v k)))
    (hcl' : ∀ k, MeetCleanly (movedRestrictions p j₁ (Φ' 1)) (movedRestrictions p j₂ id)
      (character (v k))) :
    (compactIntersectionNumber o₁ o₂ oS r₁ r₂ : ℝ) - (∑ k, (A k (0, 0) -
        meetingAngle (evenTerms c) (oddTerms c) (v k)
          (normalVectors (movedRestrictions p j₁ (Φ 1)) (character (v k)))
          (normalVectors (movedRestrictions p j₂ id) (character (v k))))) / 2 =
      compactIntersectionNumber o₁ o₂ oS r₁' r₂ - (∑ k, (A k (1, 0) -
        meetingAngle (evenTerms c) (oddTerms c) (v k)
          (normalVectors (movedRestrictions p j₁ (Φ' 1)) (character (v k)))
          (normalVectors (movedRestrictions p j₂ id) (character (v k))))) / 2 := by
  let φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ) := fun t => Φ' t * Φ (1 - t)
  have hφ : IsStratifiedFamily φ := hΦ'.isStratifiedFamily.mul
    (hΦ.isStratifiedFamily.reparam (contDiff_const.sub contDiff_id))
  let f : ℝ → (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ :=
    fun t σ => φ t (σ.comp j₁)
  let h : ℝ → (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ :=
    fun _ τ => τ.comp j₂
  have hmove : ∀ t (s : Fin m → ℝ), movedRestrictions p j₁ (twistProd T s * (Φ' t * Φ (1 - t))) =
      (fun ρ => ρ.comp p) '' (twistProd T s '' range (f t)) := fun t s => by
    rw [← range_comp, ← range_comp]
    rfl
  have hQ₂ : movedRestrictions p j₂ id = (fun ρ => ρ.comp p) '' range (h 0) := by
    rw [← range_comp]
    rfl
  have hT0 : twistProd T (0 : Fin m → ℝ) = 1 := (congrArg (twistProd T)
    (funext fun _ => (zero_mul _).symm)).trans (isStratifiedIsotopy_twistProd T 0).zero
  have hφ₀ : twistProd T (0 : Fin m → ℝ) * (Φ' 0 * Φ (1 - 0)) = Φ 1 := by
    rw [hT0, hΦ'.zero, one_mul, one_mul, sub_zero]
  have hφ₁ : twistProd T (0 : Fin m → ℝ) * (Φ' 1 * Φ (1 - 1)) = Φ' 1 := by
    rw [hT0, sub_self, hΦ.zero, one_mul, mul_one]
  have hD : ∀ k, ∃ D : ℝ, unitaryDet (W k) = Circle.exp (2 * π * D) := fun k => by
    obtain ⟨r, hr⟩ := Circle.exp_surjective (unitaryDet (W k))
    exact ⟨r / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hr]⟩
  choose D hD using hD
  -- at each time the movement is the end of an isotopy
  have hΨ : ∀ t : ℝ, IsStratifiedIsotopy fun u => Φ' (u * t) * Φ (u * (1 - t)) := fun t =>
    (hΦ'.reparam (τ := fun u => u * t) (contDiff_id.mul contDiff_const) (zero_mul t)).mul
      (hΦ.reparam (τ := fun u => u * (1 - t)) (contDiff_id.mul contDiff_const) (zero_mul _))
  have hred : ∀ t σ, ¬SU2Rep.IsIrreducible σ → f t σ = σ.comp j₁ := fun t σ hσ =>
    hφ.map_reducible t _ (mt isIrreducible_of_comp hσ)
  have ex := compactIntersectionNumber_sub_sum_argument_eq ha hb hp hpc hT hTd x₁ x₂ ho₁ ho₂ hoS
    (f := f) (h := h) (fun γ => by
      obtain ⟨k, δ, E, hE, hEφ⟩ := hφ.smooth γ
      exact ⟨k, j₁ ∘ δ, E, hE, fun t σ => hEφ t (σ.comp j₁)⟩)
    (fun γ => ⟨1, fun _ => j₂ γ, fun z => z.2 0, (contDiff_apply ℝ _ _).comp contDiff_snd,
      fun _ _ => rfl⟩) (fun t k σ => hφ.map_conj t k (σ.comp j₁)) (fun _ _ _ => rfl)
    (fun t i => by
      obtain ⟨γ, hγ⟩ := hj₁ (x₁ i)
      obtain ⟨k, δ, E, hE, hEφ⟩ := hφ.smooth_symm γ
      refine ⟨k, δ, fun z => E (t, z), hE.comp (contDiff_const.prodMk contDiff_id), fun σ =>
        (hEφ t (φ t (σ.comp j₁))).trans ?_⟩
      rw [Equiv.symm_apply_apply, ← hγ]
      rfl)
    (fun _ i => by
      obtain ⟨γ, hγ⟩ := hj₂ (x₂ i)
      exact ⟨1, fun _ => γ, fun z => z 0, contDiff_apply ℝ _ _,
        fun τ => congrArg (fun g p q => (τ g).1 p q) hγ⟩) ordConnected_univ (χ := fun k _ => χ k)
    (α := fun k _ => α k) (β := fun k _ => β k)
    (fun k t => (hred t _ (not_isIrreducible_abelianRep _)).trans (congrArg abelianRep (hα k)))
    (fun k _ => congrArg abelianRep (hβ k)) (fun _ => hχ) (by
      rintro t η ⟨σ, hσ⟩ ⟨τ, hτ⟩
      exact hall η σ τ ((φ t).injective
        (hσ.trans (hφ.map_reducible t _ (not_isIrreducible_abelianRep η)).symm)) hτ)
    (fun k t => exists_angleMatrix_of_isPositiveBasis hdet (hred t) (fun _ _ => rfl)
      (by simp [abelianRep, Gauge.coe_torusSU2]) (by simp [abelianRep, Gauge.coe_torusSU2]))
    (fun k => by
      by_cases h : ∀ γ, (χ k γ : ℂ) ^ 2 = 1
      · exact .inl fun _ => h
      · exact .inr fun _ => not_forall.1 h) (fun k t hk => by
      have := meetCleanly_image_of_sq_eq_one (hΨ t) 1 x₁ x₂ hj₁ hj₂ (fun f₁ f₂ hf =>
        eq_zero_of_det_homologyMatrix_ne_zero hdet.ne' fun γ => hf (p γ)) hk
        ⟨abelianRep (α k), congrArg abelianRep (hα k)⟩
          ⟨abelianRep (β k), congrArg abelianRep (hβ k)⟩
      rwa [one_mul, one_mul, ← range_comp] at this)
    (v := fun k _ => v k) (fun k _ => hv k) (fun _ _ => continuous_const)
    (V := fun k => ⟨fun q => V k (q.1.1, q.2), by fun_prop⟩) (W := fun k => .const _ (W k))
    (fun k q => by
      rw [← hmove]
      exact hV k (q.1.1, q.2))
    (fun k _ => by
      have := hW k
      rwa [hQ₂] at this) (A := fun k => ⟨fun q => A k (q.1.1, q.2), by fun_prop⟩)
    (D := fun k => .const _ (D k)) (fun k q => hA k (q.1.1, q.2)) (fun k _ => hD k)
    (q := (⟨0, mem_univ _⟩, 0)) (q' := (⟨1, mem_univ _⟩, 0))
    (fun k => by
      rw [← meetCleanly_comp_iff hp, ← hmove, hφ₀, hv]
      have := hcl k
      rwa [hQ₂] at this)
    (fun k => by
      rw [← meetCleanly_comp_iff hp, ← hmove, hφ₁, hv]
      have := hcl' k
      rwa [hQ₂] at this) (R := r₁) (R' := r₁')
    (S := r₂) (S' := r₂)
    (fun σ hσ => (hr₁ σ hσ).trans (congrArg (fun φ => RepSpace.mk (φ (σ.comp j₁))) hφ₀.symm))
    (fun σ hσ => (hr₁' σ hσ).trans (congrArg (fun φ => RepSpace.mk (φ (σ.comp j₁))) hφ₁.symm))
    hr₂ hr₂
  have hm : ∀ k q, phase (1 - ((W k)⁻¹ * V k q).1) / π =
      meetingAngle (evenTerms c) (oddTerms c) (v k) _ _ := fun k q =>
    ((hV k q).meetingAngle_eq (hW k)).symm
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, hm, hφ₀, hφ₁,
    Finset.sum_sub_distrib] at ex ⊢
  linear_combination ex

end ComparisonTheorems.Walker

end
