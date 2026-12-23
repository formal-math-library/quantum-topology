/-
The reducible meetings of two maps of representations, and their characters.
-/
import Canon.Lemmas.Walker.Perturbation.CentralMoved
import Canon.Lemmas.Walker.WallCrossing.AbelianMeeting
import Canon.Lemmas.Walker.WallCrossing.AngleMatrix
import Canon.Lemmas.Walker.WallCrossing.CommonIsotopy

/-!
# The reducible meetings of two maps

Let `f` and `h` be injective maps from the representations of two free groups to those of a surface
group, which commute with conjugation, and let a stratified isotopy move the image of `f`.  The
reducible meetings are, up to conjugation, the abelian representations of the common characters.

## Main results

* `ComparisonTheorems.Walker.eq_or_eq_inv_of_conj_abelianRep`: conjugate abelian representations.
* `ComparisonTheorems.Walker.meetCleanly_isotopy_iff`: clean meetings during the isotopy.
* `ComparisonTheorems.Walker.exists_conj_eq_abelianRep_of_meeting`: the reducible meetings.
* `ComparisonTheorems.Walker.isCleanPair_isotopy_of_meetCleanly`
-/

open Matrix SU2Rep Set Function
open scoped ContDiff

namespace ComparisonTheorems.Walker

variable {g : ℕ} {κ Γ G G₁ G₂ : Type*} [Group Γ] [Group G] [Group G₁] [Group G₂]

/-- The characters of conjugate abelian representations agree up to inversion. -/
theorem eq_or_eq_inv_of_conj_abelianRep {χ ψ : Γ →* Circle} {k : specialUnitaryGroup (Fin 2) ℂ}
    (h : SU2Rep.conj k (abelianRep χ) = abelianRep ψ) : ψ = χ ∨ ψ = χ⁻¹ := by
  by_cases hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1
  · refine Or.inl (abelianRep_injective (h.symm.trans (MonoidHom.ext fun γ => ?_)))
    exact mul_inv_eq_iff_eq_mul.2 (Subtype.ext (coe_abelianRep_mul_comm hχ γ k.1).symm)
  obtain ⟨n1, n2, n3⟩ := su2_normal_form k
  have h1 : ∀ γ, (k.1 * (abelianRep χ γ).1 * star k.1) = (abelianRep ψ γ).1 := fun γ =>
    congrArg Subtype.val (DFunLike.congr_fun h γ)
  have h00 : ∀ γ, k.1 0 0 * χ γ * star (k.1 0 0) + k.1 0 1 * (χ γ : ℂ)⁻¹ * star (k.1 0 1) =
      ψ γ := fun γ => by
    have := congrFun (congrFun (h1 γ) 0) 0
    simpa [abelianRep, Gauge.coe_torusSU2, Matrix.mul_apply, Fin.sum_univ_two] using this
  push Not at hχ
  obtain ⟨γ₀, hγ₀⟩ := hχ
  have h01 : k.1 0 0 * k.1 0 1 * ((χ γ₀ : ℂ)⁻¹ - χ γ₀) = 0 := by
    have := congrFun (congrFun (h1 γ₀) 0) 1
    simp [abelianRep, Gauge.coe_torusSU2, Matrix.mul_apply, Fin.sum_univ_two, n1, n2] at this
    linear_combination this
  have h2 : (χ γ₀ : ℂ)⁻¹ - χ γ₀ ≠ 0 := fun h => hγ₀ (by
    rw [sq, ← inv_mul_cancel₀ (Circle.coe_ne_zero (χ γ₀)), sub_eq_zero.1 h])
  have h3 : ∀ z : ℂ, Complex.normSq z = 1 → z * star z = 1 := fun z hz => by
    rw [Complex.star_def, Complex.mul_conj, hz, Complex.ofReal_one]
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h01).resolve_right h2) with h0 | h0
  · refine Or.inr (MonoidHom.ext fun γ => Circle.ext ?_)
    rw [h0, map_zero, zero_add] at n3
    rw [← h00, h0, MonoidHom.inv_apply, Circle.coe_inv]
    linear_combination (χ γ : ℂ)⁻¹ * h3 _ n3
  · refine Or.inl (MonoidHom.ext fun γ => Circle.ext ?_)
    rw [h0, map_zero, add_zero] at n3
    rw [← h00, h0]
    linear_combination (χ γ : ℂ) * h3 _ n3

/-- A smooth family of maps of representations at one time. -/
theorem exists_contDiff_of_family
    {f : ℝ → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (E : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ E ∧ ∀ t σ, E (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    (t : ℝ) (γ : Γ) : ∃ (k : ℕ) (δ : Fin k → G)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q := by
  obtain ⟨k, δ, E, hE, h⟩ := hf γ
  exact ⟨k, δ, fun z => E (t, z), hE.comp (contDiff_const.prodMk contDiff_id), h t⟩

variable {f : (G₁ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {h : (G₂ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
  {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- A map with a left inverse on a basis is injective. -/
theorem injective_of_leftInverse
    {f : (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {ι : Type*} {x : FreeGroupBasis ι G} (hl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ (x i)).1 p q) : Injective f :=
  fun σ σ' h => x.ext_hom _ _ fun i => by
    obtain ⟨k, δ, L, -, hL⟩ := hl i
    exact Subtype.ext ((hL σ).symm.trans (by rw [h, hL]))

/-- **Clean meetings during an isotopy** are the same for the normal vectors of the images and for
curves, if the common matrix of the angles is invertible. -/
theorem meetCleanly_isotopy_iff (hΦ : IsStratifiedIsotopy Φ) (t : ℝ)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ))
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    (hfl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ (x₁ i)).1 p q)
    (hhl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ τ, L (fun l p q => (h τ (δ l)).1 p q) = fun p q => (τ (x₂ i)).1 p q)
    {α : G₁ →* Circle} {β : G₂ →* Circle} {χ : Γ →* Circle} (hα : f (abelianRep α) = abelianRep χ)
    (hβ : h (abelianRep β) = abelianRep χ) {y : Fin g × Fin 2 → Γ}
    {D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ}
    (hD₁ : HasAngleMatrix y f x₁ (abelianRep α) (of fun p j => D p (sides g (Sum.inl j))))
    (hD₂ : HasAngleMatrix y h x₂ (abelianRep β) (of fun p j => -D p (sides g (Sum.inr j))))
    (hD : D.det ≠ 0) : MeetCleanly (Φ t '' range f) (range h) χ ↔
      IsCleanPair (fun σ => Φ t (f σ)) h (abelianRep α) (abelianRep β) := by
  have hf' := exists_contDiff_of_family (hΦ.smooth.comp_smoothFamily (smoothFamily_const hf)) t
  rw [← Set.range_comp]
  exact meetCleanly_iff_isCleanPair hf' hh (fun k σ => by rw [hfc, hΦ.map_conj]) hhc x₁ x₂
    (fun i => hΦ.exists_leftInverse t (hfl i)) hhl
    ((congrArg (Φ t) hα).trans (hΦ.map_reducible t (not_isIrreducible_abelianRep χ))) hβ
    fun σ τ Y₁ Y₂ X hσ hτ hY₁ hY₂ hX₁ hX₂ hd₁ hd₂ =>
      HasAngleMatrix.eq_zero hf' hh (hD₁.isotopy hΦ t hf hfc hα) hD₂ hD hσ hτ hY₁ hY₂ hX₁ hX₂ hd₁
        hd₂

/-- **The reducible meetings** are conjugate to the abelian representations of the common
characters. -/
theorem exists_conj_eq_abelianRep_of_meeting (hΦ : IsStratifiedIsotopy Φ)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ)) (hfi : Injective f)
    (hhi : Injective h) {χ : κ → Γ →* Circle} {α : κ → G₁ →* Circle} {β : κ → G₂ →* Circle}
    (hα : ∀ k, f (abelianRep (α k)) = abelianRep (χ k))
    (hβ : ∀ k, h (abelianRep (β k)) = abelianRep (χ k))
    (hA : ∀ χ', abelianRep χ' ∈ range f → abelianRep χ' ∈ range h → χ' ∈ range χ) {t : ℝ}
    {ρ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {ψ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hm : Φ t (f ρ) = h ψ) (hr : ¬IsIrreducible ρ) :
    ∃ k u, SU2Rep.conj u ρ = abelianRep (α k) ∧ SU2Rep.conj u ψ = abelianRep (β k) := by
  obtain ⟨u, α', β', χ', h1, h2, h3, h4⟩ := exists_abelianRep_of_meeting
    (f := fun σ => Φ t (f σ)) (fun k σ => by rw [hfc, hΦ.map_conj]) hhc hhi hm hr
  have h5 : f (abelianRep α') = abelianRep χ' := (Φ t).injective
    (h3.trans (hΦ.map_reducible t (not_isIrreducible_abelianRep χ')).symm)
  obtain ⟨k, rfl⟩ := hA χ' ⟨_, h5⟩ ⟨_, h4⟩
  exact ⟨k, u, hfi (by rw [h1, h5, hα]), hhi (by rw [h2, h4, hβ])⟩

/-- **Clean meetings at all common characters make all reducible meetings clean.** -/
theorem isCleanPair_isotopy_of_meetCleanly (hΦ : IsStratifiedIsotopy Φ) {t : ℝ}
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₁)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ σ, E (fun i p q => (σ (δ i)).1 p q) = fun p q => (f σ γ).1 p q)
    (hh : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G₂)
      (E : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ E ∧
        ∀ τ, E (fun i p q => (τ (δ i)).1 p q) = fun p q => (h τ γ).1 p q)
    (hfc : ∀ k σ, f (SU2Rep.conj k σ) = SU2Rep.conj k (f σ))
    (hhc : ∀ k τ, h (SU2Rep.conj k τ) = SU2Rep.conj k (h τ))
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    (hfl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ σ, L (fun l p q => (f σ (δ l)).1 p q) = fun p q => (σ (x₁ i)).1 p q)
    (hhl : ∀ i, ∃ (k : ℕ) (δ : Fin k → Γ)
      (L : (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ L ∧
        ∀ τ, L (fun l p q => (h τ (δ l)).1 p q) = fun p q => (τ (x₂ i)).1 p q)
    {χ : κ → Γ →* Circle} {α : κ → G₁ →* Circle} {β : κ → G₂ →* Circle}
    (hα : ∀ k, f (abelianRep (α k)) = abelianRep (χ k))
    (hβ : ∀ k, h (abelianRep (β k)) = abelianRep (χ k))
    (hA : ∀ χ', abelianRep χ' ∈ range f → abelianRep χ' ∈ range h → χ' ∈ range χ)
    {y : Fin g × Fin 2 → Γ} (hD : ∀ k, ∃ D : Matrix (Fin g × Fin 2) (Fin g × Fin 2) ℝ,
      HasAngleMatrix y f x₁ (abelianRep (α k)) (of fun p j => D p (sides g (Sum.inl j))) ∧
      HasAngleMatrix y h x₂ (abelianRep (β k)) (of fun p j => -D p (sides g (Sum.inr j))) ∧
      D.det ≠ 0)
    (hc : ∀ k, MeetCleanly (Φ t '' range f) (range h) (χ k))
    {ρ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {ψ : G₂ →* specialUnitaryGroup (Fin 2) ℂ}
    (hm : Φ t (f ρ) = h ψ) (hr : ¬IsIrreducible ρ) : IsCleanPair (fun σ => Φ t (f σ)) h ρ ψ := by
  obtain ⟨k, u, hu₁, hu₂⟩ := exists_conj_eq_abelianRep_of_meeting hΦ hfc hhc
    (injective_of_leftInverse hfl) (injective_of_leftInverse hhl) hα hβ hA hm hr
  obtain ⟨D, hD₁, hD₂, hD⟩ := hD k
  have h1 := (meetCleanly_isotopy_iff hΦ t hf hh hfc hhc hfl hhl (hα k) (hβ k) hD₁ hD₂ hD).1 (hc k)
  rw [← hu₁, ← hu₂] at h1
  have h2 := h1.conj (fun k σ => by rw [hfc, hΦ.map_conj]) hhc u⁻¹
  rwa [conj_inv_conj, conj_inv_conj] at h2

end ComparisonTheorems.Walker
