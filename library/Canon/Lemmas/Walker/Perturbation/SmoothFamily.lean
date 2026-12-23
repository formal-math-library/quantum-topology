/-
Smooth families of maps of the space of SU(2)-representations of a group, and stratified isotopies.
-/
import Canon.Casson.Walker.Isotopy
import Canon.Lemmas.Walker.Perturbation.Curve

/-!
# Smooth families of maps of spaces of representations

Smoothness of a family of maps of `Hom(Γ, SU(2))` can be read on a finite family of generators of
`Γ`.  Smooth families compose, and so do isotopies compatible with the stratification; the time of
such an isotopy may be changed smoothly.

## Main results

* `ComparisonTheorems.Walker.isSmoothFamily_iff_of_surjective`: smoothness on generators.
* `ComparisonTheorems.Walker.IsStratifiedIsotopy.mul`, `ComparisonTheorems.Walker.IsStratifiedIsotopy.reparam`
-/

open Matrix
open scoped ContDiff ComplexConjugate

namespace ComparisonTheorems.Walker

variable {Γ : Type*} [Group Γ]

/-! ### Smooth families -/

variable {φ ψ : ℝ → (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The finitely many group elements that enter in a smooth family may be indexed by any finite
type. -/
theorem isSmoothFamily_of_fintype (h : ∀ γ : Γ, ∃ (κ : Type) (_ : Fintype κ) (δ : κ → Γ)
    (F : ℝ × (κ → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ), ContDiff ℝ ∞ F ∧
      ∀ t ρ, F (t, fun i p q => (ρ (δ i)).1 p q) = fun p q => (φ t ρ γ).1 p q) :
    IsSmoothFamily φ := by
  intro γ
  obtain ⟨κ, _, δ, F, hF, hφ⟩ := h γ
  let e := Fintype.equivFin κ
  refine ⟨Fintype.card κ, δ ∘ e.symm, fun z => F (z.1, fun i => z.2 (e i)), ?_, fun t ρ => ?_⟩
  · exact hF.comp (contDiff_fst.prodMk (contDiff_pi.2 fun i =>
      (contDiff_apply ℝ _ (e i)).comp contDiff_snd))
  · rw [← hφ]
    simp

/-- Smooth families compose. -/
theorem IsSmoothFamily.comp (hφ : IsSmoothFamily φ) (hψ : IsSmoothFamily ψ) :
    IsSmoothFamily fun t ρ => φ t (ψ t ρ) := by
  refine isSmoothFamily_of_fintype fun γ => ?_
  obtain ⟨k, δ, F, hF, hFφ⟩ := hφ γ
  choose l ε G hG hGψ using fun i => hψ (δ i)
  refine ⟨(i : Fin k) × Fin (l i), inferInstance, fun j => ε j.1 j.2,
    fun z => F (z.1, fun i => G i (z.1, fun j => z.2 ⟨i, j⟩)), ?_, fun t ρ => ?_⟩
  · exact hF.comp (contDiff_fst.prodMk (contDiff_pi.2 fun i => (hG i).comp
      (contDiff_fst.prodMk (contDiff_pi.2 fun j => (contDiff_apply ℝ _ _).comp contDiff_snd))))
  · simp only [hGψ, hFφ]

/-- The time of a smooth family may be changed smoothly. -/
theorem IsSmoothFamily.reparam (hφ : IsSmoothFamily φ) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) : IsSmoothFamily fun t => φ (τ t) := by
  intro γ
  obtain ⟨k, δ, F, hF, hFφ⟩ := hφ γ
  exact ⟨k, δ, fun z => F (τ z.1, z.2), hF.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd),
    fun t ρ => hFφ _ ρ⟩

/-- The constant family of the identity is smooth. -/
theorem isSmoothFamily_id :
    IsSmoothFamily fun (_ : ℝ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) => ρ :=
  fun γ => ⟨1, fun _ => γ, fun z => z.2 0, (contDiff_apply ℝ _ 0).comp contDiff_snd, fun _ _ => rfl⟩

/-- **Smoothness on generators.**  For a finite family `x` of generators of `Γ` a family of maps of
`Hom(Γ, SU(2))` is smooth exactly if the entries of the matrices `φ t ρ (x i)` are a smooth function
of `t` and of the entries of the matrices `ρ (x i)`. -/
theorem isSmoothFamily_iff_of_surjective {ι : Type} [Fintype ι] {x : ι → Γ}
    (hx : Function.Surjective (FreeGroup.lift x)) :
    IsSmoothFamily φ ↔ ∃ F : ℝ × (ι → Fin 2 → Fin 2 → ℂ) → ι → Fin 2 → Fin 2 → ℂ,
      ContDiff ℝ ∞ F ∧ ∀ t ρ, F (t, fun i p q => (ρ (x i)).1 p q) =
        fun i p q => (φ t ρ (x i)).1 p q := by
  have hlift : ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (w : FreeGroup ι),
      FreeGroup.lift (fun i => ρ (x i)) w = ρ (FreeGroup.lift x w) := fun ρ w =>
    DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun i => ρ (x i))
      (ρ.comp (FreeGroup.lift x)) fun i => by simp) w
  constructor
  · intro h
    choose k δ F hF hFφ using fun i => h (x i)
    choose w hw using fun i j => hx (δ i j)
    choose W hW hWu using fun i j => exists_contDiff_lift (w i j)
    refine ⟨fun z i => F i (z.1, fun j => W i j z.2), ?_, fun t ρ => ?_⟩
    · exact contDiff_pi.2 fun i => (hF i).comp (contDiff_fst.prodMk (contDiff_pi.2 fun j =>
        (hW i j).comp contDiff_snd))
    · funext i
      rw [← hFφ i t ρ]
      simp only [hWu i _ fun i => ρ (x i), hlift, hw]
  · rintro ⟨F, hF, hFφ⟩
    refine isSmoothFamily_of_fintype fun γ => ?_
    obtain ⟨w, rfl⟩ := hx γ
    obtain ⟨W, hW, hWu⟩ := exists_contDiff_lift w
    exact ⟨ι, inferInstance, x, fun z => W (F z), hW.comp hF, fun t ρ =>
      (congrArg W (hFφ t ρ)).trans ((hWu fun i => φ t ρ (x i)).trans (by rw [hlift]))⟩

/-! ### Stratified isotopies -/

namespace IsStratifiedIsotopy

variable {Φ Ψ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)}

/-- A stratified isotopy starts at the identity. -/
theorem zero (hΦ : IsStratifiedIsotopy Φ) : Φ 0 = 1 := hΦ.1

/-- A stratified isotopy is smooth. -/
theorem smooth (hΦ : IsStratifiedIsotopy Φ) : IsSmoothFamily fun t ρ => Φ t ρ := hΦ.2.1

/-- The inverse of a stratified isotopy is smooth. -/
theorem smooth_symm (hΦ : IsStratifiedIsotopy Φ) : IsSmoothFamily fun t ρ => (Φ t).symm ρ :=
  hΦ.2.2.1

/-- A stratified isotopy commutes with conjugation. -/
theorem map_conj (hΦ : IsStratifiedIsotopy Φ) (t : ℝ) (g : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : Φ t (SU2Rep.conj g ρ) = SU2Rep.conj g (Φ t ρ) :=
  hΦ.2.2.2.1 t g ρ

/-- A stratified isotopy fixes the reducible representations. -/
theorem map_reducible (hΦ : IsStratifiedIsotopy Φ) (t : ℝ) {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : ¬SU2Rep.IsIrreducible ρ) : Φ t ρ = ρ :=
  hΦ.2.2.2.2 t ρ hρ

/-- The constant isotopy of the identity. -/
theorem one : IsStratifiedIsotopy fun _ => (1 : Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)) :=
  ⟨rfl, isSmoothFamily_id, isSmoothFamily_id, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The inverses of a stratified isotopy form one. -/
theorem inv (hΦ : IsStratifiedIsotopy Φ) : IsStratifiedIsotopy fun t => (Φ t)⁻¹ := by
  refine ⟨by simp [hΦ.zero], hΦ.smooth_symm, hΦ.smooth, fun t g ρ => ?_, fun t ρ hρ => ?_⟩
  · rw [Equiv.Perm.inv_eq_iff_eq, hΦ.map_conj]
    exact congrArg _ ((Φ t).apply_symm_apply ρ).symm
  · rw [Equiv.Perm.inv_eq_iff_eq, hΦ.map_reducible t hρ]

/-- Stratified isotopies compose. -/
theorem mul (hΦ : IsStratifiedIsotopy Φ) (hΨ : IsStratifiedIsotopy Ψ) :
    IsStratifiedIsotopy fun t => Φ t * Ψ t := by
  refine ⟨by simp [hΦ.zero, hΨ.zero], hΦ.smooth.comp hΨ.smooth,
    hΨ.smooth_symm.comp hΦ.smooth_symm, fun t g ρ => ?_, fun t ρ hρ => ?_⟩
  · simp only [Equiv.Perm.mul_apply, hΨ.map_conj, hΦ.map_conj]
  · rw [Equiv.Perm.mul_apply, hΨ.map_reducible t hρ, hΦ.map_reducible t hρ]

/-- The time of a stratified isotopy may be changed by a smooth function that keeps `0`. -/
theorem reparam (hΦ : IsStratifiedIsotopy Φ) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h0 : τ 0 = 0) :
    IsStratifiedIsotopy fun t => Φ (τ t) :=
  ⟨(congrArg Φ h0).trans hΦ.zero, hΦ.smooth.reparam hτ, hΦ.smooth_symm.reparam hτ,
    fun _ => hΦ.map_conj _, fun _ _ => hΦ.map_reducible _⟩

end IsStratifiedIsotopy

end ComparisonTheorems.Walker
