/-
Straightening the shadows of the two cores through a crossing of a diagram.
-/
import Canon.Lemmas.Skein.Shadow.FibreMap
import Canon.Lemmas.Diagram.LatticeStraighten

/-!
# Straight shadows at a crossing

A diagram of a framed link of the thickened torus, in the coordinates of the universal cover
(`Skein.Shadow.IsDiagram`), is moved by an isotopy of the plane of the shadows which commutes
with the integer translations, so that afterwards the shadows of the two cores through a given
crossing are straight near the crossing.  The heights are not changed.

## Main results

* `Skein.Shadow.exists_isDiagram_straight`: the straightened diagram, isotopic to the given one
  and with the same number of crossings.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace Shadow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The shadow of the velocity of a curve is the velocity of its shadow. -/
theorem deriv_shadow_comp {c : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hc : DifferentiableAt ℝ c s) :
    deriv (fun x => shadow (c x)) s = shadow (deriv c s) :=
  (shadow.hasFDerivAt.comp_hasDerivAt s hc.hasDerivAt).deriv

/-- A diffeomorphism of the plane commuting with the integer translations, acting on the
shadows and keeping the heights, is a fibred diffeomorphism commuting with the lattice. -/
theorem isFibreData_of_diffeomorph (ψ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ))
    (hψ : ∀ (x : ℝ × ℝ) (k l : ℤ), ψ (x + ((k : ℝ), (l : ℝ))) = ψ x + ((k : ℝ), (l : ℝ))) :
    IsFibreData ψ ψ.symm (fun _ => 1) fun _ => 0 where
  smooth := ψ.contDiff
  smooth_inv := ψ.symm.contDiff
  left_inv := ψ.symm_apply_apply
  right_inv := ψ.apply_symm_apply
  equivariant := hψ
  smooth_scale := contDiff_const
  smooth_shift := contDiff_const
  periodic_scale := fun _ _ _ => rfl
  periodic_shift := fun _ _ _ => rfl
  pos := fun _ => one_pos

/-- **Straight shadows at a crossing.**  A diagram is isotopic to a diagram with the same
heights and the same number of crossings in which the shadows of the two cores through a given
crossing are straight near the crossing. -/
theorem exists_isDiagram_straight [T2Space M] [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}
    (hπ : IsLatticeCover I π gridLattice) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsDiagram b) {i₁ i₂ : Fin n} {s₁ s₂ : ℝ}
    (hsame : SameShadow (b i₁ (s₁, 0)) (b i₂ (s₂, 0)))
    (hne : b i₁ (s₁, 0) 2 ≠ b i₂ (s₂, 0) 2) :
    ∃ (b₁ : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (hb₁ : IsDiagram b₁) (u₀ v₀ : ℝ × ℝ)
      (ρ : ℝ), 0 < ρ ∧ det u₀ v₀ ≠ 0 ∧
      (hπ.link hb.isBandFamilyMod).IsotopicB (hπ.link hb₁.isBandFamilyMod) ∧
      (crossingSet fun i s => b₁ i (s, 0)).ncard = (crossingSet fun i s => b i (s, 0)).ncard ∧
      (∀ i q, b₁ i q 2 = b i q 2) ∧ SameShadow (b₁ i₁ (s₁, 0)) (b₁ i₂ (s₂, 0)) ∧
      (∀ τ, |τ| ≤ ρ → shadow (b₁ i₁ (s₁ + τ, 0)) = shadow (b₁ i₁ (s₁, 0)) + τ • u₀) ∧
      ∀ τ, |τ| ≤ ρ → shadow (b₁ i₂ (s₂ + τ, 0)) = shadow (b₁ i₂ (s₂, 0)) + τ • v₀ := by
  have hcore : ∀ i, ContDiff ℝ ∞ fun s : ℝ => b i (s, 0) := fun i =>
    (hb.isBandFamilyMod.1 i).comp (contDiff_id.prodMk contDiff_const)
  have hγ : ∀ i, ContDiff ℝ ∞ fun s : ℝ => shadow (b i (s, 0)) := fun i =>
    shadow.contDiff.comp (hcore i)
  have hγd : ∀ i s, deriv (fun x : ℝ => shadow (b i (x, 0))) s =
      shadow (deriv (fun x : ℝ => b i (x, 0)) s) := fun i s =>
    deriv_shadow_comp ((hcore i).differentiable (by simp) s)
  obtain ⟨k, l, hkl⟩ := sameShadow_iff.1 hsame
  have hdet : (deriv (fun x : ℝ => shadow (b i₁ (x, 0))) s₁).1 *
      (deriv (fun x : ℝ => shadow (b i₂ (x, 0))) s₂).2 -
      (deriv (fun x : ℝ => shadow (b i₁ (x, 0))) s₁).2 *
      (deriv (fun x : ℝ => shadow (b i₂ (x, 0))) s₂).1 ≠ 0 := by
    rw [hγd, hγd]
    exact hb.regular.transverse i₁ i₂ s₁ s₂ hsame hne
  obtain ⟨ρ, ψ, hρ, hψ, hψ0, hψe, -, hst₁, hst₂⟩ :=
    SmoothPerturbation.exists_equivariant_family_straighten (hγ i₁) (hγ i₂)
      (s₁ := s₁) (s₂ := s₂) (m := k) (n := l) hkl hdet (r := 1 / 4) (by norm_num) (by norm_num)
  have hfd : ∀ u, IsFibreData (ψ u) (ψ u).symm (fun _ => 1) fun _ => 0 := fun u =>
    isFibreData_of_diffeomorph (ψ u) (hψe u)
  have hid : ∀ p : EuclideanSpace ℝ (Fin 3), fibreMap (ψ 0) (fun _ => 1) (fun _ => 0) p = p := by
    intro p
    refine eq_of_shadow_eq_of_apply_two_eq ?_ ?_
    · rw [shadow_fibreMap, hψ0]
      rfl
    · rw [fibreMap_apply_two, one_mul, add_zero]
  have hb₁ : IsDiagram fun i p => fibreMap (ψ 1) (fun _ => 1) (fun _ => 0) (b i p) :=
    (hfd 1).isDiagram hb
  have hz₁ := hst₁ 0 (by rw [abs_zero]; exact hρ.le)
  have hz₂ := hst₂ 0 (by rw [abs_zero]; exact hρ.le)
  rw [add_zero, zero_smul, add_zero] at hz₁ hz₂
  refine ⟨_, hb₁, deriv (fun x : ℝ => shadow (b i₁ (x, 0))) s₁,
    deriv (fun x : ℝ => shadow (b i₂ (x, 0))) s₂, ρ, hρ, hdet, ?_, ?_, fun i q => ?_,
    (hfd 1).sameShadow_iff.2 hsame, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · exact (bandIsotopic_fibreMap hπ (Ψ := fun u => ψ u) (Ψ' := fun u => (ψ u).symm)
      (A := fun _ _ => 1) (B := fun _ _ => 0) hψ contDiff_const contDiff_const
      (fun u _ => hfd u) hid hb.isBandFamilyMod hb₁.isBandFamilyMod).isotopic
  · exact (hfd 1).ncard_crossingSet fun i s => b i (s, 0)
  · rw [fibreMap_apply_two, one_mul, add_zero]
  · rw [shadow_fibreMap, shadow_fibreMap, hst₁ τ hτ, hz₁]
  · rw [shadow_fibreMap, shadow_fibreMap, hst₂ τ hτ, hz₂]

end Shadow

end Skein
