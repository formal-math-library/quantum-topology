import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Coordinates
import Canon.StatementNotions.HolomorphicVolumeForm

/-!
# Holomorphic volume forms in all holomorphic coordinates

A holomorphic volume form of a complex threefold is a three-form that is `h dz ∧ ds ∧ dt` with a
holomorphic function `h` without zeros, whenever `z`, `s`, `t` are holomorphic coordinates on an
open set. The closed forms of type `(3, 0)` without zeros are the forms with this property, as the
coefficient of a form of type `(3, 0)` is holomorphic exactly if the form is closed.

* `StatementNotions.isHolomorphicVolumeForm_iff_forall_coordinates`: the equivalence on the resolved
  conifold.
-/

open ConifoldTransition Function Topology
open scoped ContDiff

namespace StatementNotions

open HolomorphicVolumeForm

variable {Ω : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ}

/-- The differential of a chart is injective. -/
private theorem injective_fderiv_chart {e e' : Fin 2 → ℂ} (h : e 0 * e' 1 - e 1 * e' 0 = 1)
    (y : Fin 3 → ℂ) : Injective (fderiv ℝ (chart e e') y) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => funext fun k => ?_
  have h1 : ∀ w : Fin 3 → Fin 3 → ℂ, w 0 = a → Matrix.det (Matrix.of w) = 0 := fun w hw => by
    rw [← holomorphicVolume_fderiv_chart h y, ← standardVolume_apply]
    exact (standardVolume (chart e e' y)).map_coord_zero 0 (by rw [hw, ha])
  have h2 := h1 ![a, Pi.single (k + 1) 1, Pi.single (k + 2) 1] rfl
  fin_cases k <;> simpa [Matrix.det_fin_three] using h2

/-- An injective linear map from `ℂ³` to a tangent space reaches every tangent vector. -/
private theorem exists_fderiv_eq {x u : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold) {L : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hL : ∀ w, L w ∈ resolvedConifoldTangent x) (hi : Injective L)
    (hu : u ∈ resolvedConifoldTangent x) : ∃ a, L a = u := by
  obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hx
  have h1 : LinearMap.range L.toLinearMap = LinearMap.range (fderiv ℝ (chart e e') y).toLinearMap :=
    Submodule.eq_of_le_of_finrank_le
      (by rintro _ ⟨a, rfl⟩; exact exists_fderiv_chart_eq h y (hL a))
      ((LinearMap.finrank_range_le _).trans (LinearMap.finrank_range_of_inj hi).ge)
  have h2 : u ∈ LinearMap.range L.toLinearMap := h1 ▸ exists_fderiv_chart_eq h y hu
  exact h2

/-- **The holomorphic volume forms** of the resolved conifold are the smooth forms that are
`h dz ∧ ds ∧ dt` with a holomorphic function `h` without zeros, in all holomorphic coordinates
`(z, s, t)`. The coordinates are given by the inverse map `ψ` of an open set of `ℂ³` to the space,
which is smooth with injective and complex linear differentials. -/
theorem isHolomorphicVolumeForm_iff_forall_coordinates (hΩ : ContDiff ℝ ∞ Ω) :
    IsHolomorphicVolumeForm Ω ↔
      ∀ (U : Set (Fin 3 → ℂ)) (ψ : (Fin 3 → ℂ) → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)), IsOpen U →
        ContDiffOn ℝ ∞ ψ U → (∀ y ∈ U, ψ y ∈ resolvedConifold ∧ Injective (fderiv ℝ ψ y) ∧
          ∀ w, fderiv ℝ ψ y (Complex.I • w) = complexStructure (ψ y) (fderiv ℝ ψ y w)) →
        ∃ h : (Fin 3 → ℂ) → ℂ, DifferentiableOn ℂ h U ∧ ∀ y ∈ U, h y ≠ 0 ∧
          ∀ w : Fin 3 → Fin 3 → ℂ,
            Ω (ψ y) (fun i => fderiv ℝ ψ y (w i)) = h y * Matrix.det (Matrix.of w) := by
  constructor
  · rintro ⟨-, hx⟩ U ψ hU hψ h
    have hmem : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, ψ z ∈ resolvedConifold := fun y hy =>
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => (h z hz).1
    have hs : ∀ y ∈ U, ContDiffAt ℝ ∞ ψ y := fun y hy => hψ.contDiffAt (hU.mem_nhds hy)
    have hT : ∀ y ∈ U, ∀ w, fderiv ℝ ψ y w ∈ resolvedConifoldTangent (ψ y) := fun y hy =>
      fderiv_mem_resolvedConifoldTangent ((hs y hy).differentiableAt (by simp)) (hmem y hy)
    have hdet := fun y hy => apply_comp_eq_mul_det (hx _ (h y hy).1).2.1 (hT y hy) (h y hy).2.2
    refine ⟨fun y => Ω (ψ y) fun i => fderiv ℝ ψ y (Pi.single i 1), fun y hy => ?_,
      fun y hy => ⟨fun h0 => ?_, hdet y hy⟩⟩
    · have h2 := (hs y hy).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
      have hev := Filter.eventually_of_mem (hU.mem_nhds hy) hdet
      have hΩy := hΩ.differentiable (by simp) (ψ y)
      refine ((differentiableAt_iff_restrictScalars ℝ
        (differentiableAt_of_eq_mul_det hΩy h2 hev)).2 (exists_restrictScalars_eq
          ((sum_mul_det_eq_zero_iff _).1 fun w => ?_))).differentiableWithinAt
      exact (extDeriv_apply_fderiv hΩy h2 hev w).symm.trans
        ((hx _ (h y hy).1).1 _ fun i => hT y hy _)
    · obtain ⟨u, hu, v, hv, w, hw, hne⟩ := (hx _ (h y hy).1).2.2
      obtain ⟨a, rfl⟩ := exists_fderiv_eq (h y hy).1 (hT y hy) (h y hy).2.1 hu
      obtain ⟨b, rfl⟩ := exists_fderiv_eq (h y hy).1 (hT y hy) (h y hy).2.1 hv
      obtain ⟨c, rfl⟩ := exists_fderiv_eq (h y hy).1 (hT y hy) (h y hy).2.1 hw
      refine hne (Eq.trans (congrArg _ (funext fun i => ?_))
        ((hdet y hy ![a, b, c]).trans (mul_eq_zero_of_left h0 _)))
      fin_cases i <;> rfl
  · intro H
    refine ⟨hΩ, fun x hx => ?_⟩
    obtain ⟨e, e', h, y, -, rfl⟩ := exists_chart_eq hx
    obtain ⟨g, hg, hdet⟩ := H Set.univ (chart e e') isOpen_univ (contDiff_chart h).contDiffOn
      fun y _ => ⟨chart_mem h y, injective_fderiv_chart h y, fderiv_chart_I_smul h y⟩
    have hdet' : ∀ a b c, Ω (chart e e' y) ![fderiv ℝ (chart e e') y a, fderiv ℝ (chart e e') y b,
        fderiv ℝ (chart e e') y c] = g y * Matrix.det (Matrix.of ![a, b, c]) := fun a b c => by
      rw [← (hdet y trivial).2]
      exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
    refine ⟨fun v hv => ?_, fun u hu v hv w hw => ?_, _, fderiv_chart_mem h y (Pi.single 0 1), _,
      fderiv_chart_mem h y (Pi.single 1 1), _, fderiv_chart_mem h y (Pi.single 2 1), ?_⟩
    · choose a ha using fun i => exists_fderiv_chart_eq h y (hv i)
      rw [← funext ha, extDeriv_apply_fderiv (hΩ.differentiable (by simp) _)
        ((contDiff_chart h).contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
        (.of_forall fun y => (hdet y trivial).2)]
      refine (sum_mul_det_eq_zero_iff _).2 (fun b => ?_) a
      rw [((hg y trivial).differentiableAt Filter.univ_mem).fderiv_restrictScalars ℝ]
      exact map_smul (fderiv ℂ g y) _ _
    · obtain ⟨a, rfl⟩ := exists_fderiv_chart_eq h y hu
      obtain ⟨b, rfl⟩ := exists_fderiv_chart_eq h y hv
      obtain ⟨c, rfl⟩ := exists_fderiv_chart_eq h y hw
      rw [← fderiv_chart_I_smul h, hdet', hdet', Matrix.det_fin_three, Matrix.det_fin_three]
      simp
      ring
    · rw [hdet']
      simpa [Matrix.det_fin_three] using (hdet y trivial).1

end StatementNotions
