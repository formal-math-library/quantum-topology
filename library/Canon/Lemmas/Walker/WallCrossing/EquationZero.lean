/-
The zeros of the equation for the meetings of two handlebodies near an abelian one.
-/
import Canon.Lemmas.SU2Rep.SliceMap
import Canon.Lemmas.Walker.Stability.Isolated
import Canon.Lemmas.Walker.WallCrossing.CommutatorMap
import Canon.Lemmas.Walker.WallCrossing.FrameOfFamily

/-!
# The zeros of the equation near an abelian meeting

The equation for the meetings near an abelian one is smooth in the time and in the unknowns, and the
meetings that are close to the abelian one and in the chosen gauge give zeros that move no letters.

## Main results

* `ComparisonTheorems.Walker.contDiff_wallEquation`
* `ComparisonTheorems.Walker.exists_nearRep_eq`: representations that tend to `σ₀` have coordinates that
  tend to `0`.
* `ComparisonTheorems.Walker.wallEquation_eq_zero`
-/

open Matrix SU2Rep WittenVolume Casson.HeegaardSign Filter Topology Set
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {Γ G₁ : Type*} [Group Γ] [Group G₁] {a b : Fin g → Γ}

/-- The equation is smooth in the time and the unknowns. -/
theorem contDiff_wallEquation (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2) (v : ℂ)
    {P Q : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hP : ∀ γ p q, ContDiff ℝ ∞ fun ξ => (P ξ γ).1 p q)
    (hQ : ∀ γ p q, ContDiff ℝ ∞ fun ξ => (Q ξ γ).1 p q) :
    ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) => wallEquation hab i q v P Q z.1 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) => firstSide g z.2 :=
    (firstSide g).toContinuousLinearMap.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) => secondSide g z.2 :=
    (secondSide g).toContinuousLinearMap.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) => moveParam i q v (movePart g z.2) :=
    (moveParam i q v ∘ₗ movePart g).toContinuousLinearMap.contDiff.comp contDiff_snd
  refine contDiff_pi.2 fun s => ?_
  rcases s with ⟨p, c⟩ | c
  · obtain ⟨k, δ, F, hF, h⟩ := isSmoothFamily_handleTwist hab i (standardTuple a b p)
    have h4 : ∀ r s, ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) =>
        (handleTwist hab i z.1 (P (firstSide g z.2)) (standardTuple a b p)).1 r s := fun r s => by
      have h5 : ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) =>
          F (z.1, fun j r s => (P (firstSide g z.2) (δ j)).1 r s) :=
        hF.comp (contDiff_fst.prodMk (contDiff_pi.2 fun j => contDiff_pi.2 fun r => contDiff_pi.2
          fun s => (hP (δ j) r s).comp h1))
      simp only [h] at h5
      exact contDiff_pi.1 (contDiff_pi.1 h5 r) s
    have h5 : ∀ r s, ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) =>
        (letterMove i q v (movePart g z.2) p).1 r s := fun r s =>
      contDiff_pi.1 (contDiff_pi.1 (contDiff_pi.1 ((contDiff_entryFamily 1).comp h3) p) r) s
    have h6 : ∀ r s, ContDiff ℝ ∞ fun z : ℝ × (Slot g ⊕ Fin 3 → ℝ) =>
        ((Q (secondSide g z.2) (standardTuple a b p))⁻¹).1 r s := fun r s => by
      simp only [← map_inv]
      exact (hQ _ r s).comp h2
    have h7 := contDiff_pi.1 (contDiff_su2Coord_comp fun r s => contDiffOn_univ.1
      (contDiffOn_su2_mul (contDiffOn_su2_mul (fun r s => (h4 r s).contDiffOn)
        fun r s => (h5 r s).contDiffOn) (fun r s => (h6 r s).contDiffOn) r s)) c
    simp only [su2Coord_eq_su2CoordLin] at h7
    exact h7
  · fin_cases c
    · exact Complex.imCLM.contDiff.comp ((hP _ 0 1).comp h1)
    · exact Complex.reCLM.contDiff.comp ((hP _ 0 1).comp h1)
    · exact Complex.imCLM.contDiff.comp ((hP _ 0 1).comp h1)

attribute [local instance] homTopology

/-- The representation with given coordinates depends continuously on them. -/
theorem continuous_nearRep (x : FreeGroupBasis (Fin g) G₁)
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) : Continuous (nearRep x σ₀) :=
  continuousOn_univ.1 (continuousOn_of_entries fun γ p q =>
    (contDiff_lift_genFamily x _ γ p q).continuous.continuousOn)

/-- Representations that tend to `σ₀` have coordinates that tend to `0`. -/
theorem exists_nearRep_eq {ι : Type*} {l : Filter ι} (x : FreeGroupBasis (Fin g) G₁)
    {σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ} {ρ : ι → G₁ →* specialUnitaryGroup (Fin 2) ℂ}
    (hρ : Tendsto ρ l (𝓝 σ₀)) : ∃ ξ : ι → Fin g × Fin 3 → ℝ, Tendsto ξ l (𝓝 0) ∧
      ∀ᶠ n in l, nearRep x σ₀ (ξ n) = ρ n := by
  have h1 : Tendsto (fun n j => ρ n (x j)) l (𝓝 fun j => σ₀ (x j)) :=
    tendsto_pi_nhds.2 fun j => ((continuous_hom_apply (x j)).tendsto σ₀).comp hρ
  have h2 : {B : Fin g → specialUnitaryGroup (Fin 2) ℂ |
      ∀ j, 0 < ((B j * (σ₀ (x j))⁻¹).1 0 0).re} ∈ 𝓝 fun j => σ₀ (x j) :=
    (isOpen_setOf_forall_re_pos fun j => σ₀ (x j)).mem_nhds fun j => by
      rw [mul_inv_cancel]
      exact one_pos
  refine ⟨fun n => tupleChart (fun j => σ₀ (x j)) fun j => ρ n (x j), ?_, ?_⟩
  · have h3 := ((continuousOn_tupleChart fun j => σ₀ (x j)).continuousAt h2).tendsto.comp h1
    have h4 := tupleChart_genFamily (fun j => σ₀ (x j)) 0
    rw [genFamily_zero] at h4
    rwa [h4] at h3
  · filter_upwards [h1.eventually h2] with n hn
    refine x.ext_hom _ _ fun j => ?_
    rw [nearRep_apply, genFamily_tupleChart _ hn]

/-- The list of unknowns with the coordinates `ξ`, `η` that moves no letters. -/
def ofSides (ξ η : Fin g × Fin 3 → ℝ) : Slot g ⊕ Fin 3 → ℝ :=
  Sum.elim (fun s => Sum.elim ξ η ((sideSlots g).symm s)) 0

/-- The coordinates of the first representation. -/
theorem firstSide_ofSides (ξ η : Fin g × Fin 3 → ℝ) : firstSide g (ofSides ξ η) = ξ := by
  funext p
  simp [firstSide, ofSides, LinearMap.funLeft_apply]

/-- The coordinates of the second representation. -/
theorem secondSide_ofSides (ξ η : Fin g × Fin 3 → ℝ) : secondSide g (ofSides ξ η) = η := by
  funext p
  simp [secondSide, ofSides, LinearMap.funLeft_apply]

/-- No letters move. -/
theorem movePart_ofSides (ξ η : Fin g × Fin 3 → ℝ) : movePart g (ofSides ξ η) = 0 := rfl

/-- The list depends continuously on the coordinates. -/
theorem tendsto_ofSides {ι : Type*} {l : Filter ι} {ξ η : ι → Fin g × Fin 3 → ℝ}
    (hξ : Tendsto ξ l (𝓝 0)) (hη : Tendsto η l (𝓝 0)) :
    Tendsto (fun n => ofSides (ξ n) (η n)) l (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun s => ?_
  rcases s with s | c
  · obtain ⟨p | p, rfl⟩ := (sideSlots g).surjective s
    · simpa [ofSides] using tendsto_pi_nhds.1 hξ p
    · simpa [ofSides] using tendsto_pi_nhds.1 hη p
  · exact tendsto_const_nhds

/-- Common values of the twisted family and the other one, in the chosen gauge, solve the
equation. -/
theorem wallEquation_eq_zero (hab : IsStandardGenerators a b) (i : Fin g) (q : Fin 2) (v : ℂ)
    {P Q : (Fin g × Fin 3 → ℝ) → Γ →* specialUnitaryGroup (Fin 2) ℂ} {t : ℝ}
    {x : Slot g ⊕ Fin 3 → ℝ} (hm : movePart g x = 0)
    (he : handleTwist hab i t (P (firstSide g x)) = Q (secondSide g x))
    (h₀ : ((P (firstSide g x) (handle (standardTuple a b) i)).1 0 1).im = 0)
    (h₁ : (P (firstSide g x) (standardTuple a b (i, q))).1 0 1 = 0) :
    wallEquation hab i q v P Q t x = 0 := by
  funext s
  rcases s with ⟨p, c⟩ | c
  · simp only [wallEquation, hm, he, letterMove_zero, Sum.elim_inl, Pi.one_apply, mul_one,
      mul_inv_cancel]
    fin_cases c
    · exact Complex.one_im
    · exact Complex.zero_re
    · exact Complex.zero_im
  · simp only [wallEquation, h₀, h₁, Sum.elim_inr]
    fin_cases c <;> rfl

/-- The classes of the representations with coordinates that tend to `0`. -/
theorem tendsto_mk_nearRep {ι : Type*} {l : Filter ι} (x : FreeGroupBasis (Fin g) G₁)
    (σ₀ : G₁ →* specialUnitaryGroup (Fin 2) ℂ) (T : (Slot g ⊕ Fin 3 → ℝ) →ₗ[ℝ] Fin g × Fin 3 → ℝ)
    {y : ι → Slot g ⊕ Fin 3 → ℝ} (hy : Tendsto y l (𝓝 0)) :
    Tendsto (fun n => RepSpace.mk (nearRep x σ₀ (T (y n)))) l (𝓝 (RepSpace.mk σ₀)) := by
  have h1 := ((continuous_repSpaceMk.comp (continuous_nearRep x σ₀)).comp
    T.toContinuousLinearMap.continuous).tendsto 0
  have h2 : nearRep x σ₀ (T 0) = σ₀ := by rw [map_zero, nearRep_zero]
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', h2] at h1
  exact h1.comp hy

end ComparisonTheorems.Walker

end
