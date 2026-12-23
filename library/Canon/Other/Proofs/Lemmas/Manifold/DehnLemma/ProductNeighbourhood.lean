import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.Torus

/-!
# Coordinates along an embedded annulus

A thickened annulus in a three-manifold, as a map of an open set of space in which the annulus is
horizontal, and a thin round tube in it which avoids a given compact set off its middle circle.

## Main results

* `Canon.DehnLemma.exists_annulus_coordinates`
* `Canon.DehnLemma.exists_thin_tube`
-/

noncomputable section

open Set Metric Topology
open TopologicalSpace (Opens)

namespace Canon.DehnLemma

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev D2 : Set E2 := closedBall 0 1

/-- The horizontal point over a plane point. -/
def flat (x : E2) : E3 := !₂[x 0, x 1, 0]

/-- The plane point under a point of space. -/
def planeProj (p : E3) : E2 := !₂[p 0, p 1]

theorem continuous_planeProj : Continuous planeProj := by unfold planeProj; fun_prop

theorem continuous_flat : Continuous flat := by unfold flat; fun_prop

theorem norm_planeProj (p : E3) : ‖planeProj p‖ = axisDist p := by
  simp [planeProj, axisDist, EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem planeProj_flat (x : E2) : planeProj (flat x) = x := by
  ext i
  fin_cases i <;> simp [planeProj, flat]

theorem flat_planeProj {p : E3} (hp : p 2 = 0) : flat (planeProj p) = p := by
  ext i
  fin_cases i <;> simp [planeProj, flat, hp]

theorem axisDist_flat (x : E2) : axisDist (flat x) = ‖x‖ := by
  rw [← norm_planeProj, planeProj_flat]

theorem flat_smul (c : ℝ) (x : E2) : flat (c • x) = roundPoint c 0 x := by
  ext i
  fin_cases i <;> simp [flat, roundPoint]

/-- The open slab over the annulus of inner radius `r` and outer radius one. -/
def annulusSlab (r : ℝ) : Opens E3 :=
  ⟨{p | r < axisDist p ∧ axisDist p < 1 ∧ |p 2| < 1}, by
    have hd : Continuous axisDist := by unfold axisDist; fun_prop
    exact (isOpen_lt continuous_const hd).inter ((isOpen_lt hd continuous_const).inter
      (isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2))
        continuous_const))⟩

variable {M : Type*} [TopologicalSpace M]

/-- A thickened annulus gives coordinates on the slab in which the annulus is horizontal. -/
theorem exists_annulus_coordinates {f : D2 → M} {r : ℝ} {A : Set D2}
    (hA : A = {x : D2 | r ≤ ‖(x : E2)‖}) {h : A × Icc (-1 : ℝ) 1 → M} (hh : IsEmbedding h)
    (hh0 : ∀ a : A, h (a, ⟨0, by norm_num⟩) = f a) (x₀ : A) :
    ∃ j : E3 → M, ContinuousOn j (annulusSlab r) ∧ InjOn j (annulusSlab r) ∧
      (∀ x : D2, r < ‖(x : E2)‖ → ‖(x : E2)‖ < 1 → j (flat x) = f x) ∧
      ∀ p ∈ annulusSlab r, ∀ x : D2, r ≤ ‖(x : E2)‖ → j p = f x → p = flat x := by
  classical
  let a : E3 → A := fun p ↦ if hp : r ≤ axisDist p ∧ axisDist p ≤ 1 then
    ⟨⟨planeProj p, mem_closedBall_zero_iff.2 (norm_planeProj p ▸ hp.2)⟩,
      hA ▸ (show r ≤ ‖planeProj p‖ from norm_planeProj p ▸ hp.1)⟩ else x₀
  let j : E3 → M := fun p ↦ h (a p, projIcc (-1) 1 (by norm_num) (p 2))
  have hav : ∀ p ∈ annulusSlab r, ((a p : D2) : E2) = planeProj p := fun p hp ↦ by
    simp [a, hp.1.le, hp.2.1.le]
  have hzv : ∀ p ∈ annulusSlab r,
      ((projIcc (-1) 1 (by norm_num) (p 2) : Icc (-1 : ℝ) 1) : ℝ) = p 2 := fun p hp ↦
    congrArg Subtype.val (projIcc_of_mem (show (-1 : ℝ) ≤ 1 by norm_num)
      (show p 2 ∈ Icc (-1 : ℝ) 1 from abs_le.1 hp.2.2.le))
  refine ⟨j, ?_, fun p hp q hq hpq ↦ ?_, fun x hx hx1 ↦ ?_, fun p hp x hx hpx ↦ ?_⟩
  · refine hh.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · refine continuousOn_iff_continuous_domRestrict.2 (IsEmbedding.subtypeVal.continuous_iff.2
        (IsEmbedding.subtypeVal.continuous_iff.2 ?_))
      rw [show (Subtype.val ∘ Subtype.val ∘ (annulusSlab r : Set E3).domRestrict a) =
        fun p : annulusSlab r ↦ planeProj p from funext fun p ↦ hav p p.2]
      exact continuous_planeProj.comp continuous_subtype_val
    · exact (continuous_projIcc.comp (by fun_prop : Continuous fun p : E3 ↦ p 2)).continuousOn
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hh.injective hpq)
    have e1 : planeProj p = planeProj q := by
      rw [← hav p hp, ← hav q hq]
      exact congrArg (fun x : A ↦ ((x : D2) : E2)) h1
    have e2 : p 2 = q 2 := by
      rw [← hzv p hp, ← hzv q hq]
      exact congrArg Subtype.val h2
    ext i
    fin_cases i
    · simpa [planeProj] using congrArg (fun x : E2 ↦ x 0) e1
    · simpa [planeProj] using congrArg (fun x : E2 ↦ x 1) e1
    · exact e2
  · have hp : flat x ∈ annulusSlab r := ⟨(axisDist_flat x).symm ▸ hx,
      (axisDist_flat x).symm ▸ hx1, by simp [flat]⟩
    have ha : a (flat x) = ⟨x, hA ▸ hx.le⟩ :=
      Subtype.ext (Subtype.ext ((hav _ hp).trans (planeProj_flat _)))
    have hz : projIcc (-1 : ℝ) 1 (by norm_num) (flat x 2) = ⟨0, by norm_num⟩ :=
      Subtype.ext ((hzv _ hp).trans (by simp [flat]))
    simp only [j, ha, hz, hh0]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hh.injective
      (hpx.trans (hh0 ⟨x, hA ▸ hx⟩).symm))
    have e1 : planeProj p = x := by
      rw [← hav p hp]
      exact congrArg (fun x : A ↦ ((x : D2) : E2)) h1
    have e2 : p 2 = 0 := by
      rw [← hzv p hp]
      exact congrArg Subtype.val h2
    rw [← e1, flat_planeProj e2]

/-- A circle in an open set has a thin round tube in it. -/
theorem exists_thin_tube {ρ : ℝ} (hρ : 0 < ρ) {Ω : Set E3} (hΩ : IsOpen Ω)
    (hS : ∀ x : E2, ‖x‖ = ρ → flat x ∈ Ω) {η : ℝ} (hη : 0 < η) :
    ∃ ε, 0 < ε ∧ ε < ρ ∧ ε < η ∧ IsCompact {p | torusEq ρ (2 * ε) p ≤ 0} ∧
      {p | torusEq ρ (2 * ε) p ≤ 0} ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_sphere (0 : E2) ρ).image continuous_flat
    ).exists_cthickening_subset_open hΩ (by
      rintro _ ⟨x, hx, rfl⟩
      exact hS x (mem_sphere_zero_iff_norm.1 hx))
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (half_pos hδ) (lt_min (half_pos hρ) hη))
  obtain ⟨h1, h2, h3⟩ := lt_min_iff.1 hlt |>.imp_right lt_min_iff.1
  have hthick : {p | torusEq ρ (2 * ε) p ≤ 0} ⊆ cthickening δ (flat '' sphere (0 : E2) ρ) := by
    intro p hp
    simp only [mem_ofPred_eq, torusEq, tsub_le_iff_right, zero_add] at hp
    have hn : 0 < axisDist p := by
      by_contra! h0
      rw [le_antisymm h0 (Real.sqrt_nonneg _)] at hp
      nlinarith [sq_nonneg (p 2)]
    refine mem_cthickening_of_dist_le p _ δ _ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2
      (show ‖(ρ / axisDist p) • planeProj p‖ = ρ by
        rw [norm_smul, norm_planeProj, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hn.ne']))) ?_
    have hsq : dist p (flat ((ρ / axisDist p) • planeProj p)) ^ 2 =
        (axisDist p - ρ) ^ 2 + p 2 ^ 2 := by
      have hs : axisDist p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
      simp [flat, planeProj, Real.dist_eq, sq_abs]
      field_simp
      linear_combination (-(axisDist p - ρ) ^ 2) * hs
    nlinarith [dist_nonneg (x := p) (y := flat ((ρ / axisDist p) • planeProj p))]
  refine ⟨ε, hε, by linarith, h3, ?_, hthick.trans hsub⟩
  refine ((isCompact_sphere (0 : E2) ρ).image continuous_flat).cthickening.of_isClosed_subset
    (isClosed_le ?_ continuous_const) hthick
  unfold torusEq axisDist
  fun_prop

end Canon.DehnLemma
