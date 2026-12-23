/-
Homeomorphisms of the square that are cones over parametrisations of its boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Perimeter

/-!
# Cones over parametrisations of the boundary

A loop of period one that runs once round the boundary of the square gives a homeomorphism of the
plane, the cone over the map from the perimeter to it.  It keeps the norm, and it and its inverse
have pieces bounded by those of the loop.

## Main results

* `LowDimensionalTopology.Tower.exists_boundary_map`.
* `LowDimensionalTopology.Tower.exists_boundary_speed`: the perimeter run from another start at another
  speed.
-/

open Set Metric

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The bound on the pieces of a cone over a loop with `K` pieces. -/
def coneBound (K : ℕ) : ℕ := 4 * (24 * K * 24)

/-- **Boundary maps.**  A loop that runs once round the boundary gives a homeomorphism of the
plane that keeps the norm. -/
theorem exists_boundary_map {K : ℕ} {θ : ℝ → ℝ × ℝ} (hθ : ContinuousOn θ (Icc 0 1))
    (h01 : θ 0 = θ 1) (hn : ∀ u ∈ Icc (0 : ℝ) 1, ‖θ u‖ = 1) (hinj : InjOn θ (Ico 0 1))
    (hsurj : ∀ x : ℝ × ℝ, ‖x‖ = 1 → ∃ u ∈ Ico (0 : ℝ) 1, θ u = x)
    (hK : HasPiecesOn K θ (Icc 0 1)) :
    ∃ R R' : ℝ × ℝ → ℝ × ℝ, Continuous R ∧ Continuous R' ∧ (∀ y, R' (R y) = y) ∧
      (∀ y, R (R' y) = y) ∧ (∀ y, ‖R y‖ = ‖y‖) ∧ (∀ y, ‖R' y‖ = ‖y‖) ∧
      HasPiecesOn (coneBound K) R univ ∧ HasPiecesOn (coneBound K) R' univ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, R (perimeter u) = θ u := by
  let arg : ℝ × ℝ → ℝ := Function.invFunOn θ (Ico 0 1)
  have hmem : ∀ x : ℝ × ℝ, ‖x‖ = 1 → arg x ∈ Ico (0 : ℝ) 1 ∧ θ (arg x) = x := fun x hx =>
    ⟨Function.invFunOn_mem (hsurj x hx), Function.invFunOn_eq (hsurj x hx)⟩
  have harg : ∀ u ∈ Ico (0 : ℝ) 1, arg (θ u) = u := fun u hu =>
    hinj (hmem _ (hn u (Ico_subset_Icc_self hu))).1 hu (hmem _ (hn u (Ico_subset_Icc_self hu))).2
  let g : ℝ × ℝ → ℝ × ℝ := loopMap θ
  let g' : ℝ × ℝ → ℝ × ℝ := fun x => perimeter (arg x)
  have hg : ∀ x, ‖x‖ = 1 → ‖g x‖ = 1 := fun x hx =>
    hn _ (Ico_subset_Icc_self (perimeterArg_spec hx).1)
  have hg' : ∀ x, ‖x‖ = 1 → ‖g' x‖ = 1 := fun x _ => norm_perimeter _
  have hgθ : ∀ u ∈ Icc (0 : ℝ) 1, g' (θ u) = perimeter u := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | hlt
    · show perimeter (arg (θ 1)) = _
      rw [← h01, harg 0 ⟨le_rfl, one_pos⟩]
      simpa using (perimeter_add_intCast 0 1).symm
    · exact congrArg perimeter (harg u ⟨hu.1, hlt⟩)
  have hcont : ContinuousOn g' (sphere 0 1) :=
    (continuousOn_image_of_comp isCompact_Icc hθ
      (continuous_perimeter.continuousOn.congr (f := perimeter) (g := g' ∘ θ) hgθ)).mono fun x hx =>
        let ⟨u, hu, e⟩ := hsurj x (by simpa using hx); ⟨u, Ico_subset_Icc_self hu, e⟩
  have hpieces : HasPiecesOn (24 * K) g' (sphere 0 1) :=
    hasPiecesOn_perimeter.comp (((hK.mono_set Ico_subset_Icc_self).of_leftInverse harg).mono_set
      fun x hx => hsurj x (by simpa using hx)) fun x hx =>
        Ico_subset_Icc_self (hmem x (by simpa using hx)).1
  refine ⟨radial 0 g, radial 0 g', continuous_radial _ (continuousOn_loopMap hθ h01),
    continuous_radial _ hcont, fun y => ?_, fun y => ?_, norm_radial hg, norm_radial hg',
    (hK.loopMap.radial 0).mono (by unfold coneBound; nlinarith),
    (hpieces.radial 0).mono (by unfold coneBound; nlinarith), fun u hu => ?_⟩
  · rw [radial_comp hg]
    exact radial_id (fun x hx => (hgθ _ (Ico_subset_Icc_self (perimeterArg_spec hx).1)).trans
      (perimeterArg_spec hx).2) y
  · rw [radial_comp hg']
    refine radial_id (fun x hx => ?_) y
    exact (loopMap_perimeter h01 (Ico_subset_Icc_self (hmem x hx).1)).trans (hmem x hx).2
  · rw [radial_eq (norm_perimeter u)]
    exact loopMap_perimeter h01 hu

/-- The perimeter has at most `48` pieces on a period from a start in the first. -/
theorem hasPiecesOn_perimeter_shift {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    HasPiecesOn (2 * 24) (fun u => perimeter (u + c)) (Icc 0 1) := by
  let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ c
  let B : ℝ →ᵃ[ℝ] ℝ := AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (c - 1)
  have hsub : Icc (0 : ℝ) 1 ⊆ {u | u ∈ Icc (0 : ℝ) 1 ∧ u + c ≤ 1} ∪
      {u | u ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ u + c} :=
    fun u hu => (le_total (u + c) 1).imp (fun h => ⟨hu, h⟩) fun h => ⟨hu, h⟩
  refine ((HasPiecesOn.union (X := {u | u ∈ Icc (0 : ℝ) 1 ∧ u + c ≤ 1})
    (Y := {u | u ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ u + c}) ?_ ?_).mono_set hsub).mono
      (by norm_num : 4 * 6 * 1 + 4 * 6 * 1 ≤ 2 * 24)
  · exact (hasPiecesOn_perimeter.comp (hasPiecesOn_affine A {u | u ∈ Icc (0 : ℝ) 1 ∧ u + c ≤ 1})
      fun u hu => by
      show u + c ∈ Icc 0 1
      constructor <;> linarith [hu.1.1, hu.2, hc.1]).congr fun u _ => rfl
  · refine (hasPiecesOn_perimeter.comp (hasPiecesOn_affine B {u | u ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ u + c})
      fun u hu => by
      show u + (c - 1) ∈ Icc 0 1
      constructor <;> linarith [hu.1.2, hu.2, hc.2]).congr fun u _ => ?_
    show perimeter (u + (c - 1)) = perimeter (u + c)
    rw [← perimeter_add_intCast (u + (c - 1)) 1]
    push_cast
    ring_nf

/-- **Changes of speed.**  Running the perimeter from `c` at an increasing speed gives a boundary
map. -/
theorem exists_boundary_speed {K : ℕ} {σ : ℝ → ℝ} {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (hσ : ContinuousOn σ (Icc 0 1)) (hmono : StrictMonoOn σ (Icc 0 1)) (h0 : σ 0 = 0)
    (h1 : σ 1 = 1) (hK : HasPiecesOn K σ (Icc 0 1)) :
    ∃ R R' : ℝ × ℝ → ℝ × ℝ, Continuous R ∧ Continuous R' ∧ (∀ y, R' (R y) = y) ∧
      (∀ y, R (R' y) = y) ∧ (∀ y, ‖R y‖ = ‖y‖) ∧ (∀ y, ‖R' y‖ = ‖y‖) ∧
      HasPiecesOn (coneBound (2 * 24 * K)) R univ ∧ HasPiecesOn (coneBound (2 * 24 * K)) R' univ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, R (perimeter u) = perimeter (σ u + c) := by
  have hm : MapsTo σ (Icc 0 1) (Icc 0 1) := fun u hu =>
    ⟨h0 ▸ hmono.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1,
      h1 ▸ hmono.monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2⟩
  have hlt : ∀ u ∈ Ico (0 : ℝ) 1, σ u < 1 := fun u hu =>
    h1 ▸ hmono (Ico_subset_Icc_self hu) (right_mem_Icc.2 zero_le_one) hu.2
  refine exists_boundary_map (θ := fun u => perimeter (σ u + c))
    (continuous_perimeter.comp_continuousOn (hσ.add continuousOn_const)) ?_
    (fun u _ => norm_perimeter _) ?_ ?_ ((hasPiecesOn_perimeter_shift hc).comp hK hm)
  · simp only [h0, h1, zero_add, add_comm (1 : ℝ) c]
    exact_mod_cast (perimeter_add_intCast c 1).symm
  · intro u hu v hv e
    obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 ((perimeterArg_perimeter (σ u + c)).symm.trans
      ((congrArg perimeterArg e).trans (perimeterArg_perimeter (σ v + c))))
    have hu' := (hm (Ico_subset_Icc_self hu)).1
    have hv' := (hm (Ico_subset_Icc_self hv)).1
    have : z < 1 ∧ -1 < z := ⟨by exact_mod_cast (show (z : ℝ) < 1 by linarith [hlt u hu]),
      by exact_mod_cast (show (-1 : ℝ) < z by linarith [hlt v hv])⟩
    obtain rfl : z = 0 := by omega
    simp only [Int.cast_zero] at hz
    exact hmono.injOn (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv) (by linarith)
  · intro x hx
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one hσ
      (show Int.fract (perimeterArg x - c) ∈ Icc (σ 0) (σ 1) by
        rw [h0, h1]; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
    refine ⟨u, ⟨hu.1, hu.2.lt_of_ne fun h => ?_⟩, ?_⟩
    · rw [h, h1] at e
      linarith [Int.fract_lt_one (perimeterArg x - c)]
    · show perimeter (σ u + c) = x
      rw [e, show Int.fract (perimeterArg x - c) + c =
        perimeterArg x + ((-⌊perimeterArg x - c⌋ : ℤ) : ℝ) by push_cast; rw [Int.fract]; ring,
        perimeter_add_intCast, (perimeterArg_spec hx).2]

end LowDimensionalTopology.Tower
