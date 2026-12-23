/-
A horizontal line of the quadric cone.
-/
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatLines

/-!
# A horizontal line of the quadric cone

The fibres `a² + b² + c² = 1 - s` in `ℂ × ℂ³` collapse to a cone as `s` tends to `1`.  For the flat
potential the point `(0, √(1 - s), 0, 0)` moves horizontally, into the vertex.

* `KahlerPotential.isTransportLine_coneAxis`, `KahlerPotential.tendsto_coneAxis`.
-/

open Set Filter EmbeddedKahler
open scoped Topology

namespace KahlerPotential

/-- The potential of the product of flat metrics is the flat one. -/
theorem norm_sq_zero_add_sum (p : EuclideanSpace ℂ (Fin 4)) :
    ‖p 0‖ ^ 2 / 4 + ∑ i : Fin 3, ‖p i.succ‖ ^ 2 / 4 = ‖p‖ ^ 2 / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ (n := 3), ← Finset.sum_div, add_div]

/-- A tangent vector of the fibre at `(0, √(1 - s), 0, 0)` has no component along the line. -/
theorem apply_one_eq_zero_of_mem_tangent {s : ℝ} (hs : s < 1) {w : EuclideanSpace ℂ (Fin 4)}
    (hw : w ∈ tangent {p : EuclideanSpace ℂ (Fin 4) | ∑ i : Fin 3, p i.succ ^ 2 = ((1 - s : ℝ) : ℂ)}
      (√(1 - s) • EuclideanSpace.single 1 1)) : w 1 = 0 := by
  set y : EuclideanSpace ℂ (Fin 4) := √(1 - s) • EuclideanSpace.single 1 1 with hy
  have h0 := sub_pos.2 hs
  let c (i : Fin 4) : EuclideanSpace ℂ (Fin 4) →L[ℝ] ℂ :=
    (EuclideanSpace.proj i : _ →L[ℂ] ℂ).restrictScalars ℝ
  have h : HasFDerivAt (fun x : EuclideanSpace ℂ (Fin 4) => ∑ i : Fin 3, x i.succ ^ 2)
      (∑ i : Fin 3, (2 * y i.succ) • c i.succ) y := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    simpa [mul_comm, c, two_mul, add_smul] using (c i.succ).hasFDerivAt.pow (x := y) 2
  have hm : ∑ i : Fin 3, y i.succ ^ 2 = ((1 - s : ℝ) : ℂ) := by
    simp [hy, Fin.sum_univ_three, ← Complex.ofReal_pow, Real.sq_sqrt h0.le]
  have h1 := FurtherNotions.VanishingCycle.apply_eq_zero_of_mem_tangent h
    (eventually_nhdsWithin_of_forall fun z hz => Eq.trans hz hm.symm) hw
  simpa [hy, Fin.sum_univ_three, c, (Real.sqrt_pos.2 h0).ne'] using h1

/-- The fibres contain the directions of the critical set. -/
theorem single_zero_mem_tangent {t : ℂ} {p : EuclideanSpace ℂ (Fin 4)}
    (hp : ∑ i : Fin 3, p i.succ ^ 2 = t) (c : ℂ) : EuclideanSpace.single 0 c ∈
      tangent {p : EuclideanSpace ℂ (Fin 4) | ∑ i : Fin 3, p i.succ ^ 2 = t} p := by
  refine Submodule.subset_span ?_
  have h := mem_tangentConeAt_of_segment_subset (x := p) (y := p + EuclideanSpace.single 0 c)
    (s := {p : EuclideanSpace ℂ (Fin 4) | ∑ i : Fin 3, p i.succ ^ 2 = t}) fun q hq => by
      obtain ⟨r, -, rfl⟩ := (segment_eq_image' ℝ _ _).le hq
      simpa [Fin.succ_ne_zero] using hp
  simpa using h

/-- The points `(0, √(1 - s), 0, 0)` form a horizontal line for the product of flat metrics. -/
theorem isTransportLine_coneAxis {I : Set ℝ} (hI : ∀ s ∈ I, s < 1) :
    IsTransportLine (fun p : EuclideanSpace ℂ (Fin 4) => ‖p 0‖ ^ 2 / 4 + ∑ i : Fin 3,
      ‖p i.succ‖ ^ 2 / 4) (fun s => {p | ∑ i : Fin 3, p i.succ ^ 2 = ((1 - s : ℝ) : ℂ)}) 0
      (fun s => √(1 - s) • EuclideanSpace.single 1 1) I := by
  intro s hs
  have h0 := sub_pos.2 (hI s hs)
  refine ⟨by simp [Fin.sum_univ_three, ← Complex.ofReal_pow, Real.sq_sqrt h0.le], _,
    ((((hasDerivAt_id s).const_sub 1).sqrt h0.ne').smul_const _).hasDerivWithinAt, fun w hw => ?_⟩
  simp only [norm_sq_zero_add_sum, zero_mul, add_zero]
  rw [kahlerForm_flat, symplecticForm, ← Complex.coe_smul, inner_smul_left,
    EuclideanSpace.inner_single_left, apply_one_eq_zero_of_mem_tangent (hI s hs) hw, mul_zero,
    mul_zero, Complex.zero_im]

/-- The line ends in the vertex. -/
theorem tendsto_coneAxis : Tendsto
    (fun s : ℝ => √(1 - s) • EuclideanSpace.single (1 : Fin 4) (1 : ℂ)) (𝓝[<] 1) (𝓝 0) := by
  simpa using ((by fun_prop : Continuous fun s : ℝ => √(1 - s) •
    EuclideanSpace.single (1 : Fin 4) (1 : ℂ)).tendsto 1).mono_left nhdsWithin_le_nhds

/-- The vertex as a point of the line of critical points. -/
theorem zero_mem_single_image :
    (0 : EuclideanSpace ℂ (Fin 4)) ∈ EuclideanSpace.single 0 '' {(0 : ℂ)} :=
  ⟨0, rfl, PiLp.ext fun i => by simp⟩

end KahlerPotential
