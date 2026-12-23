/-
The brackets of a frame which is flat up to rotation.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat

/-!
# Brackets on a region flat up to rotation

The frame is a turn, constant along the last field, of commuting fields with the same last field.
So the bracket of two of its fields is horizontal and the last field commutes with the others.

## Main results

* `SeibergWitten.Cylinder.IsRotatedFlatRegion.structureFunction_eq_zero`: structure functions.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.mlieBracket_two`: brackets with the last field.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.frameDivergence_two_eq`: the last field has no
  divergence.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace SeibergWitten.Cylinder.IsRotatedFlatRegion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {x : M} (h : IsRotatedFlatRegion he u U)
include h

omit [FiniteDimensional ℝ E] in
/-- The turned fields are differentiable. -/
theorem mdifferentiableAt_flatField (hx : x ∈ U) (i : Fin 3) :
    MDiffAt (T% (flatField he u i)) x := by
  have hs : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, flatField he u i y⟩ : TangentBundle I M)) U :=
    ContMDiffOn.sum_section fun k _ =>
      (h.contMDiffOn_axisTurn i k).smul_section ((he.contMDiffOn k).mono (subset_univ U))
  exact (hs.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
/-- The first two fields are combinations of the turned ones, constant along the last. -/
theorem exists_eq_smul_flatField (hx : x ∈ U) {p : Fin 3} (hp : p ≠ 2) :
    ∃ a c : M → ℝ, MDiffAt a x ∧ MDiffAt c x ∧ frameDeriv e 2 a x = 0 ∧ frameDeriv e 2 c x = 0 ∧
      e p =ᶠ[𝓝 x] a • flatField he u 0 + c • flatField he u 1 := by
  set n := direction he u
  set P : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun m => ContinuousLinearMap.proj m
  have hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) n x :=
    (h.contMDiffOn_direction.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hL : ∀ L : (Fin 3 → ℝ) →L[ℝ] ℝ,
      MDiffAt (fun y => L (n y)) x ∧ frameDeriv e 2 (fun y => L (n y)) x = 0 := fun L =>
    ⟨(L.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp x hd, by
      rw [frameDeriv_clm_apply e 2 L hd, h.frameDeriv_direction x hx, map_zero]⟩
  have hev : ∀ᶠ y in 𝓝 x, n y 0 * n y 0 + n y 1 * n y 1 = 1 := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    have h1 := h.sum_direction_sq y hy
    rw [Fin.sum_univ_three, h.direction_two y hy] at h1
    linarith
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · refine ⟨fun y => P 0 (n y), fun y => (-P 1) (n y), (hL _).1, (hL _).1, (hL _).2, (hL _).2, ?_⟩
    filter_upwards [hev] with y hy
    simp only [Pi.add_apply, Pi.smul_apply', flatField, Fin.sum_univ_three, P]
    simp [axisTurn, smul_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, ← sub_eq_add_neg, ← sub_smul,
      show n y 0 * direction he u y 0 + n y 1 * direction he u y 1 = 1 from hy,
      show n y 0 * direction he u y 1 - n y 1 * direction he u y 0 = 0 from
        sub_eq_zero.2 (mul_comm _ _), one_smul, zero_smul, add_zero]
  · refine ⟨fun y => P 1 (n y), fun y => P 0 (n y), (hL _).1, (hL _).1, (hL _).2, (hL _).2, ?_⟩
    filter_upwards [hev] with y hy
    simp only [Pi.add_apply, Pi.smul_apply', flatField, Fin.sum_univ_three, P]
    simp [axisTurn, smul_smul, smul_add]
    rw [add_add_add_comm, ← sub_eq_add_neg, ← sub_smul, ← add_smul,
      show n y 1 * direction he u y 1 + n y 0 * direction he u y 0 = 1 from
        (add_comm _ _).trans hy,
      show n y 1 * direction he u y 0 - n y 0 * direction he u y 1 = 0 from
        sub_eq_zero.2 (mul_comm _ _), one_smul, zero_smul, zero_add]

/-- **The last field commutes with the others.** -/
theorem mlieBracket_two (hx : x ∈ U) {i j : Fin 3} (hij : i = 2 ∨ j = 2) :
    VectorField.mlieBracket I (e i) (e j) x = 0 := by
  have key : ∀ p, VectorField.mlieBracket I (e p) (e 2) x = 0 := fun p => by
    by_cases hp : p = 2
    · simp [hp]
    obtain ⟨a, c, ha, hc, ha0, hc0, hev⟩ := h.exists_eq_smul_flatField hx hp
    have h2 : e 2 =ᶠ[𝓝 x] flatField he u 2 :=
      Eventually.of_forall fun y => (flatField_two (he := he) y).symm
    have hd := h.mdifferentiableAt_flatField hx
    rw [hev.mlieBracket_vectorField_eq h2,
      VectorField.mlieBracket_add_left (ha.smul_section (hd 0)) (hc.smul_section (hd 1)),
      VectorField.mlieBracket_smul_left ha (hd 0), VectorField.mlieBracket_smul_left hc (hd 1),
      h.mlieBracket_flatField x hx, h.mlieBracket_flatField x hx, flatField_two]
    have h1 : mvfderiv I a x (e 2 x) = 0 := ha0
    have h1' : mvfderiv I c x (e 2 x) = 0 := hc0
    simp [h1, h1']
  rcases hij with rfl | rfl
  · rw [VectorField.mlieBracket_swap_apply, key, neg_zero]
  · exact key i

/-- **Structure functions with an index of the last field vanish.** -/
theorem structureFunction_eq_zero (hx : x ∈ U) {i j k : Fin 3} (hijk : i = 2 ∨ j = 2 ∨ k = 2) :
    structureFunction he i j k x = 0 := by
  unfold structureFunction
  by_cases hij : i = 2 ∨ j = 2
  · rw [h.mlieBracket_two hx hij, map_zero]
  simp only [not_or] at hij
  obtain rfl : k = 2 := (hijk.resolve_left hij.1).resolve_left hij.2
  obtain ⟨a, c, ha, hc, -, -, hi⟩ := h.exists_eq_smul_flatField hx hij.1
  obtain ⟨a', c', ha', hc', -, -, hj⟩ := h.exists_eq_smul_flatField hx hij.2
  have hd := h.mdifferentiableAt_flatField hx
  have h0 : ∀ p : Fin 3, p ≠ 2 → he.coeff 2 x (flatField he u p x) = 0 := fun p hp => by
    simp only [flatField, map_sum, map_smul, he.coeff_self (mem_univ x)]
    fin_cases p <;> simp_all [axisTurn]
  rw [hi.mlieBracket_vectorField_eq hj,
    VectorField.mlieBracket_add_left (ha.smul_section (hd 0)) (hc.smul_section (hd 1)),
    VectorField.mlieBracket_smul_left ha (hd 0), VectorField.mlieBracket_smul_left hc (hd 1),
    VectorField.mlieBracket_add_right (ha'.smul_section (hd 0)) (hc'.smul_section (hd 1)),
    VectorField.mlieBracket_smul_right ha' (hd 0), VectorField.mlieBracket_smul_right hc' (hd 1),
    VectorField.mlieBracket_add_right (ha'.smul_section (hd 0)) (hc'.smul_section (hd 1)),
    VectorField.mlieBracket_smul_right ha' (hd 0), VectorField.mlieBracket_smul_right hc' (hd 1),
    h.mlieBracket_flatField x hx, h.mlieBracket_flatField x hx, h.mlieBracket_flatField x hx,
    h.mlieBracket_flatField x hx]
  simp [h0]

/-- **The last field has no divergence.** -/
theorem frameDivergence_two_eq (hx : x ∈ U) : frameDivergence he 2 x = 0 := by
  unfold frameDivergence
  exact Finset.sum_eq_zero fun l _ => h.structureFunction_eq_zero hx (by simp)

end SeibergWitten.Cylinder.IsRotatedFlatRegion
