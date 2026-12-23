/-
Functions given along torus ends, and the ends read at any height.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndFrame

/-!
# Data along whole ends

A periodic function of three-space which is a given function below some height extends it along an
end.  An end read at any height is a collar of every width, and a frame which is the turned
coordinate frame above a height is adapted to all these collars.

## Main results

* `SeibergWitten.Cylinder.exists_extension_ends`: the extension.
* `SeibergWitten.Cylinder.isTorusCollar_shift`: the end read at a height.
* `SeibergWitten.Cylinder.isAdaptedFrame_shift`: the frame there.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Φ : (Fin 3 → ℝ) → M} {L : AddSubgroup (Fin 3 → ℝ)}

theorem mem_slab_abs_add_one (y : Fin 3 → ℝ) : y ∈ slab (|y 2| + 1) :=
  lt_add_one (a := |y 2|)

/-- A collar of every width is injective up to its periods. -/
theorem sub_mem_periods (hΦ : ∀ ℓ, IsTorusCollar I Φ L ℓ) {y z : Fin 3 → ℝ} (h : Φ y = Φ z) :
    z - y ∈ L :=
  ((hΦ (max |y 2| |z 2| + 1)).eq_iff y
    (mem_slab.2 ((le_max_left |y 2| |z 2|).trans_lt (lt_add_one _))) z
    (mem_slab.2 ((le_max_right |y 2| |z 2|).trans_lt (lt_add_one _)))).1 h

/-- A collar of every width is smooth. -/
theorem contMDiffAt_end (hΦ : ∀ ℓ, IsTorusCollar I Φ L ℓ) (y : Fin 3 → ℝ) :
    ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) I ∞ Φ y :=
  (hΦ _).contMDiffAt (mem_slab_abs_add_one y)

/-- The differential of an end read at a height. -/
theorem mfderiv_shift (hΦ : ∀ ℓ, IsTorusCollar I Φ L ℓ) (c : ℝ) (y v : Fin 3 → ℝ) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (fun z => Φ (z + Pi.single 2 c)) y v : E) =
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (y + Pi.single 2 c) v := by
  have hT : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (fun z : Fin 3 → ℝ => z + Pi.single 2 c) y (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y).add_const _)
  have hd := (((contMDiffAt_end hΦ (y + Pi.single 2 c)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp y hT).mfderiv
  exact congrArg (fun D : (Fin 3 → ℝ) →L[ℝ] E => D v) hd

/-- **An end read at a height is a collar of every width.** -/
theorem isTorusCollar_shift (hΦ : ∀ ℓ, IsTorusCollar I Φ L ℓ) (c w : ℝ) :
    IsTorusCollar I (fun y => Φ (y + Pi.single 2 c)) L w := by
  refine ⟨fun y _ => ((contMDiffAt_end hΦ _).comp y
    (contMDiffAt_iff_contDiffAt.2 (contDiffAt_id.add contDiffAt_const))).contMDiffWithinAt,
    fun y _ => ?_, fun l hl => (hΦ 0).horizontal l hl, fun y _ z _ => ?_, (hΦ 0).exists_basis⟩
  · set D : (Fin 3 → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (fun z => Φ (z + Pi.single 2 c)) y
    set D' : (Fin 3 → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ (y + Pi.single 2 c)
    have hD : D = D' := ContinuousLinearMap.ext fun v => mfderiv_shift hΦ c y v
    have hb : Bijective D' :=
      (hΦ _).bijective_mfderiv _ (mem_slab_abs_add_one (y + Pi.single 2 c : Fin 3 → ℝ))
    show Bijective D
    rw [hD]
    exact hb
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · simpa using sub_mem_periods hΦ h
    · have := (hΦ (|(y + Pi.single 2 c : Fin 3 → ℝ) 2| + 1)).apply_add h (mem_slab_abs_add_one _)
      rw [show y + Pi.single 2 c + (z - y) = z + Pi.single 2 c by abel] at this
      exact this.symm

/-- **A frame which is the turned coordinate frame above a height is adapted** to the end read
there. -/
theorem isAdaptedFrame_shift (hΦ : ∀ ℓ, IsTorusCollar I Φ L ℓ)
    {e : Fin 3 → (x : M) → TangentSpace I x} {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hφ2 : φ (Pi.single 2 1) = 0) (hφL : ∀ l ∈ L, ∃ n : ℤ, φ l = n * (2 * Real.pi)) {a : ℝ}
    (he : ∀ y : Fin 3 → ℝ, a < y 2 → ∀ j, (e j (Φ y) : E) =
      ∑ k, axisRotation (φ y) j k • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) : E))
    {c w : ℝ} (hcw : a ≤ c - w) :
    IsAdaptedFrame I (fun y => Φ (y + Pi.single 2 c)) L w e φ := by
  refine ⟨hφ2, hφL, fun y hy j => ?_⟩
  have hy2 : a < (y + Pi.single 2 c : Fin 3 → ℝ) 2 := by
    have := abs_lt.1 (show |y 2| < w from hy)
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith
  have hφy : φ (y + Pi.single 2 c) = φ y := by
    rw [map_add, show (Pi.single 2 c : Fin 3 → ℝ) = c • Pi.single 2 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, hφ2, smul_zero, add_zero]
  refine (he _ hy2 j).trans ?_
  rw [hφy]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (fun v : E => axisRotation (φ y) j k • v) (mfderiv_shift hΦ c y _).symm

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] {ι : Type*} [Finite ι]
  {Φ : ι → (Fin 3 → ℝ) → M} {L : ι → AddSubgroup (Fin 3 → ℝ)}

/-- **Functions given on ends.**  Periodic smooth functions on disjoint ends which are the given
function below a height extend it smoothly. -/
theorem exists_extension_ends {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hΦ : ∀ i ℓ, IsTorusCollar I (Φ i) (L i) ℓ)
    (hdisj : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j))) {c : ℝ}
    (hclosed : ∀ i, IsClosed (Φ i '' {y | c ≤ y 2}))
    {d : M → V} (hd : ContMDiff I 𝓘(ℝ, V) ∞ d) {f : ι → (Fin 3 → ℝ) → V}
    (hf : ∀ i, ∀ y, ∀ l ∈ L i, f i (y + l) = f i y) (hfs : ∀ i, ContDiff ℝ ∞ (f i))
    (hedge : ∀ i y, y 2 < c → f i y = d (Φ i y)) :
    ∃ g : M → V, ContMDiff I 𝓘(ℝ, V) ∞ g ∧ (∀ i y, g (Φ i y) = f i y) ∧
      ∀ x, (∀ i, x ∉ Φ i '' {y | c ≤ y 2}) → g x = d x := by
  classical
  let g : M → V := fun x =>
    if h : ∃ i y, Φ i y = x then f h.choose h.choose_spec.choose else d x
  have hg : ∀ i y, g (Φ i y) = f i y := fun i y => by
    have h : ∃ j z, Φ j z = Φ i y := ⟨i, y, rfl⟩
    simp only [g, dif_pos h]
    have hj : h.choose = i := by
      by_contra hne
      exact (hdisj hne).le_bot ⟨⟨_, h.choose_spec.choose_spec⟩, y, rfl⟩
    have key : ∀ j z, j = i → Φ j z = Φ i y → f j z = f i y := fun j z hj hz => by
      subst hj
      rw [← add_sub_cancel z y]
      exact (hf j z _ (sub_mem_periods (hΦ j) hz)).symm
    exact key _ _ hj h.choose_spec.choose_spec
  have hout : ∀ x, (∀ i, x ∉ Φ i '' {y | c ≤ y 2}) → g x = d x := fun x hx => by
    by_cases h : ∃ i y, Φ i y = x
    · obtain ⟨i, y, rfl⟩ := h
      rw [hg]
      exact hedge i y (not_le.1 fun hc => hx i ⟨y, hc, rfl⟩)
    · simp only [g, dif_neg h]
  refine ⟨g, fun x => ?_, hg, hout⟩
  by_cases h : ∃ i y, Φ i y = x
  · obtain ⟨i, y, rfl⟩ := h
    have hy := mem_slab_abs_add_one y
    refine ((hΦ i _).contMDiffAt_collarExtend (d := fun _ => (0 : V))
      (fun z _ => hf i z) (fun z _ => (hfs i).contDiffAt) hy).congr_of_eventuallyEq ?_
    filter_upwards [(hΦ i (|y 2| + 1)).isOpen_image.mem_nhds (mem_image_of_mem _ hy)] with x hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hg, (hΦ i _).collarExtend_apply (fun z _ => hf i z) hz]
  · refine (hd x).congr_of_eventuallyEq ?_
    have hev : ∀ i, ∀ᶠ z in 𝓝 x, z ∉ Φ i '' {y | c ≤ y 2} := fun i =>
      (hclosed i).isOpen_compl.mem_nhds fun ⟨y, _, hy⟩ => h ⟨i, y, hy⟩
    filter_upwards [eventually_all.2 hev] with z hz
    exact hout z hz

end SeibergWitten.Cylinder
