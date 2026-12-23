/-
Fields which are the first coordinate field on the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndExtension
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The field of the ends of an adapted frame

A frame which is the turned coordinate frame on disjoint ends has a field without zeros which is
the first coordinate field far enough out: behind it is the last field of the frame, and between
it turns from the one to the other.  The outer halves of the ends are then flat up to rotation,
and the turned fields are the coordinate fields.

## Main results

* `SeibergWitten.Cylinder.exists_field_of_isAdaptedEnd`: the field and the region.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function Manifold

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A frame which is the coordinate frame turned by an angle expresses the first coordinate
vector by the cosine and sine. -/
theorem sum_smul_eq_single_zero {Φ : (Fin 3 → ℝ) → M} {y : Fin 3 → ℝ} {t : ℝ}
    (hy : ∀ j, (e j (Φ y) : E) =
      ∑ k, axisRotation t j k • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) : E)) :
    ∑ j, (![Real.cos t, Real.sin t, 0] : Fin 3 → ℝ) j • (e j (Φ y) : E) =
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single 0 1) : E) := by
  refine Eq.trans ?_ (sum_axisTurn_smul_sum (E := E) t (fun k =>
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) : E)) 0)
  refine Finset.sum_congr rfl fun k _ => congrArg₂ (fun (r : ℝ) (v : E) => r • v) ?_ (hy k)
  fin_cases k <;> simp [axisTurn]

omit [FiniteDimensional ℝ E] in
/-- Where the frame is the turned coordinate frame and the direction is the angle, the turned
fields are the coordinate fields. -/
theorem flatField_eq_single {u : (x : M) → TangentSpace I x} {Φ : (Fin 3 → ℝ) → M}
    {y : Fin 3 → ℝ} {t : ℝ} (hd : direction he u (Φ y) = ![Real.cos t, Real.sin t, 0])
    (hy : ∀ j, (e j (Φ y) : E) =
      ∑ k, axisRotation t j k • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) : E)) (k : Fin 3) :
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single k 1) : E) = flatField he u k (Φ y) := by
  have h1 : (flatField he u k (Φ y) : E) =
      ∑ j, axisTurn ![Real.cos t, Real.sin t, 0] k j • (e j (Φ y) : E) := by
    simp only [flatField, hd]
  exact ((h1.trans (Finset.sum_congr rfl fun j _ => congrArg (fun v : E =>
    axisTurn _ k j • v) (hy j))).trans (sum_axisTurn_smul_sum (E := E) t
      (fun m => (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I Φ y (Pi.single m 1) : E)) k)).symm

variable {ι : Type*} [Finite ι] {Φ : ι → (Fin 3 → ℝ) → M} {L : ι → AddSubgroup (Fin 3 → ℝ)}
  {φ : ι → (Fin 3 → ℝ) →L[ℝ] ℝ}

/-- A field without zeros which is the first coordinate field of the ends above height `-1/8`. -/
theorem exists_field_eq_single (he : IsLocalFrameOn I E ∞ e univ)
    (hΦ : ∀ i ℓ, IsTorusCollar I (Φ i) (L i) ℓ)
    (hdisj : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    (hclosed : ∀ i, IsClosed (Φ i '' {y | -(1 / 4) ≤ y 2}))
    (hφL : ∀ i, ∀ l ∈ L i, ∃ n : ℤ, φ i l = n * (2 * Real.pi))
    (hφe : ∀ i (y : Fin 3 → ℝ), -(1 / 2) < y 2 → ∀ j, (e j (Φ i y) : E) =
      ∑ k, axisRotation (φ i y) j k • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y (Pi.single k 1) : E)) :
    ∃ u : (x : M) → TangentSpace I x, IsEndField he u u ∧ ∀ i (y : Fin 3 → ℝ), -(1 / 8) < y 2 →
      (u (Φ i y) : E) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y (Pi.single 0 1) := by
  let ρ : ℝ → ℝ := fun t => Real.smoothTransition (8 * t + 2)
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have h2 : ContDiff ℝ ∞ fun y : Fin 3 → ℝ => ρ (y 2) := hρ.comp (contDiff_apply ℝ ℝ 2)
  let f : ι → (Fin 3 → ℝ) → Fin 3 → ℝ := fun i y =>
    ![ρ (y 2) * Real.cos (φ i y), ρ (y 2) * Real.sin (φ i y), 1 - ρ (y 2)]
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by
    refine contDiff_pi.2 fun k => ?_
    fin_cases k <;> simp [f]
    · exact h2.mul (φ i).contDiff.cos
    · exact h2.mul (φ i).contDiff.sin
    · exact contDiff_const.sub h2
  obtain ⟨c, hc, hcΦ, hcout⟩ := exists_extension_ends hΦ hdisj hclosed
    (d := fun _ : M => (Pi.single 2 1 : Fin 3 → ℝ)) contMDiff_const (f := f)
    (fun i y l hl => by
      obtain ⟨m, hm⟩ := hφL i l hl
      have h : (y + l) 2 = y 2 := by simp [(hΦ i 1).horizontal l hl]
      simp only [f, h, map_add, hm, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi])
    hfs (fun i y hy => by
      have h0 : ρ (y 2) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      funext k
      fin_cases k <;> simp [f, h0])
  refine ⟨fun x => ∑ k, c x k • e k x, ⟨ContMDiff.sum_section fun k _ =>
    ((contMDiff_pi_space.1 hc k).smul_section (contMDiff_totalSpace_of_isLocalFrameOn he k)),
    fun x h0 => ?_, ∅, isCompact_empty, fun _ _ => rfl⟩, fun i y hy => ?_⟩
  · have hc0 : ∀ k, c x k = 0 := fun k => by
      have h4 := he.coeff_sum_smul (mem_univ x) (c x) k
      rw [show (∑ k, c x k • e k x) = 0 from h0, map_zero] at h4
      exact h4.symm
    by_cases h : ∀ i, x ∉ Φ i '' {y | -(1 / 4) ≤ y 2}
    · simpa [hcout x h] using hc0 2
    · push Not at h
      obtain ⟨i, y, -, rfl⟩ := h
      rw [hcΦ] at hc0
      have e0 := hc0 0
      have e1 := hc0 1
      have e2 := hc0 2
      simp [f] at e0 e1 e2
      have := Real.sin_sq_add_cos_sq (φ i y)
      have h1 : ρ (y 2) = 1 := by linarith
      simp only [h1, one_ne_zero, false_or] at e0 e1
      rw [e0, e1] at this
      norm_num at this
  · have h1 : ρ (y 2) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    refine Eq.trans ?_ (sum_smul_eq_single_zero (hφe i y (by linarith)))
    refine Finset.sum_congr rfl fun k _ => congrArg (fun r : ℝ => r • (e k (Φ i y) : E)) ?_
    rw [hcΦ]
    simp [f, h1]

variable [BoundarylessManifold I M]

/-- **The field of the ends and its region.** -/
theorem exists_field_of_isAdaptedEnd (he : IsLocalFrameOn I E ∞ e univ)
    (hΦ : ∀ i ℓ, IsTorusCollar I (Φ i) (L i) ℓ)
    (hdisj : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    (hclosed : ∀ i, IsClosed (Φ i '' {y | -(1 / 4) ≤ y 2}))
    (hφ2 : ∀ i, φ i (Pi.single 2 1) = 0)
    (hφL : ∀ i, ∀ l ∈ L i, ∃ n : ℤ, φ i l = n * (2 * Real.pi))
    (hφe : ∀ i (y : Fin 3 → ℝ), -(1 / 2) < y 2 → ∀ j, (e j (Φ i y) : E) =
      ∑ k, axisRotation (φ i y) j k • (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y (Pi.single k 1) : E)) :
    ∃ u : (x : M) → TangentSpace I x, IsEndField he u u ∧
      IsRotatedFlatRegion he u (⋃ i, Φ i '' {y | -(1 / 8) < y 2}) ∧
      ∀ i (y : Fin 3 → ℝ), -(1 / 8) < y 2 → ∀ k,
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) I (Φ i) y (Pi.single k 1) : E) = flatField he u k (Φ i y) := by
  obtain ⟨u, hu, hfirst⟩ := exists_field_eq_single he hΦ hdisj hclosed hφL hφe
  set U := ⋃ i, Φ i '' {y | -(1 / 8) < y 2} with hU
  have hsl : ∀ {c : ℝ} {z : Fin 3 → ℝ}, z ∈ slab (c + 1 / 8) →
      -(1 / 8) < (z + Pi.single 2 c : Fin 3 → ℝ) 2 := fun {c z} hz => by
    have := abs_lt.1 (show |z 2| < c + 1 / 8 from hz)
    simp only [Pi.add_apply, Pi.single_eq_same]
    linarith
  -- the part of an end about a height is a collar of an adapted frame
  have hreg : ∀ i (c : ℝ),
      IsRotatedFlatRegion he u ((fun z => Φ i (z + Pi.single 2 c)) '' slab (c + 1 / 8)) ∧
      (fun z => Φ i (z + Pi.single 2 c)) '' slab (c + 1 / 8) ⊆ U := fun i c => by
    refine ⟨(isAdaptedFrame_shift (hΦ i) (hφ2 i) (hφL i) (hφe i) (c := c) (w := c + 1 / 8)
      (by norm_num)).isRotatedFlatRegion (isTorusCollar_shift (hΦ i) c _) fun z hz => ?_, ?_⟩
    · exact (hfirst i _ (hsl hz)).trans (mfderiv_shift (hΦ i) c z _).symm
    · rintro _ ⟨z, hz, rfl⟩
      exact mem_iUnion.2 ⟨i, _, hsl hz, rfl⟩
  have hmid : ∀ y : Fin 3 → ℝ, -(1 / 8) < y 2 → y - Pi.single 2 (y 2) ∈ slab (y 2 + 1 / 8) :=
    fun y hy => by
      simp only [mem_slab, Pi.sub_apply, Pi.single_eq_same, sub_self, abs_zero]
      linarith
  have hpt : ∀ x ∈ U, ∃ S, x ∈ S ∧ IsRotatedFlatRegion he u S ∧ S ⊆ U := fun x hx => by
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨hS, hSU⟩ := hreg i (y 2)
    exact ⟨(fun z => Φ i (z + Pi.single 2 (y 2))) '' slab (y 2 + 1 / 8),
      ⟨y - Pi.single 2 (y 2), hmid y hy, congrArg (Φ i) (sub_add_cancel _ _)⟩, hS, hSU⟩
  choose S hxS hS hSU using hpt
  refine ⟨u, hu, ⟨isOpen_iff_mem_nhds.2 fun x hx => Filter.mem_of_superset
        ((hS x hx).isOpen.mem_nhds (hxS x hx)) (hSU x hx),
      fun x hx => ((hS x hx).contMDiffOn_direction.contMDiffAt
        ((hS x hx).isOpen.mem_nhds (hxS x hx))).contMDiffWithinAt,
      fun x hx => (hS x hx).direction_two x (hxS x hx),
      fun x hx => (hS x hx).sum_direction_sq x (hxS x hx),
      fun x hx => (hS x hx).frameDeriv_direction x (hxS x hx),
      fun x hx => (hS x hx).mlieBracket_flatField x (hxS x hx)⟩,
    fun i y hy k => flatField_eq_single ?_ (hφe i y (by linarith)) k⟩
  have hd := (isAdaptedFrame_shift (hΦ i) (hφ2 i) (hφL i) (hφe i) (c := y 2) (w := y 2 + 1 / 8)
    (by norm_num)).direction_apply (he := he) (u := u) (hmid y hy)
    ((hfirst i _ (by simpa using hy)).trans (mfderiv_shift (hΦ i) (y 2) _ _).symm)
  have hφy : φ i (y - Pi.single 2 (y 2)) = φ i y := by
    rw [map_sub, show (Pi.single 2 (y 2) : Fin 3 → ℝ) = y 2 • Pi.single 2 1 by
      rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, hφ2, smul_zero, sub_zero]
  simp only [sub_add_cancel, hφy] at hd
  exact hd

end SeibergWitten.Cylinder
