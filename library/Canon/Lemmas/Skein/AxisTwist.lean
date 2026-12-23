/-
Framed knots along a coordinate axis of a quotient of `ℝ³` by the lattice `ℤ² × 0`.
-/
import Canon.Lemmas.Skein.CoreSpan
import Canon.Lemmas.Skein.CoverTwist
import Canon.Lemmas.Analysis.NormalBand

/-!
# Framed knots along the first coordinate axis

Let `π : ℝ³ → M` be an orientation-preserving map whose fibres are the cosets of the lattice
`ℤ² × 0`.  The first coordinate axis is a core; the upright band over it, the strip of the
points `(s, 0, t)` with `|t| ≤ 1`, is a band modulo the lattice.  Every framed knot with the
axis as core has the same core as the upright band, so that its class in the skein module of
`M` is the product of the class of the upright band by a power of `-A³`
(`Skein.IsLatticeCover.exists_zpow_smul_mk_eq_of_core_eq`).

## Main results

* `Skein.isBandFamilyMod_axis_upright`, `Skein.bandSet_axis_upright`: the upright band over the
  first axis.
* `Skein.coreKnotSpan_axis_le`: the classes of the framed knots along the first axis are
  multiples of the class of the upright band.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {π : EuclideanSpace ℝ (Fin 3) → M}

/-- The upright band over the first coordinate axis of `ℝ³`: the point of parameter `(s, t)` is
`(s, 0, t)`. -/
theorem bandMap_axis_upright (s t : ℝ) :
    NormalBand.bandMap (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      (fun _ => !₂[0, 0, 1]) (s, t) = !₂[s, 0, t] := by
  ext k
  fin_cases k <;> simp [NormalBand.bandMap]

/-- The upright band over the first coordinate axis is a band modulo the lattice `ℤ² × 0`. -/
theorem isBandFamilyMod_axis_upright :
    IsBandFamilyMod gridLattice ![NormalBand.bandMap
      (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) fun _ => !₂[0, 0, 1]] := by
  set B : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := NormalBand.bandMap
    (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) fun _ => !₂[0, 0, 1] with hB
  -- the band is a linear map
  set Λ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
    with hΛ
  have hΛB : B = Λ := by
    funext p
    rw [hB, show p = (p.1, p.2) from rfl, bandMap_axis_upright]
    ext k
    fin_cases k <;> simp [hΛ]
  have happ : ∀ s t : ℝ, B (s, t) = !₂[s, 0, t] := bandMap_axis_upright
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' _ _ h => ?_⟩
  · fin_cases i
    show ContDiff ℝ ∞ B
    rw [hΛB]
    exact Λ.contDiff
  · fin_cases i
    show B (s + 1, t) - B (s, t) ∈ gridLattice
    rw [happ, happ]
    refine mem_gridLattice.2 ⟨⟨1, ?_⟩, ⟨0, ?_⟩, ?_⟩ <;> simp
  · fin_cases i
    show Function.Injective (fderiv ℝ B (s, t))
    rw [hΛB, Λ.fderiv]
    intro q q' h
    have c0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have c2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp [hΛ] at c0 c2
    exact Prod.ext c0 c2
  · fin_cases i
    fin_cases j
    replace h : B (s, t) - B (s', t') ∈ gridLattice := h
    rw [happ, happ] at h
    obtain ⟨⟨a, ha⟩, -, h2⟩ := mem_gridLattice.1 h
    simp at ha h2
    exact ⟨rfl, by linarith, -a, by push_cast; linarith⟩

/-- The upright band over the first coordinate axis sweeps out the strip of the points of the
plane `p 1 = 0` at height at most `1` in absolute value. -/
theorem bandSet_axis_upright :
    bandSet ![NormalBand.bandMap (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)))
      fun _ => !₂[0, 0, 1]] = {p | p 1 = 0 ∧ p 2 ∈ Icc (-1 : ℝ) 1} := by
  set B : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := NormalBand.bandMap
    (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) fun _ => !₂[0, 0, 1] with hB
  have happ : ∀ s t : ℝ, B (s, t) = !₂[s, 0, t] := bandMap_axis_upright
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    fin_cases i
    show (B (s, t)) 1 = 0 ∧ (B (s, t)) 2 ∈ Icc (-1 : ℝ) 1
    rw [happ]
    simpa using abs_le.1 ht
  · rintro ⟨h1, h2⟩
    refine ⟨0, x 0, x 2, abs_le.2 h2, ?_⟩
    show B (x 0, x 2) = x
    rw [happ]
    ext k
    fin_cases k <;> simp [h1]

/-- **Framed knots along the first axis.**  Through an orientation-preserving map `π` of `ℝ³`
with the cosets of `ℤ² × 0` as fibres, the class of every framed knot whose core is the first
coordinate axis is a multiple of the class of the upright band `{p | p 1 = 0 ∧ |p 2| ≤ 1}` over
the axis: the two have the same core, so their classes differ by a power of `-A³`. -/
theorem coreKnotSpan_axis_le [T2Space M] (hπ : IsLatticeCover I π gridLattice)
    {o : Manifold.Orientation I M} (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (R : Type*) [CommRing R] (A : Rˣ) {L₀ : FramedLink I M}
    (hL₀ : (L₀ : Set M) = π '' {p | p 1 = 0 ∧ p 2 ∈ Icc (-1 : ℝ) 1}) :
    coreKnotSpan hπ o R A (fun s => !₂[s, 0, 0]) ≤ Submodule.span R {SkeinModule.mk o R A L₀} := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨w, L, -, -, hbw, hL, rfl⟩
  have e₀ : L₀ = hπ.link isBandFamilyMod_axis_upright :=
    FramedLink.ext (by rw [hL₀, hπ.coe_link, bandSet_axis_upright])
  have e : L = hπ.link hbw := FramedLink.ext (by rw [hL, hπ.coe_link])
  obtain ⟨k, hk⟩ := hπ.exists_zpow_smul_mk_eq_of_core_eq ho R A isBandFamilyMod_axis_upright hbw
    (fun i s => by fin_cases i; simp [NormalBand.bandMap])
  rw [e, hk, ← e₀]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end Skein
