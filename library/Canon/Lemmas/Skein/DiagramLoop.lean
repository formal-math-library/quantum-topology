/-
The trivial loop rule of stated diagrams holds in the stated skein module.
-/
import Canon.Lemmas.Skein.DiagramPictures
import Canon.Lemmas.Skein.NLinkEnds
import Canon.Lemmas.Skein.StackAbove
import Canon.Lemmas.Skein.VerticalTangle

/-!
# A trivial loop of a diagram is a trivial loop of the stated skein module

The rewriting rule that removes a trivial loop of a stated diagram (`Skein.PositiveDiagram.Step`,
`Skein.StatedTangle.IsDiagramLoopUnion`) uses the standard flat annulus turned upright
(`Skein.ribbonLoop`), since a diagram is given by a tangle with vertical framing.  The upright
annulus is isotopic to the flat one inside the coordinate ball, away from the rest of the
tangle, so the rule holds in the stated skein module.

## Main statements

* `Skein.TangleStack.isTangleParam_append_tiltedBand`: a boundary tangle together with a tilted
  band in a coordinate ball that misses it is a boundary tangle.
* `Skein.StatedTangle.isotopicB_of_union_tiltedBand`: turning the band about its middle line is
  an isotopy of the union.
* `Skein.StatedSkein.mk_of_isDiagramLoopUnion`: the trivial loop rule.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-- The tilted bands sweep out subsets of the standard ball. -/
theorem bandSet_tiltedBand_subset_standardBall (θ : ℝ) :
    bandSet (fun _ : Fin 1 => tiltedBand θ) ⊆ standardBall := by
  rintro x ⟨-, s, t, ht, rfl⟩
  exact tiltedBand_mem_standardBall θ ht

/-- The set swept out by the bands of a system together with the image of a tilted band under a
map `φ`. -/
theorem TangleStack.bandSystemSet_append_tiltedBand {M : Type*} {n m : ℕ}
    (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M) (θ : ℝ) :
    bandSystemSet (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand θ)
        (Fin.append a fun j : Fin 0 => j.elim0) =
      bandSystemSet c a ∪ φ '' bandSet (fun _ : Fin 1 => tiltedBand θ) := by
  rw [bandSystemSet_append, bandSystemSet_fin_zero_right, bandSet_comp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

namespace TangleStack

variable {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}

/-- A boundary tangle together with the image of a tilted band under an oriented coordinate
ball whose standard ball misses the tangle is a boundary tangle. -/
theorem isTangleParam_append_tiltedBand (hca : IsTangleParam I X c a)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hdisj : Disjoint (φ '' standardBall) (bandSystemSet c a)) (θ : ℝ) :
    IsTangleParam I X (Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand θ)
      (Fin.append a fun j : Fin 0 => j.elim0) := by
  have hband : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => φ ∘ tiltedBand θ :=
    SkeinModule.isBandFamily_comp_tiltedBand hφ θ
  refine isTangleParam_append_of_ends hca (isTangleParam_of_isBandFamily hband _) ?_ ?_
  · rw [bandSystemSet_fin_zero_right, bandSet_comp]
    exact (hdisj.mono_left (image_mono (bandSet_tiltedBand_subset_standardBall θ))).symm
  · intro p _ q hq _ hqb
    rw [bandSystemSet_fin_zero_right] at hq
    obtain ⟨i, s, t, ht, rfl⟩ := hq
    exact absurd hqb
      (((I.prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hband.2.2.2.2 i s t ht))

end TangleStack

open TangleStack in
/-- **Turning a band next to a tangle.**  Let `φ` be an oriented coordinate ball of the
thickened surface whose standard ball misses the stated tangle `T`.  Two stated tangles which
are `T` together with the images under `φ` of the standard annulus tilted by the angles `θ` and
`θ'`, with the ends and the states of `T`, are isotopic: the annulus is turned about its middle
line inside the ball. -/
theorem StatedTangle.isotopicB_of_union_tiltedBand {X : Set S} {L : Type*}
    {T U U' : StatedTangle I X L} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hdisj : Disjoint (φ '' standardBall) T.1.1) {θ θ' : ℝ}
    (hU : U.1 = (T.1.1 ∪ φ '' bandSet (fun _ : Fin 1 => tiltedBand θ), T.1.2))
    (hU' : U'.1 = (T.1.1 ∪ φ '' bandSet (fun _ : Fin 1 => tiltedBand θ'), T.1.2)) :
    U.IsotopicB U' := by
  obtain ⟨n, m, c, a, σ, hca, hB, he⟩ := T.2
  rw [hB] at hdisj
  have hends : ∀ (a' : Fin 0 → ℝ × ℝ → S × ℝ) (l : L),
      bandEnds (Fin.append a a') (Fin.append σ fun j : Fin 0 => j.elim0) l = T.1.2 l :=
    fun a' l => by rw [bandEnds_append, bandEnds_fin_zero, union_empty, he]
  refine ⟨n + 1, m + 0,
    fun u => Fin.append c fun _ : Fin 1 => φ ∘ tiltedBand ((1 - u) * θ + u * θ'),
    fun _ => Fin.append a fun j : Fin 0 => j.elim0, Fin.append σ fun j : Fin 0 => j.elim0,
    isSmoothBandDeformation_append (isSmoothBandDeformation_const hca.1)
      ⟨fun _ => ?_, fun j => j.elim0⟩,
    fun u _ => isTangleParam_append_tiltedBand hca hφ hdisj _, ?_, ?_⟩
  · have h0 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => ((1 - q.1) * θ + q.1 * θ', q.2)) := by
      fun_prop
    have h1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => tiltedBand ((1 - q.1) * θ + q.1 * θ') q.2) :=
      contDiff_tiltedBand.comp h0
    exact hφ.1.comp h1.contMDiff
  · rw [hU]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append_tiltedBand, hB, sub_zero, one_mul, zero_mul, add_zero]
    · exact (hends _ l).symm
  · rw [hU']
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [bandSystemSet_append_tiltedBand, hB, sub_self, zero_mul, one_mul, zero_add]
    · exact (hends _ l).symm

/-- **The trivial loop rule holds in the stated skein module.**  If the stated tangle `T'` is
the stated tangle `T` together with a trivial loop in a disc of the surface, then the class of
`T'` is `-(q² + q⁻²)` times the class of `T`, with `q = r²`. -/
theorem StatedSkein.mk_of_isDiagramLoopUnion {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsDiagramLoopUnion o T T') :
    StatedSkein.mk o R r T' =
      (-((r : R) ^ 4 + ((r⁻¹ : Rˣ) : R) ^ 4)) • StatedSkein.mk o R r T := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hbands, hends⟩ := h
  have hφ := hψ.isOrientedBall_diagramChart hf
  have hdisj' : Disjoint (diagramChart ψ f '' standardBall) T.1.1 :=
    hdisj.mono_left (diagramChart_image_standardBall_subset ψ f)
  -- the tangle `T` together with the flat annulus
  obtain ⟨n, m, c, a, σ, hca, hB, he⟩ := T.2
  have hflat : IsStatedTangle I (I.boundary S) ℤˣ (T.1.1 ∪ diagramChart ψ f '' standardAnnulus)
      T.1.2 := by
    refine ⟨n + 1, m + 0, Fin.append c fun _ : Fin 1 => diagramChart ψ f ∘ tiltedBand 0,
      Fin.append a fun j : Fin 0 => j.elim0, Fin.append σ fun j : Fin 0 => j.elim0,
      TangleStack.isTangleParam_append_tiltedBand hca hφ (hB ▸ hdisj') 0, ?_, funext fun l => ?_⟩
    · rw [TangleStack.bandSystemSet_append_tiltedBand, hB, bandSet_tiltedBand_zero]
    · rw [TangleStack.bandEnds_append, bandEnds_fin_zero, union_empty, he]
  let T₀ : StatedSurfaceTangle I S := ⟨(T.1.1 ∪ diagramChart ψ f '' standardAnnulus, T.1.2), hflat⟩
  have hiso : T'.IsotopicB T₀ := by
    refine StatedTangle.isotopicB_of_union_tiltedBand (T := T) (θ := Real.pi / 2) (θ' := 0) hφ
      hdisj' ?_ ?_
    · rw [show bandSet (fun _ : Fin 1 => tiltedBand (Real.pi / 2)) = ribbonLoop from
        bandSet_tiltedBand_pi_div_two]
      exact Prod.ext hbands hends
    · rw [bandSet_tiltedBand_zero]
  have hloop : StatedTangle.IsTrivialLoopUnion o T T₀ := ⟨diagramChart ψ f, hφ, hdisj', rfl, rfl⟩
  rw [StatedSkein.mk_eq_of_isotopic hiso, StatedSkein.mk_loop hloop, ← neg_smul]
  congr 2
  simp only [Units.val_pow_eq_pow_val, ← inv_pow]
  ring

end Skein
