/-
A family of bands has relative twist zero against itself.
-/
import Canon.Lemmas.Skein.RelTwist.Basic

/-!
# The relative twist of a family of bands against itself

* `Skein.RelTwist.IsCoreThickening.isThickeningAt`: a thickening of a band along its whole core
  is a thickening of the band at every parameter of the core.
* `Skein.IsTwistedBandGerm.not_exists_mfderiv_eq_smul_sub_smul`: a band does not leave its core
  in the direction opposite to itself, up to a multiple of the direction of the core.
* `Skein.hasRelTwist_self`: the bands of a germ of a family of annuli and Möbius bands make no
  turn relative to themselves.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open BallStandard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- A thickening of a band along its whole core is a thickening of the band at every parameter
of the core. -/
theorem RelTwist.IsCoreThickening.isThickeningAt {o : Manifold.Orientation I M} {g : ℝ × ℝ → M}
    {ε : ℝ} {N : E3 → M} (h : RelTwist.IsCoreThickening o g ε N) (s : ℝ) :
    IsThickeningAt o g N s := by
  refine ⟨h.contMDiff.contMDiffAt, Eventually.of_forall fun q => ?_, ?_⟩
  · rw [← RelTwist.planeIncl_mk, h.apply_planeIncl]
  · rw [← RelTwist.planeIncl_mk]
    exact h.preservesAt s

omit [IsManifold I ∞ M] in
/-- The derivative of a germ of a band across its core, at a point of the core, is not a
combination `a ∂_s b - r ∂_u b` with `r > 0` of the two partial derivatives of the germ there:
the differential of the germ is injective at the points of the core. -/
theorem IsTwistedBandGerm.not_exists_mfderiv_eq_smul_sub_smul {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) (i : Fin n) (s : ℝ) :
    ¬ ∃ a r : ℝ, 0 < r ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        a • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((1, 0) : ℝ × ℝ) : E) -
          r • (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) ((0, 1) : ℝ × ℝ) : E) := by
  rintro ⟨a, r, hr, h⟩
  set L : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) with hL
  have hinj : Injective L := hb.2.2.1 i s
  have h' : L ((0, 1) : ℝ × ℝ) = L (a • ((1, 0) : ℝ × ℝ) - r • ((0, 1) : ℝ × ℝ)) := by
    rw [map_sub, map_smul, map_smul]
    exact h
  have h2 := congrArg Prod.snd (hinj h')
  simp at h2
  linarith

/-- **A family of bands against itself.**  The bands of a germ of a family of annuli and Möbius
bands make no turn about their cores relative to themselves: the angle `0` along every core
is allowed, since a band does not leave its core in the direction opposite to itself. -/
theorem hasRelTwist_self (o : Manifold.Orientation I M) {b : Fin n → ℝ × ℝ → M}
    (hb : IsTwistedBandGerm I b) : HasRelTwist o b b 0 := by
  intro i
  refine ⟨fun _ => 0, continuous_const, fun s => by simp, fun s => Or.inr ⟨⟨0, by simp⟩, ?_⟩⟩
  exact hb.not_exists_mfderiv_eq_smul_sub_smul i s

end Skein
