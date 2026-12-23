/-
Germs of bands on common cores with the same relative twist have isotopic thin bands.
-/
import Canon.Lemmas.Skein.RelTwist.Direction
import Canon.Lemmas.Skein.RelTwist.Polar

/-!
# The relative twist classifies the framings on common cores

Let `b` be a germ of a family of annuli and Möbius bands in an oriented Hausdorff
three-manifold.  Two germs `g`, `g'` with the cores and the types of `b` which make the same
numbers of turns relative to `b` (`Skein.HasRelTwist`) have thin bands which are carried one to
the other by ambient isotopies (`Skein.HasRelTwist.thinCarries`).

In thickenings `N i` of the bands of `b` along their cores, a germ `g` with the cores of `b`
leaves the `i`-th core in a direction with a smooth polar angle `φ i` in the plane of the last
two coordinates (`Skein.RelTwist.IsCoreThickening.exists_direction`,
`Skein.RelTwist.exists_polar_lift`), which increases by `2π k i` once around the core if `g`
makes `k i` turns relative to `b` (`Skein.HasRelTwist.eq_of_direction`).  The germ `g` has the
tangent half-planes of the band at these angles (`Skein.polarBand`), so that their thin bands
are carried one to the other (`Skein.thinCarries_of_tangent`), and two bands at angles with the
same numbers of turns are joined by a family of such bands (`Skein.thinCarries_polarBand`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open BallStandard RelTwist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- **A germ is carried to a band at its angles.**  Let `N i` be thickenings of the bands of a
germ `b` of a family of annuli and Möbius bands in an oriented Hausdorff three-manifold, and
let `g` be a germ with the cores and the types of `b` which makes `k i` turns about the `i`-th
core relative to `b`.  Then the thin bands of `g` are carried to the thin bands of a family of
bands at prescribed angles in the thickenings, with periodic speeds and with angles which
increase by `2π k i` once around the `i`-th core. -/
theorem HasRelTwist.exists_thinCarries_polarBand (hE : Module.finrank ℝ E = 3)
    {o : Manifold.Orientation I M} {b g : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandGerm I b)
    (hg : IsTwistedBandGerm I g) (hcore : ∀ i s, g i (s, 0) = b i (s, 0))
    (htype : Diagram.MarkedDiagram.SameType g b) {k : Fin n → ℤ} (h : HasRelTwist o b g k)
    {ε : Fin n → ℝ} {N : Fin n → E3 → M} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hbε : ∀ i s u, b i (s + 2 * Real.pi, u) = b i (s, ε i * u))
    (hN : ∀ i, IsCoreThickening o (b i) (ε i) (N i)) :
    ∃ ρ φ : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i, ContDiff ℝ ∞ (φ i)) ∧
      (∀ i s, ρ i (s + 2 * Real.pi) = ρ i s) ∧
      (∀ i s, φ i (s + 2 * Real.pi) = φ i s + 2 * Real.pi * k i) ∧
      ThinCarries I g (polarBand N ρ φ) := by
  -- the direction of `g` in the thickenings, in polar coordinates
  have key : ∀ i, ∃ a ρ φ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ φ ∧
      (∀ s, ρ (s + 2 * Real.pi) = ρ s) ∧ (∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi * k i) ∧
      ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        mfderiv (𝓡 3) I (N i) !₂[s, 0, 0]
          (!₂[a s, Real.exp (ρ s) * Real.cos (φ s), Real.exp (ρ s) * Real.sin (φ s)] : E3) := by
    intro i
    have hgε : ∀ s u, g i (s + 2 * Real.pi, u) = g i (s, ε i * u) :=
      hb.apply_add_of_sameType hg htype (hε i) (hbε i)
    obtain ⟨a, x, y, -, hx, hy, hxT, hyT, hxy, hdir⟩ :=
      (hN i).exists_direction (hε i) (hg.1 i) (hcore i) hgε (hg.2.2.1 i)
    obtain ⟨ρ, φ, κ, hρ, hφ, hxe, hye, hρT, hφT⟩ := exists_polar_lift hx hy hxy hxT hyT
    have hdir' : ∀ s, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0) ((0, 1) : ℝ × ℝ) : E) =
        mfderiv (𝓡 3) I (N i) !₂[s, 0, 0]
          (!₂[a s, Real.exp (ρ s) * Real.cos (φ s), Real.exp (ρ s) * Real.sin (φ s)] : E3) :=
      fun s => by rw [hdir s, hxe s, hye s]
    have hκ : κ = k i := h.eq_of_direction i (fun s => (hN i).isThickeningAt s) hφ.continuous
      hφT (fun s => Real.exp_pos (ρ s)) hdir'
    exact ⟨a, ρ, φ, hρ, hφ, hρT, hκ ▸ hφT, hdir'⟩
  choose a ρ φ hρ hφ hρT hφT hdir using key
  refine ⟨ρ, φ, hρ, hφ, hρT, hφT, ?_⟩
  -- `g` has the tangent half-planes of the band at these angles
  have hP : IsTwistedBandGerm I (polarBand N ρ φ) :=
    isTwistedBandGerm_polarBand hb hε hN hρ hφ hρT hφT
  refine (thinCarries_of_tangent hE o hP hg
    (fun i s => by rw [polarBand_apply_zero hN, hcore])
    (fun i => (htype i).trans (sameType_polarBand hb hε hN hρ hφ hρT hφT i).symm)
    fun i s => ?_).symm
  refine ⟨a i s, 1, one_pos, ?_⟩
  rw [hdir i s, mfderiv_polarBand hN hρ hφ i s, mfderiv_polarBand hN hρ hφ i s, planeIncl_mk]
  set L : E3 →L[ℝ] E := mfderiv (𝓡 3) I (N i) !₂[s, 0, 0] with hL
  show L _ = a i s • L _ + (1 : ℝ) • L _
  rw [← L.map_smul, ← L.map_smul, ← L.map_add]
  congr 1
  ext j
  fin_cases j <;> simp

/-- **Bands with the same relative twist** (FR-b).  Let `b` be a germ of a family of annuli and
Möbius bands in an oriented Hausdorff three-manifold, and let `g` and `g'` be germs with the
cores and the types of `b`.  If the bands of `g` and of `g'` make the same numbers of turns
about the cores relative to the bands of `b`, then the thin bands of `g` are carried to the thin
bands of `g'` by ambient isotopies. -/
theorem HasRelTwist.thinCarries (hE : Module.finrank ℝ E = 3) {o : Manifold.Orientation I M}
    {b g g' : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandGerm I b) (hg : IsTwistedBandGerm I g)
    (hg' : IsTwistedBandGerm I g') (hcore : ∀ i s, g i (s, 0) = b i (s, 0))
    (hcore' : ∀ i s, g' i (s, 0) = b i (s, 0)) (htype : Diagram.MarkedDiagram.SameType g b)
    (htype' : Diagram.MarkedDiagram.SameType g' b) {k : Fin n → ℤ} (h : HasRelTwist o b g k)
    (h' : HasRelTwist o b g' k) : ThinCarries I g g' := by
  have hex := fun i => hb.exists_isCoreThickening o hE i
  choose ε N hε hbε hN using hex
  obtain ⟨ρ, φ, hρ, hφ, hρT, hφT, hc⟩ :=
    h.exists_thinCarries_polarBand hE hb hg hcore htype hε hbε hN
  obtain ⟨ρ', φ', hρ', hφ', hρT', hφT', hc'⟩ :=
    h'.exists_thinCarries_polarBand hE hb hg' hcore' htype' hε hbε hN
  exact (hc.trans (thinCarries_polarBand hE hb hε hN hρ hφ hρ' hφ' hρT hρT' hφT hφT')).trans
    hc'.symm

end Skein
