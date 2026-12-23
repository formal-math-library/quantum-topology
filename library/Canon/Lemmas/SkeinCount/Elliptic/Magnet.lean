/-
A magnetic term for the curves about an elliptic crossing.
-/
import Canon.Lemmas.SkeinCount.Elliptic.Family
import Canon.Lemmas.SkeinCount.Magnetic.Class

/-!
# A magnetic term about an elliptic crossing

The discs and the annuli are graphs over the coordinate `p = (z₁ + i z₂) / 2`. Over a small disc in
its plane they and the plane `ℝ²` are far from each other. So a magnetic term can be added there
which gives the graphs a positive area.

## Main definitions and results

* `SkeinsOnBranes.Elliptic.magnet`: the magnetic term.
* `SkeinsOnBranes.Elliptic.IsGraph.mem_space`: the graphs miss its hole.
* `SkeinsOnBranes.Elliptic.IsGraph.isCurveAt`: they are stable maps.
-/

noncomputable section

open Set Filter Topology Module
open Manifold.FlatKahlerPlane (area_apply)
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinsOnBranes.Elliptic

theorem pairing_eq_recover (z : Fin 3 → ℂ) :
    Magnetic.pairing ![1 / 2, -Complex.I / 2, 0] z = recover z := by
  rw [Magnetic.pairing_apply, recover_apply]
  simp [Fin.sum_univ_three, map_ofNat]
  ring

/-- The magnetic term over a small disc in the plane of the coordinate `p`. -/
def magnet : MagneticTerm where
  normal := ![1 / 2, -Complex.I / 2, 0]
  normal_ne_zero h := by simpa using congrFun h 0
  side := Complex.reCLM.comp (ContinuousLinearMap.proj 0) +
    Complex.imCLM.comp (ContinuousLinearMap.proj 1)
  zone := Iio (1 / 4)
  isOpen_zone := isOpen_Iio
  density z := expNegInvGlue (1 / 1024 - Complex.normSq (z - 7 / 16))
  contDiff_density := expNegInvGlue.contDiff.comp
    (contDiff_const.sub (Disc.contDiff_normSq.comp (contDiff_id.sub contDiff_const)))
  density_nonneg _ := expNegInvGlue.nonneg _
  hole := {z | Complex.normSq (z - 7 / 16) ≤ 1 / 1024}
  isClosed_hole := isClosed_le (Complex.continuous_normSq.comp (continuous_id.sub continuous_const))
    continuous_const
  density_eq_zero _ hz := expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (not_le.1 hz).le)
  chainMap_notMem w h h' := by
    obtain ⟨h0, h1⟩ := Flat.im_chainMap w
    have h2 : (Flat.chainMap w 0).re + (Flat.chainMap w 1).im ≤ 1 / 4 :=
      (closure_Iio (1 / 4 : ℝ)).subset h'
    have h3 : Complex.normSq (Magnetic.pairing _ (Flat.chainMap w) - 7 / 16) ≤ 1 / 1024 := h
    rw [pairing_eq_recover, recover_apply, Complex.normSq_apply] at h3
    simp [h0, h1] at h3
    nlinarith [mul_self_nonneg (2⁻¹ * (Flat.chainMap w 1).re)]

theorem side_graph (n : ℂ) (s : ℝ) (v : ℂ) : magnet.side (graph n s v) = 2 * (n * conj v).re := by
  show (graph n s v 0).re + (graph n s v 1).im = _
  simp [graph]
  ring

/-- The points over the hole have a square between the two at which the cut-off begins and ends. -/
theorem mem_of_mem_hole {v : ℂ} (h : v ∈ magnet.hole) :
    0 < v.re ∧ Complex.normSq v ∈ Icc (5 / 32) (1 / 4) := by
  have h1 : Complex.normSq (v - 7 / 16) ≤ 1 / 1024 := h
  rw [Complex.normSq_apply] at h1
  simp at h1
  have h2 : |v.re - 7 / 16| ≤ 1 / 32 := abs_le_of_sq_le_sq (by nlinarith [mul_self_nonneg v.im])
    (by norm_num)
  have h3 := abs_le.1 h2
  refine ⟨by linarith, ?_, ?_⟩ <;> rw [Complex.normSq_apply] <;> nlinarith [mul_self_nonneg v.im]

/-- The curve is a **graph** over the coordinate `p`, which is the function `f` on it, with a factor
that is not positive over the hole. -/
structure IsGraph (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) (f : u.carrier → ℂ) (N : ℝ → ℂ)
    (H : ℝ → ℝ) : Prop where
  toFun_eq : ∀ p, u.toFun p = graph (N (Complex.normSq (f p))) (H (Complex.normSq (f p))) (f p)
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f
  nonpos : ∀ x ∈ Icc (5 / 32 : ℝ) (1 / 4), ∃ n ≤ 0, N x = ((n : ℝ) : ℂ)

theorem side_nonpos {n v : ℂ} (s : ℝ) (hv : v ∈ magnet.hole) (h : ∃ a ≤ 0, n = ((a : ℝ) : ℂ)) :
    magnet.side (graph n s v) ≤ 0 := by
  obtain ⟨a, ha, rfl⟩ := h
  rw [side_graph, Complex.re_ofReal_mul, Complex.conj_re]
  nlinarith [(mem_of_mem_hole hv).1]

theorem graph_mem_space {n v : ℂ} (s : ℝ) (h : v ∈ magnet.hole → ∃ a ≤ 0, n = ((a : ℝ) : ℂ)) :
    graph n s v ∈ magnet.space := by
  rw [magnet.mem_space, show magnet.normal = ![1 / 2, -Complex.I / 2, 0] from rfl,
    pairing_eq_recover, recover_graph]
  intro h1 hv
  have h2 := side_nonpos s hv (h hv)
  rw [show magnet.zone = Iio (1 / 4) from rfl, frontier_Iio] at h1
  rw [show magnet.side (graph n s v) = 1 / 4 from h1] at h2
  norm_num at h2

variable {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} {f : u.carrier → ℂ} {N : ℝ → ℂ} {H : ℝ → ℝ}

theorem IsGraph.mem_space (h : IsGraph u f N H) (p : u.carrier) : u.toFun p ∈ magnet.space := by
  rw [h.toFun_eq]
  exact graph_mem_space _ fun hv => h.nonpos _ (mem_of_mem_hole hv).2

/-- **Graphs are stable maps**: their areas are positive. -/
theorem IsGraph.isCurveAt [ConnectedSpace u.carrier] (h : IsGraph u f N H)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, u.toFun p ∈ range Flat.real)
    (he : ∀ p, s(p, p) ∈ u.nodes → u.toFun p ∈ range Flat.real)
    (hf : ∀ p, 0 < (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p (EuclideanSpace.single 1 1) : ℂ).re *
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p (EuclideanSpace.single 0 1) : ℂ).im -
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p (EuclideanSpace.single 1 1) : ℂ).im *
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p (EuclideanSpace.single 0 1) : ℂ).re)
    (hp : ∃ p, f p = 7 / 16) {A : magnet.brane.RelativeClass} {s : ℝ}
    (hA : (magnet.lift u h.mem_space).HasClass magnet.brane s A) :
    (magnet.lift u h.mem_space).IsCurveAt magnet.brane.toBraneFamily A s := by
  have e : f = fun p => Magnetic.pairing magnet.normal (u.toFun p) := funext fun p => by
    rw [h.toFun_eq, show magnet.normal = ![1 / 2, -Complex.I / 2, 0] from rfl, pairing_eq_recover,
      recover_graph]
  have hd (q : u.carrier) (k : Fin 2) : Magnetic.pairing magnet.normal (u.partialDeriv q k) =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f q (EuclideanSpace.single k 1) := by
    rw [e]
    exact (DFunLike.congr_fun ((Magnetic.pairing magnet.normal).hasFDerivAt.hasMFDerivAt.comp q
      (u.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _).symm
  have hflux (q : u.carrier) : 0 < magnet.flux ![u.partialDeriv q 1, u.partialDeriv q 0] := by
    have h1 := hf q
    rw [← hd q 1, ← hd q 0] at h1
    exact h1.trans_eq ((magnet.flux_apply _ _).trans (area_apply _ _)).symm
  refine MagneticTerm.isCurveAt_lift hb he
    (fun q => mul_nonneg (magnet.factor_nonneg _) (hflux q).le) ?_ hA
  obtain ⟨q, hq⟩ := hp
  refine ⟨q, mul_pos ?_ (hflux q)⟩
  have hv : f q ∈ magnet.hole := by
    rw [hq]
    show Complex.normSq (7 / 16 - 7 / 16) ≤ 1 / 1024
    norm_num
  have h1 : magnet.side (u.toFun q) ∈ magnet.zone := by
    rw [h.toFun_eq]
    exact (side_nonpos _ hv (h.nonpos _ (mem_of_mem_hole hv).2)).trans_lt (by norm_num)
  rw [MagneticTerm.factor, if_pos h1, ← congrFun e q, hq]
  exact expNegInvGlue.pos_of_pos (by norm_num)

end SkeinsOnBranes.Elliptic
