/-
A meridian disc of the solid torus.
-/
import Canon.Lemmas.Published5.SolidTorusLevels.Heights

/-!
# A meridian disc of the solid torus

The argument of the second coordinate of `D² × S¹` vanishes on one meridian disc, which does not
separate the solid torus.  The argument is not continuous on the whole solid torus, but near the
disc.

## Main definitions

* `Published5.SolidTorusLevels.argHeight`: the argument of the second coordinate.
-/

open Metric Set Topology TopManifold
open scoped Real

noncomputable section

namespace Published5.SolidTorusLevels

/-- The argument of the second coordinate. -/
def argHeight (p : SolidTorus) : ℝ := (p.2 : ℂ).arg

theorem argHeight_eq_zero_iff {p : SolidTorus} : argHeight p = 0 ↔ p.2 = 1 := Circle.arg_eq_zero

theorem continuousAt_argHeight : ∀ᶠ x in 𝓝ˢ {x | argHeight x = 0}, ContinuousAt argHeight x := by
  have h : IsOpen {x : SolidTorus | 0 < (x.2 : ℂ).re} := isOpen_lt continuous_const (by fun_prop)
  refine Filter.mem_of_superset (h.mem_nhdsSet.2 fun x hx => ?_) fun x hx => ?_
  · show 0 < (x.2 : ℂ).re
    rw [argHeight_eq_zero_iff.1 hx]
    exact one_pos
  · exact ContinuousAt.comp (f := fun x : SolidTorus => (x.2 : ℂ))
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hx))) (by fun_prop)

theorem setOf_argHeight_eq_zero : {x | argHeight x = 0} = {x : SolidTorus | x.2 = 1} :=
  Set.ext fun _ => argHeight_eq_zero_iff

/-- The meridian disc is a properly embedded surface. -/
theorem isProperSubmanifold_argHeight : IsProperSubmanifold 3 2 {x | argHeight x = 0} := by
  rw [setOf_argHeight_eq_zero]
  refine isProperSubmanifold_of_forall_chart (isClosed_eq continuous_snd continuous_const)
    fun x hx => Or.inr ?_
  obtain ⟨Φ, hΦ, -, h⟩ := exists_chart x
  have hU : IsOpen {x : SolidTorus | 0 < (x.2 : ℂ).re} := isOpen_lt continuous_const (by fun_prop)
  have hx1 : x.2 = 1 := hx
  refine ⟨Φ.restrOpen _ hU, ⟨hΦ, ?_⟩, fun y hy => Iff.trans ?_ (h ?_ y hy.1)⟩
  · show 0 < (x.2 : ℂ).re
    rw [hx1]
    exact one_pos
  · refine ⟨fun h1 => ?_, fun h1 => Circle.ext (Complex.ext ?_ h1)⟩
    · show (y.2 : ℂ).im = 0
      rw [show y.2 = 1 from h1]
      rfl
    · have h2 := Complex.sq_norm (y.2 : ℂ)
      have h3 : (y.2 : ℂ).im = 0 := h1
      have h4 : 0 < (y.2 : ℂ).re := hy.2
      rw [Circle.norm_coe, Complex.normSq_apply, h3] at h2
      show (y.2 : ℂ).re = 1
      nlinarith
  · show (x.2 : ℂ).im = 0
    rw [hx1]
    rfl

/-- The meridian disc is a compact connected planar surface. -/
theorem isPlanar_argHeight : IsCompact {x | argHeight x = 0} ∧ IsConnected {x | argHeight x = 0} ∧
    ∃ f : {x | argHeight x = 0} → ℂ, IsEmbedding f := by
  have hcompact : IsCompact {x | argHeight x = 0} :=
    setOf_argHeight_eq_zero ▸ (isClosed_eq continuous_snd continuous_const).isCompact
  have := isCompact_iff_compactSpace.1 hcompact
  have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
  have h : {x | argHeight x = 0} = range fun d : closedBall (0 : ℂ) 1 => ((d, 1) : SolidTorus) := by
    rw [setOf_argHeight_eq_zero]
    ext x
    exact ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨d, hd⟩ => hd ▸ rfl⟩
  refine ⟨hcompact, h ▸ isConnected_range (by fun_prop), fun x => x.1.1,
    (Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => ?_).isEmbedding⟩
  exact Subtype.ext (Prod.ext (Subtype.ext hxy)
    ((argHeight_eq_zero_iff.1 x.2).trans (argHeight_eq_zero_iff.1 y.2).symm))

/-- The argument changes its sign across the boundary of the disc. -/
theorem crosses_argHeight (p : Circle × Circle) (hp : argHeight (exchangedTorus p) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℝ), ∀ w, SignType.sign
      (argHeight (exchangedTorus (p.1 * Circle.exp s, w))) = SignType.sign (c * s) := by
  have h1 : p.1 = 1 := argHeight_eq_zero_iff.1 hp
  refine ⟨1, one_ne_zero, ?_⟩
  filter_upwards [Ioo_mem_nhds (neg_neg_iff_pos.2 Real.pi_pos) Real.pi_pos] with s hs w
  rw [h1, one_mul, one_mul]
  show SignType.sign (Circle.exp s : ℂ).arg = _
  rw [Circle.arg_exp hs.1 hs.2.le]

end Published5.SolidTorusLevels
