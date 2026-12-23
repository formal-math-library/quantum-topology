import Canon.Other.Proofs.Lemmas.Knot.Polygon.LevelDirection
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Linking

/-!
# Linking with shifts along level normals of a drawing

Along a level direction of a polygon of a drawing, an angle against the level normal with `k`
turns gives shifts that link the polygon `selfWrithe + k` times, from any starting time.

## Main results

* `Canon.LinkDiagram.PathDrawing.exists_loopLinking_angleField`
-/

noncomputable section

open Set Filter Function
open scoped Topology Real RealInnerProductSpace

namespace Canon.LinkDiagram.PathDrawing

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {D : LinkDiagram} (P : D.PathDrawing)

/-- **Shifts along turned level normals.** Their linking numbers with the polygon are the
self-writhe plus the turns of the angle, whatever the time counted as zero. -/
theorem exists_loopLinking_angleField (hfree : D.numFreeCircles = 0) (i : Fin P.numPolygons)
    {v : ℝ → Space} (hv : Polygon.IsLevelDirection (P.size i) (P.polygon i) v) (a : ℝ)
    (θ : ℝ → ℝ) (k : ℤ) (hθ : Continuous θ) (hθp : ∀ t, θ (t + 1) = θ t + 2 * π * k) :
    let F := Polygon.curve (P.size i) (P.polygon i) (Polygon.uniformTime (P.size i)) (max · 0)
    ∀ᶠ s in 𝓝[>] (0 : ℝ), loopLinking (fun t => F (t + a))
        (fun t => F (t + a) + s • angleField (levelNormal (v (t + a))) (v (t + a)) (θ t)) =
      P.selfWrithe i + k := by
  classical
  intro F
  have he := P.isEmbedded_polygon i
  have hτ := Polygon.isTimed_uniformTime he.pos he.closed
  obtain ⟨δ₁, hδ₁, H⟩ := hv.exists_loopLinking_angleField he
  obtain ⟨c₀, hc₀, hA⟩ := Polygon.exists_link_rounding P.isEmbedded_polygon
    fun i j hij => P.disjoint_pointSet hij
  obtain ⟨b, hb, hB⟩ := P.exists_isProjectionVia hfree
  obtain ⟨δ, hδa, hδb, hδ⟩ := ((Eventually.and (Ioo_mem_nhdsGT hc₀)
    (Eventually.and (Ioo_mem_nhdsGT hb) (Ioo_mem_nhdsGT hδ₁))).exists : ∃ δ : ℝ, _)
  obtain ⟨L, hn, hL⟩ := hA δ hδa
  obtain ⟨hg, strand, ⟨hinj, hrange, hc, hedge, hcirc⟩, hplace⟩ := hB δ hδb L hn hL
  let V : D.Visits L := ⟨hg, strand, hinj, hrange, fun c => (hc c).1, fun c => (hc c).2.1,
    fun c => (hc c).2.2, hedge, hcirc⟩
  have hcomp : L.curve (Fin.cast hn.symm i) = _ := hL (Fin.cast hn.symm i)
  rw [Fin.cast_cast, Fin.cast_eq_self] at hcomp
  set w := fun t => angleField (levelNormal (v t)) (v t) (θ (t - a))
  have hlk := H δ hδ L D V _ hcomp (fun t => θ (t - a)) k (by fun_prop) fun t => by
    rw [← hθp, show t + 1 - a = t - a + 1 by ring]
  -- short shifts miss the polygon
  obtain ⟨c, hc', r, hr, δ₂, -, hdir, -⟩ := hv.exists_directed he
  have hwc : Continuous w := continuous_angleField
    (continuous_levelNormal hv.continuous hv.shadow_pos) hv.continuous (by fun_prop)
  have hwp : Periodic w 1 := fun t => by
    simp only [w, hv.periodic t, show t + 1 - a = t - a + 1 by ring, hθp, angleField,
      mul_comm (2 * π), Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  obtain ⟨s₁, hs₁, hne⟩ := exists_forall_ne_of_directed (H := fun _ => F) (v := fun _ => v)
    (w := fun _ => w) (hτ.continuous_curve.comp continuous_snd)
    (fun _ => Polygon.curve_periodic _)
    (fun _ _ s t e => by
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
        (QuotientAddGroup.eq.1 (he.coe_eq_of_curve_max_eq hτ e))
      exact ⟨n, by simp only [zsmul_eq_mul, mul_one] at hn; linarith⟩)
    hc' hr (fun _ _ s t hst => le_abs_of_mul_sq_le (hdir s t hst)) (hwc.comp continuous_snd)
    (fun _ => hwp) (fun _ _ t => inner_angleField (inner_levelNormal _) _)
    fun _ _ t e => by
      have := norm_angleField (hv.norm_eq t) (norm_levelNormal (hv.shadow_pos t))
        (inner_levelNormal _) (θ (t - a))
      simp only [w] at e
      simp [e] at this
  filter_upwards [hlk, Ioc_mem_nhdsGT hs₁] with s hs hs1
  have e := loopLinking_eq_of_homotopy (Γ := fun u t => F (t + u * a))
    (Δ := fun u t => F (t + u * a) + s • w (t + u * a))
    (hτ.continuous_curve.comp (by fun_prop))
    ((hτ.continuous_curve.comp (by fun_prop)).add ((hwc.comp (by fun_prop)).const_smul s))
    (fun u t => by simp only [add_right_comm t 1, F, Polygon.curve_periodic _ (t + u * a)])
    (fun u t => by
      simp only [add_right_comm t 1, F, Polygon.curve_periodic _ (t + u * a), hwp (t + u * a)])
    fun u hu x y => hne s hs1 u hu (x + u * a) (y + u * a)
  simp only [zero_mul, add_zero, one_mul] at e
  rw [show (fun t => F (t + a) + s • angleField (levelNormal (v (t + a))) (v (t + a)) (θ t)) =
    fun t => F (t + a) + s • w (t + a) from funext fun t => by simp [w], ← e]
  refine hs.trans (congrArg (· + k) ?_)
  refine Finset.sum_congr rfl fun c _ => if_congr ?_ rfl rfl
  have key : ∀ b, (strand (c, b)).1 = Fin.cast hn.symm i ↔
      Quotient.mk _ (P.atVisit (c, xor b (D.isPositive c))) = P.cycle i := fun b => by
    rw [hplace (c, b), P.cycle.injective.eq_iff]
    constructor
    · intro e
      rw [e, Fin.cast_cast, Fin.cast_eq_self]
    · intro e
      rw [← e, Fin.cast_cast, Fin.cast_eq_self]
  show (strand (c, true)).1 = _ ∧ (strand (c, false)).1 = _ ↔ _
  rw [key, key]
  cases D.isPositive c <;> simp [and_comm]

end Canon.LinkDiagram.PathDrawing
