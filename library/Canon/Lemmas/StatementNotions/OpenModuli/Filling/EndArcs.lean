/-
Strips that run around the half discs of a capped surface.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Ends
import Canon.Lemmas.StatementNotions.OpenModuli.FamilyArcs
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.CapArc

/-!
# Strips around half discs

The collars of a surface with open boundaries run around the half discs that close the surface.

## Main definitions

* `StatementNotions.OpenModuli.CappedSurface.RunsAround`: a strip runs around a half disc.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.runsAround_collarStrip`: the collars.
-/

open Set Function Topology Manifold HalfPlanePolar ChainFactorization
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The half-turn in polar coordinates. -/
theorem halfTurn_point {t : I} {r : ℝ} (hr : 0 < r) (h) (h') :
    halfTurn ⟨point ((unitInterval.symm t : I), r), h⟩ = ⟨point (t, 8 / r), h'⟩ := by
  have h1 : Real.pi * (1 - t) = Real.pi - Real.pi * t := by ring
  have h2 := Real.sin_sq_add_cos_sq (Real.pi * t)
  have h3 : toComplex (point ((unitInterval.symm t : I), r)) ≠ 0 := by
    rw [← norm_pos_iff, norm_toComplex, norm_point (unitInterval.symm t).2 hr]
    exact hr
  refine Subtype.ext (toComplex.injective ?_)
  rw [toComplex_halfTurn, div_eq_iff h3, toComplex_apply, toComplex_apply]
  apply Complex.ext
  · simp only [point, Complex.mul_re]
    simp [h1]
    field_simp
    linarith
  · simp only [point, Complex.mul_im]
    simp [h1]
    field_simp
    ring

namespace CappedSurface

variable {ι : Type} (M : CappedSurface ι) {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A half circle of a strip is a half circle around a half disc, in one of the two directions. -/
def RunsAround (j : S → M.carrier) (κ : Strip S) (i : ι) : Prop :=
  ∃ (r : ℝ) (hr : r ∈ Ioo (1 : ℝ) 8) (s : Ici (1 : ℝ)),
    (∀ t : I, j (κ.toFun (annulusPoint (t, r) ⟨t.2, hr⟩)) = (M.capArc i s).1 t) ∨
      ∀ t : I, j (κ.toFun (annulusPoint (t, r) ⟨t.2, hr⟩)) = (M.capArc i s).1 (unitInterval.symm t)

variable {M}

/-- The class of a strip around a half disc. -/
theorem RunsAround.exists_map_eq {j : S → M.carrier} {κ : Strip S} {i : ι} (h : M.RunsAround j κ i)
    {hjc : Continuous j} (hjf : MapsTo j ((𝓡∂ 2).boundary S) M.free) :
    ∃ r, ArcClass.map ⟨j, hjc⟩ hjf (.mk κ.arc) = .mk (M.capArc i r) ∨
      ArcClass.map ⟨j, hjc⟩ hjf (.reverse (.mk κ.arc)) = .mk (M.capArc i r) := by
  obtain ⟨r, hr, s, h | h⟩ := h
  · exact ⟨s, .inl (κ.map_mk_arc hjf hr h)⟩
  · have h1 : ∀ (γ : Arcs M.free) t, (ArcClass.reversePath γ).1 t = γ.1 (unitInterval.symm t) :=
      fun _ _ => rfl
    have h2 : ∀ γ : Arcs M.free, (.mk (ArcClass.reversePath γ) : ArcClass M.free) =
      ArcClass.reverse (.mk γ) := fun _ => rfl
    refine ⟨s, .inr ?_⟩
    rw [ArcClass.map_reverse, κ.map_mk_arc hjf hr fun t => (h t).trans (h1 _ t).symm, h2,
      ArcClass.reverse_reverse]

end CappedSurface

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {b : ExtendedSimplex n}

/-- **The collars run around the half discs** that close the ends. -/
theorem runsAround_collarStrip {M : CappedSurface (Fin α.numOpen ⊕ Fin β.numOpen)}
    {j : X.carrier → M.carrier} {c : ℝ} (hc : 1 < c) (hc' : c < 8)
    (h : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → j (X.ends b i z) = M.cap i z)
    (e : Fin α.numOpen ⊕ Fin β.numOpen) : M.RunsAround j (X.collarStrip b e) e := by
  have hc0 := one_pos.trans hc
  have hn : ∀ t : I, ‖point (t, c)‖ = c := fun t => norm_point t.2 hc0
  rcases e with i | k
  · refine ⟨c, ⟨hc, hc'⟩, ⟨c, hc.le⟩, .inl fun t => ?_⟩
    refine Eq.trans ?_ (h (.inl i) ⟨point (t, c), point_nonneg t.2 hc0.le⟩ (hc.trans_eq (hn t).symm)
      (hn t).le)
    exact congrArg (fun z => j (X.incoming i b z)) (Subtype.ext
      (coe_toHalfAnnulus (annulusPoint (t, c) ⟨t.2, hc, hc'⟩).2).symm)
  · refine ⟨8 / c, ⟨?_, ?_⟩, ⟨c, hc.le⟩, .inr fun t => ?_⟩
    · rwa [one_lt_div hc0]
    · exact div_lt_self (by norm_num) hc
    refine Eq.trans ?_ (h (.inr k) ⟨point ((unitInterval.symm t : I), c), point_nonneg
      (unitInterval.symm t).2 hc0.le⟩ (hc.trans_eq (hn _).symm) (hn _).le)
    have h1 := halfTurn_point hc0 (point_nonneg (unitInterval.symm t).2 hc0.le)
      (point_nonneg t.2 (div_pos (by norm_num) hc0).le)
    refine congrArg (fun z => j (X.outgoing k b z)) (Subtype.ext ?_)
    rw [comp_apply, h1]
    exact (coe_toHalfAnnulus (annulusPoint (t, 8 / c) _).2).symm

end SurfaceFamily

end StatementNotions.OpenModuli
