import Canon.Lemmas.Supergeometry.GermPullback
import Canon.Lemmas.Supergeometry.Line.CoreSpinor

/-!
# Boundary values of harmonic spinors

## Main definitions

* `Supermanifold.LineObject.inclGerm`: the inclusion of the core of an object, as a germ.

## Main results

* `Supermanifold.LineObject.exists_mem_harmonicSpinors`: over a point every spinor on the core of an
  object is the restriction of a harmonic spinor near the core.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

namespace LineObject

variable (Y : LineObject S)

/-- The inclusion of the core of an object, as a germ. -/
def inclGerm : Germ (univ : Set Y.core.space) (range Y.incl) :=
  Quot.mk _ ⟨.ofHom Y.incl, fun _ _ => trivial, by rintro _ ⟨x, -, rfl⟩; exact ⟨x.1, rfl⟩⟩

theorem isPullback_inclGerm {U : Opens Y.total.space}
    (hU : ⊤ ≤ Opens.comap Y.incl.toContinuousMap U) (b : Y.total.functions U) :
    Y.inclGerm.IsPullback b (Y.incl.pullTo hU b) :=
  Germ.isPullback_ofHom hU b

/-- Over a point every spinor on the core of an object is the restriction of a harmonic spinor near
the core. -/
theorem exists_mem_harmonicSpinors (hS : S.IsPoint) (a : Y.core.oddFunctions ⊤) :
    ∃ U : Opens Y.total.space, range Y.incl ⊆ U ∧ ∃ b ∈ harmonicSpinors Y.toLineFamily U,
      Y.inclGerm.IsPullback b a.1 := by
  have := Y.finite_core hS
  have hu : Subsingleton S.space := hS.2.2.elim fun _ => inferInstance
  choose c hc hy using fun y => Y.exists_chart (Y.incl y)
  choose r hr hr' using fun y => Y.existsUnique_isMultipleAt hS (hc y) (hy y) a
  obtain ⟨O, hO, hd⟩ := (finite_range Y.incl).t2_separation
  let W (y : Y.core.space) : Opens Y.total.space := ⟨O (Y.incl y), (hO _).2⟩ ⊓ (c y).domain
  obtain ⟨b, hb, -⟩ := Y.total.glue W
    (fun y => r y • Y.total.restrict (inf_le_right : W y ≤ (c y).domain) (c y).coords.odd)
    fun y y' => by
      by_cases h : y = y'
      · subst h
        rfl
      · exact Y.total.ext_chartEval fun _ z _ hz => (disjoint_left.1 (hd ⟨y, rfl⟩ ⟨y', rfl⟩
          fun e => h (Y.isEmbedding_incl.1.injective e)) hz.1.1 hz.2.1).elim
  refine ⟨iSup W, ?_, b, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact Opens.mem_iSup.2 ⟨y, (hO _).1, hy y⟩
  · refine mem_harmonicSpinors_of_exists hS.2.1 fun x hx => ?_
    obtain ⟨y, hx⟩ := Opens.mem_iSup.1 hx
    exact ⟨c y, hc y, hx.2, r y, W y, le_iSup W y, inf_le_right, hx, hb y⟩
  · have hU : ⊤ ≤ Opens.comap Y.incl.toContinuousMap (iSup W) := fun y _ =>
      Opens.mem_iSup.2 ⟨y, (hO _).1, hy y⟩
    refine (Y.core.ext_chartEval fun x₀ y hx hyU => ?_ : Y.incl.pullTo hU b = a.1) ▸
      Y.isPullback_inclGerm hU b
    have h : IsMultipleAt b (c y).coords.odd (Y.incl y) (r y) :=
      ⟨W y, le_iSup W y, inf_le_right, ⟨(hO _).1, hy y⟩, hb y⟩
    rw [(hr y).chartEval_eq x₀ hx hyU (hy y)]
    exact (Y.core.chartEval_restrict x₀ hU hx hyU _).trans
      ((h.pullback Y.incl).chartEval_eq x₀ hx (hU hyU) (hy y))

end LineObject

end Supermanifold

end
