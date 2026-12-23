/-
Graph maps of a thickened fat graph and the homotopy to a homeomorphism.
-/
import Canon.Lemmas.Links5.Proofs.EfficientGraphMap.Thickening
import Canon.Lemmas.Surface.FatGraph.Represents
import Canon.Lemmas.Surface.FatGraph.SpaceMap
import Canon.Published5.EfficientGraphMap

/-!
# Graph maps of a thickened fat graph

A continuous map of a fat graph whose composite with the inclusion is homotopic to a homeomorphism
of the thickened graph extends to a map of the thickened graph that is homotopic to the
homeomorphism.

## Main definitions

* `Links5.EfficientGraphMap.inclusion`: the inclusion of a fat graph into the thickened graph.

## Main results

* `Links5.EfficientGraphMap.exists_surfaceMap`: the extension exists.
* `Links5.EfficientGraphMap.runsAlong_of_isSpaceMap`: it runs along the edge paths of the graph map.
-/

noncomputable section

open Set Surface Surface.FatGraph unitInterval
open scoped Manifold

namespace Links5.EfficientGraphMap

variable {G : FatGraph}

/-- The points of a dart of an edge path. -/
theorem pathPoint_add {u v : G.Dart} {l : List G.Dart} (h : G.IsWalk u l v) (i : Fin l.length)
    (s : I) : G.pathPoint u l (i + s) = Space.mk l[i] s := by
  induction l generalizing u with
  | nil => exact i.elim0
  | cons a l ih =>
    induction i using Fin.cases with
    | zero =>
      have hs : ((0 : Fin (l.length + 1)) : ℕ) + (s : ℝ) = s := by simp
      refine (congrArg (G.pathPoint u (a :: l)) hs).trans ?_
      rw [h.pathPoint_cons_of_le s.2.2, projIcc_val]
      rfl
    | succ i =>
      have hs : ((i.succ : Fin (l.length + 1)) : ℕ) + (s : ℝ) = i + s + 1 := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        ring
      refine (congrArg (G.pathPoint u (a :: l)) hs).trans ?_
      rw [h.pathPoint_cons_of_ge (by have := s.2.1; have := (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)
                                     linarith), add_sub_cancel_right]
      exact ih h.2 i

/-- The inclusion of the graph into the thickened graph. -/
def inclusion (G : FatGraph) : C(G.Space, (combinatorialMap G).surface) :=
  (surfaceHomeomorph G : C(G.Thickening, _)).comp G.toThickening

/-- Its values. -/
theorem inclusion_mk (d : G.Dart) (t : I) :
    inclusion G (Space.mk d t) = (combinatorialMap G).stripPoint d t 0 :=
  congrArg ((combinatorialMap G).stripPoint d t) heightHomeomorph_zero

/-- A map of the graph that is homotopic to a map of its thickening extends to the thickening, with
a homotopy to the same map. -/
theorem exists_surfaceMap {Y : Type*} [TopologicalSpace Y] (e : G.Thickening ≃ₜ Y) (φ : C(Y, Y))
    (F : C(G.Space, G.Space))
    (h : (((e : C(G.Thickening, Y)).comp G.toThickening).comp F).Homotopic
      ((φ.comp (e : C(G.Thickening, Y))).comp G.toThickening)) :
    ∃ ψ : C((combinatorialMap G).surface, (combinatorialMap G).surface),
      ψ.comp (inclusion G) = (inclusion G).comp F ∧
        (φ.comp ((surfaceHomeomorph G).symm.trans e : C((combinatorialMap G).surface, Y))).Homotopic
          (((surfaceHomeomorph G).symm.trans e : C((combinatorialMap G).surface, Y)).comp ψ) := by
  obtain ⟨r, h₁, h₂⟩ := G.exists_retraction
  let s : C((combinatorialMap G).surface, G.Thickening) := (surfaceHomeomorph G).symm
  refine ⟨(inclusion G).comp (F.comp (r.comp s)), ContinuousMap.ext fun z => ?_, ?_⟩
  · refine congrArg (fun x => inclusion G (F (r x)))
      ((surfaceHomeomorph G).symm_apply_apply (G.toThickening z)) |>.trans ?_
    exact congrArg (fun x => inclusion G (F x)) (DFunLike.congr_fun h₁ z)
  · have h₃ : (φ.comp ((e : C(G.Thickening, Y)).comp s)).Homotopic
        ((φ.comp (e : C(G.Thickening, Y))).comp ((G.toThickening.comp r).comp s)) :=
      .comp (.refl (φ.comp (e : C(G.Thickening, Y)))) (.comp h₂.symm (.refl s))
    refine h₃.trans ((ContinuousMap.Homotopic.comp h.symm (.refl (r.comp s))).trans ?_)
    have h₄ : (((e : C(G.Thickening, Y)).comp G.toThickening).comp F).comp (r.comp s) =
        ((surfaceHomeomorph G).symm.trans e : C((combinatorialMap G).surface, Y)).comp
          ((inclusion G).comp (F.comp (r.comp s))) := ContinuousMap.ext fun z =>
      congrArg e ((surfaceHomeomorph G).symm_apply_apply (G.toThickening (F (r (s z))))).symm
    rw [h₄]

/-- A map of the thickened graph that extends the map of spaces of a graph map. -/
theorem runsAlong_of_isSpaceMap {g : WalkMap G G} (hg : ∀ d, g.word d ≠ [])
    {F : C(G.Space, G.Space)} (hF : g.IsSpaceMap F)
    {ψ : C((combinatorialMap G).surface, (combinatorialMap G).surface)}
    (hψ : ψ.comp (inclusion G) = (inclusion G).comp F) :
    Published5.RunsAlong (combinatorialMap G) ψ g.word := by
  refine fun d => ⟨hg d, fun i x s hx => ?_⟩
  refine (congrArg ψ (inclusion_mk d x).symm).trans ?_
  refine (DFunLike.congr_fun hψ (Space.mk d x)).trans ?_
  refine (congrArg (inclusion G) ((hF d x).trans ?_)).trans (inclusion_mk _ s)
  refine Eq.trans ?_ (pathPoint_add (g.isWalk d) i s)
  exact congrArg (G.pathPoint (g.base d) (g.word d)) hx

end Links5.EfficientGraphMap
