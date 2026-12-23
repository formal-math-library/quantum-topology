/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Components
import Canon.Lemmas.QuantisationTheory.SurfacePresentation.Restriction

/-!
# The full presentation of a surface with several components

A flat connection of a surface with several components is presented with a base point inside every
component and one on every boundary circle.  The reduction of
`Canon.Lemmas.QuantisationTheory.SurfacePresentation.Reduction` on every component gives
`KTheory.ConjugationTwisting.SurfaceType.Connection` and its restrictions to the circles.

## Main results

* `SurfaceType.exists_reduce_eq`, `SurfaceType.existsUnique_smul`: the full presentation, whose
  choices are harmless.
* `SurfaceType.outMap_reduce`: the outgoing circles.
* `SurfaceType.exists_inMap_reduce`: the incoming circles.
-/

namespace KTheory.ConjugationTwisting.SurfaceType

open QuantisationTheory.SurfacePresentation

variable {G : Type*} [Group G] {p q : ℕ} (T : SurfaceType p q)

/-- **Every flat connection of a surface** comes from one with a base point inside every component
and one on every circle. -/
theorem exists_reduce_eq (y : T.Connection G) :
    ∃ x : ∀ i, BasedConnection G (T.genus i) (T.incoming i) (T.outgoing i),
      ∀ i, (x i).reduce = y i :=
  ⟨fun i => .expand (y i), fun i => BasedConnection.reduce_expand (y i)⟩

/-- **The choices are harmless.**  A gauge transformation `w` between two flat connections of a
surface, at the base points of its outgoing circles, lifts to exactly one of the connections with a
base point inside every component and one on every circle. -/
theorem existsUnique_smul {y y' : T.Connection G}
    {x x' : ∀ i, BasedConnection G (T.genus i) (T.incoming i) (T.outgoing i)}
    (hx : ∀ i, (x i).reduce = y i) (hx' : ∀ i, (x' i).reduce = y' i) {w : Fin q → G}
    (h : w • y = y') : ∃! u : (Fin T.components → G) × (Fin p → G), ∀ i,
      (u.1 i, (fun j => u.2 (T.inCircle ⟨i, j⟩)), fun k => w (T.outCircle ⟨i, k⟩)) • x i =
        x' i := by
  obtain rfl : y = fun i => (x i).reduce := funext fun i => (hx i).symm
  obtain rfl : y' = fun i => (x' i).reduce := funext fun i => (hx' i).symm
  choose u hu hu' using fun i => BasedConnection.existsUnique_smul (x := x i)
    (y := x' i) (w := fun k => w (T.outCircle ⟨i, k⟩)) (congrFun h i)
  have h1 (i : Fin T.components) (j : Fin (T.incoming i)) (l : Σ i, Fin (T.incoming i))
      (hl : l = ⟨i, j⟩) : (u l.1).2.1 l.2 = (u i).2.1 j := hl ▸ rfl
  refine ⟨⟨fun i => (u i).1, fun j => (u (T.inCircle.symm j).1).2.1 (T.inCircle.symm j).2⟩,
    fun i => ?_, fun v hv => ?_⟩
  · refine Eq.trans (congrArg (· • x i) ?_) (hu i).2
    exact Prod.ext rfl (Prod.ext (funext fun j => h1 i j _ (T.inCircle.symm_apply_apply _))
      (hu i).1.symm)
  · have h2 i := hu' i _ ⟨rfl, hv i⟩
    refine Prod.ext (funext fun i => congrArg Prod.fst (h2 i)) (funext fun j => ?_)
    refine (congrArg v.2 (T.inCircle.apply_symm_apply j)).symm.trans ?_
    exact congrFun (congrArg (fun z => z.2.1) (h2 (T.inCircle.symm j).1)) _

variable [TopologicalSpace G]

/-- **The restriction to the outgoing circles** keeps exactly their holonomies at their base
points. -/
theorem outMap_reduce [IsTopologicalGroup G]
    (x : ∀ i, BasedConnection G (T.genus i) (T.incoming i) (T.outgoing i)) :
    (T.outMap G).1 (fun i => (x i).reduce) = fun k =>
      Conjugation.mk ((x (T.outCircle.symm k).1).outHolonomy (T.outCircle.symm k).2) :=
  funext fun k => congrFun (BasedConnection.outMap_reduce (x (T.outCircle.symm k).1)) _

/-- **The restriction to the incoming circles.**  Flat connections with a base point inside every
component and one on every circle restrict to the incoming circles by keeping their holonomies and
the gauge transformations `v` at their base points.  The restrictions `T.inMap` of connections and
`T.inHom` of gauge transformations are isomorphic to these by the parallel transports `z x` from the
base points of the components to the incoming circles. -/
theorem exists_inMap_reduce :
    ∃ z : (∀ i, BasedConnection G (T.genus i) (T.incoming i) (T.outgoing i)) → Fin p → G,
      (∀ (u : Fin T.components → G) (v : Fin p → G) (w : Fin q → G) x,
        z (fun i => (u i, fun j => v (T.inCircle ⟨i, j⟩), fun k => w (T.outCircle ⟨i, k⟩)) • x i) =
          T.inHom G w * z x * v⁻¹) ∧
      ∀ x, ((T.inMap G).1 fun i => (x i).reduce).out = z x • fun j =>
        Conjugation.mk ((x (T.inCircle.symm j).1).inHolonomy (T.inCircle.symm j).2) := by
  choose z hz hx using fun i => BasedConnection.exists_inMap_reduce (G := G) (g := T.genus i)
    (p := T.incoming i) (m := T.outgoing i)
  refine ⟨fun x j => z _ (x (T.inCircle.symm j).1) (T.inCircle.symm j).2, fun u v w x => ?_,
    fun x => ?_⟩
  · exact funext fun j => (congrFun (hz _ _ _) _).trans
      (congrArg (fun a => _ * (v a)⁻¹) (T.inCircle.apply_symm_apply j))
  · exact funext fun j => congrFun (hx _ (x (T.inCircle.symm j).1)) (T.inCircle.symm j).2

end KTheory.ConjugationTwisting.SurfaceType
