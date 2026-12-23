/-
Graphs whose legs are given points, among the Jacobi diagrams on a skeleton with labels.
-/
import Canon.Jacobi.Connected
import Canon.Lemmas.SharedLemmasB.JacobiReading.Components
import Canon.Lemmas.SharedLemmasB.JacobiReading.Equivalence
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Topology.Knot.Kontsevich.Basic

/-!
# Graphs with legs at given points

The space `Jacobi.Space` has graphs with one leg at each of some given points.  These are the Jacobi
diagrams without legs on the skeleton that have each of the points once as a label.  So this space
is contained in the space `JacobiSpace` of all diagrams, and the connected parts of the two agree.

## Main statements

* `SharedLemmasB.JacobiReading.ofGraphs_injective`: the one space is contained in the other.
* `SharedLemmasB.JacobiReading.comap_connectedPart`: a combination of graphs is in the connected part
  of the one space exactly when it is in that of the other.
-/

noncomputable section

namespace SharedLemmasB.JacobiReading

open Jacobi

variable {X L : Type}

/-- The bijection `g` of the legs of a diagram with the labels gives the label of each leg. -/
def IsLabelling (E : ListedDiagram (X ⊕ L)) (g : E.L ≃ L) : Prop :=
  ∀ a, E.legs (.inr (g a)) = [a]

theorem IsLabelling.eq {E : ListedDiagram (X ⊕ L)} {g g' : E.L ≃ L} (h : IsLabelling E g)
    (h' : IsLabelling E g') : g = g' := by
  refine Equiv.ext fun a => by_contra fun hne => ?_
  exact E.legs_disjoint (.inr (g a)) (.inr (g' a)) (fun e => hne (Sum.inr.inj e))
    (h a ▸ List.mem_singleton_self a) (h' a ▸ List.mem_singleton_self a)

theorem IsLabelling.legs_inl {E : ListedDiagram (X ⊕ L)} {g : E.L ≃ L} (h : IsLabelling E g)
    (x : X) : E.legs (.inl x) = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun a ha =>
    E.legs_disjoint (.inl x) (.inr (g a)) nofun ha (h a ▸ List.mem_singleton_self a)

variable [DecidableEq L] (k : Type*) [CommRing k]

open Classical in
/-- The class of the graph of a diagram whose legs have each label once, and zero for the other
diagrams. -/
def pointCls (E : ListedDiagram (X ⊕ L)) : Space k L :=
  if h : ∃ g, IsLabelling E g then (E.graph.relabelLegs h.choose).cls k else 0

variable {k}

theorem pointCls_eq {E : ListedDiagram (X ⊕ L)} {g : E.L ≃ L} (h : IsLabelling E g) :
    pointCls k E = (E.graph.relabelLegs g).cls k := by
  have h' : ∃ g, IsLabelling E g := ⟨g, h⟩
  rw [pointCls, dif_pos h', h'.choose_spec.eq h]

theorem pointCls_eq_zero {E : ListedDiagram (X ⊕ L)} (h : ¬ ∃ g, IsLabelling E g) :
    pointCls k E = 0 :=
  dif_neg h

theorem pointCls_swapSlots (E : ListedDiagram (X ⊕ L)) (v : E.V) {i j : Fin 3} (hij : i ≠ j) :
    pointCls k (E.swapSlots v i j) = -pointCls k E := by
  by_cases h : ∃ g, IsLabelling E g
  · obtain ⟨g, hg⟩ := h
    rw [pointCls_eq hg, pointCls_eq (E := E.swapSlots v i j) (g := g) hg,
      ← Diagram.cls_swap_slots _ v hij, ← Diagram.relabelLegs_conj_swap]
  · rw [pointCls_eq_zero h, pointCls_eq_zero (E := E.swapSlots v i j) h, neg_zero]

variable (k) (closed : X → Bool)

/-- The diagrams whose legs have each label once go to their graphs, and the others to zero. -/
def toPoints : BasedSpace k closed L →ₗ[k] Space k L :=
  BasedSpace.lift k closed L (pointCls k)
    (fun D E h => by
      obtain ⟨f, g, hg, -, hy⟩ := h
      by_cases hD : ∃ e, IsLabelling D e
      · obtain ⟨e, he⟩ := hD
        have hE : IsLabelling E (g.symm.trans e) := fun a => by
          have := hy (e (g.symm a))
          rwa [he, List.map_singleton, Equiv.apply_symm_apply, List.perm_singleton] at this
        rw [pointCls_eq he, pointCls_eq hE, ← Diagram.cls_relabel (D.graph.relabelLegs e) f]
        congr 1
        rw [Diagram.relabelLegs, Diagram.relabelLegs, Diagram.relabel, hg, Diagram.map_map,
          Diagram.map_map]
        congr 1
        ext (⟨v, i⟩ | a) <;> simp [Diagram.legEquiv]
      · rw [pointCls_eq_zero hD, pointCls_eq_zero]
        rintro ⟨e, he⟩
        refine hD ⟨g.trans e, fun a => ?_⟩
        have := hy (e (g a))
        rw [he, List.singleton_perm] at this
        exact List.map_injective_iff.2 g.injective this.symm)
    (fun E v i j hij => pointCls_swapSlots E v hij)
    (fun E v w hvw hE => by
      rw [ListedDiagram.ihxH, ListedDiagram.ihxX, pointCls_swapSlots _ _ (by decide),
        pointCls_swapSlots _ _ (by decide), pointCls_swapSlots _ _ (by decide), neg_neg,
        sub_neg_eq_add]
      by_cases h : ∃ g, IsLabelling E g
      · obtain ⟨g, hg⟩ := h
        rw [pointCls_eq hg, pointCls_eq (E := E.conj _) (g := g) hg,
          pointCls_eq (E := E.conj _) (g := g) hg, Diagram.cls_ihx _ hvw, add_comm,
          ← Diagram.relabelLegs_conj_swap, ← Diagram.relabelLegs_conj_swap]
        rw [Diagram.relabelLegs_pair_inl, hE]
        rfl
      · rw [pointCls_eq_zero h, pointCls_eq_zero (E := E.conj _) h,
          pointCls_eq_zero (E := E.conj _) h, add_zero])
    (fun E x l₁ l₂ p q hpq hl => by
      have h (E' : ListedDiagram (X ⊕ L)) (a : E'.L) (ha : a ∈ E'.legs (.inl x)) :
          pointCls k E' = 0 :=
        pointCls_eq_zero fun ⟨g, hg⟩ => by simp [hg.legs_inl x] at ha
      have hp : p ∈ E.legs (.inl x) := by simp [hl]
      rw [h E p hp, h (E.permLegs _) _ (List.mem_map_of_mem hp), sub_zero]
      exact h (E.fuse p q hpq) ⟨p, hpq⟩ (List.mem_filterMap.2 ⟨p, hp, dif_pos hpq⟩))

variable (X) [Fintype L]

/-- The diagram on a given graph that has no leg on the skeleton and whose legs are their own
labels. -/
def atPoints {n : ℕ} (G : Diagram (Fin n) L) : ListedDiagram (X ⊕ L) :=
  .mk (V := Fin n) (L := L) G (Sum.elim (fun _ => []) fun l => [l])
    (by rintro (x | l) <;> simp)
    (by
      rintro (x | l) (y | m) h
      exacts [List.disjoint_nil_left _, List.disjoint_nil_left _, List.disjoint_nil_right _,
        by simpa using fun e => h (congrArg _ e.symm)])
    fun l => ⟨.inr l, List.mem_singleton_self l⟩

variable {X}

/-- The graphs with legs at given points go to themselves. -/
def ofPoints : Space k L →ₗ[k] BasedSpace k closed L :=
  Space.lift (fun _ G => BasedSpace.of k closed L (atPoints X G))
    (fun n G e => BasedSpace.of_iso ⟨e, .refl L, rfl, fun x => by
      split_ifs
      exacts [.refl _, rfl], fun y => .refl _⟩)
    (fun n G v i j hij => BasedSpace.of_swapSlots (atPoints X G) v hij)
    fun _ G _ _ hvw h => BasedSpace.of_ihx_add (atPoints X G) hvw h

theorem ofPoints_of {n : ℕ} (G : Diagram (Fin n) L) :
    ofPoints k closed (Space.of k n G) = BasedSpace.of k closed L (atPoints X G) :=
  Space.lift_of _ _ _ _ n G

theorem toPoints_ofPoints (a : Space k L) : toPoints k closed (ofPoints k closed a) = a := by
  suffices h : toPoints k closed ∘ₗ ofPoints k closed = .id from LinearMap.congr_fun h a
  refine Space.hom_ext fun n G => ?_
  have h : IsLabelling (atPoints X G) (.refl L) := fun _ => rfl
  rw [LinearMap.comp_apply, ofPoints_of, toPoints, BasedSpace.lift_of, pointCls_eq h]
  exact (congrArg (Diagram.cls k) (Diagram.relabelLegs_refl G)).trans (Diagram.cls_fin n G)

variable (X : TangleSkeleton)

/-- The graphs with legs at given points, as Jacobi diagrams on a skeleton without legs on it. -/
def ofGraphs : Space k L →ₗ[k] JacobiSpace k X L :=
  (basedEquiv X L k).toLinearMap ∘ₗ ofPoints k Sum.isLeft

theorem ofGraphs_of {D : JacobiDiagram X L} {n : ℕ} {G : Diagram (Fin n) L}
    (h : Reads D (atPoints _ G)) : ofGraphs k X (Space.of k n G) = cls k D := by
  rw [ofGraphs, LinearMap.comp_apply, ofPoints_of]
  exact basedEquiv_of h

theorem toPoints_ofGraphs (a : Space k L) :
    toPoints k Sum.isLeft ((basedEquiv X L k).symm (ofGraphs k X a)) = a := by
  rw [ofGraphs, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    toPoints_ofPoints]

theorem ofGraphs_injective : Function.Injective (ofGraphs k X : Space k L →ₗ[k] _) :=
  fun a b h => by rw [← toPoints_ofGraphs k X a, h, toPoints_ofGraphs]

/-- A combination of graphs with legs at given points is in the connected part of their space
exactly when it is in the connected part of the space of all Jacobi diagrams. -/
theorem comap_connectedPart :
    (JacobiSpace.connectedPart k X L).comap (ofGraphs k X) = connSubmodule k L := by
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · rw [← toPoints_ofGraphs k X a]
    have : JacobiSpace.connectedPart k X L ≤ (connSubmodule k L).comap
        (toPoints k Sum.isLeft ∘ₗ (basedEquiv X L k).symm.toLinearMap) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, hD, rfl⟩
      obtain ⟨E, h⟩ := exists_reads' D
      change toPoints k Sum.isLeft ((basedEquiv X L k).symm (cls k D)) ∈ connSubmodule k L
      rw [← show _ = cls k D from basedEquiv_of h, LinearEquiv.symm_apply_apply, toPoints,
        BasedSpace.lift_of]
      by_cases hE : ∃ g, IsLabelling E g
      · obtain ⟨g, hg⟩ := hE
        rw [pointCls_eq hg]
        exact Submodule.subset_span
          ⟨_, _, (((isConnected_iff h).1 hD).relabelLegs g).relabel _, rfl⟩
      · rw [pointCls_eq_zero hE]
        exact zero_mem _
    exact this ha
  · rintro _ ⟨n, G, hG, rfl⟩
    obtain ⟨D, h⟩ := exists_reads (atPoints _ G)
    exact Submodule.subset_span ⟨D, (isConnected_iff h).2 hG, (ofGraphs_of k X h).symm⟩

end SharedLemmasB.JacobiReading
