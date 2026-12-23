/-
A part of a topological graph is the graph near its points.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.LocalAgree
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusAssoc

/-!
# Parts of a graph near a point

When the edges of a graph are pieces of the edges of a second one, which has nothing more in some
set, the two graphs agree there.

## Main definitions

* `Links5.StringNet.IsPartVertex`: a vertex of a graph as one of a second graph.

## Main results

* `Links5.StringNet.agreeOutside_of_parts`: the two graphs agree.
* `Links5.StringNet.isPartVertex_close`: vertices of images of topological graphs.
-/

open CategoryTheory MonoidalCategory Set Topology

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet
open BordismPresentation.StringNets (mapData)
open Canon.StringNet (BoundaryValue exists_eqToHom_symm exists_eqToHom_trans)
open Published5.StringNet (AgreeNear)

universe s t v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S]

/-- A vertex of a graph as one of a second graph, the edge `e` of the first being the piece of the
edge `f e` of the second from the time `b e` to the time `b e + a e`. -/
structure IsPartVertex (D D' : GraphData C S) (f : Fin D.numEdges → Fin D'.numEdges)
    (a b : Fin D.numEdges → ℝ) (v : Fin D.numVertices) (v' : Fin D'.numVertices) : Prop where
  /-- The vertices are one point. -/
  vertex_eq : D'.vertex v' = D.vertex v
  /-- They have the same half-edges. -/
  halfEdges_eq : D'.halfEdges v' = (D.halfEdges v).map fun x => (f x.1, x.2)
  /-- They have the same colour. -/
  vertexColour_eq : ∃ he : (topData D).ends v = (topData D').ends v',
    (topData D).vertexColour v ≫ eqToHom (congrArg (Canon.endsObject id) he) =
      (topData D').vertexColour v'
  /-- The pieces are not cut off there. -/
  time_eq : ∀ x ∈ D.halfEdges v, cond x.2 (b x.1 = 0) (b x.1 + a x.1 = 1)

section Parts

variable {D D' : GraphData C S} {N : Set S} {f : Fin D.numEdges → Fin D'.numEdges}
  {a b : Fin D.numEdges → ℝ}

/-- The half-edges at a vertex of both graphs. -/
theorem IsPartVertex.germ_eq {v : Fin D.numVertices} {v' : Fin D'.numVertices}
    (h : IsPartVertex D D' f a b v v')
    (he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D'.edge (f e) (b e + a e * t) = D.edge e t)
    {x : Fin D.numEdges × Bool} (hx : x ∈ D.halfEdges v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    D'.germ (f x.1, x.2) (a x.1 * t) = D.germ x t := by
  obtain ⟨e, _ | _⟩ := x
  · refine Eq.trans (congrArg (D'.edge (f e)) ?_) (he e (1 - t) ⟨sub_nonneg.2 ht.2,
      sub_le_self _ ht.1⟩)
    have := h.time_eq _ hx
    simp only [cond_false] at this ⊢
    linear_combination -this
  · refine Eq.trans (congrArg (D'.edge (f e)) ?_) (he e t ht)
    have := h.time_eq _ hx
    simp only [cond_true] at this ⊢
    rw [this, zero_add]

/-- **Parts of a graph**: where the edges of a graph are pieces of the edges of a second graph,
which has nothing more there, the two graphs agree. -/
theorem agreeOutside_of_parts (hf : Function.Injective f) (ha : ∀ e, 0 < a e) (hb : ∀ e, 0 ≤ b e)
    (hab : ∀ e, b e + a e ≤ 1) (hc : ∀ e, D'.colour (f e) = D.colour e)
    (he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, D'.edge (f e) (b e + a e * t) = D.edge e t)
    (hcov : ∀ e', ∀ t ∈ Ioo (0 : ℝ) 1, D'.edge e' t ∈ N →
      ∃ e, f e = e' ∧ t ∈ Icc (b e) (b e + a e))
    (hv : ∀ v, D.vertex v ∈ N → ∃ v', IsPartVertex D D' f a b v v')
    (hv' : ∀ v', D'.vertex v' ∈ N → ∃ v, IsPartVertex D D' f a b v v') :
    D.AgreeOutside D' Nᶜ := by
  have hI : ∀ e, MapsTo (fun t => b e + a e * t) (Icc 0 1) (Icc 0 1) := fun e t ht =>
    ⟨add_nonneg (hb e) (mul_nonneg (ha e).le ht.1), (add_le_add_right
      (mul_le_of_le_one_right (ha e).le ht.2) _).trans (hab e)⟩
  have ha1 : ∀ e, a e ≤ 1 := fun e => by linarith [hb e, hab e]
  refine ⟨occursOutside_of_topData ⟨fun e s hs t ht _ _ => ?_, fun v hvN => ?_⟩,
    occursOutside_of_topData ⟨fun e' s hs t ht hst h => ?_, fun v' hvN => ?_⟩⟩
  · exact ⟨f e, fun t => b e + a e * t, hc e, fun x _ y _ hxy =>
      add_lt_add_right (mul_lt_mul_of_pos_left hxy (ha e)) _, by fun_prop,
      fun r hr => hI e ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩,
      fun r hr => he e r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩⟩
  · obtain ⟨v', h⟩ := hv v (not_not.1 hvN)
    obtain ⟨he', hc'⟩ := h.vertexColour_eq
    refine ⟨v', h.vertex_eq, he', hc', fun i x hi => ⟨(f x.1, x.2), ?_, 1, ⟨one_pos, le_rfl⟩,
      fun t => a x.1 * t, mul_zero _, (strictMono_mul_left_of_pos (ha _)).strictMonoOn _,
      by fun_prop, fun t ht => ⟨mul_nonneg (ha _).le ht.1, mul_le_one₀ (ha1 _) ht.1 ht.2⟩,
      fun t ht => h.germ_eq he (List.mem_of_getElem? hi) ht⟩⟩
    exact (congrArg (·[i]?) h.halfEdges_eq).trans
      (List.getElem?_map.trans (congrArg (Option.map _) hi))
  · have key : ∀ r ∈ Ioo s t, ∃ e, f e = e' ∧ r ∈ Icc (b e) (b e + a e) := fun r hr =>
      hcov e' r ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩ (not_not.1 (h r (Ioo_subset_Icc_self hr)))
    obtain ⟨m, hm⟩ := exists_between hst
    obtain ⟨e, rfl, -⟩ := key m hm
    have hsub : Icc s t ⊆ Icc (b e) (b e + a e) := by
      rw [← closure_Ioo hst.ne]
      refine closure_minimal (fun r hr => ?_) isClosed_Icc
      obtain ⟨e₁, h1, h2⟩ := key r hr
      exact hf h1 ▸ h2
    refine ⟨e, fun r => (r - b e) / a e, (hc e).symm, fun x _ y _ hxy =>
      div_lt_div_of_pos_right (sub_lt_sub_right hxy _) (ha e), by fun_prop, fun r hr =>
        ⟨div_nonneg (sub_nonneg.2 (hsub hr).1) (ha e).le, (div_le_one (ha e)).2
          (sub_le_iff_le_add'.2 (hsub hr).2)⟩, fun r hr => ?_⟩
    refine (he e _ ⟨div_nonneg (sub_nonneg.2 (hsub hr).1) (ha e).le, (div_le_one (ha e)).2
      (sub_le_iff_le_add'.2 (hsub hr).2)⟩).symm.trans (congrArg (D'.edge (f e)) ?_)
    rw [mul_div_cancel₀ _ (ha e).ne', add_sub_cancel]
  · obtain ⟨v, h⟩ := hv' v' (not_not.1 hvN)
    obtain ⟨he', hc'⟩ := exists_eqToHom_symm h.vertexColour_eq
    refine ⟨v, h.vertex_eq.symm, he', hc', fun i y hi => ?_⟩
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans
      ((congrArg (·[i]?) h.halfEdges_eq).symm.trans hi))
    have hI' : ∀ t ∈ Icc 0 (a x.1), t / a x.1 ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨div_nonneg ht.1 (ha _).le, (div_le_one (ha _)).2 ht.2⟩
    refine ⟨x, hx, a x.1, ⟨ha _, ha1 _⟩, fun t => t / a x.1, zero_div _,
      (strictMono_div_right_of_pos (ha _)).strictMonoOn _, by fun_prop, hI', fun t ht => ?_⟩
    exact (h.germ_eq he (List.mem_of_getElem? hx) (hI' t ht)).symm.trans
      (congrArg (D'.germ (f x.1, x.2)) (mul_div_cancel₀ t (ha _).ne'))

end Parts

variable [Preadditive C] {T : Type t} [TopologicalSpace T] {B : BoundaryValue S C}
  {B' : BoundaryValue T C} {φ : S → T} {G : Canon.StringNet.GraphData B}
  {H : Canon.StringNet.GraphData B'} {f : Fin G.numEdges → Fin H.numEdges}
  {a b : Fin G.numEdges → ℝ}

/-- A vertex of the image of a topological graph as one of a second graph. -/
theorem isPartVertex_close {v : Fin G.numVertices} {v' : Fin H.numVertices}
    (hv : H.vertex v' = φ (G.vertex v))
    (hh : H.halfEdges v' = (G.halfEdges v).map fun x => (f x.1, x.2))
    (hc : ∃ he : G.ends v = H.ends v',
      G.vertexColour v ≫ eqToHom (congrArg (Canon.endsObject id) he) = H.vertexColour v')
    (ht : ∀ x ∈ G.halfEdges v, cond x.2 (b x.1 = 0) (b x.1 + a x.1 = 1)) :
    IsPartVertex (mapData φ (closeData G)) (closeData H) f a b (Fin.castAdd _ v)
      (Fin.castAdd _ v') where
  vertex_eq := (Fin.append_left _ _ _).trans
    (hv.trans (congrArg φ (Fin.append_left G.vertex B.point v).symm))
  halfEdges_eq := (closeData_halfEdges_left _ _).trans
    (hh.trans (congrArg _ (closeData_halfEdges_left G v).symm))
  vertexColour_eq := exists_eqToHom_trans (exists_eqToHom_trans (exists_eqToHom_symm
    (closeData_vertexColour_left G v)) hc) (closeData_vertexColour_left H v')
  time_eq x hx := ht x (closeData_halfEdges_left G v ▸ hx)

end Links5.StringNet

end
