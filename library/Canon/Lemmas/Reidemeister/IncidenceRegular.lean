/-
Regular position of the projection of a polygonal configuration is the absence of incidences.
-/
import Canon.Lemmas.Reidemeister.IncidenceStable
import Canon.Lemmas.Reidemeister.RegularStability

/-!
# Regular position and incidences

Two descriptions of the general position of the projection of a polygonal configuration are
compared: the regularity of the projection (`Reidemeister.ProjRegular`: double points are
transversal crossings at interior points of the edges, and there are no triple points) and the
absence of incidences of the projected picture (`Reidemeister.IncidenceFree`: no projected vertex
lies on a projected edge of which it is not an end point, and no three projected edges have a
common point).

* `Reidemeister.pairStable_of_forall_not_vertexOnEdge`: when no projected vertex lies on an edge
  of which it is not an end point, every pair of edges is in stable position.
* `Reidemeister.projRegular_iff_incidenceFree`: the two agree when the successor map is injective
  and has neither fixed points nor cycles of length two.
* `Reidemeister.regular_iff_incidenceFree`: for embedded polygons in space, regular position is
  the absence of incidences of the shadow.
-/

open Set Diagram

namespace Reidemeister

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π : E →L[ℝ] EuclideanSpace ℝ (Fin 2)} {next : ι → ι} {v : ι → E}

/-- In a regular projection, two points of two different closed edges with the same projection
are the two points of a crossing of the edges, or the common vertex of two consecutive edges. -/
theorem ProjRegular.cases_of_map_edgePoint_eq (hnext : Function.Injective next)
    (h : ProjRegular π next v) {a b : ι} (hab : a ≠ b) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : π (edgePoint next v a s) = π (edgePoint next v b t)) :
    (Crosses π next v a b ∧ s = xParam π next v a b) ∨ (next a = b ∧ s = 1) ∨
      (next b = a ∧ s = 0) := by
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  -- a crossing has no end point of an edge among its two points
  have key : ∀ {c d : ι} {x y : ℝ}, Crosses π next v c d →
      π (edgePoint next v c x) = π (edgePoint next v d y) → x ≠ 0 ∧ y ≠ 0 := by
    intro c d x y hc hxy
    obtain ⟨rfl, rfl⟩ := xParam_of_map_edgePoint_eq hc.1 hxy
    exact ⟨hc.2.1.1.ne', hc.2.2.1.ne'⟩
  rcases hs.2.lt_or_eq with hs1 | hs1
  · rcases ht.2.lt_or_eq with ht1 | ht1
    · rcases h.1 a b s ⟨hs.1, hs1⟩ t ⟨ht.1, ht1⟩ hst with ⟨e, -⟩ | hc
      · exact absurd e hab
      · exact Or.inl ⟨hc, (xParam_of_map_edgePoint_eq hc.1 hst).1⟩
    · subst ht1
      rw [edgePoint_one, ← edgePoint_zero next v (next b)] at hst
      rcases h.1 a (next b) s ⟨hs.1, hs1⟩ 0 h0 hst with ⟨e, e'⟩ | hc
      · exact Or.inr (Or.inr ⟨e.symm, e'⟩)
      · exact absurd rfl (key hc hst).2
  · subst hs1
    rw [edgePoint_one, ← edgePoint_zero next v (next a)] at hst
    rcases ht.2.lt_or_eq with ht1 | ht1
    · rcases h.1 (next a) b 0 h0 t ⟨ht.1, ht1⟩ hst with ⟨e, -⟩ | hc
      · exact Or.inr (Or.inl ⟨e, rfl⟩)
      · exact absurd rfl (key hc hst).1
    · subst ht1
      rw [edgePoint_one, ← edgePoint_zero next v (next b)] at hst
      rcases h.1 (next a) (next b) 0 h0 0 h0 hst with ⟨e, -⟩ | hc
      · exact absurd (hnext e) hab
      · exact absurd rfl (key hc hst).1

/-- A regular projection has no incidences. -/
theorem ProjRegular.incidenceFree (hnext : Function.Injective next) (h : ProjRegular π next v) :
    IncidenceFree next fun a => π (v a) := by
  constructor
  · rintro c e ⟨hce, hcn, hmem⟩
    obtain ⟨s, hs, hst⟩ := exists_map_edgePoint_eq_of_mem_segment v e hmem
    have hst' : π (edgePoint next v c 0) = π (edgePoint next v e s) := by
      rw [edgePoint_zero]
      exact hst.symm
    rcases h.cases_of_map_edgePoint_eq hnext hce ⟨le_rfl, zero_le_one⟩ hs hst' with
      ⟨hc, e0⟩ | ⟨-, e0⟩ | ⟨e1, -⟩
    · exact hc.2.1.1.ne e0
    · exact zero_ne_one e0
    · exact hcn e1.symm
  · rintro a b c ⟨hab, hac, hbc, p, hpa, hpb, hpc⟩
    obtain ⟨s, hs, rfl⟩ := exists_map_edgePoint_eq_of_mem_segment v a hpa
    obtain ⟨t, ht, hst⟩ := exists_map_edgePoint_eq_of_mem_segment v b hpb
    obtain ⟨u, hu, hsu⟩ := exists_map_edgePoint_eq_of_mem_segment v c hpc
    rcases h.cases_of_map_edgePoint_eq hnext hab hs ht hst.symm with
      ⟨hcb, eb⟩ | ⟨nb, eb⟩ | ⟨nb, eb⟩ <;>
    rcases h.cases_of_map_edgePoint_eq hnext hac hs hu hsu.symm with
      ⟨hcc, ec⟩ | ⟨nc, ec⟩ | ⟨nc, ec⟩
    · exact h.2 a b c hcb hcc hbc (eb.symm.trans ec)
    · exact hcb.2.1.2.ne (eb.symm.trans ec)
    · exact hcb.2.1.1.ne' (eb.symm.trans ec)
    · exact hcc.2.1.2.ne (ec.symm.trans eb)
    · exact hbc (nb.symm.trans nc)
    · exact one_ne_zero (eb.symm.trans ec)
    · exact hcc.2.1.1.ne' (ec.symm.trans eb)
    · exact zero_ne_one (eb.symm.trans ec)
    · exact hbc (hnext (nb.trans nc.symm))

/-- When no projected vertex lies on a projected edge of which it is not an end point, every pair
of edges is in stable position: the two edges cross, or are disjoint, or are one edge that is not
vertical, or are consecutive and do not fold back.  The successor map is injective and has neither
fixed points nor cycles of length two. -/
theorem pairStable_of_forall_not_vertexOnEdge (hnext : Function.Injective next)
    (h₁ : ∀ a, next a ≠ a) (h₂ : ∀ a, next (next a) ≠ a)
    (hV : ∀ c e, ¬ VertexOnEdge next (fun a => π (v a)) c e) (a b : ι) :
    PairStable π next v a b := by
  -- a projected vertex on a projected edge is an end point of that edge
  have hmem : ∀ c e, π (v c) ∈ segment ℝ (π (v e)) (π (v (next e))) → c = e ∨ c = next e := by
    intro c e hm
    by_contra hcon
    exact hV c e ⟨fun e' => hcon (Or.inl e'), fun e' => hcon (Or.inr e'), hm⟩
  -- no edge is vertical
  have hd : ∀ a, pdir π next v a ≠ 0 := by
    intro a h0
    have e : π (v a) = π (v (next a)) := by
      rw [pdir, sub_eq_zero] at h0
      exact h0.symm
    have hm : π (v a) ∈ segment ℝ (π (v (next a))) (π (v (next (next a)))) := by
      rw [e]
      exact left_mem_segment ℝ _ _
    rcases hmem a (next a) hm with e' | e'
    · exact h₁ a e'.symm
    · exact h₂ a e'.symm
  -- consecutive edges do not fold back
  have hfold : ∀ a, NoFold π next v a := by
    intro a
    refine noFold_of_not_mem_segment (hd a) (hd (next a)) (fun hm => ?_) (fun hm => ?_)
    · rcases hmem _ _ hm with e' | e'
      · exact h₂ a e'
      · exact h₁ (next a) e'
    · rcases hmem _ _ hm with e' | e'
      · exact h₁ a e'.symm
      · exact h₂ a e'.symm
  by_cases hab : a = b
  · exact Or.inr (Or.inr (Or.inl ⟨hab, hd a⟩))
  by_cases hn1 : next a = b
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hn1, hfold a⟩)))
  by_cases hn2 : next b = a
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hn2, hfold b⟩)))
  refine (crosses_or_projDisjoint_of_not_mem_segment (fun hm => ?_) (fun hm => ?_)
    (fun hm => ?_) (fun hm => ?_)).elim Or.inl fun hdis => Or.inr (Or.inl hdis)
  · rcases hmem a b hm with e' | e'
    · exact hab e'
    · exact hn2 e'.symm
  · rcases hmem (next a) b hm with e' | e'
    · exact hn1 e'
    · exact hab (hnext e')
  · rcases hmem b a hm with e' | e'
    · exact hab e'.symm
    · exact hn1 e'.symm
  · rcases hmem (next b) a hm with e' | e'
    · exact hn2 e'
    · exact hab (hnext e').symm

/-- A projection without incidences is regular, when the successor map is injective and has
neither fixed points nor cycles of length two. -/
theorem IncidenceFree.projRegular (hnext : Function.Injective next) (h₁ : ∀ a, next a ≠ a)
    (h₂ : ∀ a, next (next a) ≠ a) (h : IncidenceFree next fun a => π (v a)) :
    ProjRegular π next v := by
  obtain ⟨hV, hT⟩ := h
  refine ⟨fun a b => (pairStable_of_forall_not_vertexOnEdge hnext h₁ h₂ hV a b).pairRegular,
    fun a b c hb hc hbc heq => ?_⟩
  refine hT a b c ⟨?_, ?_, hbc, π (edgePoint next v a (xParam π next v a b)), ?_, ?_, ?_⟩
  · rintro rfl
    exact not_crosses_self v a hb
  · rintro rfl
    exact not_crosses_self v a hc
  · exact map_edgePoint_mem_segment v a ⟨hb.2.1.1.le, hb.2.1.2.le⟩
  · rw [hb.map_edgePoint_eq]
    exact map_edgePoint_mem_segment v b ⟨hb.2.2.1.le, hb.2.2.2.le⟩
  · rw [heq, hc.map_edgePoint_eq]
    exact map_edgePoint_mem_segment v c ⟨hc.2.2.1.le, hc.2.2.2.le⟩

/-- **Regular position is the absence of incidences.**  When the successor map is injective and
has neither fixed points nor cycles of length two, the projection of a configuration is regular
exactly when the projected picture has no incidences. -/
theorem projRegular_iff_incidenceFree (hnext : Function.Injective next) (h₁ : ∀ a, next a ≠ a)
    (h₂ : ∀ a, next (next a) ≠ a) :
    ProjRegular π next v ↔ IncidenceFree next fun a => π (v a) :=
  ⟨fun h => h.incidenceFree hnext, fun h => h.projRegular hnext h₁ h₂⟩

/-- Embedded polygons in space are in regular position exactly when their shadow has no
incidences. -/
theorem regular_iff_incidenceFree {v : ι → EuclideanSpace ℝ (Fin 3)}
    (hnext : Function.Injective next) (hv : IsEmbedded next v) :
    Regular next v ↔ IncidenceFree next fun a => shadowL (v a) := by
  rw [regular_iff_projRegular]
  exact projRegular_iff_incidenceFree hnext
    (fun a e => hv.ne_next a (congrArg v e.symm)) hv.next_next_ne

end Reidemeister
