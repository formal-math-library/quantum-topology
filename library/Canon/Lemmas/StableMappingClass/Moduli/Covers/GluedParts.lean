/-
The curves glued as parts of the glued curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Restriction
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# The parts of a glued curve

A gluing with given inclusions makes every curve glued a part of the glued curve, once the branches
of its nodes are listed in the order of the glued curve; every disc of the glued curve is a disc of
exactly one part.

## Main definitions

* `IsGluingVia`: gluing by given inclusions.

## Main results

* `IsGluingVia.exists_part`, `IsGluingVia.part_unique`, `IsGluingVia.exists_part_site`.
-/

open Set Function Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {ι : Type} {gs ns : ι → ℕ}

/-- `C` is glued from the curves `Cs v` by the inclusions `i v` of their normalisations. -/
structure IsGluingVia (C : StableNodalCurve g n) (Cs : ∀ v, StableNodalCurve (gs v) (ns v))
    (joins : Set (Sym2 (Σ v, Fin (ns v)))) (leg : Fin n → Σ v, Fin (ns v))
    (i : ∀ v, (Cs v).carrier → C.carrier) : Prop where
  covers : ∀ p, p ∈ range leg ∨ ∃ z ∈ joins, p ∈ z
  mdifferentiable : ∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v)
  isOpenEmbedding : ∀ v, IsOpenEmbedding (i v)
  bijective : Bijective fun p : Σ v, (Cs v).carrier => i p.1 p.2
  nodePairs_eq : C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
    Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins
  mark_eq : ∀ j, C.mark j = i (leg j).1 ((Cs (leg j).1).mark (leg j).2)

variable {C : StableNodalCurve g n} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
  {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}
  {i : ∀ v, (Cs v).carrier → C.carrier}

/-- Gluing is gluing by some inclusions. -/
theorem isGluing_iff_exists_isGluingVia :
    C.IsGluing Cs joins leg ↔ ∃ i, IsGluingVia C Cs joins leg i :=
  ⟨fun ⟨hc, i, hi, hb, hn, hm⟩ =>
    ⟨i, hc, fun v => (hi v).1, fun v => (hi v).2, hb, hn, hm⟩,
  fun ⟨i, h⟩ => ⟨h.covers, i, fun v => ⟨h.mdifferentiable v, h.isOpenEmbedding v⟩, h.bijective,
    h.nodePairs_eq, h.mark_eq⟩⟩

namespace IsGluingVia

variable (hG : IsGluingVia C Cs joins leg i)
include hG

/-- The inclusions have disjoint images. -/
theorem eq_of_apply_eq {u v : ι} {x : (Cs u).carrier} {y : (Cs v).carrier} (h : i u x = i v y) :
    u = v :=
  congrArg Sigma.fst (hG.bijective.1 (a₁ := ⟨u, x⟩) (a₂ := ⟨v, y⟩) h)

/-- The node of the glued curve onto which a node goes. -/
theorem exists_node (v : ι) (j : Fin (Cs v).nodes) :
    ∃ k, s((C.node k).1, (C.node k).2) =
      Sym2.map (i v) s(((Cs v).node j).1, ((Cs v).node j).2) := by
  have h : Sym2.map (i v) s(((Cs v).node j).1, ((Cs v).node j).2) ∈ C.nodePairs := by
    rw [hG.nodePairs_eq]
    exact Or.inl (mem_iUnion.2 ⟨v, _, ⟨j, rfl⟩, rfl⟩)
  exact h

/-- A branch of the glued curve is a branch of one of the curves glued or a joined mark. -/
theorem branch_mem (p : Fin C.nodes × Bool) :
    (∃ v j, s((C.node p.1).1, (C.node p.1).2) =
      Sym2.map (i v) s(((Cs v).node j).1, ((Cs v).node j).2)) ∨
    ∃ z ∈ joins, ∃ q ∈ z, (toNodalCurve C).branch p = i q.1 ((Cs q.1).mark q.2) := by
  have h : s((C.node p.1).1, (C.node p.1).2) ∈ C.nodePairs := ⟨p.1, rfl⟩
  rw [hG.nodePairs_eq] at h
  rcases h with h | ⟨z, hz, he⟩
  · obtain ⟨v, _, ⟨j, rfl⟩, he⟩ := mem_iUnion.1 h
    exact Or.inl ⟨v, j, he.symm⟩
  · have hm : (toNodalCurve C).branch p ∈ s((C.node p.1).1, (C.node p.1).2) := by
      obtain ⟨k, _ | _⟩ := p <;> simp [NodalCurve.branch]
    rw [← he, Sym2.mem_map] at hm
    obtain ⟨q, hq, hqe⟩ := hm
    exact Or.inr ⟨z, hz, q, hq, hqe.symm⟩

/-- Every mark of a curve glued goes onto a branch or a mark. -/
theorem exists_mark (v : ι) (a : Fin (ns v)) :
    ∃ s, i v ((Cs v).mark a) = Sum.elim (toNodalCurve C).branch C.mark s := by
  rcases hG.covers ⟨v, a⟩ with ⟨j, hj⟩ | ⟨z, hz, hvz⟩
  · exact ⟨.inr j, by rw [Sum.elim_inr, hG.mark_eq, hj]⟩
  · have h : Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) z ∈ C.nodePairs := by
      rw [hG.nodePairs_eq]
      exact Or.inr ⟨z, hz, rfl⟩
    obtain ⟨k, hk⟩ := h
    have hm : i v ((Cs v).mark a) ∈ s((C.node k).1, (C.node k).2) := by
      simp only at hk
      rw [hk]
      exact Sym2.mem_map.2 ⟨_, hvz, rfl⟩
    rcases Sym2.mem_iff.1 hm with h | h
    exacts [⟨.inl (k, false), h⟩, ⟨.inl (k, true), h⟩]

omit hG in
/-- Branches and marks are different points. -/
theorem injective_elim_branch_mark (C : StableNodalCurve g n) :
    Injective (Sum.elim (toNodalCurve C).branch C.mark) :=
  (toNodalCurve C).injective_branch.sumElim C.injective_mark fun p j h =>
    C.mark_ne_branch j p h.symm

/-- **A curve glued is a part of the glued curve** when the branches of its nodes are listed in
the same order. -/
theorem exists_part {v : ι} {κ : Fin (Cs v).nodes → Fin C.nodes}
    (hκ : ∀ j, C.node (κ j) = (i v ((Cs v).node j).1, i v ((Cs v).node j).2)) :
    ∃ I : PartMap (Cs v) C, I.toFun = i v ∧ I.node = κ := by
  choose m hm using hG.exists_mark v
  refine ⟨{
    toFun := i v
    isOpenEmbedding := hG.isOpenEmbedding v
    mdifferentiable := hG.mdifferentiable v
    node := κ
    node_eq := hκ
    mark := m
    mark_eq := hm
    branch_cases := ?_
    mark_cases := ?_ }, rfl, rfl⟩
  · rintro p ⟨x, hx⟩
    rcases hG.branch_mem p with ⟨u, j, hj⟩ | ⟨z, -, ⟨u, a⟩, -, hq⟩
    · have hb : (toNodalCurve C).branch p ∈
          Sym2.map (i u) s(((Cs u).node j).1, ((Cs u).node j).2) := by
        rw [← hj]
        obtain ⟨k, _ | _⟩ := p <;> simp [NodalCurve.branch]
      obtain ⟨y, -, hy⟩ := Sym2.mem_map.1 hb
      obtain rfl := hG.eq_of_apply_eq (hy.trans hx.symm)
      refine Or.inl ⟨j, nodePair_injective C ?_⟩
      simp [hκ, hj]
    · obtain rfl := hG.eq_of_apply_eq (hq.symm.trans hx.symm)
      exact Or.inr ⟨a, injective_elim_branch_mark C ((hm a).symm.trans (hq.symm.trans rfl))⟩
  · rintro j ⟨x, hx⟩
    have h := hG.mark_eq j
    generalize leg j = q at h
    obtain ⟨u, a⟩ := q
    obtain rfl := hG.eq_of_apply_eq (hx.trans h)
    exact ⟨a, injective_elim_branch_mark C ((hm a).symm.trans h.symm)⟩

variable {I : ∀ v, PartMap (Cs v) C} (hI : ∀ v, (I v).toFun = i v)
include hI

open scoped Classical in
/-- A disc is a disc of one part only. -/
theorem part_unique (F : CoverDiscs C) {u v : ι}
    {s : Cut (Fintype.card ((I u).Critical F)) (Cs u).nodes ⊕ Fin (ns u)}
    {t : Cut (Fintype.card ((I v).Critical F)) (Cs v).nodes ⊕ Fin (ns v)}
    (h : (I u).site F s = (I v).site F t) : u = v := by
  obtain ⟨x, hx⟩ := (I u).center_site_mem F s
  obtain ⟨y, hy⟩ := (I v).center_site_mem F t
  rw [hI] at hx hy
  exact hG.eq_of_apply_eq (hx.trans (hy.trans (congrArg F.center h.symm)).symm)

/-- Every disc is a disc of some part. -/
theorem exists_part_site (F : CoverDiscs C) (s : Cut F.crit C.nodes ⊕ Fin n) :
    ∃ v, ∃ t, (I v).site F t = s := by
  obtain ⟨⟨v, x⟩, hx⟩ := hG.bijective.2 (F.center s)
  exact ⟨v, (I v).exists_site_eq F ⟨x, by rw [hI]; exact hx⟩⟩

end IsGluingVia

end StableMappingClass.Moduli
