/-
The strands of the rest of a diagram across the lens of a sweep.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Basic
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost

/-!
# Strands across the lens of a sweep

In a sweep (`MarkedSurface.IsSweep`) the arc `α` of a diagram `K₀ ∪ α` is pushed across the lens
`B` to the arc `β`.  When the rest `K₀` of the diagram has no crossing inside the lens and each of
its points in the lens lies on an arc of `K₀` that runs across the lens from `α` to `β`, these
arcs are the *strands* of `K₀`: there are finitely many of them, and they are pairwise disjoint.

Two such arcs with a common point coincide, because their intersection is open in each of them:
at a point inside the lens `K₀` is a line in a planar chart
(`MarkedSurface.exists_isOpen_inter_subset_of_isArc`), and at an end point `K₀` crosses the
boundary of the lens (`MarkedSurface.IsDisk.exists_isOpen_inter_subset_arc`).  A strand is
therefore determined by its end point on `α`, and `K₀` meets `α` in finitely many points.

## Main results

* `MarkedSurface.IsSweep.strand_subset_of_inter_nonempty`: two arcs of `K₀` across the lens that
  meet coincide.
* `MarkedSurface.IsSweep.exists_strands`: the rest of the diagram meets the lens in finitely many
  pairwise disjoint arcs from `α` to `β`, and possibly in the corners.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

section Strands

variable {B K₀ α β : Set S} {a b : S}

/-- In a sweep without crossings inside the lens, the rest `K₀` of the diagram is a line in a
planar chart at each of its points inside the lens. -/
theorem IsSweep.planarAt_line_of_mem_lens (h : IsSweep M B K₀ α β a b)
    (hc : tangleCrossings M B (α ∪ β) K₀ = ∅) {z : S} (hzK : z ∈ K₀) (hzB : z ∈ B)
    (hz : z ∉ α ∪ β) : PlanarAt K₀ z {w | w.im = 0} := by
  have hT := h.isDiskTangle
  have hzM : z ∉ M := fun hzM => by
    rcases h.marked ⟨hzB, hzM⟩ with h1 | h1
    · exact hz (Or.inl (h1 ▸ h.left.left_mem))
    · exact hz (Or.inl (h1 ▸ h.left.right_mem))
  obtain ⟨K, hK, hKeq⟩ := hT.diagram
  have hzK' : z ∈ K :=
    (hKeq.symm ▸ (⟨hzK, hzB, hz⟩ : z ∈ K₀ ∩ (B \ (α ∪ β))) : z ∈ K ∩ (B \ (α ∪ β))).1
  rcases hK.unmarked z hzK' hzM with h1 | h1
  · exact h1.of_inter_eq hT.isOpen ⟨hzB, hz⟩ hKeq
  · have h2 : z ∈ tangleCrossings M B (α ∪ β) K₀ :=
      ⟨⟨hzB, hz⟩, hzM, h1.of_inter_eq hT.isOpen ⟨hzB, hz⟩ hKeq⟩
    rw [hc] at h2
    exact h2.elim

/-- An arc of the rest `K₀` of the diagram of a sweep that lies in the lens and meets its
boundary exactly in its end points contains a neighbourhood in `K₀ ∩ B` of an end point that is
not a corner: there `K₀` crosses the boundary of the lens. -/
theorem IsSweep.exists_isOpen_inter_subset_strand (h : IsSweep M B K₀ α β a b) {τ : Set S}
    {p q : S} (hτ : Jordan.IsArc τ p q) (hτK : τ ⊆ K₀ ∩ B) (hτΓ : τ ∩ (α ∪ β) = {p, q})
    (hpa : p ≠ a) (hpb : p ≠ b) : ∃ U : Set S, IsOpen U ∧ p ∈ U ∧ K₀ ∩ B ∩ U ⊆ τ :=
  h.disk.exists_isOpen_inter_subset_arc h.isOpen hτ hτK hτΓ
    (h.crosses p ⟨(hτK hτ.left_mem).1, (hτΓ ▸ mem_insert p {q} : p ∈ τ ∩ (α ∪ β)).2⟩ hpa hpb)

/-- **Strands that meet coincide.**  In a sweep without crossings inside the lens, let `σ` and
`τ` be arcs of the rest `K₀` of the diagram in the lens, each from a point of `α` to a point of
`β` other than the corners, and each meeting the boundary of the lens in its end points only.
If they have a common point, then `σ` lies on `τ`. -/
theorem IsSweep.strand_subset_of_inter_nonempty (h : IsSweep M B K₀ α β a b)
    (hc : tangleCrossings M B (α ∪ β) K₀ = ∅) {σ τ : Set S} {u v u' v' : S}
    (hσ : Jordan.IsArc σ u v) (hσK : σ ⊆ K₀ ∩ B) (hσΓ : σ ∩ (α ∪ β) = {u, v})
    (hu : u ∈ α \ {a, b}) (hv : v ∈ β \ {a, b})
    (hτ : Jordan.IsArc τ u' v') (hτK : τ ⊆ K₀ ∩ B) (hτΓ : τ ∩ (α ∪ β) = {u', v'})
    (hu' : u' ∈ α \ {a, b}) (hv' : v' ∈ β \ {a, b}) (hne : (σ ∩ τ).Nonempty) : σ ⊆ τ := by
  -- a point of both arcs of the lens is a corner
  have hcorner : ∀ x : S, x ∈ α → x ∈ β → x ∈ ({a, b} : Set S) := fun x hxα hxβ =>
    h.inter ▸ (⟨hxα, hxβ⟩ : x ∈ α ∩ β)
  -- `τ` contains a neighbourhood in `σ` of each common point
  have hopen : ∀ z ∈ σ ∩ τ, ∃ U : Set S, IsOpen U ∧ z ∈ U ∧ σ ∩ U ⊆ τ := by
    rintro z ⟨hzσ, hzτ⟩
    by_cases hz : z ∈ α ∪ β
    · have h1 : z ∈ ({u, v} : Set S) := hσΓ ▸ (⟨hzσ, hz⟩ : z ∈ σ ∩ (α ∪ β))
      have h2 : z ∈ ({u', v'} : Set S) := hτΓ ▸ (⟨hzτ, hz⟩ : z ∈ τ ∩ (α ∪ β))
      rcases h1 with rfl | rfl
      · -- the common end point on `α`
        have h3 : z = u' := h2.resolve_right fun h3 => hv'.2 (hcorner v' (h3 ▸ hu.1) hv'.1)
        subst h3
        obtain ⟨U, hU, hzU, hKU⟩ := h.exists_isOpen_inter_subset_strand hτ hτK hτΓ
          (fun h4 => hu.2 (Or.inl h4)) fun h4 => hu.2 (Or.inr h4)
        exact ⟨U, hU, hzU, fun y hy => hKU ⟨hσK hy.1, hy.2⟩⟩
      · -- the common end point on `β`
        have h3 : z = v' := h2.resolve_left fun h3 => hu'.2 (hcorner u' hu'.1 (h3 ▸ hv.1))
        subst h3
        obtain ⟨U, hU, hzU, hKU⟩ := h.exists_isOpen_inter_subset_strand hτ.symm hτK
          (hτΓ.trans (pair_comm _ _)) (fun h4 => hv.2 (Or.inl h4)) fun h4 => hv.2 (Or.inr h4)
        exact ⟨U, hU, hzU, fun y hy => hKU ⟨hσK hy.1, hy.2⟩⟩
    · -- a common point inside the lens
      have hzu : z ≠ u' := fun h1 => hz (Or.inl (h1 ▸ hu'.1))
      have hzv : z ≠ v' := fun h1 => hz (Or.inr (h1 ▸ hv'.1))
      obtain ⟨U, hU, hzU, hKU⟩ := exists_isOpen_inter_subset_of_isArc hτ
        (fun y hy => (hτK hy).1) hzτ hzu hzv
        (h.planarAt_line_of_mem_lens hc (hσK hzσ).1 (hσK hzσ).2 hz)
      exact ⟨U, hU, hzU, fun y hy => hKU ⟨(hσK hy.1).1, hy.2⟩⟩
  -- so the common points form a closed and open subset of the connected set `σ`
  choose! U hU hzU hσU using hopen
  have hτc : IsOpen τᶜ := hτ.isCompact.isClosed.isOpen_compl
  have hcover : σ ⊆ (⋃ z ∈ σ ∩ τ, U z) ∪ τᶜ := fun y hy => by
    by_cases hyτ : y ∈ τ
    · exact Or.inl (mem_biUnion (⟨hy, hyτ⟩ : y ∈ σ ∩ τ) (hzU y ⟨hy, hyτ⟩))
    · exact Or.inr hyτ
  obtain ⟨z₀, hz₀⟩ := hne
  by_contra hsub
  obtain ⟨y, hyσ, hyτ⟩ := not_subset.1 hsub
  obtain ⟨x, hxσ, hxU, hxτ⟩ := hσ.isPreconnected _ _
    (isOpen_biUnion fun z hz => hU z hz) hτc hcover
    ⟨z₀, hz₀.1, mem_biUnion hz₀ (hzU z₀ hz₀)⟩ ⟨y, hyσ, hyτ⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxU
  exact hxτ (hσU z hz ⟨hxσ, hxz⟩)

/-- **The strands across the lens of a sweep.**  If the rest `K₀` of the diagram of a sweep has
no crossing inside the lens and every point of it in the lens, other than the corners, lies on an
arc of `K₀` in the lens from a point of `α` to a point of `β`, then `K₀` meets the lens in
finitely many pairwise disjoint such arcs, and possibly in the corners. -/
theorem IsSweep.exists_strands (h : IsSweep M B K₀ α β a b)
    (hc : tangleCrossings M B (α ∪ β) K₀ = ∅)
    (harc : ∀ x ∈ K₀ ∩ B, x ≠ a → x ≠ b → ∃ (σ : Set S) (u v : S), Jordan.IsArc σ u v ∧
      x ∈ σ ∧ σ ⊆ K₀ ∩ B ∧ σ ∩ (α ∪ β) = {u, v} ∧ u ∈ α \ {a, b} ∧ v ∈ β \ {a, b}) :
    ∃ (n : ℕ) (σ : Fin n → Set S) (u v : Fin n → S),
      (∀ i, Jordan.IsArc (σ i) (u i) (v i)) ∧ (∀ i, σ i ⊆ K₀ ∩ B) ∧
      (∀ i, σ i ∩ (α ∪ β) = {u i, v i}) ∧ (∀ i, u i ∈ α \ {a, b}) ∧
      (∀ i, v i ∈ β \ {a, b}) ∧ (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧
      K₀ ∩ B ⊆ (⋃ i, σ i) ∪ {a, b} := by
  -- the end points on `α` of the arcs across the lens: finitely many
  set P : Set S := {x | x ∈ K₀ ∩ (α ∪ β) ∧ ∃ (σ : Set S) (v : S), Jordan.IsArc σ x v ∧
    σ ⊆ K₀ ∩ B ∧ σ ∩ (α ∪ β) = {x, v} ∧ x ∈ α \ {a, b} ∧ v ∈ β \ {a, b}} with hP
  have hPfin : P.Finite := h.isDiskTangle.finite_inter.subset fun x hx => hx.1
  have : Finite P := hPfin.to_subtype
  let e : Fin (Nat.card P) ≃ P := (Finite.equivFin P).symm
  have hex : ∀ i : Fin (Nat.card P), ∃ (σ : Set S) (v : S), Jordan.IsArc σ (e i : S) v ∧
      σ ⊆ K₀ ∩ B ∧ σ ∩ (α ∪ β) = {(e i : S), v} ∧ (e i : S) ∈ α \ {a, b} ∧ v ∈ β \ {a, b} :=
    fun i => (e i).2.2
  choose σ v hσ hσK hσΓ hu hv using hex
  refine ⟨Nat.card P, σ, fun i => (e i : S), v, hσ, hσK, hσΓ, hu, hv, fun i j hij => ?_, ?_⟩
  · -- two strands that meet have the same end point on `α`
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have h1 : σ i ⊆ σ j := h.strand_subset_of_inter_nonempty hc (hσ i) (hσK i) (hσΓ i) (hu i)
      (hv i) (hσ j) (hσK j) (hσΓ j) (hu j) (hv j) (nonempty_iff_ne_empty.2 hne)
    have h2 : (e i : S) ∈ ({(e j : S), v j} : Set S) :=
      hσΓ j ▸ (⟨h1 (hσ i).left_mem, Or.inl (hu i).1⟩ : (e i : S) ∈ σ j ∩ (α ∪ β))
    rcases h2 with h2 | h2
    · exact hij (e.injective (Subtype.ext h2))
    · exact (hv j).2 (h.inter ▸ (⟨h2 ▸ (hu i).1, (hv j).1⟩ : v j ∈ α ∩ β))
  · -- every point lies on the strand with the same end point on `α`
    rintro x ⟨hxK, hxB⟩
    by_cases hxa : x = a
    · exact Or.inr (Or.inl hxa)
    by_cases hxb : x = b
    · exact Or.inr (Or.inr hxb)
    obtain ⟨τ, u, w, hτ, hxτ, hτK, hτΓ, hu', hw⟩ := harc x ⟨hxK, hxB⟩ hxa hxb
    have huP : u ∈ P := ⟨⟨(hτK hτ.left_mem).1, Or.inl hu'.1⟩, τ, w, hτ, hτK, hτΓ, hu', hw⟩
    have hi : (e (e.symm ⟨u, huP⟩) : S) = u := by rw [Equiv.apply_symm_apply]
    have hmem : u ∈ σ (e.symm ⟨u, huP⟩) := by
      have h1 := (hσ (e.symm ⟨u, huP⟩)).left_mem
      rwa [hi] at h1
    have hsub : τ ⊆ σ (e.symm ⟨u, huP⟩) :=
      h.strand_subset_of_inter_nonempty hc hτ hτK hτΓ hu' hw (hσ _) (hσK _) (hσΓ _) (hu _)
        (hv _) ⟨u, hτ.left_mem, hmem⟩
    exact Or.inl (mem_iUnion.2 ⟨_, hsub hxτ⟩)

end Strands

end MarkedSurface
