/-
The two surfaces outside of a complex of 3-cells when a cell on the boundary is removed.
-/
import Canon.Lemmas.TuraevViro.CellMoves.EndDeletion
import Canon.Lemmas.TuraevViro.CellMoves.ReductionMoves

/-!
# The two ends of a complex

When an edge or a vertex on the boundary of a complex of 3-cells between two surfaces is removed or
added, then one of the surfaces changes and the other one stays.

## Main definitions

* `TuraevViro.DartComplex.HasEnds`: the complex lies between two surfaces.
-/

namespace CombinatorialMapB

theorem mirror_mirror {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) :
    M.mirror.mirror = M := by
  obtain ⟨rot, flip, vert, edge, face, hff, _⟩ := M
  have : (fun d => face (flip (flip d))) = face := funext fun d => congrArg face (hff d)
  simp only [mirror, this, inv_inv]

/-- The vertex is erased from the mirror image too. -/
theorem IsVertexErasure.mirror {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
    (h : M.IsVertexErasure M' ι d) : M.mirror.IsVertexErasure M'.mirror ι d := by
  have hd : M.rot.symm d = M.rot d := M.rot.symm_apply_eq.2 h.rot_rot.symm
  refine ⟨(congrArg _ hd).trans (M.rot.symm_apply_apply d), hd.trans_ne h.rot_ne,
    hd.trans_ne h.rot_ne_flip, h.injective, ?_, fun x => ?_, fun x hx hx' => ?_, fun x hx => ?_⟩
  · rw [h.range_eq]
    exact congrArg (fun y => ({d, y} : Set D)ᶜ) hd.symm
  · refine M.rot.eq_symm_apply.2 ?_
    rw [← h.rot_apply]
    exact congrArg ι (M'.rot.apply_symm_apply x)
  · exact h.flip_apply x hx (by rwa [← hd])
  · exact (h.flip_apply_flip x hx).trans (congrArg M.flip hd.symm)

end CombinatorialMapB

namespace TuraevViro.DartComplex

open Function Equiv CombinatorialMapB

variable {X X' D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {A : DartComplex X}
  {A' : DartComplex X'} {ι : X' → X} {d : X} {q : D₁ ⊕ D₂ → X} {q' : D₁ ⊕ D₂ → X'}

/-- The complex `A` lies between the two surfaces, and the second one is seen from outside. -/
structure HasEnds (A : DartComplex X) (N₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
    (N₂ : CombinatorialMapB D₂ V₂ E₂ F₂) (q : D₁ ⊕ D₂ → X) : Prop where
  injective : Injective q
  range_eq : Set.range q = A.outer
  isEnd_inl : A.IsEnd N₁ (q ∘ .inl)
  isEnd_inr : A.IsEnd N₂.mirror (q ∘ .inr)

/-- A combinatorial cobordism lies between its two surfaces. -/
theorem _root_.TuraevViro.CombinatorialCobordism.HasDarts.hasEnds {W : CombinatorialCobordism N₁ N₂}
    {κ : (Σ p, W.manifold.Dart p) → X} {out : D₁ ⊕ D₂ → X} (h : W.HasDarts A κ out) :
    A.HasEnds N₁ N₂ (A.flip ∘ out) := by
  have hi : Injective (A.flip ∘ out) := A.flip.injective.comp h.out_injective
  have hO (y : D₁ ⊕ D₂) : A.flip (out y) ∈ A.outer :=
    (A.flip_mem_iff _).2 (h.range_out ▸ ⟨y, rfl⟩)
  refine ⟨hi, Set.ext fun x => ⟨?_, fun hx => ?_⟩, ⟨hi.comp Sum.inl_injective, fun y => hO _,
    fun y => congrArg A.flip (h.flip_out (.inl y)).symm, fun y => ?_⟩,
    ⟨hi.comp Sum.inr_injective, fun y => hO _,
    fun y => congrArg A.flip (h.flip_out (.inr y)).symm, fun y => ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact hO y
  · obtain ⟨y, hy⟩ := h.range_out ▸ (A.flip_mem_iff x).2 hx
    exact ⟨y, (congrArg A.flip hy).trans (A.flip_flip x)⟩
  · have h₁ : (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₁.flip y) = N₁.rot y :=
      congrArg N₁.rot (N₁.flip_flip y)
    have h₂ := h.step_out (.inl (N₁.flip y))
    rw [Sum.map_inl, h₁] at h₂
    exact (A.rot_step _).symm.trans (congrArg A.rot (h₂.trans (h.flip_out (.inl y)).symm))
  · have h₁ : (N₂.rot⁻¹ * N₂.flip) (N₂.flip y) = N₂.mirror.rot y :=
      congrArg N₂.rot.symm (N₂.flip_flip y)
    have h₂ := h.step_out (.inr (N₂.flip y))
    rw [Sum.map_inr, h₁] at h₂
    exact (A.rot_step _).symm.trans (congrArg A.rot (h₂.trans (h.flip_out (.inr y)).symm))

namespace HasEnds

variable (h : A.HasEnds N₁ N₂ q)
include h

theorem flip_apply (y : D₁ ⊕ D₂) : q (Sum.map N₁.flip N₂.flip y) = A.flip (q y) := by
  rcases y with y | y
  exacts [h.isEnd_inl.flip_apply y, h.isEnd_inr.flip_apply y]

theorem range_flip : Set.range (A.flip ∘ q) = A.outer := by
  rw [Set.range_comp, h.range_eq]
  ext x
  refine ⟨?_, fun hx => ⟨_, (A.flip_mem_iff x).2 hx, A.flip_flip x⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact (A.flip_mem_iff y).2 hy

/-- A step outside runs against a step on the surface. -/
theorem step_flip_apply (y : D₁ ⊕ D₂) : A.step (A.flip (q (Sum.map
    (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y))) = A.flip (q y) := by
  have key {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F} {q : D → X}
      (h : A.IsEnd N q) (y : D) : A.step (A.flip (q (N.rot (N.flip y)))) = A.flip (q y) := by
    rw [h.rot_apply, h.flip_apply, A.step_flip, Perm.inv_def, A.rot.symm_apply_apply]
  rcases y with y | y
  exacts [key h.isEnd_inl y, key h.isEnd_inr y]

/-- The complex upside down. -/
theorem swap : A.HasEnds N₂.mirror N₁.mirror (q ∘ Sum.swap) where
  injective := h.injective.comp (Equiv.sumComm D₂ D₁).injective
  range_eq := ((Equiv.sumComm D₂ D₁).surjective.range_comp q).trans h.range_eq
  isEnd_inl := h.isEnd_inr
  isEnd_inr := N₁.mirror_mirror.symm ▸ h.isEnd_inl

end HasEnds

section

variable {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F} (hι : Injective ι)
  (hO : ∀ x, ι x ∈ A.outer ↔ x ∈ A'.outer)
include hι hO

/-- Cells are added on the second surface. -/
theorem HasEnds.finer (h' : A'.HasEnds N₁ N₂ q') {κ : D₂ → D} {q : D → X}
    (h₁ : A.IsEnd N₁ (ι ∘ q' ∘ .inl)) (h₂ : A.IsEnd N.mirror q)
    (hκ : ∀ y, q (κ y) = ι (q' (.inr y)))
    (hr : ∀ x ∈ A.outer, x ∉ Set.range ι → x ∈ Set.range q)
    (hr' : ∀ y, q y ∈ Set.range ι → y ∈ Set.range κ) :
    A.HasEnds N₁ N (Sum.elim (ι ∘ q' ∘ .inl) q) where
  injective := h₁.injective.sumElim h₂.injective fun x y e => by
    obtain ⟨y, rfl⟩ := hr' y ⟨_, e⟩
    exact Sum.inl_ne_inr (h'.injective (hι (e.trans (hκ y))))
  range_eq := by
    rw [Set.Sum.elim_range]
    refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun x hx => ?_
    · rintro _ ⟨y, rfl⟩
      exact h₁.mem_outer y
    · rintro _ ⟨y, rfl⟩
      exact h₂.mem_outer y
    · by_cases hx' : x ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hx'
        obtain ⟨y | y, rfl⟩ := h'.range_eq ▸ (hO x).1 hx
        exacts [.inl ⟨y, rfl⟩, .inr ⟨κ y, hκ y⟩]
      · exact .inr (hr x hx hx')
  isEnd_inl := h₁
  isEnd_inr := h₂

/-- Cells are removed on the second surface. -/
theorem HasEnds.coarser (h : A.HasEnds N₁ N₂ q) {κ : D → D₂} {q₁ : D₁ → X'} {q₂ : D → X'}
    (h₁ : A'.IsEnd N₁ q₁) (h₂ : A'.IsEnd N.mirror q₂) (hκ₁ : ι ∘ q₁ = q ∘ .inl)
    (hκ₂ : ∀ y, q (.inr (κ y)) = ι (q₂ y)) (hr : ∀ y, q (.inr y) ∈ Set.range ι → y ∈ Set.range κ) :
    A'.HasEnds N₁ N (Sum.elim q₁ q₂) where
  injective := h₁.injective.sumElim h₂.injective fun x y e => Sum.inl_ne_inr (h.injective
    ((congrFun hκ₁ x).symm.trans ((congrArg ι e).trans (hκ₂ y).symm)))
  range_eq := by
    rw [Set.Sum.elim_range]
    refine Set.Subset.antisymm (Set.union_subset ?_ ?_) fun x hx => ?_
    · rintro _ ⟨y, rfl⟩
      exact h₁.mem_outer y
    · rintro _ ⟨y, rfl⟩
      exact h₂.mem_outer y
    · obtain ⟨y | y, hy⟩ := h.range_eq ▸ (hO x).2 hx
      · exact .inl ⟨y, hι ((congrFun hκ₁ y).trans hy)⟩
      · obtain ⟨y, rfl⟩ := hr y ⟨x, hy.symm⟩
        exact .inr ⟨y, hι ((hκ₂ y).symm.trans hy)⟩
  isEnd_inl := h₁
  isEnd_inr := h₂

end

section Edge

variable (h : A.IsEdgeDeletion A' ι d) (hd : d ∈ A.outer)
include h hd

/-- An edge is added on the second surface. -/
theorem IsEdgeDeletion.exists_finer_inr [Finite X] (h' : A'.HasEnds N₁ N₂ q')
    (hn : A.rot d ∈ Set.range (ι ∘ q' ∘ .inr)) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D₂ → D) (e : D)
      (q : D₁ ⊕ D → X), N.IsEdgeErasure N₂ κ e ∧ A.HasEnds N₁ N q ∧ q (.inr e) = d ∧
        ∀ y, q (Sum.map id κ y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, e, q, hE, hN, rfl, hκ, hr⟩ := h.exists_finer hd h'.isEnd_inr hn
  have hdisj {x : X} (hx : x ∈ Set.range (ι ∘ q' ∘ .inr)) : x ∉ Set.range (ι ∘ q' ∘ .inl) := by
    rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hx
    exact Sum.inr_ne_inl (h'.injective (h.injective hz))
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, e, _, N₂.mirror_mirror ▸ hE.mirror,
    h'.finer h.injective h.mem_outer_iff (h.isEnd_comp hd h'.isEnd_inl (hdisj hn)
      (hdisj (h.rot_flip_mem h'.isEnd_inr hn))) (N.mirror_mirror.symm ▸ hN) hκ (fun x hx hx' => ?_)
      hr, rfl, ?_⟩
  · rcases h.eq_or_eq_of_mem_outer hd hx hx' with rfl | rfl
    exacts [⟨e, rfl⟩, ⟨N.flip e, hN.flip_apply e⟩]
  · rintro (y | y)
    exacts [rfl, hκ y]

/-- An edge is added on the first surface. -/
theorem IsEdgeDeletion.exists_finer_inl [Finite X] (h' : A'.HasEnds N₁ N₂ q')
    (hn : A.rot d ∈ Set.range (ι ∘ q' ∘ .inl)) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D₁ → D) (e : D)
      (q : D ⊕ D₂ → X), N.IsEdgeErasure N₁ κ e ∧ A.HasEnds N N₂ q ∧ q (.inl e) = d ∧
        ∀ y, q (Sum.map κ id y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, e, q, hE, hN, he, hκ⟩ := h.exists_finer_inr hd h'.swap hn
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, e, _, N₁.mirror_mirror ▸ hE.mirror,
    N₂.mirror_mirror ▸ hN.swap, he, ?_⟩
  rintro (y | y)
  exacts [hκ (.inr y), hκ (.inl y)]

/-- An edge is removed on the second surface. -/
theorem IsEdgeDeletion.exists_coarser_inr [Finite X'] (h' : A.HasEnds N₁ N₂ q) {e : D₂}
    (he : q (.inr e) = d) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D → D₂)
      (q' : D₁ ⊕ D → X'), N₂.IsEdgeErasure N κ e ∧ A'.HasEnds N₁ N q' ∧
        ∀ y, q (Sum.map id κ y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, q₂, hE, hN, hκ, hr⟩ := h.exists_coarser hd h'.isEnd_inr he
  obtain ⟨q₁, h₁, hq₁⟩ := h.exists_isEnd hd h'.isEnd_inl fun ⟨y, hy⟩ =>
    Sum.inl_ne_inr (h'.injective (hy.trans he.symm))
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, _, N₂.mirror_mirror ▸ hE.mirror,
    h'.coarser h.injective h.mem_outer_iff h₁ (N.mirror_mirror.symm ▸ hN) hq₁ hκ hr, ?_⟩
  rintro (y | y)
  exacts [(congrFun hq₁ y).symm, hκ y]

/-- An edge is removed on the first surface. -/
theorem IsEdgeDeletion.exists_coarser_inl [Finite X'] (h' : A.HasEnds N₁ N₂ q) {e : D₁}
    (he : q (.inl e) = d) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D → D₁)
      (q' : D ⊕ D₂ → X'), N₁.IsEdgeErasure N κ e ∧ A'.HasEnds N N₂ q' ∧
        ∀ y, q (Sum.map κ id y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, q', hE, hN, hκ⟩ := h.exists_coarser_inr hd h'.swap he
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, _, N₁.mirror_mirror ▸ hE.mirror,
    N₂.mirror_mirror ▸ hN.swap, ?_⟩
  rintro (y | y)
  exacts [hκ (.inr y), hκ (.inl y)]

end Edge

section Vertex

variable [Finite X] (h : A.IsVertexDeletion A' ι d) (hA : A.IsManifold) (hd : d ∈ A.outer)
include h hA hd

/-- A vertex is added on the second surface. -/
theorem IsVertexDeletion.exists_finer_inr (h' : A'.HasEnds N₁ N₂ q')
    (hn : A.flip d ∈ Set.range (ι ∘ q' ∘ .inr)) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D₂ → D) (e : D)
      (q : D₁ ⊕ D → X), N.IsVertexErasure N₂ κ e ∧ A.HasEnds N₁ N q ∧
        ∀ y, q (Sum.map id κ y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, e, q, hE, hN, rfl, hκ, hr⟩ := h.exists_finer hA hd h'.isEnd_inr hn
  have hdisj {x : X} (hx : x ∈ Set.range (ι ∘ q' ∘ .inr)) : x ∉ Set.range (ι ∘ q' ∘ .inl) := by
    rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := hx
    exact Sum.inr_ne_inl (h'.injective (h.injective hz))
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, e, _, N₂.mirror_mirror ▸ hE.mirror,
    h'.finer h.injective h.mem_outer_iff (h.isEnd_comp hA hd h'.isEnd_inl (hdisj hn)
      (hdisj (h.flip_rot_mem h'.isEnd_inr hn))) (N.mirror_mirror.symm ▸ hN) hκ (fun x hx hx' => ?_)
      hr, ?_⟩
  · rcases h.eq_or_eq_of_mem_outer hA hd hx hx' with rfl | rfl
    exacts [⟨e, rfl⟩, ⟨N.rot e, hN.rot_apply e⟩]
  · rintro (y | y)
    exacts [rfl, hκ y]

/-- A vertex is added on the first surface. -/
theorem IsVertexDeletion.exists_finer_inl (h' : A'.HasEnds N₁ N₂ q')
    (hn : A.flip d ∈ Set.range (ι ∘ q' ∘ .inl)) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D₁ → D) (e : D)
      (q : D ⊕ D₂ → X), N.IsVertexErasure N₁ κ e ∧ A.HasEnds N N₂ q ∧
        ∀ y, q (Sum.map κ id y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, e, q, hE, hN, hκ⟩ := h.exists_finer_inr hA hd h'.swap hn
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, e, _, N₁.mirror_mirror ▸ hE.mirror,
    N₂.mirror_mirror ▸ hN.swap, ?_⟩
  rintro (y | y)
  exacts [hκ (.inr y), hκ (.inl y)]

/-- A vertex is removed on the second surface. -/
theorem IsVertexDeletion.exists_coarser_inr [Finite X'] (h' : A.HasEnds N₁ N₂ q) {e : D₂}
    (he : q (.inr e) = d) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D → D₂)
      (q' : D₁ ⊕ D → X'), N₂.IsVertexErasure N κ e ∧ A'.HasEnds N₁ N q' ∧
        ∀ y, q (Sum.map id κ y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, q₂, hE, hN, hκ, hr⟩ := h.exists_coarser hA hd h'.isEnd_inr he
  obtain ⟨q₁, h₁, hq₁⟩ := h.exists_isEnd hA hd h'.isEnd_inl fun ⟨y, hy⟩ =>
    Sum.inl_ne_inr (h'.injective (hy.trans he.symm))
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, _, N₂.mirror_mirror ▸ hE.mirror,
    h'.coarser h.injective h.mem_outer_iff h₁ (N.mirror_mirror.symm ▸ hN) hq₁ hκ hr, ?_⟩
  rintro (y | y)
  exacts [(congrFun hq₁ y).symm, hκ y]

/-- A vertex is removed on the first surface. -/
theorem IsVertexDeletion.exists_coarser_inl [Finite X'] (h' : A.HasEnds N₁ N₂ q) {e : D₁}
    (he : q (.inl e) = d) :
    ∃ (D V E F : Type) (_ : Finite D) (N : CombinatorialMapB D V E F) (κ : D → D₁)
      (q' : D ⊕ D₂ → X'), N₁.IsVertexErasure N κ e ∧ A'.HasEnds N N₂ q' ∧
        ∀ y, q (Sum.map κ id y) = ι (q' y) := by
  obtain ⟨D, V, E, F, _, N, κ, q', hE, hN, hκ⟩ := h.exists_coarser_inr hA hd h'.swap he
  refine ⟨D, V, E, F, inferInstance, N.mirror, κ, _, N₁.mirror_mirror ▸ hE.mirror,
    N₂.mirror_mirror ▸ hN.swap, ?_⟩
  rintro (y | y)
  exacts [hκ (.inr y), hκ (.inl y)]

end Vertex

end TuraevViro.DartComplex
