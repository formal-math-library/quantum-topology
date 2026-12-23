/-
The darts of a cobordism with a new edge or a new vertex on its boundary.
-/
import Canon.Lemmas.TuraevViro.CellMoves.Erasure
import Canon.Lemmas.TuraevViro.CylinderCells.CutSides

/-!
# Moves on the ends of a cobordism by its darts

When an edge or a vertex on the boundary is removed from a complex and the rest is the darts of a
combinatorial cobordism, then the complex is the darts of this cobordism with a new edge or a new
vertex on one of its two surfaces.

## Main results

* `TuraevViro.CombinatorialCobordism.HasDarts.exists_cutTarget`, `exists_cutSource`: a new edge.
* `TuraevViro.CombinatorialCobordism.HasDarts.exists_subdivideTarget`, `exists_subdivideSource`: a
  new vertex.
-/

namespace TuraevViro

open Function Equiv CombinatorialMapB

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W : CombinatorialCobordism N₁ N₂} {X X' : Type*} {A : DartComplex X} {A' : DartComplex X'}
  {ι : X' → X} {d : X} {out : D₁ ⊕ D₂ → X}

theorem CombinatorialCobordism.side_step (y : D₁ ⊕ D₂) : (W.side (Sum.map
    (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y)).1 =
      W.manifold.toCellGluing.step (W.side y).1 := by
  rcases y with y | y
  · exact W.step_inl y
  · exact W.step_inr y

namespace DartComplex.IsVertexDeletion

variable (h : A.IsVertexDeletion A' ι d)
include h

theorem step_apply (x : X') (hx : A.flip (ι x) ∈ Set.range ι) : ι (A'.step x) = A.step (ι x) :=
  A.rot.injective (by rw [← h.rot_apply, A'.rot_step, A.rot_step, h.flip_apply x hx])

theorem step_apply_of_notMem (x : X') (hx : A.flip (ι x) ∉ Set.range ι) :
    ι (A'.step x) = A.step (A.step (ι x)) :=
  A.rot.injective (by rw [← h.rot_apply, A'.rot_step, A.rot_step, h.flip_apply_of_notMem x hx])

theorem glue_apply (x : X') : A.glue (ι x) = A.flip (ι (A'.flip (A'.glue x))) := by
  have h₁ := h.glue_flip (A'.glue x)
  rw [A'.glue_glue] at h₁
  rw [← h₁, A.glue_glue]

/-- The darts of a gluing with a new vertex on an edge. -/
theorem exists_hasDarts {M : CombinatorialThreeManifold} {κ : (Σ p, M.Dart p) → X'}
    (hM : M.toCellGluing.HasDarts A' κ) {e : M.toCellGluing.MEdge}
    (he : ∀ x, M.toCellGluing.edgeOf x = e ↔ A.flip (ι (κ x)) ∉ Set.range ι) :
    ∃ κ' : (Σ p, (M.subdivide e).Dart p) → X, (M.subdivide e).toCellGluing.HasDarts A κ' ∧
      ∀ x, κ' (M.subdivideDarts e (.inl x)) = ι (κ x) := by
  let g : (Σ p, M.Dart p) ⊕ M.DartAlong e → X :=
    Sum.elim (fun x => ι (κ x)) fun x => A.flip (ι (κ x.1))
  have hg : ∀ z, g ((M.subdivideDarts e).symm (M.subdivideDarts e z)) = g z := fun z =>
    congrArg g (Equiv.symm_apply_apply _ z)
  have hff : ∀ x : M.DartAlong e, M.toCellGluing.flip x.flip.1 = x.1 := fun x => M.flip_flip' x.1
  have hinj : ∀ {x y}, A.flip (ι (κ x)) = ι y → M.toCellGluing.edgeOf x ≠ e := fun hxy hx =>
    (he _).1 hx ⟨_, hxy.symm⟩
  refine ⟨fun x => g ((M.subdivideDarts e).symm x), ⟨fun x y hxy => ?_, Set.Subset.antisymm ?_
    fun x hx => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x hx => ?_⟩, fun x => hg _⟩
  · obtain ⟨x | x, rfl⟩ := (M.subdivideDarts e).surjective x <;>
      obtain ⟨y | y, rfl⟩ := (M.subdivideDarts e).surjective y <;>
      replace hxy := (hg _).symm.trans (hxy.trans (hg _))
    · rw [hM.injective (h.injective hxy)]
    · exact absurd y.2 (hinj hxy.symm)
    · exact absurd x.2 (hinj hxy)
    · rw [Subtype.ext (hM.injective (h.injective (A.flip.injective hxy)))]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x | x, rfl⟩ := (M.subdivideDarts e).surjective x <;>
      refine (congrArg (· ∉ A.outer) (hg _)).mpr ?_
    · exact (h.mem_outer_iff _).not.2 (hM.notMem_outer x)
    · exact ((A.flip_mem_iff _).trans (h.mem_outer_iff _)).not.2 (hM.notMem_outer x.1)
  · by_cases hx' : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx'
      obtain ⟨x, rfl⟩ := hM.exists_eq ((h.mem_outer_iff x).not.1 hx)
      exact ⟨M.subdivideDarts e (.inl x), hg _⟩
    · obtain ⟨y, hy⟩ := h.flip_mem x hx'
      obtain ⟨y, rfl⟩ := hM.exists_eq (x := y) (by rwa [← h.mem_outer_iff, hy, A.flip_mem_iff])
      have hy' : A.flip (ι (κ y)) = x := by rw [hy, A.flip_flip]
      exact ⟨M.subdivideDarts e (.inr ⟨y, (he y).2 (hy' ▸ hx')⟩), (hg _).trans hy'⟩
  · obtain ⟨x | x, rfl⟩ := (M.subdivideDarts e).surjective x <;>
      refine (congrArg (fun z => g ((M.subdivideDarts e).symm z))
        (M.flip_subdivideDarts e _)).trans ?_ <;> rw [hg, hg]
    · by_cases hx : M.toCellGluing.edgeOf x = e
      · rw [CombinatorialThreeManifold.flipAlong_inl_of_eq ⟨x, hx⟩]
        rfl
      · rw [CombinatorialThreeManifold.flipAlong_inl_of_ne hx]
        have h₁ := h.flip_apply _ (not_not.1 ((he x).not.1 hx))
        rwa [← hM.flip_apply] at h₁
    · exact (A.flip_flip _).symm
  · obtain ⟨x | x, rfl⟩ := (M.subdivideDarts e).surjective x <;>
      refine (congrArg (fun z => g ((M.subdivideDarts e).symm z))
        (M.step_subdivideDarts e _)).trans ?_ <;> rw [hg, hg]
    · by_cases hx : M.toCellGluing.edgeOf x = e
      · rw [CombinatorialThreeManifold.stepAlong_inl_of_eq ⟨x, hx⟩]
        have h₁ := h.flip_apply_of_notMem _ ((he x).1 hx)
        rw [← hM.flip_apply] at h₁
        exact (congrArg A.flip h₁).trans (A.flip_flip _)
      · rw [CombinatorialThreeManifold.stepAlong_inl_of_ne hx]
        have h₁ := h.step_apply _ (not_not.1 ((he x).not.1 hx))
        rwa [← hM.step_apply] at h₁
    · have hx := (he _).1 x.flip.2
      have h₁ := h.step_apply_of_notMem _ hx
      have h₂ := h.flip_apply_of_notMem _ hx
      rw [← hM.flip_apply, hff] at h₂
      rw [← hM.step_apply] at h₁
      refine h₁.trans (congrArg A.step (Eq.trans ?_ (congrArg A.flip h₂).symm))
      rw [A.flip_flip]
  · obtain ⟨x | x, rfl⟩ := (M.subdivideDarts e).surjective x
    · refine (M.isInterior_subdivideDarts_inl e x).trans ?_
      rw [hM.isInterior_iff, hg]
      refine not_congr (Iff.trans ?_ (iff_of_eq (congrArg (· ∈ A.outer) (h.glue_apply _).symm)))
      rw [A.flip_mem_iff, h.mem_outer_iff, A'.flip_mem_iff]
    · refine (M.isInterior_subdivideDarts_inr e x).trans ?_
      rw [hM.isInterior_iff, hg, ← h.mem_outer_iff, ← h.glue_flip, ← hM.flip_apply, hff]
      rfl
  · obtain ⟨x | x, rfl⟩ := (M.subdivideDarts e).surjective x <;>
      refine (congrArg (fun z => g ((M.subdivideDarts e).symm z))
        (M.glue_subdivideDarts e _)).trans ?_ <;> rw [hg, hg]
    · replace hx := (M.isInterior_subdivideDarts_inl e x).1 hx
      refine Eq.trans ?_ (h.glue_apply (κ x)).symm
      rw [← hM.glue_apply x hx, ← hM.flip_apply]
      by_cases hx' : M.toCellGluing.edgeOf x = e
      · rw [CombinatorialThreeManifold.glueAlong_inl_of_eq ⟨x, hx'⟩ hx]
        rfl
      · rw [CombinatorialThreeManifold.glueAlong_inl_of_ne hx']
        rw [← M.edgeOf_glue hx, ← M.edgeOf_flip] at hx'
        rw [← h.flip_apply _ (not_not.1 ((he _).not.1 hx')), ← hM.flip_apply, M.flip_flip']
        rfl
    · replace hx := (M.isInterior_subdivideDarts_inr e x).1 hx
      rw [CombinatorialThreeManifold.glueAlong_inr hx]
      have h₁ := h.glue_flip (κ x.flip.1)
      rw [← hM.flip_apply, hff, ← hM.glue_apply _ hx] at h₁
      exact h₁.symm

end DartComplex.IsVertexDeletion

variable {D₁' V₁' E₁' F₁' D₂' V₂' E₂' F₂' D V E F : Type} [Finite D₁'] [Finite D₂'] [Finite D]
  {N₁' : CombinatorialMapB D₁' V₁' E₁' F₁'} {N₂' : CombinatorialMapB D₂' V₂' E₂' F₂'}
  {W' : CombinatorialCobordism N₁' N₂'} {κ' : (Σ p, W'.manifold.Dart p) → X'}
  {out' : D₁' ⊕ D₂' → X'} {f : D₁' ⊕ D₂' → D₁ ⊕ D₂} {N : CombinatorialMapB D V E F}

/-- The darts of a cobordism with a new edge on its boundary. -/
theorem DartComplex.IsEdgeDeletion.exists_hasDarts (h : A.IsEdgeDeletion A' ι d)
    (hW' : W'.HasDarts A' κ' out') (hinj : Injective out) (hr : Set.range out = A.outer)
    (hflip : ∀ y, A.flip (out y) = out (Sum.map N₁.flip N₂.flip y))
    (hstep : ∀ y, A.step (out (Sum.map (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y)) =
      out y)
    (hd : d ∈ A.outer) (hι : ∀ y, out (f y) = ι (out' y))
    {j : (Σ p, W'.manifold.Dart p) → Σ p, W.manifold.Dart p} (hj : Injective j)
    (hjf : ∀ x, W.manifold.toCellGluing.flip (j x) = j (W'.manifold.toCellGluing.flip x))
    (hjs : ∀ x, W'.manifold.toCellGluing.IsInterior x →
      W.manifold.toCellGluing.step (j x) = j (W'.manifold.toCellGluing.step x))
    (hjg : ∀ x, W.manifold.glue (j x) = j (W'.manifold.glue x))
    (hjr : ∀ x, W.manifold.toCellGluing.IsInterior x → x ∈ Set.range j)
    (hf : ∀ y, (W.side (f y)).1 = j (W'.side y).1) : ∃ κ, W.HasDarts A κ out := by
  have hji : ∀ x, W.manifold.toCellGluing.IsInterior (j x) ↔
      W'.manifold.toCellGluing.IsInterior x := fun x => by
    rw [CellGluing.IsInterior, CellGluing.IsInterior, hjg, hj.ne_iff]
  have hs : ∀ {x y}, j x = (W.side y).1 → ι (κ' x) = A.glue (out y) := fun {x y} hx => by
    obtain ⟨z, hz⟩ := W'.side.surjective ⟨x, (hji x).not.1 (hx ▸ (W.side y).2)⟩
    obtain rfl : (W'.side z).1 = x := congrArg Subtype.val hz
    rw [← W.side.injective (Subtype.ext ((hf z).trans hx)), hι, ← h.glue_apply, hW'.glue_out]
  have key : ∀ z, ∃ x, (∀ w, j w = z → x = ι (κ' w)) ∧ ∀ y, (W.side y).1 = z → x = A.glue (out y) :=
    fun z => by
      by_cases hz : W.manifold.toCellGluing.IsInterior z
      · obtain ⟨w, rfl⟩ := hjr z hz
        exact ⟨ι (κ' w), fun w' hw => by rw [hj hw], fun y hy => hs hy.symm⟩
      · obtain ⟨y, hy⟩ := W.side.surjective ⟨z, hz⟩
        obtain rfl : (W.side y).1 = z := congrArg Subtype.val hy
        refine ⟨A.glue (out y), fun w hw => (hs hw).symm, fun y' hy' => ?_⟩
        rw [W.side.injective (Subtype.ext hy')]
  choose κ hκ hκ' using key
  replace hκ := fun x => hκ _ x rfl
  replace hκ' := fun y => hκ' _ y rfl
  have hO : ∀ {x}, x ∉ Set.range ι → x ∉ A.outer → A.glue x ∈ A.outer := fun {x} hx hx' => by
    have h₁ := (A.flip_mem_iff d).2 hd
    rcases (h.notMem_range_iff x).1 hx with rfl | rfl | rfl | rfl
    · exact absurd hd hx'
    · exact absurd h₁ hx'
    · rwa [A.glue_glue]
    · rwa [← h.glue_flip, A.glue_glue]
  have hi : ∀ x, A.glue (κ x) ∈ A.outer ↔ ¬ W.manifold.toCellGluing.IsInterior x := fun x => by
    by_cases hx : W.manifold.toCellGluing.IsInterior x
    · obtain ⟨x, rfl⟩ := hjr x hx
      rw [hκ, ← h.glue_apply, h.mem_outer_iff, hji, hW'.toCellGluing.isInterior_iff, not_not]
    · obtain ⟨y, hy⟩ := W.side.surjective ⟨x, hx⟩
      obtain rfl : (W.side y).1 = x := congrArg Subtype.val hy
      rw [hκ', A.glue_glue, ← hr]
      exact iff_of_true ⟨y, rfl⟩ hx
  have hc : ∀ {x}, ¬ W.manifold.toCellGluing.IsInterior x → ∃ y, (W.side y).1 = x := fun {x} hx =>
    (W.side.surjective ⟨x, hx⟩).imp fun y => congrArg Subtype.val
  refine ⟨κ, fun x y hxy => ?_, Set.Subset.antisymm ?_ fun x hx => ?_, hr, fun x => ?_, fun x => ?_,
    fun x hx => ?_, fun y => by rw [hκ', A.glue_glue], hflip⟩
  · have h₁ := hi x
    rw [hxy, hi y, not_iff_not] at h₁
    by_cases hx : W.manifold.toCellGluing.IsInterior x
    · obtain ⟨y, rfl⟩ := hjr y (h₁.2 hx)
      obtain ⟨x, rfl⟩ := hjr x hx
      rw [hκ, hκ] at hxy
      rw [hW'.injective (h.injective hxy)]
    · obtain ⟨y, rfl⟩ := hc (h₁.not.2 hx)
      obtain ⟨x, rfl⟩ := hc hx
      rw [hκ', hκ'] at hxy
      rw [hinj (A.glue.injective hxy)]
  · rintro _ ⟨x, rfl⟩
    by_cases hx : W.manifold.toCellGluing.IsInterior x
    · obtain ⟨x, rfl⟩ := hjr x hx
      rw [hκ, Set.mem_compl_iff, h.mem_outer_iff]
      exact hW'.toCellGluing.notMem_outer x
    · obtain ⟨x, rfl⟩ := hc hx
      rw [hκ']
      exact A.glue_notMem _ (hr ▸ ⟨x, rfl⟩)
  · by_cases hx' : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx'
      rw [Set.mem_compl_iff, h.mem_outer_iff] at hx
      obtain ⟨x, rfl⟩ := hW'.toCellGluing.exists_eq hx
      exact ⟨j x, hκ x⟩
    · obtain ⟨y, hy⟩ := hr ▸ hO hx' hx
      exact ⟨(W.side y).1, by rw [hκ', hy, A.glue_glue]⟩
  · by_cases hx : x ∈ Set.range j
    · obtain ⟨x, rfl⟩ := hx
      rw [hjf, hκ, hκ, hW'.flip_apply, h.flip_apply]
    · obtain ⟨y, rfl⟩ := hc (mt (hjr x) hx)
      have h₁ : ¬ W.manifold.toCellGluing.IsInterior (W.manifold.toCellGluing.flip (W.side y).1) :=
        fun h₁ => hx ((apply_mem_range_iff (fun x => (hjf x).symm) _).1 (hjr _ h₁))
      have h₂ : out y ∉ Set.range ι := by
        rintro ⟨z, hz⟩
        have hz' : z ∈ A'.outer := by
          rw [← h.mem_outer_iff, hz, ← hr]
          exact ⟨y, rfl⟩
        obtain ⟨w, rfl⟩ := hW'.range_out ▸ hz'
        exact hx ⟨_, by rw [← hf, hinj ((hι w).trans hz)]⟩
      rw [show W.manifold.toCellGluing.flip (W.side y).1 = _ from congrArg Subtype.val
        (W.manifold.freeDart_eq_of_eqvGen (x := W.side _) (y := ⟨_, h₁⟩) (W.flip_class y)).symm,
        hκ', hκ', ← hflip, h.glue_flip_apply ((h.notMem_range_iff _).1 h₂)]
  · by_cases hx : W.manifold.toCellGluing.IsInterior x
    · obtain ⟨x, rfl⟩ := hjr x hx
      rw [hjs x ((hji x).1 hx), hκ, hκ, hW'.step_apply, h.step_apply]
      by_contra hn
      have h₁ := hO hn (by
        rw [A.step_mem_iff, h.mem_outer_iff]
        exact hW'.toCellGluing.notMem_outer x)
      rw [← A.step_mem_iff, A.step_glue_step, ← hκ, hi] at h₁
      exact h₁ hx
    · obtain ⟨y, rfl⟩ := hc hx
      rw [← W.side_step, hκ', hκ', ← hstep y, A.step_glue_step]
  · obtain ⟨x, rfl⟩ := hjr x hx
    rw [hjg, hκ, hκ, hW'.glue_apply x ((hji x).1 hx), h.glue_apply]

/-- The edge of the surface on which the removed vertex lies. -/
theorem DartComplex.IsVertexDeletion.edgeOf_side_eq_iff (h : A.IsVertexDeletion A' ι d)
    (hW' : W'.HasDarts A' κ' out') (hinj : Injective out)
    (hflip : ∀ y, A.flip (out y) = out (Sum.map N₁.flip N₂.flip y))
    (hι : ∀ y, A.flip (out (f y)) = ι (A'.flip (out' y))) {y : D₁' ⊕ D₂'}
    (hy : Sum.map N₁.flip N₂.flip (f y) ∉ Set.range f) (x : Σ p, W'.manifold.Dart p) :
    W'.manifold.toCellGluing.edgeOf x = W'.manifold.toCellGluing.edgeOf (W'.side y).1 ↔
      A.flip (ι (κ' x)) ∉ Set.range ι := by
  have hy' : A.flip (ι (κ' (W'.side y).1)) ∉ Set.range ι := by
    rw [← hW'.glue_out, ← h.glue_flip, ← hι, A.flip_flip, ← Perm.mul_apply, ← around,
      h.around_mem_range_iff]
    rintro ⟨z, hz⟩
    have h₁ := h.flip_apply z (by rw [hz, hι]; exact ⟨_, rfl⟩)
    rw [hz, hι] at h₁
    rw [A'.flip.injective (h.injective h₁)] at hz
    refine hy ⟨Sum.map N₁'.flip N₂'.flip y, hinj (A.flip.injective ?_)⟩
    rw [hι, ← hW'.flip_out, A'.flip_flip, hz, ← hflip, A.flip_flip]
  rw [hW'.edgeOf_eq_iff]
  exact ⟨fun e => (h.flip_mem_iff_of_edge_eq e).not.2 hy', fun hx => h.edge_eq hx hy'⟩

omit [Finite D₁'] [Finite D₂'] in
/-- A gluing with given darts is a cobordism with these darts when some darts outside belong to its
surfaces, and each of the others is followed by one of these. -/
theorem CellGluing.HasDarts.hasDarts {κ : (Σ p, W.manifold.Dart p) → X}
    (hW : W.manifold.toCellGluing.HasDarts A κ) (hr : Set.range out = A.outer)
    (hflip : ∀ y, A.flip (out y) = out (Sum.map N₁.flip N₂.flip y))
    (hstep : ∀ y, A.step (out (Sum.map (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y)) =
      out y) (hf : ∀ y, A.glue (κ (W.side (f y)).1) = out (f y))
    (hs : ∀ y ∉ Set.range f, Sum.map (N₁.mirror.rot⁻¹ * N₁.mirror.flip) (N₂.rot⁻¹ * N₂.flip) y ∈
      Set.range f) : W.HasDarts A κ out where
  injective := hW.injective
  range_eq := hW.range_eq
  range_out := hr
  flip_apply := hW.flip_apply
  step_apply := hW.step_apply
  glue_apply := hW.glue_apply
  glue_side y := by
    by_cases hy : y ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hy
      exact hf y
    · obtain ⟨z, hz⟩ := hs y hy
      rw [← hstep y, ← hz, ← hf, hz, W.side_step, hW.step_apply, A.step_glue_step]
  flip_out := hflip

namespace CombinatorialCobordism.HasDarts

variable (hW' : W'.HasDarts A' κ' out')
include hW'

section Target

variable {out : D₁' ⊕ D → X} (hinj : Injective out) (hr : Set.range out = A.outer)
  (hflip : ∀ y, A.flip (out y) = out (Sum.map N₁'.flip N.flip y))
  (hstep : ∀ y, A.step (out (Sum.map (N₁'.mirror.rot⁻¹ * N₁'.mirror.flip) (N.rot⁻¹ * N.flip) y)) =
    out y) {ι₂ : D₂' → D} {d₂ : D}
include hinj hr hflip hstep

/-- **A new edge on the second surface.** -/
theorem exists_cutTarget (h : A.IsEdgeDeletion A' ι d) (hN : N.IsEdgeErasure N₂' ι₂ d₂)
    (hι : ∀ y, out (Sum.map id ι₂ y) = ι (out' y)) (hd : out (.inr d₂) = d) :
    ∃ κ, (W'.cutTarget hN).HasDarts A κ out := by
  refine h.exists_hasDarts hW' hinj hr hflip hstep (hd ▸ hr ▸ ⟨_, rfl⟩) hι
    (j := fun x => W'.manifold.cutDart _ (.inl x))
    ((W'.manifold.cutDart _).injective.comp Sum.inl_injective) (fun x => ?_) (fun x hx => ?_)
    (fun x => ?_) (fun x hx => ?_) fun y => ?_
  · exact W'.target.flip_cutDart hN (fun _ _ => W'.vert_eq_of_target) (.inl x)
  · exact W'.manifold.step_oldSide _ _ _ _ hx
  · exact W'.manifold.cutGlue_inl _ x
  · obtain ⟨x | b, rfl⟩ := (W'.manifold.cutDart _).surjective x
    · exact ⟨x, rfl⟩
    · exact absurd (W'.manifold.cutGlue_inr _ b) hx
  · rcases y with y | y
    · rfl
    · exact (congrArg Subtype.val (W'.cutTargetSide_inr hN (ι₂ y))).trans
        (W'.target.cutSide_dartEquiv hN _ (.inl y))

/-- **A new vertex on the second surface.** -/
theorem exists_subdivideTarget (h : A.IsVertexDeletion A' ι d) (hN : N.IsVertexErasure N₂' ι₂ d₂)
    {e : E₂'} (he : ∀ x, N₂'.edge x = e ↔ N.flip (ι₂ x) ∉ Set.range ι₂)
    (hι : ∀ y, A.flip (out (Sum.map id ι₂ y)) = ι (A'.flip (out' y))) :
    ∃ κ, (W'.subdivideTarget hN.isSubdivision he).HasDarts A κ out := by
  obtain ⟨y, rfl⟩ := N₂'.edge_surjective e
  have hy : Sum.map N₁'.flip N.flip (Sum.map id ι₂ (.inr y)) ∉
      Set.range (Sum.map (id : D₁' → D₁') ι₂) := by
    rintro ⟨z | z, hz⟩
    · exact Sum.inl_ne_inr hz
    · exact (he y).1 rfl ⟨z, Sum.inr_injective hz⟩
  obtain ⟨κ, hκ, hκ'⟩ := h.exists_hasDarts hW'.toCellGluing
    (e := (W'.target.edge (N₂'.edge y)).1) fun x => by
      rw [W'.target.edge_apply]
      exact h.edgeOf_side_eq_iff hW' hinj hflip hι hy x
  refine ⟨κ, CellGluing.HasDarts.hasDarts hκ hr hflip hstep (f := Sum.map id ι₂) (fun z => ?_)
    fun z hz => ?_⟩
  · have h₁ : ((W'.subdivideTarget hN.isSubdivision he).side (Sum.map id ι₂ z)).1 =
        W'.manifold.subdivideDarts _ (.inl (W'.side z).1) := by
      rcases z with z | z
      · rfl
      · exact W'.subdivideTarget_target_side hN.isSubdivision he z
    rw [h₁, hκ', ← hW'.glue_out, ← h.glue_flip, A.glue_glue, ← hι, A.flip_flip]
  · rcases z with z | z
    · exact absurd ⟨.inl z, rfl⟩ hz
    · obtain ⟨w, hw⟩ := hN.isSubdivision.flip_mem z fun ⟨w, hw⟩ => hz ⟨.inr w, congrArg Sum.inr hw⟩
      exact ⟨.inr (N₂'.rot.symm w), congrArg Sum.inr
        ((hN.isSubdivision.rot_symm_apply w).trans (congrArg N.rot.symm hw))⟩

end Target

section Source

variable {out : D ⊕ D₂' → X} (hinj : Injective out) (hr : Set.range out = A.outer)
  (hflip : ∀ y, A.flip (out y) = out (Sum.map N.flip N₂'.flip y))
  (hstep : ∀ y, A.step (out (Sum.map (N.mirror.rot⁻¹ * N.mirror.flip) (N₂'.rot⁻¹ * N₂'.flip) y)) =
    out y) {ι₁ : D₁' → D} {d₁ : D}
include hinj hr hflip hstep

/-- **A new edge on the first surface.** -/
theorem exists_cutSource (h : A.IsEdgeDeletion A' ι d) (hN : N.IsEdgeErasure N₁' ι₁ d₁)
    (hι : ∀ y, out (Sum.map ι₁ id y) = ι (out' y)) (hd : out (.inl d₁) = d) :
    ∃ κ, (W'.cutSource hN).HasDarts A κ out := by
  refine h.exists_hasDarts hW' hinj hr hflip hstep (hd ▸ hr ▸ ⟨_, rfl⟩) hι
    (j := fun x => W'.manifold.cutDart _ (.inl x))
    ((W'.manifold.cutDart _).injective.comp Sum.inl_injective) (fun x => ?_) (fun x hx => ?_)
    (fun x => ?_) (fun x hx => ?_) fun y => ?_
  · exact W'.source.flip_cutDart hN.mirror (fun _ _ => W'.vert_eq_of_source) (.inl x)
  · exact W'.manifold.step_oldSide _ _ _ _ hx
  · exact W'.manifold.cutGlue_inl _ x
  · obtain ⟨x | b, rfl⟩ := (W'.manifold.cutDart _).surjective x
    · exact ⟨x, rfl⟩
    · exact absurd (W'.manifold.cutGlue_inr _ b) hx
  · rcases y with y | y
    · exact (congrArg Subtype.val (W'.cutSourceSide_inl hN (ι₁ y))).trans
        (W'.source.cutSide_dartEquiv hN.mirror _ (.inl y))
    · rfl

/-- **A new vertex on the first surface.** -/
theorem exists_subdivideSource (h : A.IsVertexDeletion A' ι d) (hN : N.IsVertexErasure N₁' ι₁ d₁)
    {e : E₁'} (he : ∀ x, N₁'.edge x = e ↔ N.flip (ι₁ x) ∉ Set.range ι₁)
    (hι : ∀ y, A.flip (out (Sum.map ι₁ id y)) = ι (A'.flip (out' y))) :
    ∃ κ, (W'.subdivideSource hN.isSubdivision he).HasDarts A κ out := by
  obtain ⟨y, rfl⟩ := N₁'.edge_surjective e
  have hy : Sum.map N.flip N₂'.flip (Sum.map ι₁ id (.inl y)) ∉
      Set.range (Sum.map ι₁ (id : D₂' → D₂')) := by
    rintro ⟨z | z, hz⟩
    · exact (he y).1 rfl ⟨z, Sum.inl_injective hz⟩
    · exact Sum.inr_ne_inl hz
  obtain ⟨κ, hκ, hκ'⟩ := h.exists_hasDarts hW'.toCellGluing
    (e := (W'.source.edge (N₁'.edge y)).1) fun x => by
      rw [show (W'.source.edge (N₁'.edge y)).1 = _ from congrArg Subtype.val
        (W'.source.edge_apply y)]
      exact h.edgeOf_side_eq_iff hW' hinj hflip hι hy x
  refine ⟨κ, CellGluing.HasDarts.hasDarts hκ hr hflip hstep (f := Sum.map ι₁ id) (fun z => ?_)
    fun z hz => ?_⟩
  · have h₁ : ((W'.subdivideSource hN.isSubdivision he).side (Sum.map ι₁ id z)).1 =
        W'.manifold.subdivideDarts _ (.inl (W'.side z).1) := by
      rcases z with z | z
      · exact W'.subdivideSource_source_side hN.isSubdivision he z
      · rfl
    rw [h₁, hκ', ← hW'.glue_out, ← h.glue_flip, A.glue_glue, ← hι, A.flip_flip]
  · rcases z with z | z
    · obtain ⟨w, hw⟩ := hN.isSubdivision.flip_mem z fun ⟨w, hw⟩ => hz ⟨.inl w, congrArg Sum.inl hw⟩
      exact ⟨.inl (N₁'.rot w), congrArg Sum.inl
        ((hN.isSubdivision.rot_apply w).trans (congrArg N.rot hw))⟩
    · exact absurd ⟨.inr z, rfl⟩ hz

end Source

end CombinatorialCobordism.HasDarts

end TuraevViro
