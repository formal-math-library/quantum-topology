/-
The names of the darts on the ends of a cylinder do not matter.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Ground.Speed
import Canon.Lemmas.TuraevViro.CellMoves.ReductionMoves
import Canon.Lemmas.TuraevViro.CylinderCells.PolytopeDecomposition

/-!
# Other names for the darts on the ends of a cylinder

The moves of Balsam and Kirillov give the darts on the ends of a cylinder other names: a vertex is
drawn on an edge and erased again under the other names.

## Main results

* `TuraevViro.DecomposedCylinder.eqvGen_of_hasDarts`: two cylinders with the same darts whose ends
  are drawn with the same paths are joined by moves.
-/

namespace TuraevViro

open Function Equiv CombinatorialMapB

namespace CombinatorialThreeManifold

variable {M M' : CombinatorialThreeManifold} (ε : (Σ p, M.Dart p) ≃ Σ p, M'.Dart p)
  (hf : ∀ d, ε (M.toCellGluing.flip d) = M'.toCellGluing.flip (ε d))
  (hg : ∀ d, ε (M.glue d) = M'.glue (ε d))
include hf hg

/-- An isomorphism carries edges to edges. -/
theorem edgeOf_apply_eq_of_eq {d d' : Σ p, M.Dart p}
    (h : M.toCellGluing.edgeOf d = M.toCellGluing.edgeOf d') :
    M'.toCellGluing.edgeOf (ε d) = M'.toCellGluing.edgeOf (ε d') :=
  apply_eq_of_edgeOf_eq (φ := fun d => M'.toCellGluing.edgeOf (ε d))
    (fun d => by rw [hf, M'.edgeOf_flip]) (fun d hd => by
      rw [hg, M'.edgeOf_glue]
      rwa [CellGluing.IsInterior, ← hg, ε.injective.ne_iff]) h

/-- Isomorphic manifolds stay isomorphic when corresponding edges are cut in two. -/
theorem exists_subdivide_equiv (hs : ∀ d, ε (M.toCellGluing.step d) = M'.toCellGluing.step (ε d))
    {d₀ : Σ p, M.Dart p} {e : M.toCellGluing.MEdge} {e' : M'.toCellGluing.MEdge}
    (h₀ : M.toCellGluing.edgeOf d₀ = e) (h₀' : M'.toCellGluing.edgeOf (ε d₀) = e') :
    ∃ ε₂ : (Σ p, (M.subdivideGluing e).Dart p) ≃ Σ p, (M'.subdivideGluing e').Dart p,
      (∀ d, ε₂ ((M.subdivideGluing e).flip d) = (M'.subdivideGluing e').flip (ε₂ d)) ∧
      (∀ d, ε₂ ((M.subdivideGluing e).step d) = (M'.subdivideGluing e').step (ε₂ d)) ∧
      (∀ d, ε₂ ((M.subdivideGluing e).glue d) = (M'.subdivideGluing e').glue (ε₂ d)) ∧
      ∀ d, ε₂ (M.subdivideDarts e (.inl d)) = M'.subdivideDarts e' (.inl (ε d)) := by
  have he : ∀ d, M.toCellGluing.edgeOf d = e ↔ M'.toCellGluing.edgeOf (ε d) = e' := fun d => by
    rw [← h₀, ← h₀']
    refine ⟨edgeOf_apply_eq_of_eq ε hf hg, fun h => ?_⟩
    have := edgeOf_apply_eq_of_eq ε.symm
      (fun d => ε.injective (by rw [hf, ε.apply_symm_apply, ε.apply_symm_apply]))
      (fun d => ε.injective (by rw [hg, ε.apply_symm_apply, ε.apply_symm_apply])) h
    rwa [ε.symm_apply_apply, ε.symm_apply_apply] at this
  let a : M.DartAlong e ≃ M'.DartAlong e' := ε.subtypeEquiv he
  let ε₂ := (M.subdivideDarts e).symm.trans ((ε.sumCongr a).trans (M'.subdivideDarts e'))
  have hε : ∀ z, ε₂ (M.subdivideDarts e z) = M'.subdivideDarts e' (ε.sumCongr a z) := fun z => by
    simp [ε₂]
  have haf : ∀ d, a d.flip = (a d).flip := fun d => Subtype.ext (hf d.1)
  have hi : ∀ d, M'.toCellGluing.IsInterior (ε d) ↔ M.toCellGluing.IsInterior d := fun d =>
    not_congr (by rw [← hg, ε.injective.eq_iff])
  refine ⟨ε₂, fun d => ?_, fun d => ?_, fun d => ?_, fun d => hε _⟩
  · obtain ⟨z, rfl⟩ := (M.subdivideDarts e).surjective d
    rw [M.flip_subdivideDarts, hε, hε, M'.flip_subdivideDarts]
    refine congrArg _ ?_
    rcases z with d | d
    · by_cases hd : M.toCellGluing.edgeOf d = e
      · rw [flipAlong_inl_of_eq ⟨d, hd⟩]
        exact (flipAlong_inl_of_eq (a ⟨d, hd⟩)).symm
      · rw [flipAlong_inl_of_ne hd]
        exact (congrArg Sum.inl (hf d)).trans (flipAlong_inl_of_ne (mt (he d).2 hd)).symm
    · rfl
  · obtain ⟨z, rfl⟩ := (M.subdivideDarts e).surjective d
    rw [M.step_subdivideDarts, hε, hε, M'.step_subdivideDarts]
    refine congrArg _ ?_
    rcases z with d | d
    · by_cases hd : M.toCellGluing.edgeOf d = e
      · rw [stepAlong_inl_of_eq ⟨d, hd⟩]
        exact (congrArg Sum.inr (haf _)).trans (stepAlong_inl_of_eq (a ⟨d, hd⟩)).symm
      · rw [stepAlong_inl_of_ne hd]
        exact (congrArg Sum.inl (hs d)).trans (stepAlong_inl_of_ne (mt (he d).2 hd)).symm
    · exact congrArg Sum.inl ((hs _).trans (congrArg (fun d : M'.DartAlong e' =>
        M'.toCellGluing.step d.1) (haf d)))
  · obtain ⟨z, rfl⟩ := (M.subdivideDarts e).surjective d
    rw [M.glue_subdivideDarts, hε, hε, M'.glue_subdivideDarts]
    refine congrArg _ ?_
    rcases z with d | d
    · by_cases hd : M.toCellGluing.IsInterior d
      · by_cases hd' : M.toCellGluing.edgeOf d = e
        · rw [glueAlong_inl_of_eq ⟨d, hd'⟩ hd]
          refine Eq.trans ?_ (glueAlong_inl_of_eq (a ⟨d, hd'⟩) ((hi d).2 hd)).symm
          exact congrArg Sum.inr ((haf _).trans (congrArg DartAlong.flip (Subtype.ext (hg d))))
        · rw [glueAlong_inl_of_ne hd']
          exact (congrArg Sum.inl (hg d)).trans (glueAlong_inl_of_ne (mt (he d).2 hd')).symm
      · rw [glueAlong_inl_of_not hd]
        exact (glueAlong_inl_of_not ((hi d).not.2 hd)).symm
    · have hd' : M'.toCellGluing.IsInterior (a d).flip.1 ↔ M.toCellGluing.IsInterior d.flip.1 := by
        rw [← haf]
        exact hi d.flip.1
      by_cases hd : M.toCellGluing.IsInterior d.flip.1
      · rw [glueAlong_inr hd]
        refine Eq.trans ?_ (glueAlong_inr (hd'.2 hd)).symm
        rw [← haf]
        exact congrArg Sum.inl (hg d.flip.1)
      · rw [glueAlong_inr_of_not hd]
        exact (glueAlong_inr_of_not (hd'.not.2 hd)).symm

end CombinatorialThreeManifold

/-- Two gluings with the same darts are isomorphic. -/
theorem CellGluing.HasDarts.exists_equiv {X : Type*} {A : DartComplex X} {G G' : CellGluing}
    {κ : (Σ p, G.Dart p) → X} {κ' : (Σ p, G'.Dart p) → X} (h : G.HasDarts A κ)
    (h' : G'.HasDarts A κ') : ∃ ε : (Σ p, G.Dart p) ≃ Σ p, G'.Dart p, (∀ d, κ' (ε d) = κ d) ∧
      (∀ d, ε (G.flip d) = G'.flip (ε d)) ∧ (∀ d, ε (G.step d) = G'.step (ε d)) ∧
      ∀ d, ε (G.glue d) = G'.glue (ε d) := by
  let ε : (Σ p, G.Dart p) ≃ Σ p, G'.Dart p := (Equiv.ofInjective κ h.injective).trans
    ((Equiv.setCongr (h.range_eq.trans h'.range_eq.symm)).trans
      (Equiv.ofInjective κ' h'.injective).symm)
  have hε : ∀ d, κ' (ε d) = κ d := fun d => Equiv.apply_ofInjective_symm h'.injective _
  refine ⟨ε, hε, fun d => h'.injective ?_, fun d => h'.injective ?_, fun d => ?_⟩
  · rw [hε, h.flip_apply, h'.flip_apply, hε]
  · rw [hε, h.step_apply, h'.step_apply, hε]
  · have hi : G'.IsInterior (ε d) ↔ G.IsInterior d := by
      rw [h'.isInterior_iff, h.isInterior_iff, hε]
    by_cases hd : G.IsInterior d
    · refine h'.injective ?_
      rw [hε, h.glue_apply d hd, h'.glue_apply _ (hi.2 hd), hε]
    · rw [not_not.1 hd, not_not.1 (hi.not.2 hd)]

variable {D V E F D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D] [Finite D₁] [Finite D₂]
  [Finite D'] {N : CombinatorialMapB D V E F} {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {N' : CombinatorialMapB D' V' E' F'} {ι : D₁ → D}
  {φ : D₂ → D₁} {e₁ : E₁} {e₂ : E₂}

/-- When a vertex is drawn on an edge of a part of the boundary, the manifold stays isomorphic to
one in which the darts of this part have other names. -/
theorem BoundaryPiece.exists_subdivide_equiv {M M' : CombinatorialThreeManifold}
    (P : BoundaryPiece M N₁) (P' : BoundaryPiece M' N₂) {X : Type*} {A : DartComplex X}
    {κ : (Σ p, M.Dart p) → X} {κ' : (Σ p, M'.Dart p) → X} (hM : M.toCellGluing.HasDarts A κ)
    (hM' : M'.toCellGluing.HasDarts A κ') (hP : ∀ x, κ' (P'.side x).1 = κ (P.side (φ x)).1)
    (hφ : Surjective φ) (h₁ : N.IsSubdivision N₁ ι)
    (he₁ : ∀ x, N₁.edge x = e₁ ↔ N.flip (ι x) ∉ Set.range ι)
    (h₂ : N.IsSubdivision N₂ (ι ∘ φ))
    (he₂ : ∀ x, N₂.edge x = e₂ ↔ N.flip ((ι ∘ φ) x) ∉ Set.range (ι ∘ φ)) :
    ∃ ε : (Σ p, (M.subdivide (P.edge e₁).1).Dart p) ≃ Σ p, (M'.subdivide (P'.edge e₂).1).Dart p,
      (∀ d, ε ((M.subdivide (P.edge e₁).1).toCellGluing.flip d) =
        (M'.subdivide (P'.edge e₂).1).toCellGluing.flip (ε d)) ∧
      (∀ d, ε ((M.subdivide (P.edge e₁).1).toCellGluing.step d) =
        (M'.subdivide (P'.edge e₂).1).toCellGluing.step (ε d)) ∧
      (∀ d, ε ((M.subdivide (P.edge e₁).1).glue d) =
        (M'.subdivide (P'.edge e₂).1).glue (ε d)) ∧
      (∀ y, ε ((P.subdivide h₁ he₁).side y).1 = ((P'.subdivide h₂ he₂).side y).1) ∧
      ∀ d d', κ' d' = κ d →
        ε (M.subdivideDarts _ (.inl d)) = M'.subdivideDarts _ (.inl d') := by
  obtain ⟨ε, hκ, hf, hs, hg⟩ := hM.exists_equiv hM'
  have hside : ∀ x, ε (P.side (φ x)).1 = (P'.side x).1 := fun x =>
    hM'.injective ((hκ _).trans (hP x).symm)
  obtain ⟨x, rfl⟩ := N₂.edge_surjective e₂
  have hx : N₁.edge (φ x) = e₁ := by
    rw [he₁, ← hφ.range_comp]
    exact (he₂ x).1 rfl
  obtain ⟨ε₂, hf₂, hs₂, hg₂, hε⟩ := CombinatorialThreeManifold.exists_subdivide_equiv ε hf hg hs
    (hx ▸ (congrArg Subtype.val (P.edge_apply (φ x))).symm)
    ((congrArg _ (hside x)).trans (congrArg Subtype.val (P'.edge_apply x)).symm)
  have key : ∀ x, ε₂ ((P.subdivide h₁ he₁).side (ι (φ x))).1 =
      ((P'.subdivide h₂ he₂).side (ι (φ x))).1 := fun x => by
    rw [P.subdivide_side]
    exact (hε _).trans ((congrArg (fun z => M'.subdivideDarts _ (.inl z)) (hside x)).trans
      (P'.subdivide_side h₂ he₂ x).symm)
  refine ⟨ε₂, hf₂, hs₂, hg₂, fun y => ?_, fun d d' h => ?_⟩
  · by_cases hy : y ∈ Set.range (ι ∘ φ)
    · obtain ⟨x, rfl⟩ := hy
      exact key x
    · obtain ⟨x, hx⟩ := h₂.flip_mem _ (h₂.rot_mem_range.not.2 hy)
      have hxy : (N.rot⁻¹ * N.flip) (ι (φ x)) = y := by
        rw [show ι (φ x) = N.flip (N.rot y) from hx, Perm.mul_apply, N.flip_flip]
        exact N.rot.symm_apply_apply y
      have h₁' := (P.subdivide h₁ he₁).step (ι (φ x))
      have h₂' := (P'.subdivide h₂ he₂).step (ι (φ x))
      rw [hxy] at h₁' h₂'
      rw [h₁', h₂', ← key]
      exact hs₂ _
  · rw [← hM'.injective ((hκ d).trans h.symm)]
    exact hε d

/-- A map without a vertex, with other names. -/
theorem _root_.CombinatorialMapB.IsVertexErasure.comp_isRenaming {d : D}
    (h : N.IsVertexErasure N₁ ι d) (h' : N₁.IsRenaming N₂ φ) : N.IsVertexErasure N₂ (ι ∘ φ) d where
  rot_rot := h.rot_rot
  rot_ne := h.rot_ne
  rot_ne_flip := h.rot_ne_flip
  injective := h.injective.comp h'.bijective.injective
  range_eq := (h'.bijective.surjective.range_comp ι).trans h.range_eq
  rot_apply x := (congrArg ι (h'.rot_apply x)).trans (h.rot_apply _)
  flip_apply x hx hx' := (congrArg ι (h'.flip_apply x)).trans (h.flip_apply _ hx hx')
  flip_apply_flip x hx := (congrArg ι (h'.flip_apply x)).trans (h.flip_apply_flip _ hx)

namespace DecomposedCylinder

open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {b₁ : {b : F₁ → D₁ // ∀ f, N₁.face (b f) = f}} {b₂ : {b : F₂ → D₂ // ∀ f, N₂.face (b f) = f}}
  {b' : {b : F' → D' // ∀ f, N'.face (b f) = f}} {Δ₁ : CellDecomposition σ N₁ b₁}
  {Δ₂ : CellDecomposition σ N₂ b₂} {Δ' : CellDecomposition σ N' b'} {X : Type*} {A : DartComplex X}

/-- Moves lead to every other name for the darts at the height `0`. -/
theorem eqvGen_of_source [Nonempty D₁] {W : CombinatorialCobordism N₁ N'}
    {W' : CombinatorialCobordism N₂ N'} {κ : (Σ p, W.manifold.Dart p) → X} {out : D₁ ⊕ D' → X}
    {κ' : (Σ p, W'.manifold.Dart p) → X} {out' : D₂ ⊕ D' → X} (hW : W.HasDarts A κ out)
    (hW' : W'.HasDarts A κ' out') (hφ : ∀ x, out' x = out (Sum.map φ id x))
    (h : N₁.IsRenaming N₂ φ) (hΔ : Extends Δ₂ Δ₁ φ) :
    Relation.EqvGen Erases (⟨Δ₁, Δ', W⟩ : DecomposedCylinder σ) ⟨Δ₂, Δ', W'⟩ := by
  obtain ⟨x⟩ := ‹Nonempty D₁›
  obtain ⟨V, E, F, N, hN, -⟩ := N₁.exists_isVertexErasure_inl x
  obtain ⟨Δ, hΔ₁⟩ := exists_finer_of_vertexErasure Δ₁ hN
    ⟨surjInv N.face_surjective, surjInv_eq N.face_surjective⟩
  obtain ⟨e₁, he₁⟩ := hN.exists_edge
  have hN₂ := hN.comp_isRenaming h
  obtain ⟨e₂, he₂⟩ := hN₂.exists_edge
  have hside : ∀ x, κ' (W'.side x).1 = κ (W.side (Sum.map φ id x)).1 := fun x => by
    rw [← hW.glue_out, ← hW'.glue_out, hφ]
  obtain ⟨ε, hf, hs, hg, h₁, h₂⟩ := BoundaryPiece.exists_subdivide_equiv W.source W'.source
    hW.toCellGluing hW'.toCellGluing (fun x => hside (.inl x)) h.bijective.surjective
    hN.isSubdivision.mirror he₁ hN₂.isSubdivision.mirror he₂
  have hr : (W.subdivideSource hN.isSubdivision he₁).IsRenaming
      (W'.subdivideSource hN₂.isSubdivision he₂) :=
    ⟨ε, hf, hs, hg, Sum.rec h₁ fun x => h₂ _ _ (hside (.inr x))⟩
  exact (Relation.EqvGen.rel _ _ (.sourceVertex W hN he₁ hΔ₁)).symm.trans _ _ _
    ((Relation.EqvGen.rel _ _ (.rename hr)).trans _ _ _
      (.rel _ _ (.sourceVertex W' hN₂ he₂ (extends_trans hΔ hΔ₁))))

/-- Moves lead to every other name for the darts at the height `1`. -/
theorem eqvGen_of_target [Nonempty D₁] {W : CombinatorialCobordism N' N₁}
    {W' : CombinatorialCobordism N' N₂} {κ : (Σ p, W.manifold.Dart p) → X} {out : D' ⊕ D₁ → X}
    {κ' : (Σ p, W'.manifold.Dart p) → X} {out' : D' ⊕ D₂ → X} (hW : W.HasDarts A κ out)
    (hW' : W'.HasDarts A κ' out') (hφ : ∀ x, out' x = out (Sum.map id φ x))
    (h : N₁.IsRenaming N₂ φ) (hΔ : Extends Δ₂ Δ₁ φ) :
    Relation.EqvGen Erases (⟨Δ', Δ₁, W⟩ : DecomposedCylinder σ) ⟨Δ', Δ₂, W'⟩ := by
  obtain ⟨x⟩ := ‹Nonempty D₁›
  obtain ⟨V, E, F, N, hN, -⟩ := N₁.exists_isVertexErasure_inl x
  obtain ⟨Δ, hΔ₁⟩ := exists_finer_of_vertexErasure Δ₁ hN
    ⟨surjInv N.face_surjective, surjInv_eq N.face_surjective⟩
  obtain ⟨e₁, he₁⟩ := hN.exists_edge
  have hN₂ := hN.comp_isRenaming h
  obtain ⟨e₂, he₂⟩ := hN₂.exists_edge
  have hside : ∀ x, κ' (W'.side x).1 = κ (W.side (Sum.map id φ x)).1 := fun x => by
    rw [← hW.glue_out, ← hW'.glue_out, hφ]
  obtain ⟨ε, hf, hs, hg, h₁, h₂⟩ := BoundaryPiece.exists_subdivide_equiv W.target W'.target
    hW.toCellGluing hW'.toCellGluing (fun x => hside (.inr x)) h.bijective.surjective
    hN.isSubdivision he₁ hN₂.isSubdivision he₂
  have hr : (W.subdivideTarget hN.isSubdivision he₁).IsRenaming
      (W'.subdivideTarget hN₂.isSubdivision he₂) :=
    ⟨ε, hf, hs, hg, Sum.rec (fun x => h₂ _ _ (hside (.inl x))) h₁⟩
  exact (Relation.EqvGen.rel _ _ (.targetVertex W hN he₁ hΔ₁)).symm.trans _ _ _
    ((Relation.EqvGen.rel _ _ (.rename hr)).trans _ _ _
      (.rel _ _ (.targetVertex W' hN₂ he₂ (extends_trans hΔ hΔ₁))))

/-- **Two cylinders with the same darts whose ends are drawn with the same paths** are joined by
moves: the names of the darts of the ends and the speed of the paths do not matter. -/
theorem eqvGen_of_hasDarts {X Y : DecomposedCylinder σ} [Nonempty X.D] [Nonempty X.D'] {Z : Type}
    [Finite Z] {A : DartComplex Z} {κ : (Σ p, X.cobordism.manifold.Dart p) → Z}
    {out : X.D ⊕ X.D' → Z} {κ' : (Σ p, Y.cobordism.manifold.Dart p) → Z} {out' : Y.D ⊕ Y.D' → Z}
    (hX : X.cobordism.HasDarts A κ out) (hY : Y.cobordism.HasDarts A κ' out') {φ : Y.D → X.D}
    {φ' : Y.D' → X.D'} (hφ : ∀ x, out' x = out (Sum.map φ φ' x)) (h : Extends Y.source X.source φ)
    (h' : Extends Y.target X.target φ') : Relation.EqvGen Erases X Y := by
  have hb : Bijective (Sum.map φ φ') := by
    refine ⟨fun x y hxy => hY.out_injective (by rw [hφ, hφ, hxy]), fun y => ?_⟩
    obtain ⟨x, hx⟩ : out y ∈ Set.range out' := hY.range_out ▸ hX.range_out ▸ ⟨y, rfl⟩
    exact ⟨x, hX.out_injective ((hφ x).symm.trans hx)⟩
  have hflip : ∀ y, Sum.map φ φ' (Sum.map Y.M.flip Y.M'.flip y) =
      Sum.map X.M.flip X.M'.flip (Sum.map φ φ' y) := fun y => hX.out_injective (by
    rw [← hφ, ← hY.flip_out, hφ, hX.flip_out])
  have hstep : ∀ y, Sum.map φ φ'
      (Sum.map (Y.M.mirror.rot⁻¹ * Y.M.mirror.flip) (Y.M'.rot⁻¹ * Y.M'.flip) y) =
        Sum.map (X.M.mirror.rot⁻¹ * X.M.mirror.flip) (X.M'.rot⁻¹ * X.M'.flip) (Sum.map φ φ' y) :=
    fun y => hX.out_injective (A.step.injective (by rw [← hφ, hY.step_out, hX.step_out, hφ]))
  have hM : X.M.IsRenaming Y.M φ := by
    have hf : ∀ x, φ (Y.M.flip x) = X.M.flip (φ x) := fun x => Sum.inl_injective (hflip (.inl x))
    refine ⟨(Sum.map_bijective.1 hb).1, hf, fun x => ?_⟩
    have hx : φ (Y.M.rot (Y.M.flip (Y.M.flip x))) = X.M.rot (X.M.flip (φ (Y.M.flip x))) :=
      Sum.inl_injective (hstep (.inl (Y.M.flip x)))
    rwa [Y.M.flip_flip, hf, X.M.flip_flip] at hx
  have hM' : X.M'.IsRenaming Y.M' φ' := by
    have hf : ∀ x, φ' (Y.M'.flip x) = X.M'.flip (φ' x) := fun x =>
      Sum.inr_injective (hflip (.inr x))
    refine ⟨(Sum.map_bijective.1 hb).2, hf, fun x => ?_⟩
    have hx : φ' (Y.M'.rot⁻¹ (Y.M'.flip (Y.M'.flip (Y.M'.rot x)))) =
        X.M'.rot⁻¹ (X.M'.flip (φ' (Y.M'.flip (Y.M'.rot x)))) :=
      Sum.inr_injective (hstep (.inr (Y.M'.flip (Y.M'.rot x))))
    rw [Y.M'.flip_flip, hf, X.M'.flip_flip, Perm.eq_inv_iff_eq] at hx
    exact hx.symm.trans (congrArg _ (congrArg φ' (Y.M'.rot.symm_apply_apply x)))
  obtain ⟨W, κ₂, hW⟩ := hX.isManifold.exists_hasDarts (N₁ := Y.M) (N₂ := X.M')
    (out := out ∘ Sum.map φ id) (hX.out_injective.comp (hM.bijective.injective.sumMap injective_id))
    ((Surjective.range_comp (hM.bijective.surjective.sumMap surjective_id) _).trans hX.range_out)
    (fun y => by
      rw [comp_apply, hX.flip_out]
      rcases y with y | y
      exacts [congrArg (fun y => out (.inl y)) (hM.flip_apply y).symm, rfl]) fun y => by
      rw [comp_apply, comp_apply, ← hX.step_out (Sum.map φ id y)]
      rcases y with y | y
      exacts [congrArg (fun y => A.step (out y)) (hstep (.inl y)), rfl]
  refine (eqvGen_of_source hX hW (fun _ => rfl) hM h).trans _ _ _
    (eqvGen_of_target hW hY (fun x => (hφ x).trans ?_) hM' h')
  cases x <;> rfl

end DecomposedCylinder

end TuraevViro
