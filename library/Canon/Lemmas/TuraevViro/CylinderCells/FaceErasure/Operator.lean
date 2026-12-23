/-
The operator of a combinatorial cobordism after a 2-cell is removed.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.ChoiceFree
import Canon.Lemmas.TuraevViro.CylinderCells.ExtendChoices
import Canon.Lemmas.TuraevViro.CylinderCells.FaceErasure.Value
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorCongr
import Canon.Lemmas.TuraevViro.CylinderCells.VertexCount

/-!
# The operator after the removal of a 2-cell

The removal of a regular 2-cell between two 3-cells does not change the operator of a combinatorial
cobordism: this is the move M3 of Balsam and Kirillov.

## Main results

* `TuraevViro.CombinatorialCobordism.isOperator_iff_of_isFaceErasure`: the operators agree.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet

namespace CombinatorialThreeManifold.IsFaceErasure

variable {M M' : CombinatorialThreeManifold} {ι : (Σ p, M'.Dart p) → Σ p, M.Dart p}
  {d : Σ p, M.Dart p} (h : M.IsFaceErasure M' ι d)
include h

/-- An orientation of the edges is kept. -/
theorem exists_edgeOrientation (o : M.EdgeOrientation) :
    ∃ o' : M'.EdgeOrientation, ∀ x, o'.1 x = o.1 (ι x) := by
  refine ⟨⟨fun x => o.1 (ι x), fun x => ?_, fun x hx => ?_⟩, fun x => rfl⟩
  · by_cases hx : M.toCellGluing.flip (ι x) ∈ Set.range ι
    · exact (congrArg o.1 (h.flip_apply x hx)).trans (o.2.1 _)
    · refine (congrArg o.1 (h.flip_apply_of_notMem x hx)).trans ?_
      rw [o.2.1, o.2.2 _ (h.isInterior_of_notMem hx), o.2.1, Bool.not_not]
  · exact (congrArg o.1 (h.glue_apply x)).trans (o.2.2 _ (h.isInterior_apply_iff.2 hx))

/-- First sides of the 2-cells are kept. -/
theorem exists_firstSides (b : M.FirstSides) : ∃ b' : M'.FirstSides, ∀ x,
    ι (M'.firstSide b' (M'.toCellGluing.faceOf x)) =
      M.firstSide b (M.toCellGluing.faceOf (ι x)) := by
  obtain ⟨b₀⟩ := M'.nonempty_firstSides
  let c (i : Σ p, M'.Face p) : Σ p, M'.Dart p :=
    h.retract (M.firstSide b (M.toCellGluing.faceOf (ι (M'.firstSide b₀ i))))
  have hc (i : Σ p, M'.Face p) :
      ι (c i) = M.firstSide b (M.toCellGluing.faceOf (ι (M'.firstSide b₀ i))) := by
    refine h.apply_retract_of_mem ((h.mem_range_iff _).2 ?_)
    rw [M.faceOf_firstSide]
    exact (h.mem_range_iff _).1 ⟨_, rfl⟩
  have hc' (x : Σ p, M'.Dart p) :
      ι (c (M'.toCellGluing.faceOf x)) = M.firstSide b (M.toCellGluing.faceOf (ι x)) := by
    rw [hc, h.faceOf_apply_eq_iff.2 (M'.faceOf_firstSide b₀ _)]
  have hg (i : Σ p, M'.Face p) (hi : M'.toCellGluing.IsInterior (c i)) :
      c (M'.toCellGluing.faceOf (M'.glue (c i))) = M'.glue (M'.toCellGluing.step.symm (c i)) := by
    have hs : M.toCellGluing.step.symm (ι (c i)) = ι (M'.toCellGluing.step.symm (c i)) := by
      rw [Equiv.symm_apply_eq, ← h.step_apply, Equiv.apply_symm_apply]
    have hi' := h.isInterior_apply_iff.2 hi
    refine h.injective ?_
    rw [hc', h.glue_apply, h.glue_apply, ← hs]
    rw [hc] at hi' ⊢
    exact M.firstSide_faceOf_glue b hi'
  obtain ⟨b', hb'⟩ := M'.exists_firstSides c (fun i => by
    rw [← M'.faceOf_firstSide b₀ i, ← h.faceOf_apply_eq_iff, hc', M.faceOf_firstSide]) hg
  exact ⟨b', fun x => by rw [hb', hc']⟩

/-- The vertex number is kept. -/
theorem twiceVertexNumber_eq : M.twiceVertexNumber = M'.twiceVertexNumber := by
  classical
  have h₁ := M.two_mul_twiceVertexNumber_add
  have h₂ := M'.two_mul_twiceVertexNumber_add
  obtain ⟨ε, -⟩ := h.exists_edgeEquiv
  have hfree : Nat.card M'.FreeDart = Nat.card M.FreeDart := by
    refine Nat.card_congr (.ofBijective
      (fun x => ⟨ι x.1, mt h.isInterior_apply_iff.1 x.2⟩) ⟨fun x y e => ?_, fun x => ?_⟩)
    · exact Subtype.ext (h.injective (congrArg Subtype.val e))
    · obtain ⟨y, hy⟩ := not_not.1 (mt h.isInterior_of_notMem x.2)
      exact ⟨⟨y, mt h.isInterior_apply_iff.2 (hy ▸ x.2)⟩, Subtype.ext hy⟩
  have hcell : Nat.card M.Cell = Nat.card M'.Cell + 1 := by
    refine (Nat.card_congr (.ofBijective (β := Option M'.Cell)
      (fun p => if p = (M.glue d).1 then none else some (h.cell p)) ⟨fun p q e => ?_, ?_⟩)).trans
      Finite.card_option
    · dsimp only at e
      split_ifs at e with hp hq hq
      · exact hp.trans hq.symm
      · rcases h.cell_eq_iff.1 (Option.some_inj.1 e) with e | ⟨-, e⟩ | ⟨e, -⟩
        exacts [e, absurd e hq, absurd e hp]
    · rintro (_ | r)
      · exact ⟨(M.glue d).1, if_pos rfl⟩
      · obtain ⟨p, rfl⟩ := h.surjective_cell r
        by_cases hp : p = (M.glue d).1
        · exact ⟨d.1, (if_neg h.fst_glue_ne.symm).trans (by rw [hp, h.cell_glue])⟩
        · exact ⟨p, if_neg hp⟩
  have hface : Nat.card (Σ p, M.Face p) = Nat.card (Σ p, M'.Face p) + 2 := by
    obtain ⟨σ, hσ, -, hrange⟩ := h.exists_face
    rw [← Set.ncard_add_ncard_compl (Set.range σ), Set.ncard_range_of_injective hσ,
      ← Set.ncard_pair (M.faceOf_glue_ne d h.isInterior).symm]
    congr 2
    ext i
    rw [Set.mem_compl_iff, hrange, not_and_or, not_not, not_not]
    rfl
  have := Nat.card_congr ε
  omega

end CombinatorialThreeManifold.IsFaceErasure

section BoundaryPiece

variable {M M' : CombinatorialThreeManifold} {ι : (Σ p, M'.Dart p) → Σ p, M.Dart p}
  {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F} {P : BoundaryPiece M N}
  {P' : BoundaryPiece M' N} (hι : ∀ x, ι (P'.side x).1 = (P.side x).1)
include hι

/-- First sides that are kept are the same on a part of the boundary. -/
theorem BoundaryPiece.base_congr {b : M.FirstSides} {b' : M'.FirstSides}
    (hb : ∀ x, ¬ M'.toCellGluing.IsInterior x → ι (M'.firstSide b' (M'.toCellGluing.faceOf x)) =
      M.firstSide b (M.toCellGluing.faceOf (ι x))) : P'.base b' = P.base b := by
  refine Subtype.ext (funext fun f => P.injective (Subtype.ext ?_))
  obtain ⟨x, rfl⟩ := N.face_surjective f
  refine (hι _).symm.trans (Eq.trans ?_ (P.exists_base b _).choose_spec.2.symm)
  rw [P.face_apply, ← hι, ← hb _ (P'.side x).2, ← P'.face_apply]
  exact congrArg ι (P'.exists_base b' _).choose_spec.2

/-- Edges that are kept are the same on a part of the boundary. -/
theorem BoundaryPiece.edge_congr {ε : M'.toCellGluing.MEdge → M.toCellGluing.MEdge}
    (hε : ∀ x, ε (M'.toCellGluing.edgeOf x) = M.toCellGluing.edgeOf (ι x)) (e : E) :
    ε (P'.edge e).1 = (P.edge e).1 := by
  obtain ⟨x, rfl⟩ := N.edge_surjective e
  rw [P'.edge_apply, P.edge_apply]
  exact (hε _).trans (congrArg _ (hι x))

/-- The free 2-cells of a part of the boundary are kept. -/
theorem CombinatorialThreeManifold.IsFaceErasure.face_eq {d : Σ p, M.Dart p}
    (h : M.IsFaceErasure M' ι d) {f : F} {t : M.BoundaryFace} {x : Σ p, M'.Dart p}
    (ht : M.toCellGluing.faceOf (ι x) = t.1) (ht' : M'.toCellGluing.faceOf x = (P'.face f).1) :
    P.face f = t := by
  obtain ⟨y, rfl⟩ := N.face_surjective f
  refine Subtype.ext ((P.face_apply y).trans (Eq.trans ?_ ht))
  exact (congrArg _ (hι y)).symm.trans
    (h.faceOf_apply_eq_iff.2 ((P'.face_apply y).symm.trans ht'.symm))

end BoundaryPiece

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W W' : CombinatorialCobordism N₁ N₂} {ι : (Σ p, W'.manifold.Dart p) → Σ p, W.manifold.Dart p}
  (hι : ∀ x, ι (W'.side x).1 = (W.side x).1) {o₁ : Orientation N₁}
  {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
include hι

/-- Choices that are kept are the same on the surfaces. -/
theorem Restricts.congr {o : W.manifold.EdgeOrientation} {b : W.manifold.FirstSides}
    {o' : W'.manifold.EdgeOrientation} {b' : W'.manifold.FirstSides}
    (h : W.Restricts o b o₁ b₁ o₂ b₂) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hb : ∀ x, ¬ W'.manifold.toCellGluing.IsInterior x →
      ι (W'.manifold.firstSide b' (W'.manifold.toCellGluing.faceOf x)) =
        W.manifold.firstSide b (W.manifold.toCellGluing.faceOf (ι x))) :
    W'.Restricts o' b' o₁ b₁ o₂ b₂ := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  have ho' (x) : o'.1 (W'.side x).1 = o.1 (W.side x).1 := by rw [ho, hι]
  refine ⟨Subtype.ext (funext fun x => ho' (.inl x)), Subtype.ext (funext fun f => ?_),
    Subtype.ext (funext fun x => ho' (.inr x)), ?_⟩
  · exact congrArg (fun s => N₁.rot⁻¹ (s.1 f))
      (BoundaryPiece.base_congr (P := W.source) (P' := W'.source) (fun x => hι (.inl x)) hb)
  · exact BoundaryPiece.base_congr (P := W.target) (P' := W'.target) (fun x => hι (.inr x)) hb

variable {d : Σ p, W.manifold.Dart p} (h : W.manifold.IsFaceErasure W'.manifold ι d) {k : Type w}
  [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i}}
  {Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out}}
  {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}
include h

/-- The operator of a cobordism is an operator of the cobordism without a 2-cell. -/
theorem IsOperator.of_isFaceErasure (hf : W.IsOperator k r Dg f) : W'.IsOperator k r Dg f := by
  obtain ⟨o, b, h₁, rfl⟩ := hf
  obtain ⟨o', ho⟩ := h.exists_edgeOrientation o
  obtain ⟨b', hb⟩ := h.exists_firstSides b
  obtain ⟨ε, hε⟩ := h.exists_edgeEquiv
  have h₂ := h₁.congr hι ho fun x _ => hb x
  refine ⟨o', b', h₂, operatorOf_congr_of_injective k h₁ r Dg h₂ h.twiceVertexNumber_eq ε.injective
    (BoundaryPiece.edge_congr (P := W.source) (P' := W'.source) (fun x => hι (.inl x)) hε)
    (BoundaryPiece.edge_congr (P := W.target) (P' := W'.target) (fun x => hι (.inr x)) hε)
    fun l' ψ' ψ h₃ h₄ => ?_⟩
  have : IsEmpty {e // e ∉ Set.range ε} := ⟨fun e => e.2 (ε.surjective _)⟩
  rw [finsum_eq_single _ ⟨l' ∘ ε.symm, (Equiv.eq_comp_symm ε _ _).1 rfl⟩ fun l hl => absurd
    (Subtype.ext ((Equiv.eq_comp_symm ε _ _).2 l.2)) hl, finprod_of_isEmpty, one_mul]
  refine h.dualDistrib_labelledInvariant k ho hb (fun x => ?_) fun t t' x ht ht' => ?_
  · rw [← hε]
    exact congrArg (fun i => (l' i).out) (ε.symm_apply_apply _).symm
  · obtain ⟨f | f, rfl⟩ := W'.bijective_face.2 t'
    · obtain rfl := h.face_eq (P := W.source) (P' := W'.source) (fun x => hι (.inl x)) ht ht'
      exact h₃ _ f
    · obtain rfl := h.face_eq (P := W.target) (P' := W'.target) (fun x => hι (.inr x)) ht ht'
      exact h₄ _ f

/-- **The removal of a 2-cell does not change the operator of a cobordism.** -/
theorem isOperator_iff_of_isFaceErasure : W.IsOperator k r Dg f ↔ W'.IsOperator k r Dg f := by
  refine ⟨fun hf => hf.of_isFaceErasure hι h, fun hf => ?_⟩
  obtain ⟨g, hg⟩ := W.exists_isOperator k r Dg o₁ b₁ o₂ b₂
  rwa [hf.unique (hg.of_isFaceErasure hι h)]

end CombinatorialCobordism

end TuraevViro
