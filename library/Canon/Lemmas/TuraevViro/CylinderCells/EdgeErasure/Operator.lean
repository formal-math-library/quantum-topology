/-
The operator of a combinatorial cobordism after an edge is removed.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.EdgeErasure.Value
import Canon.Lemmas.TuraevViro.CylinderCells.FaceErasure.Operator

/-!
# The operator after the removal of an edge

The removal of an edge at which two 2-cells meet does not change the operator of a combinatorial
cobordism: this is the move M2 of Balsam and Kirillov.

## Main results

* `TuraevViro.CombinatorialCobordism.isOperator_iff_of_isEdgeErasure`: the operators agree.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet

namespace CombinatorialThreeManifold.IsEdgeErasure

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} {d : Σ p, M.Dart p} (h : M.IsEdgeErasure M' σ ι d)
include h

/-- An orientation of the edges is kept. -/
theorem exists_edgeOrientation (o : M.EdgeOrientation) :
    ∃ o' : M'.EdgeOrientation, ∀ x, o'.1 x = o.1 (Sigma.map σ ι x) :=
  ⟨⟨fun x => o.1 (Sigma.map σ ι x), fun x => (congrArg o.1 (h.flip_apply x)).trans (o.2.1 _),
    fun x hx => (congrArg o.1 (h.glue_apply x)).trans (o.2.2 _ (h.isInterior_apply_iff.2 hx))⟩,
    fun _ => rfl⟩

/-- First sides can be chosen that make the removed edge a joint. -/
theorem exists_isJoint : ∃ b : M.FirstSides, M.IsJoint b d := by
  have h₀ := (h.notMem_range_iff d).2 (.inl rfl)
  have hf := mt h.flip_mem_range_iff.1 h₀
  obtain ⟨b₀⟩ := M.nonempty_firstSides
  obtain ⟨b₁, h₁, -⟩ := M.exists_firstSide_eq b₀ ((M.isInterior_step d).2 h.isInterior)
  obtain ⟨b₂, h₂, h₂'⟩ := M.exists_firstSide_eq b₁ h.isInterior_flip
  rw [M.faceOf_step] at h₁
  refine ⟨b₂, (h₂' _ (fun e => ?_) fun e => ?_).trans h₁, h₂⟩
  · exact (M.sphere d.1).flip_ne d.2 (sigma_mk_injective (h.faceOf_injOn h₀ hf e).symm)
  · exact h.flip.glue_ne ((h.faceOf_injOn h₀ (mt h.glue_mem_range_iff.1 hf) e).symm.trans
      (M.flip_flip' d).symm)

/-- The removed edge is not on the boundary. -/
theorem not_isBoundaryEdge : ¬ M.toCellGluing.IsBoundaryEdge (M.toCellGluing.edgeOf d) := by
  rintro ⟨x, hx, e⟩
  obtain ⟨ε, -, hε, hr⟩ := h.exists_edgeMap
  obtain ⟨y, rfl⟩ := not_not.1 (mt h.isInterior_of_notMem hx)
  exact (hr _).2 rfl ⟨_, (hε y).trans e⟩

/-- The vertex number is kept. -/
theorem twiceVertexNumber_eq : M.twiceVertexNumber = M'.twiceVertexNumber := by
  have h₁ := M.two_mul_twiceVertexNumber_add
  have h₂ := M'.two_mul_twiceVertexNumber_add
  have hfree : Nat.card M'.FreeDart = Nat.card M.FreeDart := by
    refine Nat.card_congr (.ofBijective (fun x => ⟨Sigma.map σ ι x.1,
      mt h.isInterior_apply_iff.1 x.2⟩) ⟨fun x y e => ?_, fun x => ?_⟩)
    · exact Subtype.ext (h.injective (congrArg Subtype.val e))
    · obtain ⟨y, hy⟩ := not_not.1 (mt h.isInterior_of_notMem x.2)
      exact ⟨⟨y, mt h.isInterior_apply_iff.2 (hy ▸ x.2)⟩, Subtype.ext hy⟩
  have hedge : Nat.card M.toCellGluing.MEdge = Nat.card M'.toCellGluing.MEdge + 1 := by
    obtain ⟨ε, hε, -, hr⟩ := h.exists_edgeMap
    rw [← Set.ncard_add_ncard_compl (Set.range ε), Set.ncard_range_of_injective hε,
      ← Set.ncard_singleton (M.toCellGluing.edgeOf d)]
    congr 2
    exact Set.ext hr
  have hface : Nat.card (Σ p, M.Face p) = Nat.card (Σ p, M'.Face p) + 2 := by
    obtain ⟨b, hd⟩ := h.exists_isJoint
    obtain ⟨b', π, hπ⟩ := h.exists_firstSides hd
    have h₀ := (h.notMem_range_iff d).2 (.inl rfl)
    have hne : M.toCellGluing.faceOf (M.toCellGluing.flip d) ≠ M.toCellGluing.faceOf (M.glue d) :=
      fun e => h.glue_ne (h.faceOf_injOn (mt h.flip_mem_range_iff.1 h₀)
        (mt h.glue_mem_range_iff.1 h₀) e).symm
    rw [← Set.ncard_add_ncard_compl (Set.range π), Set.ncard_range_of_injective
      (h.injective_face hπ), ← Set.ncard_pair hne]
    congr 2
    exact Set.ext (h.notMem_range_face_iff hd hπ)
  have := Nat.card_congr σ
  omega

/-- The free 2-cells are kept. -/
theorem face_faceOf {b : M.FirstSides} {b' : M'.FirstSides}
    {π : (Σ p, M'.Face p) → Σ p, M.Face p}
    (hπ : ∀ i, M.firstSide b (π i) = Sigma.map σ ι (M'.firstSide b' i)) {x : Σ p, M'.Dart p}
    (hx : ¬ M'.toCellGluing.IsInterior x) :
    π (M'.toCellGluing.faceOf x) = M.toCellGluing.faceOf (Sigma.map σ ι x) := by
  have e := M'.faceOf_firstSide b' (M'.toCellGluing.faceOf x)
  rw [h.faceOf_eq_iff, faceOf_apply_firstSide hπ] at e
  refine e.resolve_right ?_
  rintro ⟨z, hz, -, e⟩
  exact hx (h.isInterior_apply_iff.1 ((M.isInterior_congr e).1
    (h.isInterior_of_notMem (mt h.flip_mem_range_iff.1 hz))))

/-- The free 2-cells of a part of the boundary are kept. -/
theorem face_eq {D V E F : Type} [Finite D] {N : CombinatorialMapB D V E F} {P : BoundaryPiece M N}
    {P' : BoundaryPiece M' N} (hι : ∀ x, Sigma.map σ ι (P'.side x).1 = (P.side x).1)
    {b : M.FirstSides} {b' : M'.FirstSides} {π : (Σ p, M'.Face p) → Σ p, M.Face p}
    (hπ : ∀ i, M.firstSide b (π i) = Sigma.map σ ι (M'.firstSide b' i)) (f : F) :
    π (P'.face f).1 = (P.face f).1 := by
  obtain ⟨y, rfl⟩ := N.face_surjective f
  rw [P'.face_apply, P.face_apply]
  exact (h.face_faceOf hπ (P'.side y).2).trans (congrArg _ (hι y))

end CombinatorialThreeManifold.IsEdgeErasure

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {W W' : CombinatorialCobordism N₁ N₂} {σ : W'.manifold.Cell ≃ W.manifold.Cell}
  {ι : ∀ p, W'.manifold.Dart p → W.manifold.Dart (σ p)}
  (hι : ∀ x, Sigma.map σ ι (W'.side x).1 = (W.side x).1) {d : Σ p, W.manifold.Dart p}
  (h : W.manifold.IsEdgeErasure W'.manifold σ ι d) {k : Type w}
  [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  (o₁ : Orientation N₁) (b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}) (o₂ : Orientation N₂)
  (b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f})
include hι h

/-- One operator belongs to the cobordism with the edge and to the one without it. -/
theorem exists_isOperator_of_isEdgeErasure {o : W.manifold.EdgeOrientation} (hod : o.1 d = true) :
    ∃ f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂,
      W.IsOperator k r Dg f ∧ W'.IsOperator k r Dg f := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  obtain ⟨b, hd⟩ := h.exists_isJoint
  obtain ⟨o, b, h₁, ho₀, hb₀⟩ := W.exists_restricts o b o₁ b₁ o₂ b₂
  replace hod := (ho₀ d h.not_isBoundaryEdge).trans hod
  replace hd : W.manifold.IsJoint b d :=
    ⟨(hb₀ d h.isInterior).trans hd.1, (hb₀ _ h.isInterior_flip).trans hd.2⟩
  obtain ⟨o', ho⟩ := h.exists_edgeOrientation o
  obtain ⟨b', π, hπ⟩ := h.exists_firstSides hd
  obtain ⟨ε, hε, hε', hr⟩ := h.exists_edgeMap
  have h₂ := h₁.congr hι ho fun x hx => by rw [← h.face_faceOf hπ hx, hπ]
  refine ⟨operatorOf h₁ k r Dg, ⟨o, b, h₁, rfl⟩, o', b', h₂,
    operatorOf_congr_of_injective k h₁ r Dg h₂ h.twiceVertexNumber_eq hε
      (BoundaryPiece.edge_congr (P := W.source) (P' := W'.source) (fun x => hι (.inl x)) hε')
      (BoundaryPiece.edge_congr (P := W.target) (P' := W'.target) (fun x => hι (.inr x)) hε')
      fun l' ψ' ψ h₃ h₄ => ?_⟩
  let Φ : {l : W.manifold.toCellGluing.MEdge → SimpleClass C // l ∘ ε = l'} ≃ SimpleClass C :=
    Equiv.ofBijective (fun l => l.1 (W.manifold.toCellGluing.edgeOf d))
      ⟨fun l m e => ?_, fun s => ?_⟩
  · rw [← finsum_comp_equiv Φ.symm, finsum_eq_sum_of_fintype]
    have hΦ (s) : (Φ.symm s).1 (W.manifold.toCellGluing.edgeOf d) = s := Φ.apply_symm_apply s
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
      (h.sum_dualDistrib_labelledInvariant ho hπ k hd hod (X := fun s e => ((Φ.symm s).1 e).out)
        (ψ := fun s => ψ (Φ.symm s)) (fun s => ?_) (fun s x => ?_) fun s t t' ht => ?_)
    · refine congrArg (· * _) ((finprod_eq_single _ ⟨_, (hr _).2 rfl⟩ fun e he =>
        absurd (Subtype.ext ((hr _).1 e.2)) he).trans ?_)
      exact congrArg (fun s : SimpleClass C => PivotalCategoryB.scalarDim k s.out) (hΦ s)
    · exact congrArg (fun s : SimpleClass C => s.out) (hΦ s)
    · rw [← hε']
      exact congrArg (fun l : W'.manifold.toCellGluing.MEdge → SimpleClass C =>
        (l (W'.manifold.toCellGluing.edgeOf x)).out) (Φ.symm s).2.symm
    · obtain ⟨f | f, rfl⟩ := W'.bijective_face.2 t'
      · obtain rfl : W.source.face f = t := Subtype.ext
          ((h.face_eq (P := W.source) (P' := W'.source) (fun x => hι (.inl x)) hπ f).symm.trans ht)
        exact (h₃ _ f).symm
      · obtain rfl : W.target.face f = t := Subtype.ext
          ((h.face_eq (P := W.target) (P' := W'.target) (fun x => hι (.inr x)) hπ f).symm.trans ht)
        exact (h₄ _ f).symm
  · refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ Set.range ε
    · obtain ⟨x, rfl⟩ := hx
      exact congrFun (l.2.trans m.2.symm) x
    · rw [(hr x).1 hx]
      exact e
  · exact ⟨⟨Function.extend ε l' fun _ => s, Function.extend_comp hε _ _⟩,
      Function.extend_apply' l' (fun _ => s) _ ((hr _).2 rfl)⟩

variable {r Dg o₁ b₁ o₂ b₂}

/-- **The removal of an edge does not change the operator of a cobordism.** -/
theorem isOperator_iff_of_isEdgeErasure
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂} :
    W.IsOperator k r Dg f ↔ W'.IsOperator k r Dg f := by
  obtain ⟨g, hg, hg'⟩ : ∃ g : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂,
      W.IsOperator k r Dg g ∧ W'.IsOperator k r Dg g := by
    obtain ⟨o⟩ := W.manifold.nonempty_edgeOrientation
    cases ho : o.1 d
    · exact exists_isOperator_of_isEdgeErasure hι h.flip r Dg o₁ b₁ o₂ b₂
        ((o.2.1 d).trans (congrArg _ ho))
    · exact exists_isOperator_of_isEdgeErasure hι h r Dg o₁ b₁ o₂ b₂ ho
  exact ⟨fun hf => hf.unique hg ▸ hg', fun hf => hf.unique hg' ▸ hg⟩

end CombinatorialCobordism

end TuraevViro
