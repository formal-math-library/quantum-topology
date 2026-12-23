/-
Labelled combinatorial cobordisms with a new vertex on one of their surfaces.
-/
import Canon.Lemmas.StringNet.VertexBundle
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.CutEdge
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.EndSides

/-!
# Labelled cobordisms with a new vertex on a surface

When a vertex of valency two is drawn on one of the two surfaces of a labelled combinatorial
cobordism, the edge below it is cut in two. The linear map of the new cobordism is that of the old
one, in which the edge is labelled by the tensor product of the labels of its halves, followed by
the map that makes two legs of the leg across this edge, or after the map that makes one leg of the
two.

## Main results

* `TuraevViro.CombinatorialCobordism.dualDistrib_labelHom_cut`: the matrix entries.
* `TuraevViro.CombinatorialCobordism.labelHom_eq_addVertexTensor_comp`: a new vertex on the second
  surface.
* `TuraevViro.CombinatorialCobordism.labelHom_eq_comp_eraseVertexTensor`: a new vertex on the first
  surface.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace StringNet

open Bundle

/-- Along the edges at the erased vertex the edges of the map without it are cut. -/
theorem isCutSide_eq_isMerged {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
    {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
    (h : M.IsVertexErasure M' ι d) (x : D') : isCutSide M ι x = isMerged M ι d x := by
  have key : ∀ y, M.flip (ι x) = y ↔ ι x = M.flip y := fun y =>
    ⟨fun h => by rw [← h, M.flip_flip], fun h => by rw [h, M.flip_flip]⟩
  rw [Bool.eq_iff_iff, isCutSide_eq_true_iff, isMerged_eq_true_iff, h.range_eq, Set.mem_compl_iff,
    not_not, Set.mem_insert_iff, Set.mem_singleton_iff, key, key]

/-- Along an edge that is not cut the bundle is one strand. -/
theorem Bundle.exists_eq_single {C : Type*} {D V E F : Type} [Finite D]
    {M : CombinatorialMapB D V E F} {β : Bundle C} {x : D} {g : D → Bool × C}
    (h : β.strands = (sides M (isCutSide M id x) (id x)).map g) :
    ∃ b A, β = single b A := by
  rw [(isCutSide_eq_false_iff (M := M) (ι := id) x).2 ⟨M.flip x, rfl⟩] at h
  exact ⟨_, _, eq_single h⟩

/-- A vertex colour and the same colour seen on the same face, merged by an equality. -/
theorem eq_comp_merge_of_single {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {F : Type*} {W : F → C} (u : ∀ f, 𝟙_ C ⟶ W f) {L : List (Bundle C)}
    (hL : ∀ β ∈ L, ∃ b A, β = single b A) {f g : F} (hgf : g = f) (hA hB) :
    u f = u g ≫ (merge (B := W f) L hA hB).hom := by
  obtain ⟨e, he⟩ := exists_merge_hom_eq hL hA hB
  rw [he]
  subst hgf
  simp

end StringNet

namespace TuraevViro.CombinatorialCobordism

open StringNet Bundle
open scoped TensorProduct

section Cut

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₁' V₁' E₁' F₁' D₂' V₂' E₂' F₂' : Type} [Finite D₁] [Finite D₂]
  [Finite D₁'] [Finite D₂'] {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {N₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {N₂' : CombinatorialMapB D₂' V₂' E₂' F₂'} {M : CombinatorialCobordism N₁ N₂}
  {M' : CombinatorialCobordism N₁' N₂'} {σ : M'.manifold.Cell ≃ M.manifold.Cell}
  {ι : ∀ p, M'.manifold.Dart p → M.manifold.Dart (σ p)}
  (h : M.manifold.IsSubdivision M'.manifold σ ι) {κ₁ : D₁' → D₁} {κ₂ : D₂' → D₂}
  (hrot : ∀ x, κ₁ (N₁'.rot x) = N₁.rot (κ₁ x))
  (hκ₁ : ∀ x, (M.source.side (κ₁ x)).1 = Sigma.map σ ι (M'.source.side x).1)
  (hκ₂ : ∀ x, (M.target.side (κ₂ x)).1 = Sigma.map σ ι (M'.target.side x).1)
  {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides} {o' : M'.manifold.EdgeOrientation}
  {b' : M'.manifold.FirstSides}
  (hb : ∀ i, M.manifold.firstSide b (M.manifold.toCellGluing.faceOf
    (Sigma.map σ ι (M'.manifold.firstSide b' i))) = Sigma.map σ ι (M'.manifold.firstSide b' i))
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {o₁' : Orientation N₁'}
  {b₁' : {s : F₁' → D₁' // ∀ f, N₁'.face (s f) = f}} {o₂' : Orientation N₂'}
  {b₂' : {s : F₂' → D₂' // ∀ f, N₂'.face (s f) = f}}
  (hR : M.Restricts o b o₁ b₁ o₂ b₂) (hR' : M'.Restricts o' b' o₁' b₁' o₂' b₂')

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {X : M.manifold.toCellGluing.MEdge → C} {X₁ : E₁ → C} {X₂ : E₂ → C}

omit [PivotalCategoryB C] in
/-- The word of a face of the first surface is that of its free 2-cell seen from outside. -/
theorem boundaryWord_source_face (hR : M.Restricts o b o₁ b₁ o₂ b₂)
    (hX₁ : (fun e => X (M.source.edge e).1) = X₁) (f : F₁) :
    boundaryWord N₁ o₁ b₁.1 X₁ f = boundaryWord (M.manifold.sphere (M.source.face f).1.1).mirror
      (mirrorOrientation _ (o.onCell _)) (mirrorBase _ (b.1 _)).1 (M.manifold.cellLabel X _)
      (M.source.face f).1.2 := by
  obtain ⟨rfl, rfl, _, _⟩ := hR
  subst hX₁
  rw [boundaryWord_eq_letters, boundaryWord_mirror_eq_letters, M.faceLetters_source o b X f,
    ← List.map_reverse, List.reverse_reverse, listObj_map]
  simp only [Bool.not_not]

/-- The word of a face of the second surface seen from outside. -/
theorem boundaryWord_target_face (hR : M.Restricts o b o₁ b₁ o₂ b₂)
    (hX₂ : (fun e => X (M.target.edge e).1) = X₂) (f : F₂) :
    boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1 X₂ f =
      boundaryWord (M.manifold.sphere (M.target.face f).1.1).mirror
        (mirrorOrientation _ (o.onCell _)) (mirrorBase _ (b.1 _)).1 (M.manifold.cellLabel X _)
        (M.target.face f).1.2 := by
  obtain ⟨_, _, rfl, rfl⟩ := hR
  subst hX₂
  exact M.target.mirrorWord_face o b X f

end Words

section Bundles

variable {C : Type u} {X : M.manifold.toCellGluing.MEdge → C} {X₁ : E₁ → C} {X₂ : E₂ → C}
  {β : (Σ p, M'.manifold.Dart p) → Bundle C} (hβ : ∀ x, (β x).strands =
    (M.manifold.cutSides σ ι x).map fun d => (o.1 d, X (M.manifold.toCellGluing.edgeOf d)))
include h hβ

include hκ₁ in
/-- The bundles on the first surface. -/
theorem strands_source_side (hR : M.Restricts o b o₁ b₁ o₂ b₂)
    (hX₁ : (fun e => X (M.source.edge e).1) = X₁) (hN : N₁.IsSubdivision N₁' κ₁) (x : D₁') :
    (β (M'.source.side (N₁'.flip x)).1).opposite.strands =
      (StringNet.sides N₁ (isCutSide N₁ κ₁ x) (κ₁ x)).map fun y => (o₁.1 y, X₁ (N₁.edge y)) := by
  obtain ⟨rfl, _, _, _⟩ := hR
  subst hX₁
  have hs := h.cutSides_side hN.mirror (P := M.source) (P' := M'.source) hκ₁ (N₁'.flip x)
  rw [sides_mirror hN] at hs
  rw [strands_opposite, hβ, hs, ← List.map_reverse, ← List.map_reverse, ← List.map_reverse,
    List.reverse_reverse, List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun y _ => Prod.ext ?_ ?_
  · change (!(M.sourceOrientation o).1 (N₁.flip y)) = _
    rw [(M.sourceOrientation o).2, Bool.not_not]
  · have he := M.source.edge_apply (N₁.flip y)
    refine congrArg X ((congrArg Subtype.val he).symm.trans ?_)
    exact congrArg (fun e => (M.source.edge e).1) (N₁.edge_flip_eq y)

include hκ₂ in
/-- The bundles on the second surface. -/
theorem strands_target_side (hR : M.Restricts o b o₁ b₁ o₂ b₂)
    (hX₂ : (fun e => X (M.target.edge e).1) = X₂) (hN : N₂.IsSubdivision N₂' κ₂) (x : D₂') :
    (β (M'.target.side x).1).strands =
      (StringNet.sides N₂ (isCutSide N₂ κ₂ x) (κ₂ x)).map fun y => (o₂.1 y, X₂ (N₂.edge y)) := by
  obtain ⟨_, _, rfl, _⟩ := hR
  subst hX₂
  rw [hβ, h.cutSides_side hN hκ₂, List.map_map]
  exact List.map_congr_left fun y _ => Prod.ext rfl
    (congrArg (fun e : M.manifold.BoundaryEdge => X e.1) (M.target.edge_apply y).symm)

end Bundles

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {X : M.manifold.toCellGluing.MEdge → C} {X' : M'.manifold.toCellGluing.MEdge → C}
  {β : (Σ p, M'.manifold.Dart p) → Bundle C} {X₁ : E₁ → C} {X₂ : E₂ → C} {X₁' : E₁' → C}
  {X₂' : E₂' → C} (hX₁ : (fun e => X (M.source.edge e).1) = X₁)
  (hX₂ : (fun e => X (M.target.edge e).1) = X₂) (hX₁' : (fun e => X' (M'.source.edge e).1) = X₁')
  (hX₂' : (fun e => X' (M'.target.edge e).1) = X₂')

include hrot hκ₁ hκ₂ hb h in
/-- **The matrix entries of a labelled cobordism with cut edges.** -/
theorem dualDistrib_labelHom_cut [Finite F₂] [Finite F₂']
    (hβ : ∀ x, (β x).strands = (M.manifold.cutSides σ ι x).map fun d =>
      (o.1 d, X (M.manifold.toCellGluing.edgeOf d)))
    (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.manifold.toCellGluing.edgeOf x)))
    {u : ∀ f : F₁, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f}
    {φ : ∀ f : F₂, 𝟙_ C ⟶
      boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1 X₂ f}
    {u' : ∀ f : F₁', 𝟙_ C ⟶ boundaryWord N₁' o₁' b₁'.1 X₁' f}
    {φ' : ∀ f : F₂', 𝟙_ C ⟶
      boundaryWord N₂'.mirror (mirrorOrientation N₂' o₂') (mirrorBase N₂' b₂').1 X₂' f}
    (hu : ∀ f hA hB, u' f = u (N₁.face (κ₁ (b₁'.1 f))) ≫ (merge ((walk N₁' (b₁'.1 f)).map
      fun x => (β (M'.source.side (N₁'.flip x)).1).opposite) hA hB).hom)
    (hφ : ∀ f hA hB, φ' f = φ (N₂.face (κ₂ (b₂'.1 f))) ≫ (merge (((walk N₂' (b₂'.1 f)).map
      fun x => β (M'.target.side x).1).reverse.map opposite) hA hB).hom) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂' o₂' k X₂' b₂' f (φ' f))
        (labelHom hR' k hX₁' hX₂' (M'.manifold.labelledInvariant k o' b' X')
          (PiTensorProduct.tprod k u')) =
      PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ o₂ k X₂ b₂ f (φ f))
        (labelHom hR k hX₁ hX₂ (M.manifold.labelledInvariant k o b X)
          (PiTensorProduct.tprod k u)) := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_outerColours hR hX₁ hX₂ u φ
  obtain ⟨ψ', hψ₁', hψ₂'⟩ := exists_outerColours hR' hX₁' hX₂' u' φ'
  rw [dualDistrib_labelHom k hR hX₁ hX₂ _ u φ ψ hψ₁ hψ₂,
    dualDistrib_labelHom k hR' hX₁' hX₂' _ u' φ' ψ' hψ₁' hψ₂']
  refine h.dualDistrib_labelledInvariant hb k hβ hβ' fun t t' ht hA hB => ?_
  obtain ⟨f | f, rfl⟩ := M'.bijective_face.2 t'
  · obtain rfl : M.source.face (N₁.face (κ₁ (b₁'.1 f))) = t := Subtype.ext
      ((faceEquiv_source_face h hrot hκ₁ hR'.sourceBase_eq f).symm.trans ht)
    have hL : ((M'.manifold.sides b' (M'.source.face f).1).map β).reverse.map opposite =
        (walk N₁' (b₁'.1 f)).map fun x => (β (M'.source.side (N₁'.flip x)).1).opposite := by
      rw [M'.source.sides_face b' f, source_base_apply hR'.sourceBase_eq,
        walk_mirror_rot N₁' (M' := N₁'.mirror) rfl rfl, List.map_map, List.map_map,
        ← List.map_reverse, List.map_map, List.reverse_reverse]
      rfl
    have hA' := (boundaryWord_source_face hR hX₁ _).trans (hA.trans (congrArg
      (fun L => Autonomous.listObj (fun p : Bool × C => signed p.1 p.2) (L.flatMap strands)) hL))
    have hB' := (congrArg (fun L => Autonomous.listObj (fun p : Bool × C => signed p.1 p.2)
      (L.map strand)) hL).symm.trans (hB.trans (boundaryWord_source_face hR' hX₁' f).symm)
    exact eq_of_heq ((hψ₁' f).trans ((heq_of_eq (hu f hA' hB')).trans
      (heq_comp_merge hL.symm _ _ _ _ (hψ₁ _).symm)))
  · obtain rfl : M.target.face (N₂.face (κ₂ (b₂'.1 f))) = t := Subtype.ext
      ((faceEquiv_target_face h hκ₂ f).symm.trans ht)
    have hL : ((M'.manifold.sides b' (M'.target.face f).1).map β).reverse.map opposite =
        ((walk N₂' (b₂'.1 f)).map fun x => β (M'.target.side x).1).reverse.map opposite := by
      rw [M'.target.sides_face b' f, hR'.targetBase_eq, List.map_map]
      rfl
    have hA' := (boundaryWord_target_face hR hX₂ _).trans (hA.trans (congrArg
      (fun L => Autonomous.listObj (fun p : Bool × C => signed p.1 p.2) (L.flatMap strands)) hL))
    have hB' := (congrArg (fun L => Autonomous.listObj (fun p : Bool × C => signed p.1 p.2)
      (L.map strand)) hL).symm.trans (hB.trans (boundaryWord_target_face hR' hX₂' f).symm)
    exact eq_of_heq ((hψ₂' f).trans ((heq_of_eq (hφ f hA' hB')).trans
      (heq_comp_merge hL.symm _ _ _ _ (hψ₂ _).symm)))

end Cut

section Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₁' V₁' E₁' F₁' D₂' V₂' E₂' F₂' : Type} [Finite D₁] [Finite D₂]
  [Finite D₁'] [Finite D₂'] {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {N₁' : CombinatorialMapB D₁' V₁' E₁' F₁'}
  {N₂' : CombinatorialMapB D₂' V₂' E₂' F₂'} {M : CombinatorialCobordism N₁ N₂}
  {M' : CombinatorialCobordism N₁' N₂'} {σ : M'.manifold.Cell ≃ M.manifold.Cell}
  {ι : ∀ p, M'.manifold.Dart p → M.manifold.Dart (σ p)}
  (h : M.manifold.IsSubdivision M'.manifold σ ι) {κ₁ : D₁' → D₁} {κ₂ : D₂' → D₂}
  {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides} {o' : M'.manifold.EdgeOrientation}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} (hR : M.Restricts o b o₁ b₁ o₂ b₂)
  {X : M.manifold.toCellGluing.MEdge → C} {X' : M'.manifold.toCellGluing.MEdge → C}
  {β : (Σ p, M'.manifold.Dart p) → Bundle C} (hβ : ∀ x, (β x).strands =
    (M.manifold.cutSides σ ι x).map fun d => (o.1 d, X (M.manifold.toCellGluing.edgeOf d)))
  (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.manifold.toCellGluing.edgeOf x)))
include h hR hβ hβ'

/-- The labels of the first surface when a vertex of it is erased. -/
theorem source_label_eq_eraseVertexColour {d : D₁} (hN : N₁.IsVertexErasure N₁' κ₁ d)
    (hκ₁ : ∀ x, (M.source.side (κ₁ x)).1 = Sigma.map σ ι (M'.source.side x).1)
    {oN : Orientation N₁'} (ho : ∀ x, oN.1 x = o₁.1 (κ₁ x)) :
    (fun e => X' (M'.source.edge e).1) =
      eraseVertexColour N₁ κ₁ d oN fun e => X (M.source.edge e).1 := by
  funext e
  obtain ⟨x, rfl⟩ := N₁'.edge_surjective e
  have hδ := strands_source_side h hκ₁ hβ hR rfl hN.isSubdivision x
  rw [isCutSide_eq_isMerged hN] at hδ
  have hx := (strand_eq_and_heq_legIso (X := fun e => X (M.source.edge e).1) hN ho hδ).1
  rw [strand_opposite, hβ'] at hx
  refine Eq.trans (congrArg X' ?_) (congrArg Prod.snd hx)
  refine Eq.trans ?_ (congrArg Subtype.val (M'.source.edge_apply (N₁'.flip x)))
  exact congrArg (fun e => (M'.source.edge e).1) (N₁'.edge_flip_eq x).symm

/-- The labels of the second surface when a vertex of it is erased. -/
theorem target_label_eq_eraseVertexColour {d : D₂} (hN : N₂.IsVertexErasure N₂' κ₂ d)
    (hκ₂ : ∀ x, (M.target.side (κ₂ x)).1 = Sigma.map σ ι (M'.target.side x).1)
    {oN : Orientation N₂'} (ho : ∀ x, oN.1 x = o₂.1 (κ₂ x)) :
    (fun e => X' (M'.target.edge e).1) =
      eraseVertexColour N₂ κ₂ d oN fun e => X (M.target.edge e).1 := by
  funext e
  obtain ⟨x, rfl⟩ := N₂'.edge_surjective e
  have hδ := strands_target_side h hκ₂ hβ hR rfl hN.isSubdivision x
  rw [isCutSide_eq_isMerged hN] at hδ
  have hx := (strand_eq_and_heq_legIso (X := fun e => X (M.target.edge e).1) hN ho hδ).1
  rw [hβ'] at hx
  exact (congrArg (fun e : M'.manifold.BoundaryEdge => X' e.1) (M'.target.edge_apply x)).trans
    (congrArg Prod.snd hx)

end Labels

section Ends

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} {M : CombinatorialCobordism N₁ N₂}
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {oN : Orientation N'}
  {bN : {s : F' → D' // ∀ f, N'.face (s f) = f}} (hR : M.Restricts o b o₁ b₁ o₂ b₂)
  {X : M.manifold.toCellGluing.MEdge → C} {X₁ : E₁ → C} {X₂ : E₂ → C}
  (hX₁ : (fun e => X (M.source.edge e).1) = X₁) (hX₂ : (fun e => X (M.target.edge e).1) = X₂)

/-- **The linear map of a labelled cobordism with a new vertex on the second surface.** -/
theorem labelHom_eq_addVertexTensor_comp [Finite F₂] [Finite F'] {M' : CombinatorialCobordism N₁ N'}
    {σ : M'.manifold.Cell ≃ M.manifold.Cell}
    {ι : ∀ p, M'.manifold.Dart p → M.manifold.Dart (σ p)}
    (h : M.manifold.IsSubdivision M'.manifold σ ι)
    (hs : ∀ x, (M.source.side x).1 = Sigma.map σ ι (M'.source.side x).1) {κ : D' → D₂} {d : D₂}
    (hκ : ∀ x, (M.target.side (κ x)).1 = Sigma.map σ ι (M'.target.side x).1)
    (hN : N₂.IsVertexErasure N' κ d) {o' : M'.manifold.EdgeOrientation}
    {b' : M'.manifold.FirstSides} (hb : ∀ i, M.manifold.firstSide b
      (M.manifold.toCellGluing.faceOf (Sigma.map σ ι (M'.manifold.firstSide b' i))) =
        Sigma.map σ ι (M'.manifold.firstSide b' i)) (hR' : M'.Restricts o' b' o₁ b₁ oN bN)
    {X' : M'.manifold.toCellGluing.MEdge → C} {β : (Σ p, M'.manifold.Dart p) → Bundle C}
    (hβ : ∀ x, (β x).strands = (M.manifold.cutSides σ ι x).map fun d =>
      (o.1 d, X (M.manifold.toCellGluing.edgeOf d)))
    (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.manifold.toCellGluing.edgeOf x)))
    (hX₁' : (fun e => X' (M'.source.edge e).1) = X₁)
    (hX₂' : (fun e => X' (M'.target.edge e).1) = eraseVertexColour N₂ κ d oN X₂)
    (ho : ∀ x, oN.1 x = o₂.1 (κ x)) (hbase : ∀ f, b₂.1 (N₂.face (κ (bN.1 f))) = κ (bN.1 f)) :
    labelHom hR k hX₁ hX₂ (M.manifold.labelledInvariant k o b X) =
      addVertexTensor k hN ho hbase bN.2 X₂ ∘ₗ
        labelHom hR' k hX₁' hX₂' (M'.manifold.labelledInvariant k o' b' X') := by
  refine ext_of_faceDuality k fun u φ => ?_
  have hδ : ∀ x, (β (M'.target.side x).1).strands = (StringNet.sides N₂ (isMerged N₂ κ d x)
      (κ x)).map fun y => (o₂.1 y, X₂ (N₂.edge y)) := fun x => by
    rw [← isCutSide_eq_isMerged hN]
    exact strands_target_side h hκ hβ hR hX₂ hN.isSubdivision x
  obtain ⟨φ', hφ', hp⟩ := exists_dualDistrib_eraseVertexTensor k hN ho hbase hδ φ
  let z := labelHom hR' k hX₁' hX₂' (M'.manifold.labelledInvariant k o' b' X')
    (PiTensorProduct.tprod k u)
  refine Eq.trans ?_ ((congrArg _ (eraseVertexTensor_addVertexTensor k hN ho hbase bN.2 X₂
    z)).symm.trans (hp (addVertexTensor k hN ho hbase bN.2 X₂ z)))
  refine (dualDistrib_labelHom_cut h (κ₁ := id) (fun _ => rfl) hs hκ hb hR hR' k hX₁ hX₂ hX₁' hX₂'
    hβ hβ' (fun f hA hB => eq_comp_merge_of_single u ?_ (b₁.2 f) hA hB) hφ').symm
  intro β' hβ'
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hβ'
  exact exists_eq_single (strands_source_side h (κ₁ := id) hs hβ hR hX₁ (.refl N₁) x)

/-- **The linear map of a labelled cobordism with a new vertex on the first surface.** -/
theorem labelHom_eq_comp_eraseVertexTensor [Finite F₂]
    {M' : CombinatorialCobordism N' N₂} {σ : M'.manifold.Cell ≃ M.manifold.Cell}
    {ι : ∀ p, M'.manifold.Dart p → M.manifold.Dart (σ p)}
    (h : M.manifold.IsSubdivision M'.manifold σ ι)
    (hs : ∀ x, (M.target.side x).1 = Sigma.map σ ι (M'.target.side x).1) {κ : D' → D₁} {d : D₁}
    (hκ : ∀ x, (M.source.side (κ x)).1 = Sigma.map σ ι (M'.source.side x).1)
    (hN : N₁.IsVertexErasure N' κ d) {o' : M'.manifold.EdgeOrientation}
    {b' : M'.manifold.FirstSides} (hb : ∀ i, M.manifold.firstSide b
      (M.manifold.toCellGluing.faceOf (Sigma.map σ ι (M'.manifold.firstSide b' i))) =
        Sigma.map σ ι (M'.manifold.firstSide b' i)) (hR' : M'.Restricts o' b' oN bN o₂ b₂)
    {X' : M'.manifold.toCellGluing.MEdge → C} {β : (Σ p, M'.manifold.Dart p) → Bundle C}
    (hβ : ∀ x, (β x).strands = (M.manifold.cutSides σ ι x).map fun d =>
      (o.1 d, X (M.manifold.toCellGluing.edgeOf d)))
    (hβ' : ∀ x, (β x).strand = (o'.1 x, X' (M'.manifold.toCellGluing.edgeOf x)))
    (hX₁' : (fun e => X' (M'.source.edge e).1) = eraseVertexColour N₁ κ d oN X₁)
    (hX₂' : (fun e => X' (M'.target.edge e).1) = X₂)
    (ho : ∀ x, oN.1 x = o₁.1 (κ x)) (hbase : ∀ f, b₁.1 (N₁.face (κ (bN.1 f))) = κ (bN.1 f)) :
    labelHom hR k hX₁ hX₂ (M.manifold.labelledInvariant k o b X) =
      labelHom hR' k hX₁' hX₂' (M'.manifold.labelledInvariant k o' b' X') ∘ₗ
        eraseVertexTensor k hN ho hbase bN.2 X₁ := by
  refine ext_of_faceDuality k fun u φ => ?_
  have hδ : ∀ x, (β (M'.source.side (N'.flip x)).1).opposite.strands = (StringNet.sides N₁
      (isMerged N₁ κ d x) (κ x)).map fun y => (o₁.1 y, X₁ (N₁.edge y)) := fun x => by
    rw [← isCutSide_eq_isMerged hN]
    exact strands_source_side h hκ hβ hR hX₁ hN.isSubdivision x
  refine Eq.trans ?_ (congrArg (fun z => PiTensorProduct.dualDistrib
    (⨂ₜ[k] f, faceDuality N₂ o₂ k X₂ b₂ f (φ f)) (labelHom hR' k hX₁' hX₂'
      (M'.manifold.labelledInvariant k o' b' X') z))
        (eraseVertexTensor_tprod k hN ho hbase u)).symm
  refine (dualDistrib_labelHom_cut h (κ₂ := id) hN.rot_apply hκ hs hb hR hR' k hX₁ hX₂ hX₁' hX₂'
    hβ hβ' (fun f hA hB => ?_) fun f hA hB => eq_comp_merge_of_single φ ?_ (b₂.2 f) hA hB).symm
  · rw [merge_hom_eq_wordIso_hom hN ho hbase hδ f hA hB]
  · intro β' hβ'
    obtain ⟨_, hβ'', rfl⟩ := List.mem_map.1 hβ'
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hβ'')
    obtain ⟨c, A, hc⟩ := exists_eq_single
      (strands_target_side h (κ₂ := id) hs hβ hR hX₂ (.refl N₂) x)
    exact ⟨!c, A, congrArg opposite hc⟩

end Ends

end TuraevViro.CombinatorialCobordism
