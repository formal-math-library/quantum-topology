/-
The map of a labelled cobordism when an edge is drawn on an end.
-/
import Canon.Lemmas.StringNet.EdgeAddPairing
import Canon.Lemmas.StringNet.EraseLetters
import Canon.Lemmas.TuraevViro.CylinderCells.CutEdges
import Canon.Lemmas.TuraevViro.CylinderCells.CutRestricts
import Canon.Lemmas.TuraevViro.CylinderCells.CutValue
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorValue
import Canon.StringNet.EdgeMove

/-!
# The map of a labelled cobordism when an edge is drawn on an end

A labelled combinatorial cobordism is a linear map between the state spaces of its two labelled
surfaces. When an edge is drawn on one of the surfaces, this map is composed with the map that adds
the edge or erases it.

## Main results

* `TuraevViro.CombinatorialCobordism.labelHom_cutTarget`: an edge on the second surface.
* `TuraevViro.CombinatorialCobordism.labelHom_cutSource`: an edge on the first surface.
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialMapB
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} {W : CombinatorialCobordism N₁ N₂}
  {o : W.manifold.EdgeOrientation} {b : W.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (hW : W.Restricts o b o₁ b₁ o₂ b₂)
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Target

variable {o' : Orientation N'} {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} {ι : D₂ → D'}
  {d : D'} (h : N'.IsEdgeErasure N₂ ι d) (ho : ∀ x, o₂.1 x = o'.1 (ι x))
  (hd : b'.1 (N'.face d) = d) (hd' : b'.1 (N'.face (N'.flip d)) = N'.flip d)
  (hbase : ∀ f, ι (b₂.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
    b'.1 (N'.face (ι (b₂.1 f))) = ι (b₂.1 f))
  {q : (W.cutTarget h).manifold.EdgeOrientation} {s : (W.cutTarget h).manifold.FirstSides}
  (H : W.manifold.CutChoices (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
    (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target) o b q s)
  (hC : (W.cutTarget h).Restricts q s o₁ b₁ o' b')

/-- The labels of the old edges when an edge is drawn on the second surface. -/
noncomputable def targetOldEdge (e : W.manifold.toCellGluing.MEdge) :
    (W.cutTarget h).manifold.toCellGluing.MEdge :=
  W.manifold.cutMEdge (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
    (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target) (some e)

include H in
/-- The map of a labelled cobordism with an edge drawn on the second surface. -/
theorem labelHom_cutTarget {X : W.manifold.toCellGluing.MEdge → C}
    {X' : (W.cutTarget h).manifold.toCellGluing.MEdge → C}
    (hX : ∀ e, X' (targetOldEdge h e) = X e) {X₁ : E₁ → C} {Y : E' → C}
    (h₁ : (fun e => X (W.source.edge e).1) = X₁)
    (h₂ : (fun e => X (W.target.edge e).1) = fun e => Y (h.edgeMap e))
    (h₁' : (fun e => X' ((W.cutTarget h).source.edge e).1) = X₁)
    (h₂' : (fun e => X' ((W.cutTarget h).target.edge e).1) = Y) :
    labelHom hC k h₁' h₂' ((W.cutTarget h).manifold.labelledInvariant k q s X') =
      addEdgeTensor k h ho hd hd' hbase b₂.2 Y ∘ₗ
        labelHom hW k h₁ h₂ (W.manifold.labelledInvariant k o b X) := by
  have hc : EraseCompatible N' N₂ ι d o' o₂ b'.1 b₂.1 := ⟨h, ho, hd, hd', b₂.2, hbase⟩
  have : Finite F' := Finite.of_surjective _ N'.face_surjective
  have : Finite F₂ := Finite.of_surjective _ N₂.face_surjective
  refine labelHom_eq k hC h₁' h₂' _ _ fun u φ ψ' hψ₁ hψ₂ => ?_
  obtain ⟨A, B, φ₁, φ₂, φ', hA, hB, h₃, h₄, hφ₁, hφ₂⟩ := hc.exists_joinLast Y φ
  obtain ⟨ψ, hψ₃, hψ₄⟩ := exists_outerColours hW h₁ h₂ u φ'
  refine Eq.trans ?_ ((dualDistrib_addEdgeTensor k h ho hd hd' hbase Y hA hB h₃ h₄ hφ₁ hφ₂
    _).trans
      (dualDistrib_labelHom k hW h₁ h₂ _ u φ' ψ hψ₃ hψ₄)).symm
  have hX' (e : Σ p, W.manifold.Dart p) : X' ((W.cutTarget h).manifold.toCellGluing.edgeOf
      (W.target.old h (fun _ _ => W.vert_eq_of_target) e)) =
        X (W.manifold.toCellGluing.edgeOf e) :=
    (congrArg X' (W.manifold.cutMEdge_some _ _ _ _ e)).symm.trans (hX _)
  have hside (i : Bool) : ((W.cutTarget h).target.side (h.dartEquiv (Sum.inr i))).1 =
      W.target.new h (fun _ _ => W.vert_eq_of_target) i := W.cutTarget_target_side h (Sum.inr i)
  have hface (i : Bool) : ((W.cutTarget h).target.face (N'.face (h.dartEquiv (Sum.inr i)))).1 =
      (W.cutTarget h).manifold.toCellGluing.faceOf
        (W.target.new h (fun _ _ => W.vert_eq_of_target) i) := by
    rw [BoundaryPiece.face_apply, hside]
  refine W.manifold.dualDistrib_cutFace_joinLast k _ _ _ _ H hX' (fun i => ?_)
    (t₀ := W.target.face (N₂.face h.corner)) (W.target.faceOf_cutLeft h).symm (hface false)
    (hface true) (s := o'.1 d) ?_ (Z := Y (N'.edge d)) ?_ (A := A) (B := B) ?_ ?_
    (fun t t' ht e => ?_) (h₃.trans (hψ₂ _).symm) (h₄.trans (hψ₂ _).symm) ?_
  · have hb (i : Bool) : b'.1 (N'.face (h.dartEquiv (Sum.inr i))) = h.dartEquiv (Sum.inr i) := by
      cases i
      · exact hd
      · exact hd'
    refine (congrArg _ (hface i)).symm.trans (((W.cutTarget h).target.side_base s _).symm.trans ?_)
    rw [hC.targetBase_eq, hb]
    exact hside i
  · exact (congrFun (congrArg Subtype.val hC.targetOrientation_eq) d).symm.trans
      (congrArg q.1 (hside false))
  · refine (congrFun h₂' (N'.edge d)).symm.trans (congrArg X' ?_)
    exact (congrArg Subtype.val ((W.cutTarget h).target.edge_apply d)).trans
      (congrArg (W.cutTarget h).manifold.toCellGluing.edgeOf (hside false))
  · have hl := (W.cutTarget h).target.faceLetters_eq q s X' (N'.face d)
    rw [h₂', hC.targetOrientation_eq, hC.targetBase_eq] at hl
    exact (congrArg (fun l : List (Bool × C) => l.reverse.map fun p => (!p.1, p.2)) hl.symm).trans
      ((faceLetters_mirror ..).symm.trans hA)
  · have hl := (W.cutTarget h).target.faceLetters_eq q s X' (N'.face (N'.flip d))
    rw [h₂', hC.targetOrientation_eq, hC.targetBase_eq] at hl
    exact (congrArg (fun l : List (Bool × C) => l.reverse.map fun p => (!p.1, p.2)) hl.symm).trans
      ((faceLetters_mirror ..).symm.trans hB)
  · obtain ⟨f | f, rfl⟩ := (W.cutTarget h).bijective_face.2 t'
    · have ht' : W.source.face f = t := Subtype.ext
        ((W.target.faceMap_keep_face h _ W.source W.target_side_ne f).symm.trans e)
      subst ht'
      exact (hψ₁ f).trans (hψ₃ f).symm
    · have hf : (W.target.face (h.faceMap f)).1 = t.1 := by
        refine Eq.trans ?_ e
        refine (W.target.faceMap_cut_face h (fun _ _ => W.vert_eq_of_target) f).symm.trans ?_
        exact congrArg (fun P => W.target.faceMap h _ (P.face f).1) (W.target_cutTarget h).symm
      obtain rfl : W.target.face (h.faceMap f) = t := Subtype.ext hf
      have hn : h.faceMap f ≠ h.faceMap (N'.face d) := fun e => ht (by
        rw [e, h.faceMap_erased, h.face_corner])
      refine (hψ₂ f).trans ((hφ₂ f (fun e => hn (by rw [e])) fun e => hn ?_).symm.trans
        (hψ₄ _).symm)
      rw [e, h.faceMap_flip_erased, h.faceMap_erased]
  · refine (hψ₄ _).trans (HEq.trans ?_ hφ₁)
    rw [h.faceMap_erased, h.face_corner]

end Target

section Source

variable {o' : Orientation N'} {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} {ι : D₁ → D'}
  {d : D'} (h : N'.IsEdgeErasure N₁ ι d) (ho : ∀ x, o₁.1 x = o'.1 (ι x))
  (hd : b'.1 (N'.face d) = d) (hd' : b'.1 (N'.face (N'.flip d)) = N'.flip d)
  (hbase : ∀ f, ι (b₁.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
    b'.1 (N'.face (ι (b₁.1 f))) = ι (b₁.1 f))
  {q : (W.cutSource h).manifold.EdgeOrientation} {s : (W.cutSource h).manifold.FirstSides}
  (H : W.manifold.CutChoices (W.source.cutCell h.mirror) (W.source.not_isInterior_cutLeft h.mirror)
    (W.source.face_cutLeft h.mirror)
    (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source) o b q s)
  (hC : (W.cutSource h).Restricts q s o' b' o₂ b₂)

/-- The labels of the old edges when an edge is drawn on the first surface. -/
noncomputable def sourceOldEdge (e : W.manifold.toCellGluing.MEdge) :
    (W.cutSource h).manifold.toCellGluing.MEdge :=
  W.manifold.cutMEdge (W.source.cutCell h.mirror) (W.source.not_isInterior_cutLeft h.mirror)
    (W.source.face_cutLeft h.mirror)
    (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source) (some e)

include H in
/-- The map of a labelled cobordism with an edge drawn on the first surface. -/
theorem labelHom_cutSource {X : W.manifold.toCellGluing.MEdge → C}
    {X' : (W.cutSource h).manifold.toCellGluing.MEdge → C}
    (hX : ∀ e, X' (sourceOldEdge h e) = X e) {Y : E' → C} {X₂ : E₂ → C}
    (h₁ : (fun e => X (W.source.edge e).1) = fun e => Y (h.edgeMap e))
    (h₂ : (fun e => X (W.target.edge e).1) = X₂)
    (h₁' : (fun e => X' ((W.cutSource h).source.edge e).1) = Y)
    (h₂' : (fun e => X' ((W.cutSource h).target.edge e).1) = X₂) :
    labelHom hC k h₁' h₂' ((W.cutSource h).manifold.labelledInvariant k q s X') =
      labelHom hW k h₁ h₂ (W.manifold.labelledInvariant k o b X) ∘ₗ
        eraseEdgeTensor k h ho hd hd' hbase b₁.2 Y := by
  have hc : EraseCompatible N' N₁ ι d o' o₁ b'.1 b₁.1 := ⟨h, ho, hd, hd', b₁.2, hbase⟩
  have : Finite F₂ := Finite.of_surjective _ N₂.face_surjective
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  obtain ⟨A, B, hA, hB, -, -⟩ := hc.exists_letters Y
  refine labelHom_eq k hC h₁' h₂' _ _ fun u φ ψ' hψ₁ hψ₂ => ?_
  obtain ⟨φ₁, h₃⟩ : ∃ φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2)
      ((o'.1 d, Y (N'.edge d)) :: A), HEq φ₁ (u (N'.face d)) :=
    ⟨_ ≫ eqToHom (by rw [boundaryWord_eq_letters, hA]), key _ _⟩
  obtain ⟨φ₂, h₄⟩ : ∃ φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2)
      ((!o'.1 d, Y (N'.edge d)) :: B), HEq φ₂ (u (N'.face (N'.flip d))) :=
    ⟨_ ≫ eqToHom (by rw [boundaryWord_eq_letters, hB]), key _ _⟩
  obtain ⟨ψ, hψ₃, hψ₄⟩ := exists_outerColours hW h₁ h₂
    (eraseEdgeVertex h ho hd hd' hbase Y u) φ
  refine Eq.trans ?_ ((dualDistrib_labelHom k hW h₁ h₂ (W.manifold.labelledInvariant k o b X) _ φ ψ
    hψ₃ hψ₄).symm.trans (congrArg (fun x => PiTensorProduct.dualDistrib (⨂ₜ[k] f,
      faceDuality N₂ o₂ k X₂ b₂ f (φ f)) (labelHom hW k h₁ h₂
        (W.manifold.labelledInvariant k o b X) x))
      (eraseEdgeTensor_tprod k h ho hd hd' hbase b₁.2 Y u).symm))
  have hX' (e : Σ p, W.manifold.Dart p) : X' ((W.cutSource h).manifold.toCellGluing.edgeOf
      (W.source.old h.mirror (fun _ _ => W.vert_eq_of_source) e)) =
        X (W.manifold.toCellGluing.edgeOf e) :=
    (congrArg X' (W.manifold.cutMEdge_some _ _ _ _ e)).symm.trans (hX _)
  have hside (i : Bool) : ((W.cutSource h).source.side (h.mirror.dartEquiv (Sum.inr i))).1 =
      W.source.new h.mirror (fun _ _ => W.vert_eq_of_source) i :=
    W.cutSource_source_side h (Sum.inr i)
  have hface (i : Bool) :
      ((W.cutSource h).source.face (N'.mirror.face (h.mirror.dartEquiv (Sum.inr i)))).1 =
        (W.cutSource h).manifold.toCellGluing.faceOf
          (W.source.new h.mirror (fun _ _ => W.vert_eq_of_source) i) := by
    rw [BoundaryPiece.face_apply, hside]
  have hface' : ((W.cutSource h).source.face (N'.face d)).1 =
      (W.cutSource h).manifold.toCellGluing.faceOf
        (W.source.new h.mirror (fun _ _ => W.vert_eq_of_source) true) := by
    refine Eq.trans ?_ (hface true)
    exact congrArg (fun x => ((W.cutSource h).source.face (N'.face x)).1) (N'.flip_flip d).symm
  have hcut : N₁.mirror.face h.mirror.corner = h.faceMap (N'.face d) := by
    rw [h.mirror.face_corner, ← h.mirror.faceMap_flip_erased, h.mirror_faceMap]
    exact congrArg (fun x => h.faceMap (N'.face x)) (N'.flip_flip d)
  have hn {l l' : List (Bool × C)} (h : l = l'.reverse.map fun p => (!p.1, p.2)) :
      (l.reverse.map fun p => (!p.1, p.2)) = l' := by
    rw [h, ← List.map_reverse, List.reverse_reverse, List.map_map]
    simp [Function.comp_def]
  refine W.manifold.dualDistrib_cutFace_joinFirst k _ _ _ _ H hX' (fun i => ?_)
    (t₀ := W.source.face (N₁.mirror.face h.mirror.corner))
    (W.source.faceOf_cutLeft h.mirror).symm hface' (hface false)
    (s := o'.1 d) ?_ (Z := Y (N'.edge d)) ?_ (A := A) (B := B) ?_ ?_ (fun t t' ht e => ?_)
    (h₃.trans (hψ₁ _).symm) (h₄.trans (hψ₁ _).symm) ?_
  · have hb : ((W.cutSource h).source.base s).1 = (mirrorBase N' b').1 := by
      rw [← (W.cutSource h).mirrorBase_sourceBase, hC.sourceBase_eq]
    refine (congrArg _ (hface i)).symm.trans (((W.cutSource h).source.side_base s _).symm.trans ?_)
    refine Eq.trans (congrArg (fun x => ((W.cutSource h).source.side x).1) ?_)
      (((W.cutSource h).source.step _).trans (congrArg _ (hside i)))
    refine (congrFun hb _).trans (congrArg N'.rot ?_)
    cases i
    · exact hd'
    · refine Eq.trans ?_ (hd.trans (N'.flip_flip d).symm)
      exact congrArg (fun x => b'.1 (N'.face x)) (N'.flip_flip d)
  · exact (congrFun (congrArg Subtype.val hC.sourceOrientation_eq) d).symm.trans
      (congrArg q.1 (hside false))
  · refine (congrFun h₁' (N'.edge d)).symm.trans (congrArg X' ?_)
    exact (congrArg Subtype.val ((W.cutSource h).source.edge_apply d)).trans
      (congrArg (W.cutSource h).manifold.toCellGluing.edgeOf (hside false))
  · have hl := (W.cutSource h).faceLetters_source q s X' (N'.face d)
    rw [h₁', hC.sourceOrientation_eq, hC.sourceBase_eq] at hl
    exact (hn hl).trans hA
  · have hl := (W.cutSource h).faceLetters_source q s X' (N'.face (N'.flip d))
    rw [h₁', hC.sourceOrientation_eq, hC.sourceBase_eq] at hl
    exact (hn hl).trans hB
  · obtain ⟨f | f, rfl⟩ := (W.cutSource h).bijective_face.2 t'
    · have hf : (W.source.face (h.mirror.faceMap f)).1 = t.1 := by
        refine Eq.trans ?_ e
        refine (W.source.faceMap_cut_face h.mirror (fun _ _ => W.vert_eq_of_source)
          f).symm.trans ?_
        exact congrArg (fun P => W.source.faceMap h.mirror _ (P.face f).1)
          (W.source_cutSource h).symm
      obtain rfl : W.source.face (h.mirror.faceMap f) = t := Subtype.ext hf
      have hn : h.faceMap f ≠ h.faceMap (N'.face d) := fun e => ht (by
        rw [h.mirror_faceMap, e, hcut])
      have h₅ : f ≠ N'.face d := fun e => hn (by rw [e])
      have h₆ : f ≠ N'.face (N'.flip d) := fun e => hn (by
        rw [e, h.faceMap_flip_erased, h.faceMap_erased])
      refine (hψ₁ f).trans (HEq.symm ((hψ₃ _).trans ?_))
      rw [h.mirror_faceMap]
      refine (heq_eraseEdgeVertex_of_ne h ho hd hd' hbase u
        (hc.not_new_faceMap f h₅ h₆)).trans ?_
      rw [hc.face_base'_faceMap f h₅ h₆]
    · have ht' : W.target.face f = t := Subtype.ext ((W.source.faceMap_keep_face h.mirror _
        W.target (fun a b => (W.target_side_ne b a).symm) f).symm.trans e)
      subst ht'
      exact (hψ₂ f).trans (hψ₄ f).symm
  · refine (hψ₃ _).trans (heq_eraseEdgeVertex_of_new h ho hd hd' hbase ?_ hA hB h₃ h₄)
    rw [hcut]
    exact hc.new_faceMap

end Source

end TuraevViro.CombinatorialCobordism
