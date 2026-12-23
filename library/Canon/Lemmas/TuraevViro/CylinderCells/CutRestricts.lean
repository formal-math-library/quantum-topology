/-
The choices on a part of the boundary when an edge is drawn on it.
-/
import Canon.Lemmas.StringNet.SphereJoinMirror
import Canon.Lemmas.TuraevViro.CylinderCells.CutCobordism
import Canon.Lemmas.TuraevViro.CylinderCells.CutSides

/-!
# Choices on the boundary when an edge is drawn on it

When an edge is drawn on one of the two surfaces of a combinatorial cobordism, choices on the
cobordism extend to the cobordism with the new edge, and give any choices on the finer surface that
match those on the coarser one.

## Main results

* `TuraevViro.CombinatorialCobordism.exists_restricts_cutTarget`, `exists_restricts_cutSource`: the
  extended choices.
-/

namespace CombinatorialMapB.IsEdgeErasure

universe t

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  (h : M.IsEdgeErasure M' ι d)
include h

/-- Every face of the finer map has an old side. -/
theorem exists_face_apply_eq (f : F) : ∃ x, M.face (ι x) = f := by
  obtain ⟨y, rfl⟩ := M.face_surjective f
  by_cases h₁ : y = d
  · refine ⟨h.flip.corner, ?_⟩
    rw [← h.faceStep_erased, h₁]
    exact (M.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 .rfl)
  by_cases h₂ : y = M.flip d
  · refine ⟨h.corner, ?_⟩
    rw [← h.faceStep_flip_erased, h₂]
    exact (M.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 .rfl)
  obtain ⟨x, rfl⟩ := h.exists_eq h₁ h₂
  exact ⟨x, rfl⟩

/-- The second corner of the mirror image. -/
theorem mirror_flip_corner : h.mirror.flip.corner = M'.rot h.flip.corner := by
  refine (h.mirror.flip.eq_corner ?_).symm
  change M.rot⁻¹ (ι (M'.rot h.flip.corner)) = M.flip d
  rw [← h.flip.rot_erased]
  exact M.rot.symm_apply_apply _

/-- The faces of the mirror images are the faces. -/
theorem mirror_faceMap (f : F) : h.mirror.faceMap f = h.faceMap f := by
  obtain ⟨x, rfl⟩ := h.mirror.exists_face_apply_eq f
  refine (h.mirror.faceMap_face x).trans ((h.faceMap_face _).symm.trans ?_)
  exact congrArg (fun y => h.faceMap (M.face y)) (h.flip_apply x)

/-- The first sides of the mirror images. -/
theorem mirrorBase_faceMap {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    (hbase : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → base.1 f = ι (base'.1 (h.faceMap f)))
    {g : F} (hg : g ≠ M.face d) (hg' : g ≠ M.face (M.flip d)) :
    (StringNet.mirrorBase M base).1 g =
      ι ((StringNet.mirrorBase M' base').1 (h.mirror.faceMap g)) := by
  have hf : h.faceMap g ≠ M'.face h.flip.corner := fun e => by
    rw [← h.faceMap_erased, h.faceMap_eq_iff] at e
    exact e.elim hg fun e => e.1.elim hg hg'
  obtain ⟨g', h₁, h₂, h₃, -, h₅⟩ := h.mirrorBase_eq hbase hf
  obtain rfl : g' = g := ((h.faceMap_eq_iff _ _).1 h₁).elim id fun e => (e.1.elim h₂ h₃).elim
  rw [h₅, h.mirror_faceMap]

end CombinatorialMapB.IsEdgeErasure

namespace TuraevViro.BoundaryPiece

open Function CombinatorialMapB StringNet

variable {M : CombinatorialThreeManifold} {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {N : CombinatorialMapB D V E F} {N' : CombinatorialMapB D' V' E' F'} {ι : D → D'} {d : D'}

/-- The first side of a face lies on the first side of its free 2-cell. -/
theorem side_base (P : BoundaryPiece M N) (b : M.FirstSides) (f : F) :
    (P.side ((P.base b).1 f)).1 = M.firstSide b (P.face f).1 :=
  (P.exists_base b f).choose_spec.2

/-- The first sides of the faces are determined by those of their free 2-cells. -/
theorem base_eq_of_side (P : BoundaryPiece M N) {b : M.FirstSides}
    {s : {s : F → D // ∀ f, N.face (s f) = f}}
    (h : ∀ f, (P.side (s.1 f)).1 = M.firstSide b (P.face f).1) : P.base b = s :=
  Subtype.ext (funext fun f => P.injective (Subtype.ext ((P.side_base b f).trans (h f).symm)))

variable (P : BoundaryPiece M N) (h : N'.IsEdgeErasure N ι d)
  (hP : ∀ a b, M.toCellGluing.vertexOf (P.side a).1 = M.toCellGluing.vertexOf (P.side b).1 →
    N.vert a = N.vert b)

/-- An old side on the manifold with the new edge. -/
noncomputable def old (e : Σ q, M.Dart q) : Σ q, (P.cutManifold h hP).Dart q :=
  M.oldSide _ (P.not_isInterior_cutLeft h) (P.face_cutLeft h) (P.vert_cutLeft_ne h hP) e

/-- A new side on the manifold with the new edge. -/
noncomputable def new (i : Bool) : Σ q, (P.cutManifold h hP).Dart q :=
  M.newSide _ (P.not_isInterior_cutLeft h) (P.face_cutLeft h) (P.vert_cutLeft_ne h hP) i

/-- The 2-cell from which a 2-cell of the manifold with the new edge comes. -/
noncomputable def faceMap (i : Σ q, (P.cutManifold h hP).Face q) : Σ q, M.Face q :=
  M.cutFaceMap _ (P.not_isInterior_cutLeft h) (P.face_cutLeft h) (P.vert_cutLeft_ne h hP) i

/-- The 2-cell of the cut is that of the cut face. -/
theorem faceOf_cutLeft : M.toCellGluing.faceOf ⟨P.cutCell h, P.cutLeft h⟩ =
    (P.face (N.face h.corner)).1 :=
  (P.face_apply h.corner).symm

/-- The free 2-cells of the finer surface come from those of the coarser one. -/
theorem faceMap_cut_face (f : F') :
    P.faceMap h hP ((P.cut h hP).face f).1 = (P.face (h.faceMap f)).1 := by
  obtain ⟨a, rfl⟩ := h.exists_face_apply_eq f
  rw [BoundaryPiece.face_apply, h.faceMap_face, P.face_apply]
  refine Eq.trans (congrArg (fun e => P.faceMap h hP ((P.cutManifold h hP).toCellGluing.faceOf e))
    (P.cutSide_dartEquiv h hP (Sum.inl a))) ?_
  exact M.cutFaceMap_faceOf _ _ _ _ _

variable {o : M.EdgeOrientation} {b : M.FirstSides} {o' : (P.cutManifold h hP).EdgeOrientation}
  {b' : (P.cutManifold h hP).FirstSides}

/-- The cut 2-cell begins at the second corner. -/
theorem firstSide_cut (hb : (P.base b).1 (N.face h.corner) = h.flip.corner) :
    M.firstSide b (M.toCellGluing.faceOf ⟨P.cutCell h, P.cutLeft h⟩) =
      ⟨P.cutCell h, P.cutRight h⟩ := by
  rw [P.faceOf_cutLeft h, ← P.side_base, hb, P.side_flip_corner]

variable (H : M.CutChoices _ (P.not_isInterior_cutLeft h) (P.face_cutLeft h)
  (P.vert_cutLeft_ne h hP) o b o' b')
include H

/-- The orientation of the edges of the finer surface. -/
theorem orientation_cut {q : Orientation N'} (hq : ∀ x, (P.orientation o).1 x = q.1 (ι x))
    (hd : o'.1 (P.new h hP false) = q.1 d) : (P.cut h hP).orientation o' = q := by
  refine Subtype.ext (funext fun e => ?_)
  obtain ⟨z, rfl⟩ := h.dartEquiv.surjective e
  refine (congrArg o'.1 (P.cutSide_dartEquiv h hP z)).trans ?_
  rcases z with a | (_ | _)
  · exact (H.orientation_eq _).trans (hq a)
  · exact hd
  · refine Eq.trans ?_ ((congrArg not hd).trans (q.2 d).symm)
    exact (congrArg o'.1 (P.flip_cutDart h hP (Sum.inr false)).symm).trans (o'.2.1 _)

/-- The first sides of the finer surface. -/
theorem base_cut {s : {s : F' → D' // ∀ f, N'.face (s f) = f}}
    (hs : ∀ f, f ≠ N'.face d → f ≠ N'.face (N'.flip d) →
      s.1 f = ι ((P.base b).1 (h.faceMap f)))
    (hn : (P.cutManifold h hP).firstSide b' ((P.cutManifold h hP).toCellGluing.faceOf
      (P.new h hP false)) = ((P.cut h hP).side (s.1 (N'.face d))).1)
    (hn' : (P.cutManifold h hP).firstSide b' ((P.cutManifold h hP).toCellGluing.faceOf
      (P.new h hP true)) = ((P.cut h hP).side (s.1 (N'.face (N'.flip d)))).1) :
    (P.cut h hP).base b' = s := by
  refine base_eq_of_side _ fun f => ?_
  by_cases h₁ : f = N'.face d
  · subst h₁
    rw [BoundaryPiece.face_apply, ← hn]
    exact congrArg (fun e => (P.cutManifold h hP).firstSide b'
      ((P.cutManifold h hP).toCellGluing.faceOf e)) (P.cutSide_dartEquiv h hP (Sum.inr false)).symm
  by_cases h₂ : f = N'.face (N'.flip d)
  · subst h₂
    rw [BoundaryPiece.face_apply, ← hn']
    exact congrArg (fun e => (P.cutManifold h hP).firstSide b'
      ((P.cutManifold h hP).toCellGluing.faceOf e)) (P.cutSide_dartEquiv h hP (Sum.inr true)).symm
  have hf : P.faceMap h hP ((P.cut h hP).face f).1 ≠
      M.toCellGluing.faceOf ⟨P.cutCell h, P.cutLeft h⟩ := fun e => by
    rw [faceMap_cut_face, faceOf_cutLeft] at e
    have e' := P.face_injective (Subtype.ext e)
    rw [h.face_corner, ← h.faceMap_erased, h.faceMap_eq_iff] at e'
    exact e'.elim h₁ fun e => e.1.elim h₁ h₂
  rw [hs f h₁ h₂]
  refine (P.cutSide_dartEquiv h hP (Sum.inl _)).trans (Eq.trans ?_ (H.firstSide_eq _ hf).symm)
  refine congrArg (P.old h hP) ((P.side_base b _).trans (congrArg _ ?_))
  exact (P.faceMap_cut_face h hP f).symm

section Keep

variable {D₂ V₂ E₂ F₂ : Type} [Finite D₂] {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (Q : BoundaryPiece M N₂) (hQ : ∀ a b, P.side a ≠ Q.side b)

omit H in
/-- The free 2-cells of another surface stay the same. -/
theorem faceMap_keep_face (f : F₂) :
    P.faceMap h hP ((P.keep h hP Q hQ).face f).1 = (Q.face f).1 := by
  obtain ⟨a, rfl⟩ := N₂.face_surjective f
  rw [BoundaryPiece.face_apply, Q.face_apply]
  exact M.cutFaceMap_faceOf _ _ _ _ _

omit H in
include hQ in
/-- Different surfaces have different free 2-cells. -/
theorem face_ne (f : F) (f₂ : F₂) : Q.face f₂ ≠ P.face f := fun e => by
  obtain ⟨a, rfl⟩ := N.face_surjective f
  obtain ⟨a₂, rfl⟩ := N₂.face_surjective f₂
  have e' := congrArg Subtype.val e
  rw [P.face_apply, Q.face_apply] at e'
  obtain ⟨j, hj⟩ := M.exists_step_iterate_of_faceOf_eq e'
  rw [Q.step_iterate] at hj
  exact hQ _ _ (Subtype.ext hj.symm)

/-- The orientation of the edges of another surface stays the same. -/
theorem orientation_keep : (P.keep h hP Q hQ).orientation o' = Q.orientation o :=
  Subtype.ext (funext fun _ => H.orientation_eq _)

/-- The first sides of another surface stay the same. -/
theorem base_keep : (P.keep h hP Q hQ).base b' = Q.base b := by
  refine base_eq_of_side _ fun f => ?_
  have hf : P.faceMap h hP ((P.keep h hP Q hQ).face f).1 ≠
      M.toCellGluing.faceOf ⟨P.cutCell h, P.cutLeft h⟩ := fun e => by
    rw [faceMap_keep_face, faceOf_cutLeft] at e
    exact P.face_ne Q hQ _ _ (Subtype.ext e)
  refine Eq.trans ?_ (H.firstSide_eq _ hf).symm
  refine congrArg (P.old h hP) ((Q.side_base b _).trans (congrArg _ ?_))
  exact (P.faceMap_keep_face h hP Q hQ f).symm

end Keep

end TuraevViro.BoundaryPiece

namespace TuraevViro.CombinatorialCobordism

open CombinatorialMapB StringNet

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D' V' E' F' : Type} [Finite D₁] [Finite D₂] [Finite D']
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N' : CombinatorialMapB D' V' E' F'} {W : CombinatorialCobordism N₁ N₂}
  {o : W.manifold.EdgeOrientation} {b : W.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}}
  {o₂ : Orientation N₂} {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  {o' : Orientation N'} {b' : {s : F' → D' // ∀ f, N'.face (s f) = f}} {d : D'}

/-- The second surface with the new edge. -/
theorem target_cutTarget (W : CombinatorialCobordism N₁ N₂) {ι : D₂ → D'}
    (h : N'.IsEdgeErasure N₂ ι d) :
    (W.cutTarget h).target = W.target.cut h fun _ _ => W.vert_eq_of_target :=
  Subtype.ext (funext (W.cutTargetSide_inr h))

/-- The first surface with the new edge. -/
theorem source_cutSource (W : CombinatorialCobordism N₁ N₂) {ι : D₁ → D'}
    (h : N'.IsEdgeErasure N₁ ι d) :
    (W.cutSource h).source = W.source.cut h.mirror fun _ _ => W.vert_eq_of_source :=
  Subtype.ext (funext (W.cutSourceSide_inl h))

/-- The choices extend to the cobordism with an edge on the second surface. -/
theorem exists_restricts_cutTarget {ι : D₂ → D'} (hW : W.Restricts o b o₁ b₁ o₂ b₂)
    (h : N'.IsEdgeErasure N₂ ι d) (ho : ∀ x, o₂.1 x = o'.1 (ι x))
    (hd : b'.1 (N'.face d) = d) (hd' : b'.1 (N'.face (N'.flip d)) = N'.flip d)
    (hbase : ∀ f, ι (b₂.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
      b'.1 (N'.face (ι (b₂.1 f))) = ι (b₂.1 f)) :
    ∃ (q : (W.cutTarget h).manifold.EdgeOrientation) (s : (W.cutTarget h).manifold.FirstSides),
      W.manifold.CutChoices (W.target.cutCell h) (W.target.not_isInterior_cutLeft h)
        (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target)
        o b q s ∧ (W.cutTarget h).Restricts q s o₁ b₁ o' b' := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
  have hc : EraseCompatible N' N₂ ι d o' (W.target.orientation o) b'.1 (W.target.base b).1 :=
    ⟨h, ho, hd, hd', (W.target.base b).2, hbase⟩
  have hb : (W.target.base b).1 (N₂.face h.corner) = h.flip.corner := h.injective (by
    rw [h.face_corner, ← h.faceMap_erased, ← h.faceStep_erased]
    exact hc.new_faceMap)
  obtain ⟨q, s, H, hq, hs⟩ := W.manifold.exists_cutChoices _ (W.target.not_isInterior_cutLeft h)
    (W.target.face_cutLeft h) (W.target.vert_cutLeft_ne h fun _ _ => W.vert_eq_of_target) o
    (W.target.firstSide_cut h hb) (o'.1 d) Sum.inr fun _ => rfl
  refine ⟨q, s, H, ?_, ?_, ?_, ?_⟩
  · exact Subtype.ext (congrArg Subtype.val
      (W.target.orientation_keep h _ H W.source W.target_side_ne))
  · exact Subtype.ext (congrArg (fun s f => N₁.rot⁻¹ (s.1 f))
      (W.target.base_keep h _ H W.source W.target_side_ne))
  · rw [target_cutTarget]
    exact W.target.orientation_cut h _ H ho hq
  · rw [target_cutTarget]
    refine W.target.base_cut h _ H (fun f h₁ h₂ => ?_) ?_ ?_
    · have hf := (hbase (h.faceMap f)).resolve_left (hc.not_new_faceMap f h₁ h₂)
      rwa [hc.face_base'_faceMap f h₁ h₂] at hf
    · rw [hd]
      exact (hs false).trans (W.target.cutSide_dartEquiv h _ (Sum.inr false)).symm
    · rw [hd']
      exact (hs true).trans (W.target.cutSide_dartEquiv h _ (Sum.inr true)).symm

/-- The choices extend to the cobordism with an edge on the first surface. -/
theorem exists_restricts_cutSource {ι : D₁ → D'} (hW : W.Restricts o b o₁ b₁ o₂ b₂)
    (h : N'.IsEdgeErasure N₁ ι d) (ho : ∀ x, o₁.1 x = o'.1 (ι x))
    (hd : b'.1 (N'.face d) = d) (hd' : b'.1 (N'.face (N'.flip d)) = N'.flip d)
    (hbase : ∀ f, ι (b₁.1 f) = (N'.rot⁻¹ * N'.flip) d ∨
      b'.1 (N'.face (ι (b₁.1 f))) = ι (b₁.1 f)) :
    ∃ (q : (W.cutSource h).manifold.EdgeOrientation) (s : (W.cutSource h).manifold.FirstSides),
      W.manifold.CutChoices (W.source.cutCell h.mirror) (W.source.not_isInterior_cutLeft h.mirror)
        (W.source.face_cutLeft h.mirror)
        (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source) o b q s ∧
      (W.cutSource h).Restricts q s o' b' o₂ b₂ := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hW
  have hc : EraseCompatible N' N₁ ι d o' (W.sourceOrientation o) b'.1 (W.sourceBase b).1 :=
    ⟨h, ho, hd, hd', (W.sourceBase b).2, hbase⟩
  have hb : (W.source.base b).1 (N₁.mirror.face h.mirror.corner) = h.mirror.flip.corner := by
    rw [← W.mirrorBase_sourceBase, h.mirror.face_corner, h.mirror_flip_corner]
    refine congrArg N₁.rot (h.injective (Eq.trans ?_ (hc.new_faceMap.trans h.faceStep_erased)))
    rw [h.faceMap_erased]
    refine congrArg (fun f => ι ((W.sourceBase b).1 f)) ((N₁.face_eq_iff _ _).2 ⟨1, ?_⟩)
    rw [zpow_one, Equiv.Perm.mul_apply, N₁.flip_flip]
    exact N₁.rot.symm_apply_apply _
  obtain ⟨q, s, H, hq, hs⟩ := W.manifold.exists_cutChoices _
    (W.source.not_isInterior_cutLeft h.mirror) (W.source.face_cutLeft h.mirror)
    (W.source.vert_cutLeft_ne h.mirror fun _ _ => W.vert_eq_of_source) o
    (W.source.firstSide_cut h.mirror hb) (o'.1 d) (fun i => ((W.source.cutManifold h.mirror
      fun _ _ => W.vert_eq_of_source).toCellGluing.step (W.source.new h.mirror _ i)).2)
    fun i => (W.manifold.cutFace _ _ _ _).faceOf_step (W.manifold.newSide _ _ _ _ i)
  have hs' (i : Bool) : (W.source.cutManifold h.mirror fun _ _ => W.vert_eq_of_source).firstSide s
      ((W.source.cutManifold h.mirror _).toCellGluing.faceOf (W.source.new h.mirror _ i)) =
      ((W.source.cut h.mirror fun _ _ => W.vert_eq_of_source).side
        (N'.rot (N'.flip (h.mirror.dartEquiv (Sum.inr i))))).1 :=
    (hs i).trans (Eq.trans (congrArg (W.source.cutManifold h.mirror _).toCellGluing.step
      (W.source.cutSide_dartEquiv h.mirror _ (Sum.inr i)).symm)
      ((W.source.cut h.mirror fun _ _ => W.vert_eq_of_source).step _).symm)
  refine ⟨q, s, H, ?_, ?_, ?_, ?_⟩
  · have := W.source.orientation_cut h.mirror (fun _ _ => W.vert_eq_of_source) H
      (q := mirrorOrientation N' o') ho hq
    rw [← W.source_cutSource h] at this
    exact Subtype.ext (congrArg Subtype.val this)
  · have := W.source.base_cut h.mirror (fun _ _ => W.vert_eq_of_source) H
      (s := mirrorBase N' b') (fun f h₁ h₂ => ?_) ?_ ?_
    · rw [← W.source_cutSource h] at this
      refine Subtype.ext (funext fun f => ?_)
      exact (congrArg (fun s => N'.rot⁻¹ (s.1 f)) this).trans (N'.rot.symm_apply_apply _)
    · refine (h.mirrorBase_faceMap (base := b') (base' := W.sourceBase b) (fun f h₁ h₂ => ?_)
        (fun e => h₂ (e.trans (congrArg N'.face (N'.flip_flip d).symm))) h₁).trans
        (congrArg ι (congrFun (W.mirrorBase_sourceBase b) _))
      have hf := (hbase (h.faceMap f)).resolve_left (hc.not_new_faceMap f h₁ h₂)
      rwa [hc.face_base'_faceMap f h₁ h₂] at hf
    · refine (hs' false).trans (congrArg (fun x => ((W.source.cut h.mirror _).side x).1) ?_)
      exact congrArg N'.rot hd'.symm
    · refine (hs' true).trans (congrArg (fun x => ((W.source.cut h.mirror _).side x).1) ?_)
      refine congrArg N'.rot (Eq.trans (N'.flip_flip d) (Eq.trans hd.symm ?_))
      exact congrArg (fun x => b'.1 (N'.face x)) (N'.flip_flip d).symm
  · exact W.source.orientation_keep h.mirror _ H W.target fun a b => (W.target_side_ne b a).symm
  · exact W.source.base_keep h.mirror _ H W.target fun a b => (W.target_side_ne b a).symm

end TuraevViro.CombinatorialCobordism
