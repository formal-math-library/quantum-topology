/-
Surfaces with a new vertex on the boundary of a combinatorial 3-manifold.
-/
import Canon.Lemmas.CombinatorialMap.EdgeSubdivision
import Canon.Lemmas.TuraevViro.CylinderCells.CutEdges
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorCongr
import Canon.Lemmas.TuraevViro.CylinderCells.Subdivision.Edges

/-!
# Cut edges on the surfaces of a cobordism

When an edge on the boundary of a combinatorial cobordism is cut in two by a new vertex, it is cut
on the surface on which it lies. Choices on the cobordism and on its surfaces correspond to those
without the new vertex, and the edges in the interior stay the same.

## Main results

* `TuraevViro.CombinatorialThreeManifold.IsSubdivision.cutSides_side`: the sides along an edge of a
  surface.
* `TuraevViro.CombinatorialCobordism.Restricts.of_cut`: the choices.
* `TuraevViro.CombinatorialCobordism.exists_interiorEdge`: the edges in the interior.
-/

open Function

namespace CombinatorialMapB

/-- The face of a dart, seen from the other side. -/
theorem mirror_face_rot {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (x : D) :
    N.mirror.face (N.rot x) = N.face x :=
  (N.face_flip_eq _).trans (congrArg N.face (N.rot.symm_apply_apply _))

namespace IsSubdivision

/-- A map is a subdivision of itself. -/
theorem refl {D V E F : Type} [Finite D]
    (M : CombinatorialMapB D V E F) : M.IsSubdivision M id where
  injective := Function.injective_id
  rot_apply _ := rfl
  rot_rot y hy := absurd ⟨y, rfl⟩ hy
  rot_ne y hy := absurd ⟨y, rfl⟩ hy
  flip_mem y hy := absurd ⟨y, rfl⟩ hy
  flip_apply _ _ := rfl
  flip_apply_of_notMem _ hx := absurd ⟨_, rfl⟩ hx

variable {D V E F D' V' E' F' : Type} [Finite D] [Finite D'] {N : CombinatorialMapB D V E F}
  {N' : CombinatorialMapB D' V' E' F'} {κ : D' → D} (h : N.IsSubdivision N' κ)
include h

/-- Orientations that agree on old darts are equal. -/
theorem orientation_ext {o o' : StringNet.Orientation N} (ho : ∀ x, o.1 (κ x) = o'.1 (κ x)) :
    o = o' := by
  refine Subtype.ext (funext fun y => ?_)
  by_cases hy : y ∈ Set.range κ
  · obtain ⟨x, rfl⟩ := hy
    exact ho x
  · obtain ⟨x, hx⟩ := h.flip_mem y hy
    have h₁ := o.2 y
    have h₂ := o'.2 y
    rw [← hx] at h₁ h₂
    have h₃ := h₁.symm.trans ((ho x).trans h₂)
    simpa using h₃

/-- First sides that agree on the faces of old darts are equal. -/
theorem base_ext {s t : {s : F → D // ∀ f, N.face (s f) = f}}
    {s' : {s : F' → D' // ∀ f, N'.face (s f) = f}}
    (hs : ∀ f, s.1 (N.face (κ (s'.1 f))) = t.1 (N.face (κ (s'.1 f)))) : s = t := by
  refine Subtype.ext (funext fun f => ?_)
  obtain ⟨x, rfl⟩ := h.exists_face_eq f
  rw [(h.face_eq_iff _ _).1 (s'.2 (N'.face x)).symm]
  exact hs _

end IsSubdivision

end CombinatorialMapB

namespace TuraevViro

open StringNet

namespace CombinatorialThreeManifold.IsSubdivision

section Pieces

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} (h : M.IsSubdivision M' σ ι) {D V E F D' V' E' F' : Type}
  [Finite D] [Finite D'] {N : CombinatorialMapB D V E F} {N' : CombinatorialMapB D' V' E' F'}
  {κ : D' → D} (hN : N.IsSubdivision N' κ) {P : BoundaryPiece M N} {P' : BoundaryPiece M' N'}
  (hP : ∀ d, (P.side (κ d)).1 = Sigma.map σ ι (P'.side d).1)
include h hN hP

/-- An edge of a surface on the boundary is cut exactly when the edge below it is. -/
theorem flip_side_mem_range_iff (x : D') :
    M.toCellGluing.flip (Sigma.map σ ι (P'.side x).1) ∈ Set.range (Sigma.map σ ι) ↔
      N.flip (κ x) ∈ Set.range κ := by
  have hstep : (P.side ((N.rot⁻¹ * N.flip) (κ x))).1 =
      M.toCellGluing.step (Sigma.map σ ι (P'.side x).1) := by rw [← hP, P.step]
  constructor
  · intro hx
    by_contra hc
    refine hN.faceStep_notMem hc ⟨(N'.rot⁻¹ * N'.flip) x, P.injective (Subtype.ext ?_)⟩
    rw [hP, hstep, P'.step]
    exact congrArg (Sigma.mk _) ((h.sphere _).faceStep_apply (mem_range_iff.1 hx))
  · intro hx
    by_contra hc
    refine (h.sphere _).faceStep_notMem (mt mem_range_iff.2 hc) (mem_range_iff.1 ?_)
    refine ⟨(P'.side ((N'.rot⁻¹ * N'.flip) x)).1, ?_⟩
    rw [← hP, hN.faceStep_apply hx, hstep]
    rfl

/-- The sides of the manifold on a side of a surface on the boundary. -/
theorem cutSides_side (x : D') : M.cutSides σ ι (P'.side x).1 =
    (StringNet.sides N (isCutSide N κ x) (κ x)).map fun y => (P.side y).1 := by
  by_cases hx : N.flip (κ x) ∈ Set.range κ
  · rw [cutSides_of_mem ((h.flip_side_mem_range_iff hN hP x).2 hx),
      (isCutSide_eq_false_iff x).2 hx, ← hP]
    rfl
  · have hc : isCutSide (M.sphere (σ (P'.side x).1.1)) (ι _) (P'.side x).1.2 = true :=
      (isCutSide_eq_true_iff _).2 (mt mem_range_iff.2 (mt (h.flip_side_mem_range_iff hN hP x).1 hx))
    rw [cutSides, hc, (isCutSide_eq_true_iff x).2 hx]
    have hstep : (P.side ((N.rot⁻¹ * N.flip) (κ x))).1 =
      M.toCellGluing.step (Sigma.map σ ι (P'.side x).1) := by rw [← hP, P.step]
    exact congrArg₂ (fun y z => [y, z]) (hP x).symm hstep.symm

omit h hN in
/-- The first sides of the faces of a surface with cut edges. -/
theorem base_apply {b : M.FirstSides} {b' : M'.FirstSides}
    (hb : ∀ i, M.firstSide b (M.toCellGluing.faceOf (Sigma.map σ ι (M'.firstSide b' i))) =
      Sigma.map σ ι (M'.firstSide b' i)) (f : F') :
    (P.base b).1 (N.face (κ ((P'.base b').1 f))) = κ ((P'.base b').1 f) := by
  refine P.injective (Subtype.ext ((P.exists_base b _).choose_spec.2.trans ?_))
  have hf : (P'.side ((P'.base b').1 f)).1 = M'.firstSide b' (P'.face f).1 :=
    (P'.exists_base b' f).choose_spec.2
  rw [P.face_apply, hP, hf]
  exact hb _

end Pieces

variable {M M' : CombinatorialThreeManifold} {σ : M'.Cell ≃ M.Cell}
  {ι : ∀ p, M'.Dart p → M.Dart (σ p)} (h : M.IsSubdivision M' σ ι)
include h

/-- The second half of a side along an edge is free exactly when the side is. -/
theorem isInterior_flip_flip (x : Σ p, M'.Dart p) :
    M.toCellGluing.IsInterior (M.toCellGluing.flip (Sigma.map σ ι (M'.toCellGluing.flip x))) ↔
      M'.toCellGluing.IsInterior x := by
  rw [← h.step_symm_apply_step, M.isInterior_step_symm, h.isInterior_iff, M'.isInterior_step]

/-- The halves of an edge lie on the boundary exactly when the edge does. -/
theorem isBoundaryEdge_edgeOf_iff (x : Σ p, M'.Dart p) :
    M.toCellGluing.IsBoundaryEdge (M.toCellGluing.edgeOf (Sigma.map σ ι x)) ↔
      M'.toCellGluing.IsBoundaryEdge (M'.toCellGluing.edgeOf x) := by
  obtain ⟨o'⟩ := M'.nonempty_edgeOrientation
  constructor
  · rintro ⟨y, hy, hyx⟩
    by_cases hr : y ∈ Set.range (Sigma.map σ ι)
    · obtain ⟨d, rfl⟩ := hr
      exact ⟨d, mt (h.isInterior_iff d).2 hy, ((h.edgeOf_eq_iff o' _ _).1 hyx).1⟩
    · obtain ⟨d, hd⟩ := h.flip_mem hr
      obtain rfl : y = M.toCellGluing.flip (Sigma.map σ ι d) := by rw [hd, M.flip_flip']
      rw [M.edgeOf_flip] at hyx
      refine ⟨M'.toCellGluing.flip d, mt (h.isInterior_flip_flip _).2 ?_, ?_⟩
      · rwa [M'.flip_flip']
      · rw [M'.edgeOf_flip]
        exact ((h.edgeOf_eq_iff o' _ _).1 hyx).1
  · rintro ⟨d, hd, hdx⟩
    by_cases ho : o'.1 d = o'.1 x
    · exact ⟨_, mt (h.isInterior_iff d).1 hd, (h.edgeOf_eq_iff o' _ _).2 ⟨hdx, fun _ => ho⟩⟩
    · refine ⟨_, mt (h.isInterior_flip_flip d).1 hd, ?_⟩
      rw [M.edgeOf_flip]
      refine (h.edgeOf_eq_iff o' _ _).2 ⟨(M'.edgeOf_flip d).trans hdx, fun _ => ?_⟩
      rw [o'.2.1]
      exact (Bool.not_eq_eq_eq_not.1 (Bool.eq_not.2 ho).symm).symm

end CombinatorialThreeManifold.IsSubdivision

namespace CombinatorialCobordism

open CombinatorialThreeManifold

/-- The first side of a face of the first surface, seen from the other side. -/
theorem source_base_apply {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
    {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
    {M : CombinatorialCobordism N₁ N₂} {b : M.manifold.FirstSides}
    {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} (h : M.sourceBase b = b₁) (f : F₁) :
    (M.source.base b).1 f = N₁.rot (b₁.1 f) := by
  rw [← h]
  exact (N₁.rot.apply_symm_apply _).symm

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

include hrot hκ₁ in
/-- The free 2-cells of the faces of the first surface. -/
theorem faceEquiv_source_face (hb₁' : M'.sourceBase b' = b₁') (f : F₁') :
    h.faceEquiv b' (M'.source.face f).1 = (M.source.face (N₁.face (κ₁ (b₁'.1 f)))).1 := by
  conv_lhs => rw [← (M'.source.base b').2 f, source_base_apply hb₁']
  rw [M'.source.face_apply, h.faceEquiv_faceOf, ← hκ₁, ← M.source.face_apply, hrot,
    N₁.mirror_face_rot]

include hκ₂ in
/-- The free 2-cells of the faces of the second surface. -/
theorem faceEquiv_target_face (f : F₂') :
    h.faceEquiv b' (M'.target.face f).1 = (M.target.face (N₂.face (κ₂ (b₂'.1 f)))).1 := by
  conv_lhs => rw [← b₂'.2 f]
  rw [M'.target.face_apply, h.faceEquiv_faceOf, ← hκ₂, ← M.target.face_apply]

variable (hN₁ : N₁.IsSubdivision N₁' κ₁) (hN₂ : N₂.IsSubdivision N₂' κ₂)
  (ho : ∀ x, o.1 (Sigma.map σ ι x) = o'.1 x)

include hN₁ hN₂ hκ₁ hκ₂ ho hb in
/-- Corresponding choices on the two manifolds give corresponding choices on the surfaces. -/
theorem Restricts.of_cut (hR' : M'.Restricts o' b' o₁' b₁' o₂' b₂')
    (ho₁ : ∀ x, o₁'.1 x = o₁.1 (κ₁ x)) (hb₁ : ∀ f, b₁.1 (N₁.face (κ₁ (b₁'.1 f))) = κ₁ (b₁'.1 f))
    (ho₂ : ∀ x, o₂'.1 x = o₂.1 (κ₂ x)) (hb₂ : ∀ f, b₂.1 (N₂.face (κ₂ (b₂'.1 f))) = κ₂ (b₂'.1 f)) :
    M.Restricts o b o₁ b₁ o₂ b₂ where
  sourceOrientation_eq := hN₁.orientation_ext fun x => by
    rw [← ho₁, ← hR'.sourceOrientation_eq]
    exact (congrArg o.1 (hκ₁ x)).trans (ho _)
  sourceBase_eq := hN₁.base_ext (s' := b₁') fun f => by
    have h₁ := IsSubdivision.base_apply (P := M.source)
      (P' := M'.source) hκ₁ hb f
    rw [source_base_apply hR'.sourceBase_eq, hN₁.rot_apply, N₁.mirror_face_rot] at h₁
    rw [hb₁]
    exact (congrArg N₁.rot.symm h₁).trans (N₁.rot.symm_apply_apply _)
  targetOrientation_eq := hN₂.orientation_ext fun x => by
    rw [← ho₂, ← hR'.targetOrientation_eq]
    exact (congrArg o.1 (hκ₂ x)).trans (ho _)
  targetBase_eq := hN₂.base_ext (s' := b₂') fun f => by
    rw [hb₂, ← hR'.targetBase_eq]
    exact IsSubdivision.base_apply hκ₂ hb f

/-- The edges in the interior when an edge on the boundary is cut. -/
theorem exists_interiorEdge (h : M.manifold.IsSubdivision M'.manifold σ ι)
    {e₀ : M'.manifold.toCellGluing.MEdge}
    (hc : ∀ x, M.manifold.toCellGluing.flip (Sigma.map σ ι x) ∉ Set.range (Sigma.map σ ι) ↔
      M'.manifold.toCellGluing.edgeOf x = e₀) (he₀ : M'.manifold.toCellGluing.IsBoundaryEdge e₀)
    {A : Type*} {v' : A → M'.manifold.toCellGluing.MEdge}
    (hbij : Bijective (Sum.elim (fun e => (M'.source.edge e).1)
      (Sum.elim v' fun e => (M'.target.edge e).1)))
    (hv' : ∀ a, ¬ M'.manifold.toCellGluing.IsBoundaryEdge (v' a)) :
    ∃ v : A → M.manifold.toCellGluing.MEdge,
      Bijective (Sum.elim (fun e => (M.source.edge e).1)
        (Sum.elim v fun e => (M.target.edge e).1)) ∧
      (∀ a, ¬ M.manifold.toCellGluing.IsBoundaryEdge (v a)) ∧
      ∀ a, ∃ x, M'.manifold.toCellGluing.edgeOf x = v' a ∧
        M.manifold.toCellGluing.edgeOf (Sigma.map σ ι x) = v a := by
  obtain ⟨o'⟩ := M'.manifold.nonempty_edgeOrientation
  choose x hx using fun a => M'.manifold.edgeOf_surjective (v' a)
  have hv : ∀ a, ¬ M.manifold.toCellGluing.IsBoundaryEdge
      (M.manifold.toCellGluing.edgeOf (Sigma.map σ ι (x a))) := fun a => by
    rw [h.isBoundaryEdge_edgeOf_iff, hx]
    exact hv' a
  refine ⟨fun a => M.manifold.toCellGluing.edgeOf (Sigma.map σ ι (x a)), ⟨?_, fun e => ?_⟩, hv,
    fun a => ⟨x a, hx a, rfl⟩⟩
  · have h₁ : ∀ e a, (M.source.edge e).1 ≠ M.manifold.toCellGluing.edgeOf (Sigma.map σ ι (x a)) :=
      fun e a h' => hv a (h' ▸ (M.source.edge e).2)
    have h₂ : ∀ e a, (M.target.edge e).1 ≠ M.manifold.toCellGluing.edgeOf (Sigma.map σ ι (x a)) :=
      fun e a h' => hv a (h' ▸ (M.target.edge e).2)
    rintro (a | a | a) (b | b | b) hab
    · exact congrArg _ (Sum.inl_injective
        (M.bijective_edge.1 (a₁ := .inl a) (a₂ := .inl b) (Subtype.ext hab)))
    · exact absurd hab (h₁ a b)
    · exact absurd (M.bijective_edge.1 (a₁ := .inl a) (a₂ := .inr b) (Subtype.ext hab)) (by simp)
    · exact absurd hab.symm (h₁ b a)
    · have hab' := ((h.edgeOf_eq_iff o' _ _).1 hab).1
      rw [hx, hx] at hab'
      have := hbij.1 (a₁ := .inr (.inl a)) (a₂ := .inr (.inl b)) hab'
      simp_all
    · exact absurd hab.symm (h₂ b a)
    · exact absurd (M.bijective_edge.1 (a₁ := .inr a) (a₂ := .inl b) (Subtype.ext hab)) (by simp)
    · exact absurd hab (h₂ a b)
    · exact congrArg (fun e => Sum.inr (Sum.inr e)) (Sum.inr_injective
        (M.bijective_edge.1 (a₁ := .inr a) (a₂ := .inr b) (Subtype.ext hab)))
  · by_cases he : M.manifold.toCellGluing.IsBoundaryEdge e
    · obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := M.isBoundaryEdge_iff.1 he
      · exact ⟨.inl a, rfl⟩
      · exact ⟨.inr (.inr a), rfl⟩
    · obtain ⟨y, rfl⟩ := h.exists_edgeOf_eq e
      rw [h.isBoundaryEdge_edgeOf_iff] at he
      obtain ⟨a | a | a, ha⟩ := hbij.2 (M'.manifold.toCellGluing.edgeOf y)
      · exact absurd (ha ▸ (M'.source.edge a).2) he
      · refine ⟨.inr (.inl a), (h.edgeOf_eq_iff o' _ _).2 ⟨(hx a).trans ha, fun h' => ?_⟩⟩
        exact absurd (((hc _).1 h') ▸ he₀) ((hx a).symm ▸ hv' a)
      · exact absurd (ha ▸ (M'.target.edge a).2) he

end CombinatorialCobordism

end TuraevViro
