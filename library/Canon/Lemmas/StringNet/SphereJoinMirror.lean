/-
The evaluation on the mirror image of the sphere when two vertices are joined.
-/
import Canon.Lemmas.CombinatorialMap.ErasureCorner
import Canon.Lemmas.StringNet.SphereJoin

/-!
# Joined vertices on the mirror image of the sphere

The graph on the boundary of a 3-cell is evaluated on the mirror image of the boundary sphere. This
file states how the evaluation behaves when an edge is erased from the sphere, in terms of the
sphere itself.

## Main results

* `StringNet.graphEvaluation_mirror_joinFirst`, `graphEvaluation_mirror_joinLast`: the strand across
  the erased edge is the first or the last leg of both vertices.
-/

universe w v u t

namespace CombinatorialMapB.IsEdgeErasure

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  (h : M.IsEdgeErasure M' ι d)

/-- The face of the erased dart becomes the face of the corners. -/
theorem faceMap_erased : h.faceMap (M.face d) = M'.face h.flip.corner := by
  rw [← h.faceMap_face, ← h.faceStep_erased]
  exact congrArg _ ((M.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_right.2 .rfl))

/-- The face of the other erased dart becomes the face of the corners. -/
theorem faceMap_flip_erased : h.faceMap (M.face (M.flip d)) = M'.face h.flip.corner :=
  ((h.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)).trans h.faceMap_erased

variable {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- The mirror image of the first side comes after the erased dart exactly for the cut face. -/
theorem mirrorBase_eq_iff (hc : base'.1 (M'.face h.flip.corner) = h.flip.corner) (f : F') :
    ι ((StringNet.mirrorBase M' base').1 f) = (M.mirror.rot⁻¹ * M.mirror.flip) d ↔
      f = M'.face h.flip.corner := by
  change ι (M'.rot (base'.1 f)) = M.rot (M.flip d) ↔ _
  rw [h.flip.rot_erased, h.injective.eq_iff, M'.rot.apply_eq_iff_eq]
  exact ⟨fun hf => by rw [← hf, base'.2], fun hf => by rw [hf, hc]⟩

/-- The mirror images of the first sides of a face that is not cut. -/
theorem mirrorBase_eq (hbase : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) →
      base.1 f = ι (base'.1 (h.faceMap f))) {f : F'} (hf : f ≠ M'.face h.flip.corner) :
    ∃ g, h.faceMap g = f ∧ g ≠ M.face d ∧ g ≠ M.face (M.flip d) ∧
      M.mirror.face (ι ((StringNet.mirrorBase M' base').1 f)) = g ∧
      (StringNet.mirrorBase M base).1 g = ι ((StringNet.mirrorBase M' base').1 f) := by
  have h₁ : base'.1 f ≠ h.corner := fun e => hf (by rw [← h.face_corner, ← e, base'.2])
  have h₂ : base'.1 f ≠ h.flip.corner := fun e => hf (by rw [← e, base'.2])
  have hr : ι ((StringNet.mirrorBase M' base').1 f) = M.rot (ι (base'.1 f)) :=
    (h.rot_apply_of_ne h₁ h₂).symm
  have hm : h.faceMap (M.face (ι (base'.1 f))) = f := (h.faceMap_face _).trans (base'.2 f)
  have hd : M.face (ι (base'.1 f)) ≠ M.face d := fun e => hf (by
    rw [← hm, e, h.faceMap_erased])
  have hd' : M.face (ι (base'.1 f)) ≠ M.face (M.flip d) := fun e => hf (by
    rw [← hm, e, h.faceMap_flip_erased])
  refine ⟨_, hm, hd, hd', ?_, ?_⟩
  · rw [hr]
    refine (M.face_eq_iff _ _).2 ⟨1, ?_⟩
    rw [zpow_one, Equiv.Perm.mul_apply, M.flip_flip]
    exact M.rot.symm_apply_apply _
  · rw [hr]
    refine congrArg M.rot ((hbase _ hd hd').trans ?_)
    rw [hm]

end CombinatorialMapB.IsEdgeErasure

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat CombinatorialMapB

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}

/-- **The evaluation on the mirror image of the sphere when an edge is erased**, the strand across
it being the last leg of the two vertices at its ends. -/
theorem graphEvaluation_mirror_joinLast (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base.1 (M.face d) = d)
    (hd' : base.1 (M.face (M.flip d)) = M.flip d)
    (hc : base'.1 (M'.face h.flip.corner) = h.flip.corner)
    (hbase : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → base.1 f = ι (base'.1 (h.faceMap f)))
    {X : E → C} {X' : E' → C} (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    {A B : List (Bool × C)}
    (hA : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1 (M.face d) =
      A ++ [(!o.1 d, X (M.edge d))])
    (hB : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1
      (M.face (M.flip d)) = B ++ [(o.1 d, X (M.edge d))])
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶
      boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1 X' f}
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (A ++ [(!o.1 d, X (M.edge d))])}
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) (B ++ [(o.1 d, X (M.edge d))])}
    (h₁ : HEq φ₁ (ψ (M.face d))) (h₂ : HEq φ₂ (ψ (M.face (M.flip d))))
    (hnew : HEq (ψ' (M'.face h.flip.corner))
      (joinLastWords (o.1 d) (X (M.edge d)) A B φ₁ φ₂))
    (hold : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → HEq (ψ' (h.faceMap f)) (ψ f)) :
    graphEvaluation k M'.mirror hM'.mirror (mirrorOrientation M' o') (mirrorBase M' base') X' ψ' =
      graphEvaluation k M.mirror hM.mirror (mirrorOrientation M o) (mirrorBase M base) X ψ := by
  have e : M.mirror.face (M.mirror.flip d) = M.face d := congrArg M.face (M.flip_flip d)
  have hn := h.mirrorBase_eq_iff hc
  refine graphEvaluation_joinLast k hM.mirror hM'.mirror h.mirror ho (congrArg M.rot hd')
    ?_ (fun f => ?_) hX ((congrArg _ e).trans hA) hB
    (h₁.trans (congr_arg_heq ψ e.symm)) h₂ (fun f hf => ?_) fun f hf => ?_
  · refine congrArg M.rot ?_
    rw [e, hd]
    exact (M.flip_flip d).symm
  · by_cases hf : f = M'.face h.flip.corner
    · exact Or.inl ((hn f).2 hf)
    · obtain ⟨g, -, hg, -, hgf, hgb⟩ := h.mirrorBase_eq hbase hf
      refine Or.inr ⟨?_, ?_⟩
      · rw [hgf, e]
        exact hg
      · rw [hgf, hgb]
  · obtain rfl := (hn f).1 hf
    exact hnew
  · obtain ⟨g, hgf, hg, hg', hgm, -⟩ := h.mirrorBase_eq hbase (mt (hn f).2 hf)
    subst hgf
    exact (hold g hg hg').trans (congr_arg_heq ψ hgm.symm)

/-- **The evaluation on the mirror image of the sphere when an edge is erased**, the strand across
it being the first leg of the two vertices at its ends. -/
theorem graphEvaluation_mirror_joinFirst (hM : M.HasGenus 0) (hM' : M'.HasGenus 0)
    (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base.1 (M.face d) = (M.rot⁻¹ * M.flip) d)
    (hd' : base.1 (M.face (M.flip d)) = (M.rot⁻¹ * M.flip) (M.flip d))
    (hc : base'.1 (M'.face h.flip.corner) = h.flip.corner)
    (hbase : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → base.1 f = ι (base'.1 (h.faceMap f)))
    {X : E → C} {X' : E' → C} (hX : ∀ x, X' (M'.edge x) = X (M.edge (ι x)))
    {A B : List (Bool × C)}
    (hA : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1
      (M.face (M.flip d)) = (o.1 d, X (M.edge d)) :: A)
    (hB : faceLetters M.mirror (mirrorOrientation M o) X (mirrorBase M base).1 (M.face d) =
      (!o.1 d, X (M.edge d)) :: B)
    {ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M.mirror (mirrorOrientation M o) (mirrorBase M base).1 X f}
    {ψ' : ∀ f, 𝟙_ C ⟶
      boundaryWord M'.mirror (mirrorOrientation M' o') (mirrorBase M' base').1 X' f}
    {φ₁ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((o.1 d, X (M.edge d)) :: A)}
    {φ₂ : 𝟙_ C ⟶ listObj (fun p : Bool × C => signed p.1 p.2) ((!o.1 d, X (M.edge d)) :: B)}
    (h₁ : HEq φ₁ (ψ (M.face (M.flip d)))) (h₂ : HEq φ₂ (ψ (M.face d)))
    (hnew : HEq (ψ' (M'.face h.flip.corner))
      (joinFirstWords (o.1 d) (X (M.edge d)) A B φ₁ φ₂))
    (hold : ∀ f, f ≠ M.face d → f ≠ M.face (M.flip d) → HEq (ψ' (h.faceMap f)) (ψ f)) :
    graphEvaluation k M'.mirror hM'.mirror (mirrorOrientation M' o') (mirrorBase M' base') X' ψ' =
      graphEvaluation k M.mirror hM.mirror (mirrorOrientation M o) (mirrorBase M base) X ψ := by
  have e : M.mirror.face (M.mirror.flip d) = M.face d := congrArg M.face (M.flip_flip d)
  have hn := h.mirrorBase_eq_iff hc
  refine graphEvaluation_joinFirst k hM.mirror hM'.mirror h.mirror ho ?_ ?_ (fun f => ?_) hX hA
    ((congrArg _ e).trans hB) h₁ (h₂.trans (congr_arg_heq ψ e.symm)) (fun f hf => ?_)
    fun f hf => ?_
  · refine (congrArg M.rot hd').trans ((M.rot.apply_symm_apply _).trans (M.flip_flip d))
  · refine (congrArg (mirrorBase M base).1 e).trans ?_
    exact (congrArg M.rot hd).trans (M.rot.apply_symm_apply _)
  · by_cases hf : f = M'.face h.flip.corner
    · exact Or.inl ((hn f).2 hf)
    · obtain ⟨g, -, -, -, hgf, hgb⟩ := h.mirrorBase_eq hbase hf
      exact Or.inr (by rw [hgf, hgb])
  · obtain rfl := (hn f).1 hf
    exact hnew
  · obtain ⟨g, hgf, hg, hg', hgm, -⟩ := h.mirrorBase_eq hbase (mt (hn f).2 hf)
    subst hgf
    exact (hold g hg hg').trans (congr_arg_heq ψ hgm.symm)

end StringNet
