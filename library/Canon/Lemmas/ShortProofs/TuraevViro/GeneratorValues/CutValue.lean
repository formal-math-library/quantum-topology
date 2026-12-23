/-
The value of the vertices inside a spine against vertices in the root cells.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutErase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereFlip
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandVertices

/-!
# The scalar of the cells inside a spine

When the decomposition cut along the spine has a sphere value, the vertices of the kept cells and
vertices in the root cells give a scalar.  This scalar is unchanged when an edge off the spine is
erased and the two vertices at it are contracted.

## Main definitions

* `IsCutRim.cutVertices`, `IsCutRim.cutScalar`: the scalar.

## Main results

* `IsCutRim.cutScalar_eraseVertex`: it passes through the erasure of an edge.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (contract_eq eqToHom_congr_family)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F Rm D' V' E' F' : Type t} [Finite D] [Finite D'] [Finite Rm]
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {A : Set F} {Γ : Set E} {A' : Set F'} {Γ' : Set E'} {j : Rm → D} {j' : Rm → D'}
  {ν : Equiv.Perm Rm}

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C]
  [MonoidalCategory C] in
/-- Two changes of the target along equalities, in succession. -/
theorem comp_eqToHom_trans {W X Y Z : C} (φ : W ⟶ X) (p : X = Y) (q : Y = Z) :
    (φ ≫ eqToHom p) ≫ eqToHom q = φ ≫ eqToHom (p.trans q) := by
  rw [Category.assoc, eqToHom_trans]

omit [Linear k C] [MonoidalLinear k C] [MonoidalPreadditive C] in
/-- On a surface without discs the merged vertices are the contracted ones. -/
theorem mergedVertex_eq_eraseVertex {o : Orientation M} {o' : Orientation M'} {base : F → D}
    {base' : F' → D'} (hc : EraseCompatible M M' ι d o o' base base') (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F') :
    mergedVertex hc X ψ f =
      eraseVertex hc (fun b e => signed b (X e)) (legPairing o X d) ψ f := by
  have hψ : hollowVertex (fun _ : F => (none : Option (Center C))) ψ = ψ :=
    funext fun f =>
      (hollowVertex_of_eq (Y := fun _ => none) (ψ := ψ) rfl).trans (Category.id_comp (ψ f))
  by_cases hx : ι (base' f) = (M.rot⁻¹ * M.flip) d
  · simp only [mergedVertex, extendedEraseVertex, dif_pos hx]
    rw [hψ]
    exact Category.id_comp _
  · simp only [mergedVertex, extendedEraseVertex, eraseVertex, dif_neg hx]
    exact Category.id_comp _

namespace IsCutRim

variable (h : IsCutRim M A Γ j ν) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- The word of a root cell. -/
abbrev rootWord (X : E → C) (q : Quotient (Equiv.Perm.SameCycle.setoid ν)) : C :=
  boundaryWord h.cutMap (h.cutOrientation o) (h.cutBase base).1 (fun e => X (h.cutEdge e))
    (Sum.inr q)

omit [Preadditive C] [PivotalCategoryB C] in
/-- The word of a kept cell is its word below. -/
theorem boundaryWord_cutMap (X : E → C) (f : {f : F // f ∈ A}) :
    boundaryWord h.cutMap (h.cutOrientation o) (h.cutBase base).1 (fun e => X (h.cutEdge e))
      (Sum.inl f) = boundaryWord M o base.1 X f.1 :=
  listObj_eq_of_map (P := leg M o X) (fun _ => rfl) (h.map_walk_cutMap _)

/-- The vertices below in the kept cells and `g` in the root cells. -/
def cutVertices (X : E → C) (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f)
    (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) :
    ∀ f, 𝟙_ C ⟶ boundaryWord h.cutMap (h.cutOrientation o) (h.cutBase base).1
      (fun e => X (h.cutEdge e)) f
  | .inl f => χ f.1 ≫ eqToHom (h.boundaryWord_cutMap o base X f).symm
  | .inr q => g q

variable (k C) in
/-- The cut decomposition has a sphere value. -/
abbrev IsCutSphere : Prop :=
  HasSphereValue k C h.cutMap (h.cutOrientation o) (h.cutBase base).1

/-- **The scalar of the vertices of the kept cells against vertices in the root cells.** -/
def cutScalar (hs : h.IsCutSphere k C o base) (X : E → C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) : k :=
  sphereValue hs (extendedMk k h.cutMap (h.cutOrientation o) (h.cutBase base).1 (fun _ => none)
    (fun e => X (h.cutEdge e)) (h.cutVertices o base X χ g))

variable {o base} {o' : Orientation M'} {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  (h' : IsCutRim M' A' Γ' j' ν) (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
  (hk : KeepsSpine hc.1 A Γ A' Γ') (hj : ∀ b, ι (j' b) = j b)

include hk hj

omit [MonoidalPreadditive C] [PivotalCategoryB C] [Preadditive C] in
theorem rootWord_eq (X : E → C) (q : Quotient (Equiv.Perm.SameCycle.setoid ν)) :
    h.rootWord o base X q = h'.rootWord o' base' (fun e => X (hc.1.edgeMap e)) q := by
  refine (listObj_eq_of_map (ι := cutIota hk) (fun x => ?_) ?_).symm
  · show signed (o'.1 _) (X (hc.1.edgeMap (M'.edge _))) = signed (o.1 _) (X (M.edge _))
    rw [hc.2.1, hc.1.edgeMap_edge, cutProj_cutIota hk hj]
  · show (walk h'.cutMap (.inr q.out)).map (cutIota hk) = walk h.cutMap (.inr q.out)
    rw [h'.map_walk_root, h.map_walk_root, List.map_map]
    rfl

omit [Linear k C] [MonoidalLinear k C] [MonoidalPreadditive C] in
/-- Cutting carries contracted vertices to merged ones. -/
theorem mergedVertex_cutVertices (X : E → C) (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f)
    (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) (f)
    (e : boundaryWord h'.cutMap (h'.cutOrientation o') (h'.cutBase base').1
        (fun e => X (h.cutEdge ((h.isEdgeErasure_cutMap h' hk hj).edgeMap e))) f =
      boundaryWord h'.cutMap (h'.cutOrientation o') (h'.cutBase base').1
        (fun e => X (hc.1.edgeMap (h'.cutEdge e))) f) :
    mergedVertex (h.eraseCompatible_cutMap h' hk hj hc) (fun e => X (h.cutEdge e))
        (h.cutVertices o base X χ g) f ≫ eqToHom e =
      h'.cutVertices o' base' (fun e => X (hc.1.edgeMap e))
        (eraseVertex hc (fun b e => signed b (X e)) (legPairing o X d) χ)
        (fun q => g q ≫ eqToHom (h.rootWord_eq h' hc hk hj X q)) f := by
  have hcL := h.eraseCompatible_cutMap h' hk hj hc
  rcases f with ⟨f, hf⟩ | q
  · by_cases hx : ι (base'.1 f) = (M.rot⁻¹ * M.flip) d
    · have hxL : cutIota hk ((h'.cutBase base').1 (.inl ⟨f, hf⟩)) =
          (h.cutMap.rot⁻¹ * h.cutMap.flip) (.inl ⟨d, hk.face_erased⟩) := by
        rw [h.cutMap_next_erased hk]
        exact congrArg Sum.inl (Subtype.ext hx)
      have hfd : h.cutMap.flip (.inl ⟨d, hk.face_erased⟩) =
          .inl ⟨M.flip d, h.face_mem _ (hk.edge_notMem_of_mem (Or.inr rfl))⟩ :=
        h.cutFlip_inl_inner hk.edge_notMem
      rw [mergedVertex_eq_eraseVertex]
      simp only [cutVertices, eraseVertex, dif_pos hxL, dif_pos hx]
      have hff : h.cutMap.face (h.cutMap.flip (.inl ⟨d, hk.face_erased⟩)) =
          .inl ⟨M.face (M.flip d), h.face_mem _ (hk.edge_notMem_of_mem (Or.inr rfl))⟩ :=
        congrArg h.cutMap.face hfd
      have key := contract_eq (A := leg M o X) (B := leg M o X) (emb := id)
        (A₁ := leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e))
        (ι₁ := cutProj M A j) (fun _ => rfl) (fun _ => rfl)
        (x := d) (y := M.flip d) (x₁ := .inl ⟨d, hk.face_erased⟩)
        (y₁ := h.cutMap.flip (.inl ⟨d, hk.face_erased⟩))
        (l₁ := (walk M d).tail) (l₂ := (walk M (M.flip d)).tail)
        (m₁ := (walk h.cutMap (.inl ⟨d, hk.face_erased⟩)).tail)
        (m₂ := (walk h.cutMap (h.cutMap.flip (.inl ⟨d, hk.face_erased⟩))).tail)
        rfl (h.cutProj_cutFlip _)
        (by rw [List.map_id, List.map_tail, h.map_walk_cutMap])
        (by rw [List.map_id, List.map_tail, hfd, h.map_walk_cutMap])
        (ev := legPairing o X d)
        (ev₁ := legPairing (h.cutOrientation o) (fun e => X (h.cutEdge e))
          (.inl ⟨d, hk.face_erased⟩))
        (p₀ := congrArg₂ (· ⊗ ·) (congrArg (leg M o X) (h.cutProj_cutFlip _)) rfl)
        (hev := (eqToHom_trans_assoc _ _ _).symm)
        (e₁ := (listObj_eq_of_map (P := leg M o X)
          (P' := leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) (fun _ => rfl)
          (by rw [List.map_cons, List.map_tail, h.map_walk_cutMap]; rfl)).symm)
        (e₂ := (listObj_eq_of_map (P := leg M o X)
          (P' := leg h.cutMap (h.cutOrientation o) fun e => X (h.cutEdge e)) (fun _ => rfl)
          (by rw [List.map_cons, List.map_tail, hfd, h.map_walk_cutMap]; rfl)).symm)
        (χ (M.face d) ≫ (castIso (leg M o X) hc.walk_face).hom)
        (χ (M.face (M.flip d)) ≫ (castIso (leg M o X) hc.walk_face_flip).hom)
        (ψ₁ := h.cutVertices o base X χ g (h.cutMap.face (.inl ⟨d, hk.face_erased⟩)) ≫
          (castIso _ hcL.walk_face).hom)
        (ψ₂ := h.cutVertices o base X χ g
          (h.cutMap.face (h.cutMap.flip (.inl ⟨d, hk.face_erased⟩))) ≫
          (castIso _ hcL.walk_face_flip).hom)
        (hψ₁ := (comp_eqToHom_trans _ _ (congrArg (listObj _) hcL.walk_face)).trans
          (comp_eqToHom_trans _ (congrArg (listObj (leg M o X)) hc.walk_face) _).symm)
        (hψ₂ := ((eqToHom_congr_family (h.cutVertices o base X χ g) hff
          (congrArg (listObj _) hcL.walk_face_flip)
          ((congrArg (boundaryWord h.cutMap (h.cutOrientation o) (h.cutBase base).1
              fun e => X (h.cutEdge e)) hff.symm).trans
            (congrArg (listObj _) hcL.walk_face_flip))).trans
          (comp_eqToHom_trans _ _ _)).trans
            (comp_eqToHom_trans _ (congrArg (listObj (leg M o X)) hc.walk_face_flip) _).symm)
        (p := (hcL.listObj_new (fun b e => signed b (X (h.cutEdge e))) (.inl ⟨f, hf⟩) hxL).symm.trans e)
        (q := (hc.listObj_new (fun b e => signed b (X e)) f hx).symm.trans
          (h'.boundaryWord_cutMap o' base' (fun e => X (hc.1.edgeMap e)) ⟨f, hf⟩).symm)
      simp only [Category.assoc, eqToHom_trans] at key ⊢
      exact key
    · have hxL : cutIota hk ((h'.cutBase base').1 (.inl ⟨f, hf⟩)) ≠
          (h.cutMap.rot⁻¹ * h.cutMap.flip) (.inl ⟨d, hk.face_erased⟩) := by
        rw [h.cutMap_next_erased hk]
        exact fun e => hx (congrArg Subtype.val (Sum.inl.inj e))
      simp only [cutVertices, mergedVertex, extendedEraseVertex, eraseVertex, dif_neg hxL,
        dif_neg hx, eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans]
      show ((χ (M.face (ι (base'.1 f))) ≫ eqToHom _) ≫ eqToHom _) ≫ eqToHom _ = _
      exact (comp_eqToHom_trans _ _ _).trans (comp_eqToHom_trans _ _ _)
  · have hxL : cutIota hk ((h'.cutBase base').1 (.inr q)) ≠
        (h.cutMap.rot⁻¹ * h.cutMap.flip) (.inl ⟨d, hk.face_erased⟩) := by
      rw [h.cutMap_next_erased hk]
      exact fun e => Sum.inr_ne_inl e
    simp only [mergedVertex, extendedEraseVertex, dif_neg hxL, eqToHom_refl, Category.id_comp]
    refine (comp_eqToHom_trans _ _ _).trans ?_
    refine (eqToHom_congr_family (h.cutVertices o base X χ g) (i' := Sum.inr q)
      (congrArg Sum.inr (Quotient.out_eq q)) _ (h.rootWord_eq h' hc hk hj X q)).trans ?_
    rfl

/-- **The scalar passes through the erasure of an edge off the spine.** -/
theorem cutScalar_eraseVertex (hs : h.IsCutSphere k C o base)
    (hs' : h'.IsCutSphere k C o' base') (X : E → C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q) :
    h.cutScalar o base hs X χ g =
      h'.cutScalar o' base' hs' (fun e => X (hc.1.edgeMap e))
        (eraseVertex hc (fun b e => signed b (X e)) (legPairing o X d) χ)
        (fun q => g q ≫ eqToHom (h.rootWord_eq h' hc hk hj X q)) := by
  refine (sphereValue_mk_eraseEdge (h.eraseCompatible_cutMap h' hk hj hc) hs hs'
    (fun e => X (h.cutEdge e)) (h.cutVertices o base X χ g)).trans (congrArg (sphereValue hs') ?_)
  refine extendedMk_eq_extendedMk_of_eqToHom k (fun _ => none) (funext fun e => ?_) _ _ fun f e =>
    h.mergedVertex_cutVertices h' hc hk hj X χ g f e
  obtain ⟨x, rfl⟩ := h'.cutMap.edge_surjective e
  rw [(h.isEdgeErasure_cutMap h' hk hj).edgeMap_edge, cutEdge_edge, cutEdge_edge,
    cutProj_cutIota hk hj]
  exact congrArg X (hc.1.edgeMap_edge _).symm

end IsCutRim

end ShortProofs.TuraevViroExtended
