/-
The linear map of a labelled combinatorial cobordism in terms of pairings.
-/
import Canon.Lemmas.StringNet.FaceLetters
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.LabelHom
import Canon.Lemmas.TuraevViro.CylinderCells.Value

/-!
# The linear map of a labelled cobordism in terms of pairings

A vector of the labelled boundary of a combinatorial cobordism is read as a linear map between the
state spaces of the two surfaces. The matrix entries of this map are the pairings of the vector with
products of colours of the free 2-cells, seen from outside.

## Main results

* `TuraevViro.CombinatorialCobordism.dualDistrib_labelHom`, `dualDistrib_summandHom`: the matrix
  entries.
* `TuraevViro.CombinatorialCobordism.labelHom_eq`: the map is determined by them.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

/-- The letters of a face on a part of the boundary are those of its free 2-cell. -/
theorem BoundaryPiece.faceLetters_eq {M : CombinatorialThreeManifold} {D V E F : Type} [Finite D]
    {N : CombinatorialMapB D V E F} (P : BoundaryPiece M N) (o : M.EdgeOrientation)
    (b : M.FirstSides) {C : Type u} (X : M.toCellGluing.MEdge → C) (f : F) :
    faceLetters N (P.orientation o) (fun e => X (P.edge e).1) (P.base b).1 f =
      faceLetters (M.sphere (P.face f).1.1) (o.onCell _) (M.cellLabel X _) (b.1 _).1
        (P.face f).1.2 := by
  have h : faceLetters (M.sphere (P.face f).1.1) (o.onCell _) (M.cellLabel X _) (b.1 _).1
      (P.face f).1.2 = (M.sides b (P.face f).1).map fun d =>
        (o.1 d, X (M.toCellGluing.edgeOf d)) := by
    rw [M.sides_eq_map_walk, List.map_map]
    rfl
  rw [h, P.sides_face, List.map_map]
  exact List.map_congr_left fun d _ => Prod.ext rfl (congrArg (fun e => X e.1) (P.edge_apply d))

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}

section Colours

variable {C : Type u}

/-- The letters of the free 2-cell of a face of the first surface are those of the face read
backwards, with the opposite signs. -/
theorem faceLetters_source (M : CombinatorialCobordism N₁ N₂) (o : M.manifold.EdgeOrientation)
    (b : M.manifold.FirstSides) (X : M.manifold.toCellGluing.MEdge → C) (f : F₁) :
    faceLetters (M.manifold.sphere (M.source.face f).1.1) (o.onCell _) (M.manifold.cellLabel X _)
        (b.1 _).1 (M.source.face f).1.2 =
      (faceLetters N₁ (M.sourceOrientation o) (fun e => X (M.source.edge e).1) (M.sourceBase b).1
        f).reverse.map fun p => (!p.1, p.2) := by
  rw [← faceLetters_mirror, M.mirrorBase_sourceBase]
  exact (M.source.faceLetters_eq o b X f).symm

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {M : CombinatorialCobordism N₁ N₂} {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {X : M.manifold.toCellGluing.MEdge → C}
  {X₁ : E₁ → C} {X₂ : E₂ → C}

/-- Colours of the faces of the two surfaces, of the second seen from outside, are colours of the
free 2-cells seen from outside. -/
theorem exists_outerColours (h : M.Restricts o b o₁ b₁ o₂ b₂)
    (h₁ : (fun e => X (M.source.edge e).1) = X₁) (h₂ : (fun e => X (M.target.edge e).1) = X₂)
    (u : ∀ f : F₁, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f)
    (φ : ∀ f : F₂, 𝟙_ C ⟶
      boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1 X₂ f) :
    ∃ ψ : ∀ t : M.manifold.BoundaryFace, M.manifold.outerColours o b X t.1,
      (∀ f, HEq (ψ (M.source.face f)) (u f)) ∧ ∀ f, HEq (ψ (M.target.face f)) (φ f) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  subst h₁ h₂
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  have hu : ∀ f, boundaryWord N₁ (M.sourceOrientation o) (M.sourceBase b).1
      (fun e => X (M.source.edge e).1) f =
        boundaryWord (M.manifold.sphere (M.source.face f).1.1).mirror
          (mirrorOrientation _ (o.onCell _)) (mirrorBase _ (b.1 _)).1 (M.manifold.cellLabel X _)
          (M.source.face f).1.2 := fun f => by
    rw [boundaryWord_eq_letters, boundaryWord_mirror_eq_letters, M.faceLetters_source o b X f,
      ← List.map_reverse, List.reverse_reverse, listObj_map]
    simp only [Bool.not_not]
  have hψ : ∀ t : M.manifold.BoundaryFace, ∃ x : M.manifold.outerColours o b X t.1,
      (∀ f, M.source.face f = t → HEq x (u f)) ∧ ∀ f, M.target.face f = t → HEq x (φ f) := by
    intro t
    obtain ⟨f | f, rfl⟩ := M.bijective_face.2 t
    · refine ⟨u f ≫ eqToHom (hu f), fun g hg => ?_, fun g hg => ?_⟩
      · obtain rfl := M.source.face_injective hg
        exact key _ _
      · exact absurd (M.bijective_face.1 (a₁ := .inr g) (a₂ := .inl f) hg) (by simp)
    · refine ⟨φ f ≫ eqToHom (M.target.mirrorWord_face o b X f), fun g hg => ?_, fun g hg => ?_⟩
      · exact absurd (M.bijective_face.1 (a₁ := .inl g) (a₂ := .inr f) hg) (by simp)
      · obtain rfl := M.target.face_injective hg
        exact key _ _
  choose ψ h₁ h₂ using hψ
  exact ⟨ψ, fun f => h₁ _ f rfl, fun f => h₂ _ f rfl⟩

end Colours

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {M : CombinatorialCobordism N₁ N₂} {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides}
  {o₁ : Orientation N₁} {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {X : M.manifold.toCellGluing.MEdge → C}
  {X₁ : E₁ → C} {X₂ : E₂ → C} (h : M.Restricts o b o₁ b₁ o₂ b₂)
  (h₁ : (fun e => X (M.source.edge e).1) = X₁) (h₂ : (fun e => X (M.target.edge e).1) = X₂)

/-- **The matrix entries** of the linear map that a vector `z` of the labelled boundary of a
cobordism is: the value on colours `u` of the first surface, paired with colours `φ` of the second
surface seen from outside, is the pairing of `z` with these colours in the free 2-cells. -/
theorem dualDistrib_labelHom [Finite F₂]
    (z : ⨂[k] t : M.manifold.BoundaryFace, M.manifold.faceColours o b X t.1)
    (u : ∀ f : F₁, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f)
    (φ : ∀ f : F₂, 𝟙_ C ⟶
      boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1 X₂ f)
    (ψ : ∀ t : M.manifold.BoundaryFace, M.manifold.outerColours o b X t.1)
    (hψ₁ : ∀ f, HEq (ψ (M.source.face f)) (u f)) (hψ₂ : ∀ f, HEq (ψ (M.target.face f)) (φ f)) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ o₂ k X₂ b₂ f (φ f))
        (labelHom h k h₁ h₂ z (PiTensorProduct.tprod k u)) =
      PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.manifold.BoundaryFace,
        M.manifold.coFaceColours k o b X t.1.1 t.1.2 (ψ t)) z := by
  have : Finite F₁ := Finite.of_surjective _ N₁.face_surjective
  have := Fintype.ofFinite F₁
  have := Fintype.ofFinite F₂
  have := Fintype.ofFinite M.manifold.BoundaryFace
  have key : ∀ {A A' : C} (e : A = A') (f : 𝟙_ C ⟶ A), HEq (f ≫ eqToHom e) f := by
    rintro A A' rfl f
    simp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  subst h₁ h₂
  let A := PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ (M.target.orientation o) k
        (fun e => X (M.target.edge e).1) (M.target.base b) f (φ f)) ∘ₗ
      LinearMap.applyₗ (PiTensorProduct.tprod k u) ∘ₗ labelHom (M.restricts o b) k rfl rfl
  suffices h : A = PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.manifold.BoundaryFace,
      M.manifold.coFaceColours k o b X t.1.1 t.1.2 (ψ t)) from LinearMap.congr_fun h z
  refine PiTensorProduct.ext <| MultilinearMap.ext fun z => ?_
  refine (LinearMap.compMultilinearMap_apply _ _ _).trans
    (Eq.trans ?_ (LinearMap.compMultilinearMap_apply _ _ _).symm)
  refine (LinearMap.comp_apply _ _ _).trans ?_
  refine (congrArg _ (LinearMap.comp_apply _ _ _)).trans ?_
  rw [LinearMap.applyₗ_apply_apply]
  refine (congrArg _ (labelHom_tprod (M.restricts o b) k rfl rfl z u)).trans ?_
  refine (map_smul _ _ _).trans ?_
  refine (congrArg _ (PiTensorProduct.dualDistrib_apply _ _)).trans
    (Eq.trans ?_ (PiTensorProduct.dualDistrib_apply _ _).symm)
  rw [smul_eq_mul, ← (Equiv.ofBijective _ M.bijective_face).prod_comp, Fintype.prod_sum_type]
  refine congrArg₂ _ (Finset.prod_congr rfl fun f _ => ?_) (Finset.prod_congr rfl fun f _ => ?_)
  · exact (faceDuality_reverse k (M.faceLetters_source o b X f) (hψ₁ f) (key _ _).symm).symm
  · exact M.target.faceDuality_eq o b X k f _ _ _ _ (hψ₂ f).symm (key _ _)

/-- **The linear map of a labelled cobordism is determined by its matrix entries.** -/
theorem labelHom_eq [Finite F₂]
    (z : ⨂[k] t : M.manifold.BoundaryFace, M.manifold.faceColours o b X t.1)
    (B : labelledStateSpace k N₁ o₁ b₁ X₁ →ₗ[k] labelledStateSpace k N₂ o₂ b₂ X₂)
    (hB : ∀ (u : ∀ f : F₁, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f)
      (φ : ∀ f : F₂, 𝟙_ C ⟶
        boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1 X₂ f)
      (ψ : ∀ t : M.manifold.BoundaryFace, M.manifold.outerColours o b X t.1),
      (∀ f, HEq (ψ (M.source.face f)) (u f)) → (∀ f, HEq (ψ (M.target.face f)) (φ f)) →
      PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.manifold.BoundaryFace,
          M.manifold.coFaceColours k o b X t.1.1 t.1.2 (ψ t)) z =
        PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ o₂ k X₂ b₂ f (φ f))
          (B (PiTensorProduct.tprod k u))) :
    labelHom h k h₁ h₂ z = B := by
  have := fun f : F₂ => IsLocallyFinite.finite_hom (k := k) (𝟙_ C) (boundaryWord N₂ o₂ b₂.1 X₂ f)
  refine PiTensorProduct.ext <| MultilinearMap.ext fun u => ?_
  refine PiTensorProduct.ext_of_pairing fun χ => ?_
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_outerColours h h₁ h₂ u
    fun f => (faceDuality N₂ o₂ k X₂ b₂ f).symm (χ f)
  have h := (dualDistrib_labelHom k h h₁ h₂ z u _ ψ hψ₁ hψ₂).trans (hB u _ ψ hψ₁ hψ₂)
  simp only [LinearEquiv.apply_symm_apply] at h
  exact h

/-- The matrix entries, for a vector in the state space of the boundary. -/
theorem dualDistrib_summandHom [Finite F₂] (M : CombinatorialCobordism N₁ N₂)
    (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides)
    (l : M.manifold.toCellGluing.MEdge → SimpleClass C)
    (z : ⨂[k] t : M.manifold.BoundaryFace, M.manifold.faceColours o b (fun e => (l e).out) t.1)
    (u : ∀ f : F₁, 𝟙_ C ⟶ boundaryWord N₁ (M.sourceOrientation o) (M.sourceBase b).1
      (fun e => (l (M.source.edge e).1).out) f)
    (φ : ∀ f : F₂, 𝟙_ C ⟶ boundaryWord N₂.mirror (mirrorOrientation N₂ (M.target.orientation o))
      (mirrorBase N₂ (M.target.base b)).1 (fun e => (l (M.target.edge e).1).out) f)
    (ψ : ∀ t : M.manifold.BoundaryFace, M.manifold.outerColours o b (fun e => (l e).out) t.1)
    (hψ₁ : ∀ f, HEq (ψ (M.source.face f)) (u f)) (hψ₂ : ∀ f, HEq (ψ (M.target.face f)) (φ f)) :
    PiTensorProduct.dualDistrib (⨂ₜ[k] f, faceDuality N₂ (M.target.orientation o) k
        (fun e => (l (M.target.edge e).1).out) (M.target.base b) f (φ f))
      (M.summandHom k o b (fun e => l e.1)
        (PiTensorProduct.map (fun t => Linear.rightComp k (𝟙_ C)
          (eqToHom (M.manifold.boundaryFaceWord_eq o b l t))) z) (PiTensorProduct.tprod k u)) =
      PiTensorProduct.dualDistrib (⨂ₜ[k] t : M.manifold.BoundaryFace,
        M.manifold.coFaceColours k o b (fun e => (l e).out) t.1.1 t.1.2 (ψ t)) z := by
  rw [summandHom_map]
  exact dualDistrib_labelHom k (M.restricts o b) rfl rfl z u φ ψ hψ₁ hψ₂

end CombinatorialCobordism

end TuraevViro
