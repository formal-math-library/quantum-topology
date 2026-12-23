/-
The operator of a labelled composite of two cobordisms.
-/
import Canon.Lemmas.PiTensorProduct.SigmaSum
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.Composite
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.LabelHom
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.SeamLaw

/-!
# The operator of a labelled composite

The linear map that a labelled composite of two cobordisms gives is the composite of the maps that
the two parts give.

## Main results

* `TuraevViro.CombinatorialCobordism.labelHom_trans`: the map of a composite with one labelling.
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet CellGluing.Seam
open scoped TensorProduct DirectSum

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ : Type} [Finite D₁] [Finite D₂] [Finite D₃]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {N₃ : CombinatorialMapB D₃ V₃ E₃ F₃} (W : CombinatorialCobordism N₁ N₂)
  (W' : CombinatorialCobordism N₂ N₃)

variable (b : (W.trans W').manifold.FirstSides)

/-- The two sides of a face of the common surface. -/
theorem partner_face (f : F₂) :
    (W.trans W').manifold.partner b ((W.seam W').faceInl (W.target.face f).1) =
      (W.seam W').faceInr (W'.source.face f).1 := by
  obtain ⟨d, rfl⟩ := N₂.face_surjective f
  have h₁ : (W'.source.face (N₂.face d)).1 =
      W'.manifold.toCellGluing.faceOf ((W.seam W').right d) := by
    refine Eq.trans ?_ (W'.source.face_apply (N₂.flip d))
    exact congrArg (fun d => (W'.source.face (N₂.face d)).1) (N₂.flip_flip d).symm
  rw [W.target.face_apply, h₁]
  exact partner_left (W.isManifold_seam W') b d

variable {b} {o : (W.trans W').manifold.EdgeOrientation} {o₁ : Orientation N₁}
  {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} {o₃ : Orientation N₃}
  {b₃ : {s : F₃ → D₃ // ∀ f, N₃.face (s f) = f}}
  (h : W.Restricts (orientationInl (W.isManifold_seam W') o)
    (firstSidesInl (W.isManifold_seam W') b) o₁ b₁ o₂ b₂)
  (h' : W'.Restricts (orientationInr (W.isManifold_seam W') o)
    (firstSidesInr (W.isManifold_seam W') b) o₂ b₂ o₃ b₃)
  (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  {X : (W.trans W').manifold.toCellGluing.MEdge → C} {X₂ : E₂ → C}
  (h₂ : (fun e => X ((W.seam W').edgeInl (W.target.edge e).1)) = X₂)
  (h₂' : (fun e => X ((W.seam W').edgeInr (W'.source.edge e).1)) = X₂)

/-- The evaluation of a face of the common surface. -/
theorem evaluationAt_seam (ψ : ∀ i, (W.trans W').manifold.faceColours o b X i) (f : F₂) :
    evaluationAt k (W.trans W').manifold o b X ψ ((W.seam W').faceInl (W.target.face f).1) =
      faceDuality N₂ o₂ k X₂ b₂ f
        (ψ ((W.seam W').faceInr (W'.source.face f).1) ≫
          eqToHom (h'.sourceWord_eq (X := X ∘ (W.seam W').edgeInr) h₂' f))
        (ψ ((W.seam W').faceInl (W.target.face f).1) ≫
          eqToHom (h.targetWord_eq (X := X ∘ (W.seam W').edgeInl) h₂ f)) := by
  have hne : (W.seam W').faceInr (W'.source.face f).1 ≠ (W.seam W').faceInl (W.target.face f).1 :=
    (W.seam W').faceInl_ne_faceInr.symm
  have hj := W.partner_face W' b f
  have e := (W.trans W').manifold.partnerWord_eq o b X
    (i := (W.seam W').faceInl (W.target.face f).1) (hj.trans_ne hne)
  rw [hj] at e
  refine (evaluationAt_eq k (W.trans W').manifold o b X ψ hj hne e).trans ?_
  obtain ⟨-, -, rfl, rfl⟩ := h
  subst h₂
  refine (W.target.faceDuality_eq (orientationInl (W.isManifold_seam W') o)
    (firstSidesInl (W.isManifold_seam W') b) (X ∘ (W.seam W').edgeInl) k f _ _ _ _ ?_ ?_).symm
  · exact (comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _).symm
  · exact comp_eqToHom_heq _ _

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  (h'' : (W.trans W').Restricts o b o₁ b₁ o₃ b₃) {X₁ : E₁ → C} {X₃ : E₃ → C}
  (h₁ : (fun e => X ((W.seam W').edgeInl (W.source.edge e).1)) = X₁)
  (h₃ : (fun e => X ((W.seam W').edgeInr (W'.target.edge e).1)) = X₃)
  (h₁' : (fun e => X ((W.trans W').source.edge e).1) = X₁)
  (h₃' : (fun e => X ((W.trans W').target.edge e).1) = X₃)

/-- The contraction of a product of vectors of the cells of the composite. -/
theorem labelHom_contractInterior_tprod (ψ : ∀ i, (W.trans W').manifold.faceColours o b X i)
    (v : ∀ f, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f) :
    labelHom h'' k h₁' h₃' ((W.trans W').manifold.contractInterior b k o X (⨂ₜ[k] i, ψ i))
        (⨂ₜ[k] f, v f) =
      labelHom h' k (X := X ∘ (W.seam W').edgeInr) h₂' h₃
        (W'.manifold.contractInterior (firstSidesInr (W.isManifold_seam W') b) k
          (orientationInr (W.isManifold_seam W') o) (X ∘ (W.seam W').edgeInr)
            (⨂ₜ[k] i, ψ ((W.seam W').faceInr i)))
        (labelHom h k (X := X ∘ (W.seam W').edgeInl) h₁ h₂
          (W.manifold.contractInterior (firstSidesInl (W.isManifold_seam W') b) k
            (orientationInl (W.isManifold_seam W') o) (X ∘ (W.seam W').edgeInl)
              (⨂ₜ[k] i, ψ ((W.seam W').faceInl i))) (⨂ₜ[k] f, v f)) := by
  have : Fintype F₁ := @Fintype.ofFinite _ (Finite.of_surjective _ N₁.face_surjective)
  have : Fintype F₂ := @Fintype.ofFinite _ (Finite.of_surjective _ N₂.face_surjective)
  obtain ⟨SA⟩ := W.manifold.nonempty_sideChoice (firstSidesInl (W.isManifold_seam W') b)
  obtain ⟨SB⟩ := W'.manifold.nonempty_sideChoice (firstSidesInr (W.isManifold_seam W') b)
  have hS : ∏ᶠ i ∈ Set.range fun d => W.manifold.toCellGluing.faceOf ((W.seam W').left d),
      evaluationAt k (W.trans W').manifold o b X ψ ((W.seam W').faceInl i) =
      ∏ f, faceDuality N₂ o₂ k X₂ b₂ f
        (ψ ((W.seam W').faceInr (W'.source.face f).1) ≫
          eqToHom (h'.sourceWord_eq (X := X ∘ (W.seam W').edgeInr) h₂' f))
        (ψ ((W.seam W').faceInl (W.target.face f).1) ≫
          eqToHom (h.targetWord_eq (X := X ∘ (W.seam W').edgeInl) h₂ f)) := by
    have hr : (Set.range fun d => W.manifold.toCellGluing.faceOf ((W.seam W').left d)) =
        Set.range fun f => (W.target.face f).1 := by
      rw [← N₂.face_surjective.range_comp]
      exact congrArg Set.range (funext fun d => (W.target.face_apply d).symm)
    rw [hr]
    refine (finprod_mem_range (g := fun f => (W.target.face f).1)
      (Subtype.val_injective.comp W.target.face_injective)).trans ?_
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_congr rfl fun f _ => W.evaluationAt_seam W' h h' k h₂ h₂' ψ f
  have hT := contractInterior_seam (W.isManifold_seam W') k o b X ψ SA SB
  have hA := contractInterior_tprod_eq k W.manifold (orientationInl (W.isManifold_seam W') o)
    (firstSidesInl (W.isManifold_seam W') b) (X ∘ (W.seam W').edgeInl)
    (fun i => ψ ((W.seam W').faceInl i)) SA
  have hB := contractInterior_tprod_eq k W'.manifold (orientationInr (W.isManifold_seam W') o)
    (firstSidesInr (W.isManifold_seam W') b) (X ∘ (W.seam W').edgeInr)
    (fun i => ψ ((W.seam W').faceInr i)) SB
  refine (congrArg (fun z => labelHom h'' k h₁' h₃' z (⨂ₜ[k] f, v f)) hT).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun y z => labelHom h' k (X := X ∘ (W.seam W').edgeInr) h₂' h₃ y
    (labelHom h k (X := X ∘ (W.seam W').edgeInl) h₁ h₂ z (⨂ₜ[k] f, v f))) hB hA).symm
  have h₄ := labelHom_tprod h'' k h₁' h₃' (fun t => ψ t.1) v
  have h₅ := labelHom_tprod h k (X := X ∘ (W.seam W').edgeInl) h₁ h₂
    (fun t => ψ ((W.seam W').faceInl t.1)) v
  have h₆ := labelHom_tprod h' k (X := X ∘ (W.seam W').edgeInr) h₂' h₃
    (fun t => ψ ((W.seam W').faceInr t.1)) fun f => ψ ((W.seam W').faceInl (W.target.face f).1) ≫
      eqToHom (h.targetWord_eq (X := X ∘ (W.seam W').edgeInl) h₂ f)
  refine (LinearMap.map_smul₂ _ _ _ _).trans ((congrArg (_ • ·) h₄).trans ?_)
  refine Eq.trans ?_ (LinearMap.map_smul₂ _ _ _ _).symm
  refine Eq.trans ?_ (congrArg
    (fun z => _ • labelHom h' k (X := X ∘ (W.seam W').edgeInr) h₂' h₃ _ z)
    ((LinearMap.map_smul₂ _ _ _ _).trans (congrArg (_ • ·) h₅))).symm
  refine Eq.trans ?_ (congrArg (_ • ·) ((map_smul _ _ _).trans (congrArg (_ • ·)
    ((map_smul _ _ _).trans (congrArg (_ • ·) h₆))))).symm
  have key (x y z t : k) (u : labelledStateSpace k N₃ o₃ b₃ X₃) :
      (x * y * z) • t • u = y • x • t • z • u := by
    simp only [smul_smul]
    congr 1
    ring
  exact (congrArg (fun z => (_ * z) • _) hS).trans (key _ _ _ _ _)

variable [IsAlgClosed k] [CharZero k]

/-- **The operator of a labelled composite** is the composite of those of the two parts. -/
theorem labelHom_trans :
    labelHom h'' k h₁' h₃' ((W.trans W').manifold.labelledInvariant k o b X) =
      labelHom h' k (X := X ∘ (W.seam W').edgeInr) h₂' h₃
          (W'.manifold.labelledInvariant k (orientationInr (W.isManifold_seam W') o)
            (firstSidesInr (W.isManifold_seam W') b) (X ∘ (W.seam W').edgeInr)) ∘ₗ
        labelHom h k (X := X ∘ (W.seam W').edgeInl) h₁ h₂
          (W.manifold.labelledInvariant k (orientationInl (W.isManifold_seam W') o)
            (firstSidesInl (W.isManifold_seam W') b) (X ∘ (W.seam W').edgeInl)) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  let _ := Fintype.ofFinite W.manifold.Cell
  let _ := Fintype.ofFinite W'.manifold.Cell
  have (p : W.manifold.Cell ⊕ W'.manifold.Cell) : Finite ((W.trans W').manifold.Face p) :=
    (W.trans W').manifold.finiteFace p
  have (i : Σ p : W.manifold.Cell ⊕ W'.manifold.Cell, (W.trans W').manifold.Face p) :
      FiniteDimensional k ((W.trans W').manifold.faceColours o b X i) :=
    IsLocallyFinite.finite_hom (k := k) (𝟙_ C) _
  let F : (⨂[k] i, (W.trans W').manifold.faceColours o b X i) →ₗ[k]
      labelledStateSpace k N₃ o₃ b₃ X₃ :=
    LinearMap.applyₗ (⨂ₜ[k] f, v f) ∘ₗ labelHom h'' k h₁' h₃' ∘ₗ
      (W.trans W').manifold.contractInterior b k o X
  let GA : (⨂[k] i, W.manifold.faceColours (orientationInl (W.isManifold_seam W') o)
        (firstSidesInl (W.isManifold_seam W') b) (X ∘ (W.seam W').edgeInl) i) →ₗ[k]
      labelledStateSpace k N₂ o₂ b₂ X₂ :=
    LinearMap.applyₗ (⨂ₜ[k] f, v f) ∘ₗ labelHom h k (X := X ∘ (W.seam W').edgeInl) h₁ h₂ ∘ₗ
      W.manifold.contractInterior (firstSidesInl (W.isManifold_seam W') b) k
        (orientationInl (W.isManifold_seam W') o) (X ∘ (W.seam W').edgeInl)
  let GB : (⨂[k] i, W'.manifold.faceColours (orientationInr (W.isManifold_seam W') o)
        (firstSidesInr (W.isManifold_seam W') b) (X ∘ (W.seam W').edgeInr) i) →ₗ[k]
      labelledStateSpace k N₂ o₂ b₂ X₂ →ₗ[k] labelledStateSpace k N₃ o₃ b₃ X₃ :=
    labelHom h' k (X := X ∘ (W.seam W').edgeInr) h₂' h₃ ∘ₗ
      W'.manifold.contractInterior (firstSidesInr (W.isManifold_seam W') b) k
        (orientationInr (W.isManifold_seam W') o) (X ∘ (W.seam W').edgeInr)
  have key := PiTensorProduct.apply_sigmaProd_sum (k := k) (P := W.manifold.Cell)
    (Q := W'.manifold.Cell) (κ := (W.trans W').manifold.Face)
    (V := fun i => (W.trans W').manifold.faceColours o b X i)
    (fun p => (W.trans W').manifold.cellVector k o b X p) F (GB.flip ∘ₗ GA) fun ψ =>
      W.labelHom_contractInterior_tprod W' h h' k h₂ h₂' h'' h₁ h₃ h₁' h₃' ψ v
  have e : (Fintype.ofFinite (W.trans W').manifold.Cell : Fintype (W.trans W').manifold.Cell) =
      (inferInstance : Fintype (W.manifold.Cell ⊕ W'.manifold.Cell)) := Subsingleton.elim _ _
  unfold CombinatorialThreeManifold.labelledInvariant
  rw [e]
  exact key

end TuraevViro.CombinatorialCobordism
