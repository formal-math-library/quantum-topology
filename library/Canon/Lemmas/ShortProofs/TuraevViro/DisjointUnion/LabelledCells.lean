/-
The cells of the cylinder over a disjoint union of surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Cells
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Tensor
import Canon.Lemmas.StringNet.SphericalFusion

/-!
# The cells of the cylinder over a disjoint union

When two parts of a cell decomposition share no cell and cover it, the tensor product over its
2-cells is the product of those over the parts, and the prisms, the tubes and the vertical
2-cells of the cylinder act part by part.

## Main definitions

* `ShortProofs.TuraevViro.CellEmbedding.IsUnion`: two parts share no cell and cover the whole.
* `ShortProofs.TuraevViro.CellEmbedding.labelledUnion`: two labelled vectors as one of the union.

## Main results

* `ShortProofs.TuraevViro.CellEmbedding.discLoopsTensor_union`: prisms and tubes.
* `ShortProofs.TuraevViro.CellEmbedding.discProject_union`: vertical 2-cells.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViro.CellEmbedding

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type t} [Finite D₁] [Finite D₂] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂} {base₂ : F₂ → D₂}
  {M : CombinatorialMapB D V E F} {o : Orientation M} {base : F → D}

/-- Two parts share no vertex, edge or 2-cell and together are the whole decomposition. -/
structure IsUnion (ι₁ : CellEmbedding M₁ o₁ base₁ M o base)
    (ι₂ : CellEmbedding M₂ o₂ base₂ M o base) : Prop where
  vert : Function.Bijective (Sum.elim ι₁.vert ι₂.vert)
  edge : Function.Bijective (Sum.elim ι₁.edge ι₂.edge)
  face : Function.Bijective (Sum.elim ι₁.face ι₂.face)

variable {ι₁ : CellEmbedding M₁ o₁ base₁ M o base} {ι₂ : CellEmbedding M₂ o₂ base₂ M o base}
  (h : IsUnion ι₁ ι₂)
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Map

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [RightRigidCategory C]
  {X₁ : E₁ → C} {X₂ : E₂ → C} {X : E → C} (hX₁ : ∀ e, X₁ e = X (ι₁.edge e))
  (hX₂ : ∀ e, X₂ e = X (ι₂.edge e)) {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y : F → Option (Center C)} (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))

/-- Vectors of the two labelled parts as one vector of the labelled union. -/
def labelledUnion :
    (⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁ X₁ f))) ⊗[k]
        (⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂ X₂ f))) →ₗ[k]
      ⨂[k] f, (𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) :=
  tensorUnion h.face (ι₁.factorMap hX₁ hY₁ k) (ι₂.factorMap hX₂ hY₂ k)

/-- Vectors of the labelled union come from the parts, in one way. -/
theorem bijective_labelledUnion : Function.Bijective (labelledUnion h k hX₁ hX₂ hY₁ hY₂) :=
  bijective_tensorUnion h.face _ _ (ι₁.bijective_factorMap hX₁ hY₁ k)
    (ι₂.bijective_factorMap hX₂ hY₂ k)

end Map

section Loops

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {X₁ : E₁ → C} {X₂ : E₂ → C} {X : E → C} (hX₁ : ∀ e, X₁ e = X (ι₁.edge e))
  (hX₂ : ∀ e, X₂ e = X (ι₂.edge e)) {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y : F → Option (Center C)} (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))
  {a₁ : V₁ → C} {a₂ : V₂ → C} {a : V → C} (ha₁ : ∀ v, a₁ v = a (ι₁.vert v))
  (ha₂ : ∀ v, a₂ v = a (ι₂.vert v))

include hX₁ ha₁ hY₁ in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The prism or tube over a 2-cell of a part is the one over its image. -/
theorem factorMap_discCornerVertex (f : F₁)
    (ψ : 𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁ X₁ f)) :
    discCornerVertex o base a X (ι₁.face f) (Y (ι₁.face f)) (ι₁.factorMap hX₁ hY₁ k f ψ) =
      ι₁.factorMap (ι₁.loopColour_eq hX₁ ha₁) hY₁ k f
        (discCornerVertex o₁ base₁ a₁ X₁ f (Y₁ f) ψ) := by
  obtain rfl : Y₁ = Y ∘ ι₁.face := funext hY₁
  exact (ι₁.discCornerVertex_map hX₁ ha₁ f (Y (ι₁.face f)) ψ).symm

/-- **The prisms and tubes over a disjoint union act part by part.** -/
theorem discLoopsTensor_union
    (y₁ : ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁ X₁ f)))
    (y₂ : ⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂ X₂ f))) :
    discLoopsTensor k M o base Y a X (labelledUnion h k hX₁ hX₂ hY₁ hY₂ (y₁ ⊗ₜ y₂)) =
      labelledUnion h k (ι₁.loopColour_eq hX₁ ha₁) (ι₂.loopColour_eq hX₂ ha₂) hY₁ hY₂
        (discLoopsTensor k M₁ o₁ base₁ Y₁ a₁ X₁ y₁ ⊗ₜ
          discLoopsTensor k M₂ o₂ base₂ Y₂ a₂ X₂ y₂) :=
  map_tensorUnion h.face _ _ _ _ _ _ _
    (fun f ψ => factorMap_discCornerVertex k hX₁ hY₁ ha₁ f ψ)
    (fun f ψ => factorMap_discCornerVertex k hX₂ hY₂ ha₂ f ψ) y₁ y₂

end Loops

section Project

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion k C]

/-- The change of colours on the sides of a 2-cell of a part is the one on its image. -/
theorem factorMap_discMap {X X' : E → C} {Y : F → Option (Center C)}
    (α : ∀ e, Fin (Module.finrank k (X e ⟶ X' e))) (f : F₁)
    (ψ : 𝟙_ C ⟶ discWord (Y (ι₁.face f)) (boundaryWord M₁ o₁ base₁ (X ∘ ι₁.edge) f)) :
    ι₁.factorMap (X := X) (Y₁ := Y ∘ ι₁.face) (fun _ => rfl) (fun _ => rfl) k f ψ ≫
        discMap (Y (ι₁.face f)) (listMap (fun d => signedMap (o.1 d)
          (traceBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d)))
          (traceDualBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d))))
          (walk M (base (ι₁.face f)))) =
      ι₁.factorMap (X := X') (Y₁ := Y ∘ ι₁.face) (fun _ => rfl) (fun _ => rfl) k f
        (ψ ≫ discMap (Y (ι₁.face f)) (listMap (fun d => signedMap (o₁.1 d)
          (traceBasis k (X (ι₁.edge (M₁.edge d))) (X' (ι₁.edge (M₁.edge d)))
            (α (ι₁.edge (M₁.edge d))))
          (traceDualBasis k (X (ι₁.edge (M₁.edge d))) (X' (ι₁.edge (M₁.edge d)))
            (α (ι₁.edge (M₁.edge d)))))
          (walk M₁ (base₁ f)))) := by
  have key : ∀ (b₁ b : Bool), b₁ = b → ∀ (e₁ e : E), e₁ = e →
      ∀ (hP : signed b₁ (X e₁) = signed b (X e)) (hQ : signed b₁ (X' e₁) = signed b (X' e)),
      signedMap b₁ (traceBasis k (X e₁) (X' e₁) (α e₁))
          (traceDualBasis k (X e₁) (X' e₁) (α e₁)) ≫ eqToHom hQ =
        eqToHom hP ≫ signedMap b (traceBasis k (X e) (X' e) (α e))
          (traceDualBasis k (X e) (X' e) (α e)) := by
    rintro b₁ b rfl e₁ e rfl hP hQ
    simp
  have hG := listMap_comp_eqToHom (ι₁.leg_eq (X := X) fun _ => rfl)
    (ι₁.leg_eq (X := X') fun _ => rfl)
    (fun d => signedMap (o₁.1 d)
      (traceBasis k (X (ι₁.edge (M₁.edge d))) (X' (ι₁.edge (M₁.edge d)))
        (α (ι₁.edge (M₁.edge d))))
      (traceDualBasis k (X (ι₁.edge (M₁.edge d))) (X' (ι₁.edge (M₁.edge d)))
        (α (ι₁.edge (M₁.edge d)))))
    (fun d => signedMap (o.1 d) (traceBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d)))
      (traceDualBasis k (X (M.edge d)) (X' (M.edge d)) (α (M.edge d))))
    (fun d => key _ _ (ι₁.map_orientation d) _ _ (ι₁.map_edge d) _ _) (ι₁.walk_map f)
  exact (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·)
    (discMap_congr (Y (ι₁.face f)) _ _ _ _ hG).symm).trans (Category.assoc _ _ _).symm)

variable {X₁ X₁' : E₁ → C} {X₂ X₂' : E₂ → C} {X X' : E → C}
  (hX₁ : ∀ e, X₁ e = X (ι₁.edge e)) (hX₂ : ∀ e, X₂ e = X (ι₂.edge e))
  (hX₁' : ∀ e, X₁' e = X' (ι₁.edge e)) (hX₂' : ∀ e, X₂' e = X' (ι₂.edge e))
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)}
  {Y : F → Option (Center C)} (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f))
  (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))

include h in
/-- **The vertical 2-cells over a disjoint union act part by part.** -/
theorem discProject_union
    (y₁ : ⨂[k] f, (𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁ X₁ f)))
    (y₂ : ⨂[k] f, (𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂ X₂ f))) :
    discProject k M o base Y X X' (labelledUnion h k hX₁ hX₂ hY₁ hY₂ (y₁ ⊗ₜ y₂)) =
      labelledUnion h k hX₁' hX₂' hY₁ hY₂
        (discProject k M₁ o₁ base₁ Y₁ X₁ X₁' y₁ ⊗ₜ discProject k M₂ o₂ base₂ Y₂ X₂ X₂' y₂) := by
  classical
  obtain rfl : X₁ = X ∘ ι₁.edge := funext hX₁
  obtain rfl : X₂ = X ∘ ι₂.edge := funext hX₂
  obtain rfl : X₁' = X' ∘ ι₁.edge := funext hX₁'
  obtain rfl : X₂' = X' ∘ ι₂.edge := funext hX₂'
  obtain rfl : Y₁ = Y ∘ ι₁.face := funext hY₁
  obtain rfl : Y₂ = Y ∘ ι₂.face := funext hY₂
  let _ : Fintype E := @Fintype.ofFinite _ (Finite.of_surjective M.edge M.edge_surjective)
  let _ : Fintype E₁ := @Fintype.ofFinite _ (Finite.of_surjective M₁.edge M₁.edge_surjective)
  let _ : Fintype E₂ := @Fintype.ofFinite _ (Finite.of_surjective M₂.edge M₂.edge_surjective)
  let σ := (Equiv.piCongrLeft (fun e => Fin (Module.finrank k (X e ⟶ X' e)))
    (Equiv.ofBijective _ h.edge)).symm.trans (Equiv.sumPiEquivProdPi _)
  unfold discProject
  simp only [finsum_eq_sum_of_fintype, LinearMap.sum_apply, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv σ _ _ fun α => ?_
  exact map_tensorUnion h.face _ _ _ _ _ _ _
    (fun f ψ => factorMap_discMap k α f ψ) (fun f ψ => factorMap_discMap k α f ψ) y₁ y₂

end Project

end ShortProofs.TuraevViro.CellEmbedding
