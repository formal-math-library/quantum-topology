/-
Graphs side by side on the disjoint sum and on a union.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SumMap
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.UnionNetMoves

/-!
# Graphs side by side on the disjoint sum

Renaming the cells of the disjoint sum as those of the whole of a union carries graphs side by
side to graphs side by side.

## Main results

* `relabelNet_netUnion`: the renaming of two graphs side by side.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open ShortProofs.TuraevViro (CellEmbedding)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D V E F : Type t} [Finite D₁] [Finite D₂] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {ι₁ : CellEmbedding M₁ o₁ base₁.1 M o base.1} {ι₂ : CellEmbedding M₂ o₂ base₂.1 M o base.1}
  (h : CellEmbedding.IsUnion ι₁ ι₂) (k : Type w) [Field k] [Preadditive C] [Linear k C]
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Y : F → Option (Center C)}
  (hY₁ : ∀ f, Y₁ f = Y (ι₁.face f)) (hY₂ : ∀ f, Y₂ f = Y (ι₂.face f))

/-- **Graphs side by side on the sum, renamed**, are side by side on the whole. -/
theorem relabelNet_netUnion (hZ : ∀ f, Sum.elim Y₁ Y₂ f = Y ((unionRelabel h).face f))
    (x : extendedSpace k C M₁ o₁ base₁.1 Y₁) (y : extendedSpace k C M₂ o₂ base₂.1 Y₂) :
    relabelNet (unionRelabel h) hZ (unionRelabel_orientation h) (unionRelabel_base h) k
        (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1) (Y := Sum.elim Y₁ Y₂) (fun _ => rfl)
          (fun _ => rfl) k x y) =
      netUnion h hY₁ hY₂ k x y := by
  suffices key : (netUnion (isUnion_sumMap o₁ o₂ base₁.1 base₂.1) (Y := Sum.elim Y₁ Y₂)
      (fun _ => rfl) (fun _ => rfl) k).compr₂
        (relabelNet (unionRelabel h) hZ (unionRelabel_orientation h) (unionRelabel_base h) k) =
      netUnion h hY₁ hY₂ k from
    LinearMap.congr_fun (LinearMap.congr_fun key x) y
  refine netUnion_hom_ext k fun X₁ ψ₁ X₂ ψ₂ => ?_
  simp only [LinearMap.compr₂_apply, netUnion_mk]
  refine (relabelNet_mk _ _ _ _ k _ _).trans
    (Eq.trans ?_ (netUnion_mk h hY₁ hY₂ k X₁ X₂ ψ₁ ψ₂).symm)
  have he₁ : ∀ e, (unionRelabel h).edge.symm (ι₁.edge e) =
      (sumInl o₁ o₂ base₁.1 base₂.1).edge e := fun e =>
    (Equiv.ofBijective _ h.edge).symm_apply_apply (Sum.inl e)
  have he₂ : ∀ e, (unionRelabel h).edge.symm (ι₂.edge e) =
      (sumInr o₁ o₂ base₁.1 base₂.1).edge e := fun e =>
    (Equiv.ofBijective _ h.edge).symm_apply_apply (Sum.inr e)
  have hf₁ : ∀ f, (unionRelabel h).face.symm (ι₁.face f) =
      (sumInl o₁ o₂ base₁.1 base₂.1).face f := fun f =>
    (Equiv.ofBijective _ h.face).symm_apply_apply (Sum.inl f)
  have hf₂ : ∀ f, (unionRelabel h).face.symm (ι₂.face f) =
      (sumInr o₁ o₂ base₁.1 base₂.1).face f := fun f =>
    (Equiv.ofBijective _ h.face).symm_apply_apply (Sum.inr f)
  let hs := isUnion_sumMap o₁ o₂ base₁.1 base₂.1
  refine extendedMk_eq_unionMk h hY₁ hY₂ k ψ₁ ψ₂
    (X := fun e => unionColour hs X₁ X₂ ((unionRelabel h).edge.symm e))
    (fun e => (unionColour_left hs X₁ X₂ e).trans
      (congrArg (unionColour hs X₁ X₂) (he₁ e).symm))
    (fun e => (unionColour_right hs X₁ X₂ e).trans
      (congrArg (unionColour hs X₁ X₂) (he₂ e).symm)) _ (fun f => ?_) fun f => ?_
  · simp only [relabelVertices, vertex_congr (unionVertices hs _ _ _ _ ψ₁ ψ₂) (hf₁ f),
      unionVertices_left, partVertex, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl
  · simp only [relabelVertices, vertex_congr (unionVertices hs _ _ _ _ ψ₁ ψ₂) (hf₂ f),
      unionVertices_right, partVertex, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

end ShortProofs.TuraevViroExtended

end
