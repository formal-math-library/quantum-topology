/-
Disjoint unions of three surfaces in either grouping.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Operator

/-!
# Three parts of a decomposition

A decomposition made of three parts is the union of the first two and the third and the union of
the first and the last two.  The unions of states in the two groupings agree.

## Main results

* `ShortProofs.TuraevViro.CellEmbedding.spaceUnion_assoc`: the groupings agree.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViro.CellEmbedding

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ D₄ V₄ E₄ F₄ D₅ V₅ E₅ F₅ D V E F : Type t}
  [Finite D₁] [Finite D₂] [Finite D₃] [Finite D₄] [Finite D₅] [Finite D]
  {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁}
  {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
  {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₂ : Orientation M₂}
  {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
  {M₃ : CombinatorialMapB D₃ V₃ E₃ F₃} {o₃ : Orientation M₃}
  {base₃ : {b : F₃ → D₃ // ∀ f, M₃.face (b f) = f}}
  {M₄ : CombinatorialMapB D₄ V₄ E₄ F₄} {o₄ : Orientation M₄}
  {base₄ : {b : F₄ → D₄ // ∀ f, M₄.face (b f) = f}}
  {M₅ : CombinatorialMapB D₅ V₅ E₅ F₅} {o₅ : Orientation M₅}
  {base₅ : {b : F₅ → D₅ // ∀ f, M₅.face (b f) = f}}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {a₁ : CellEmbedding M₁ o₁ base₁.1 M₄ o₄ base₄.1} {a₂ : CellEmbedding M₂ o₂ base₂.1 M₄ o₄ base₄.1}
  {b₂ : CellEmbedding M₂ o₂ base₂.1 M₅ o₅ base₅.1} {b₃ : CellEmbedding M₃ o₃ base₃.1 M₅ o₅ base₅.1}
  {c₄ : CellEmbedding M₄ o₄ base₄.1 M o base.1} {c₃ : CellEmbedding M₃ o₃ base₃.1 M o base.1}
  {d₁ : CellEmbedding M₁ o₁ base₁.1 M o base.1} {d₅ : CellEmbedding M₅ o₅ base₅.1 M o base.1}
  (ha : IsUnion a₁ a₂) (hb : IsUnion b₂ b₃) (hc : IsUnion c₄ c₃) (hd : IsUnion d₁ d₅)
  (he₁ : ∀ e, c₄.edge (a₁.edge e) = d₁.edge e)
  (he₂ : ∀ e, c₄.edge (a₂.edge e) = d₅.edge (b₂.edge e))
  (he₃ : ∀ e, c₃.edge e = d₅.edge (b₃.edge e))
  (hf₁ : ∀ f, c₄.face (a₁.face f) = d₁.face f)
  (hf₂ : ∀ f, c₄.face (a₂.face f) = d₅.face (b₂.face f))
  (hf₃ : ∀ f, c₃.face f = d₅.face (b₃.face f))
  (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Y₃ : F₃ → Option (Center C)}
  {Y₄ : F₄ → Option (Center C)} {Y₅ : F₅ → Option (Center C)} {Y : F → Option (Center C)}
  (ya₁ : ∀ f, Y₁ f = Y₄ (a₁.face f)) (ya₂ : ∀ f, Y₂ f = Y₄ (a₂.face f))
  (yb₂ : ∀ f, Y₂ f = Y₅ (b₂.face f)) (yb₃ : ∀ f, Y₃ f = Y₅ (b₃.face f))
  (yc₄ : ∀ f, Y₄ f = Y (c₄.face f)) (yc₃ : ∀ f, Y₃ f = Y (c₃.face f))
  (yd₁ : ∀ f, Y₁ f = Y (d₁.face f)) (yd₅ : ∀ f, Y₅ f = Y (d₅.face f))

omit [Preadditive C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] in
/-- A vector on a cell carried into the same cell of the whole in two ways. -/
theorem eqToHom_factor_congr {W : F → C} {x : ∀ f, 𝟙_ C ⟶ W f} {f f' : F} (h : f = f')
    {Z : C} (ψ : 𝟙_ C ⟶ Z) (p : Z = W f) (q : Z = W f') (hx : x f = ψ ≫ eqToHom p) :
    x f' = ψ ≫ eqToHom q := by
  subst h
  exact hx

include he₁ he₂ he₃ hf₁ hf₂ hf₃ in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The unions of three states in the two groupings agree.** -/
theorem spaceUnion_assoc (x : extendedStateSpace k C M₁ o₁ base₁ Y₁)
    (y : extendedStateSpace k C M₂ o₂ base₂ Y₂) (z : extendedStateSpace k C M₃ o₃ base₃ Y₃) :
    spaceUnion hc k yc₄ yc₃ (spaceUnion ha k ya₁ ya₂ (x ⊗ₜ y) ⊗ₜ z) =
      spaceUnion hd k yd₁ yd₅ (x ⊗ₜ spaceUnion hb k yb₂ yb₃ (y ⊗ₜ z)) := by
  classical
  revert x y z
  suffices h : ∀ l₁ ψ₁ l₂ ψ₂ l₃ ψ₃,
      spaceUnion hc k yc₄ yc₃ (spaceUnion ha k ya₁ ya₂
          (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ (PiTensorProduct.tprod k ψ₁) ⊗ₜ
            discLabelIncl k M₂ o₂ base₂ Y₂ l₂ (PiTensorProduct.tprod k ψ₂)) ⊗ₜ
          discLabelIncl k M₃ o₃ base₃ Y₃ l₃ (PiTensorProduct.tprod k ψ₃)) =
        spaceUnion hd k yd₁ yd₅
          (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ (PiTensorProduct.tprod k ψ₁) ⊗ₜ
            spaceUnion hb k yb₂ yb₃ (discLabelIncl k M₂ o₂ base₂ Y₂ l₂
              (PiTensorProduct.tprod k ψ₂) ⊗ₜ
              discLabelIncl k M₃ o₃ base₃ Y₃ l₃ (PiTensorProduct.tprod k ψ₃))) by
    intro x y z
    have key : spaceUnion hc k yc₄ yc₃ ∘ₗ TensorProduct.map (spaceUnion ha k ya₁ ya₂)
          LinearMap.id ∘ₗ (TensorProduct.assoc k _ _ _).symm.toLinearMap =
        spaceUnion hd k yd₁ yd₅ ∘ₗ
          TensorProduct.map LinearMap.id (spaceUnion hb k yb₂ yb₃) := by
      refine TensorProduct.ext (discLabelIncl_hom_ext k M₁ o₁ base₁ Y₁ fun l₁ x₁ => ?_)
      refine spaceUnion_hom_ext k fun l₂ x₂ l₃ x₃ => ?_
      induction x₁ using PiTensorProduct.induction_on with
      | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
      | smul_tprod s₁ ψ₁ =>
      induction x₂ using PiTensorProduct.induction_on with
      | add u u' hu hu' => simp only [map_add, TensorProduct.add_tmul, hu, hu']
      | smul_tprod s₂ ψ₂ =>
      induction x₃ using PiTensorProduct.induction_on with
      | add u u' hu hu' => simp only [map_add, TensorProduct.tmul_add, hu, hu']
      | smul_tprod s₃ ψ₃ =>
        simpa [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul,
          ← TensorProduct.smul_tmul'] using congrArg (fun w => (s₃ * s₂ * s₁) • w)
            (h l₁ ψ₁ l₂ ψ₂ l₃ ψ₃)
    exact LinearMap.congr_fun key (x ⊗ₜ (y ⊗ₜ z))
  intro l₁ ψ₁ l₂ ψ₂ l₃ ψ₃
  let l₄ := (splitEdges ha (SimpleClass C)).symm (l₁, l₂)
  let l := (splitEdges hc (SimpleClass C)).symm (l₄, l₃)
  let l₅ : E₅ → SimpleClass C := fun e => l (d₅.edge e)
  have hl₄ : ∀ e, l₄ e = l (c₄.edge e) := fun e => (splitEdges_symm_fst hc (l₄, l₃) e).symm
  have hl₃ : ∀ e, l₃ e = l (c₃.edge e) := fun e => (splitEdges_symm_snd hc (l₄, l₃) e).symm
  have hla₁ : ∀ e, l₁ e = l₄ (a₁.edge e) := fun e => (splitEdges_symm_fst ha (l₁, l₂) e).symm
  have hla₂ : ∀ e, l₂ e = l₄ (a₂.edge e) := fun e => (splitEdges_symm_snd ha (l₁, l₂) e).symm
  have hlb₂ : ∀ e, l₂ e = l₅ (b₂.edge e) := fun e =>
    ((hla₂ e).trans (hl₄ _)).trans (congrArg l (he₂ e))
  have hlb₃ : ∀ e, l₃ e = l₅ (b₃.edge e) := fun e => (hl₃ e).trans (congrArg l (he₃ e))
  have hld₁ : ∀ e, l₁ e = l (d₁.edge e) := fun e =>
    ((hla₁ e).trans (hl₄ _)).trans (congrArg l (he₁ e))
  have hout : ∀ {α : Type t} {p q : α → SimpleClass C} (_ : ∀ e, p e = q e) e,
      (p e).out = (q e).out := fun hpq e => congrArg (fun i : SimpleClass C => i.out) (hpq e)
  obtain ⟨u₄, hu₁, hu₂⟩ := exists_eq_of_bijective_elim ha.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y₄ f) (boundaryWord M₄ o₄ base₄.1 (fun e => (l₄ e).out) f))
    (fun f => a₁.factorMap (X := fun e => (l₄ e).out) (hout hla₁) ya₁ k f (ψ₁ f))
    (fun f => a₂.factorMap (X := fun e => (l₄ e).out) (hout hla₂) ya₂ k f (ψ₂ f))
  obtain ⟨u₅, hu₂', hu₃⟩ := exists_eq_of_bijective_elim hb.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y₅ f) (boundaryWord M₅ o₅ base₅.1 (fun e => (l₅ e).out) f))
    (fun f => b₂.factorMap (X := fun e => (l₅ e).out) (hout hlb₂) yb₂ k f (ψ₂ f))
    (fun f => b₃.factorMap (X := fun e => (l₅ e).out) (hout hlb₃) yb₃ k f (ψ₃ f))
  obtain ⟨u, hv₄, hv₃⟩ := exists_eq_of_bijective_elim hc.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
    (fun f => c₄.factorMap (X := fun e => (l e).out) (hout hl₄) yc₄ k f (u₄ f))
    (fun f => c₃.factorMap (X := fun e => (l e).out) (hout hl₃) yc₃ k f (ψ₃ f))
  rw [spaceUnion_incl ha k ya₁ ya₂ (l := l₄) hla₁ hla₂,
    spaceUnion_incl hb k yb₂ yb₃ (l := l₅) hlb₂ hlb₃]
  simp only [labelledUnion]
  rw [tensorUnion_tprod ha.face _ _ ψ₁ ψ₂ u₄ hu₁ hu₂,
    tensorUnion_tprod hb.face _ _ ψ₂ ψ₃ u₅ hu₂' hu₃,
    spaceUnion_incl hc k yc₄ yc₃ (l := l) hl₄ hl₃,
    spaceUnion_incl hd k yd₁ yd₅ (l := l) hld₁ (fun _ => rfl)]
  simp only [labelledUnion]
  rw [tensorUnion_tprod hc.face _ _ u₄ ψ₃ u hv₄ hv₃]
  refine congrArg _ (tensorUnion_tprod hd.face _ _ ψ₁ u₅ u (fun f => ?_) fun f => ?_).symm
  · refine eqToHom_factor_congr (hf₁ f) (ψ₁ f) ((a₁.discWord_eq (hout hla₁) ya₁ f).trans
      (c₄.discWord_eq (hout hl₄) yc₄ (a₁.face f))) _ ?_
    rw [hv₄, hu₁]
    simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
  · obtain ⟨g | g, rfl⟩ := hb.face.2 f
    · show u (d₅.face (b₂.face g)) = d₅.factorMap _ _ k _ (u₅ (b₂.face g))
      rw [hu₂']
      simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
      refine eqToHom_factor_congr (hf₂ g) (ψ₂ g) ((a₂.discWord_eq (hout hla₂) ya₂ g).trans
        (c₄.discWord_eq (hout hl₄) yc₄ (a₂.face g))) _ ?_
      rw [hv₄, hu₂]
      simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
    · show u (d₅.face (b₃.face g)) = d₅.factorMap _ _ k _ (u₅ (b₃.face g))
      rw [hu₃]
      simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
      refine eqToHom_factor_congr (hf₃ g) (ψ₃ g) (c₃.discWord_eq (hout hl₃) yc₃ g) _ ?_
      exact hv₃ g

end ShortProofs.TuraevViro.CellEmbedding
