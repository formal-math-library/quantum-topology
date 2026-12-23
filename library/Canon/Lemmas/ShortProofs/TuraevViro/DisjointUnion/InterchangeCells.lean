/-
Two unions of pairs of unions of four decompositions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Assoc

/-!
# Four parts of a decomposition

A decomposition made of four parts is the union of the union of the first two and that of the
last two, and the union of that of the first and third and that of the second and fourth.  The
unions of states in the two pairings agree.

## Main results

* `ShortProofs.TuraevViro.CellEmbedding.spaceUnion_incl_pair`: four families of vertices as one.
* `ShortProofs.TuraevViro.CellEmbedding.spaceUnion_interchange`: the pairings agree.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViro.CellEmbedding

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat
open scoped TensorProduct

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ D₃ V₃ E₃ F₃ D₄ V₄ E₄ F₄ D₅ V₅ E₅ F₅ D₆ V₆ E₆ F₆ D₇ V₇ E₇ F₇
    D₈ V₈ E₈ F₈ D V E F : Type t}
  [Finite D₁] [Finite D₂] [Finite D₃] [Finite D₄] [Finite D₅] [Finite D₆] [Finite D₇] [Finite D₈]
  [Finite D]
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
  {M₆ : CombinatorialMapB D₆ V₆ E₆ F₆} {o₆ : Orientation M₆}
  {base₆ : {b : F₆ → D₆ // ∀ f, M₆.face (b f) = f}}
  {M₇ : CombinatorialMapB D₇ V₇ E₇ F₇} {o₇ : Orientation M₇}
  {base₇ : {b : F₇ → D₇ // ∀ f, M₇.face (b f) = f}}
  {M₈ : CombinatorialMapB D₈ V₈ E₈ F₈} {o₈ : Orientation M₈}
  {base₈ : {b : F₈ → D₈ // ∀ f, M₈.face (b f) = f}}
  {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {a₁ : CellEmbedding M₁ o₁ base₁.1 M₅ o₅ base₅.1} {a₂ : CellEmbedding M₂ o₂ base₂.1 M₅ o₅ base₅.1}
  {b₃ : CellEmbedding M₃ o₃ base₃.1 M₆ o₆ base₆.1} {b₄ : CellEmbedding M₄ o₄ base₄.1 M₆ o₆ base₆.1}
  {c₅ : CellEmbedding M₅ o₅ base₅.1 M o base.1} {c₆ : CellEmbedding M₆ o₆ base₆.1 M o base.1}
  {p₁ : CellEmbedding M₁ o₁ base₁.1 M₇ o₇ base₇.1} {p₃ : CellEmbedding M₃ o₃ base₃.1 M₇ o₇ base₇.1}
  {q₂ : CellEmbedding M₂ o₂ base₂.1 M₈ o₈ base₈.1} {q₄ : CellEmbedding M₄ o₄ base₄.1 M₈ o₈ base₈.1}
  {d₇ : CellEmbedding M₇ o₇ base₇.1 M o base.1} {d₈ : CellEmbedding M₈ o₈ base₈.1 M o base.1}
  (ha : IsUnion a₁ a₂) (hb : IsUnion b₃ b₄) (hc : IsUnion c₅ c₆)
  (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {Y₁ : F₁ → Option (Center C)} {Y₂ : F₂ → Option (Center C)} {Y₃ : F₃ → Option (Center C)}
  {Y₄ : F₄ → Option (Center C)} {Y₅ : F₅ → Option (Center C)} {Y₆ : F₆ → Option (Center C)}
  {Y₇ : F₇ → Option (Center C)} {Y₈ : F₈ → Option (Center C)} {Y : F → Option (Center C)}
  (ya₁ : ∀ f, Y₁ f = Y₅ (a₁.face f)) (ya₂ : ∀ f, Y₂ f = Y₅ (a₂.face f))
  (yb₃ : ∀ f, Y₃ f = Y₆ (b₃.face f)) (yb₄ : ∀ f, Y₄ f = Y₆ (b₄.face f))
  (yc₅ : ∀ f, Y₅ f = Y (c₅.face f)) (yc₆ : ∀ f, Y₆ f = Y (c₆.face f))
  (yp₁ : ∀ f, Y₁ f = Y₇ (p₁.face f)) (yp₃ : ∀ f, Y₃ f = Y₇ (p₃.face f))
  (yq₂ : ∀ f, Y₂ f = Y₈ (q₂.face f)) (yq₄ : ∀ f, Y₄ f = Y₈ (q₄.face f))
  (yd₇ : ∀ f, Y₇ f = Y (d₇.face f)) (yd₈ : ∀ f, Y₈ f = Y (d₈.face f))

open Classical in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Four families of vertices as one**: labels and vertices of the whole which restrict to
those of the four parts. -/
theorem spaceUnion_incl_pair {l₁ : E₁ → SimpleClass C} {l₂ : E₂ → SimpleClass C}
    {l₃ : E₃ → SimpleClass C} {l₄ : E₄ → SimpleClass C} {l : E → SimpleClass C}
    (h₁ : ∀ e, l₁ e = l (c₅.edge (a₁.edge e))) (h₂ : ∀ e, l₂ e = l (c₅.edge (a₂.edge e)))
    (h₃ : ∀ e, l₃ e = l (c₆.edge (b₃.edge e))) (h₄ : ∀ e, l₄ e = l (c₆.edge (b₄.edge e)))
    (ψ₁ : ∀ f, 𝟙_ C ⟶ discWord (Y₁ f) (boundaryWord M₁ o₁ base₁.1 (fun e => (l₁ e).out) f))
    (ψ₂ : ∀ f, 𝟙_ C ⟶ discWord (Y₂ f) (boundaryWord M₂ o₂ base₂.1 (fun e => (l₂ e).out) f))
    (ψ₃ : ∀ f, 𝟙_ C ⟶ discWord (Y₃ f) (boundaryWord M₃ o₃ base₃.1 (fun e => (l₃ e).out) f))
    (ψ₄ : ∀ f, 𝟙_ C ⟶ discWord (Y₄ f) (boundaryWord M₄ o₄ base₄.1 (fun e => (l₄ e).out) f))
    (u : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f))
    (hu₁ : ∀ f p, u (c₅.face (a₁.face f)) = ψ₁ f ≫ eqToHom p)
    (hu₂ : ∀ f p, u (c₅.face (a₂.face f)) = ψ₂ f ≫ eqToHom p)
    (hu₃ : ∀ f p, u (c₆.face (b₃.face f)) = ψ₃ f ≫ eqToHom p)
    (hu₄ : ∀ f p, u (c₆.face (b₄.face f)) = ψ₄ f ≫ eqToHom p) :
    spaceUnion hc k yc₅ yc₆
        (spaceUnion ha k ya₁ ya₂
            (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ (PiTensorProduct.tprod k ψ₁) ⊗ₜ
              discLabelIncl k M₂ o₂ base₂ Y₂ l₂ (PiTensorProduct.tprod k ψ₂)) ⊗ₜ
          spaceUnion hb k yb₃ yb₄
            (discLabelIncl k M₃ o₃ base₃ Y₃ l₃ (PiTensorProduct.tprod k ψ₃) ⊗ₜ
              discLabelIncl k M₄ o₄ base₄ Y₄ l₄ (PiTensorProduct.tprod k ψ₄))) =
      discLabelIncl k M o base Y l (PiTensorProduct.tprod k u) := by
  let l₅ : E₅ → SimpleClass C := fun e => l (c₅.edge e)
  let l₆ : E₆ → SimpleClass C := fun e => l (c₆.edge e)
  have hout : ∀ {α : Type t} {p q : α → SimpleClass C} (_ : ∀ e, p e = q e) e,
      (p e).out = (q e).out := fun hpq e => congrArg (fun i : SimpleClass C => i.out) (hpq e)
  obtain ⟨u₅, e₁, e₂⟩ := exists_eq_of_bijective_elim ha.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y₅ f) (boundaryWord M₅ o₅ base₅.1 (fun e => (l₅ e).out) f))
    (fun f => a₁.factorMap (X := fun e => (l₅ e).out) (hout h₁) ya₁ k f (ψ₁ f))
    (fun f => a₂.factorMap (X := fun e => (l₅ e).out) (hout h₂) ya₂ k f (ψ₂ f))
  obtain ⟨u₆, e₃, e₄⟩ := exists_eq_of_bijective_elim hb.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y₆ f) (boundaryWord M₆ o₆ base₆.1 (fun e => (l₆ e).out) f))
    (fun f => b₃.factorMap (X := fun e => (l₆ e).out) (hout h₃) yb₃ k f (ψ₃ f))
    (fun f => b₄.factorMap (X := fun e => (l₆ e).out) (hout h₄) yb₄ k f (ψ₄ f))
  rw [spaceUnion_incl ha k ya₁ ya₂ (l := l₅) h₁ h₂, spaceUnion_incl hb k yb₃ yb₄ (l := l₆) h₃ h₄]
  simp only [labelledUnion]
  rw [tensorUnion_tprod ha.face _ _ ψ₁ ψ₂ u₅ e₁ e₂, tensorUnion_tprod hb.face _ _ ψ₃ ψ₄ u₆ e₃ e₄,
    spaceUnion_incl hc k yc₅ yc₆ (l := l) (fun _ => rfl) fun _ => rfl]
  simp only [labelledUnion]
  refine congrArg _ (tensorUnion_tprod hc.face _ _ u₅ u₆ u (fun f => ?_) fun f => ?_)
  · obtain ⟨g | g, rfl⟩ := ha.face.2 f
    · show u (c₅.face (a₁.face g)) = c₅.factorMap _ _ k _ (u₅ (a₁.face g))
      rw [e₁, hu₁ g ((a₁.discWord_eq (hout h₁) ya₁ g).trans
        (c₅.discWord_eq (fun _ => rfl) yc₅ (a₁.face g)))]
      simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
    · show u (c₅.face (a₂.face g)) = c₅.factorMap _ _ k _ (u₅ (a₂.face g))
      rw [e₂, hu₂ g ((a₂.discWord_eq (hout h₂) ya₂ g).trans
        (c₅.discWord_eq (fun _ => rfl) yc₅ (a₂.face g)))]
      simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
  · obtain ⟨g | g, rfl⟩ := hb.face.2 f
    · show u (c₆.face (b₃.face g)) = c₆.factorMap _ _ k _ (u₆ (b₃.face g))
      rw [e₃, hu₃ g ((b₃.discWord_eq (hout h₃) yb₃ g).trans
        (c₆.discWord_eq (fun _ => rfl) yc₆ (b₃.face g)))]
      simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]
    · show u (c₆.face (b₄.face g)) = c₆.factorMap _ _ k _ (u₆ (b₄.face g))
      rw [e₄, hu₄ g ((b₄.discWord_eq (hout h₄) yb₄ g).trans
        (c₆.discWord_eq (fun _ => rfl) yc₆ (b₄.face g)))]
      simp only [factorMap, Linear.rightComp_apply, Category.assoc, eqToHom_trans]

variable (hp : IsUnion p₁ p₃) (hq : IsUnion q₂ q₄) (hd : IsUnion d₇ d₈)
  (he₁ : ∀ e, c₅.edge (a₁.edge e) = d₇.edge (p₁.edge e))
  (he₂ : ∀ e, c₅.edge (a₂.edge e) = d₈.edge (q₂.edge e))
  (he₃ : ∀ e, c₆.edge (b₃.edge e) = d₇.edge (p₃.edge e))
  (he₄ : ∀ e, c₆.edge (b₄.edge e) = d₈.edge (q₄.edge e))
  (hf₁ : ∀ f, c₅.face (a₁.face f) = d₇.face (p₁.face f))
  (hf₂ : ∀ f, c₅.face (a₂.face f) = d₈.face (q₂.face f))
  (hf₃ : ∀ f, c₆.face (b₃.face f) = d₇.face (p₃.face f))
  (hf₄ : ∀ f, c₆.face (b₄.face f) = d₈.face (q₄.face f))

include he₁ he₂ he₃ he₄ hf₁ hf₂ hf₃ hf₄ in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The unions of four states in the two pairings agree.** -/
theorem spaceUnion_interchange (x : extendedStateSpace k C M₁ o₁ base₁ Y₁)
    (y : extendedStateSpace k C M₂ o₂ base₂ Y₂) (z : extendedStateSpace k C M₃ o₃ base₃ Y₃)
    (w : extendedStateSpace k C M₄ o₄ base₄ Y₄) :
    spaceUnion hc k yc₅ yc₆
        (spaceUnion ha k ya₁ ya₂ (x ⊗ₜ y) ⊗ₜ spaceUnion hb k yb₃ yb₄ (z ⊗ₜ w)) =
      spaceUnion hd k yd₇ yd₈
        (spaceUnion hp k yp₁ yp₃ (x ⊗ₜ z) ⊗ₜ spaceUnion hq k yq₂ yq₄ (y ⊗ₜ w)) := by
  classical
  revert x y z w
  suffices h : ∀ l₁ ψ₁ l₂ ψ₂ l₃ ψ₃ l₄ ψ₄,
      spaceUnion hc k yc₅ yc₆
          (spaceUnion ha k ya₁ ya₂
              (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ (PiTensorProduct.tprod k ψ₁) ⊗ₜ
                discLabelIncl k M₂ o₂ base₂ Y₂ l₂ (PiTensorProduct.tprod k ψ₂)) ⊗ₜ
            spaceUnion hb k yb₃ yb₄
              (discLabelIncl k M₃ o₃ base₃ Y₃ l₃ (PiTensorProduct.tprod k ψ₃) ⊗ₜ
                discLabelIncl k M₄ o₄ base₄ Y₄ l₄ (PiTensorProduct.tprod k ψ₄))) =
        spaceUnion hd k yd₇ yd₈
          (spaceUnion hp k yp₁ yp₃
              (discLabelIncl k M₁ o₁ base₁ Y₁ l₁ (PiTensorProduct.tprod k ψ₁) ⊗ₜ
                discLabelIncl k M₃ o₃ base₃ Y₃ l₃ (PiTensorProduct.tprod k ψ₃)) ⊗ₜ
            spaceUnion hq k yq₂ yq₄
              (discLabelIncl k M₂ o₂ base₂ Y₂ l₂ (PiTensorProduct.tprod k ψ₂) ⊗ₜ
                discLabelIncl k M₄ o₄ base₄ Y₄ l₄ (PiTensorProduct.tprod k ψ₄))) by
    intro x y z w
    have key : spaceUnion hc k yc₅ yc₆ ∘ₗ
          TensorProduct.map (spaceUnion ha k ya₁ ya₂) (spaceUnion hb k yb₃ yb₄) =
        spaceUnion hd k yd₇ yd₈ ∘ₗ
          TensorProduct.map (spaceUnion hp k yp₁ yp₃) (spaceUnion hq k yq₂ yq₄) ∘ₗ
            (TensorProduct.tensorTensorTensorComm k _ _ _ _).toLinearMap := by
      refine TensorProduct.ext (spaceUnion_hom_ext k fun l₁ x₁ l₂ x₂ => ?_)
      refine spaceUnion_hom_ext k fun l₃ x₃ l₄ x₄ => ?_
      induction x₁ using PiTensorProduct.induction_on with
      | add u u' hu hu' =>
        simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply, hu, hu']
      | smul_tprod s₁ ψ₁ =>
      induction x₂ using PiTensorProduct.induction_on with
      | add u u' hu hu' =>
        simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, hu, hu']
      | smul_tprod s₂ ψ₂ =>
      induction x₃ using PiTensorProduct.induction_on with
      | add u u' hu hu' => simp only [map_add, TensorProduct.add_tmul, hu, hu']
      | smul_tprod s₃ ψ₃ =>
      induction x₄ using PiTensorProduct.induction_on with
      | add u u' hu hu' => simp only [map_add, TensorProduct.tmul_add, hu, hu']
      | smul_tprod s₄ ψ₄ =>
        simpa [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul,
          ← TensorProduct.smul_tmul', mul_comm, mul_left_comm, mul_assoc]
          using congrArg (fun w => (s₁ * s₂ * s₃ * s₄) • w) (h l₁ ψ₁ l₂ ψ₂ l₃ ψ₃ l₄ ψ₄)
    exact LinearMap.congr_fun key ((x ⊗ₜ y) ⊗ₜ (z ⊗ₜ w))
  intro l₁ ψ₁ l₂ ψ₂ l₃ ψ₃ l₄ ψ₄
  let l := (splitEdges hc (SimpleClass C)).symm ((splitEdges ha (SimpleClass C)).symm (l₁, l₂),
    (splitEdges hb (SimpleClass C)).symm (l₃, l₄))
  have h₁ : ∀ e, l₁ e = l (c₅.edge (a₁.edge e)) := fun e =>
    ((splitEdges_symm_fst hc _ _).trans (splitEdges_symm_fst ha _ e)).symm
  have h₂ : ∀ e, l₂ e = l (c₅.edge (a₂.edge e)) := fun e =>
    ((splitEdges_symm_fst hc _ _).trans (splitEdges_symm_snd ha _ e)).symm
  have h₃ : ∀ e, l₃ e = l (c₆.edge (b₃.edge e)) := fun e =>
    ((splitEdges_symm_snd hc _ _).trans (splitEdges_symm_fst hb _ e)).symm
  have h₄ : ∀ e, l₄ e = l (c₆.edge (b₄.edge e)) := fun e =>
    ((splitEdges_symm_snd hc _ _).trans (splitEdges_symm_snd hb _ e)).symm
  have hout : ∀ {α : Type t} {p q : α → SimpleClass C} (_ : ∀ e, p e = q e) e,
      (p e).out = (q e).out := fun hpq e => congrArg (fun i : SimpleClass C => i.out) (hpq e)
  obtain ⟨u₅, e₁, e₂⟩ := exists_eq_of_bijective_elim ha.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y (c₅.face f))
      (boundaryWord M o base.1 (fun e => (l e).out) (c₅.face f)))
    (fun f => ψ₁ f ≫ eqToHom ((a₁.discWord_eq (X := fun e => (l (c₅.edge e)).out) (hout h₁)
      ya₁ f).trans (c₅.discWord_eq (X := fun e => (l e).out) (fun _ => rfl)
      yc₅ (a₁.face f))))
    (fun f => ψ₂ f ≫ eqToHom ((a₂.discWord_eq (X := fun e => (l (c₅.edge e)).out) (hout h₂)
      ya₂ f).trans (c₅.discWord_eq (X := fun e => (l e).out) (fun _ => rfl)
      yc₅ (a₂.face f))))
  obtain ⟨u₆, e₃, e₄⟩ := exists_eq_of_bijective_elim hb.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y (c₆.face f))
      (boundaryWord M o base.1 (fun e => (l e).out) (c₆.face f)))
    (fun f => ψ₃ f ≫ eqToHom ((b₃.discWord_eq (X := fun e => (l (c₆.edge e)).out) (hout h₃)
      yb₃ f).trans (c₆.discWord_eq (X := fun e => (l e).out) (fun _ => rfl)
      yc₆ (b₃.face f))))
    (fun f => ψ₄ f ≫ eqToHom ((b₄.discWord_eq (X := fun e => (l (c₆.edge e)).out) (hout h₄)
      yb₄ f).trans (c₆.discWord_eq (X := fun e => (l e).out) (fun _ => rfl)
      yc₆ (b₄.face f))))
  obtain ⟨u, e₅, e₆⟩ := exists_eq_of_bijective_elim hc.face
    (N := fun f => 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) u₅ u₆
  have hu₁ : ∀ f p, u (c₅.face (a₁.face f)) = ψ₁ f ≫ eqToHom p := fun f _ =>
    (e₅ _).trans (e₁ f)
  have hu₂ : ∀ f p, u (c₅.face (a₂.face f)) = ψ₂ f ≫ eqToHom p := fun f _ =>
    (e₅ _).trans (e₂ f)
  have hu₃ : ∀ f p, u (c₆.face (b₃.face f)) = ψ₃ f ≫ eqToHom p := fun f _ =>
    (e₆ _).trans (e₃ f)
  have hu₄ : ∀ f p, u (c₆.face (b₄.face f)) = ψ₄ f ≫ eqToHom p := fun f _ =>
    (e₆ _).trans (e₄ f)
  rw [spaceUnion_incl_pair ha hb hc k ya₁ ya₂ yb₃ yb₄ yc₅ yc₆ h₁ h₂ h₃ h₄ ψ₁ ψ₂ ψ₃ ψ₄ u hu₁ hu₂
    hu₃ hu₄, spaceUnion_incl_pair hp hq hd k yp₁ yp₃ yq₂ yq₄ yd₇ yd₈
      (fun e => (h₁ e).trans (congrArg l (he₁ e))) (fun e => (h₃ e).trans (congrArg l (he₃ e)))
      (fun e => (h₂ e).trans (congrArg l (he₂ e))) (fun e => (h₄ e).trans (congrArg l (he₄ e)))
      ψ₁ ψ₃ ψ₂ ψ₄ u (fun f p => ?_) (fun f p => ?_) (fun f p => ?_) fun f p => ?_]
  · exact eqToHom_factor_congr (hf₁ f) _ ((a₁.discWord_eq (X := fun e => (l (c₅.edge e)).out)
      (hout h₁) ya₁ f).trans (c₅.discWord_eq (X := fun e => (l e).out)
        (fun _ => rfl) yc₅ _)) p (hu₁ f _)
  · exact eqToHom_factor_congr (hf₃ f) _ ((b₃.discWord_eq (X := fun e => (l (c₆.edge e)).out)
      (hout h₃) yb₃ f).trans (c₆.discWord_eq (X := fun e => (l e).out)
        (fun _ => rfl) yc₆ _)) p (hu₃ f _)
  · exact eqToHom_factor_congr (hf₂ f) _ ((a₂.discWord_eq (X := fun e => (l (c₅.edge e)).out)
      (hout h₂) ya₂ f).trans (c₅.discWord_eq (X := fun e => (l e).out)
        (fun _ => rfl) yc₅ _)) p (hu₂ f _)
  · exact eqToHom_factor_congr (hf₄ f) _ ((b₄.discWord_eq (X := fun e => (l (c₆.edge e)).out)
      (hout h₄) yb₄ f).trans (c₆.discWord_eq (X := fun e => (l e).out)
        (fun _ => rfl) yc₆ _)) p (hu₄ f _)

end ShortProofs.TuraevViro.CellEmbedding
