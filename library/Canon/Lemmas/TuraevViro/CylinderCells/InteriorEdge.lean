import Canon.Lemmas.StringNet.LoopAlgebra
import Canon.Lemmas.StringNet.Recolour
import Canon.Lemmas.StringNet.Weights
import Canon.Lemmas.TuraevViro.CylinderCells.EdgeSum

/-!
# The label of an edge in the interior

The pairings of the vector of a labelled combinatorial 3-manifold are additive in the label of an
edge in the interior.  So the sum over the labels of two strands along the edge is, up to the
dimension of the category, the sum over the labels of one strand.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant_eq_sum`: additivity in the
  label of an edge in the interior.
* `TuraevViro.CombinatorialThreeManifold.finsum_pairing_tensor`: the sum over the labels of two
  strands along the edge.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

variable {M : CombinatorialThreeManifold}

/-- Morphisms that are identities on the sides of a 2-cell act trivially on the colours of the
2-cell seen from outside. -/
theorem heq_actOuter {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    (o : M.EdgeOrientation) (b : M.FirstSides) {X Y : M.toCellGluing.MEdge → C}
    {α : ∀ e, X e ⟶ Y e} {γ : ∀ e, Y e ⟶ X e} {i : Σ p, M.Face p}
    (h : ∀ d ∈ M.sides b i, ∀ e, M.toCellGluing.edgeOf d = e →
      X e = Y e ∧ HEq (α e) (𝟙 (X e)) ∧ HEq (γ e) (𝟙 (X e))) (x : M.outerColours o b X i) :
    HEq (M.actOuter o b (fun _ => α) (fun _ => γ) i x) x := by
  have key : ∀ (s : Bool) {A B : C} (_ : A = B) {f : A ⟶ B} {g : B ⟶ A} (_ : HEq f (𝟙 A))
      (_ : HEq g (𝟙 A)), signed s A = signed s B ∧ HEq (signedMap s f g) (𝟙 (signed s A)) := by
    rintro s A _ rfl f g hf hg
    rw [eq_of_heq hf, eq_of_heq hg]
    exact ⟨rfl, heq_of_eq (signedMap_id s A)⟩
  have hcomp : ∀ {A B : C} (_ : A = B) {f : A ⟶ B} (_ : HEq f (𝟙 A)) (x : 𝟙_ C ⟶ A),
      HEq (x ≫ f) x := by
    rintro A _ rfl f hf x
    rw [eq_of_heq hf, Category.comp_id]
  obtain ⟨h₁, h₂⟩ := heq_listMap_id
    (A := leg (M.sphere i.1).mirror (mirrorOrientation _ (o.onCell i.1)) (M.cellLabel X i.1))
    (B := leg (M.sphere i.1).mirror (mirrorOrientation _ (o.onCell i.1)) (M.cellLabel Y i.1))
    (fun d => signedMap _ (α (Quot.mk _ ⟨i.1, (M.sphere i.1).mirror.edge d⟩))
      (γ (Quot.mk _ ⟨i.1, (M.sphere i.1).mirror.edge d⟩)))
    (walk (M.sphere i.1).mirror ((mirrorBase (M.sphere i.1) (b.1 i.1)).1 i.2)) fun d hd => by
      have hs : M.toCellGluing.flip ⟨i.1, d⟩ ∈ M.sides b i := by
        change d ∈ walk (M.sphere i.1).mirror ((M.sphere i.1).rot _) at hd
        rw [walk_mirror_rot (M.sphere i.1) (M' := (M.sphere i.1).mirror) rfl rfl,
          List.mem_map] at hd
        obtain ⟨y, hy, rfl⟩ := hd
        rw [M.sides_eq_map_walk]
        refine List.mem_map.2 ⟨y, List.mem_reverse.1 hy, ?_⟩
        exact congrArg (Sigma.mk i.1) ((M.sphere i.1).flip_flip y).symm
      obtain ⟨he, hα, hγ⟩ := h _ hs _ (M.edgeOf_flip _)
      exact key _ he hα hγ
  exact hcomp h₁ h₂ x

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (o : M.EdgeOrientation) (b : M.FirstSides)

/-- **The vector of a labelled manifold is additive in the label of an edge in the interior.** -/
theorem dualDistrib_labelledInvariant_eq_sum {e₀ : M.toCellGluing.MEdge}
    (he₀ : ¬ M.toCellGluing.IsBoundaryEdge e₀) {X : C → M.toCellGluing.MEdge → C}
    (hX : ∀ A, X A e₀ = A) (hX' : ∀ A B, ∀ e ≠ e₀, X A e = X B e)
    {ψ : ∀ A (t : M.BoundaryFace), M.outerColours o b (X A) t.1}
    (hψ : ∀ A B t, HEq (ψ A t) (ψ B t)) {A : C} {J : Type*} [Fintype J] {B : J → C}
    (ι : ∀ j, B j ⟶ A) (π : ∀ j, A ⟶ B j) (hιπ : ∀ j, ι j ≫ π j = 𝟙 (B j))
    (hsum : ∑ j, π j ≫ ι j = 𝟙 A) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b (X A) t.1.1 t.1.2 (ψ A t))
        (M.labelledInvariant k o b (X A)) =
      ∑ j, PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b (X (B j)) t.1.1 t.1.2 (ψ (B j) t))
        (M.labelledInvariant k o b (X (B j))) := by
  classical
  let f : ∀ {A B : C}, (A ⟶ B) → ∀ e, X A e ⟶ X B e := fun {A B} g e =>
    if h : e = e₀ then eqToHom (h ▸ hX A) ≫ g ≫ eqToHom (h ▸ (hX B).symm) else eqToHom (hX' A B e h)
  have h₁ : ∀ {A B : C} (g : A ⟶ B), f g e₀ = eqToHom (hX A) ≫ g ≫ eqToHom (hX B).symm := fun g =>
    dif_pos rfl
  have h₂ : ∀ {A B : C} (g : A ⟶ B) {e} (h : e ≠ e₀), f g e = eqToHom (hX' A B e h) := fun g _ h =>
    dif_neg h
  have h₃ : ∀ {A B : C} (g : A ⟶ B) {e} (_ : e ≠ e₀), HEq (f g e) (𝟙 (X A e)) ∧
      HEq (f g e) (𝟙 (X B e)) := fun {A B} g e h => by
    rw [h₂ g h]
    have key : ∀ {P Q : C} (h : P = Q), HEq (eqToHom h) (𝟙 P) ∧ HEq (eqToHom h) (𝟙 Q) := by
      rintro P _ rfl
      exact ⟨.rfl, .rfl⟩
    exact key _
  have hφ : ∀ j t, M.actOuter o b (fun _ => f (π j)) (fun _ => f (ι j)) t.1 (ψ A t) =
      ψ (B j) t := fun j t => eq_of_heq <| by
    refine (heq_actOuter o b (fun d hd e he => ?_) (ψ A t)).trans (hψ A (B j) t)
    have he' : e ≠ e₀ := fun h => he₀ ⟨d, M.not_isInterior_of_mem_sides b t hd, he.trans h⟩
    exact ⟨hX' _ _ e he', (h₃ (π j) he').1, (h₃ (ι j) he').2⟩
  have key : ∀ {P Q : C} (h : P = Q) (g : J → (Q ⟶ Q)), ∑ j, g j = 𝟙 Q →
      ∑ j, eqToHom h ≫ g j ≫ eqToHom h.symm = 𝟙 P := by
    rintro P _ rfl g hg
    simpa using hg
  have h₄ := M.dualDistrib_labelledInvariant_edgeSum k o b (fun j => f (ι j)) (fun j => f (π j))
    (fun j e => ?_) e₀ (fun j e he => ?_) ?_ (ψ A)
  · simp only [hφ] at h₄
    exact h₄
  · by_cases he : e = e₀
    · subst he
      simp [h₁, reassoc_of% hιπ]
    · simp [h₂ _ he]
  · simp [h₂ _ he]
  · simpa [h₁] using key (hX A) _ hsum

/-- **Two strands along an edge in the interior.**  The sum of the pairings over the simple labels
of two parallel strands, with the dimensions as weights, is the sum over the labels of one strand
times the dimension of the category. -/
theorem finsum_pairing_tensor {e₀ : M.toCellGluing.MEdge}
    (he₀ : ¬ M.toCellGluing.IsBoundaryEdge e₀) {X : C → M.toCellGluing.MEdge → C}
    (hX : ∀ A, X A e₀ = A) (hX' : ∀ A B, ∀ e ≠ e₀, X A e = X B e)
    {ψ : ∀ A (t : M.BoundaryFace), M.outerColours o b (X A) t.1}
    (hψ : ∀ A B t, HEq (ψ A t) (ψ B t)) {Dg : k} (hD : Dg ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out)
    {Q : C → k} (hQ : ∀ A, Q A = PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b (X A) t.1.1 t.1.2 (ψ A t))
        (M.labelledInvariant k o b (X A))) :
    ∑ᶠ p : Bool → SimpleClass C, (∏ᶠ t, PivotalCategoryB.scalarDim k (p t).out) *
        Q ((p true).out ⊗ (p false).out) =
      Dg ^ 2 * ∑ᶠ a : SimpleClass C, PivotalCategoryB.scalarDim k a.out * Q a.out := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hadd := eq_sum_finrank_smul_of_additive k Q fun A D => by
    rw [hQ, dualDistrib_labelledInvariant_eq_sum k o b he₀ hX hX' hψ D.ι D.π D.ι_π D.total]
    exact Finset.sum_congr rfl fun j _ => (hQ _).symm
  have hleft := sum_scalarDim_smul_tensor_left k Q hadd
  rw [sq_eq_finsum_scalarDim_sq k hD]
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_bool]
  rw [← (Equiv.boolArrowEquivProd (SimpleClass C)).symm.sum_comp, Fintype.sum_prod_type_right,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg (PivotalCategoryB.scalarDim k a.out * ·) (hleft a.out)
  simp only [smul_eq_mul, Finset.mul_sum] at h ⊢
  refine Eq.trans (Finset.sum_congr rfl fun c _ => mul_assoc _ _ _)
    (h.trans (Finset.sum_congr rfl fun c _ => ?_))
  ring

end TuraevViro.CombinatorialThreeManifold
