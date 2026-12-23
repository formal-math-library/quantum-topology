import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Category
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Colouring

/-!
# Juxtaposition in the Temperley–Lieb category

Juxtaposition of morphisms is bilinear, unital and compatible with stacking.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory

namespace PlanarMatching

variable {n m k n' m' k' : ℕ}

open Matrix in
/-- Juxtaposition commutes with stacking and adds loop counts. -/
theorem tensor_comp_tensor (D : PlanarMatching n m) (D' : PlanarMatching n' m')
    (E : PlanarMatching m k) (E' : PlanarMatching m' k') :
    (D.tensor D').comp (E.tensor E') = (D.comp E).tensor (D'.comp E') ∧
      (D.tensor D').loopCount (E.tensor E') = D.loopCount E + D'.loopCount E' := by
  refine eq_of_pow_smul_colourMatrix_eq ?_
  rw [← colourMatrix_mul, colourMatrix_tensor, colourMatrix_tensor, colourMatrix_tensor,
    reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul,
    colourMatrix_mul, colourMatrix_mul]
  simp only [smul_kronecker, kronecker_smul, smul_smul, pow_add]
  rw [mul_comm (2 ^ D'.loopCount E')]
  rfl

end PlanarMatching

namespace TL

variable {R : Type u} [CommRing R] {δ : R} {n m k n' m' k' : ℕ}

/-- Juxtaposition of two scaled diagrams is the juxtaposed diagram with the product of the
scalars. -/
theorem tensorHom_single (D : PlanarMatching n m) (E : PlanarMatching n' m') (a b : R) :
    tensorHom δ (Finsupp.single D a) (Finsupp.single E b) =
      Finsupp.single (D.tensor E) (a * b) := by
  rw [tensorHom, Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp

/-- Juxtaposition as a bilinear map. -/
def tensorHomBilin :
    (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] (TLCat.of δ n' ⟶ TLCat.of δ m') →ₗ[R]
      (TLCat.of δ (n + n') ⟶ TLCat.of δ (m + m')) :=
  (basis δ n m).constr R fun D => (basis δ n' m').constr R fun E => diagram δ (D.tensor E)

/-- The bilinear juxtaposition sends two diagrams to their juxtaposition. -/
theorem tensorHomBilin_diagram (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    tensorHomBilin (diagram δ D) (diagram δ E) = diagram δ (D.tensor E) := by
  rw [← basis_apply, ← basis_apply δ E, tensorHomBilin, Module.Basis.constr_basis,
    Module.Basis.constr_basis]

/-- Induction on morphisms through diagrams. -/
theorem hom_induction {P : (TLCat.of δ n ⟶ TLCat.of δ m) → Prop} (h0 : P 0)
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsingle : ∀ (D : PlanarMatching n m) (a : R), P (a • diagram δ D))
    (f : TLCat.of δ n ⟶ TLCat.of δ m) : P f := by
  induction f using Finsupp.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd f g hf hg
  | single D a => exact (Finsupp.smul_single_one D a) ▸ hsingle D a

/-- Juxtaposition of morphisms is the bilinear map of juxtaposition. -/
theorem tensorHom_eq (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    tensorHom δ f g = tensorHomBilin f g := by
  induction f using Finsupp.induction_linear with
  | zero =>
    exact Finsupp.sum_zero_index.trans (LinearMap.congr_fun (map_zero tensorHomBilin) g).symm
  | add f f' hf hf' =>
    refine Eq.trans ?_ ((congrArg₂ (· + ·) hf hf').trans
      (LinearMap.congr_fun (map_add tensorHomBilin f f') g).symm)
    refine Finsupp.sum_add_index' (fun D => ?_) fun D a a' => ?_
    · simp
    · simp only [add_mul, Finsupp.single_add, Finsupp.sum_add]
  | single D a =>
    induction g using Finsupp.induction_linear with
    | zero => rw [map_zero, tensorHom]; simp
    | add g g' hg hg' =>
      refine Eq.trans ?_ ((congrArg₂ (· + ·) hg hg').trans (map_add _ g g').symm)
      rw [tensorHom, tensorHom, tensorHom, Finsupp.sum_single_index, Finsupp.sum_single_index,
        Finsupp.sum_single_index]
      · refine Finsupp.sum_add_index' (fun E => ?_) fun E b b' => ?_ <;> simp [mul_add]
      all_goals simp
    | single E b =>
      have h : tensorHomBilin (δ := δ) (a • diagram δ D) (b • diagram δ E) =
          (a * b) • diagram δ (D.tensor E) := by
        simp [tensorHomBilin_diagram, smul_smul, mul_comm b a]
      have hD : a • diagram δ D =
          (Finsupp.single D a : TLCat.of δ n ⟶ TLCat.of δ m) := Finsupp.smul_single_one D a
      have hE : b • diagram δ E =
          (Finsupp.single E b : TLCat.of δ n' ⟶ TLCat.of δ m') := Finsupp.smul_single_one E b
      rw [hD, hE] at h
      exact (tensorHom_single D E a b).trans (h.trans (Finsupp.smul_single_one _ _)).symm

/-- The juxtaposition of two diagram morphisms is the morphism of the juxtaposed diagram. -/
@[simp] theorem tensorHom_diagram (D : PlanarMatching n m) (E : PlanarMatching n' m') :
    tensorHom δ (diagram δ D) (diagram δ E) = diagram δ (D.tensor E) := by
  rw [tensorHom_eq, tensorHomBilin_diagram]

variable (f f' : TLCat.of δ n ⟶ TLCat.of δ m) (g g' : TLCat.of δ n' ⟶ TLCat.of δ m') (r : R)

/-- Juxtaposition is additive in the left factor. -/
theorem add_tensorHom : tensorHom δ (f + f') g = tensorHom δ f g + tensorHom δ f' g := by
  simp [tensorHom_eq]

/-- Juxtaposition is additive in the right factor. -/
theorem tensorHom_add : tensorHom δ f (g + g') = tensorHom δ f g + tensorHom δ f g' := by
  simp [tensorHom_eq]

/-- Juxtaposition preserves differences in the left factor. -/
theorem sub_tensorHom : tensorHom δ (f - f') g = tensorHom δ f g - tensorHom δ f' g := by
  simp [tensorHom_eq]

/-- Juxtaposition preserves differences in the right factor. -/
theorem tensorHom_sub : tensorHom δ f (g - g') = tensorHom δ f g - tensorHom δ f g' := by
  simp [tensorHom_eq]

/-- Juxtaposition commutes with scalars in the left factor. -/
theorem smul_tensorHom : tensorHom δ (r • f) g = r • tensorHom δ f g := by
  simp [tensorHom_eq]

/-- Juxtaposition commutes with scalars in the right factor. -/
theorem tensorHom_smul : tensorHom δ f (r • g) = r • tensorHom δ f g := by
  simp [tensorHom_eq]

/-- Juxtaposition with zero on the left is zero. -/
theorem zero_tensorHom :
    tensorHom δ (0 : TLCat.of δ n ⟶ TLCat.of δ m) g = 0 := by
  simp [tensorHom_eq]

/-- Juxtaposition with zero on the right is zero. -/
theorem tensorHom_zero :
    tensorHom δ f (0 : TLCat.of δ n' ⟶ TLCat.of δ m') = 0 := by
  simp [tensorHom_eq]

/-- The juxtaposition of two identities is an identity. -/
theorem tensorHom_id_id :
    tensorHom δ (𝟙 (TLCat.of δ n)) (𝟙 (TLCat.of δ m)) = 𝟙 (TLCat.of δ (n + m)) := by
  rw [← diagram_id, ← diagram_id, ← diagram_id, tensorHom_diagram, PlanarMatching.tensor_id]

/-- Two linear maps on morphisms agree if they agree on diagrams. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module R M]
    {F G : (TLCat.of δ n ⟶ TLCat.of δ m) →ₗ[R] M}
    (h : ∀ D, F (diagram δ D) = G (diagram δ D)) : F = G :=
  (basis δ n m).ext fun D => by simpa using h D

/-- The interchange law. -/
theorem tensorHom_comp (h : TLCat.of δ m ⟶ TLCat.of δ k) (h' : TLCat.of δ m' ⟶ TLCat.of δ k') :
    tensorHom δ f g ≫ tensorHom δ h h' = tensorHom δ (f ≫ h) (g ≫ h') := by
  induction f using hom_induction with
  | h0 => simp [zero_tensorHom]
  | hadd f₁ f₂ h₁ h₂ => simp [add_tensorHom, Preadditive.add_comp, h₁, h₂]
  | hsingle D a =>
    simp only [smul_tensorHom, Linear.smul_comp]
    congr 1
    induction g using hom_induction with
    | h0 => simp [tensorHom_zero]
    | hadd g₁ g₂ h₁ h₂ => simp [tensorHom_add, Preadditive.add_comp, h₁, h₂]
    | hsingle D' a' =>
      simp only [tensorHom_smul, Linear.smul_comp]
      congr 1
      induction h using hom_induction with
      | h0 => simp [zero_tensorHom]
      | hadd h₀ h₀' h₁ h₂ => simp [add_tensorHom, Preadditive.comp_add, h₁, h₂, -tensorHom_diagram]
      | hsingle E b =>
        simp only [smul_tensorHom, Linear.comp_smul]
        congr 1
        induction h' using hom_induction with
        | h0 => simp [tensorHom_zero]
        | hadd h₀ h₀' h₁ h₂ =>
          simp [tensorHom_add, Preadditive.comp_add, h₁, h₂, -tensorHom_diagram]
        | hsingle E' b' =>
          obtain ⟨he, hl⟩ := PlanarMatching.tensor_comp_tensor D D' E E'
          simp only [tensorHom_smul, Linear.comp_smul, tensorHom_diagram, diagram_comp, he, hl,
            smul_tensorHom, smul_smul, pow_add]
          congr 1
          ring

end TL

end Canon
