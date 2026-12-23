import Canon.Other.Proofs.Category.GradedProjective.Shift
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Induction of graded projective modules along a bilinear homomorphism

A bilinear map `φ : A × B → C` of graded algebras that is multiplicative and adds degrees (a
non-unital homomorphism out of `A ⊗ B`) sends summands cut out by matrices `E` and `F` to the one
cut out by the matrix with entries `φ (E i j, F i' j')`: the module induced from `P ⊗ Q` along
`φ`. It is additive and compatible with shifts in each variable, and so gives a bilinear map of
Grothendieck groups.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory TensorProduct

variable {k A B C : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C]
  [Algebra k C] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C}
  [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞]
  (φ : A ⊗[k] B →ₙₐ[k] C)
  (hφ : ∀ ⦃i j : ℤ⦄ ⦃a : A⦄ ⦃b : B⦄, a ∈ 𝒜 i → b ∈ ℬ j → φ (a ⊗ₜ b) ∈ 𝒞 (i + j))

/-- The matrix of `φ` applied to all pairs of entries. -/
def pairMatrix {l m n p : Type*} :
    Matrix l m A →ₗ[k] Matrix n p B →ₗ[k] Matrix (l × n) (m × p) C :=
  Matrix.kroneckerMapBilinear (TensorProduct.curry (φ : A ⊗[k] B →ₗ[k] C))

@[simp] lemma pairMatrix_apply {l m n p : Type*} (M : Matrix l m A) (N : Matrix n p B)
    (i : l × n) (j : m × p) : pairMatrix φ M N i j = φ (M i.1 j.1 ⊗ₜ N i.2 j.2) := rfl

lemma pairMatrix_mul {l m n l' m' n' : Type*} [Fintype m] [Fintype m'] (M : Matrix l m A)
    (M' : Matrix m n A) (N : Matrix l' m' B) (N' : Matrix m' n' B) :
    pairMatrix φ M N * pairMatrix φ M' N' = pairMatrix φ (M * M') (N * N') :=
  (Matrix.kroneckerMapBilinear_mul_mul _ (fun a b a' b' => by
    show φ ((a * b) ⊗ₜ (a' * b')) = φ (a ⊗ₜ a') * φ (b ⊗ₜ b')
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]) M M' N N').symm

omit [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞] in
include hφ in
lemma pairMatrix_mem {l m n p : Type*} {a : l → ℤ} {a' : m → ℤ} {b : n → ℤ} {b' : p → ℤ}
    {M : Matrix l m A} {N : Matrix n p B} (hM : ∀ i j, M i j ∈ 𝒜 (a i - a' j))
    (hN : ∀ i j, N i j ∈ ℬ (b i - b' j)) (i : l × n) (j : m × p) :
    pairMatrix φ M N i j ∈ 𝒞 (a i.1 + b i.2 - (a' j.1 + b' j.2)) := by
  rw [pairMatrix_apply, add_sub_add_comm]
  exact hφ (hM i.1 j.1) (hN i.2 j.2)

/-- The module induced from `X ⊗ Y` along `φ`. -/
@[simps index deg idem]
def pairObj (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) : GradedProjective 𝒞 where
  index := X.index × Y.index
  deg i := X.deg i.1 + Y.deg i.2
  idem := pairMatrix φ X.idem Y.idem
  idem_mem := pairMatrix_mem φ hφ X.idem_mem Y.idem_mem
  idem_mul_idem := by rw [pairMatrix_mul, X.idem_mul_idem, Y.idem_mul_idem]

variable {X X' X'' : GradedProjective 𝒜} {Y Y' Y'' : GradedProjective ℬ}

/-- The map induced from a pair of maps. -/
def pairMap (f : X ⟶ X') (g : Y ⟶ Y') : pairObj φ hφ X Y ⟶ pairObj φ hφ X' Y' :=
  homMk (pairMatrix φ (matrix f) (matrix g)) (pairMatrix_mem φ hφ (matrix_mem f) (matrix_mem g))
    ((pairMatrix_mul φ X.idem (matrix f) Y.idem (matrix g)).trans
      (by rw [idem_mul_matrix, idem_mul_matrix]))
    ((pairMatrix_mul φ (matrix f) X'.idem (matrix g) Y'.idem).trans
      (by rw [matrix_mul_idem, matrix_mul_idem]))

@[simp] lemma matrix_pairMap (f : X ⟶ X') (g : Y ⟶ Y') :
    matrix (pairMap φ hφ f g) = pairMatrix φ (matrix f) (matrix g) := rfl

lemma pairMap_id (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) :
    pairMap φ hφ (𝟙 X) (𝟙 Y) = 𝟙 (pairObj φ hφ X Y) := rfl

lemma pairMap_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    pairMap φ hφ (f ≫ f') (g ≫ g') = pairMap φ hφ f g ≫ pairMap φ hφ f' g' :=
  hom_ext (pairMatrix_mul φ _ _ _ _).symm

/-- Induction along `φ` as a functor of the first variable. -/
@[simps obj]
def pairLeft (Y : GradedProjective ℬ) : GradedProjective 𝒜 ⥤ GradedProjective 𝒞 where
  obj X := pairObj φ hφ X Y
  map f := pairMap φ hφ f (𝟙 Y)
  map_id X := pairMap_id φ hφ X Y
  map_comp f g := by rw [← pairMap_comp, Category.id_comp]

/-- Induction along `φ` as a functor of the second variable. -/
@[simps obj]
def pairRight (X : GradedProjective 𝒜) : GradedProjective ℬ ⥤ GradedProjective 𝒞 where
  obj Y := pairObj φ hφ X Y
  map g := pairMap φ hφ (𝟙 X) g
  map_id Y := pairMap_id φ hφ X Y
  map_comp f g := by rw [← pairMap_comp, Category.id_comp]

instance (Y : GradedProjective ℬ) : (pairLeft φ hφ Y).Additive where
  map_add {_ _ f g} := hom_ext <|
    LinearMap.map_add₂ (pairMatrix φ) (matrix f) (matrix g) _

instance (X : GradedProjective 𝒜) : (pairRight φ hφ X).Additive where
  map_add {_ _ f g} := hom_ext <| map_add (pairMatrix φ _) (matrix f) (matrix g)

/-- Induction commutes with a shift in the first variable. -/
def pairShiftLeftIso (n : ℤ) (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) :
    (shift n).obj (pairObj φ hφ X Y) ≅ pairObj φ hφ ((shift n).obj X) Y :=
  isoOfEquiv (X := (shift n).obj (pairObj φ hφ X Y)) (Y := pairObj φ hφ ((shift n).obj X) Y)
    (Equiv.refl (X.index × Y.index))
    (fun i => show X.deg i.1 + n + Y.deg i.2 = X.deg i.1 + Y.deg i.2 + n from add_right_comm _ _ _)
    (Matrix.submatrix_id_id (pairMatrix φ X.idem Y.idem)).symm

/-- Induction commutes with a shift in the second variable. -/
def pairShiftRightIso (n : ℤ) (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) :
    (shift n).obj (pairObj φ hφ X Y) ≅ pairObj φ hφ X ((shift n).obj Y) :=
  isoOfEquiv (X := (shift n).obj (pairObj φ hφ X Y)) (Y := pairObj φ hφ X ((shift n).obj Y))
    (Equiv.refl (X.index × Y.index))
    (fun i => show X.deg i.1 + (Y.deg i.2 + n) = X.deg i.1 + Y.deg i.2 + n from
      (add_assoc _ _ _).symm)
    (Matrix.submatrix_id_id (pairMatrix φ X.idem Y.idem)).symm

/-- Induction with a fixed second variable, on Grothendieck groups. -/
def K0.pairLeftHom (Y : GradedProjective ℬ) : K0 𝒜 →ₗ[LaurentPolynomial ℤ] K0 𝒞 :=
  let f : K0 𝒜 →+ K0 𝒞 := SplitK0.map (pairLeft φ hφ Y)
  { f with
    map_smul' := K0.map_smul_of_shift f fun n X => by
      refine (SplitK0.map_of (pairLeft φ hφ Y) ((shift n).obj X)).trans ?_
      refine (K0.of_eq_of_iso (pairShiftLeftIso φ hφ n X Y).symm).trans ?_
      rw [← K0.T_smul_of]
      exact congrArg _ (SplitK0.map_of (pairLeft φ hφ Y) X).symm }

@[simp] lemma K0.pairLeftHom_of (Y : GradedProjective ℬ) (X : GradedProjective 𝒜) :
    K0.pairLeftHom φ hφ Y (K0.of X) = K0.of (pairObj φ hφ X Y) :=
  SplitK0.map_of (pairLeft φ hφ Y) X

lemma K0.hom_ext {M : Type*} [AddCommGroup M] [Module (LaurentPolynomial ℤ) M]
    {f g : K0 𝒜 →ₗ[LaurentPolynomial ℤ] M} (h : ∀ X, f (K0.of X) = g (K0.of X)) : f = g :=
  LinearMap.toAddMonoidHom_injective (SplitK0.hom_ext h)

/-- `Y ↦` induction with second variable `Y`, on Grothendieck groups. -/
def K0.pairAddHom : K0 ℬ →+ (K0 𝒜 →ₗ[LaurentPolynomial ℤ] K0 𝒞) :=
  SplitK0.lift (K0.pairLeftHom φ hφ)
    (fun Y Y' e => K0.hom_ext fun X => by
      rw [K0.pairLeftHom_of, K0.pairLeftHom_of]
      exact K0.of_eq_of_iso ((pairRight φ hφ X).mapIso e))
    (fun Y Y' b hb => K0.hom_ext fun X => by
      have := Limits.preservesBinaryBiproducts_of_preservesBiproducts (pairRight φ hφ X)
      rw [LinearMap.add_apply, K0.pairLeftHom_of, K0.pairLeftHom_of, K0.pairLeftHom_of]
      exact SplitK0.of_bicone ((pairRight φ hφ X).mapBinaryBicone b)
        (Limits.isBinaryBilimitOfPreserves _ hb))

@[simp] lemma K0.pairAddHom_of (Y : GradedProjective ℬ) :
    K0.pairAddHom φ hφ (K0.of Y) = K0.pairLeftHom φ hφ Y :=
  SplitK0.lift_of (K0.pairLeftHom φ hφ) _ _ Y

/-- The bilinear map of Grothendieck groups given by induction along `φ`. -/
def K0.pair :
    K0 𝒜 →ₗ[LaurentPolynomial ℤ] K0 ℬ →ₗ[LaurentPolynomial ℤ] K0 𝒞 :=
  LinearMap.flip
    { K0.pairAddHom φ hφ with
      map_smul' := K0.map_smul_of_shift (K0.pairAddHom φ hφ) fun n Y => K0.hom_ext fun X => by
        simp only [K0.pairAddHom_of, LinearMap.smul_apply, K0.pairLeftHom_of, K0.T_smul_of]
        exact (K0.of_eq_of_iso (pairShiftRightIso φ hφ n X Y)).symm }

@[simp] lemma K0.pair_of (X : GradedProjective 𝒜) (Y : GradedProjective ℬ) :
    K0.pair φ hφ (K0.of X) (K0.of Y) = K0.of (pairObj φ hφ X Y) :=
  (DFunLike.congr_fun (K0.pairAddHom_of φ hφ Y) (K0.of X)).trans (K0.pairLeftHom_of φ hφ Y X)

end Canon.GradedProjective
