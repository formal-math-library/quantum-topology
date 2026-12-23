import Canon.Lemmas.MatrixFactorization.Splitting
import Canon.MatrixFactorization.Functors

/-!
# The splitting of the tensor product of two complexes with two terms

The tensor product of two complexes of graded factorizations with two terms each is split over
the four vertices of a square (`Splitting.square`); the edges of the square are entries of the
matrix of its differential (`Splitting.square_mat_fst`, `Splitting.square_mat_snd`).  The
summands of a splitting may be replaced by isomorphic objects (`Splitting.congrObj`), and the
square may be carried along an additive functor whose values at the vertices are known up to
isomorphism (`Splitting.squareMap`, `Splitting.squareMap_mat_fst`,
`Splitting.squareMap_mat_snd`).
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

namespace Splitting

section congrObj

variable {C : Type u} [Category.{v} C] [Preadditive C] {X : CochainComplex C ℤ} {T : Type}
  [Fintype T] (S : Splitting X T) (A : T → C) (e : ∀ t, S.obj t ≅ A t)

/-- The splitting obtained from a splitting by replacing every summand with an isomorphic
object. -/
def congrObj : Splitting X T where
  obj := A
  deg := S.deg
  ι k t := (e t).inv ≫ S.ι k t
  π k t := S.π k t ≫ (e t).hom
  ι_π_self t := by
    rw [Category.assoc, ← Category.assoc (S.ι _ _), S.ι_π_self, Category.id_comp, Iso.inv_hom_id]
  ι_π_of_ne k t t' h := by
    rw [Category.assoc, ← Category.assoc (S.ι _ _), S.ι_π_of_ne k t t' h, Limits.zero_comp,
      Limits.comp_zero]
  ι_eq_zero k t h := by rw [S.ι_eq_zero k t h, Limits.comp_zero]
  π_eq_zero k t h := by rw [S.π_eq_zero k t h, Limits.zero_comp]
  sum_π_ι k := by
    rw [← S.sum_π_ι k]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Category.assoc, Iso.hom_inv_id_assoc]

/-- The matrix of the differential after the summands are replaced by isomorphic objects: the
old matrix between the isomorphisms. -/
theorem congrObj_mat (t t' : T) :
    (S.congrObj A e).mat t t' = (e t).inv ≫ S.mat t t' ≫ (e t').hom := by
  show ((e t).inv ≫ S.ι (S.deg t) t) ≫ X.d (S.deg t) (S.deg t + 1) ≫
    S.π (S.deg t + 1) t' ≫ (e t').hom = _
  unfold mat
  simp only [Category.assoc]

/-- An entry of the matrix of the differential after the summands are replaced by isomorphic
objects, from a commutative square. -/
theorem congrObj_mat_eq {t t' : T} {φ : A t ⟶ A t'}
    (h : S.mat t t' ≫ (e t').hom = (e t).hom ≫ φ) : (S.congrObj A e).mat t t' = φ := by
  rw [congrObj_mat, h, Iso.inv_hom_id_assoc]

end congrObj

section square

open GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
  {K₀ K₁ : GradedFactorization ι n w₁} (ψ : K₀ ⟶ K₁)
  {N₀ N₁ : GradedFactorization ι n w₂} (ν : N₀ ⟶ N₁)
  {i₀ i₁ j₀ j₁ : ℤ} (hi : (ComplexShape.up ℤ).Rel i₀ i₁) (hj : (ComplexShape.up ℤ).Rel j₀ j₁)

/-- The splitting of the tensor product of two complexes with two terms over the four vertices
of a square. -/
noncomputable def square :
    Splitting (tensorComplex (HomologicalComplex.double ψ hi) (HomologicalComplex.double ν hj))
      (Bool × Bool) :=
  (Splitting.double ψ hi).tensor (Splitting.double ν hj)

/-- The edges of the square in the first direction. -/
theorem square_mat_fst (b' : Bool) :
    (square ψ ν hi hj).mat (false, b') (true, b')
      = tensorMap ψ (𝟙 ((Splitting.double ν hj).obj b')) := by
  refine (tensor_mat (Splitting.double ψ hi) (Splitting.double ν hj) _ _).trans ?_
  simp only
  rw [Splitting.double_mat_false_true, delta_self, delta_of_ne _ (by simp), tensorMap_zero_left,
    smul_zero, add_zero]
  rfl

/-- The edges of the square in the second direction, with the sign of the degree of the first
vertex. -/
theorem square_mat_snd (b : Bool) :
    (square ψ ν hi hj).mat (b, false) (b, true)
      = (((Splitting.double ψ hi).deg b).negOnePow : ℤ) •
        tensorMap (𝟙 ((Splitting.double ψ hi).obj b)) ν := by
  refine (tensor_mat (Splitting.double ψ hi) (Splitting.double ν hj) _ _).trans ?_
  simp only
  rw [Splitting.double_mat_false_true, delta_self, Splitting.double_mat_of_ne ψ hi (by simp),
    tensorMap_zero_left, zero_add]
  rfl

end square

section transport

open GradedFactorization

variable {ι : Type} {n : ℕ} {w₁ w₂ : MvPolynomial ι ℚ}
  {𝒟 : Type u} [Category.{v} 𝒟] [Preadditive 𝒟]
  (G : GradedFactorization ι n (w₁ + w₂) ⥤ 𝒟) [G.Additive]
  {K₀ K₁ : GradedFactorization ι n w₁} (ψ : K₀ ⟶ K₁)
  {N₀ N₁ : GradedFactorization ι n w₂} (ν : N₀ ⟶ N₁)
  {i₀ i₁ j₀ j₁ : ℤ} (hi : (ComplexShape.up ℤ).Rel i₀ i₁) (hj : (ComplexShape.up ℤ).Rel j₀ j₁)
  (T₀ T₁ : GradedFactorization ι n w₂ ⥤ 𝒟)
  (ε₀ : ∀ N, G.obj (K₀.tensor N) ≅ T₀.obj N) (ε₁ : ∀ N, G.obj (K₁.tensor N) ≅ T₁.obj N)

/-- The splitting of the image under `G` of the tensor product of two complexes with two
terms, the images of the vertices `Kᵢ ⊗ Nⱼ` of the square being replaced by `Tᵢ(Nⱼ)` along
isomorphisms `G(Kᵢ ⊗ N) ≅ Tᵢ(N)`. -/
noncomputable def squareMap :
    Splitting ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (tensorComplex (HomologicalComplex.double ψ hi) (HomologicalComplex.double ν hj)))
      (Bool × Bool) :=
  ((square ψ ν hi hj).map G).congrObj
    (fun t => (if t.1 then T₁ else T₀).obj (if t.2 then N₁ else N₀))
    (fun t => match t with
      | (false, false) => ε₀ N₀
      | (false, true) => ε₀ N₁
      | (true, false) => ε₁ N₀
      | (true, true) => ε₁ N₁)

variable {G ψ T₀ T₁ ε₀ ε₁}

/-- The edges of the transported square in the first direction are the components of a
transformation `θ : T₀ → T₁` that corresponds to `ψ ⊗ 1` under the isomorphisms. -/
theorem squareMap_mat_fst (θ : ∀ N, T₀.obj N ⟶ T₁.obj N)
    (hθ : ∀ N, G.map (tensorMap ψ (𝟙 N)) ≫ (ε₁ N).hom = (ε₀ N).hom ≫ θ N) (b' : Bool) :
    (squareMap G ψ ν hi hj T₀ T₁ ε₀ ε₁).mat (false, b') (true, b')
      = θ (if b' then N₁ else N₀) := by
  refine congrObj_mat_eq _ _ _ ?_
  rw [map_mat, square_mat_fst]
  cases b'
  · exact hθ N₀
  · exact hθ N₁

/-- The edges of the transported square in the second direction are the images of `ν`, with
the sign of the degree of the first vertex, when the isomorphisms are natural. -/
theorem squareMap_mat_snd
    (hε₀ : G.map (tensorMap (𝟙 K₀) ν) ≫ (ε₀ N₁).hom = (ε₀ N₀).hom ≫ T₀.map ν)
    (hε₁ : G.map (tensorMap (𝟙 K₁) ν) ≫ (ε₁ N₁).hom = (ε₁ N₀).hom ≫ T₁.map ν) (b : Bool) :
    (squareMap G ψ ν hi hj T₀ T₁ ε₀ ε₁).mat (b, false) (b, true)
      = (((if b then i₁ else i₀ : ℤ).negOnePow : ℤˣ) : ℤ) • (if b then T₁ else T₀).map ν := by
  cases b
  · have h1 : ((square ψ ν hi hj).map G).mat (false, false) (false, true)
        = ((i₀.negOnePow : ℤˣ) : ℤ) • G.map (tensorMap (𝟙 K₀) ν) := by
      rw [map_mat, square_mat_snd]
      exact G.map_zsmul
    refine congrObj_mat_eq _ _ _ ?_
    refine (congrArg (fun φ : G.obj (K₀.tensor N₀) ⟶ G.obj (K₀.tensor N₁) =>
      φ ≫ (ε₀ N₁).hom) h1).trans ?_
    rw [Preadditive.zsmul_comp, hε₀, Preadditive.comp_zsmul]
    rfl
  · have h1 : ((square ψ ν hi hj).map G).mat (true, false) (true, true)
        = ((i₁.negOnePow : ℤˣ) : ℤ) • G.map (tensorMap (𝟙 K₁) ν) := by
      rw [map_mat, square_mat_snd]
      exact G.map_zsmul
    refine congrObj_mat_eq _ _ _ ?_
    refine (congrArg (fun φ : G.obj (K₁.tensor N₀) ⟶ G.obj (K₁.tensor N₁) =>
      φ ≫ (ε₁ N₁).hom) h1).trans ?_
    rw [Preadditive.zsmul_comp, hε₁, Preadditive.comp_zsmul]
    rfl

end transport

end Splitting

end MatrixFactorization
