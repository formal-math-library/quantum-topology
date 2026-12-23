import Canon.MatrixFactorization.Complex
import Canon.MatrixFactorization.Restrict
import Canon.Lemmas.MatrixFactorization.BaseChange
import Canon.Lemmas.MatrixFactorization.BasisIso
import Mathlib.Algebra.Homology.Additive

/-!
# Functors that preserve direct sums of graded factorizations

A functor between categories of graded factorizations preserves direct sums when the canonical
homomorphism from the direct sum of the images of a family to the image of its direct sum is an
isomorphism.  The change of the potential along an equality, the parity shift, the restriction
of the variables and the base change along a change of variables do.  An additive functor `G`
that preserves direct sums carries the tensor product of two complexes `X` and `Y` to the tensor
product of two complexes `X'` and `Y'` as soon as the images of the factorizations `Xⁱ ⊗ Yʲ` are
isomorphic to the `X'ⁱ ⊗ Y'ʲ`, compatibly with the differentials of the two factors.

## Main definitions

* `MatrixFactorization.PreservesDirectSums`: the property of a functor.

## Main results

* `MatrixFactorization.PreservesDirectSums.comp`, `preservesDirectSums_ofEqFunctor`,
  `preservesDirectSums_shiftFunctor`, `preservesDirectSums_restrictFunctor`,
  `preservesDirectSums_baseChangeFunctor`.
* `MatrixFactorization.nonempty_iso_map_tensorComplex`: tensor products of complexes through a
  functor.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι κ : Type} {n : ℕ}

namespace GradedFactorization

variable {w : MvPolynomial ι ℚ}

/-- A homomorphism of graded factorizations that takes the basis of its source to the basis of
its target, along a bijection of the index sets that keeps parities and degrees, is an
isomorphism. -/
theorem isIso_of_apply_basis {M N : GradedFactorization ι n w} (φ : M ⟶ N) (σ : M.Gen ≃ N.Gen)
    (hφ : ∀ g, φ.1 (M.basis g) = N.basis (σ g)) (hp : ∀ g, N.parity (σ g) = M.parity g)
    (hdeg : ∀ g, N.deg (σ g) = M.deg g) : IsIso φ := by
  have h : φ = (isoOfBasisEquiv φ.1 σ hφ hp hdeg fun x => LinearMap.congr_fun φ.2.2 x).hom :=
    Subtype.ext (isoOfBasisEquiv_hom_val _ _ _ _ _ _).symm
  rw [h]
  infer_instance

end GradedFactorization

open GradedFactorization

/-- A functor between categories of graded factorizations preserves direct sums: the canonical
homomorphism from the direct sum of the images to the image of the direct sum is an
isomorphism. -/
def PreservesDirectSums {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}
    (G : GradedFactorization ι n w ⥤ GradedFactorization κ n w') : Prop :=
  ∀ (J : Type) [DecidableEq J] (F : J → GradedFactorization ι n w),
    IsIso (GradedFactorization.directSumDesc (fun j => G.obj (F j))
      fun j => G.map (GradedFactorization.directSumι F j))

/-- A composite of functors that preserve direct sums preserves direct sums. -/
theorem PreservesDirectSums.comp {μ : Type} {w : MvPolynomial ι ℚ} {w' : MvPolynomial κ ℚ}
    {w'' : MvPolynomial μ ℚ} {G : GradedFactorization ι n w ⥤ GradedFactorization κ n w'}
    {G' : GradedFactorization κ n w' ⥤ GradedFactorization μ n w''}
    (hG : PreservesDirectSums G) (hG' : PreservesDirectSums G') : PreservesDirectSums (G ⋙ G') := by
  intro J _ F
  have h1 := hG J F
  have h2 := hG' J fun j => G.obj (F j)
  have e : directSumDesc (fun j => (G ⋙ G').obj (F j)) (fun j => (G ⋙ G').map (directSumι F j))
      = directSumDesc (fun j => G'.obj (G.obj (F j)))
          (fun j => G'.map (directSumι (fun j => G.obj (F j)) j)) ≫
        G'.map (directSumDesc (fun j => G.obj (F j)) fun j => G.map (directSumι F j)) := by
    refine directSum_hom_ext _ fun j => ?_
    refine (directSumι_desc _ _ j).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ G'.map _)
      (directSumι_desc (fun j => G'.obj (G.obj (F j))) _ j).symm)
    exact (congrArg G'.map (directSumι_desc (fun j => G.obj (F j))
      (fun j => G.map (directSumι F j)) j)).symm.trans (G'.map_comp _ _)
  rw [e]
  infer_instance

/-- The change of the potential along an equality preserves direct sums. -/
theorem preservesDirectSums_ofEqFunctor {w w' : MvPolynomial ι ℚ} (h : w = w') :
    PreservesDirectSums (ofEqFunctor (n := n) h) := by
  intro J _ F
  refine isIso_of_apply_basis _ (Equiv.refl _) ?_ (fun _ => rfl) (fun _ => rfl)
  rintro ⟨j, g⟩
  refine (congrArg _ (directSum_basis_apply (fun j => (ofEqFunctor h).obj (F j)) j g)).trans ?_
  rw [directSumDesc_single]
  exact (directSum_basis_apply F j g).symm

/-- The parity shift preserves direct sums. -/
theorem preservesDirectSums_shiftFunctor (w : MvPolynomial ι ℚ) :
    PreservesDirectSums (shiftFunctor ι n w) := by
  intro J _ F
  refine isIso_of_apply_basis _ (Equiv.refl _) ?_ (fun _ => rfl) (fun _ => rfl)
  rintro ⟨j, g⟩
  refine (congrArg _ (directSum_basis_apply (fun j => (shiftFunctor ι n w).obj (F j)) j g)).trans ?_
  rw [directSumDesc_single]
  exact (directSum_basis_apply F j g).symm

/-- Restriction of the variables preserves direct sums. -/
theorem preservesDirectSums_restrictFunctor (f : κ → ι) (hf : Function.Injective f)
    (w : MvPolynomial κ ℚ) : PreservesDirectSums (restrictFunctor f hf n w) := by
  intro J _ F
  refine isIso_of_apply_basis _ (Equiv.sigmaProdDistrib _ _).symm ?_ (fun _ => rfl) (fun _ => rfl)
  rintro ⟨j, g, m⟩
  refine (congrArg _ (directSum_basis_apply (fun j => (restrictFunctor f hf n w).obj (F j)) j
    (g, m))).trans ?_
  rw [directSumDesc_single]
  show DFinsupp.single j (restrictBasis hf (F j).basis (g, m))
    = restrictBasis hf (DFinsupp.basis fun j => (F j).basis) (⟨j, g⟩, m)
  rw [restrictBasis_apply, restrictBasis_apply, directSum_basis_apply]
  exact DFinsupp.single_smul (β := fun j => (F j).carrier) _ _

/-- Base change preserves direct sums. -/
theorem preservesDirectSums_baseChangeFunctor (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
    (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2) (w : MvPolynomial ι ℚ) :
    PreservesDirectSums (baseChangeFunctor ψ hψ n w) := by
  intro J _ F
  refine isIso_of_apply_basis _ (Equiv.refl _) ?_ (fun _ => rfl) (fun _ => rfl)
  have key : ∀ (j : J) (g : (F j).Gen),
      baseChangeLinearMap ψ (F j).basis (directSum F).basis (directSumι F j).1
        (Finsupp.single g 1) = Finsupp.single (⟨j, g⟩ : (directSum F).Gen) 1 := by
    intro j g
    rw [baseChangeLinearMap_single, directSumι_apply]
    exact (congrArg _ (directSum_basis_apply F j g).symm).trans
      (baseChangeCoordinates_basis ψ (directSum F).basis ⟨j, g⟩)
  rintro ⟨j, g⟩
  refine (congrArg _ (directSum_basis_apply (fun j => (baseChangeFunctor ψ hψ n w).obj (F j)) j
    g)).trans ?_
  rw [directSumDesc_single]
  exact key j g

/-- **Tensor products of complexes through a functor.**  Let `G` be an additive functor that
preserves direct sums, and let the images under `G` of the factorizations `Xⁱ ⊗ Yʲ` be
isomorphic to `X'ⁱ ⊗ Y'ʲ`, compatibly with the differentials of the two factors.  Then the image
under `G` of the tensor product of `X` and `Y` is isomorphic to the tensor product of `X'` and
`Y'`. -/
theorem nonempty_iso_map_tensorComplex {w₁ w₂ : MvPolynomial ι ℚ} {w₁' w₂' : MvPolynomial κ ℚ}
    (G : GradedFactorization ι n (w₁ + w₂) ⥤ GradedFactorization κ n (w₁' + w₂')) [G.Additive]
    (hG : PreservesDirectSums G)
    (X : CochainComplex (GradedFactorization ι n w₁) ℤ)
    (Y : CochainComplex (GradedFactorization ι n w₂) ℤ)
    (X' : CochainComplex (GradedFactorization κ n w₁') ℤ)
    (Y' : CochainComplex (GradedFactorization κ n w₂') ℤ)
    (τ : ∀ i j, G.obj ((X.X i).tensor (Y.X j)) ≅ (X'.X i).tensor (Y'.X j))
    (hτ₁ : ∀ i j, G.map (GradedFactorization.tensorMap (X.d i (i + 1)) (𝟙 (Y.X j))) ≫
        (τ (i + 1) j).hom =
      (τ i j).hom ≫ GradedFactorization.tensorMap (X'.d i (i + 1)) (𝟙 (Y'.X j)))
    (hτ₂ : ∀ i j, G.map (GradedFactorization.tensorMap (𝟙 (X.X i)) (Y.d j (j + 1))) ≫
        (τ i (j + 1)).hom =
      (τ i j).hom ≫ GradedFactorization.tensorMap (𝟙 (X'.X i)) (Y'.d j (j + 1))) :
    Nonempty ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (tensorComplex X Y) ≅
      tensorComplex X' Y') := by
  -- the comparison of the direct sum of the images with the image of the direct sum
  let c : ∀ k, directSum (fun p => G.obj (tensorComplexSummand X Y k p)) ⟶
      G.obj (tensorComplexX X Y k) := fun k =>
    directSumDesc (fun p => G.obj (tensorComplexSummand X Y k p)) fun p =>
      G.map (directSumι (tensorComplexSummand X Y k) p)
  have hc : ∀ k, IsIso (c k) := fun k => hG _ _
  -- the direct sum of the given isomorphisms, and its inverse
  let m : ∀ k, directSum (fun p => G.obj (tensorComplexSummand X Y k p)) ⟶
      tensorComplexX X' Y' k := fun k =>
    directSumDesc (fun p => G.obj (tensorComplexSummand X Y k p)) fun p =>
      (τ p.1.1 p.1.2).hom ≫ directSumι (tensorComplexSummand X' Y' k) p
  let m' : ∀ k, tensorComplexX X' Y' k ⟶
      directSum (fun p => G.obj (tensorComplexSummand X Y k p)) := fun k =>
    directSumDesc (tensorComplexSummand X' Y' k) fun p =>
      (τ p.1.1 p.1.2).inv ≫ directSumι (fun p => G.obj (tensorComplexSummand X Y k p)) p
  have hm : ∀ k, m k ≫ m' k = 𝟙 _ := fun k => by
    refine directSum_hom_ext _ fun p => ?_
    rw [← Category.assoc, directSumι_desc, Category.assoc, directSumι_desc, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  have hm' : ∀ k, m' k ≫ m k = 𝟙 _ := fun k => by
    refine directSum_hom_ext _ fun p => ?_
    rw [← Category.assoc, directSumι_desc, Category.assoc, directSumι_desc, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  have key : ∀ (k i j : ℤ) (h : i + j = k),
      G.map (directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩) ≫ inv (c k) ≫ m k
        = (τ i j).hom ≫ directSumι (tensorComplexSummand X' Y' k) ⟨(i, j), h⟩ := by
    intro k i j h
    have h1 : directSumι (fun p => G.obj (tensorComplexSummand X Y k p)) ⟨(i, j), h⟩ ≫ c k
        = G.map (directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩) := directSumι_desc _ _ _
    rw [← h1, Category.assoc, IsIso.hom_inv_id_assoc]
    exact directSumι_desc _ _ _
  have comm : ∀ k, (inv (c k) ≫ m k) ≫ tensorComplexD X' Y' k
      = G.map (tensorComplexD X Y k) ≫ inv (c (k + 1)) ≫ m (k + 1) := by
    intro k
    rw [← cancel_epi (c k), Category.assoc, IsIso.hom_inv_id_assoc]
    refine directSum_hom_ext _ fun p => ?_
    obtain ⟨⟨i, j⟩, h⟩ := p
    simp only at h
    have h1 : directSumι (fun p => G.obj (tensorComplexSummand X Y k p)) ⟨(i, j), h⟩ ≫ c k
        = G.map (directSumι (tensorComplexSummand X Y k) ⟨(i, j), h⟩) := directSumι_desc _ _ _
    have h2 : directSumι (fun p => G.obj (tensorComplexSummand X Y k p)) ⟨(i, j), h⟩ ≫ m k
        = (τ i j).hom ≫ directSumι (tensorComplexSummand X' Y' k) ⟨(i, j), h⟩ :=
      directSumι_desc _ _ _
    rw [← Category.assoc, h2, Category.assoc, directSumι_tensorComplexD, ← Category.assoc, h1,
      ← Category.assoc, ← G.map_comp, directSumι_tensorComplexD, G.map_add, G.map_zsmul,
      G.map_comp, G.map_comp, Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc,
      Category.assoc, key, key, Preadditive.comp_add, Preadditive.comp_zsmul, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, ← Category.assoc, hτ₁, hτ₂]
  let e : ∀ k, G.obj (tensorComplexX X Y k) ≅ tensorComplexX X' Y' k := fun k =>
    (asIso (c k)).symm ≪≫ ⟨m k, m' k, hm k, hm' k⟩
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_⟩
  intro k k' hk
  obtain rfl : k + 1 = k' := hk
  rw [Functor.mapHomologicalComplex_obj_d, tensorComplex_d, tensorComplex_d]
  exact comm k

end MatrixFactorization
