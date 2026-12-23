/-
Chain maps between exact augmented complexes are bijective on the homology of the blocks.
-/
import Canon.Lemmas.Torsion.ExactBlocksComparison

/-!
# The homology of the blocks of exact augmented complexes

A chain map between exact augmented complexes that keeps the augmentation has an inverse up to
homotopy, so any ring homomorphism to matrices makes it bijective on the homology of the blocks;
no parity is needed.  Equal matrices give complexes with the same torsion in corresponding bases.

* `Torsion.bijective_homologyMap_of_isAugmentedExact`: the bijection.
* `Torsion.exists_matrixComplex_basis_of_eq`: the transport along an equality of matrices.
-/

open CategoryTheory Matrix

namespace Torsion

variable {Λ : Type*} [Ring Λ] {F : Type} [Field F] {k : ℕ}
  (Φ : Λ →+* Matrix (Fin k) (Fin k) F) {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)]
  [∀ n, DecidableEq (ι n)] [∀ n, Fintype (ι' n)] [∀ n, DecidableEq (ι' n)]
  {D : ∀ n, Matrix (ι n) (ι (n + 1)) Λ} {D' : ∀ n, Matrix (ι' n) (ι' (n + 1)) Λ}

/-- The blocks of a product are the product of the blocks. -/
theorem comp_map_matrix_mul {α β δ : Type*}
    [Fintype β] (A : Matrix α β Λ) (B : Matrix β δ Λ) :
    Matrix.comp _ _ _ _ F ((A * B).map Φ) =
      Matrix.comp _ _ _ _ F (A.map Φ) * Matrix.comp _ _ _ _ F (B.map Φ) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

omit [∀ n, DecidableEq (ι n)] in
/-- Where an endomorphism is homotopic to the identity, it moves the coordinates of a cycle of
the blocks by a boundary. -/
theorem exists_mulVec_eq_sub_of_homotopy (f g : ∀ n, Matrix (ι n) (ι n) Λ)
    (hD : ∀ n, D n * D (n + 1) = 0) (H : ∀ n, Matrix (ι (n + 1)) (ι n) Λ)
    (hH0 : D 0 * H 0 = f 0 - g 0)
    (hH : ∀ n, D (n + 1) * H (n + 1) + H n * D n = f (n + 1) - g (n + 1)) (i : ℕ)
    (x : ι i × Fin k → F)
    (y : (matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD)).cycles i)
    (hy : ((matrixComplex (fun n => Matrix.comp _ _ _ _ F ((D n).map Φ))
      (comp_map_mul_eq_zero Φ D hD)).iCycles i).hom y = x) :
    ∃ w : ι (i + 1) × Fin k → F, Matrix.comp _ _ _ _ F ((D i).map Φ) *ᵥ w =
      Matrix.comp _ _ _ _ F ((f i).map Φ) *ᵥ x - Matrix.comp _ _ _ _ F ((g i).map Φ) *ᵥ x := by
  refine ⟨Matrix.comp _ _ _ _ F ((H i).map Φ) *ᵥ x, ?_⟩
  have hsub : ∀ n (A B : Matrix (ι n) (ι n) Λ), Matrix.comp _ _ _ _ F ((A - B).map Φ) =
      Matrix.comp _ _ _ _ F (A.map Φ) - Matrix.comp _ _ _ _ F (B.map Φ) := fun n A B => by
    ext a b
    simp
  rw [Matrix.mulVec_mulVec, ← comp_map_matrix_mul]
  cases i with
  | zero => rw [hH0, hsub, Matrix.sub_mulVec]
  | succ i =>
    have hx : Matrix.comp _ _ _ _ F ((D i).map Φ) *ᵥ x = 0 :=
      (matrixComplex_d_apply _ (comp_map_mul_eq_zero Φ D hD) i x).symm.trans (hy ▸
        d_iCycles_apply (matrixComplex _ (comp_map_mul_eq_zero Φ D hD)) (i + 1) i y)
    rw [eq_sub_of_add_eq (hH i), ← Matrix.sub_mulVec, ← hsub]
    conv_rhs => rw [← sub_add_cancel (f (i + 1) - g (i + 1)) (H i * D i)]
    have hadd : ∀ (A B : Matrix (ι (i + 1)) (ι (i + 1)) Λ),
        Matrix.comp _ _ _ _ F ((A + B).map Φ) =
          Matrix.comp _ _ _ _ F (A.map Φ) + Matrix.comp _ _ _ _ F (B.map Φ) := fun A B => by
      ext a b
      simp
    rw [hadd, Matrix.add_mulVec, comp_map_matrix_mul, ← Matrix.mulVec_mulVec _ _
      (Matrix.comp _ _ _ _ F ((D i).map Φ)), hx, Matrix.mulVec_zero, add_zero]

/-- **Chain maps of exact augmented complexes are bijective on the homology of the blocks.** -/
theorem bijective_homologyMap_of_isAugmentedExact (ε : Λ →+* ℤ) (hD : IsAugmentedExact ε D)
    (hD' : IsAugmentedExact ε D') (f : ∀ n, Matrix (ι n) (ι' n) Λ)
    (hf : ∀ n, D n * f (n + 1) = f n * D' n) (hf0 : ∀ q, ∑ p, ε (f 0 p q) = 1) (i : ℕ) :
    Function.Bijective (HomologicalComplex.homologyMap
      (matrixComplexMap (hM := comp_map_mul_eq_zero Φ D' hD'.mul_succ)
        (hM' := comp_map_mul_eq_zero Φ D hD.mul_succ)
        (fun n => Matrix.comp _ _ _ _ F ((f n).map Φ)) fun n => comp_map_comm Φ (hf n)) i).hom := by
  obtain ⟨g, hg, hg0⟩ := exists_augmented_chainMap ε hD' hD.mul_succ hD.aug_column
  have haug : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (A : Matrix α β Λ)
      (B : Matrix β α Λ), (∀ q, ∑ p, ε (A p q) = 1) → (∀ q, ∑ p, ε (B p q) = 1) →
      ∀ q, ∑ p, ε ((A * B) p q) = ∑ p, ε ((1 : Matrix α α Λ) p q) := fun A B hA hB q => by
    simp [sum_map_mul_apply, hA, hB, Matrix.one_apply, apply_ite ε]
  have hfg : ∀ n, D n * (f (n + 1) * g (n + 1)) = f n * g n * D n := fun n => by
    rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, hg, ← Matrix.mul_assoc]
  have hgf : ∀ n, D' n * (g (n + 1) * f (n + 1)) = g n * f n * D' n := fun n => by
    rw [← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, ← Matrix.mul_assoc]
  obtain ⟨H, hH0, hH⟩ := exists_augmented_homotopy ε hD hD.mul_succ (fun n => f n * g n)
    (fun n => (1 : Matrix (ι n) (ι n) Λ)) hfg (fun n => by rw [Matrix.mul_one, Matrix.one_mul])
    (haug _ _ hf0 hg0)
  obtain ⟨H', hH0', hH'⟩ := exists_augmented_homotopy ε hD' hD'.mul_succ (fun n => g n * f n)
    (fun n => (1 : Matrix (ι' n) (ι' n) Λ)) hgf (fun n => by rw [Matrix.mul_one, Matrix.one_mul])
    (haug _ _ hg0 hf0)
  have hcomp1 : ∀ {α : Type} [Fintype α] [DecidableEq α],
      Matrix.comp _ _ _ _ F ((1 : Matrix α α Λ).map Φ) = 1 := by
    intro α _ _
    rw [Matrix.map_one _ (map_zero Φ) (map_one Φ), Matrix.comp_one]
  set C := matrixComplex _ (comp_map_mul_eq_zero Φ D hD.mul_succ)
  set C' := matrixComplex _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ)
  let G : C ⟶ C' := matrixComplexMap (hM := comp_map_mul_eq_zero Φ D hD.mul_succ)
    (hM' := comp_map_mul_eq_zero Φ D' hD'.mul_succ)
    (fun n => Matrix.comp _ _ _ _ F ((g n).map Φ)) fun n => comp_map_comm Φ (hg n)
  set P : C' ⟶ C := matrixComplexMap (hM := comp_map_mul_eq_zero Φ D' hD'.mul_succ)
    (hM' := comp_map_mul_eq_zero Φ D hD.mul_succ)
    (fun n => Matrix.comp _ _ _ _ F ((f n).map Φ)) fun n => comp_map_comm Φ (hf n)
  -- a cycle differs by a boundary from its image under the two maps
  have hGP : ∀ y : C'.cycles i, ∃ w, (C'.d (i + 1) i).hom w =
      (G.f i).hom ((P.f i).hom ((C'.iCycles i).hom y)) - (C'.iCycles i).hom y := fun y => by
    obtain ⟨w, hw⟩ := exists_mulVec_eq_sub_of_homotopy Φ (fun n => g n * f n)
      (fun n => (1 : Matrix (ι' n) (ι' n) Λ)) hD'.mul_succ H' hH0' hH' i _ y rfl
    refine ⟨w, Eq.trans ?_ (hw.trans ?_)⟩
    · exact matrixComplex_d_apply _ (comp_map_mul_eq_zero Φ D' hD'.mul_succ) i w
    have key : ∀ x : ι' i × Fin k → F,
        Matrix.comp _ _ _ _ F ((g i * f i).map Φ) *ᵥ x -
          Matrix.comp _ _ _ _ F ((1 : Matrix (ι' i) (ι' i) Λ).map Φ) *ᵥ x =
        Matrix.comp _ _ _ _ F ((g i).map Φ) *ᵥ (Matrix.comp _ _ _ _ F ((f i).map Φ) *ᵥ x) -
          x := fun x => by
      rw [comp_map_matrix_mul, hcomp1, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    exact key _
  have hPG : ∀ y : C.cycles i, ∃ w, (C.d (i + 1) i).hom w =
      (P.f i).hom ((G.f i).hom ((C.iCycles i).hom y)) - (C.iCycles i).hom y := fun y => by
    obtain ⟨w, hw⟩ := exists_mulVec_eq_sub_of_homotopy Φ (fun n => f n * g n)
      (fun n => (1 : Matrix (ι n) (ι n) Λ)) hD.mul_succ H hH0 hH i _ y rfl
    refine ⟨w, Eq.trans ?_ (hw.trans ?_)⟩
    · exact matrixComplex_d_apply _ (comp_map_mul_eq_zero Φ D hD.mul_succ) i w
    have key : ∀ x : ι i × Fin k → F,
        Matrix.comp _ _ _ _ F ((f i * g i).map Φ) *ᵥ x -
          Matrix.comp _ _ _ _ F ((1 : Matrix (ι i) (ι i) Λ).map Φ) *ᵥ x =
        Matrix.comp _ _ _ _ F ((f i).map Φ) *ᵥ (Matrix.comp _ _ _ _ F ((g i).map Φ) *ᵥ x) -
          x := fun x => by
      rw [comp_map_matrix_mul, hcomp1, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    exact key _
  refine ⟨(injective_iff_map_eq_zero _).2 fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨y, rfl⟩ := homologyπ_surjective C' i ξ
    rw [← homologyπ_cyclesMap_apply, homologyπ_eq_zero_iff, iCycles_cyclesMap_apply] at hξ
    obtain ⟨w, hw⟩ := hξ
    obtain ⟨v, hv⟩ := hGP y
    refine (homologyπ_eq_zero_iff C' i y).2 ⟨(G.f (i + 1)).hom w - v, ?_⟩
    have hG : (C'.d (i + 1) i).hom ((G.f (i + 1)).hom w) =
        (G.f i).hom ((C.d (i + 1) i).hom w) :=
      congrArg (fun φ => φ.hom w) (G.comm (i + 1) i)
    rw [map_sub, hG, hw, hv, sub_sub_cancel]
  · obtain ⟨y, rfl⟩ := homologyπ_surjective C i ξ
    refine ⟨(C'.homologyπ i).hom ((HomologicalComplex.cyclesMap G i).hom y), ?_⟩
    rw [← homologyπ_cyclesMap_apply, ← sub_eq_zero, ← map_sub]
    obtain ⟨v, hv⟩ := hPG y
    refine (homologyπ_eq_zero_iff C i _).2 ⟨v, ?_⟩
    rw [map_sub, iCycles_cyclesMap_apply, iCycles_cyclesMap_apply, hv]

omit [∀ n, DecidableEq (ι n)] in
/-- **Equal matrices give the same torsion in corresponding bases.** -/
theorem exists_matrixComplex_basis_of_eq {M M' : ∀ n, Matrix (ι n) (ι (n + 1)) F}
    (hM : ∀ n, M n * M (n + 1) = 0) (hM' : ∀ n, M' n * M' (n + 1) = 0) (h : M = M')
    {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) {d : ℕ → ℕ}
    (b : ∀ i, Module.Basis (Fin (d i)) F ((matrixComplex M hM).homology i)) :
    ∃ b' : ∀ i, Module.Basis (Fin (d i)) F ((matrixComplex M' hM').homology i),
      torsion _ (matrixBasis M' hM' e) b' = torsion _ (matrixBasis M hM e) b ∧
      ∀ i (z : (matrixComplex M hM).cycles i), ∃ z' : (matrixComplex M' hM').cycles i,
        ((matrixComplex M' hM').iCycles i).hom z' = ((matrixComplex M hM).iCycles i).hom z ∧
        ∀ j, ((matrixComplex M hM).homologyπ i).hom z = b i j →
          ((matrixComplex M' hM').homologyπ i).hom z' = b' i j := by
  subst h
  exact ⟨b, rfl, fun i z => ⟨z, rfl, fun _ h => h⟩⟩

end Torsion
