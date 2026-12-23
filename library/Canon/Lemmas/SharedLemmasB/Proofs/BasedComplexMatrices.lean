import Canon.Algebra.Homology.BasedChainComplex
import Canon.Bridge.Proofs.CGP.Torsion.EulerBased

/-!
# Based chain complexes and their matrices

The library has a second notion of a based chain complex inside its proofs: the matrices of the
differentials, in degrees `0, 1, 2, …`. They are the matrices of a based complex of right modules
without basis vectors in negative degrees, every such family of matrices occurs, and over a field
the complex is acyclic exactly when the matrices are.

## Main definitions

* `SharedLemmasB.complexMatrices`: the matrices of a based complex.
* `SharedLemmasB.matrixComplex`: the based complex with given matrices.

## Main results

* `SharedLemmasB.complexMatrices_matrixComplex`: its matrices are the given ones.
* `SharedLemmasB.acyclic_iff_isAcyclic_complexMatrices`: the two notions of acyclicity agree.
-/

open CategoryTheory Matrix

noncomputable section

universe u

namespace SharedLemmasB

variable {R : Type u} [CommRing R]

/-- The matrices of the differentials of a based complex in degrees `0, 1, 2, …`. -/
def complexMatrices (D : BasedChainComplex R) : Canon.BasedChainComplex Rᵐᵒᵖ where
  length := D.finite_support.toFinset.sup Int.toNat
  rank i := D.rank i
  rank_eq_zero i hi := by
    by_contra h
    have hi' := Finset.le_sup (f := Int.toNat) (D.finite_support.mem_toFinset.2 h)
    rw [Int.toNat_natCast] at hi'
    omega
  differential i := LinearMap.toMatrix (D.basis (i + 1 : ℕ)) (D.basis i)
    (D.complex.d (i + 1 : ℕ) i).hom
  differential_mul i := by
    rw [← LinearMap.toMatrix_comp, ← ModuleCat.hom_comp, D.complex.d_comp_d, ModuleCat.hom_zero,
      map_zero]

/-- The ranks of a family of matrices, zero in negative degrees. -/
def extendedRank (B : Canon.BasedChainComplex Rᵐᵒᵖ) : ℤ → ℕ
  | (i : ℕ) => B.rank i
  | Int.negSucc _ => 0

/-- The differentials given by a family of matrices, zero in negative degrees. -/
def extendedDifferential (B : Canon.BasedChainComplex Rᵐᵒᵖ) : ∀ n : ℤ,
    (Fin (extendedRank B (n + 1)) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (extendedRank B n) → Rᵐᵒᵖ)
  | (i : ℕ) => (B.differential i).mulVecLin
  | Int.negSucc _ => 0

/-- The based complex of free right modules with given matrices. -/
def matrixComplex (B : Canon.BasedChainComplex Rᵐᵒᵖ) : BasedChainComplex R where
  complex := ChainComplex.of (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (extendedRank B n) → Rᵐᵒᵖ))
    (fun n => ModuleCat.ofHom (extendedDifferential B n)) fun n => by
      refine ModuleCat.hom_ext ?_
      rcases n with i | i
      · change (B.differential i).mulVecLin ∘ₗ (B.differential (i + 1)).mulVecLin = 0
        rw [← Matrix.mulVecLin_mul, B.differential_mul, Matrix.mulVecLin_zero]
      · exact LinearMap.zero_comp _
  rank := extendedRank B
  finite_support := ((Set.finite_Iic B.length).image Nat.cast).subset fun n hn => by
    rcases n with i | i
    · exact ⟨i, le_of_not_gt fun h => hn (B.rank_eq_zero i h), rfl⟩
    · exact absurd rfl hn
  basis n := Pi.basisFun Rᵐᵒᵖ (Fin (extendedRank B n))

/-- The matrices of the complex with given matrices are the given ones. -/
theorem complexMatrices_matrixComplex (B : Canon.BasedChainComplex Rᵐᵒᵖ) (i : ℕ) :
    (complexMatrices (matrixComplex B)).differential i = B.differential i := by
  change LinearMap.toMatrix (Pi.basisFun Rᵐᵒᵖ (Fin (extendedRank B ((i : ℤ) + 1))))
    (Pi.basisFun Rᵐᵒᵖ (Fin (extendedRank B i))) (ChainComplex.of.d
      (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (extendedRank B n) → Rᵐᵒᵖ))
      (fun n => ModuleCat.ofHom (extendedDifferential B n)) ((i : ℤ) + 1) i).hom = _
  rw [ChainComplex.of_d]
  exact LinearMap.toMatrix'_toLin' (B.differential i)

/-- The part of a based complex in degrees `0, 1, 2, …`. -/
def nonnegPart (D : BasedChainComplex R) : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℕ :=
  ChainComplex.of (fun i => D.complex.X i) (fun i => D.complex.d (i + 1 : ℕ) i) fun _ =>
    D.complex.d_comp_d _ _ _

/-- The differentials of the part in degrees `0, 1, 2, …` are those of the complex. -/
theorem nonnegPart_d (D : BasedChainComplex R) (i : ℕ) :
    (nonnegPart D).d (i + 1) i = D.complex.d (i + 1 : ℕ) i :=
  ChainComplex.of_d (fun i : ℕ => D.complex.X i) (fun i => D.complex.d (i + 1 : ℕ) i) i

/-- A based complex without basis vectors in negative degrees is acyclic exactly when its part in
degrees `0, 1, 2, …` is. -/
theorem acyclic_iff_acyclic_nonnegPart (D : BasedChainComplex R) (hD : ∀ n < 0, D.rank n = 0) :
    D.complex.Acyclic ↔ (nonnegPart D).Acyclic := by
  have hz : ∀ n < 0, Limits.IsZero (D.complex.X n) := fun n hn =>
    have : IsEmpty (Fin (D.rank n)) := by rw [hD n hn]; infer_instance
    have := (D.basis n).repr.toEquiv.subsingleton
    ModuleCat.isZero_of_subsingleton _
  have key : ∀ i : ℕ, D.complex.ExactAt i ↔ (nonnegPart D).ExactAt i
    | 0 => by
      rw [D.complex.exactAt_iff' (0 + 1 : ℕ) (0 : ℕ) (-1) (by simp) (by simp),
        (nonnegPart D).exactAt_iff' 1 0 0 (by simp) (by simp),
        ShortComplex.exact_iff_epi _ ((hz (-1) (by simp)).eq_of_tgt _ _),
        ShortComplex.exact_iff_epi _ ((nonnegPart D).shape _ _ (by simp))]
      exact (congrArg Epi (nonnegPart_d D 0)).symm.to_iff
    | i + 1 => by
      rw [D.complex.exactAt_iff' (i + 1 + 1 : ℕ) (i + 1 : ℕ) i (by simp) (by simp),
        (nonnegPart D).exactAt_iff' (i + 1 + 1) (i + 1) i (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
      change _ ↔ ∀ x, ((nonnegPart D).d (i + 1) i).hom x = 0 →
        ∃ y, ((nonnegPart D).d (i + 1 + 1) (i + 1)).hom y = x
      rw [nonnegPart_d, nonnegPart_d]
      rfl
  refine ⟨fun h i => (key i).1 (h i), fun h n => ?_⟩
  rcases n with i | i
  · exact (key i).2 (h i)
  · exact HomologicalComplex.ExactAt.of_isZero (hz _ (Int.negSucc_lt_zero i))

variable {F : Type u} [Field F]

/-- Over a field, a based complex without basis vectors in negative degrees is acyclic exactly when
the complex of its matrices is. -/
theorem acyclic_iff_isAcyclic_complexMatrices (D : BasedChainComplex F)
    (hD : ∀ n < 0, D.rank n = 0) : D.complex.Acyclic ↔ (complexMatrices D).IsAcyclic :=
  (acyclic_iff_acyclic_nonnegPart D hD).trans
    (Canon.BasedChainComplex.Coordinates.acyclic_iff (c := fun i => D.basis i) fun i j =>
      (congrArg (fun f => f.hom (D.basis (i + 1 : ℕ) j)) (nonnegPart_d D i)).trans
        (((D.basis i).sum_repr _).symm.trans (Finset.sum_congr rfl fun k _ =>
          congrArg (· • D.basis i k) (LinearMap.toMatrix_apply _ _ _ k j).symm)))

end SharedLemmasB
