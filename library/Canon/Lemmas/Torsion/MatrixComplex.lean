/-
Chain complexes of coordinate spaces given by matrices, and their torsion in the standard bases.
-/
import Canon.Lemmas.Torsion.TwoTerm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Chain complexes given by matrices

A sequence of matrices `M n`, with rows indexed by `ι n` and columns by `ι (n + 1)`, such that
`M n * M (n + 1) = 0`, is a chain complex of coordinate spaces `ι n → F`, which come with their
standard bases.  This file computes the differential of this complex, gives a criterion for it
not to be acyclic (a non-zero row vector killed by `M 0`), computes its torsion when the
complex has two terms (the inverse of the determinant of `M 0`), and compares the torsions of
two sequences of matrices that differ by a change of the bases.

* `Torsion.matrixComplex M hM`: the complex; `Torsion.matrixBasis M hM e`: its standard basis,
  listed in the order given by `e`.
* `Torsion.not_acyclic_matrixComplex_of_vecMul_eq_zero`, `Torsion.acyclicTorsion_matrixComplex`,
  `Torsion.acyclic_matrixComplex_iff`.
* `Torsion.acyclicTorsion_matrixComplex_reorder`: another order of the standard bases changes
  the torsion at most by the sign; `Torsion.acyclicTorsion_matrixComplex_swap`: exchanging two
  basis vectors of degree `0` changes the sign.
* `Torsion.acyclicTorsion_eq_of_linearEquiv`: the torsion is invariant under isomorphisms of
  based complexes; `Torsion.acyclicTorsion_matrixComplex_conj`: sequences of matrices that are
  intertwined by invertible matrices `D n` have torsions that differ by the alternating product
  of the determinants of the `D n`.
-/

open CategoryTheory

namespace Torsion

universe u

variable {F : Type u} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)

/-- The chain complex of the coordinate spaces `ι n → F` whose differential from degree `n + 1`
to degree `n` is multiplication by the matrix `M n`. -/
noncomputable def matrixComplex : ChainComplex (ModuleCat.{u} F) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of F (ι n → F))
    (fun n => ModuleCat.ofHom (Matrix.mulVecLin (M n)))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, hM n, Matrix.mulVecLin_zero]
      rfl)

/-- The standard basis of the chain space of degree `n`, listed in the order given by `e n`. -/
noncomputable def matrixBasis {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (n : ℕ) :
    Module.Basis (Fin (N n)) F ((matrixComplex M hM).X n) :=
  (Pi.basisFun F (ι n)).reindex (e n)

omit [∀ n, DecidableEq (ι n)] in
/-- The differential of the complex of a sequence of matrices. -/
theorem matrixComplex_d (n : ℕ) :
    (matrixComplex M hM).d (n + 1) n = ModuleCat.ofHom (Matrix.mulVecLin (M n)) :=
  ChainComplex.of_d (fun n => ModuleCat.of F (ι n → F))
    (fun n => ModuleCat.ofHom (Matrix.mulVecLin (M n))) n

omit [∀ n, DecidableEq (ι n)] in
/-- The differential of the complex of a sequence of matrices is multiplication by them. -/
theorem matrixComplex_d_apply (n : ℕ) (x : ι (n + 1) → F) :
    ((matrixComplex M hM).d (n + 1) n).hom x = (M n).mulVec x := by
  rw [matrixComplex_d]
  rfl

/-- The vectors of the standard basis. -/
theorem matrixBasis_apply {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (n : ℕ) (j : Fin (N n)) :
    matrixBasis M hM e n j = Pi.single ((e n).symm j) (1 : F) := by
  have h : ((Pi.basisFun F (ι n)).reindex (e n)) j = Pi.single ((e n).symm j) (1 : F) := by
    rw [Module.Basis.reindex_apply, Pi.basisFun_apply]
  exact h

omit [∀ n, DecidableEq (ι n)] in
/-- The coordinates in the standard basis. -/
theorem matrixBasis_repr {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (n : ℕ) (x : ι n → F)
    (j : Fin (N n)) : (matrixBasis M hM e n).repr x j = x ((e n).symm j) := by
  have h : ((Pi.basisFun F (ι n)).reindex (e n)).repr x j = x ((e n).symm j) := by
    rw [Module.Basis.repr_reindex_apply, Pi.basisFun_repr]
  exact h

omit [∀ n, DecidableEq (ι n)] in
/-- If the complex of a sequence of matrices is acyclic, its first differential is onto. -/
theorem exists_mulVec_eq_of_acyclic (hC : (matrixComplex M hM).Acyclic) (x : ι 0 → F) :
    ∃ y : ι 1 → F, (M 0).mulVec y = x := by
  obtain ⟨z, hz⟩ := exists_cycle_zero (matrixComplex M hM) x
  have hsub := subsingleton_homology_of_acyclic (matrixComplex M hM) hC 0
  have h0 : ((matrixComplex M hM).homologyπ 0).hom z = 0 := hsub.elim _ _
  obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff (matrixComplex M hM) 0 z).1 h0
  refine ⟨y, ?_⟩
  rw [← matrixComplex_d_apply M hM 0 y]
  exact hy.trans hz

/-- A complex of matrices is not acyclic if a non-zero row vector is killed by the first matrix:
such a vector is a non-zero linear form on the chains of degree `0` that vanishes on the
boundaries. -/
theorem not_acyclic_matrixComplex_of_vecMul_eq_zero (w : ι 0 → F) (hw : w ≠ 0)
    (h : Matrix.vecMul w (M 0) = 0) : ¬ (matrixComplex M hM).Acyclic := by
  intro hC
  apply hw
  funext i
  obtain ⟨y, hy⟩ := exists_mulVec_eq_of_acyclic M hM hC (Pi.single i 1)
  have h1 : w ⬝ᵥ (M 0).mulVec y = 0 := by
    rw [Matrix.dotProduct_mulVec, h, zero_dotProduct]
  rw [hy, dotProduct_single, mul_one] at h1
  exact h1

variable {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n))

/-- The torsion of a two-term complex of matrices in the standard bases: the inverse of the
determinant of the first matrix, with rows and columns in the given orders. -/
theorem acyclicTorsion_matrixComplex (hN : ∀ i, 2 ≤ i → N i = 0) (h01 : N 0 = N 1) :
    acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e) =
      ((M 0).submatrix (e 0).symm (fun j => (e 1).symm (Fin.cast h01 j))).det⁻¹ := by
  rw [acyclicTorsion_twoTerm _ _ hN]
  unfold bracket
  rw [dif_pos h01, Module.Basis.det_apply]
  congr 2
  ext i j
  have hd : ((matrixComplex M hM).d 1 0).hom (matrixBasis M hM e 1 (Fin.cast h01 j)) =
      (M 0).mulVec (Pi.single ((e 1).symm (Fin.cast h01 j)) 1) := by
    rw [← matrixBasis_apply M hM e 1]
    exact matrixComplex_d_apply M hM 0 _
  rw [Module.Basis.toMatrix_apply, Function.comp_apply, hd, matrixBasis_repr,
    Matrix.mulVec_single_one, Matrix.submatrix_apply]
  rfl

/-- A two-term complex of matrices is acyclic exactly when its first matrix, with rows and
columns in the given orders, has non-zero determinant. -/
theorem acyclic_matrixComplex_iff (hN : ∀ i, 2 ≤ i → N i = 0) (h01 : N 0 = N 1) :
    (matrixComplex M hM).Acyclic ↔
      ((M 0).submatrix (e 0).symm (fun j => (e 1).symm (Fin.cast h01 j))).det ≠ 0 := by
  have h := acyclicTorsion_eq_zero_iff (matrixBasis M hM e) 1 (fun i hi => hN i hi)
  rw [acyclicTorsion_matrixComplex M hM e hN h01, inv_eq_zero] at h
  rw [ne_eq, h, not_not]

/-- Listing the standard bases in another order changes the torsion of a complex of matrices
at most by the sign. -/
theorem acyclicTorsion_matrixComplex_reorder {N' : ℕ → ℕ} (e' : ∀ n, ι n ≃ Fin (N' n)) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) :
    acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e') =
        acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e) ∨
      acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e') =
        -acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e) := by
  have hN : N' = N := funext fun n => by
    have h := Fintype.card_congr ((e' n).symm.trans (e n))
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  subst hN
  rw [acyclicTorsion_chain_basis_change (matrixBasis M hM e) (matrixBasis M hM e') m hm]
  have hdet : ∀ i, (matrixBasis M hM e' i).det (matrixBasis M hM e i) = 1 ∨
      (matrixBasis M hM e' i).det (matrixBasis M hM e i) = -1 := by
    intro i
    have hfun : (matrixBasis M hM e i : Fin (N' i) → (matrixComplex M hM).X i) =
        matrixBasis M hM e' i ∘ ((e i).symm.trans (e' i)) := by
      funext j
      rw [Function.comp_apply, matrixBasis_apply, matrixBasis_apply, Equiv.trans_apply,
        Equiv.symm_apply_apply]
    rw [hfun, AlternatingMap.map_perm, Module.Basis.det_self]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ((e i).symm.trans (e' i))) with h | h
    · left
      rw [h, one_smul]
    · right
      rw [h, Units.neg_smul, one_smul]
  have hprod : ∀ s : Finset ℕ,
      (∏ i ∈ s, (matrixBasis M hM e' i).det (matrixBasis M hM e i) ^ ((-1 : ℤ) ^ (i + 1))) = 1 ∨
      (∏ i ∈ s, (matrixBasis M hM e' i).det (matrixBasis M hM e i) ^ ((-1 : ℤ) ^ (i + 1))) =
        -1 := by
    intro s
    refine Finset.prod_induction _ (fun x : F => x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun i _ => ?_
    · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
    · rcases hdet i with h | h
      · left
        rw [h, one_zpow]
      · rw [h]
        rcases Int.even_or_odd ((-1 : ℤ) ^ (i + 1)) with h2 | h2
        · left
          exact h2.neg_one_zpow
        · right
          exact h2.neg_one_zpow
  rcases hprod (Finset.range (m + 1)) with h | h
  · left
    rw [h, one_mul]
  · right
    rw [h, neg_one_mul]

/-- Exchanging two vectors of the standard basis in degree `0` changes the sign of the torsion of
a complex of matrices. -/
theorem acyclicTorsion_matrixComplex_swap (a b : ι 0) (hab : a ≠ b) (m : ℕ)
    (hm : ∀ i, m < i → N i = 0) :
    acyclicTorsion (matrixComplex M hM)
        (matrixBasis M hM (Function.update e 0 ((e 0).trans (Equiv.swap (e 0 a) (e 0 b))))) =
      -acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e) := by
  set e' : ∀ n, ι n ≃ Fin (N n) :=
    Function.update e 0 ((e 0).trans (Equiv.swap (e 0 a) (e 0 b))) with he'
  rw [acyclicTorsion_chain_basis_change (matrixBasis M hM e) (matrixBasis M hM e') m hm]
  have h0 : (matrixBasis M hM e' 0).det (matrixBasis M hM e 0) = -1 := by
    have hfun : (matrixBasis M hM e 0 : Fin (N 0) → (matrixComplex M hM).X 0) =
        matrixBasis M hM e' 0 ∘ (Equiv.swap (e 0 a) (e 0 b)) := by
      funext j
      rw [Function.comp_apply, matrixBasis_apply, matrixBasis_apply, he',
        Function.update_self, Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_self]
    rw [hfun, AlternatingMap.map_perm, Module.Basis.det_self,
      Equiv.Perm.sign_swap (fun h => hab ((e 0).injective h)), Units.neg_smul, one_smul]
  have hi : ∀ i, i ≠ 0 → (matrixBasis M hM e' i).det (matrixBasis M hM e i) = 1 := by
    intro i hi
    have : e' i = e i := by rw [he', Function.update_of_ne hi]
    unfold matrixBasis
    rw [this]
    exact Module.Basis.det_self _
  rw [Finset.prod_eq_single 0 (fun i _ hi0 => by rw [hi i hi0, one_zpow])
    (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos m)) h), h0]
  norm_num

/-! ### Isomorphic complexes -/

section Iso

universe v

/-- **Invariance of the torsion under isomorphisms.**  Linear equivalences `f i : C'_i ≃ C_i`
that commute with the differentials carry the torsion of `C'` for the bases `c'` to the torsion
of `C` for the image bases. -/
theorem acyclicTorsion_eq_of_linearEquiv {C C' : ChainComplex (ModuleCat.{v} F) ℕ} {n : ℕ → ℕ}
    (c' : ∀ i, Module.Basis (Fin (n i)) F (C'.X i)) (f : ∀ i, C'.X i ≃ₗ[F] C.X i)
    (hf : ∀ i (x : C'.X (i + 1)),
      f i ((C'.d (i + 1) i).hom x) = (C.d (i + 1) i).hom (f (i + 1) x))
    (m : ℕ) (hm : ∀ i, m < i → n i = 0) :
    acyclicTorsion C' c' = acyclicTorsion C (fun i => (c' i).map (f i)) := by
  have φ : C' ≅ C := HomologicalComplex.Hom.isoOfComponents (fun i => (f i).toModuleIso) (by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    ext x
    exact (hf j x).symm)
  have hiff : C'.Acyclic ↔ C.Acyclic :=
    ⟨fun h i => (h i).of_iso φ, fun h i => (h i).of_iso φ.symm⟩
  by_cases hC : C.Acyclic
  · have hC' := hiff.2 hC
    rw [acyclicTorsion_eq_torsion c' (emptyHomologyBasis C' hC'),
      acyclicTorsion_eq_torsion _ (emptyHomologyBasis C hC)]
    obtain ⟨m₁, r, b, z, hsub, hsplit, ht⟩ :=
      isTorsionValue_torsion C' c' (emptyHomologyBasis C' hC') m hm
    have hbd : ∀ i, boundarySeq C (fun i j => f i (b i j)) (i + 1) i =
        f i ∘ boundarySeq C' b (i + 1) i := by
      intro i
      funext x
      exact (hf i (b (i + 1) x)).symm
    refine IsTorsionValue.eq_torsion ⟨m₁, r, fun i j => f i (b i j), fun i j => j.elim0,
      fun i hi => ?_, ⟨hsplit.1, fun i => ?_, fun i => ?_, fun i j => j.elim0⟩, ?_⟩
    · have := hsub i hi
      exact (f i).symm.injective.subsingleton
    · rw [hbd]
      exact (hsplit.2.1 i).map' (f i).toLinearMap (LinearMap.ker_eq_bot.2 (f i).injective)
    · rw [hbd]
      rintro y ⟨x, rfl⟩
      have hx : (C'.d (i + 1) i).hom ((f (i + 1)).symm x) ∈
          Submodule.span F (Set.range (boundarySeq C' b (i + 1) i)) :=
        hsplit.2.2.1 i ⟨_, rfl⟩
      have h2 := Submodule.mem_map_of_mem (f := (f i).toLinearMap) hx
      rw [Submodule.map_span, ← Set.range_comp] at h2
      have h3 : (f i).toLinearMap ((C'.d (i + 1) i).hom ((f (i + 1)).symm x)) =
          (C.d (i + 1) i).hom x := by
        change f i ((C'.d (i + 1) i).hom ((f (i + 1)).symm x)) = _
        rw [hf, LinearEquiv.apply_symm_apply]
      rw [h3] at h2
      exact h2
    · rw [ht]
      unfold torsionOf
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1
      unfold bracket
      split_ifs with h
      · rw [Module.Basis.det_map]
        congr 1
        funext p
        simp only [Function.comp_apply]
        rw [LinearEquiv.eq_symm_apply]
        generalize Fin.cast h p = q
        unfold juxtaposed
        refine Fin.addCases (fun q₁ => ?_) (fun q₂ => ?_) q
        · rw [Fin.append_left, Fin.append_left]
          refine Fin.addCases (fun q₃ => ?_) (fun q₄ => q₄.elim0) q₁
          rw [Fin.append_left, Fin.append_left, hbd]
          rfl
        · rw [Fin.append_right, Fin.append_right]
      · rfl
  · rw [acyclicTorsion_of_not_acyclic _ hC, acyclicTorsion_of_not_acyclic _ (fun h => hC (hiff.1 h))]


/-- The determinant of a basis with respect to its image under a linear equivalence `g` is the
inverse of the determinant of `g`. -/
theorem det_map_self {κ V : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module F V]
    (c : Module.Basis κ F V) (g : V ≃ₗ[F] V) :
    (c.map g).det c = (LinearMap.det (g : V →ₗ[F] V))⁻¹ := by
  rw [Module.Basis.det_map]
  have h := Module.Basis.det_comp c (g.symm : V →ₗ[F] V) c
  rw [Module.Basis.det_self, mul_one, LinearEquiv.det_coe_symm] at h
  exact h

end Iso

section Conj

variable (M' : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM' : ∀ n, M' n * M' (n + 1) = 0)

/-- **Conjugate complexes of matrices.**  If invertible matrices `D n` intertwine two sequences
of matrices, `D n * M' n = M n * D (n + 1)`, then the torsion of the complex of `M'` in the
standard bases is the torsion of the complex of `M` times the alternating product
`∏ᵢ (det Dᵢ) ^ ((-1) ^ i)`. -/
theorem acyclicTorsion_matrixComplex_conj (D : ∀ n, Matrix (ι n) (ι n) F)
    (hD : ∀ n, IsUnit (D n).det) (hcomm : ∀ n, D n * M' n = M n * D (n + 1))
    {N : ℕ → ℕ} (e : ∀ n, ι n ≃ Fin (N n)) (m : ℕ) (hm : ∀ i, m < i → N i = 0) :
    acyclicTorsion (matrixComplex M' hM') (matrixBasis M' hM' e) =
      (∏ i ∈ Finset.range (m + 1), (D i).det ^ ((-1 : ℤ) ^ i)) *
        acyclicTorsion (matrixComplex M hM) (matrixBasis M hM e) := by
  let f : ∀ i, (ι i → F) ≃ₗ[F] (ι i → F) := fun i =>
    Matrix.toLinearEquiv' (D i) ((D i).invertibleOfIsUnitDet (hD i))
  have hfapp : ∀ i (x : ι i → F), f i x = (D i).mulVec x := fun i x => rfl
  have hdet : ∀ i, LinearMap.det (f i : (ι i → F) →ₗ[F] (ι i → F)) = (D i).det := fun i =>
    LinearMap.det_toLin' (D i)
  have hcommute : ∀ i (x : ι (i + 1) → F),
      f i ((M' i).mulVec x) = (M i).mulVec (f (i + 1) x) := by
    intro i x
    rw [hfapp, hfapp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]
  have h1 : acyclicTorsion (matrixComplex M' hM') (matrixBasis M' hM' e) =
      acyclicTorsion (matrixComplex M hM) (fun i => (matrixBasis M' hM' e i).map (f i)) :=
    acyclicTorsion_eq_of_linearEquiv (C := matrixComplex M hM) (C' := matrixComplex M' hM')
      (matrixBasis M' hM' e) f (fun i x =>
        (congrArg (f i) (matrixComplex_d_apply M' hM' i x)).trans
          ((hcommute i x).trans (matrixComplex_d_apply M hM i (f (i + 1) x)).symm)) m hm
  have h2 : ∀ i, ((matrixBasis M' hM' e i).map (f i)).det (matrixBasis M hM e i) =
      ((D i).det)⁻¹ := fun i =>
    (det_map_self ((Pi.basisFun F (ι i)).reindex (e i)) (f i)).trans (by rw [hdet])
  rw [h1, acyclicTorsion_chain_basis_change (matrixBasis M hM e) _ m hm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (congrArg (· ^ ((-1 : ℤ) ^ (i + 1))) (h2 i)).trans
    (by rw [inv_zpow', pow_succ, mul_neg_one, neg_neg])

end Conj

end Torsion
