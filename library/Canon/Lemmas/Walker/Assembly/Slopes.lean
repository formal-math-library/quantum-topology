/-
The words of a Heegaard splitting whose second handlebody is given by the slopes of the handles.
-/
import Canon.Lemmas.Casson.AllMarkings
import Canon.Lemmas.SU2Rep.TwistPairing
import Canon.Lemmas.Walker.SlopeInduction

/-!
# The words of a splitting with given slopes

The punctured surface has the free generators `a_0, b_0, a_1, b_1, …`.  A handlebody is given by
the words in its free group that these generators become; their product of commutators is trivial.
The words `a_i ↦ x_i ^ p_i`, `b_i ↦ x_i ^ (-q_i)` are those of the handlebody in which the curve of
class `p_i b_i + q_i a_i` on handle `i` bounds a disc, for every `i`.

## Main definition

* `ComparisonTheorems.Walker.slopeWord s`: these words, `(p_i, q_i) = s i`.

## Main results

* `ComparisonTheorems.Walker.commutatorWord_slopeWord`, `surjective_lift_slopeWord`: they are words of a
  handlebody.
* `ComparisonTheorems.Walker.classMatrix_mul_transpose_comm`, `exists_classMatrix_mulVec`: the classes of
  the generators in the first homology of a handlebody satisfy the two conditions of the induction
  over the slopes.
* `ComparisonTheorems.Walker.exists_det_homologyMatrix_slopeWord`: the determinant of the homology matrix
  is that of the matrix of the slopes, up to a sign that depends on the genus only.
-/

open Function SU2Rep Casson Casson.IsCassonOrientation
open scoped Matrix

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The words of the handlebody in which the curve of class `p b_i + q a_i` on handle `i` bounds a
disc, where `(p, q) = s i`. -/
def slopeWord (s : Fin g → ℤ × ℤ) (k : Fin (2 * g)) : FreeGroup (Fin g) :=
  FreeGroup.of ((pairPlace g).symm k).1 ^
    ![(s ((pairPlace g).symm k).1).1, -(s ((pairPlace g).symm k).1).2] ((pairPlace g).symm k).2

/-- The words of the first generators of the handles. -/
theorem evenTerms_slopeWord (s : Fin g → ℤ × ℤ) (i : Fin g) :
    evenTerms (slopeWord s) i = FreeGroup.of i ^ (s i).1 := by
  simp [evenTerms_eq, slopeWord]

/-- The words of the second generators of the handles. -/
theorem oddTerms_slopeWord (s : Fin g → ℤ × ℤ) (i : Fin g) :
    oddTerms (slopeWord s) i = FreeGroup.of i ^ (-(s i).2) := by
  simp [oddTerms_eq, slopeWord]

/-- The product of the commutators of the words is trivial. -/
theorem commutatorWord_slopeWord (s : Fin g → ℤ × ℤ) : commutatorWord (slopeWord s) = 1 := by
  rw [commutatorWord_eq]
  refine commutatorProd_eq_one_of_commute _ _ (fun i => ?_) g
  rw [evenTerms_slopeWord, oddTerms_slopeWord]
  exact (zpow_mul_comm _ _ _)

/-- The words of primitive slopes generate the free group. -/
theorem surjective_lift_slopeWord {s : Fin g → ℤ × ℤ} (hs : ∀ i, IsCoprime (s i).1 (s i).2) :
    Surjective (FreeGroup.lift (slopeWord s)) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨x, y, h⟩ := hs i
  refine ⟨FreeGroup.of (pairPlace g (i, 0)) ^ x * FreeGroup.of (pairPlace g (i, 1)) ^ (-y), ?_⟩
  have e := evenTerms_slopeWord s i
  have o := oddTerms_slopeWord s i
  rw [evenTerms_eq] at e
  rw [oddTerms_eq] at o
  simp only [map_mul, map_zpow, FreeGroup.lift_apply_of, e, o, ← zpow_mul, ← zpow_add]
  rw [show (s i).1 * x + -(s i).2 * -y = 1 by linear_combination h, zpow_one]

/-- The matrix of the classes of the words `w j` in the first homology of the handlebody. -/
def classMatrix (w : Fin g → FreeGroup (Fin g)) : Matrix (Fin g) (Fin g) ℤ :=
  Matrix.of fun i j => exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (w j) i

/-- The Fox sum of a 2-cocycle of a free group vanishes on words whose product of commutators is
trivial, because the cocycle is a coboundary. -/
theorem foxSum_eq_zero {α : Type*} (f : TwoCocycle (FreeGroup α)) (a b : Fin g → FreeGroup α)
    (h : commutatorProd a b g = 1) : foxSum a b f.toFun = 0 := by
  set φ : FreeGroup α →* f.Ext := FreeGroup.lift fun i => ⟨0, FreeGroup.of i⟩ with hφ
  have hp : ∀ z, (φ z).elt = z := DFunLike.congr_fun
    (FreeGroup.ext_hom ((TwoCocycle.Ext.proj f).comp φ) (MonoidHom.id _) fun i => by
      simp [hφ, TwoCocycle.Ext.proj])
  have hc : ∀ z w, f.toFun z w = (φ (z * w)).val - (φ z).val - (φ w).val := fun z w => by
    rw [map_mul, TwoCocycle.Ext.mul_val, hp, hp]
    ring
  rw [foxSum_congr a b hc, foxSum_coboundary a b fun z => (φ z).val, ← prod_take_ofFn_self]
  exact sub_eq_zero.2 (congrArg (fun z => (φ z).val) h)

/-- The classes of the boundary curves in the first homology of a handlebody are isotropic. -/
theorem classMatrix_mul_transpose_comm {u : Fin (2 * g) → FreeGroup (Fin g)}
    (hu : commutatorWord u = 1) :
    classMatrix (evenTerms u) * (classMatrix (oddTerms u))ᵀ =
      classMatrix (oddTerms u) * (classMatrix (evenTerms u))ᵀ := by
  obtain ⟨q, hq⟩ := exponentSum_hom (FreeGroupBasis.ofFreeGroup (Fin g))
  ext i k
  let π : Fin g → FreeGroup (Fin g) →* Multiplicative ℤ := fun k =>
    (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) k)).comp q
  have hπ : ∀ k y, (π k y).toAdd = exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) y k :=
    fun k y => congrFun (hq y) k
  have h := foxSum_eq_zero (TwoCocycle.cup (π i) (π k)) (evenTerms u) (oddTerms u)
    (commutatorWord_eq u ▸ hu)
  rw [foxSum_cup, Finset.sum_sub_distrib, sub_eq_zero] at h
  simp only [hπ] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, classMatrix, Matrix.of_apply]
  exact_mod_cast h

/-- The classes of the boundary curves span the first homology of a handlebody. -/
theorem exists_classMatrix_mulVec {u : Fin (2 * g) → FreeGroup (Fin g)}
    (hu : Surjective (FreeGroup.lift u)) (v : Fin g → ℤ) :
    ∃ x y, classMatrix (oddTerms u) *ᵥ x + classMatrix (evenTerms u) *ᵥ y = v := by
  choose z hz using fun i : Fin g => hu (FreeGroup.of i)
  let n : Fin (2 * g) → ℤ := fun k =>
    ∑ i, v i * exponentSum (FreeGroupBasis.ofFreeGroup (Fin (2 * g))) (z i) k
  have key : ∀ l, ∑ k, exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (u k) l * n k = v l := by
    intro l
    have h : ∀ i, ∑ k, exponentSum (FreeGroupBasis.ofFreeGroup (Fin (2 * g))) (z i) k *
        exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (u k) l = if i = l then 1 else 0 := by
      intro i
      have e := exponentSum_map (FreeGroupBasis.ofFreeGroup (Fin (2 * g)))
        (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.lift u) (z i) l
      simp only [hz, FreeGroupBasis.ofFreeGroup_apply, FreeGroup.lift_apply_of] at e
      rw [← e, ← FreeGroupBasis.ofFreeGroup_apply, exponentSum_self, Pi.single_apply]
      simp only [eq_comm]
    simp only [n, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc _ = ∑ i, v i * ∑ k, exponentSum (FreeGroupBasis.ofFreeGroup (Fin (2 * g))) (z i) k *
        exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (u k) l := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      _ = v l := by simp [h]
  refine ⟨oddTerms n, evenTerms n, funext fun l => ?_⟩
  rw [← key l, ← Equiv.sum_comp (pairPlace g), Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, classMatrix, Matrix.of_apply, evenTerms_eq,
    oddTerms_eq]
  ring

/-- The determinant of a matrix of four diagonal blocks. -/
theorem det_fromBlocks_diagonal {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (a b c d : ι → R) :
    (Matrix.fromBlocks (Matrix.diagonal a) (Matrix.diagonal b) (Matrix.diagonal c)
      (Matrix.diagonal d)).det = ∏ i, (a i * d i - b i * c i) := by
  let e : Fin 2 × ι ≃ ι ⊕ ι :=
    (finTwoEquiv.prodCongr (Equiv.refl ι)).trans (Equiv.boolProdEquivSum ι)
  have h : (Matrix.fromBlocks (Matrix.diagonal a) (Matrix.diagonal b) (Matrix.diagonal c)
      (Matrix.diagonal d)).submatrix e e =
      Matrix.blockDiagonal fun i => !![a i, b i; c i, d i] := by
    ext ⟨p, i⟩ ⟨q, j⟩
    fin_cases p <;> fin_cases q <;>
      simp [e, Matrix.blockDiagonal_apply, Matrix.diagonal_apply, finTwoEquiv]
  rw [← Matrix.det_submatrix_equiv_self e, h, Matrix.det_blockDiagonal]
  simp [Matrix.det_fin_two]

/-- The determinant of the homology matrix of a splitting with given slopes is that of the matrix
of the slopes, up to a sign that depends on the genus only. -/
theorem exists_det_homologyMatrix_slopeWord (g : ℕ) : ∃ ε : ℤˣ,
    ∀ (u : Fin (2 * g) → FreeGroup (Fin g)) (s : Fin g → ℤ × ℤ),
      (∀ i, IsCoprime (s i).1 (s i).2) →
      (homologyMatrix FreeGroup.of (FreeGroupBasis.ofFreeGroup (Fin g))
          (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.lift u)
          (FreeGroup.lift (slopeWord s))).det =
        ε * (slopeMatrix (classMatrix (evenTerms u)) (classMatrix (oddTerms u)) s).det := by
  let r : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := Equiv.ofBijective _ (Matrix.bijective_sumElim_even_odd g)
  refine ⟨Equiv.Perm.sign (r.symm.trans e) * (-1) ^ g, fun u s hs => ?_⟩
  set A := homologyMatrix FreeGroup.of (FreeGroupBasis.ofFreeGroup (Fin g))
    (FreeGroupBasis.ofFreeGroup (Fin g)) (FreeGroup.lift u) (FreeGroup.lift (slopeWord s)) with hA
  choose x y hxy using hs
  have h : A.submatrix r e = Matrix.fromBlocks (classMatrix (evenTerms u))
      (classMatrix (oddTerms u)) (Matrix.diagonal fun i => (s i).1)
      (Matrix.diagonal fun i => -(s i).2) := by
    have hz : ∀ (f : Fin g → ℤ) (i j : Fin g), exponentSum (FreeGroupBasis.ofFreeGroup (Fin g))
        (FreeGroup.of j ^ f j) i = Matrix.diagonal f i j := fun f i j => by
      obtain ⟨q, hq⟩ := exponentSum_hom (FreeGroupBasis.ofFreeGroup (Fin g))
      rw [← hq, map_zpow, toAdd_zpow, hq, ← FreeGroupBasis.ofFreeGroup_apply, exponentSum_self]
      rcases eq_or_ne i j with rfl | h <;> simp [*]
    have he := evenTerms_slopeWord s
    have ho := oddTerms_slopeWord s
    simp only [evenTerms, oddTerms] at he ho
    ext (i | i) (j | j)
    · simp [hA, r, e, homologyMatrix, classMatrix, evenTerms]
    · simp [hA, r, e, homologyMatrix, classMatrix, oddTerms]
    · simp [hA, r, e, homologyMatrix, he, hz fun i => (s i).1]
    · simp [hA, r, e, homologyMatrix, ho, hz fun i => -(s i).2, -zpow_neg]
  have h' : (A.submatrix r e).det * (-1) ^ g =
      (slopeMatrix (classMatrix (evenTerms u)) (classMatrix (oddTerms u)) s).det := by
    have h1 := congrArg Matrix.det (Matrix.fromBlocks_multiply (classMatrix (evenTerms u))
      (classMatrix (oddTerms u)) (Matrix.diagonal fun i => (s i).1)
      (Matrix.diagonal fun i => -(s i).2) (Matrix.diagonal fun i => (s i).2)
      (Matrix.diagonal x) (Matrix.diagonal fun i => (s i).1) (Matrix.diagonal fun i => -y i))
    have h2 : ∀ i, (s i).2 * -y i - x i * (s i).1 = -1 := fun i => by linear_combination -hxy i
    have h3 : ∀ i, (s i).1 * x i + -(s i).2 * -y i = 1 := fun i => by linear_combination hxy i
    have h4 : ∀ i, (s i).1 * (s i).2 + -(s i).2 * (s i).1 = 0 := fun i => by ring
    rw [← h, Matrix.det_mul, det_fromBlocks_diagonal] at h1
    simp only [h2, h3, h4, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.diagonal_zero,
      Matrix.diagonal_one, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    congr 1
    ext i j
    simp [slopeMatrix]
    ring
  have h5 : (A.submatrix r e).det = Equiv.Perm.sign (r.symm.trans e) * A.det := by
    have h6 := Matrix.det_permute' (r.symm.trans e) A
    rw [Int.cast_id] at h6
    rw [← h6, ← Matrix.det_submatrix_equiv_self r]
    congr 1
    ext i j
    simp
  rw [← h', h5]
  push_cast
  rcases Int.units_eq_one_or (Equiv.Perm.sign (r.symm.trans e)) with h | h <;>
    rcases neg_one_pow_eq_or ℤ g with h' | h' <;> simp [h, h']

end ComparisonTheorems.Walker
