/-
Invariant subspaces killed by a covector, sorted by their Jordan types.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.KernelBundle
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.BlockProd
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Invariant subspaces by their types

The type of an operator on an invariant subspace and on its quotient is read from the ranks of
the products of the powers of `a - c` with the projector of the subspace and its complement.  So
the subspaces of given types form a constructible set, there are finitely many types, and
`omega` is a finite sum over them.

## Main definitions

* `SkeinStructure.PlaneCurve.typeCutSet`: the invariant subspaces killed by the covector with
  given types below and above.
* `SkeinStructure.PlaneCurve.typeSet`: a finite set that holds all the types.
* `SkeinStructure.PlaneCurve.elementaryHom`: the substitution of `e_k` for `h_k`.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_setOf_types`.
* `SkeinStructure.PlaneCurve.subspaceChi_typeCutSet_conj`.
* `SkeinStructure.PlaneCurve.omega_eq_sum_typeCuts`.
-/

open Set Module Matrix
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Stable subspaces killed by `η` with the given types below and above. -/
def typeCutSet (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) (x y : MvPolynomial ℕ ℤ) :
    Set (Submodule ℂ (ι → ℂ)) :=
  {U | U ≤ LinearMap.ker η ∧ ∃ h : U ≤ U.comap a,
    blockProd (fun k => complete ℤ k) (a.restrict h) = x ∧
      blockProd (fun k => complete ℤ k) (U.mapQ U a h) = y}

/-- The power of a shifted operator, as a matrix. -/
def shiftPow (a : End ℂ (ι → ℂ)) (c : ℂ) (k : ℕ) : Matrix ι ι ℂ :=
  LinearMap.toMatrix' ((a - c • 1) ^ k)

/-- The number of blocks of a given size from the ranks of the powers and the dimension. -/
def blockCount (d : ℕ) (r : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((d - r k) - (d - r (k - 1))) - ((d - r (k + 1)) - (d - r k))

/-- Below, the rank of a power is that of its product with the projector. -/
theorem finrank_ker_restrict_pow {a : End ℂ (ι → ℂ)} {U : Submodule ℂ (ι → ℂ)}
    (h : U ≤ U.comap a) (c : ℂ) (k : ℕ) :
    finrank ℂ (LinearMap.ker ((a.restrict h - c • 1) ^ k)) =
      finrank ℂ U - (shiftPow a c k * toMatrix (subspaceCoord U)).rank := by
  have hv : ∀ v : U, (((a.restrict h - c • 1) ^ k) v : ι → ℂ) = ((a - c • 1) ^ k) v := by
    induction k with
    | zero => simp
    | succ k ih => intro v; simp [pow_succ', ih v]
  have hr : (LinearMap.range ((a.restrict h - c • 1) ^ k)).map U.subtype =
      U.map ((a - c • 1) ^ k) := by
    rw [← LinearMap.range_comp, show U.subtype ∘ₗ (a.restrict h - c • 1) ^ k =
      ((a - c • 1) ^ k) ∘ₗ U.subtype from LinearMap.ext hv, LinearMap.range_comp,
      Submodule.range_subtype]
  have hrank : (shiftPow a c k * toMatrix (subspaceCoord U)).rank =
      finrank ℂ (LinearMap.range ((a.restrict h - c • 1) ^ k)) := by
    rw [Matrix.rank, ← Matrix.toLin'_apply', Matrix.toLin'_mul, LinearMap.range_comp,
      range_toMatrix_subspaceCoord, shiftPow, Matrix.toLin'_toMatrix', ← hr,
      (Submodule.equivMapOfInjective _ U.injective_subtype _).finrank_eq]
  have := LinearMap.finrank_range_add_finrank_ker ((a.restrict h - c • 1) ^ k)
  lia

/-- Above, the rank of a power is that of its product with the complementary projector. -/
theorem finrank_ker_mapQ_pow {a : End ℂ (ι → ℂ)} {U : Submodule ℂ (ι → ℂ)}
    (h : U ≤ U.comap a) (c : ℂ) (k : ℕ) :
    finrank ℂ (LinearMap.ker ((U.mapQ U a h - c • 1) ^ k)) =
      (Fintype.card ι - finrank ℂ U) -
        ((1 - toMatrix (subspaceCoord U)) * shiftPow a c k).rank := by
  have hv : ∀ v, ((U.mapQ U a h - c • 1) ^ k) (U.mkQ v) = U.mkQ (((a - c • 1) ^ k) v) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih v]
      simp
  set q := (1 - toMatrix (subspaceCoord U)).mulVecLin
  set T := (a - c • 1) ^ k
  have hr : LinearMap.range ((U.mapQ U a h - c • 1) ^ k) = (LinearMap.range T).map U.mkQ := by
    rw [← LinearMap.range_comp, show U.mkQ ∘ₗ T = ((U.mapQ U a h - c • 1) ^ k) ∘ₗ U.mkQ from
      LinearMap.ext fun v => (hv v).symm, LinearMap.range_comp_of_range_eq_top _ U.range_mkQ]
  have hrank : ((1 - toMatrix (subspaceCoord U)) * shiftPow a c k).rank =
      finrank ℂ (LinearMap.range ((U.mapQ U a h - c • 1) ^ k)) := by
    rw [hr, Matrix.rank, Matrix.mulVecLin_mul, LinearMap.range_comp, shiftPow,
      ← Matrix.toLin'_apply' (LinearMap.toMatrix' T), Matrix.toLin'_toMatrix']
    have e1 := LinearMap.finrank_range_add_finrank_ker (q.domRestrict (LinearMap.range T))
    have e2 := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict (LinearMap.range T))
    rw [LinearMap.range_domRestrict] at e1 e2
    rw [LinearMap.ker_domRestrict,
      show LinearMap.ker q = U from ker_one_sub_toMatrix_subspaceCoord U] at e1
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ] at e2
    show finrank ℂ ((LinearMap.range T).map q) = finrank ℂ ((LinearMap.range T).map U.mkQ)
    lia
  have := LinearMap.finrank_range_add_finrank_ker ((U.mapQ U a h - c • 1) ^ k)
  have := U.finrank_quotient_add_finrank
  have : finrank ℂ (ι → ℂ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℂ
  lia

/-- The eigenvalues of an operator. -/
def eigenvalueSet (a : End ℂ (ι → ℂ)) : Finset ℂ :=
  a.charpoly.roots.toFinset

/-- Away from the eigenvalues the shifted operator is invertible. -/
theorem isUnit_shiftPow {a : End ℂ (ι → ℂ)} {c : ℂ} (hc : c ∉ eigenvalueSet a) (k : ℕ) :
    IsUnit (shiftPow a c k).det := by
  have hu : IsUnit (a - c • 1) := by
    by_contra hn
    refine hc (Multiset.mem_toFinset.2 ((Polynomial.mem_roots a.charpoly_monic.ne_zero).2
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly a c).1 ?_)))
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff]
    intro h
    apply hn
    rw [← IsUnit.neg_iff, neg_sub, ← Algebra.algebraMap_eq_smul_one]
    exact h
  rw [← Matrix.isUnit_iff_isUnit_det]
  exact (hu.pow k).map LinearMap.toMatrixAlgEquiv'.toMonoidHom

/-- **The types from the ranks.** The products over the blocks below and above a stable subspace
are read from the ranks of the products with the projectors. -/
theorem blockProd_eq_prod_blockCount {A : Type*} [CommMonoid A] (g : ℕ → A)
    {a : End ℂ (ι → ℂ)} {U : Submodule ℂ (ι → ℂ)} (h : U ≤ U.comap a) :
    blockProd g (a.restrict h) =
        ∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 (finrank ℂ U),
          g k ^ blockCount (finrank ℂ U)
            (fun j => (shiftPow a c j * toMatrix (subspaceCoord U)).rank) k ∧
      blockProd g (U.mapQ U a h) =
        ∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 (Fintype.card ι - finrank ℂ U),
          g k ^ blockCount (Fintype.card ι - finrank ℂ U)
            (fun j => ((1 - toMatrix (subspaceCoord U)) * shiftPow a c j).rank) k := by
  have hq : finrank ℂ ((ι → ℂ) ⧸ U) = Fintype.card ι - finrank ℂ U := by
    have := U.finrank_quotient_add_finrank
    have : finrank ℂ (ι → ℂ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℂ
    lia
  have hpos : ∀ k, k ∈ Finset.Icc 1 k → k - 1 + 1 = k := fun k hk => by
    rw [Finset.mem_Icc] at hk
    lia
  constructor
  · have key : ∀ c k, blocksAtLeast (a.restrict h) c k - blocksAtLeast (a.restrict h) c (k + 1) =
        blockCount (finrank ℂ U)
          (fun j => (shiftPow a c j * toMatrix (subspaceCoord U)).rank) k := fun c k => by
      simp only [blocksAtLeast, blockCount, finrank_ker_restrict_pow, add_tsub_cancel_right]
    simp only [blockProd, key]
    refine finprod_eq_finsetProd_of_mulSupport_subset _ fun c hc => ?_
    by_contra hn
    refine hc (Finset.prod_eq_one fun k _ => ?_)
    simp [blockCount, Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_shiftPow hn _)]
  · have key : ∀ c k, blocksAtLeast (U.mapQ U a h) c k - blocksAtLeast (U.mapQ U a h) c (k + 1) =
        blockCount (Fintype.card ι - finrank ℂ U)
          (fun j => ((1 - toMatrix (subspaceCoord U)) * shiftPow a c j).rank) k := fun c k => by
      simp only [blocksAtLeast, blockCount, finrank_ker_mapQ_pow, add_tsub_cancel_right]
    simp only [blockProd, key, hq]
    refine finprod_eq_finsetProd_of_mulSupport_subset _ fun c hc => ?_
    by_contra hn
    refine hc (Finset.prod_eq_one fun k _ => ?_)
    simp [blockCount, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_shiftPow hn _)]

/-- A stable subspace killed by a covector, in the ranks of its projector. -/
theorem stable_and_le_ker_iff (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ))
    (U : Submodule ℂ (ι → ℂ)) :
    (((1 - toMatrix (subspaceCoord U)) *
        (LinearMap.toMatrix' a * toMatrix (subspaceCoord U))).rank = 0 ∧
      ((Matrix.of fun (_ : ι) j => η (Pi.single j 1)) * toMatrix (subspaceCoord U)).rank = 0) ↔
      U ≤ U.comap a ∧ U ≤ LinearMap.ker η := by
  have h0 : ∀ M : Matrix ι ι ℂ, M.rank = 0 ↔ LinearMap.range M.mulVecLin = ⊥ := fun M =>
    Submodule.finrank_eq_zero
  have ha : ∀ v, LinearMap.toMatrix' a *ᵥ v = a v := fun v => LinearMap.toMatrix'_mulVec _ _
  have hη : ∀ v : ι → ℂ, ((Matrix.of fun (_ : ι) j => η (Pi.single j 1)) *ᵥ v) = fun _ => η v := by
    intro v
    funext i
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  simp only [h0, ← Matrix.toLin'_apply', Matrix.toLin'_mul, LinearMap.range_comp,
    range_toMatrix_subspaceCoord]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have := LinearMap.le_ker_iff_map.2 h1 ⟨v, hv, rfl⟩
      rw [ker_one_sub_toMatrix_subspaceCoord, Matrix.toLin'_apply, ha] at this
      exact this
    · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
      · simp [Subsingleton.elim v 0]
      have := congrFun ((LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 h2 hv))) i
      simpa [hη] using this
  · rintro ⟨h1, h2⟩
    constructor <;> rw [← LinearMap.le_ker_iff_map]
    · rintro _ ⟨v, hv, rfl⟩
      rw [ker_one_sub_toMatrix_subspaceCoord, Matrix.toLin'_apply, ha]
      exact h1 hv
    · intro v hv
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, hη, LinearMap.mem_ker.1 (h2 hv)]
      rfl

/-- The condition on the types of a subspace, read on ranks that agree with those of the
products up to one above the dimension. -/
theorem types_iff_ranks (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ))
    (P : ℕ → MvPolynomial ℕ ℤ → MvPolynomial ℕ ℤ → Prop) (U : Submodule ℂ (ι → ℂ))
    (rb ra : ℂ → ℕ → ℕ)
    (hb : ∀ c ∈ eigenvalueSet a, ∀ j ≤ Fintype.card ι + 1,
      rb c j = (shiftPow a c j * toMatrix (subspaceCoord U)).rank)
    (hab : ∀ c ∈ eigenvalueSet a, ∀ j ≤ Fintype.card ι + 1,
      ra c j = ((1 - toMatrix (subspaceCoord U)) * shiftPow a c j).rank) :
    (((1 - toMatrix (subspaceCoord U)) *
          (LinearMap.toMatrix' a * toMatrix (subspaceCoord U))).rank = 0 ∧
        ((Matrix.of fun (_ : ι) k => η (Pi.single k 1)) * toMatrix (subspaceCoord U)).rank = 0 ∧
        P (finrank ℂ U)
          (∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 (finrank ℂ U),
            complete ℤ k ^ blockCount (finrank ℂ U) (rb c) k)
          (∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 (Fintype.card ι - finrank ℂ U),
            complete ℤ k ^ blockCount (Fintype.card ι - finrank ℂ U) (ra c) k)) ↔
      U ≤ LinearMap.ker η ∧ ∃ h : U ≤ U.comap a,
        P (finrank ℂ U) (blockProd (fun k => complete ℤ k) (a.restrict h))
          (blockProd (fun k => complete ℤ k) (U.mapQ U a h)) := by
  have hn : finrank ℂ U ≤ Fintype.card ι := (Submodule.finrank_le U).trans_eq (by simp)
  have hB : ∀ (d : ℕ) (r r' : ℕ → ℕ), d ≤ Fintype.card ι →
      (∀ j ≤ Fintype.card ι + 1, r j = r' j) → ∀ k ∈ Finset.Icc 1 d,
      blockCount d r k = blockCount d r' k := by
    intro d r r' hd hr k hk
    rw [Finset.mem_Icc] at hk
    rw [blockCount, blockCount, hr k (by lia), hr (k - 1) (by lia), hr (k + 1) (by lia)]
  have e : ∀ (d : ℕ) (r r' : ℂ → ℕ → ℕ), d ≤ Fintype.card ι →
      (∀ c ∈ eigenvalueSet a, ∀ j ≤ Fintype.card ι + 1, r c j = r' c j) →
      ∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 d, complete ℤ k ^ blockCount d (r c) k =
        ∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 d, complete ℤ k ^ blockCount d (r' c) k :=
    fun d r r' hd hr => Finset.prod_congr rfl fun c hc => Finset.prod_congr rfl fun k hk => by
      rw [hB _ _ _ hd (hr c hc) k hk]
  rw [e _ _ _ hn hb, e _ _ _ (Nat.sub_le _ _) hab]
  constructor
  · rintro ⟨h1, h2, hP⟩
    obtain ⟨hs, hk⟩ := (stable_and_le_ker_iff a η U).1 ⟨h1, h2⟩
    obtain ⟨e1, e2⟩ := blockProd_eq_prod_blockCount (fun k => complete ℤ k) hs
    exact ⟨hk, hs, by rw [e1, e2]; exact hP⟩
  · rintro ⟨hk, hs, hP⟩
    obtain ⟨e1, e2⟩ := blockProd_eq_prod_blockCount (fun k => complete ℤ k) hs
    obtain ⟨h1, h2⟩ := (stable_and_le_ker_iff a η U).2 ⟨hs, hk⟩
    exact ⟨h1, h2, by rw [e1, e2] at hP; exact hP⟩

/-- **Conditions on the types are constructible.** -/
theorem isConstructible_setOf_types (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ))
    (P : ℕ → MvPolynomial ℕ ℤ → MvPolynomial ℕ ℤ → Prop) :
    IsConstructible (subspaceCoord '' {U | U ≤ LinearMap.ker η ∧ ∃ h : U ≤ U.comap a,
      P (finrank ℂ U) (blockProd (fun k => complete ℤ k) (a.restrict h))
        (blockProd (fun k => complete ℤ k) (U.mapQ U a h))}) := by
  classical
  set n := Fintype.card ι
  -- the matrices whose ranks decide
  let J := Fin 3 ⊕ (eigenvalueSet a × Fin (n + 2)) × Bool
  let M : J → (ι × ι × Bool → ℝ) → Matrix ι ι ℂ := fun j z => match j with
    | .inl 0 => toMatrix z
    | .inl 1 => (1 - toMatrix z) * (LinearMap.toMatrix' a * toMatrix z)
    | .inl 2 => (Matrix.of fun (_ : ι) k => η (Pi.single k 1)) * toMatrix z
    | .inr (ck, true) => shiftPow a ck.1 ck.2 * toMatrix z
    | .inr (ck, false) => (1 - toMatrix z) * shiftPow a ck.1 ck.2
  have hM : ∀ j i k, IsRationalOn (fun z => M j z i k) (range subspaceCoord) := by
    have hp : ∀ i k, IsRationalOn (fun z => toMatrix z i k)
        (range (subspaceCoord : Submodule ℂ (ι → ℂ) → _)) := fun i k =>
      isRationalOn_toMatrix id _ i k
    have hq : ∀ i k, IsRationalOn (fun z : ι × ι × Bool → ℝ => (1 - toMatrix z) i k)
        (range subspaceCoord) := fun i k => (IsRationalOn.const _ _).sub (hp i k)
    have hc : ∀ (N : Matrix ι ι ℂ) i k, IsRationalOn (fun _ : ι × ι × Bool → ℝ => N i k)
        (range subspaceCoord) := fun N i k => IsRationalOn.const _ _
    rintro (j | ⟨ck, b⟩)
    · fin_cases j
      · exact hp
      · exact IsRationalOn.matrix_mul hq (IsRationalOn.matrix_mul (hc _) hp)
      · exact IsRationalOn.matrix_mul (hc _) hp
    · cases b
      · exact IsRationalOn.matrix_mul hq (hc _)
      · exact IsRationalOn.matrix_mul (hc _) hp
  let r' : (J → ℕ) → Bool → ℂ → ℕ → ℕ := fun r b c j =>
    if h : c ∈ eigenvalueSet a ∧ j < n + 2 then r (.inr ((⟨c, h.1⟩, ⟨j, h.2⟩), b)) else 0
  let Q : (J → ℕ) → Prop := fun r =>
    r (.inl 1) = 0 ∧ r (.inl 2) = 0 ∧ P (r (.inl 0))
      (∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 (r (.inl 0)),
        complete ℤ k ^ blockCount (r (.inl 0)) (r' r true c) k)
      (∏ c ∈ eigenvalueSet a, ∏ k ∈ Finset.Icc 1 (n - r (.inl 0)),
        complete ℤ k ^ blockCount (n - r (.inl 0)) (r' r false c) k)
  have key : ∀ U, Q (fun j => (M j (subspaceCoord U)).rank) ↔
      U ≤ LinearMap.ker η ∧ ∃ h : U ≤ U.comap a,
        P (finrank ℂ U) (blockProd (fun k => complete ℤ k) (a.restrict h))
          (blockProd (fun k => complete ℤ k) (U.mapQ U a h)) := by
    intro U
    have hd : (M (.inl 0) (subspaceCoord U)).rank = finrank ℂ U := by
      show Module.finrank ℂ _ = _
      rw [← Matrix.toLin'_apply', range_toMatrix_subspaceCoord]
    refine Iff.trans ?_ (types_iff_ranks a η P U
      (r' (fun j => (M j (subspaceCoord U)).rank) true)
      (r' (fun j => (M j (subspaceCoord U)).rank) false)
      (fun c hc j hj => ?_) fun c hc j hj => ?_)
    · simp only [Q, hd]
      exact Iff.rfl
    · simp only [r']
      rw [dif_pos ⟨hc, by lia⟩]
    · simp only [r']
      rw [dif_pos ⟨hc, by lia⟩]
  convert isConstructible_setOf_ranks isAlgebraic_range_subspaceCoord.isConstructible M hM Q using 1
  ext z
  constructor
  · rintro ⟨U, hU, rfl⟩
    exact ⟨mem_range_self U, (key U).2 hU⟩
  · rintro ⟨⟨U, rfl⟩, hQ⟩
    exact ⟨U, (key U).1 hQ, rfl⟩

/-- The stable subspaces of given types form a constructible set. -/
theorem isConstructible_typeCutSet (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ))
    (x y : MvPolynomial ℕ ℤ) : IsConstructible (subspaceCoord '' typeCutSet a η x y) :=
  isConstructible_setOf_types a η fun _ x' y' => x' = x ∧ y' = y

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- A change of coordinates carries the subspaces of given types onto those of the new pair. -/
theorem image_typeCutSet_conj (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ) (a : End ℂ (ι → ℂ))
    (η : Dual ℂ (ι → ℂ)) (x y : MvPolynomial ℕ ℤ) :
    (fun U => U.map e.toLinearMap) '' typeCutSet a η x y =
      typeCutSet (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) x y := by
  set a' := e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap with ha'
  set η' := η ∘ₗ e.symm.toLinearMap with hη'
  have hiff : ∀ U : Submodule ℂ (ι → ℂ),
      U.map e.toLinearMap ∈ typeCutSet a' η' x y ↔ U ∈ typeCutSet a η x y := by
    intro U
    have hker : U.map e.toLinearMap ≤ LinearMap.ker η' ↔ U ≤ LinearMap.ker η := by
      rw [Submodule.map_le_iff_le_comap]
      exact ⟨fun h v hv => by simpa [hη'] using h hv, fun h v hv => by simpa [hη'] using h hv⟩
    have hst : U.map e.toLinearMap ≤ (U.map e.toLinearMap).comap a' ↔ U ≤ U.comap a := by
      rw [Submodule.map_le_iff_le_comap]
      exact ⟨fun h v hv => by simpa [ha'] using h hv, fun h v hv => by simpa [ha'] using h hv⟩
    constructor
    · rintro ⟨hk, hs, hx, hy⟩
      refine ⟨hker.1 hk, hst.1 hs, ?_, ?_⟩
      · rw [← hx, blockProd_of_linearEquiv _ (e.submoduleMap U)
          (a := a.restrict (hst.1 hs)) fun v => Subtype.ext (by simp [ha'])]
      · rw [← hy, blockProd_of_linearEquiv _ (Submodule.Quotient.equiv U _ e rfl)
          (a := U.mapQ U a (hst.1 hs)) fun v => by
            induction v using Submodule.Quotient.induction_on; simp [ha']]
    · rintro ⟨hk, hs, hx, hy⟩
      refine ⟨hker.2 hk, hst.2 hs, ?_, ?_⟩
      · rw [← hx, blockProd_of_linearEquiv _ (e.submoduleMap U)
          (a := a.restrict hs) fun v => Subtype.ext (by simp [ha'])]
      · rw [← hy, blockProd_of_linearEquiv _ (Submodule.Quotient.equiv U _ e rfl)
          (a := U.mapQ U a hs) fun v => by
            induction v using Submodule.Quotient.induction_on; simp [ha']]
  ext W
  have hW : (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
    simp [← Submodule.map_comp]
  refine ⟨fun ⟨U, hU, h⟩ => h ▸ (hiff U).2 hU, fun h => ⟨_, (hiff _).1 ?_, hW⟩⟩
  rwa [hW]

/-- A change of coordinates keeps the Euler characteristics of the type strata. -/
theorem subspaceChi_typeCutSet_conj (e : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ) (a : End ℂ (ι → ℂ))
    (η : Dual ℂ (ι → ℂ)) (x y : MvPolynomial ℕ ℤ) :
    subspaceChi (typeCutSet (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap)
      (η ∘ₗ e.symm.toLinearMap) x y) = subspaceChi (typeCutSet a η x y) := by
  rw [← image_typeCutSet_conj, subspaceChi_image_linearEquiv e (isConstructible_typeCutSet a η x y)]

open scoped Classical in
/-- The products of `h_1, …, h_n` with exponents up to `n * n`. -/
def typeSet (n : ℕ) : Finset (MvPolynomial ℕ ℤ) :=
  (Finset.univ : Finset (Fin n → Fin (n * n + 1))).image fun e =>
    ∏ k : Fin n, complete ℤ ((k : ℕ) + 1 : ℕ) ^ (e k : ℕ)

/-- A product of blocks of sizes up to `n` is one of the types. -/
theorem prod_mem_typeSet {n d : ℕ} (hd : d ≤ n) (S : Finset ℂ) (f : ℂ → ℕ → ℕ)
    (hf : ∀ k, ∑ c ∈ S, f c k ≤ n * n) :
    ∏ c ∈ S, ∏ k ∈ Finset.Icc 1 d, complete ℤ k ^ f c k ∈ typeSet n := by
  classical
  refine Finset.mem_image.2 ⟨fun k => if (k : ℕ) < d then ⟨∑ c ∈ S, f c (k + 1),
    Nat.lt_succ_of_le (hf _)⟩ else 0, Finset.mem_univ _, ?_⟩
  rw [Finset.prod_comm]
  simp only [Finset.prod_pow_eq_pow_sum]
  refine (Finset.prod_congr rfl fun k _ => ?_).trans
    ((Fin.prod_univ_eq_prod_range (fun k => (complete ℤ ((k + 1 : ℕ) : ℤ) : MvPolynomial ℕ ℤ) ^
      if k < d then ∑ c ∈ S, f c (k + 1) else 0) n).trans ?_)
  · split_ifs <;> simp
  rw [← Finset.prod_subset (Finset.range_mono hd) fun k _ hk => by
      rw [if_neg (by simpa using hk), pow_zero],
    Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    Finset.prod_Ico_eq_prod_range _ 1 (d + 1), show d + 1 - 1 = d by lia, ← Finset.range_eq_Ico]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [if_pos (Finset.mem_range.1 hk), add_comm 1 k]

omit [DecidableEq ι] in
/-- An operator has at most as many eigenvalues as the dimension. -/
theorem card_eigenvalueSet_le (a : End ℂ (ι → ℂ)) : (eigenvalueSet a).card ≤ Fintype.card ι :=
  ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)).trans_eq
    (a.charpoly_natDegree.trans (Module.finrank_fintype_fun_eq_card ℂ))

/-- The types below and above a stable subspace belong to a finite set. -/
theorem types_mem_typeSet {a : End ℂ (ι → ℂ)} {U : Submodule ℂ (ι → ℂ)} (h : U ≤ U.comap a) :
    blockProd (fun k => complete ℤ k) (a.restrict h) ∈ typeSet (Fintype.card ι) ∧
      blockProd (fun k => complete ℤ k) (U.mapQ U a h) ∈ typeSet (Fintype.card ι) := by
  obtain ⟨e1, e2⟩ := blockProd_eq_prod_blockCount (fun k => complete ℤ k) h
  have hn : finrank ℂ U ≤ Fintype.card ι := (Submodule.finrank_le U).trans_eq (by simp)
  have hsum : ∀ d ≤ Fintype.card ι, ∀ r : ℂ → ℕ → ℕ, ∀ k,
      ∑ c ∈ eigenvalueSet a, blockCount d (r c) k ≤ Fintype.card ι * Fintype.card ι :=
    fun d hd r k => ((Finset.sum_le_card_nsmul _ _ (Fintype.card ι) fun c _ => by
      simp only [blockCount]; lia).trans_eq (smul_eq_mul _ _)).trans
        (Nat.mul_le_mul_right _ (card_eigenvalueSet_le a))
  rw [e1, e2]
  exact ⟨prod_mem_typeSet hn _ _ fun k => hsum _ hn _ k,
    prod_mem_typeSet (Nat.sub_le _ _) _ _ fun k => hsum _ (Nat.sub_le _ _) _ k⟩

/-- The substitution of the elementary functions for the complete ones. -/
def elementaryHom : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => elementary (i + 1)

/-- The elementary product over the blocks is the image of the complete one. -/
theorem blockProd_elementary {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : End ℂ V) :
    blockProd elementary a = elementaryHom (blockProd (fun k => complete ℤ k) a) := by
  rw [blockProd, blockProd, map_finprod _ (mulSupport_blockProd_finite _ a _)]
  refine finprod_congr fun c => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [map_pow, complete, if_neg (by simp), if_neg (by simp; lia), elementaryHom,
    MvPolynomial.eval₂Hom_X', Int.toNat_natCast, Nat.sub_add_cancel hk.1]

/-- **`omega` as a finite sum over the dimensions and the types.** -/
theorem omega_eq_sum_typeCuts (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    omega a η =
      ∑ q ∈ Finset.range (Fintype.card ι + 1) ×ˢ
          (typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι)),
        subspaceChi (typeCutSet a η q.2.1 q.2.2 ∩ {U | finrank ℂ U = q.1}) •
          ((-1) ^ q.1 * elementaryHom q.2.1 * q.2.2) := by
  classical
  set e := (Module.finBasis ℂ (ι → ℂ)).equivFun
  set a' := e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap with ha'
  set η' := η ∘ₗ e.symm.toLinearMap with hη'
  set T := Finset.range (Fintype.card ι + 1) ×ˢ
    (typeSet (Fintype.card ι) ×ˢ typeSet (Fintype.card ι))
  set k₀ := T.equivFin.symm with hk₀
  let P : Fin T.card → Set (Submodule ℂ (Fin (finrank ℂ (ι → ℂ)) → ℂ)) := fun k =>
    typeCutSet a' η' (k₀ k).1.2.1 (k₀ k).1.2.2 ∩ {U | finrank ℂ U = (k₀ k).1.1}
  have hset : ∀ q : ℕ × MvPolynomial ℕ ℤ × MvPolynomial ℕ ℤ,
      typeCutSet a' η' q.2.1 q.2.2 ∩ {U | finrank ℂ U = q.1} =
        (fun U => U.map e.toLinearMap) '' (typeCutSet a η q.2.1 q.2.2 ∩
          {U | finrank ℂ U = q.1}) := by
    intro q
    rw [← image_typeCutSet_conj e a η]
    ext W
    constructor
    · rintro ⟨⟨U, hU, rfl⟩, hd⟩
      exact ⟨U, ⟨hU, by rwa [mem_ofPred_eq, e.finrank_map_eq] at hd⟩, rfl⟩
    · rintro ⟨U, ⟨hU, hd⟩, rfl⟩
      exact ⟨⟨U, hU, rfl⟩, by rwa [mem_ofPred_eq, e.finrank_map_eq]⟩
  have hcons : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (b : End ℂ (ν → ℂ))
      (θ : Dual ℂ (ν → ℂ)) x y d,
      IsConstructible (subspaceCoord '' (typeCutSet b θ x y ∩ {U | finrank ℂ U = d})) := by
    intro ν _ _ b θ x y d
    convert isConstructible_setOf_types b θ fun d' x' y' => x' = x ∧ y' = y ∧ d' = d using 2
    ext U
    exact ⟨fun ⟨⟨h1, h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
      fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2, h3, h4⟩, h5⟩⟩
  have hd : Pairwise fun k k' => Disjoint (P k) (P k') := by
    intro k k' hne
    refine disjoint_left.2 fun U ⟨⟨_, _, hx, hy⟩, hd⟩ ⟨⟨_, _, hx', hy'⟩, hd'⟩ => hne ?_
    exact k₀.injective (Subtype.ext (Prod.ext (hd.symm.trans hd')
      (Prod.ext (hx.symm.trans hx') (hy.symm.trans hy'))))
  have hS : {U | U ≤ U.comap a' ∧ U ≤ LinearMap.ker η'} = ⋃ k, P k := by
    ext W
    refine ⟨fun ⟨hs, hk⟩ => ?_, fun h => ?_⟩
    · have hW : (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
        simp [← Submodule.map_comp]
      set U := W.map e.symm.toLinearMap
      have hWin : W ∈ typeCutSet a' η' _ _ := ⟨hk, hs, rfl, rfl⟩
      rw [← image_typeCutSet_conj e a η] at hWin
      obtain ⟨U', ⟨hk', hs', hx, hy⟩, hUW⟩ := hWin
      have hq : (finrank ℂ U', blockProd (fun k => complete ℤ k) (a.restrict hs'),
          blockProd (fun k => complete ℤ k) (U'.mapQ U' a hs')) ∈ T := by
        simp only [T, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le ((Submodule.finrank_le U').trans_eq (by simp)),
          types_mem_typeSet hs'⟩
      refine mem_iUnion.2 ⟨T.equivFin ⟨_, hq⟩, ?_⟩
      simp only [P, hk₀, Equiv.symm_apply_apply]
      rw [hset (finrank ℂ U', blockProd (fun k => complete ℤ k) (a.restrict hs'),
        blockProd (fun k => complete ℤ k) (U'.mapQ U' a hs'))]
      exact ⟨U', ⟨⟨hk', hs', rfl, rfl⟩, rfl⟩, hUW⟩
    · obtain ⟨k, ⟨hk, hs, -, -⟩, -⟩ := mem_iUnion.1 h
      exact ⟨hs, hk⟩
  have hv : ∀ k, ∀ W ∈ P k, omegaTerm a' W =
      (-1) ^ (k₀ k).1.1 * elementaryHom (k₀ k).1.2.1 * (k₀ k).1.2.2 := by
    rintro k W ⟨⟨-, hs, hx, hy⟩, hd⟩
    rw [omegaTerm, dif_pos hs, blockProd_elementary, hx, hy, hd]
  show subspaceSum {U | U ≤ U.comap a' ∧ U ≤ LinearMap.ker η'} (omegaTerm a') = _
  rw [subspaceSum_eq_sum P _ (fun k => hcons a' η' _ _ _) hd hS hv, ← Finset.sum_coe_sort T]
  refine Fintype.sum_equiv k₀ _ _ fun k => ?_
  simp only [P, hset]
  rw [subspaceChi_image_linearEquiv e (hcons a η _ _ _)]

end SkeinStructure.PlaneCurve

end
