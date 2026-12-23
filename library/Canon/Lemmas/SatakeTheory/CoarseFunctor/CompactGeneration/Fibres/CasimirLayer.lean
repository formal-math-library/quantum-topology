import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.CasimirInvariants
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.PairingQuasiIso
import Mathlib.Algebra.Lie.Submodule

/-!
# Adjoining the entries of an invertible matrix

Let a Lie–Rinehart ring `L` contain elements `e i j` which it moves like elementary matrices and
which multiply an invertible matrix `M` from the right.  Let `F` be a flat connection inside `T` on
which the `e i j` act by zero, and `F'` a larger one whose elements are combinations of elements of
`F` with coefficients in the entries of `M` and of its inverse.  The Casimir operator is bijective
on `F' / F`, so forms with values in `F` and in `F'` have the same cohomology.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.Fibres.adjoinEntries`: the combinations of elements of `F`.
* `SatakeTheory.CoarseFunctor.Fibres.isInvariantPairing_matrix`: elementary matrices give an invariant
  pairing.
* `SatakeTheory.CoarseFunctor.Fibres.quasiIso_inclusion_of_casimir`: the inclusion of `F` into `F'` is
  a quasi-isomorphism on forms.
-/

universe u v w

noncomputable section

open CategoryTheory ClassicalLanglands MvPolynomial

namespace SatakeTheory.CoarseFunctor.Fibres

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {T : Type w} [AddCommGroup T] [Module A T] [LieRingModule L T]
  [IsFlatConnection A L T]

instance (F : LieSubmodule A L T) : IsFlatConnection A L F where
  smul_lie a x n := Subtype.ext (IsFlatConnection.smul_lie a x (n : T))
  lie_smul x a n := Subtype.ext (IsFlatConnection.lie_smul x a (n : T))

omit [LieRinehartRing A L] [IsFlatConnection A L T] [Module A L] [LieRingModule L A] in
/-- Inclusions of stable submodules are horizontal. -/
theorem isHorizontal_inclusion {F F' : LieSubmodule A L T} (h : F ≤ F') :
    IsHorizontal (A := A) ℤ L (LieSubmodule.inclusion h : F →ₗ[A] F') where
  map_lie _ _ := rfl
  map_smul r n := map_zsmul _ r n

variable (T) in
/-- The action of an element of a Lie–Rinehart ring that acts trivially on the base, as a linear
map. -/
def lieLinear {y : L} (hy : ∀ a : A, ⁅y, a⁆ = 0) : T →ₗ[A] T where
  toFun t := ⁅y, t⁆
  map_add' := lie_add y
  map_smul' a t := by rw [IsFlatConnection.lie_smul, hy, zero_smul, zero_add, RingHom.id_apply]

omit [LieRingModule L T] [IsFlatConnection A L T] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] in
theorem rat_smul_eq [Algebra ℚ A] {B : Type*} [CommRing B] [Algebra ℚ B] [Module B T] (a : ℚ)
    (t : T) : algebraMap ℚ A a • t = algebraMap ℚ B a • t := by
  have h : Module.compHom T (algebraMap ℚ A) = Module.compHom T (algebraMap ℚ B) :=
    Subsingleton.elim _ _
  exact congrArg (fun m : Module ℚ T => m.smul a t) h

section AdjoinEntries

variable {A : Type u} [CommRing A] {L : Type v} [LieRing L] {T : Type w} [AddCommGroup T]
  [Module A T] [LieRingModule L T] {n : Type*} [Fintype n] [DecidableEq n] {B : Type*} [CommRing B]
  [Algebra ℚ B] [Module B T] [Algebra A B] [IsScalarTower A B T]

/-- **The Leibniz rule** for products of polynomials in the entries of a matrix and its inverse with
elements of a module, under an element that multiplies the matrix from the right with `N`. -/
theorem lie_entryEval_smul {M : (Matrix n n B)ˣ} {x : L} {N : Matrix n n A}
    (hM : ∀ i j (t : T),
      ⁅x, M.1 i j • t⁆ = M.1 i j • ⁅x, t⁆ + ∑ l, N l j • M.1 i l • t) (p : EntryPolynomial n)
    (t : T) : ⁅x, entryEval M p • t⁆ =
      entryEval M p • ⁅x, t⁆ + ∑ i, ∑ j, entryEval M (entryField i j p) • N i j • t := by
  refine (apply_entryEval_smul M (D := AddMonoidHom.mk' (fun t : T => ⁅x, t⁆) (lie_add _))
    (N := N.map (algebraMap A B)) (fun k l t => ?_) p t).trans ?_
  · refine (hM k l t).trans ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
    simp only [Matrix.map_apply, mul_comm (M.1 k _), mul_smul, algebraMap_smul]
    rfl
  · simp only [Finset.sum_smul, Matrix.map_apply, mul_comm (algebraMap A B _), mul_smul,
      algebraMap_smul]
    rfl

/-- The combinations of elements of a stable submodule with coefficients in the entries of an
invertible matrix and of its inverse. -/
def adjoinEntries (F : LieSubmodule A L T) (M : (Matrix n n B)ˣ)
    (hM : ∀ x : L, ∃ N : Matrix n n A, ∀ i j (t : T),
      ⁅x, M.1 i j • t⁆ = M.1 i j • ⁅x, t⁆ + ∑ l, N l j • M.1 i l • t) : LieSubmodule A L T where
  __ := AddSubgroup.closure {s | ∃ (p : EntryPolynomial n), ∃ f ∈ F, s = entryEval M p • f}
  smul_mem' a t ht := by
    change a • t ∈ AddSubgroup.closure _
    induction ht using AddSubgroup.closure_induction with
    | mem s hs =>
      obtain ⟨p, f, hf, rfl⟩ := hs
      exact AddSubgroup.subset_closure ⟨p, a • f, F.smul_mem a hf, smul_comm _ _ _⟩
    | zero => exact (smul_zero (A := T) a).symm ▸ zero_mem _
    | add s s' _ _ hs hs' => exact (smul_add a s s').symm ▸ add_mem hs hs'
    | neg s _ hs => exact (smul_neg a s).symm ▸ neg_mem hs
  lie_mem {x t} ht := by
    change ⁅x, t⁆ ∈ AddSubgroup.closure _
    induction ht using AddSubgroup.closure_induction with
    | mem s hs =>
      obtain ⟨p, f, hf, rfl⟩ := hs
      obtain ⟨N, hN⟩ := hM x
      rw [lie_entryEval_smul hN]
      exact add_mem (AddSubgroup.subset_closure ⟨p, _, F.lie_mem hf, rfl⟩)
        (sum_mem fun i _ => sum_mem fun j _ => AddSubgroup.subset_closure
          ⟨entryField i j p, _, F.smul_mem (N i j) hf, rfl⟩)
    | zero => exact (lie_zero (M := T) x).symm ▸ zero_mem _
    | add s s' _ _ hs hs' => exact (lie_add x s s').symm ▸ add_mem hs hs'
    | neg s _ hs => exact (lie_neg x s).symm ▸ neg_mem hs

variable {F : LieSubmodule A L T} {M : (Matrix n n B)ˣ}
  (hM : ∀ x : L, ∃ N : Matrix n n A, ∀ i j (t : T),
    ⁅x, M.1 i j • t⁆ = M.1 i j • ⁅x, t⁆ + ∑ l, N l j • M.1 i l • t)

theorem le_adjoinEntries : F ≤ adjoinEntries F M hM := fun f hf =>
  AddSubgroup.subset_closure ⟨1, f, hf, by rw [map_one, one_smul]⟩

variable {hM} in
theorem mem_of_mem_adjoinEntries {K : AddSubgroup T} (hF : ∀ f ∈ F, f ∈ K)
    (hK : ∀ p, ∀ t ∈ K, entryEval M p • t ∈ K) {t : T} (ht : t ∈ adjoinEntries F M hM) : t ∈ K :=
  (AddSubgroup.closure_le K).2 (by rintro _ ⟨p, f, hf, rfl⟩; exact hK p f (hF f hf)) ht

/-- Scalars that preserve `F` preserve the combinations. -/
theorem smul_mem_adjoinEntries {b : B} (hb : ∀ f ∈ F, b • f ∈ F) {t : T}
    (ht : t ∈ adjoinEntries F M hM) : b • t ∈ adjoinEntries F M hM := by
  change b • t ∈ AddSubgroup.closure _
  induction ht using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨p, f, hf, rfl⟩ := hs
    exact AddSubgroup.subset_closure ⟨p, b • f, hb f hf, smul_comm _ _ _⟩
  | zero => exact (smul_zero (A := T) b).symm ▸ zero_mem _
  | add s s' _ _ hs hs' => exact (smul_add b s s').symm ▸ add_mem hs hs'
  | neg s _ hs => exact (smul_neg b s).symm ▸ neg_mem hs

/-- The entries of the matrix and of its inverse preserve the combinations. -/
theorem entryEval_smul_mem_adjoinEntries (q : EntryPolynomial n) {t : T}
    (ht : t ∈ adjoinEntries F M hM) : entryEval M q • t ∈ adjoinEntries F M hM := by
  change entryEval M q • t ∈ AddSubgroup.closure _
  induction ht using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨p, f, hf, rfl⟩ := hs
    exact AddSubgroup.subset_closure ⟨q * p, f, hf, by rw [map_mul, mul_smul]⟩
  | zero => exact (smul_zero (A := T) (entryEval M q)).symm ▸ zero_mem _
  | add s s' _ _ hs hs' => exact (smul_add (entryEval M q) s s').symm ▸ add_mem hs hs'
  | neg s _ hs => exact (smul_neg (entryEval M q) s).symm ▸ neg_mem hs

end AdjoinEntries

variable {n : Type*} [Fintype n] {e : n → n → L}

/-- Elements of a Lie–Rinehart ring that it moves like elementary matrices give an invariant
pairing. -/
theorem isInvariantPairing_matrix [DecidableEq n] (hA : ∀ i j (a : A), ⁅e i j, a⁆ = 0)
    (he : ∀ x : L, ∃ X : Matrix n n A, ∀ i j, ⁅x, e i j⁆ = ∑ k, (X k i • e k j - X j k • e i k)) :
    IsInvariantPairing (fun p : n × n => lieLinear T (hA p.1 p.2)) fun p => e p.2 p.1 := fun y => by
  obtain ⟨X, hX⟩ := he y
  refine ⟨fun p q => (if q.2 = p.2 then X q.1 p.1 else 0) - if q.1 = p.1 then X p.2 q.2 else 0,
    fun p m => ?_, fun q => ?_⟩
  · change ⁅y, ⁅e p.1 p.2, m⁆⁆ = ⁅e p.1 p.2, ⁅y, m⁆⁆ + ∑ q : n × n, _ • ⁅e q.1 q.2, m⁆
    rw [leibniz_lie, add_comm, hX]
    simp [sub_smul, Finset.sum_sub_distrib, Fintype.sum_prod_type, ite_smul, sum_lie, sub_lie,
      IsFlatConnection.smul_lie]
  · simp [hX, sub_smul, Finset.sum_sub_distrib, Fintype.sum_prod_type, ite_smul]

variable [DecidableEq n] {B : Type*} [CommRing B] [Algebra ℚ B] [Module B T]

section Submodule

variable (M : (Matrix n n B)ˣ) (hA : ∀ i j (a : A), ⁅e i j, a⁆ = 0)
  (hM : ∀ i j k l (t : T),
    ⁅e i j, M.1 k l • t⁆ = M.1 k l • ⁅e i j, t⁆ + if l = j then M.1 k i • t else 0)
  {F : LieSubmodule A L T} (hF : ∀ t ∈ F, ∀ i j, ⁅e i j, t⁆ = 0)

include hM hF

theorem casimir_entryEval_smul (p : EntryPolynomial n) {t : T} (ht : t ∈ F) :
    casimir (fun i j => lieLinear T (hA i j)) (entryEval M p • t) =
      entryEval M (casimir (fun i j => (entryField i j).toLinearMap) p) • t := by
  have h (i j : n) (p : EntryPolynomial n) :
      lieLinear T (hA i j) (entryEval M p • t) = entryEval M (entryField i j p) • t := by
    refine (apply_entryEval_smul M (D := (lieLinear T (hA i j)).toAddMonoidHom)
      (N := Matrix.single i j 1) (fun k l t => (hM i j k l t).trans ?_) p t).trans ?_
    · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun a _ ha => by
        rw [Matrix.single_apply_of_row_ne ha.symm, mul_zero]) (by simp), Matrix.single_apply]
      congr 1
      simp [eq_comm]
    · change entryEval M p • ⁅e i j, t⁆ + _ = _
      rw [hF t ht, smul_zero, zero_add, Finset.sum_eq_single i (fun a _ ha => by
        simp [Matrix.single_apply_of_row_ne ha.symm]) (by simp), Finset.sum_eq_single j
          (fun a _ ha => by rw [Matrix.single_apply_of_col_ne _ _ ha.symm, zero_mul]) (by simp),
        Matrix.single_apply_same, one_mul]
  simp only [casimir_apply, h, map_sum, Finset.sum_smul]
  rfl

theorem aeval_casimir_entryEval_smul [Algebra ℚ A] (q : Polynomial ℚ) (p : EntryPolynomial n)
    {t : T} (ht : t ∈ F) : Polynomial.aeval (casimir fun i j => lieLinear T (hA i j))
      (q.map (algebraMap ℚ A)) (entryEval M p • t) = entryEval M
        (Polynomial.aeval (casimir fun i j => (entryField i j).toLinearMap) q p) • t := by
  have hC := fun p => casimir_entryEval_smul M hA hM hF p ht
  generalize casimir (fun i j : n => (entryField i j).toLinearMap) = U at hC ⊢
  generalize casimir (fun i j : n => lieLinear T (hA i j)) = V at hC ⊢
  induction q using Polynomial.induction_on generalizing p with
  | C a =>
    rw [Polynomial.map_C, Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, rat_smul_eq (B := B), map_smul, Algebra.smul_def, mul_smul]
  | add q q' h h' => simp only [Polynomial.map_add, map_add, LinearMap.add_apply, h, h', add_smul]
  | monomial m a h =>
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, map_mul (Polynomial.aeval V),
      map_mul (Polynomial.aeval U), Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply,
      Module.End.mul_apply, hC, h]

/-- On each combination of elements of `F` with coefficients in the entries of a matrix and its
inverse, the Casimir operator has an inverse modulo `F` which is a polynomial in it. -/
theorem exists_sub_casimir_mem_submodule [Algebra ℚ A] {t : T} (ht : t ∈ AddSubgroup.closure
      {s | ∃ (p : EntryPolynomial n), ∃ f ∈ F, s = entryEval M p • f}) :
    ∃ q : Polynomial A, t - casimir (fun i j => lieLinear T (hA i j))
      (Polynomial.aeval (casimir fun i j => lieLinear T (hA i j)) q t) ∈ F := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, t ∈ AddSubgroup.closure {s | ∃ p ∈
      restrictTotalDegree ((n × n) ⊕ (n × n)) ℚ N, ∃ f ∈ F, s = entryEval M p • f} := by
    have hmono {N N' : ℕ} (h : N ≤ N') : AddSubgroup.closure {s | ∃ p ∈
        restrictTotalDegree ((n × n) ⊕ (n × n)) ℚ N, ∃ f ∈ F, s = entryEval M p • f} ≤
          AddSubgroup.closure {s | ∃ p ∈
            restrictTotalDegree ((n × n) ⊕ (n × n)) ℚ N', ∃ f ∈ F, s = entryEval M p • f} :=
      AddSubgroup.closure_mono fun s ⟨p, hp, f, hf, hs⟩ =>
        ⟨p, (mem_restrictTotalDegree _ _ _).2 (((mem_restrictTotalDegree _ _ _).1 hp).trans h), f,
          hf, hs⟩
    induction ht using AddSubgroup.closure_induction with
    | mem s hs =>
      obtain ⟨p, f, hf, rfl⟩ := hs
      exact ⟨p.totalDegree, AddSubgroup.subset_closure
        ⟨p, (mem_restrictTotalDegree _ _ _).2 le_rfl, f, hf, rfl⟩⟩
    | zero => exact ⟨0, zero_mem _⟩
    | add s s' _ _ hs hs' =>
      obtain ⟨N, hN⟩ := hs
      obtain ⟨N', hN'⟩ := hs'
      exact ⟨max N N', add_mem (hmono (le_max_left _ _) hN) (hmono (le_max_right _ _) hN')⟩
    | neg s _ hs => exact hs.imp fun _ => neg_mem
  obtain ⟨q, hq⟩ := exists_polynomial_casimir (n := n) N
  clear ht
  refine ⟨q.map (algebraMap ℚ A), ?_⟩
  induction hN using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨p, hp, f, hf, rfl⟩ := hs
    rw [aeval_casimir_entryEval_smul M hA hM hF q p hf, casimir_entryEval_smul M hA hM hF _ hf,
      ← sub_smul, ← map_sub, entryEval_eq_algebraMap (hq p hp), ← rat_smul_eq (A := A)]
    exact F.smul_mem _ hf
  | zero => simp
  | add s s' _ _ hs hs' =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem hs hs'
  | neg s _ hs =>
    rw [map_neg, map_neg, ← neg_sub', neg_mem_iff]
    exact hs

end Submodule

/-- **Adjoining the entries of an invertible matrix** and of its inverse to a stable submodule `F`
does not change the cohomology of forms, if elementary matrices in the Lie–Rinehart ring multiply
the matrix from the right and kill `F`. -/
theorem quasiIso_inclusion_of_casimir [Algebra ℚ A] [Module.Finite A L] [Module.Free A L]
    (M : (Matrix n n B)ˣ) (e : n → n → L) (hA : ∀ i j (a : A), ⁅e i j, a⁆ = 0)
    (he : ∀ x : L, ∃ X : Matrix n n A, ∀ i j, ⁅x, e i j⁆ = ∑ k, (X k i • e k j - X j k • e i k))
    (hM : ∀ i j k l (t : T),
      ⁅e i j, M.1 k l • t⁆ = M.1 k l • ⁅e i j, t⁆ + if l = j then M.1 k i • t else 0)
    {F F' : LieSubmodule A L T} (h : F ≤ F') (hF : ∀ t ∈ F, ∀ i j, ⁅e i j, t⁆ = 0)
    (hF' : ∀ t ∈ F', t ∈ AddSubgroup.closure
      {s | ∃ (p : EntryPolynomial n), ∃ f ∈ F, s = entryEval M p • f}) :
    QuasiIso (formsMap (isHorizontal_inclusion h)) := by
  have hrange (t : F') : t ∈ LinearMap.range (LieSubmodule.inclusion h : F →ₗ[A] F') ↔
      (t : T) ∈ F := ⟨by rintro ⟨f, rfl⟩; exact f.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩
  have hC (t : F') : ((casimir (fun i j => lieLinear F' (hA i j)) t : F') : T) =
      casimir (fun i j => lieLinear T (hA i j)) t := by
    rw [casimir_apply, casimir_apply]
    exact (map_sum F'.toSubmodule.subtype _ _).trans
      (Finset.sum_congr rfl fun i _ => map_sum F'.toSubmodule.subtype _ _)
  have hq (q : Polynomial A) (t : F') : ((Polynomial.aeval
      (casimir fun i j => lieLinear F' (hA i j)) q t : F') : T) =
        Polynomial.aeval (casimir fun i j => lieLinear T (hA i j)) q t := by
    generalize casimir (fun i j => lieLinear F' (hA i j)) = U at hC ⊢
    generalize casimir (fun i j => lieLinear T (hA i j)) = V at hC ⊢
    induction q using Polynomial.induction_on generalizing t with
    | C a =>
      rw [Polynomial.aeval_C, Polynomial.aeval_C]
      rfl
    | add q q' h h' =>
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ← h, ← h']
      rfl
    | monomial m a h =>
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval U), map_mul (Polynomial.aeval V),
        Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply, h, hC]
  refine quasiIso_formsMap_of_pairing (Ω := casimir fun i j => lieLinear F' (hA i j))
    (isHorizontal_inclusion h) (LieSubmodule.inclusion_injective h)
    (isInvariantPairing_matrix hA he) (fun p t => ?_) (fun t => ?_) (fun t ht => ?_) fun t => ?_
  · exact ⟨0, (map_zero _).trans (Subtype.ext (hF t t.2 p.1 p.2).symm)⟩
  · rw [casimir_apply, Fintype.sum_prod_type]
    rfl
  · obtain ⟨q, hq'⟩ := exists_sub_casimir_mem_submodule M hA hM hF (hF' t t.2)
    rw [hrange, hC] at ht
    have h₀ : casimir (fun i j => lieLinear T (hA i j))
        (casimir (fun i j => lieLinear T (hA i j)) t) = 0 := by
      rw [casimir_apply]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        (congrArg _ (hF _ ht j i)).trans (map_zero _)
    generalize casimir (fun i j => lieLinear T (hA i j)) = V at ht h₀ hq'
    have hcomm : V (Polynomial.aeval V q t) = Polynomial.aeval V q (V t) := by
      have h := congrArg (fun P : Polynomial A => Polynomial.aeval V P (t : T))
        (Polynomial.X_mul (p := q))
      simpa only [map_mul, Polynomial.aeval_X, Module.End.mul_apply] using h
    have h₁ : V (Polynomial.aeval V q t) ∈ F := by
      rw [hcomm, ← q.divX_mul_X_add, map_add, map_mul, Polynomial.aeval_X, LinearMap.add_apply,
        Module.End.mul_apply, h₀, map_zero, zero_add, Polynomial.aeval_C]
      exact F.smul_mem _ ht
    rw [hrange, ← sub_add_cancel (t : T) (V (Polynomial.aeval V q t))]
    exact add_mem hq' h₁
  · obtain ⟨q, hq'⟩ := exists_sub_casimir_mem_submodule M hA hM hF (hF' t t.2)
    refine ⟨Polynomial.aeval (casimir fun i j => lieLinear F' (hA i j)) q t, (hrange _).2 ?_⟩
    rw [LieSubmodule.coe_sub, hC, hq]
    exact hq'

end SatakeTheory.CoarseFunctor.Fibres
