/-
D_q(Mat(Q, d))° is finite over central scalars that contain the ℓ-th power matrices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentFactors
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentKernel
import Canon.Lemmas.ShortProofs.QuiverFinite.BlockSpan
import Canon.Lemmas.ShortProofs.QuiverFinite.InverseEntries
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sort

/-!
# Finiteness over the matrices of `ℓ`-th powers

Let `C` be a commutative ring acting centrally on `D_q(Mat(Q, d))°` in which the Frobenius matrices
are the image of matrices with invertible moment factors.  Then the algebra is spanned over `C` by
a family indexed by the exponents below `ℓ` of the generators.

* `ShortProofs.QuiverFinite.adjoin_gen_eq_top`: the generators generate over `C`.
* `ShortProofs.QuiverFinite.exists_span_localized`: the spanning family.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v w

open Matrix SourceTargetQuiver QuantumGroup QuantumGroup.QuiverFrobenius

namespace ShortProofs.QuiverFinite

variable {k : Type w} [Field k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  [LinearOrder Q.I₁] {d : Q.I₀ → ℕ} {ℓ : ℕ}
  {C : Type*} [CommRing C] [Algebra k C] [Algebra C (LocalizedQuantumQuiverAlgebra q Q d)]
  [IsScalarTower k C (LocalizedQuantumQuiverAlgebra q Q d)]

/-- The entries of the matrix of one arrow of the doubled quiver. -/
def genEntries (x : Q.I₁ ⊕ Q.I₁) : Set (LocalizedQuantumQuiverAlgebra q Q d) :=
  Set.range fun u : Fin (d (Q.doubledSource x)) × Fin (d (Q.doubledTarget x)) =>
      LocalizedQuantumQuiverAlgebra.gen q Q d x u.1 u.2

variable {G : Q.MatrixFamily d C}
  (hG : ∀ x i j, algebraMap C (LocalizedQuantumQuiverAlgebra q Q d) (G x i j) =
    frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j)
  (hu : ∀ e, IsUnit (sourceFactor (1 : k) G e) ∧ IsUnit (targetFactor (1 : k) G e))
  (hℓ : Odd ℓ) (h1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)

include hG in
/-- Mapped to the algebra, the source factor over `C` is that of the powers. -/
theorem map_sourceFactor_edge (e : Q.I₁) (he : Q.s e ≠ Q.t e) :
    (sourceFactor (1 : k) G e).map (algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)) =
      1 + ((q : k) - ↑q⁻¹) ^ ℓ •
        (arrowPow (q := q) (d := d) ℓ e * coarrowPow (q := q) (d := d) ℓ e) := by
  have h := map_sourceFactor (IsScalarTower.toAlgHom k C (LocalizedQuantumQuiverAlgebra q Q d))
      (1 : k) G e
  rw [IsScalarTower.coe_toAlgHom'] at h
  rw [h, show (fun x => (G x).map (algebraMap C (LocalizedQuantumQuiverAlgebra q Q d))) =
    frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) from
      funext fun x => Matrix.ext fun i j => hG x i j, sourceFactor, dif_neg he]
  simp only [frobMatrix, dif_neg he, one_smul]
  congr 1
  ext i j
  simp only [arrowPow, coarrowPow, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    Finset.smul_sum, smul_mul_assoc]
  rfl

include hG in
/-- Mapped to the algebra, the target factor over `C` is that of the powers. -/
theorem map_targetFactor_edge (e : Q.I₁) (he : Q.s e ≠ Q.t e) :
    (targetFactor (1 : k) G e).map (algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)) =
      1 + ((q : k) - ↑q⁻¹) ^ ℓ •
        (coarrowPow (q := q) (d := d) ℓ e * arrowPow (q := q) (d := d) ℓ e) := by
  have h := map_targetFactor (IsScalarTower.toAlgHom k C (LocalizedQuantumQuiverAlgebra q Q d))
      (1 : k) G e
  rw [IsScalarTower.coe_toAlgHom'] at h
  rw [h, show (fun x => (G x).map (algebraMap C (LocalizedQuantumQuiverAlgebra q Q d))) =
    frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) from
      funext fun x => Matrix.ext fun i j => hG x i j, targetFactor, dif_neg he]
  simp only [frobMatrix, dif_neg he, one_smul]
  congr 1
  ext i j
  simp only [arrowPow, coarrowPow, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    Finset.smul_sum, mul_smul_comm]
  rfl

omit [Algebra k C] [IsScalarTower k C (LocalizedQuantumQuiverAlgebra q Q d)] in
/-- The power matrix of a loop on the left, in the indices of the reflection algebra. -/
theorem loopHomLeft_coeff (hG : ∀ x i j, algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)
    (G x i j) =
      frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j) (e : Q.I₁) (he : Q.s e = Q.t e)
    (i j : Fin (d (Q.s e))) :
    loopHomLeft q Q d e he (reflectionCoeff q (d (Q.s e)) ℓ i j) =
      algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)
          (G (.inl e) i (Fin.cast (congrArg d he) j)) := by
  rw [hG]
  simp [frobMatrix, dif_pos he]

omit [Algebra k C] [IsScalarTower k C (LocalizedQuantumQuiverAlgebra q Q d)] in
/-- The power matrix of a loop on the right, in the indices of the reflection algebra. -/
theorem loopHomRight_coeff (hG : ∀ x i j, algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)
    (G x i j) =
      frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j) (e : Q.I₁) (he : Q.s e = Q.t e)
    (i j : Fin (d (Q.s e))) :
    loopHomRight q Q d e he (reflectionCoeff q (d (Q.s e)) ℓ i j) =
      algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)
          (G (.inr e) (Fin.cast (congrArg d he) i) j) := by
  rw [hG]
  simp [frobMatrix, dif_pos he]

include hG hu hℓ h1 hq in
/-- The generators generate over `C`: the inverse factors are already there. -/
theorem adjoin_gen_eq_top : Algebra.adjoin C (⋃ x, genEntries x) =
    (⊤ : Subalgebra C (LocalizedQuantumQuiverAlgebra q Q d)) := by
  set B := Algebra.adjoin C (⋃ x, genEntries (q := q) (Q := Q) (d := d) x)
  have hgen : ∀ x i j, LocalizedQuantumQuiverAlgebra.gen q Q d x i j ∈ B := fun x i j =>
    Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨x, (i, j), rfl⟩)
  have hfam := isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  refine Algebra.eq_top_iff.2 fun a => ?_
  induction a using localizedInduction with
  | scalar r =>
    rw [IsScalarTower.algebraMap_apply k C (LocalizedQuantumQuiverAlgebra q Q d)]
    exact B.algebraMap_mem _
  | gen x i j => exact hgen x i j
  | sourceInv e i j =>
    by_cases he : Q.s e = Q.t e
    · have hU := (hu e).1
      rw [sourceFactor, dif_pos he] at hU
      have := inverse_mem_subalgebra B hq hℓ h1 (loopHomLeft q Q d e he)
        (fun a b => by rw [loopHomLeft, reflectionLift_gen]; exact hgen _ _ _) hU
        (fun a b => loopHomLeft_coeff hG e he a b) i j
      rwa [loopHomLeft, reflectionLift_inv] at this
    · have hs := hfam.source_mul e
      have hs' := hfam.mul_source e
      rw [sourceFactor, dif_neg he] at hs hs'
      exact momentFactor_inverse_mem B hq hℓ h1 (hfam.edge e he)
        (hgen (.inl e)) (hgen (.inr e)) hs hs' (hu e).1
        (map_sourceFactor_edge hG e he).symm i j
  | targetInv e i j =>
    by_cases he : Q.s e = Q.t e
    · have hU := isUnit_submatrix_cast (congrArg d he) (hu e).2
      have hU' : (targetFactor (1 : k) G e).submatrix (Fin.cast (congrArg d he))
          (Fin.cast (congrArg d he)) =
          (G (.inr e)).submatrix (Fin.cast (congrArg d he)) id := by
        rw [targetFactor, dif_pos he]
        rfl
      rw [hU'] at hU
      have := inverse_mem_subalgebra B hq hℓ h1 (loopHomRight q Q d e he)
        (fun a b => by rw [loopHomRight, reflectionLift_gen]; exact hgen _ _ _) hU
        (fun a b => loopHomRight_coeff hG e he a b) (Fin.cast (congrArg d he.symm) i)
        (Fin.cast (congrArg d he.symm) j)
      rw [loopHomRight, reflectionLift_inv] at this
      exact this
    · have ht := hfam.target_mul e
      have ht' := hfam.mul_target e
      rw [targetFactor, dif_neg he] at ht ht'
      have hq' : IsPrimitiveRoot ((q⁻¹ : kˣ) : k) ℓ := by
        rw [Units.val_inv_eq_inv_val]
        exact hq.inv
      set X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
          LocalizedQuantumQuiverAlgebra.gen q Q d (.inl e)
      set D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (LocalizedQuantumQuiverAlgebra q Q d) :=
          LocalizedQuantumQuiverAlgebra.gen q Q d (.inr e)
      have hY : 1 + (((q⁻¹ : kˣ) : k) - ((q⁻¹⁻¹ : kˣ) : k)) •
          (-D.submatrix Fin.rev Fin.rev * X.submatrix Fin.rev Fin.rev) =
            (1 + ((q : k) - ((q⁻¹ : kˣ) : k)) • (D * X)).submatrix Fin.rev Fin.rev := by
        ext a b
        simp only [inv_inv, Matrix.neg_mul, smul_neg, ← neg_smul, neg_sub, Matrix.add_apply,
          Matrix.smul_apply, submatrix_apply, Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj]
        congr 2
        exact Equiv.sum_comp Fin.revPerm fun l => D a.rev l * X l b.rev
      have hinv : ∀ {V W : Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e)))
          (LocalizedQuantumQuiverAlgebra q Q d)}, V * W = 1 →
          revMat V * revMat W = 1 := fun {V W} hVW => by rw [← revMat_mul, hVW, revMat_one]
      have hU : IsUnit (revMat (targetFactor (1 : k) G e)) := by
        have := (hu e).2.map (Matrix.reindexAlgEquiv C C (Fin.revPerm (n := d (Q.t e))))
        rwa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Fin.revPerm_symm] at this
      have hpow : 1 + (((q⁻¹ : kˣ) : k) - ((q⁻¹⁻¹ : kˣ) : k)) ^ ℓ •
          ((-D.submatrix Fin.rev Fin.rev).map (· ^ ℓ) *
            (X.submatrix Fin.rev Fin.rev).map (· ^ ℓ)) =
          (revMat (targetFactor (1 : k) G e)).map
              (algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)) := by
        show _ = revMat ((targetFactor (1 : k) G e).map
            (algebraMap C (LocalizedQuantumQuiverAlgebra q Q d)))
        rw [map_targetFactor_edge hG e he]
        ext a b
        simp only [inv_inv, Matrix.add_apply, Matrix.smul_apply, submatrix_apply, Matrix.mul_apply,
          Matrix.one_apply, Fin.rev_inj, Matrix.map_apply, Matrix.neg_apply, hℓ.neg_pow]
        congr 1
        rw [show (↑q⁻¹ : k) - ↑q = -((q : k) - ↑q⁻¹) from (neg_sub _ _).symm, hℓ.neg_pow, neg_smul,
          ← smul_neg, ← Finset.sum_neg_distrib]
        simp only [neg_mul, neg_neg]
        congr 1
        exact Equiv.sum_comp Fin.revPerm fun l => D a.rev l ^ ℓ * X l b.rev ^ ℓ
      have := momentFactor_inverse_mem B hq' hℓ h1 (hfam.edge e he).symm
        (fun a b => neg_mem (hgen (.inr e) _ _)) (fun a b => hgen (.inl e) _ _)
        (F := revMat (genTargetInv q Q d e)) (by rw [hY]; exact hinv ht)
        (by rw [hY]; exact hinv ht') hU hpow (Fin.rev i) (Fin.rev j)
      simpa using this
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb => exact mul_mem ha hb

include hG hℓ h1 hq in
/-- The entries of one arrow of the doubled quiver span through their exponents below `ℓ`. -/
theorem exists_span_genEntries (x : Q.I₁ ⊕ Q.I₁) :
    ∃ s : (Fin (d (Q.doubledSource x)) × Fin (d (Q.doubledTarget x)) → Fin ℓ) →
        (LocalizedQuantumQuiverAlgebra q Q d),
      Subalgebra.toSubmodule (Algebra.adjoin C (genEntries x)) ≤
        Submodule.span C (Set.range s) := by
  have hfam := isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  have hc : ((q : k) - ↑q⁻¹) ^ ℓ ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 fun e =>
    (pow_two_ne_one hℓ h1 hq).1 (by rw [pow_two]; nth_rw 2 [e]; exact q.mul_inv))
  rcases x with e | e
  · by_cases he : Q.s e = Q.t e
    · refine exists_span_reflection C hq hℓ h1 (N := d (Q.s e)) rfl (congrArg d he) _
        (loopHomLeft q Q d e he) ?_ fun i j => ⟨_, loopHomLeft_coeff hG e he i j⟩
      ext i j
      simp [loopHomLeft, loopLeft]
    · refine exists_span_exch C hℓ.pos.ne' (hfam.edge e he).xx fun i a =>
        ⟨algebraMap k C (((q : k) - ↑q⁻¹) ^ ℓ)⁻¹ * G (.inl e) i a, ?_⟩
      rw [map_mul, hG, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      simp only [frobMatrix, dif_neg he, Matrix.of_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · by_cases he : Q.s e = Q.t e
    · refine exists_span_reflection C hq hℓ h1 (N := d (Q.s e)) (congrArg d he) rfl _
        (loopHomRight q Q d e he) ?_ fun i j => ⟨_, loopHomRight_coeff hG e he i j⟩
      ext i j
      simp [loopHomRight, loopRight]
    · refine exists_span_exch C hℓ.pos.ne' (hfam.edge e he).dd fun i a => ⟨G (.inr e) i a, ?_⟩
      rw [hG]
      simp [frobMatrix, dif_neg he]

omit [DecidableEq Q.I₀] in
/-- The order of the arrows of the doubled quiver in which the blocks cross. -/
theorem exists_ordered_doubledArrows [Fintype Q.I₁] :
    ∃ l : List (Q.I₁ ⊕ Q.I₁), l.Nodup ∧ (∀ x, x ∈ l) ∧ l.Pairwise fun x y =>
      Sum.elim id id x < Sum.elim id id y ∨ ∃ e, x = .inl e ∧ y = .inr e := by
  refine ⟨(Finset.univ.sort (· ≤ ·)).flatMap fun e => [.inl e, .inr e], ?_, fun x => ?_, ?_⟩
  · refine List.nodup_flatMap.2 ⟨fun e _ => by simp, ?_⟩
    refine (Finset.sort_nodup _ _).imp fun {a b} hab => ?_
    simp [Function.onFun, List.disjoint_left, hab]
  · simp only [List.mem_flatMap, Finset.mem_sort, Finset.mem_univ, true_and]
    rcases x with e | e <;> exact ⟨e, by simp⟩
  · refine List.pairwise_flatMap.2 ⟨fun e _ => by simp, ?_⟩
    refine (Finset.sortedLT_sort _).pairwise.imp fun {a b} hab => ?_
    simp [hab]

include hG hu hℓ h1 hq in
/-- **`D_q(Mat(Q, d))°` is spanned over `C` by a family indexed by exponents below `ℓ`** of its
generators. -/
theorem exists_span_localized [Fintype Q.I₁] :
    ∃ v : (Q.Entry d → Fin ℓ) → (LocalizedQuantumQuiverAlgebra q Q d), Submodule.span C
        (Set.range v) = ⊤ := by
  choose s hs using exists_span_genEntries hG hℓ h1 hq
  obtain ⟨l, hnd, hall, hl⟩ := exists_ordered_doubledArrows (Q := Q)
  have : ∀ x : Q.I₁ ⊕ Q.I₁,
      Nonempty (Fin (d (Q.doubledSource x)) × Fin (d (Q.doubledTarget x)) → Fin ℓ) := fun _ =>
    ⟨fun _ => ⟨0, hℓ.pos⟩⟩
  have hfam := isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  have hspan := exists_span_list C (fun x => genEntries (q := q) (Q := Q) (d := d) x) s hs l hnd
    (hl.imp fun {x y} hxy => by
      rintro _ ⟨⟨c, f⟩, rfl⟩ _ ⟨⟨a, b⟩, rfl⟩
      rcases hxy with hlt | ⟨e, rfl, rfl⟩
      · exact mem_crossSpan_braid C (hfam.braid x y hlt) c f a b
      by_cases he : Q.s e = Q.t e
      · have h := mem_crossSpan_loop C (hfam.loop e he) (Fin.cast (congrArg d he.symm) c) f a
          (Fin.cast (congrArg d he.symm) b)
        refine mul_le_mul' (Submodule.span_mono (Set.insert_subset_insert ?_))
          (Submodule.span_mono (Set.insert_subset_insert ?_)) h
        · rintro _ ⟨u, rfl⟩
          exact ⟨(u.1, Fin.cast (congrArg d he) u.2), rfl⟩
        · rintro _ ⟨u, rfl⟩
          exact ⟨(Fin.cast (congrArg d he) u.1, u.2), rfl⟩
      · exact mem_crossSpan_edge C (hfam.edge e he) a b c f)
  refine ⟨fun m => (l.map fun x => s x fun u => m ⟨x, u⟩).prod, eq_top_iff.2 fun a _ => ?_⟩
  have ha : a ∈ Algebra.adjoin C (⋃ x ∈ l, genEntries (q := q) (Q := Q) (d := d) x) := by
    rw [show (⋃ x ∈ l, genEntries (q := q) (Q := Q) (d := d) x) = ⋃ x, genEntries x from
      Set.iUnion_congr fun x => by simp [hall x], adjoin_gen_eq_top hG hu hℓ h1 hq]
    exact Algebra.mem_top
  refine Submodule.span_mono ?_ (hspan ha)
  rintro _ ⟨m, rfl⟩
  exact ⟨fun u => m u.1 u.2, rfl⟩

end ShortProofs.QuiverFinite

end
