import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Criterion
import Canon.Lemmas.MainEquivalence.Chart.TorusFrame
import Canon.Lemmas.MainEquivalence.Regular.RationalCoordinates
import Canon.MainEquivalence.TypeA
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup

/-!
# The matrix of the gluing of bundles for the Borel subgroup

A bundle for the Borel subgroup of a special linear group is glued by an upper triangular matrix
over the overlap of two charts. If its classes at the simple roots are not zero, then no entry next
to the diagonal is a trivial cocycle.

## Main definitions and results

* `HopfAlgebra.RootDecomposition.isReduced`: twice a root is not a root.
* `MainEquivalence.standardRep`: the standard representation of a special linear group.
* `MainEquivalence.exists_matrix_of_gluing`: the matrix of the gluing.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement Matrix
open SpecialLinearFunctions (entry)
open Multiplicative (ofAdd)

/-- The root datum of a group in characteristic zero is reduced: the root vectors of a root and of
its half would not commute. -/
theorem HopfAlgebra.RootDecomposition.isReduced {k : Type u} [Field k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {R : RootDatum ι X Y} (F : RootDecomposition φ R) : R.IsReduced where
  eq_or_eq_neg i j h := by
    have h2 (i j) : R.root i ≠ (2 : ℤ) • R.root j := fun h ↦
      F.lie_rootVec_ne_zero ((two_zsmul _).symm.trans h.symm) (lie_self _)
    have hn (i j) : -R.root i ≠ (2 : ℤ) • R.root j := by
      simpa using h2 (R.reflectionPerm i i) j
    have hi := R.pairing_smul_root_eq_of_not_linearIndependent h
    have hj := R.pairing_smul_root_eq_of_not_linearIndependent
      (mt LinearIndependent.pair_symm_iff.1 h)
    have h4 : R.pairing i j * R.pairing j i = 4 :=
      R.coxeterWeight_eq_four_iff_not_linearIndependent.2 h
    have h5 := Int.natAbs_dvd_natAbs.2 (Dvd.intro_left _ h4)
    have h6 : (R.pairing j i).natAbs ≤ 4 := Nat.le_of_dvd (by norm_num) h5
    generalize R.pairing j i = a at *
    generalize R.pairing i j = b at *
    have h7 : a = 2 ∨ a = -2 := by
      have ha : a ≠ 1 := fun h ↦ h2 i j (by simpa [h] using hi)
      have ha' : a ≠ -1 := fun h ↦ hn i j (by simpa [h] using hi)
      have hb : b ≠ 1 := fun h ↦ h2 j i (by simpa [h] using hj)
      have hb' : b ≠ -1 := fun h ↦ hn j i (by simpa [h] using hj)
      have : -4 ≤ a := by omega
      have : a ≤ 4 := by omega
      interval_cases a <;> omega
    have := R.isAddTorsionFree_weight
    obtain rfl | rfl := h7
    · exact .inl (smul_right_injective X two_ne_zero hi)
    · exact .inr (smul_right_injective X (two_ne_zero (α := ℤ))
        (by simpa [neg_eq_iff_eq_neg] using hi))

namespace MainEquivalence

section Standard

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] {T : H →ₐc[k] AddMonoidAlgebra k Λ} {m : ℕ}

/-- **The standard representation** of a special linear group with a torus of diagonal matrices. -/
def standardRep (e : SpecialLinearFunctions k m ≃ₐc[k] H) {χ : Fin m → Λ}
    (he : ∀ i j, T (e (entry k m i j)) =
      diagonal (fun i ↦ AddMonoidAlgebra.single (χ i) (1 : k)) i j) : WeightRep T m where
  c i j := e (entry k m i j)
  χ := χ
  isComatrix := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h := CoalgHomClass.map_comp_comul_apply e (entry k m i j)
      rw [← h, show Coalgebra.comul (R := k) (entry k m i j) = _ from
        SpecialLinearFunctions.comulAlg_entry k m i j, map_sum]
      rfl
    · rw [CoalgHomClass.counit_comp_apply, ← one_apply]
      exact SpecialLinearFunctions.counitAlg_entry k m i j
  adjoin_eq_top := by
    have h : MvPolynomial.aeval (fun p : Fin m × Fin m ↦ e (entry k m p.1 p.2)) =
        (e : SpecialLinearFunctions k m →ₐ[k] H).comp (SpecialLinearFunctions.mk k m) :=
      MvPolynomial.algHom_ext fun p ↦ MvPolynomial.aeval_X _ p
    refine top_le_iff.1 (le_trans ?_ (Algebra.adjoin_mono Set.subset_union_left))
    rw [Algebra.adjoin_range_eq_range_aeval, h, top_le_iff, AlgHom.range_eq_top]
    exact e.surjective.comp (Ideal.Quotient.mkₐ_surjective k _)
  torus_c i j := by
    rw [he, diagonal_apply]

end Standard

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {m : ℕ} {α : Fin m → Λ} (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H)
  {χ : Fin (m + 1) → Λ} (he : ∀ i j, P.torus (e (entry k (m + 1) i j)) =
    diagonal (fun i ↦ AddMonoidAlgebra.single (χ i) (1 : k)) i j)
  (hα : IsTypeA P α) (hχ : ∀ i : Fin m, χ i.castSucc - χ i.succ = α i)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (w : TorusFrame F)

include he hα hχ

/-- **The matrix of the gluing** of a bundle for the Borel subgroup of a special linear group: if
its classes at the simple roots are not zero, no entry next to the diagonal is a trivial cocycle. -/
theorem exists_matrix_of_gluing {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
    (U : RootDecomposition P.torus D.P) (hD : D.torus = P.torus) (c : w.RootCocycles D)
    {ξ : Fin c.number → k} (hξ : ∀ i, ∃ l, D.P.root (c.index l) = α i ∧ ξ l ≠ 0) :
    ∃ n : Matrix (Fin (m + 1)) (Fin (m + 1)) w.curve.A,
      (∀ i j, j ≤ i → n i j = (1 : Matrix _ _ w.curve.A) i j) ∧
      (∀ (i : Fin m) (a : w.curve.A₀) (b : w.curve.A₁),
        w.curve.i₀ a + w.point (ofAdd (α i)) * w.curve.i₁ b ≠ n i.castSucc i.succ) ∧
      ∀ i j, ((List.ofFn fun l ↦ D.x (c.index l) (ξ l • c.value l)).prod *
        D.tor w.point).toAlgHom (e (entry k (m + 1) i j)) =
          (n * diagonal fun i ↦ w.point (ofAdd (χ i))) i j := by
  classical
  have := Fintype.ofFinite ι
  have : Algebra.FiniteType k H :=
    .of_surjective (e : SpecialLinearFunctions k (m + 1) →ₐ[k] H) e.surjective
  have := U.isReduced
  obtain ⟨b, hb, hR⟩ := U.exists_hasBasedRootDatum
  have hpos (l) : b.IsPos (c.index l) := by
    obtain ⟨i, hi, h⟩ := U.positiveRoots_eq hb ▸ c.root_mem l
    exact D.P.root.injective h ▸ hi
  have hlev (i) : D.level b (α i) = 2 := by
    obtain ⟨j, hj, h⟩ : α i ∈ D.P.root '' b.support := by
      rw [hR.image_support, ← hα.range_eq]
      exact Set.mem_range_self i
    rw [← h, D.level_root, b.height_one_of_mem_support hj, mul_one]
  let V : WeightRep D.torus (m + 1) := standardRep e (hD ▸ he)
  have hV (i : Fin (m + 1)) : V.level b i = V.level b 0 - 2 * i := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := hlev i
      rw [← hχ, map_sub] at h
      change D.level b (χ i.succ) = _
      change D.level b (χ i.castSucc) = _ at ih
      rw [Fin.val_succ, Nat.cast_succ]
      rw [Fin.val_castSucc] at ih
      linarith
  let y (l) := D.x (c.index l) (ξ l • c.value l)
  have hy (L : List (Fin c.number)) : V.mat (L.map y).prod - 1 ∈ raising _ (V.level b) 2 :=
    V.mat_sub_one_mem b <| list_prod_mem <| List.forall_mem_map.2 fun l _ ↦
      Subgroup.subset_closure ⟨_, hpos l, _, rfl⟩
  have hsum (L : List (Fin c.number)) : V.mat (L.map y).prod - 1 -
      (L.map fun l ↦ V.mat (y l) - 1).sum ∈ raising _ (V.level b) (2 + 2) := by
    induction L with
    | nil => simp [V.mat_one]
    | cons l L ih =>
      have h := mul_mem_raising (V.mat_x_sub_one_mem b (hpos l) (ξ l • c.value l)) (hy L)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, V.mat_mul]
      convert add_mem h ih using 1
      noncomm_ring
  -- the entries next to the diagonal
  have hroot (i : Fin m) (p : ι) (r : w.curve.A) : V.mat (D.x p r) i.castSucc i.succ =
      if D.P.root p = α i then algebraMap k _ (V.rootMat p i.castSucc i.succ) * r else 0 := by
    split_ifs with h
    · exact V.mat_x_apply_of_sub_eq b r ((hχ i).trans h.symm)
    · by_contra h0
      obtain ⟨q, -, h1⟩ := V.exists_sub_eq_smul_root (p := p) (c := r) (r := i.castSucc)
        (s := i.succ) (by rwa [Matrix.sub_apply, one_apply_ne i.castSucc_lt_succ.ne, sub_zero])
      replace h1 : α i = q • D.P.root p := (hχ i).symm.trans h1
      have h2 := hlev i
      rw [h1, map_nsmul, D.level_root, nsmul_eq_mul, mul_left_comm, mul_eq_left₀ two_ne_zero] at h2
      obtain rfl : q = 1 := by
        have := Int.eq_one_or_neg_one_of_mul_eq_one h2
        omega
      exact h (by rw [h1, one_nsmul])
  have hne (i : Fin m) {p : ι} (h : D.P.root p = α i) : V.rootMat p i.castSucc i.succ ≠ 0 := by
    obtain ⟨r, s, h0⟩ : ∃ r s, V.rootMat p r s ≠ 0 := by
      by_contra! h0
      exact V.rootMat_ne_zero p (Matrix.ext h0)
    have h1 := V.level_sub_of_rootMat_ne_zero b h0
    rw [← D.level_root, h, hlev, hV, hV s] at h1
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show r ≠ Fin.last m by
      rintro rfl
      have := s.is_le
      rw [Fin.val_last] at h1
      omega)
    obtain rfl : s = j.succ := Fin.ext (by rw [Fin.val_castSucc] at h1; rw [Fin.val_succ]; omega)
    have h2 : α j = α i := (hχ j).symm.trans ((V.sub_eq_root_of_rootMat_ne_zero h0).trans h)
    exact hα.injective h2 ▸ h0
  refine ⟨V.mat (List.ofFn y).prod, fun i j hij ↦ ?_, fun i a b' h ↦ ?_, fun i j ↦ ?_⟩
  · rw [List.ofFn_eq_map]
    by_contra h
    have := hy (List.finRange _) i j (by rwa [Matrix.sub_apply, sub_ne_zero])
    rw [hV, hV j] at this
    have : (j : ℕ) ≤ i := hij
    omega
  · obtain ⟨l₀, h₀, hξ₀⟩ := hξ i
    let d (l) := if c.index l = c.index l₀ then ξ l else 0
    let u := V.rootMat (c.index l₀) i.castSucc i.succ
    have h1 : V.mat (List.ofFn y).prod i.castSucc i.succ = u • ∑ l, d l • c.value l := by
      have h2 : (V.mat (List.ofFn y).prod - 1 - ∑ l, (V.mat (y l) - 1)) i.castSucc i.succ = 0 := by
        by_contra h2
        rw [← List.sum_ofFn, List.ofFn_eq_map, List.ofFn_eq_map] at h2
        have := hsum (List.finRange _) _ _ h2
        rw [hV, hV i.succ, Fin.val_castSucc, Fin.val_succ] at this
        omega
      rw [Matrix.sub_apply, sub_eq_zero, Matrix.sub_apply, Matrix.sum_apply] at h2
      simp only [Matrix.sub_apply, one_apply_ne i.castSucc_lt_succ.ne, sub_zero] at h2
      rw [h2, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hroot, ← h₀, D.P.root.injective.eq_iff]
      by_cases hl : c.index l = c.index l₀
      · simp [d, u, hl, Algebra.smul_def]
      · simp [d, hl]
    have h2 : ∑ l, d l • c.value l ∈ w.coboundaries (D.P.root (c.index l₀)) := by
      refine (Submodule.smul_mem_iff _ (hne i h₀)).1 (h1 ▸ h ▸ ?_)
      rw [h₀]
      exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨b', rfl⟩
    have h3 := c.eq_zero_of_mem_coboundaries _ d (fun l hl ↦ if_neg hl) h2
    exact hξ₀ (by simpa [d] using congrFun h3 l₀)
  · change V.mat (_ * _ : Points k H w.curve.A) i j = _
    rw [V.mat_mul, V.mat_tor]
    rfl

end MainEquivalence
