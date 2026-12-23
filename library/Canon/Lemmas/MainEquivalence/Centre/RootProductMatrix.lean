import Canon.Lemmas.MainEquivalence.Centre.GluingMatrix
import Canon.Lemmas.MainEquivalence.Groups.PointMatrix

/-!
# Matrices of products of root elements

In a special linear group, a product of elements of the subgroups of the positive roots is a
unipotent matrix. Its entries next to the diagonal are the sums of the parameters of the simple
roots, up to constants.

## Main results

* `MainEquivalence.exists_pointMatrix_rootProduct`
-/

noncomputable section

universe u

open HopfAlgebra Matrix
open SpecialLinearFunctions (entry pointMatrix)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {m : ℕ} {α : Fin m → Λ} (e : SpecialLinearFunctions k (m + 1) ≃ₐc[k] H)
  {χ : Fin (m + 1) → Λ} (he : ∀ i j, P.torus (e (entry k (m + 1) i j)) =
    diagonal (fun i ↦ AddMonoidAlgebra.single (χ i) (1 : k)) i j)
  (hα : IsTypeA P α) (hχ : ∀ i : Fin m, χ i.castSucc - χ i.succ = α i)

include he hα hχ

/-- **The matrix of a product of root elements** of positive roots of a special linear group. -/
theorem exists_pointMatrix_rootProduct {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
    (U : RootDecomposition P.torus D.P) (hD : D.torus = P.torus) {n : ℕ} {p : Fin n → ι}
    (hp : ∀ l, D.P.root (p l) ∈ P.positiveRoots) :
    ∃ u : Fin m → k, (∀ i, u i ≠ 0) ∧
      ∀ {A : Type u} [CommRing A] [Algebra k A] [DecidableEq Λ] (z : Fin n → A),
        (∀ i j, j ≤ i → pointMatrix e (List.ofFn fun l ↦ D.x (p l) (z l)).prod i j =
          (1 : Matrix _ _ A) i j) ∧
        ∀ i : Fin m, pointMatrix e (List.ofFn fun l ↦ D.x (p l) (z l)).prod i.castSucc i.succ =
          u i • ∑ l with D.P.root (p l) = α i, z l := by
  classical
  have := Fintype.ofFinite ι
  have : Algebra.FiniteType k H :=
    .of_surjective (e : SpecialLinearFunctions k (m + 1) →ₐ[k] H) e.surjective
  have := U.isReduced
  obtain ⟨b, hb, hR⟩ := U.exists_hasBasedRootDatum
  have hpos (l) : b.IsPos (p l) := by
    obtain ⟨i, hi, h⟩ := U.positiveRoots_eq hb ▸ hp l
    exact D.P.root.injective h ▸ hi
  have hsup (i) : ∃ j ∈ b.support, D.P.root j = α i := by
    have h : α i ∈ D.P.root '' b.support := by
      rw [hR.image_support, ← hα.range_eq]
      exact Set.mem_range_self i
    exact h
  choose q hq hqα using hsup
  have hlev (i) : D.level b (α i) = 2 := by
    rw [← hqα, D.level_root, b.height_one_of_mem_support (hq i), mul_one]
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
  have hne (i : Fin m) : V.rootMat (q i) i.castSucc i.succ ≠ 0 := by
    obtain ⟨r, s, h0⟩ : ∃ r s, V.rootMat (q i) r s ≠ 0 := by
      by_contra! h0
      exact V.rootMat_ne_zero (q i) (Matrix.ext h0)
    have h1 := V.level_sub_of_rootMat_ne_zero b h0
    rw [← D.level_root, hqα, hlev, hV, hV s] at h1
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (show r ≠ Fin.last m by
      rintro rfl
      have := s.is_le
      rw [Fin.val_last] at h1
      omega)
    obtain rfl : s = j.succ := Fin.ext (by rw [Fin.val_castSucc] at h1; rw [Fin.val_succ]; omega)
    have h2 : α j = α i := (hχ j).symm.trans ((V.sub_eq_root_of_rootMat_ne_zero h0).trans (hqα i))
    exact hα.injective h2 ▸ h0
  refine ⟨fun i ↦ V.rootMat (q i) i.castSucc i.succ, hne, fun {A} _ _ _ z ↦ ?_⟩
  let y (l) := D.x (p l) (z l)
  have hy (L : List (Fin n)) : V.mat (L.map y).prod - 1 ∈ raising _ (V.level b) 2 :=
    V.mat_sub_one_mem b <| list_prod_mem <| List.forall_mem_map.2 fun l _ ↦
      Subgroup.subset_closure ⟨_, hpos l, _, rfl⟩
  have hsum (L : List (Fin n)) : V.mat (L.map y).prod - 1 -
      (L.map fun l ↦ V.mat (y l) - 1).sum ∈ raising _ (V.level b) (2 + 2) := by
    induction L with
    | nil => simp [V.mat_one]
    | cons l L ih =>
      have h := mul_mem_raising (V.mat_x_sub_one_mem b (hpos l) (z l)) (hy L)
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, V.mat_mul]
      convert add_mem h ih using 1
      noncomm_ring
  -- the entries next to the diagonal
  have hroot (i : Fin m) (p : ι) (r : A) : V.mat (D.x p r) i.castSucc i.succ =
      if D.P.root p = α i then V.rootMat (q i) i.castSucc i.succ • r else 0 := by
    split_ifs with h
    · obtain rfl : p = q i := D.P.root.injective (h.trans (hqα i).symm)
      rw [Algebra.smul_def]
      exact V.mat_x_apply_of_sub_eq b r ((hχ i).trans h.symm)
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
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · change V.mat (List.ofFn y).prod i j = _
    rw [List.ofFn_eq_map]
    by_contra h
    have := hy (List.finRange _) i j (by rwa [Matrix.sub_apply, sub_ne_zero])
    rw [hV, hV j] at this
    have : (j : ℕ) ≤ i := hij
    omega
  · have h2 : (V.mat (List.ofFn y).prod - 1 - ∑ l, (V.mat (y l) - 1)) i.castSucc i.succ = 0 := by
      by_contra h2
      rw [← List.sum_ofFn, List.ofFn_eq_map, List.ofFn_eq_map] at h2
      have := hsum (List.finRange _) _ _ h2
      rw [hV, hV i.succ, Fin.val_castSucc, Fin.val_succ] at this
      omega
    rw [Matrix.sub_apply, sub_eq_zero, Matrix.sub_apply, Matrix.sum_apply] at h2
    simp only [Matrix.sub_apply, one_apply_ne i.castSucc_lt_succ.ne, sub_zero] at h2
    refine Eq.trans h2 ?_
    rw [Finset.smul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ ↦ hroot i _ _

end MainEquivalence

end
