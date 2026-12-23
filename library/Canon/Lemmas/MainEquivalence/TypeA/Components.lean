import Canon.Lemmas.MainEquivalence.TypeA.Path
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear

/-!
# Classes without Levi subgroups

A cocharacter of a torus is a combination of simple coroots with rational coefficients when some
multiple of it is a sum of coroots.  If no coefficient is an integer, then every component of the
Dynkin diagram is a path with simple bonds.  So groups with other diagrams have, for each such
class, a proper Levi subgroup from which it comes.
-/

open Function RootPairing.Base

namespace MainEquivalence

variable {ι R M N : Type*} [Finite ι] [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic]
  (b : P.Base)

omit [IsDomain R] in
/-- A set of simple roots that is closed under neighbours has a dominant root. -/
theorem exists_dominant {C : Set b.support}
    (hC : ∀ i ∈ C, ∀ l, b.cartanMatrix i l ≠ 0 → l ∈ C) (hne : C.Nonempty) :
    ∃ t : ι, ∀ i : b.support, 0 ≤ P.pairingIn ℤ t i ∧ (P.pairingIn ℤ t i ≠ 0 → i ∈ C) := by
  set V := Submodule.span R ((fun i : b.support => P.root i) '' C) with hV
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image {t : ι | P.root t ∈ V} b.height (Set.toFinite _)
    (hne.elim fun i hi => ⟨i, Submodule.subset_span ⟨i, hi, rfl⟩⟩)
  have hzero : ∀ i : b.support, i ∉ C → P.pairingIn ℤ t i = 0 := by
    intro i hi
    have hle : V ≤ LinearMap.ker (P.coroot' i) := by
      rw [hV, Submodule.span_le]
      rintro - ⟨l, hl, rfl⟩
      have : b.cartanMatrix l i = 0 := by
        by_contra h
        exact hi (hC l hl i h)
      simpa using b.cartanMatrix_apply_eq_zero_iff_pairing.mp this
    have := hle ht
    rw [LinearMap.mem_ker, P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ] at this
    simpa using this
  refine ⟨t, fun i => ⟨?_, fun h => by_contra fun hi => h (hzero i hi)⟩⟩
  by_contra! hlt
  have hi : i ∈ C := by_contra fun hi => hlt.ne (hzero i hi)
  have hroot : P.root (P.reflectionPerm i t) = P.root t + (-P.pairingIn ℤ t i) • P.root i := by
    rw [P.root_reflectionPerm, P.reflection_apply_root, neg_smul, ← sub_eq_add_neg,
      ← P.algebraMap_pairingIn ℤ, algebraMap_smul]
  have hmem : P.root (P.reflectionPerm i t) ∈ V := by
    rw [hroot]
    exact add_mem ht (V.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨i, hi, rfl⟩) _)
  have := hmax _ hmem
  rw [b.height_add_zsmul hroot, b.height_one_of_mem_support i.2] at this
  simp at this
  omega

variable {b} in
/-- If a combination of simple coroots takes integral values on roots and none of its coefficients
is an integer, then the component of every simple root is of type `A`; the coefficients are the
multiples of the first one modulo integers, and the next multiple is an integer. -/
theorem exists_component_eq_A {x : b.support → ℚ}
    (hx : ∀ i, ∃ z : ℤ, ∑ l, (b.cartanMatrix i l : ℚ) * x l = z) (hx' : ∀ i (z : ℤ), x i ≠ z)
    (i₀ : b.support) :
    ∃ (n : ℕ) (e : Fin (n + 1) → b.support), Injective e ∧ i₀ ∈ Set.range e ∧
      b.cartanMatrix.submatrix e e = CartanMatrix.A (n + 1) ∧
      (∀ s, ∀ l ∉ Set.range e, b.cartanMatrix (e s) l = 0) ∧
      (∀ s, ∃ z : ℤ, x (e s) = (s + 1) * x (e 0) + z) ∧ ∃ z : ℤ, (n + 2) * x (e 0) = z := by
  classical
  have hsymm (i l : b.support) (h : b.cartanMatrix i l = 0) : b.cartanMatrix l i = 0 :=
    b.cartanMatrix_apply_eq_zero_iff_symm.mp h
  -- a dominant root of the component
  set C : Set b.support := {l | Relation.ReflTransGen (fun i l => b.cartanMatrix i l ≠ 0) i₀ l}
  obtain ⟨t, ht⟩ := exists_dominant b (C := C) (fun i hi l hl => Relation.ReflTransGen.tail hi hl)
    ⟨i₀, .refl⟩
  have ht' (i : b.support) : 0 ≤ P.pairingIn ℤ i t := by
    rw [← not_lt, P.pairingIn_lt_zero_iff ℤ, not_lt]
    exact (ht i).1
  -- its coroot is a sum of simple coroots
  have hsum (i : ι) (f : ι → ℕ) : P.root' i (∑ l ∈ b.support, f l • P.coroot l) =
      ((∑ l : b.support, P.pairingIn ℤ i l * f l : ℤ) : R) := by
    rw [map_sum, ← Finset.sum_coe_sort b.support (fun l => P.root' i (f l • P.coroot l))]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_nsmul, P.root'_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ, nsmul_eq_mul, mul_comm]
    rfl
  obtain ⟨n, hn⟩ : ∃ n : ι → ℕ, P.coroot t = ∑ l ∈ b.support, n l • P.coroot l := by
    obtain ⟨f, -, hf | hf⟩ := b.flip.exists_root_eq_sum_nat_or_neg t
    · exact ⟨f, hf⟩
    · have h1 : P.root' t (P.coroot t) = -P.root' t (∑ l ∈ b.support, f l • P.coroot l) := by
        rw [← map_neg]
        exact congrArg (P.root' t) hf
      rw [hsum, P.root'_coroot_eq_pairing, P.pairing_same] at h1
      have h2 : (2 : ℤ) = -∑ l : b.support, P.pairingIn ℤ t l * f l := by exact_mod_cast h1
      have h3 : 0 ≤ ∑ l : b.support, P.pairingIn ℤ t l * f l :=
        Finset.sum_nonneg fun l _ => mul_nonneg (ht l).1 (Int.natCast_nonneg _)
      omega
  have hn₁ (i : ι) : P.pairingIn ℤ i t = ∑ l : b.support, P.pairingIn ℤ i l * n l := by
    have h1 := hsum i n
    rw [← hn, P.root'_coroot_eq_pairing, ← P.algebraMap_pairingIn ℤ, eq_intCast] at h1
    exact_mod_cast h1
  have hx₁ : ∃ z : ℤ, ∑ l : b.support, (P.pairingIn ℤ t l : ℚ) * x l = z := by
    obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int t
    have hf' (l : b.support) :
        P.pairingIn ℤ t l = ∑ i : b.support, f i * b.cartanMatrix i l := by
      have h1 := congrArg (P.coroot' l) hf
      rw [map_sum, ← Finset.sum_coe_sort b.support (fun i => P.coroot' l (f i • P.root i)),
        P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, eq_intCast] at h1
      have h2 : ((P.pairingIn ℤ t l : ℤ) : R) =
          ((∑ i : b.support, f i * b.cartanMatrix i l : ℤ) : R) := by
        rw [h1]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ, zsmul_eq_mul]
        rfl
      exact_mod_cast h2
    choose z hz using hx
    refine ⟨∑ i : b.support, f i * z i, ?_⟩
    push_cast
    simp_rw [hf', ← hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j, hj, hj₁⟩ : ∃ j : b.support, n j = 1 ∧ 0 < P.pairingIn ℤ j t := by
    by_contra! hcon
    have h2 : ∑ l : b.support, P.pairingIn ℤ t l * n l = 2 := by
      rw [← hn₁, P.pairingIn_same]
    have hpos (l : b.support) (hl : 0 < P.pairingIn ℤ t l) : 2 ≤ n l := by
      have h3 : 0 < P.pairingIn ℤ l t := (P.zero_lt_pairingIn_iff' ℤ).mp hl
      have h4 : n l ≠ 1 := fun h => (hcon l h).not_gt h3
      have h5 : n l ≠ 0 := by
        intro h
        have h6 := h3.trans_eq (hn₁ l)
        refine h6.not_ge (Finset.sum_nonpos fun r _ => ?_)
        rcases eq_or_ne l r with rfl | hr
        · simp [h]
        · exact mul_nonpos_of_nonpos_of_nonneg (b.cartanMatrix_le_zero_of_ne l r hr)
            (Int.natCast_nonneg _)
      omega
    obtain ⟨l, -, hl⟩ : ∃ l ∈ Finset.univ, 0 < P.pairingIn ℤ t (l : b.support) * n l :=
      Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℤ))
        (by rw [Finset.sum_const_zero, h2]; simp)
    have hl₁ : 0 < P.pairingIn ℤ t l := pos_of_mul_pos_left hl (Int.natCast_nonneg _)
    have hl₂ := hpos l hl₁
    have hrest := Finset.add_sum_erase Finset.univ (fun l : b.support => P.pairingIn ℤ t l * n l)
      (Finset.mem_univ l)
    have hnonneg (r : b.support) : 0 ≤ P.pairingIn ℤ t r * n r :=
      mul_nonneg (ht r).1 (Int.natCast_nonneg _)
    have hzero : ∀ r, r ≠ l → P.pairingIn ℤ t r = 0 := by
      intro r hr
      by_contra h
      have hr₁ : 0 < P.pairingIn ℤ t r := lt_of_le_of_ne (ht r).1 (Ne.symm h)
      have h7 := Finset.single_le_sum (f := fun l : b.support => P.pairingIn ℤ t l * n l)
        (fun r _ => hnonneg r) (Finset.mem_erase.mpr ⟨hr, Finset.mem_univ r⟩)
      have h8 := hpos r hr₁
      have h9 : (2 : ℤ) ≤ n r := by exact_mod_cast h8
      have h10 : (2 : ℤ) ≤ n l := by exact_mod_cast hl₂
      rw [h2] at hrest
      nlinarith
    have h11 : P.pairingIn ℤ t l = 1 := by
      have h10 : (2 : ℤ) ≤ n l := by exact_mod_cast hl₂
      have h12 := Finset.sum_nonneg (s := Finset.univ.erase l)
        (f := fun l : b.support => P.pairingIn ℤ t l * n l) fun r _ => hnonneg r
      rw [h2] at hrest
      nlinarith
    obtain ⟨z, hz⟩ := hx₁
    rw [Finset.sum_eq_single l (fun r _ hr => by simp [hzero r hr]) (by simp), h11] at hz
    exact hx' l z (by simpa using hz)
  obtain ⟨N, e, rfl, he, hA, hcl, hco, hord⟩ := exists_path (A := b.cartanMatrix)
    (n := fun l => n l) b.cartanMatrix_apply_same (fun i l h => b.cartanMatrix_le_zero_of_ne i l h)
    hsymm (fun i => (ht' i).trans_eq (hn₁ i)) hx hx' hj (hj₁.trans_eq (hn₁ j))
  refine ⟨N, e, he, ?_, hA, hcl, hco, hord⟩
  have hmem : e 0 ∈ C := (ht (e 0)).2 ((P.zero_lt_pairingIn_iff' ℤ).mp hj₁).ne'
  refine Relation.ReflTransGen.head_induction_on (motive := fun i _ => i ∈ Set.range e) hmem
    ⟨0, rfl⟩ fun {i l} hil _ hl => ?_
  obtain ⟨s, rfl⟩ := hl
  by_contra hi
  exact hil (hsymm _ _ (hcl s i hi))

end MainEquivalence
