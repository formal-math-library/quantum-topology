/-
Finite-dimensional simple modules over the triangular relations.
-/
import Canon.Lemmas.YangianWord.DrinfeldPolynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Canon.Lemmas.LinearAlgebra.MaximalWeightVector

/-!
# Finite-dimensional simple modules over the triangular relations

A finite-dimensional space with operators satisfying the triangular relations has a vector killed
by all raising operators that is an eigenvector of all Cartan operators.  If the space is simple it
is then the simple quotient of the free lowering module, and that vector is unique up to a scalar.

## Main declarations

* `YangianWord.exists_highest_vector`: the vector.
* `YangianWord.exists_equiv_irreducible`: the comparison with the quotient.
* `YangianWord.sum_perm_foldr_lie`: the Serre sum over permutations of `Fin n`.
-/

noncomputable section

namespace YangianWord

/-- The sum over permutations of iterated brackets is the sum over orders of the whole index set. -/
theorem sum_perm_foldr_lie {A : Type*} [AddCommMonoid A] [Bracket A A]
    (hlie : ∀ (a : A) {κ : Type} (s : Finset κ) (f : κ → A), ⁅a, ∑ k ∈ s, f k⁆ = ∑ k ∈ s, ⁅a, f k⁆)
    (h : A) : ∀ (n : ℕ) (g : Fin n → A),
      ∑ π : Equiv.Perm (Fin n), (List.ofFn fun k => g (π k)).foldr (fun a b => ⁅a, b⁆) h
        = serreSum g h n Finset.univ := by
  intro n
  induction n with
  | zero => intro g; simp
  | succ n ih =>
    intro g
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, serreSum_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    set e : Fin n ↪ Fin (n + 1) := (Fin.succEmb n).trans (Equiv.swap 0 p).toEmbedding
    have hmap : (Finset.univ : Finset (Fin n)).map e = Finset.univ.erase p := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by simp)
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
      refine Finset.mem_erase.2 ⟨fun h => Fin.succ_ne_zero k ?_, Finset.mem_univ _⟩
      apply (Equiv.swap 0 p).injective
      simpa [e] using h
    rw [← hmap, serreSum_map, ← ih (g ∘ e), hlie]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp [List.ofFn_succ, e]

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {B : ι → ι → K} {e f h : ι → ℕ → Module.End K V} {δ : ι → ℕ → K} {z : ι → K}

/-- **A finite-dimensional space has a highest vector.** -/
theorem exists_highest_vector [IsAlgClosed K] [FiniteDimensional K V] [Nontrivial V]
    (hT : IsTriangular B e f h) (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1) :
    ∃ (δ : ι → ℕ → K) (v : V), v ≠ 0 ∧ (∀ i r, e i r v = 0) ∧ ∀ i r, h i r v = δ i r • v := by
  set κ : Module.End K V := ∑ i, z i • h i 0
  obtain ⟨c, hc, hc1⟩ : ∃ c, κ.HasEigenvalue c ∧ ¬ κ.HasEigenvalue (c + 1) := by
    by_contra hne
    push Not at hne
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue κ
    have hall : ∀ n : ℕ, κ.HasEigenvalue (c + n) := fun n => by
      induction n with
      | zero => simpa using hc
      | succ n ih => simpa [add_assoc] using hne _ ih
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => c + n) fun m n hmn => ?_)
      ((Module.End.finite_hasEigenvalue κ).subset ?_)
    · simpa using hmn
    · rintro _ ⟨n, rfl⟩; exact hall n
  obtain ⟨v, hv, hv0, hH⟩ := LinearMap.exists_mem_ne_zero_forall_apply_eq_smul
    (fun a : ι × ℕ => h a.1 a.2) (κ.eigenspace c) (Module.End.hasEigenvalue_iff.1 hc)
    (fun a b v _ => LinearMap.congr_fun (hT.cartan_comm a.1 a.2 b.1 b.2).eq v)
    fun a v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      rw [← map_smul, ← hv]
      simp only [κ, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      exact LinearMap.congr_fun (hT.cartan_comm i 0 a.1 a.2).eq v
  choose δ hδ using fun i r => hH (i, r)
  refine ⟨δ, v, hv0, fun j r => by_contra fun hne => hc1 ?_, hδ⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := e j r v)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩
  rw [Module.End.mem_eigenspace_iff] at hv
  have h1 : κ * e j r = e j r * κ + e j r := by
    simp only [κ, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      hT.cartan_zero_mul_raise, smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul,
      hz, one_smul]
  have h2 := LinearMap.congr_fun h1 v
  simp only [Module.End.mul_apply, LinearMap.add_apply, hv, map_smul] at h2
  rw [h2, add_smul, one_smul]

/-- **A simple space is the simple quotient.** -/
theorem exists_equiv_irreducible (hT : IsTriangular B e f h)
    (hz : ∀ j, ∑ i, z i * (2 * B i j) = 1) {v : V} (hv0 : v ≠ 0) (he : ∀ i r, e i r v = 0)
    (hv : ∀ i r, h i r v = δ i r • v)
    (hsimple : ∀ P : Submodule K V, P ≠ ⊥ → (∀ i r, ∀ x ∈ P, e i r x ∈ P) →
      (∀ i r, ∀ x ∈ P, f i r x ∈ P) → (∀ i r, ∀ x ∈ P, h i r x ∈ P) → P = ⊤) :
    ∃ Φ : Irreducible B δ ≃ₗ[K] V, Φ (highest B δ) = v ∧
      (∀ i r x, Φ (qraise B δ i r x) = e i r (Φ x)) ∧
      (∀ i r x, Φ (qlower B δ i r x) = f i r (Φ x)) ∧
      ∀ i r x, Φ (qcartan B δ i r x) = h i r (Φ x) := by
  obtain ⟨hker, hsurj⟩ := ker_lift hz hT hv0 he hv hsimple
  set ψ : Irreducible B δ →ₗ[K] V := (radical B δ).liftQ (lift f v) hker.ge
  have hψ : ∀ y, ψ (mk B δ y) = lift f v y := fun y => rfl
  have hbij : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero ψ).2 fun x hx => ?_, fun w => ?_⟩
    · obtain ⟨y, rfl⟩ := mk_surjective B δ x
      exact (mk_eq_zero B δ).2 (hker ▸ LinearMap.mem_ker.2 ((hψ y).symm.trans hx))
    · obtain ⟨y, hy⟩ := hsurj w
      exact ⟨mk B δ y, hy⟩
  refine ⟨LinearEquiv.ofBijective ψ hbij, ?_, ?_, ?_, ?_⟩
  · simp [highest, hψ]
  all_goals
    intro i r x
    obtain ⟨y, rfl⟩ := mk_surjective B δ x
    simp only [LinearEquiv.ofBijective_apply, qraise_mk, qlower_mk, qcartan_mk, hψ]
  · exact lift_raise hT he hv i r y
  · exact lift_lower f v (i, r) y
  · rw [lift_cartan hT hv]; rfl

omit [CharZero K] [Fintype ι] in
/-- Only multiples of the highest vector are killed by all raising operators. -/
theorem eq_smul_highest_of_qraise_eq_zero (x : Irreducible B δ)
    (hx : ∀ i r, qraise B δ i r x = 0) : ∃ c : K, x = c • highest B δ := by
  obtain ⟨y, rfl⟩ := mk_surjective B δ x
  refine ⟨y [], ?_⟩
  rw [highest, ← map_smul, Finsupp.smul_single_one, mk_eq_mk]
  refine mem_radical_of_raise B δ (by simp) fun i r => ?_
  rw [map_sub, raise_single_nil, sub_zero]
  exact (mk_eq_zero B δ).1 (hx i r)

end YangianWord
