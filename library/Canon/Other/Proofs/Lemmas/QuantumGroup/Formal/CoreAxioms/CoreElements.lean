import Canon.Other.Proofs.Lemmas.Algebra.Adic.Span
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CorePowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PBWSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series

/-!
# Rescaled generators in the core subalgebra

The core subalgebra of standard data is closed under adic sums, contains `√ℏ H i` and `√ℏ E r` for
the root vectors of the word and, when it is closed under products, the group-like elements `K γ`
and `√ℏ F r`. A series in `ℏ` is an adic sum from submodules that contain its coefficients.

## Main results

* `Canon.FormalQuantumGroup.rootMk_squareParameter_mem`, `rootMk_expSeries_mem`: series.
* `Canon.FormalQuantumGroup.IsStandardData.adicSpan_coreTensorPower_le`: the core is closed.
* `Canon.FormalQuantumGroup.IsStandardData.X_smul_H_mem`, `X_smul_rootVectorE_mem`,
  `rootLeg_K_mem`, `X_smul_rootVectorF_mem`: the elements.
-/

open scoped TensorProduct
open PowerSeries Finset

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {n : ℕ}

section Series

variable {a : I → I → ℤ} {d : I → kˣ}

/-- A submodule seen through the multiplication by a power of the parameter: the elements whose
multiples by `(√ℏ) ^ m` lie in it. -/
def rescaledAt (K : Submodule (PowerSeries k) (RootPower a d n)) (m : ℕ) :
    Submodule (PowerSeries k) (RootPower a d n) :=
  K.comap (LinearMap.lsmul (PowerSeries k) (RootPower a d n) ((X : PowerSeries k) ^ m))

theorem mem_rescaledAt {K : Submodule (PowerSeries k) (RootPower a d n)} {m : ℕ}
    {x : RootPower a d n} : x ∈ rescaledAt K m ↔ (X : PowerSeries k) ^ m • x ∈ K := Iff.rfl

variable {P : ℕ → Submodule (PowerSeries k) (RootPower a d n)}

/-- Sums in powers of `ℏ` whose `m`-th member lands in `K` after multiplication by `(√ℏ) ^ m` are
sums from `K` in powers of `√ℏ`. -/
theorem gradedAdicSpan_sq_le {K : Submodule (PowerSeries k) (RootPower a d n)}
    (hP : ∀ m, P m ≤ rescaledAt K m) :
    gradedAdicSpan ((X : PowerSeries k) ^ 2) P ≤ adicSpan (X : PowerSeries k) K := by
  rintro x ⟨g, hg, hx⟩
  refine mem_gradedAdicSpan_of_hasAdicSum (e := id)
    (fun N ↦ (Set.finite_Iio N).subset fun m hm ↦ hm)
    (g := fun m ↦ (X : PowerSeries k) ^ m • g m)
    (fun m ↦ le_adicSpan (show (X : PowerSeries k) ^ m • g m ∈ K from hP m (hg m))) fun N ↦ ?_
  obtain ⟨s, hs⟩ := hx N
  refine ⟨s, fun s' h' ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs s' h'
  refine ⟨(X : PowerSeries k) ^ N • y, ?_⟩
  simp only [id, smul_smul, ← pow_add, ← two_mul, ← pow_mul] at hy ⊢
  exact hy

/-- A series in `ℏ` whose coefficients lie in submodules is a sum from them in powers of `ℏ`. -/
theorem rootMk_squareParameter_mem {S : PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hS : ∀ m, rootMk a d n (C (coeff m S)) ∈ P m) :
    rootMk a d n (HAdic.squareParameter (k := k) S) ∈
      gradedAdicSpan ((X : PowerSeries k) ^ 2) P := by
  refine ⟨_, hS, hasAdicSum_pow_smul fun N ↦ ?_⟩
  refine ⟨rootMk a d n (HAdic.squareParameter (k := k)
    (PowerSeries.mk fun j ↦ coeff (j + N) S)), ?_⟩
  have e : S = (∑ m ∈ range N, X ^ m * C (coeff m S)) +
      X ^ N * PowerSeries.mk fun j ↦ coeff (j + N) S := by
    ext j
    simp only [map_add, map_sum, coeff_X_pow_mul', coeff_C, coeff_mk]
    by_cases hj : N ≤ j
    · rw [if_pos hj, Nat.sub_add_cancel hj, sum_eq_zero, zero_add]
      intro m hm
      have := mem_range.1 hm
      split_ifs <;> first | rfl | omega
    · rw [if_neg hj, add_zero, sum_eq_single j]
      · simp
      · intro m _ hne
        split_ifs <;> first | rfl | omega
      · exact fun hjm ↦ absurd (mem_range.2 (not_le.1 hj)) hjm
  have step : ∀ (m : ℕ) (v : PowerSeries (⨂[k] _ : Fin n, Free I k)),
      rootMk a d n (HAdic.squareParameter (k := k) (X ^ m * v)) =
        ((X : PowerSeries k) ^ 2) ^ m •
          rootMk a d n (HAdic.squareParameter (k := k) v) := fun m v ↦ by
    rw [← pow_mul, X_pow_smul_rootMk, map_mul (HAdic.squareParameter (k := k)),
      HAdic.squareParameter_X_pow]
  conv_lhs => enter [1]; rw [e]
  simp only [map_add, map_sum, step, HAdic.squareParameter_C]
  abel

/-- `exp (ℏ y)` is a sum from submodules that multiply by adding their indices when `y` lies in
the second one. -/
theorem rootMk_expSeries_mem (h1 : (1 : RootPower a d n) ∈ P 0)
    (hmul : ∀ i j, ∀ p ∈ P i, ∀ q ∈ P j, p * q ∈ P (i + j)) {y : ⨂[k] _ : Fin n, Free I k}
    (hy : rootMk a d n (C y) ∈ P 1) :
    rootMk a d n (HAdic.squareParameter (k := k) (expSeries (k := k) y)) ∈
      gradedAdicSpan ((X : PowerSeries k) ^ 2) P := by
  refine rootMk_squareParameter_mem fun m ↦ ?_
  have h : rootMk a d n (C y) ^ m ∈ P m := by
    induction m with
    | zero => simpa using h1
    | succ m ih => simpa [pow_succ] using hmul m 1 _ ih _ hy
  have := (P m).smul_mem (PowerSeries.C (algebraMap ℚ k (1 / (Nat.factorial m : ℚ)))) h
  convert this using 2
  rw [← map_pow, ← map_pow, Algebra.smul_def, algebraMap_rootPower, ← map_mul]
  congr 1
  simp [expSeries, scalarSeries, Algebra.smul_def]

end Series

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}
  (h : IsStandardData D d w)

/-- The product of a list with a single factor different from `1`, read backwards. -/
theorem prod_reverse_ofFn_mulSingle {B : Type*} [Monoid B] {m : ℕ} (i : Fin m) (b : B) :
    (List.ofFn (Pi.mulSingle i b : Fin m → B)).reverse.prod = b := by
  refine MulOpposite.op_injective ?_
  rw [MulOpposite.op_list_prod, List.map_reverse, List.reverse_reverse, List.map_ofFn]
  rw [show MulOpposite.op ∘ (Pi.mulSingle i b : Fin m → B) =
      Pi.mulSingle i (MulOpposite.op b) from funext fun j ↦ by
    rcases eq_or_ne j i with rfl | hj <;> simp [*], FiniteType.EnvelopingPower.prod_ofFn_mulSingle]

namespace IsStandardData

/-- A power of the core subalgebra contains the sums from it. -/
theorem adicSpan_coreTensorPower_le :
    adicSpan (X : PowerSeries k) (coreTensorPower D d w h n) ≤ coreTensorPower D d w h n := by
  rintro x ⟨g, hg, hx⟩
  exact h.mem_coreTensorPower_of_hasAdicSum (fun N ↦ (Set.finite_Iio N).subset fun m hm ↦
    not_le.1 fun hle ↦ hm ⟨X ^ (m - N), by rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' hle]⟩)
    hg hx

/-- The core subalgebra contains `1`. -/
theorem one_mem_coreSubalgebra : (1 : RootPower D.a d 1) ∈ coreTensorPower D d w h 1 := by
  have := h.coreTensorBasis_mem_coreTensorPower (n := 1) fun _ ↦ 0
  simpa [coreTensorBasis, PBWIndex.degree, pbwMonomial_zero] using this

/-- The core subalgebra contains `√ℏ H i`. -/
theorem X_smul_H_mem (i : I) :
    (X : PowerSeries k) • rootLeg D.a d 0 (H D.a d i) ∈ coreTensorPower D d w h 1 := by
  have hc := cartanMonomial_single (D := D) (d := d) i
  have := h.coreTensorBasis_mem_coreTensorPower fun _ : Fin 1 ↦ (0, Pi.single i 1, 0)
  have e : coreTensorBasis D d w h (fun _ : Fin 1 ↦ (0, Pi.single i 1, 0)) =
      (X : PowerSeries k) • ((d i : k) • rootLeg D.a d 0 (H D.a d i)) := by
    simp [coreTensorBasis, PBWIndex.degree, pbwMonomial_cartan, hc, Finset.sum_pi_single']
  rw [e, ← algebraMap_smul (PowerSeries k) (d i : k), smul_comm] at this
  have := Submodule.smul_mem _ (algebraMap k (PowerSeries k) ((d i)⁻¹ : kˣ)) this
  rwa [smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul] at this

/-- The core subalgebra contains `√ℏ E r` for the root vectors of the word. -/
theorem X_smul_rootVectorE_mem (r : Fin w.length) :
    (X : PowerSeries k) • rootLeg D.a d 0 (rootVectorE D.a d w r) ∈
      coreTensorPower D d w h 1 := by
  have := h.coreTensorBasis_mem_coreTensorPower fun _ : Fin 1 ↦ (0, 0, Pi.single r 1)
  have e : pbwMonomial D d w 0 0 (Pi.single r 1) = rootVectorE D.a d w r := by
    simp only [pbwMonomial, Pi.zero_apply, pow_zero, invFactorial_zero, map_one, one_mul,
      List.ofFn_const, List.reverse_replicate, List.prod_replicate, one_pow, zero_smul,
      sum_const_zero, K_zero_eq_one, cartanMonomial_zero]
    rw [← prod_reverse_ofFn_mulSingle r (rootVectorE D.a d w r)]
    refine congrArg (fun f ↦ (List.ofFn f).reverse.prod) (funext fun j ↦ ?_)
    rcases eq_or_ne j r with rfl | hj <;> simp [*]
  simpa [coreTensorBasis, PBWIndex.degree, e, Finset.sum_pi_single'] using this

/-- The core subalgebra contains the group-like elements `K γ` when closed under products. -/
theorem rootLeg_K_mem (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
      x * y ∈ coreTensorPower D d w h 1) {R : Type*} [CommRing R] [Algebra R k] (γ : I →₀ R) :
    rootLeg D.a d 0 (K D.a d γ) ∈ coreTensorPower D d w h 1 := by
  refine h.adicSpan_coreTensorPower_le
    (gradedAdicSpan_sq_le (P := rescaledAt (coreTensorPower D d w h 1)) (fun _ ↦ le_rfl) ?_)
  rw [K, rootLeg_mk, legSeries, mapAlgHom_expSeries_apply]
  refine rootMk_expSeries_mem (by simpa [mem_rescaledAt] using h.one_mem_coreSubalgebra)
    (fun i j p hp q hq ↦ ?_) ?_
  · rw [mem_rescaledAt, pow_add, ← smul_mul_smul_comm]
    exact hmul _ hp _ hq
  simp only [mem_rescaledAt, pow_one]
  simp only [map_sum, map_smul, smul_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have e : rootMk D.a d 1 (C (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 1 ↦ Free I k) 0 (freeH i))) = rootLeg D.a d 0 (H D.a d i) := by
    rw [H, rootLeg_mk, legSeries_C_apply, HAdic.squareParameter_C]
  rw [← smul_constant, map_smul, e, smul_comm, ← algebraMap_smul (PowerSeries k)]
  exact Submodule.smul_mem _ _ (h.X_smul_H_mem i)

/-- The core subalgebra contains `√ℏ F r` for the root vectors of the word when closed under
products. -/
theorem X_smul_rootVectorF_mem (hmul : ∀ x ∈ coreTensorPower D d w h 1,
      ∀ y ∈ coreTensorPower D d w h 1, x * y ∈ coreTensorPower D d w h 1) (r : Fin w.length) :
    (X : PowerSeries k) • rootLeg D.a d 0 (rootVectorF D.a d w r) ∈
      coreTensorPower D d w h 1 := by
  have := h.coreTensorBasis_mem_coreTensorPower fun _ : Fin 1 ↦ (Pi.single r 1, 0, 0)
  have e : pbwMonomial D d w (Pi.single r 1) 0 0 =
      rootVectorF D.a d w r * K D.a d (D.wordRoot w r) := by
    have hs : ∑ s, (Pi.single r 1 : Fin w.length → ℕ) s • D.wordRoot w s = D.wordRoot w r := by
      rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
      simp
    simp only [pbwMonomial, Pi.zero_apply, pow_zero, invFactorial_zero, map_one, mul_one,
      List.ofFn_const, List.reverse_replicate, List.prod_replicate, one_pow, hs,
      cartanMonomial_zero]
    congr 1
    rw [← prod_reverse_ofFn_mulSingle r (rootVectorF D.a d w r)]
    refine congrArg (fun f ↦ (List.ofFn f).reverse.prod) (funext fun j ↦ ?_)
    rcases eq_or_ne j r with rfl | hj <;> simp [*]
  have hK : K D.a d (D.wordRoot w r) * K D.a d (-D.wordRoot w r) = 1 := by
    rw [K, K, ← map_mul]
    convert map_one (FormalQuantumGroup.mk D.a d)
    convert expSeries_mul_neg (k := k)
      (∑ i, (algebraMap ℤ k ((D.wordRoot w r) i) * half d i) • (freeH i : Free I k)) using 3
    simp [← sum_neg_distrib]
  have h' := hmul _ this _ (h.rootLeg_K_mem hmul (-D.wordRoot w r))
  simp only [coreTensorBasis, PBWIndex.degree, e, Finset.sum_pi_single', Finset.mem_univ, if_true,
    Pi.zero_apply, sum_const_zero, add_zero, Finset.univ_unique, sum_singleton, pow_one,
    List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, smul_mul_assoc,
    ← map_mul, mul_assoc, hK] at h'
  exact h'

end IsStandardData

end Canon.FormalQuantumGroup

end
