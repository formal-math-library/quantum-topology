import Canon.Lemmas.AdditionalLemmas.Mellit.Exact
import Canon.Lemmas.Supplements.Mellit.DegreeZero
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The ring over which Mellit's complex is a resolution

Let `S` be a subalgebra of `R = k[x_1, …, x_n]` that contains the sum of the variables. The complex
with terms `Λ^p V ⊗ R ⊗_S R`, in which `e_i` goes to `x_i - x'_i`, is a resolution of `R` if and only
if `S` is `k[x_1 + … + x_n]`. So the cohomology of the bimodule maps from this complex is an `Ext` over
`R ⊗_S R` for this ring alone, and not for the symmetric polynomials.

Over `A = R ⊗ R`, the tensor product over `k[x_1 + … + x_n]`, the complex is exact. If it stays so in
degree one over a quotient `A / I`, then `I = J I` for the kernel `J` of the multiplication of `A`, and
so `I` is zero by Nakayama's lemma, as `A` is a polynomial ring.

## Main definitions

* `Supplements.Mellit.toTensorOver hS`: the map from `A` to `R ⊗_S R`.

## Main results

* `Supplements.Mellit.exact_baseChange_iff`: the complex is exact in positive degrees if and only if
  `S = k[x_1 + … + x_n]`.
-/

open TensorProduct MvPolynomial Soergel

noncomputable section

namespace Supplements.Mellit

section Nakayama

variable {A B E F N : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup E] [Module A E]
  [AddCommGroup F] [Module A F] [Module.Free A F] [AddCommGroup N] [Module A N]

/-- An element of a free module that dies in `B ⊗_A F` has coordinates in the kernel of `A → B`. -/
theorem mem_ker_smul_top_of_tmul_eq_zero {w : F} (h : (1 : B) ⊗ₜ[A] w = 0) :
    w ∈ RingHom.ker (algebraMap A B) • (⊤ : Submodule A F) := by
  let b := Module.Free.chooseBasis A F
  rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
  have h1 := congrArg (LinearMap.liftBaseChange B ((Algebra.linearMap A B) ∘ₗ b.coord i)) h
  rwa [LinearMap.liftBaseChange_tmul, one_smul, map_zero] at h1

/-- Let `E → F → N` be a complex over a Noetherian domain `A`, in which the image of `F` in `N` lies in
a proper ideal `J` of a copy of `A`, and let `B` be a quotient of `A` by an ideal in this image. If the
complex is exact at `F` over `B`, then `B` is `A`. -/
theorem injective_of_exact_baseChange [IsDomain A] [IsNoetherianRing A]
    (hB : Function.Surjective (algebraMap A B)) {e : E →ₗ[A] F} {d : F →ₗ[A] N} (hed : d ∘ₗ e = 0)
    (h : Function.Exact (e.baseChange B) (d.baseChange B)) (ε : N →ₗ[A] A) {x : N} (hx : ε x = 1)
    {J : Ideal A} (hJ : J ≠ ⊤) (hd : ∀ w, ε (d w) ∈ J)
    (hI : ∀ z, algebraMap A B z = 0 → ∃ w, d w = z • x) : Function.Injective (algebraMap A B) := by
  let I := RingHom.ker (algebraMap A B)
  have hIJ : I ≤ J • I := fun z hz => by
    obtain ⟨w, hw⟩ := hI z hz
    obtain ⟨u, hu⟩ := (h (1 ⊗ₜ w)).1 (by
      rw [LinearMap.baseChange_tmul, hw, ← TensorProduct.smul_tmul, Algebra.smul_def,
        RingHom.mem_ker.1 hz, zero_mul, TensorProduct.zero_tmul])
    obtain ⟨u, rfl⟩ := TensorProduct.mk_surjective _ _ _ hB u
    rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul, eq_comm, ← sub_eq_zero,
      ← TensorProduct.tmul_sub] at hu
    have h1 := Submodule.mem_map_of_mem (f := ε ∘ₗ d) (mem_ker_smul_top_of_tmul_eq_zero hu)
    have h2 : (ε ∘ₗ d) (w - e u) = z := by
      have : d (e u) = 0 := LinearMap.congr_fun hed u
      rw [LinearMap.comp_apply, map_sub, this, sub_zero, hw, map_smul, hx, smul_eq_mul, mul_one]
    rw [h2, Submodule.map_smul''] at h1
    rw [smul_eq_mul, mul_comm]
    refine Ideal.mul_mono_right ?_ h1
    rintro _ ⟨w, -, rfl⟩
    exact hd w
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul J I
    (IsNoetherian.noetherian I) hIJ
  refine (injective_iff_map_eq_zero _).2 fun z hz => (mul_eq_zero.1 (hr' z hz)).resolve_left ?_
  rintro rfl
  rw [zero_sub, neg_mem_iff, ← Ideal.eq_top_iff_one] at hr
  exact hJ hr

end Nakayama

section TensorOver

variable {k : Type} [CommRing k] {n : ℕ} {S : Subalgebra k (MvPolynomial (Fin n) k)}

/-- The map from `A` to `R ⊗_S R` that sends `f ⊗ g` to `f ⊗ g`, for a subalgebra `S` of `R` that
contains the sum of the variables. For the symmetric polynomials it is
`Supplements.Mellit.toBimoduleRing`. -/
def toTensorOver (hS : ∑ i, X i ∈ S) :
    MellitRing k n →ₐ[k] MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k :=
  have : TensorProduct.CompatibleSMul S (Algebra.adjoin k {∑ i, (X i : MvPolynomial (Fin n) k)})
      (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) :=
    ⟨fun r f g => TensorProduct.smul_tmul
      (⟨r, Algebra.adjoin_le (Set.singleton_subset_iff.2 hS) r.2⟩ : S) f g⟩
  Algebra.TensorProduct.mapOfCompatibleSMul S
    (Algebra.adjoin k {∑ i, (X i : MvPolynomial (Fin n) k)}) k _ _

theorem toTensorOver_surjective (hS : ∑ i, X i ∈ S) : Function.Surjective (toTensorOver hS) := by
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul f g => exact ⟨.tmul f g, rfl⟩
  | add s t hs ht =>
    obtain ⟨s, rfl⟩ := hs
    obtain ⟨t, rfl⟩ := ht
    exact ⟨s + t, map_add _ s t⟩

/-- A polynomial whose two copies in `A` agree is a polynomial in the sum of the variables: substitute
this sum for the first variable of the second copy, and zero for the others. -/
theorem mem_adjoin_sum_of_tmul_one_eq {s : MvPolynomial (Fin n) k}
    (h : (.tmul s 1 : MellitRing k n) = .tmul 1 s) :
    s ∈ Algebra.adjoin k {∑ i, (X i : MvPolynomial (Fin n) k)} := by
  let v (i : Fin n) : MvPolynomial (Fin n) k := if (i : ℕ) = 0 then ∑ i, X i else 0
  have hv : aeval v (∑ i, X i : MvPolynomial (Fin n) k) = ∑ i, X i := by
    rw [map_sum]
    simp only [aeval_X, v]
    rcases n with - | n
    · rfl
    · rw [Fin.sum_univ_succ]
      simp
  let l : MellitRing k n →+* MvPolynomial (Fin n) k :=
    Subalgebra.tensorLift _ (RingHom.id _) (aeval v).toRingHom (fun _ _ => mul_comm _ _)
      fun b hb => (AlgHom.adjoin_le_equalizer (.id k _) (aeval v) (by
        rintro _ rfl
        exact hv.symm) hb :)
  have hs : s = aeval v s := by
    have := congrArg l h
    change s * aeval v 1 = 1 * aeval v s at this
    rwa [map_one, mul_one, one_mul] at this
  rw [hs]
  refine Algebra.adjoin_le ?_ ((Algebra.adjoin_range_eq_range_aeval k v).ge ⟨s, rfl⟩)
  rintro _ ⟨i, rfl⟩
  simp only [v]
  split_ifs
  · exact Algebra.subset_adjoin rfl
  · exact zero_mem _

end TensorOver

/-- **The ring under Mellit's complex is forced.** Let `S` be a subalgebra of the polynomial ring `R`
that contains the sum of the variables. The complex with terms `Λ^p V ⊗ R ⊗_S R` is exact in positive
degrees, and so a resolution of `R`, if and only if `S` consists of the polynomials in the sum of the
variables. Here `R ⊗_S R` is an algebra over `A` by the map that sends `f ⊗ g` to `f ⊗ g`. -/
theorem exact_baseChange_iff {k : Type} [Field k] {n : ℕ}
    {S : Subalgebra k (MvPolynomial (Fin n) k)} (hS : ∑ i, X i ∈ S)
    [Algebra (MellitRing k n) (MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k)]
    (hA : ∀ a : MellitRing k n, algebraMap _ _ a = toTensorOver hS a) :
    (∀ p, Function.Exact
      ((koszulD k n (p + 1)).baseChange (MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k))
      ((koszulD k n p).baseChange (MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k))) ↔
    S = Algebra.adjoin k {∑ i, X i} := by
  let B := MvPolynomial (Fin n) k ⊗[S] MvPolynomial (Fin n) k
  obtain rfl : ‹Algebra (MellitRing k n) B› = (toTensorOver hS).toAlgebra :=
    Algebra.algebra_ext _ _ hA
  let := (toTensorOver hS).toAlgebra
  refine ⟨fun h => le_antisymm (fun s hs => ?_) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hS)),
    fun h p => ?_⟩
  · have : IsDomain (MellitRing k n) :=
      (SumTensor.polynomialEquiv k n).toMulEquiv.isDomain (MvPolynomial (Fin n ⊕ Fin (n - 1)) k)
    have : IsNoetherianRing (MellitRing k n) := isNoetherianRing_of_ringEquiv _
      (SumTensor.polynomialEquiv k n).symm.toRingEquiv
    let ι : ⋀[k]^0 (mellitSpace k n) := exteriorPower.ιMulti k 0 Fin.elim0
    let ε : Koszul k n 0 →ₗ[MellitRing k n] MellitRing k n := LinearMap.liftBaseChange _
      (Algebra.linearMap k _ ∘ₗ (exteriorPower.zeroEquiv k (mellitSpace k n)).toLinearMap)
    have hε (a : MellitRing k n) : ε (a ⊗ₜ ι) = a := by
      rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        exteriorPower.zeroEquiv_ιMulti, Algebra.linearMap_apply, map_one, smul_eq_mul, mul_one]
    have hι (x : Koszul k n 0) : ∃ a, x = a ⊗ₜ ι := by
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
      | add x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨a + b, (TensorProduct.add_tmul _ _ _).symm⟩
      | tmul a ω =>
        refine ⟨exteriorPower.zeroEquiv k _ ω • a, ?_⟩
        rw [TensorProduct.smul_tmul]
        refine congrArg (a ⊗ₜ ·) ((exteriorPower.zeroEquiv k _).injective ?_)
        rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    have hmul (a : MellitRing k n) :
        Algebra.TensorProduct.lmul' S (toTensorOver hS a) = multiplication k n a := by
      induction a using MellitRing.induction_on with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul f g => exact Algebra.TensorProduct.lmul'_apply_tmul f g
    have inj : Function.Injective (algebraMap (MellitRing k n) B) :=
      injective_of_exact_baseChange (toTensorOver_surjective hS) (koszulD_comp_koszulD k n 0) (h 0)
        ε (hε 1) (J := RingHom.ker (multiplication k n)) (RingHom.ker_ne_top _)
        (fun w => by
          obtain ⟨a, ha⟩ := hι (koszulD k n 0 w)
          rw [ha, hε]
          exact (multiplication_eq_zero_iff a).2 ⟨w, ha⟩)
        fun z hz => by
          have h0 : toTensorOver hS z = 0 := hz
          obtain ⟨w, hw⟩ := (multiplication_eq_zero_iff z).1 (by rw [← hmul, h0, map_zero])
          exact ⟨w, by rw [hw, TensorProduct.smul_tmul', smul_eq_mul, mul_one]⟩
    refine mem_adjoin_sum_of_tmul_one_eq (inj ?_)
    have h1 := TensorProduct.smul_tmul (R := S) (⟨s, hs⟩ : S) (1 : MvPolynomial (Fin n) k)
      (1 : MvPolynomial (Fin n) k)
    rw [Algebra.smul_def, mul_one] at h1
    exact h1
  · subst h
    have inj : Function.Injective (toTensorOver hS) := fun a b hab => by
      have h1 (a : MellitRing k n) : toTensorOver hS a = a := by
        induction a using MellitRing.induction_on with
        | add a b ha hb => exact (map_add _ a b).trans (congrArg₂ (· + ·) ha hb)
        | tmul f g => rfl
      exact (h1 a).symm.trans (hab.trans (h1 b))
    have : Module.Flat (MellitRing k n) B := .of_linearEquiv
      (LinearEquiv.ofBijective (Algebra.linearMap (MellitRing k n) B)
        ⟨inj, toTensorOver_surjective hS⟩).symm
    exact Module.Flat.lTensor_exact B (AdditionalLemmas.Mellit.exact_koszulD k n p)

end Supplements.Mellit

end
