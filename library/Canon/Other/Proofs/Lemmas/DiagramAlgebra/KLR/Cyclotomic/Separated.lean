import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Algebra
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The cyclotomic ideals of high order are small

Dots preserve, and crossings lower by at most one, the order of vanishing at the point with all
coordinates `c` in the polynomial representation. An element of a KLR algebra has a bounded number
of crossings, so the ideal of `(x - c) ^ N` maps into polynomials that vanish to an order close to
`N`. As the representation is faithful, a finite-dimensional space meets only finitely many of
these ideals outside `0`.

## Main statements

* `Canon.KLR.SizeAlgebra.exists_forall_eq_zero_of_mem_cyclotomicIdeal`: the separation.
-/

noncomputable section

namespace Canon.KLR

universe u v

open MvPolynomial DividedDifference
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v}

section order

variable [CommRing k] (P : KLRParameters D k) {ν : I →₀ ℕ} (c : k)

/-- The polynomials that vanish at the point with all coordinates `c`. -/
def diagonalIdeal : Ideal (MvPolynomial ℕ k) :=
  Ideal.span (Set.range fun q => X q - C c)

lemma map_mem_pow_of_map_le {A B : Type*} [CommRing A] [CommRing B] [Algebra k A]
    [Algebra k B] (f : A →ₐ[k] B) {J : Ideal A} {J' : Ideal B} (h : J.map f ≤ J') {M : ℕ} {z : A}
    (hz : z ∈ J ^ M) : f z ∈ J' ^ M :=
  Ideal.pow_right_mono h M (Ideal.map_pow f J M ▸ Ideal.mem_map_of_mem f hz)

lemma translate_mem_pow_idealOfVars {M : ℕ} {f : MvPolynomial ℕ k}
    (hf : f ∈ diagonalIdeal c ^ M) :
    aeval (fun q => X q + C c) f ∈ idealOfVars ℕ k ^ M := by
  have hle : (diagonalIdeal c).map (aeval fun q => (X q + C c : MvPolynomial ℕ k)) ≤
      idealOfVars ℕ k := by
    rw [diagonalIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    simp only [map_sub, aeval_X, aeval_C, MvPolynomial.algebraMap_eq, add_sub_cancel_right]
    exact Ideal.subset_span ⟨q, rfl⟩
  exact map_mem_pow_of_map_le _ hle hf

/-- Only `0` vanishes to every order. -/
lemma eq_zero_of_forall_mem_diagonalIdeal_pow {f : MvPolynomial ℕ k}
    (hf : ∀ M, f ∈ diagonalIdeal c ^ M) : f = 0 := by
  have h0 : aeval (R := k) (fun q => (X q + C c : MvPolynomial ℕ k)) f = 0 := by
    ext x
    rw [coeff_zero]
    exact (mem_pow_idealOfVars_iff' (x.degree + 1) _).1
      (translate_mem_pow_idealOfVars c (hf _)) x (Nat.lt_succ_self _)
  have hinv : (aeval (R := k) fun q => (X q - C c : MvPolynomial ℕ k)).comp
      (aeval (R := k) fun q => (X q + C c : MvPolynomial ℕ k)) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext (R := k) (σ := ℕ) (A := MvPolynomial ℕ k) fun q => ?_
    simp
  have := congrArg (fun φ : MvPolynomial ℕ k →ₐ[k] MvPolynomial ℕ k => φ f) hinv
  simpa [h0] using this.symm

lemma swapVars_mem_diagonalIdeal_pow (a b : ℕ) {M : ℕ} {f : MvPolynomial ℕ k}
    (hf : f ∈ diagonalIdeal c ^ M) : swapVars a b f ∈ diagonalIdeal c ^ M := by
  have hle : (diagonalIdeal c).map (swapVars a b) ≤ diagonalIdeal c := by
    rw [diagonalIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    simp only [map_sub, swapVars_X, algHom_C]
    exact Ideal.subset_span ⟨_, rfl⟩
  exact map_mem_pow_of_map_le _ hle hf

lemma del_mem_diagonalIdeal_pow (a b : ℕ) {M : ℕ} {f : MvPolynomial ℕ k}
    (hf : f ∈ diagonalIdeal c ^ (M + 1)) : del a b f ∈ diagonalIdeal c ^ M := by
  induction M generalizing f with
  | zero => simp
  | succ M ih =>
    rw [pow_succ'] at hf
    refine Submodule.mul_induction_on hf (fun u hu g hg => ?_) fun g h hg hh => by
      rw [map_add]; exact add_mem hg hh
    rw [del_mul]
    refine add_mem ?_ (Ideal.mul_mem_left _ _ hg)
    rw [pow_succ']
    exact Ideal.mul_mem_mul
      (by simpa using swapVars_mem_diagonalIdeal_pow c a b (M := 1) (by simpa using hu)) (ih hg)

lemma tauEntry_mem_diagonalIdeal_pow (a : ℕ) (l : List I) {M : ℕ} {f : MvPolynomial ℕ k}
    (hf : f ∈ diagonalIdeal c ^ (M + 1)) : tauEntry P a l f ∈ diagonalIdeal c ^ M := by
  rw [tauEntry]
  split
  · rw [tauLocal]
    split_ifs
    · exact del_mem_diagonalIdeal_pow c _ _ hf
    · exact Ideal.mul_mem_left _ _ (swapVars_mem_diagonalIdeal_pow c _ _
        (Ideal.pow_le_pow_right M.le_succ hf))
  · exact zero_mem _

/-- The element lowers the order of vanishing at the diagonal point by at most `L`. -/
def LowersOrder (L : ℕ) (r : KLRAlgebra P ν) : Prop :=
  ∀ M, ∀ v : PolySpace k ν, (∀ t, v t ∈ diagonalIdeal c ^ (M + L)) →
    ∀ t, polynomialRepresentation P ν r v t ∈ diagonalIdeal c ^ M

variable {P c}

lemma LowersOrder.mono {L L' : ℕ} {r : KLRAlgebra P ν} (h : LowersOrder P c L r) (hL : L ≤ L') :
    LowersOrder P c L' r :=
  fun M v hv => h M v fun t => Ideal.pow_le_pow_right (by omega) (hv t)

lemma LowersOrder.add {L : ℕ} {r s : KLRAlgebra P ν} (hr : LowersOrder P c L r)
    (hs : LowersOrder P c L s) : LowersOrder P c L (r + s) := fun M v hv t => by
  rw [map_add, LinearMap.add_apply, Pi.add_apply]
  exact add_mem (hr M v hv t) (hs M v hv t)

lemma LowersOrder.mul {L L' : ℕ} {r s : KLRAlgebra P ν} (hr : LowersOrder P c L r)
    (hs : LowersOrder P c L' s) : LowersOrder P c (L + L') (r * s) := fun M v hv => by
  rw [map_mul, Module.End.mul_apply]
  exact hr M _ (hs (M + L) v fun t => (add_assoc M L L').symm ▸ hv t)

variable (P c)

lemma lowersOrder_algebraMap (d : k) : LowersOrder P c 0 (algebraMap k (KLRAlgebra P ν) d) :=
  fun M v hv t => by
    rw [AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hv t)

lemma lowersOrder_e (s : Seq ν) : LowersOrder P c 0 (e P s) := fun M v hv t => by
  simp only [polynomialRepresentation, e, lift_mk, polyGen, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.coe_single]
  rcases eq_or_ne t s with rfl | h
  · rw [Pi.single_eq_same]; exact hv t
  · rw [Pi.single_eq_of_ne h]; exact zero_mem _

lemma lowersOrder_x (a : ℕ) : LowersOrder P c 0 (x P ν a) := fun M v hv t => by
  simp only [polynomialRepresentation, x, lift_mk, polyGen]
  split_ifs
  · exact Ideal.mul_mem_left _ _ (hv t)
  · exact zero_mem _

lemma lowersOrder_tau (a : ℕ) : LowersOrder P c 1 (tau P ν a) := fun M v hv t => by
  simp only [polynomialRepresentation, tau, lift_mk]
  exact tauEntry_mem_diagonalIdeal_pow P c a t.1 (hv _)

lemma lowersOrder_dotAlgebra {r : KLRAlgebra P ν} (hr : r ∈ dotAlgebra P ν) :
    LowersOrder P c 0 r := by
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨b, rfl⟩ | ⟨s, rfl⟩
    · exact lowersOrder_x P c b
    · exact lowersOrder_e P c s
  | algebraMap d => exact lowersOrder_algebraMap P c d
  | add p q _ _ hp hq => exact hp.add hq
  | mul p q _ _ hp hq => exact hp.mul hq

lemma lowersOrder_cycleWord (n d : ℕ) : LowersOrder P c d (cycleWord P ν n d) := by
  induction d with
  | zero => simpa [cycleWord] using lowersOrder_algebraMap P c (1 : k)
  | succ d ih => exact ih.mul (lowersOrder_tau P c _)

/-- One bound holds for all elements of a KLR algebra. -/
lemma exists_forall_lowersOrder : ∃ L, ∀ r : KLRAlgebra P ν, LowersOrder P c L r := by
  suffices h : ∀ n, ∃ L, ∀ r ∈ strandAlgebra P ν n, LowersOrder P c L r by
    obtain ⟨L, hL⟩ := h (size ν)
    exact ⟨L, fun r => hL r (strandAlgebra_eq_top P ▸ Algebra.mem_top)⟩
  intro n
  induction n with
  | zero =>
    exact ⟨0, fun r hr => lowersOrder_dotAlgebra P c
      ((Algebra.adjoin_mono (by simp) : strandAlgebra P ν 0 ≤ dotAlgebra P ν) hr)⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨L + n, fun r hr => cycleSpan_induction P (strandAlgebra_succ_le P n hr)
      (fun b hb l hl => ((hL b hb).mul (lowersOrder_cycleWord P c n l)).mono (by omega))
      fun y z hy hz => hy.add hz⟩

end order

namespace SizeAlgebra

variable [Fintype I] [Field k] {P : KLRParameters D k} {n : ℕ}

/-- The value at the first dot of `a i` acts through a polynomial divisible by `(X 0 - c) ^ N`. -/
lemma bottom_mem_diagonalIdeal_pow {N : ℕ} {c : k} {a : I → Polynomial k}
    (ha : ∀ i, (Polynomial.X - Polynomial.C c) ^ N ∣ a i) (ν : SizeWeight I n) (hn : 0 < n)
    (v : PolySpace k ν.1) (t : Seq ν.1) :
    polynomialRepresentation P ν.1 (bottom (n := n) P a ν) v t ∈ diagonalIdeal c ^ N := by
  let ρ := polynomialRepresentation P ν.1
  have hx (g : Polynomial k) (w : PolySpace k ν.1) (t : Seq ν.1) :
      ρ (Polynomial.aeval (x P ν.1 0) g) w t = Polynomial.aeval (MvPolynomial.X 0) g * w t := by
    induction g using Polynomial.induction_on' generalizing w with
    | add g h hg hh =>
      rw [map_add, map_add, LinearMap.add_apply, Pi.add_apply, hg, hh, map_add, add_mul]
    | monomial m d =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, Module.End.mul_apply,
        AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply, mul_assoc, ← Algebra.smul_def]
      congr 1
      induction m generalizing w with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, map_mul, Module.End.mul_apply, ih, pow_succ, mul_assoc]
        simp only [ρ, polynomialRepresentation, x, lift_mk, polyGen, if_pos (ν.2.symm ▸ hn)]
        rfl
  rw [bottom, Finset.sum_apply, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_mem fun i _ => ?_
  rw [Pi.mul_apply, map_mul, Module.End.mul_apply,
    show Polynomial.aeval (X P 0) (a i) ν = Polynomial.aeval (x P ν.1 0) (a i) from
      (Polynomial.aeval_algHom_apply (Pi.evalAlgHom k (fun μ : SizeWeight I n => KLRAlgebra P μ.1) ν)
        _ _).symm]
  show ρ _ _ t ∈ _
  rw [hx]
  refine Ideal.mul_mem_right _ _ ?_
  obtain ⟨g, hg⟩ := ha i
  rw [hg, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
    (Ideal.subset_span (Set.mem_range_self (f := fun q => MvPolynomial.X q - MvPolynomial.C c) 0)) N)

/-- Only `0` lies in all the cyclotomic ideals that are given by multiples of `(X - c) ^ N`, and
on a finite-dimensional space some `N` suffices. -/
theorem exists_forall_eq_zero_of_mem_cyclotomicIdeal (c : k)
    (V : Submodule k (SizeAlgebra P n)) [FiniteDimensional k V] :
    ∃ N₀, ∀ a : I → Polynomial k, (∀ i, (Polynomial.X - Polynomial.C c) ^ N₀ ∣ a i) →
      ∀ z ∈ V, z ∈ cyclotomicIdeal P n a → z = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun a _ z _ hz => cyclotomicIdeal_induction (motive := (· = 0)) rfl
      (fun x y hx hy => by rw [hx, hy, add_zero]) (fun r s => ?_) hz⟩
    rw [bottom, Finset.sum_eq_zero fun i _ => ?_, mul_zero, zero_mul]
    rw [show colour (n := 0) P 0 i = 0 from funext fun ν => Finset.sum_eq_zero fun s _ =>
      if_neg (by simp [List.getElem?_eq_none (s.length_eq.trans ν.2).le]), mul_zero]
  choose L hL using fun ν : SizeWeight I n => exists_forall_lowersOrder P (ν := ν.1) c
  let F : ℕ → Submodule k (SizeAlgebra P n) := fun M =>
    { carrier := {z | ∀ ν v t, polynomialRepresentation P ν.1 (z ν) v t ∈
        diagonalIdeal c ^ (M - L ν)}
      add_mem' := fun hx hy ν v t => by
        rw [Pi.add_apply, map_add, LinearMap.add_apply, Pi.add_apply]
        exact add_mem (hx ν v t) (hy ν v t)
      zero_mem' := fun ν v t => by simp
      smul_mem' := fun d x hx ν v t => by
        rw [Pi.smul_apply, map_smul, LinearMap.smul_apply, Pi.smul_apply, Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (hx ν v t) }
  have hF {M M' : ℕ} (h : M ≤ M') : F M' ≤ F M := fun z hz ν v t =>
    Ideal.pow_le_pow_right (by omega) (hz ν v t)
  have hF0 {z : SizeAlgebra P n} (hz : ∀ M, z ∈ F M) : z = 0 := by
    funext ν
    rw [Pi.zero_apply]
    refine polynomialRepresentation_injective P ?_
    rw [map_zero]
    refine LinearMap.ext fun v => funext fun t => eq_zero_of_forall_mem_diagonalIdeal_pow c ?_
    intro M
    simpa using hz (M + L ν) ν v t
  have hJ {N : ℕ} {a : I → Polynomial k} (ha : ∀ i, (Polynomial.X - Polynomial.C c) ^ N ∣ a i)
      {z : SizeAlgebra P n} (hz : z ∈ cyclotomicIdeal P n a) : z ∈ F N := by
    refine cyclotomicIdeal_induction (motive := (· ∈ F N)) (zero_mem _) (fun x y => add_mem)
      (fun r s ν v t => ?_) hz
    rcases lt_or_ge N (L ν) with h | h
    · simp [Nat.sub_eq_zero_of_le h.le]
    rw [Pi.mul_apply, Pi.mul_apply, mul_assoc, map_mul, Module.End.mul_apply, map_mul,
      Module.End.mul_apply]
    refine hL ν (r ν) (N - L ν) _ (fun t' => ?_) t
    rw [Nat.sub_add_cancel h]
    exact bottom_mem_diagonalIdeal_pow ha ν hn _ t'
  have hex : ∃ d, ∃ M, Module.finrank k ↥(V ⊓ F M) = d := ⟨_, 0, rfl⟩
  obtain ⟨N₀, hN₀⟩ := Nat.find_spec hex
  refine ⟨N₀, fun a ha z hzV hz => hF0 fun M => ?_⟩
  rcases le_or_gt M N₀ with h | h
  · exact hF h (hJ ha hz)
  · have heq : V ⊓ F M = V ⊓ F N₀ := Submodule.eq_of_le_of_finrank_le
      (inf_le_inf_left V (hF h.le)) (hN₀ ▸ Nat.find_min' hex ⟨M, rfl⟩)
    exact (heq.ge ⟨hzV, hJ ha hz⟩).2

end SizeAlgebra

end Canon.KLR

end
