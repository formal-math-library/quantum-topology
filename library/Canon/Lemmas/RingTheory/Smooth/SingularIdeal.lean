/-
The singular locus is the zero set of an ideal that is stable under all derivations.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Smooth.Locus

/-!
# The singular ideal

Let `B` be the quotient of a polynomial ring `P` by a finitely generated ideal `I`.  The elements of
`P` whose multiplication on `I / I ^ 2` factors over the differentials of `P` form an ideal
(`SingularIdeal.splitIdeal`), and `B` is smooth at a prime if and only if some element of this ideal
does not lie in it.  The ideal is stable under all derivations of `P` that preserve `I`, so the
singular locus of `B` is the zero set of an ideal stable under all derivations of `B`.

## Main result

* `SingularIdeal.exists_singularIdeal`: that statement.
-/

noncomputable section

open MvPolynomial

namespace SingularIdeal

variable {k σ : Type*} [CommRing k] [Fintype σ] (I : Ideal (MvPolynomial σ k))

/-- The ideal of the polynomials `a` for which multiplication by `a` on `I / I ^ 2` factors over
the differentials. -/
def splitIdeal : Ideal (MvPolynomial σ k) where
  carrier := {a | ∃ l : σ → MvPolynomial σ k, (∀ i, l i ∈ I) ∧
    ∀ f ∈ I, ∑ i, pderiv i f * l i - a * f ∈ I ^ 2}
  zero_mem' := ⟨0, fun _ => I.zero_mem, fun f _ => by simp⟩
  add_mem' := by
    rintro a b ⟨l, hl, ha⟩ ⟨m, hm, hb⟩
    refine ⟨l + m, fun i => I.add_mem (hl i) (hm i), fun f hf => ?_⟩
    have := (I ^ 2).add_mem (ha f hf) (hb f hf)
    convert this using 1
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  smul_mem' := by
    rintro c a ⟨l, hl, ha⟩
    refine ⟨fun i => c * l i, fun i => I.mul_mem_left c (hl i), fun f hf => ?_⟩
    have := (I ^ 2).mul_mem_left c (ha f hf)
    convert this using 1
    rw [smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {I}

/-- **The split ideal is stable under the derivations that preserve `I`.** -/
theorem derivation_mem_splitIdeal (E : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
    (hE : ∀ f ∈ I, E f ∈ I) {a : MvPolynomial σ k} (ha : a ∈ splitIdeal I) :
    E a ∈ splitIdeal I := by
  classical
  have hE2 : ∀ f ∈ I ^ 2, E f ∈ I ^ 2 := by
    intro f hf
    rw [pow_two] at hf ⊢
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [E.leibniz, smul_eq_mul, smul_eq_mul]
      exact (I * I).add_mem (Ideal.mul_mem_mul hx (hE y hy)) (Ideal.mul_mem_mul hy (hE x hx))
    | add x _ y _ hx hy =>
      rw [map_add]
      exact (I * I).add_mem hx hy
  have hcomm : ∀ i f, pderiv i (E f) = E (pderiv i f) + ∑ j, pderiv i (E (X j)) * pderiv j f := by
    intro i f
    have hs : ∀ g, (∑ j, pderiv i (E (X j)) • pderiv j :
        Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) g =
          ∑ j, pderiv i (E (X j)) * pderiv j g := fun g => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      rfl
    have e : ⁅(pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)), E⁆ =
        ∑ j, pderiv i (E (X j)) • pderiv j := by
      refine derivation_ext fun j => ?_
      rw [Derivation.commutator_apply, hs, pderiv_X]
      simp [Pi.single_apply, apply_ite E, pderiv_X]
    have h1 := DFunLike.congr_fun e f
    rw [Derivation.commutator_apply, hs] at h1
    rw [← h1]
    ring
  obtain ⟨l, hl, ha⟩ := ha
  refine ⟨fun j => E (l j) - ∑ i, pderiv i (E (X j)) * l i, fun j => I.sub_mem (hE _ (hl j))
    (I.sum_mem fun i _ => I.mul_mem_left _ (hl i)), fun f hf => ?_⟩
  have h := (I ^ 2).sub_mem (hE2 _ (ha f hf)) (ha _ (hE f hf))
  have h1 : ∑ i, pderiv i (E f) * l i = ∑ i, l i * E (pderiv i f) +
      ∑ j, pderiv j f * ∑ i, pderiv i (E (X j)) * l i := by
    rw [Finset.sum_congr rfl fun i _ => congrArg (· * l i) (hcomm i f)]
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j i => pderiv j f * (pderiv i (E (X j)) * l i))]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => mul_comm _ _)
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring
  have h2 : E (∑ i, pderiv i f * l i - a * f) =
      ∑ i, pderiv i f * E (l i) + ∑ i, l i * E (pderiv i f) - (a * E f + f * E a) := by
    simp only [map_sub, map_sum, E.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  rw [h1, h2] at h
  convert h using 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- **Taylor's formula to first order**: a shift of the coordinates by elements with products
zero. -/
theorem aeval_sub {C : Type*} [CommRing C] [Algebra k C] (φ : MvPolynomial σ k →ₐ[k] C) {ε : σ → C}
    (hε : ∀ i j, ε i * ε j = 0) (p : MvPolynomial σ k) :
    aeval (fun i => φ (X i) - ε i) p = φ p - ∑ i, φ (pderiv i p) * ε i := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp [← algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    have h1 : ∑ i, φ (pderiv i (p * X j)) * ε i = φ p * ε j + φ (X j) * ∑ i,
        φ (pderiv i p) * ε i := by
      simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, pderiv_X,
        Finset.mul_sum]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [hi.symm]
        · simp
      · exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : (∑ i, φ (pderiv i p) * ε i) * ε j = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => by rw [mul_assoc, hε, mul_zero]
    rw [map_mul, hp, aeval_X, h1, map_mul]
    linear_combination h2

variable {B : Type*} [CommRing B] [Algebra k B] {π : MvPolynomial σ k →ₐ[k] B}

/-- **Where an element of the split ideal is invertible, the quotient is smooth.** -/
theorem formallySmooth_away (hπ : Function.Surjective π) {a : MvPolynomial σ k}
    (ha : a ∈ splitIdeal (RingHom.ker π)) :
    Algebra.FormallySmooth k (Localization.Away (π a)) := by
  obtain ⟨l, hl, ha⟩ := ha
  refine .of_comp_surjective fun C _ _ K hK φ => ?_
  have hKn : IsNilpotent K := ⟨2, hK⟩
  have hK2 : ∀ x ∈ K, ∀ y ∈ K, x * y = 0 := fun x hx y hy => by
    have := Ideal.mul_mem_mul hx hy
    rwa [← pow_two, hK] at this
  choose c hc using fun i => Ideal.Quotient.mk_surjective (φ (algebraMap B _ (π (X i))))
  let ψ : MvPolynomial σ k →ₐ[k] C := aeval c
  have hψ : ∀ p, Ideal.Quotient.mk K (ψ p) = φ (algebraMap B _ (π p)) := by
    intro p
    have : (Ideal.Quotient.mkₐ k K).comp ψ =
        (φ.comp (IsScalarTower.toAlgHom k B _)).comp π :=
      algHom_ext fun i => by simpa [ψ] using hc i
    exact DFunLike.congr_fun this p
  have hψK : ∀ f ∈ RingHom.ker π, ψ f ∈ K := fun f hf => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hψ, (RingHom.mem_ker).1 hf, map_zero, map_zero]
  have hψ2 : ∀ f ∈ RingHom.ker π ^ 2, ψ f = 0 := fun f hf => by
    rw [pow_two] at hf
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy => rw [map_mul, hK2 _ (hψK x hx) _ (hψK y hy)]
    | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]
  have hunit : ∀ x, Ideal.Quotient.mk K x = φ (algebraMap B _ (π a)) → IsUnit x := fun x hx => by
    rw [← hKn.isUnit_quotient_mk_iff, hx]
    exact (IsLocalization.Away.algebraMap_isUnit (π a)).map φ
  obtain ⟨v, hv⟩ := (hunit _ (hψ a)).exists_left_inv
  let ε : σ → C := fun i => v * ψ (l i)
  have hεK : ∀ i, ε i ∈ K := fun i => K.mul_mem_left _ (hψK _ (hl i))
  let ψ' : MvPolynomial σ k →ₐ[k] C := aeval fun i => ψ (X i) - ε i
  have hψ' : ∀ p, ψ' p = ψ p - ∑ i, ψ (pderiv i p) * ε i :=
    aeval_sub ψ fun i j => hK2 _ (hεK i) _ (hεK j)
  have hmk : ∀ p, Ideal.Quotient.mk K (ψ' p) = φ (algebraMap B _ (π p)) := fun p => by
    rw [hψ', map_sub, Ideal.Quotient.eq_zero_iff_mem.2 (K.sum_mem fun i _ =>
      K.mul_mem_left _ (hεK i)), sub_zero, hψ]
  have hker : ∀ f, π f = 0 → ψ' f = 0 := fun f hf => by
    have h1 := hψ2 _ (ha f hf)
    simp only [map_sub, map_sum, map_mul] at h1
    have h2 : ∑ i, ψ (pderiv i f) * ε i = v * ∑ i, ψ (pderiv i f) * ψ (l i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hψ', h2]
    linear_combination -v * h1 - ψ f * hv
  let θ : B →ₐ[k] C := AlgHom.liftOfSurjective π hπ ψ' hker
  have hθ : ∀ p, θ (π p) = ψ' p := AlgHom.liftOfSurjective_apply π hπ ψ' hker
  have hθu : ∀ y : Submonoid.powers (π a), IsUnit (θ y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow, hθ]
    exact (hunit _ (hmk a)).pow n
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers (π a)) hθu,
    IsLocalization.algHom_ext (Submonoid.powers (π a)) (AlgHom.ext fun b => ?_)⟩
  obtain ⟨p, rfl⟩ := hπ b
  change Ideal.Quotient.mk K (IsLocalization.lift _ (algebraMap B _ (π p))) =
    φ (algebraMap B _ (π p))
  rw [IsLocalization.lift_eq]
  exact (congrArg _ (hθ p)).trans (hmk p)

/-- **Where the quotient is smooth, an element of the split ideal does not vanish.** -/
theorem exists_mem_splitIdeal (hπ : Function.Surjective π) (hfg : (RingHom.ker π).FG)
    (f : MvPolynomial σ k) [Algebra.FormallySmooth k (Localization.Away (π f))] :
    ∃ n : ℕ, f ^ n ∈ splitIdeal (RingHom.ker π) := by
  classical
  set I := RingHom.ker π with hI
  let T := MvPolynomial σ k ⧸ I ^ 2
  let t : T := Ideal.Quotient.mk (I ^ 2) f
  let q : T →ₐ[k] B := Ideal.Quotient.liftₐ (I ^ 2) π fun x hx => Ideal.pow_le_self two_ne_zero hx
  have hqs : Function.Surjective q := fun b => by
    obtain ⟨p, rfl⟩ := hπ b
    exact ⟨Ideal.Quotient.mk (I ^ 2) p, rfl⟩
  have : IsLocalization.Away (q t) (Localization.Away (π f)) :=
    inferInstanceAs (IsLocalization.Away (π f) _)
  let g : Localization.Away t →ₐ[k] Localization.Away (π f) :=
    IsLocalization.Away.mapₐ (Localization.Away t) (Localization.Away (π f)) q t
  have hgs : Function.Surjective g := IsLocalization.Away.mapₐ_surjective_of_surjective t hqs
  let φ : MvPolynomial σ k →ₐ[k] Localization.Away t :=
    (IsScalarTower.toAlgHom k T _).comp (Ideal.Quotient.mkₐ k _)
  have hg : ∀ p, g (φ p) = algebraMap B _ (π p) := fun p => by
    change IsLocalization.Away.map _ _ q.toRingHom t
      (algebraMap T _ (Ideal.Quotient.mk (I ^ 2) p)) = _
    rw [IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  have hφ : ∀ p, φ p = 0 → ∃ m : ℕ, f ^ m * p ∈ I ^ 2 := fun p hp => by
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t)
      (Localization.Away t) (Ideal.Quotient.mk (I ^ 2) p)).1 hp
    refine ⟨m, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
    simpa [t] using hm
  have hu : IsUnit (φ f) := IsLocalization.Away.algebraMap_isUnit t
  -- elements of the kernel are fractions of elements of `I`
  have hker : ∀ x, g x = 0 → ∃ n : ℕ, ∃ l ∈ I, x * φ f ^ n = φ l := by
    intro x hx
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj t x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : algebraMap B (Localization.Away (π f)) (π p) = 0 := by
      rw [← hg p, show φ p = x * φ f ^ n from hy.symm, map_mul, hx, zero_mul]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (π f))
      (Localization.Away (π f)) (π p)).1 h1
    refine ⟨n + m, f ^ m * p, ?_, ?_⟩
    · rw [hI, RingHom.mem_ker, map_mul, map_pow]
      exact hm
    · rw [map_mul, map_pow, show φ p = x * φ f ^ n from hy.symm, pow_add]
      ring
  have hφ2 : ∀ x ∈ I, ∀ y ∈ I, φ x * φ y = 0 := fun x hx y hy => by
    have h1 : Ideal.Quotient.mk (I ^ 2) (x * y) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_two I ▸ Ideal.mul_mem_mul hx hy)
    rw [← map_mul]
    exact (congrArg (algebraMap T _) h1).trans (map_zero _)
  have hg2 : ∀ x, g x = 0 → ∀ y, g y = 0 → x * y = 0 := fun x hx y hy => by
    obtain ⟨n, l, hl, h1⟩ := hker x hx
    obtain ⟨m, l', hl', h2⟩ := hker y hy
    refine ((hu.pow n).mul (hu.pow m)).mul_left_eq_zero.1 ?_
    rw [← hφ2 l hl l' hl', ← h1, ← h2]
    ring
  have hsq : RingHom.ker g ^ 2 = ⊥ := by
    rw [pow_two (RingHom.ker g), ← le_bot_iff, Ideal.mul_le]
    exact fun x hx y hy => hg2 x hx y hy
  let s : Localization.Away (π f) →ₐ[k] Localization.Away t :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k _) g hgs ⟨2, hsq⟩
  have hs : ∀ x, g (s x) = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id k _) g hgs ⟨2, hsq⟩
  -- the section moves the coordinates by elements of the kernel
  let ε : σ → Localization.Away t := fun i => φ (X i) - s (algebraMap B _ (π (X i)))
  have hε : ∀ i, g (ε i) = 0 := fun i => by rw [map_sub, hs, hg, sub_self]
  have hsφ : ∀ p, s (algebraMap B _ (π p)) = φ p - ∑ i, φ (pderiv i p) * ε i := by
    intro p
    rw [← aeval_sub φ fun i j => hg2 _ (hε i) _ (hε j)]
    have : (s.comp (IsScalarTower.toAlgHom k B _)).comp π = aeval fun i => φ (X i) - ε i :=
      algHom_ext fun i => by simp [ε]
    exact DFunLike.congr_fun this p
  choose n l hl hn using fun i => hker (ε i) (hε i)
  let N := ∑ i, n i
  let l' : σ → MvPolynomial σ k := fun i => f ^ (N - n i) * l i
  have hl' : ∀ i, l' i ∈ I := fun i => I.mul_mem_left _ (hl i)
  have hεN : ∀ i, ε i * φ f ^ N = φ (l' i) := fun i => by
    have h1 : n i ≤ N := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    rw [map_mul, map_pow, ← hn i, ← Nat.sub_add_cancel h1, pow_add, Nat.add_sub_cancel]
    ring
  have hI2 : ∀ h ∈ I, ∃ m : ℕ, f ^ m * (∑ i, pderiv i h * l' i - f ^ N * h) ∈ I ^ 2 := by
    intro h hh
    refine hφ _ ?_
    have h1 := hsφ h
    rw [(RingHom.mem_ker).1 hh, map_zero, map_zero] at h1
    have h2 : φ (∑ i, pderiv i h * l' i) = (∑ i, φ (pderiv i h) * ε i) * φ f ^ N := by
      rw [map_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, ← hεN]; ring
    rw [map_sub, h2, map_mul, map_pow]
    linear_combination φ f ^ N * h1
  obtain ⟨S, hS⟩ := hfg
  have hSI : ∀ h ∈ S, h ∈ I := fun h hh => hS ▸ Submodule.subset_span hh
  choose! m hm using hI2
  let M := ∑ h ∈ S, m h
  refine ⟨M + N, fun i => f ^ M * l' i, fun i => I.mul_mem_left _ (hl' i), fun h hh => ?_⟩
  rw [← hS] at hh
  induction hh using Submodule.span_induction with
  | mem h hh =>
    have h1 : m h ≤ M := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hh
    have h2 := (I ^ 2).mul_mem_left (f ^ (M - m h)) (hm h (hSI h hh))
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h1] at h2
    convert h2 using 1
    rw [mul_sub, Finset.mul_sum, pow_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  | zero => simp
  | add x y _ _ hx hy =>
    convert (I ^ 2).add_mem hx hy using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | smul c x hx' hx =>
    have hxI : x ∈ I := hS ▸ hx'
    have h1 : ∀ i, x * (f ^ M * l' i) ∈ I ^ 2 := fun i =>
      pow_two I ▸ Ideal.mul_mem_mul hxI (I.mul_mem_left _ (hl' i))
    have h2 := (I ^ 2).add_mem ((I ^ 2).mul_mem_left c hx)
      ((I ^ 2).sum_mem fun i (_ : i ∈ Finset.univ) => (I ^ 2).mul_mem_left (pderiv i c) (h1 i))
    convert h2 using 1
    simp only [smul_eq_mul, pderiv_mul, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
    have e1 : ∑ i, c * pderiv i x * (f ^ M * l' i) = ∑ i, c * (pderiv i x * (f ^ M * l' i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, pderiv i c * x * (f ^ M * l' i) = ∑ i, pderiv i c * (x * (f ^ M * l' i)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    ring

/-- **The singular locus is the zero set of an ideal stable under all derivations.** -/
theorem exists_singularIdeal (k B : Type*) [CommRing k] [CommRing B] [Algebra k B]
    [Algebra.FinitePresentation k B] :
    ∃ J : Ideal B, (∀ p : PrimeSpectrum B, p ∈ Algebra.smoothLocus k B ↔ ¬ J ≤ p.asIdeal) ∧
      ∀ D : Derivation k B B, ∀ b ∈ J, D b ∈ J := by
  obtain ⟨n, π, hπ, hfg⟩ := Algebra.FinitePresentation.out (R := k) (A := B)
  refine ⟨(splitIdeal (RingHom.ker π)).map π, fun p => ⟨fun hp hJ => ?_, fun hJ => ?_⟩,
    fun D b hb => ?_⟩
  · have : Algebra.IsSmoothAt k p.asIdeal := hp
    obtain ⟨f, hf, hsm⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k p.asIdeal
    obtain ⟨f, rfl⟩ := hπ f
    obtain ⟨m, hm⟩ := exists_mem_splitIdeal hπ hfg f
    have h1 := hJ (Ideal.mem_map_of_mem π hm)
    rw [map_pow] at h1
    exact hf (p.isPrime.mem_of_pow_mem m h1)
  · obtain ⟨b, hb, hbp⟩ := SetLike.not_le_iff_exists.1 hJ
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 hb
    have := formallySmooth_away hπ ha
    exact Algebra.basicOpen_subset_smoothLocus_iff.2 this hbp
  · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π hπ).1 hb
    choose c hc using fun i => hπ (D (π (X i)))
    let E : Derivation k (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k) := mkDerivation k c
    have hE : ∀ q, π (E q) = D (π q) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r => simp [E, ← algebraMap_eq]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        rw [E.leibniz, map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp,
          mkDerivation_X, hc, smul_eq_mul, smul_eq_mul]
    rw [← hE]
    refine Ideal.mem_map_of_mem π (derivation_mem_splitIdeal E (fun f hf => ?_) ha)
    rw [RingHom.mem_ker, hE, (RingHom.mem_ker).1 hf, map_zero]

end SingularIdeal

end
