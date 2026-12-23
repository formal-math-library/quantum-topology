import Canon.Lemmas.MainEquivalence.Koszul.NilpotentVariables
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Localisation of Koszul cochains

The Koszul complex of multiplications `w_i` and of operators `s_j + ∂/∂t_j` on polynomials over a
module has the cohomology of the multiplications `w_i` on a localisation of the module, if the `w_i`
and `s_j` cut out one point of its support and the `s_j` vanish near this point where the `w_i` do.

## Main results

* `Koszul.nonempty_cohomologyEquiv_of_isLocalizedModule`: localisation where the denominators are
  invertible on the cohomology.
* `Koszul.nonempty_cohomologyEquiv_localisation`: localisation at a point.
-/

noncomputable section

namespace Koszul

variable {n : ℕ} {S N N' : Type*} [CommRing S] [AddCommGroup N] [Module S N] [AddCommGroup N']
  [Module S N'] {f : Fin n → Module.End S N} {f' : Fin n → Module.End S N'}

/-- **Localisation** does not change cohomology on which the denominators are invertible. -/
theorem nonempty_cohomologyEquiv_of_isLocalizedModule (T : Submonoid S) (φ : N →ₗ[S] N')
    [IsLocalizedModule T φ] (hφ : ∀ i x, φ (f i x) = f' i (φ x))
    (hT : ∀ a, deriv f a = 0 → ∀ r ∈ T, ∃ g : S, a - r • g • a ∈ LinearMap.range (deriv f))
    (l : ℤ) : Nonempty (Cohomology f l ≃ₗ[S] Cohomology f' l) := by
  let Φ : (Finset (Fin n) → N) →ₗ[S] (Finset (Fin n) → N') := φ.compLeft _
  have hΦ : IsLocalizedModule T Φ := IsLocalizedModule.pi T fun _ : Finset (Fin n) => φ
  have hd (a : Finset (Fin n) → N) : Φ (deriv f a) = deriv f' (Φ a) := compLeft_deriv hφ a
  have hinv (r : T) : Function.Bijective fun b : Finset (Fin n) → N' => (r : S) • b :=
    (Module.End.isUnit_iff _).1 (hΦ.map_units r)
  refine ⟨cohomologyEquiv Φ hd (compLeft_component φ) (fun a ha h => ?_) (fun b hb => ?_) l⟩
  · obtain ⟨c', hc'⟩ := h
    obtain ⟨⟨c, r⟩, hc⟩ := hΦ.surj c'
    have hc : (r : S) • c' = Φ c := hc
    obtain ⟨r', hr'⟩ := hΦ.exists_of_eq (x₁ := (r : S) • a) (x₂ := deriv f c)
      (by rw [hd, ← hc, map_smul, map_smul, hc'])
    have hr' : (r' : S) • (r : S) • a = (r' : S) • deriv f c := hr'
    obtain ⟨g, hg⟩ := hT a ha _ (r' * r).2
    have h1 := add_mem hg (Submodule.smul_mem _ (g * r') ⟨c, rfl⟩)
    rwa [mul_smul g, ← hr', smul_comm _ g, Submonoid.coe_mul, mul_smul, sub_add_cancel] at h1
  · obtain ⟨⟨b', r⟩, hb'⟩ := hΦ.surj b
    have hb' : (r : S) • b = Φ b' := hb'
    obtain ⟨r', hr'⟩ := hΦ.exists_of_eq (x₁ := deriv f b') (x₂ := 0)
      (by rw [hd, ← hb', map_smul, hb, smul_zero, map_zero])
    have hr' : (r' : S) • deriv f b' = 0 := hr'.trans (smul_zero _)
    have ha : deriv f ((r' : S) • b') = 0 := by rw [map_smul, hr']
    obtain ⟨g, e, he⟩ := hT _ ha _ (r' * r).2
    obtain ⟨e', he'⟩ := (hinv (r' * r)).2 (-Φ e)
    refine ⟨g • (r' : S) • b', by rw [map_smul, ha, smul_zero], e', (hinv (r' * r)).1 ?_⟩
    have h1 := congrArg Φ he
    simp only [map_sub, map_smul, hd, ← hb'] at h1 he' ⊢
    rw [← map_smul, he', map_neg, h1, Submonoid.coe_mul]
    module

open MvPolynomialModule

variable {d : ℕ} {G G' : Type*} [AddCommGroup G] [Module S G] [AddCommGroup G'] [Module S G']

/-- The multiples of a cocycle that are coboundaries. -/
def coboundaryIdeal (f : Fin n → Module.End S N) (a : Finset (Fin n) → N) : Ideal S :=
  (LinearMap.range (deriv f)).comap (LinearMap.toSpanSingleton S _ a)

theorem mem_coboundaryIdeal {a : Finset (Fin n) → N} {r : S} :
    r ∈ coboundaryIdeal f a ↔ r • a ∈ LinearMap.range (deriv f) := Iff.rfl

theorem exists_deriv_eq_apply {a : Finset (Fin n) → N} (ha : deriv f a = 0) (i : Fin n) :
    (fun t => f i (a t)) ∈ LinearMap.range (deriv f) :=
  ⟨contract (R := S) i a, funext fun t => by
    have h := deriv_contract_add f i a t
    rwa [ha, map_zero, Pi.zero_apply, add_zero] at h⟩

/-- The elements `w_i` and those that kill the module are zero on the cohomology of the
multiplications by `w_i`. -/
theorem le_coboundaryIdeal {w : Fin n → S} {a : Finset (Fin n) → N}
    (ha : deriv (fun i => algebraMap S (Module.End S N) (w i)) a = 0) :
    Module.annihilator S N ⊔ Ideal.span (Set.range w) ≤
      coboundaryIdeal (fun i => algebraMap S (Module.End S N) (w i)) a := by
  refine sup_le (fun r hr => ?_) (Ideal.span_le.2 ?_)
  · have h1 : r • a = 0 := funext fun t => Module.mem_annihilator.1 hr (a t)
    rw [mem_coboundaryIdeal, h1]
    exact zero_mem _
  · rintro _ ⟨i, rfl⟩
    exact exists_deriv_eq_apply ha i

/-- The operators `s_j + ∂/∂t_j` and `w_i` on polynomials. -/
def polynomialOperator (s : Fin d → S) (w : Fin n → S) :
    Fin (d + n) → Module.End S (MvPolynomialModule (Fin d) G) :=
  Fin.append (fun j => coeffs (algebraMap S _ (s j)) + der S G j) fun i =>
    coeffs (algebraMap S _ (w i))

variable (s : Fin d → S) (w : Fin n → S)

theorem polynomialOperator_castAdd (j : Fin d) (x : MvPolynomialModule (Fin d) G) :
    polynomialOperator s w (Fin.castAdd n j) x = s j • x + der S G j x := by
  rw [polynomialOperator, Fin.append_left, LinearMap.add_apply]
  exact congrArg (· + _) (Finsupp.ext fun β => coeffs_apply _ _ _)

theorem polynomialOperator_natAdd (i : Fin n) (x : MvPolynomialModule (Fin d) G) :
    polynomialOperator s w (Fin.natAdd d i) x = w i • x := by
  rw [polynomialOperator, Fin.append_right]
  exact Finsupp.ext fun β => coeffs_apply _ _ _

theorem der_polynomialOperator (j : Fin d) (i : Fin (d + n)) (x : MvPolynomialModule (Fin d) G) :
    der S G j (polynomialOperator s w i x) = polynomialOperator s w i (der S G j x) := by
  induction i using Fin.addCases with
  | left i =>
    rw [polynomialOperator_castAdd, polynomialOperator_castAdd, map_add, map_smul,
      ← Module.End.mul_apply, (commute_der j i).eq, Module.End.mul_apply]
  | right i => rw [polynomialOperator_natAdd, polynomialOperator_natAdd, map_smul]

variable {s w} in
/-- On the cohomology the elements `w_i` are zero and the elements `s_j` are nilpotent. -/
theorem le_radical_coboundaryIdeal {a : Finset (Fin (d + n)) → MvPolynomialModule (Fin d) G}
    (ha : deriv (polynomialOperator s w) a = 0) :
    Module.annihilator S G ⊔ Ideal.span (Set.range w) ⊔ Ideal.span (Set.range s) ≤
      (coboundaryIdeal (polynomialOperator s w) a).radical := by
  refine sup_le (sup_le (fun r hr => Ideal.le_radical ?_) (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
  · have h : r • a = 0 := funext fun t => Finsupp.ext fun β => Module.mem_annihilator.1 hr (a t β)
    rw [mem_coboundaryIdeal, h]
    exact zero_mem _
  · rintro _ ⟨i, rfl⟩
    have h := exists_deriv_eq_apply ha (Fin.natAdd d i)
    simp only [polynomialOperator_natAdd] at h
    exact Ideal.le_radical h
  · rintro _ ⟨j, rfl⟩
    have h (k : ℕ) : ∀ a : Finset (Fin (d + n)) → MvPolynomialModule (Fin d) G,
        deriv (polynomialOperator s w) a = 0 → (∀ t, (der S G j ^ k) (a t) = 0) →
          s j ^ k • a ∈ LinearMap.range (deriv (polynomialOperator s w)) := by
      induction k with
      | zero =>
        intro a _ h
        rw [show a = 0 from funext h, smul_zero]
        exact zero_mem _
      | succ k ih =>
        intro a ha hk
        have h1 := ih ((der S G j).compLeft _ a) (by
          rw [← compLeft_deriv (der_polynomialOperator s w j), ha, map_zero]) fun t => hk t
        have h2 := exists_deriv_eq_apply ha (Fin.castAdd n j)
        simp only [polynomialOperator_castAdd] at h2
        have h3 := sub_mem (Submodule.smul_mem _ (s j ^ k) h2) h1
        rw [← smul_sub] at h3
        rw [pow_succ, mul_smul]
        convert h3 using 2
        exact funext fun t => (add_sub_cancel_right _ _).symm
    choose k hk using fun t => exists_der_pow_eq_zero (A := S) j (a t)
    refine ⟨∑ t, k t, h _ a ha fun t => ?_⟩
    rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ t)), pow_add, Module.End.mul_apply, hk, map_zero]

theorem der_mapRange (ℓ : G →ₗ[S] G') (j : Fin d) (x : MvPolynomialModule (Fin d) G) :
    Finsupp.mapRange.linearMap ℓ (der S G j x) = der S G' j (Finsupp.mapRange.linearMap ℓ x) :=
  LinearMap.congr_fun (f := Finsupp.mapRange.linearMap ℓ ∘ₗ der S G j)
    (g := der S G' j ∘ₗ Finsupp.mapRange.linearMap ℓ) (Finsupp.lhom_ext fun a m => by simp) x

theorem mapRange_polynomialOperator (ℓ : G →ₗ[S] G') (i : Fin (d + n))
    (x : MvPolynomialModule (Fin d) G) :
    Finsupp.mapRange.linearMap ℓ (polynomialOperator s w i x) =
      polynomialOperator s w i (Finsupp.mapRange.linearMap ℓ x) := by
  induction i using Fin.addCases with
  | left i =>
    rw [polynomialOperator_castAdd, polynomialOperator_castAdd, map_add, map_smul, der_mapRange]
  | right i => rw [polynomialOperator_natAdd, polynomialOperator_natAdd, map_smul]

/-- A localisation of a module is killed by what kills the module. -/
theorem annihilator_le_of_isLocalizedModule (T : Submonoid S) (ℓ : G →ₗ[S] G')
    [IsLocalizedModule T ℓ] : Module.annihilator S G ≤ Module.annihilator S G' := fun r hr =>
  Module.mem_annihilator.2 fun x => by
    obtain ⟨⟨y, c⟩, hy⟩ := IsLocalizedModule.surj T ℓ x
    have hy : (c : S) • x = ℓ y := hy
    refine ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units ℓ c)).1 ?_
    change (c : S) • r • x = (c : S) • 0
    rw [smul_comm, hy, ← map_smul, Module.mem_annihilator.1 hr, map_zero, smul_zero]

section Localisation

variable {s w} (T : Submonoid S) (ℓ : G →ₗ[S] G') [IsLocalizedModule T ℓ]
  (hs : ∀ P : Ideal S, P.IsPrime → Module.annihilator S G ≤ P → (∀ i, w i ∈ P) →
    Disjoint (P : Set S) T → ∀ j, s j ∈ P)
include ℓ hs

/-- The elements `s_j` are nilpotent on the cohomology of the localisation. -/
theorem exists_pow_smul_eq_zero (j : Fin d) (l : ℤ)
    (x : Cohomology (fun i => algebraMap S (Module.End S G') (w i)) l) :
    ∃ k, s j ^ k • x = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  let f : Fin n → Module.End S G' := fun i => algebraMap S (Module.End S G') (w i)
  have hI : Module.annihilator S G ⊔ Ideal.span (Set.range w) ≤ coboundaryIdeal f a :=
    (sup_le_sup_right (annihilator_le_of_isLocalizedModule T ℓ) _).trans (le_coboundaryIdeal a.2.1)
  obtain ⟨r, hr, k, h⟩ : ∃ r ∈ T, ∃ k, r * s j ^ k ∈ coboundaryIdeal f a := by
    by_contra! h
    obtain ⟨P, hP, hPI, hPT⟩ := Ideal.exists_le_prime_disjoint _ (T ⊔ Submonoid.powers (s j)) (by
      refine Set.disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨r, hr, _, ⟨k, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 hx'
      exact h r hr k (hI hx))
    refine Set.disjoint_left.1 hPT (hs P hP (le_sup_left.trans hPI) (fun i =>
      hPI (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))) (hPT.mono_right ?_) j)
      (Submonoid.mem_sup_right (Submonoid.mem_powers _))
    exact SetLike.coe_subset_coe.2 le_sup_left
  refine ⟨k, (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
  obtain ⟨c, hc⟩ := h
  have hΦ : IsLocalizedModule T (ℓ.compLeft (Finset (Fin n))) :=
    IsLocalizedModule.pi T fun _ : Finset (Fin n) => ℓ
  have hinv := (Module.End.isUnit_iff _).1 (hΦ.map_units ⟨r, hr⟩)
  obtain ⟨c', rfl⟩ := hinv.2 c
  refine ⟨c', hinv.1 ?_⟩
  change r • deriv f c' = r • s j ^ k • (a : Finset (Fin n) → G')
  rw [← map_smul, ← mul_smul]
  exact hc

/-- **Localisation at a point.** -/
theorem nonempty_cohomologyEquiv_localisation [Module ℚ G'] {o : Ideal S}
    (hT : ∀ r ∈ T, ∃ c, c * r - 1 ∈ o)
    (ho : o ≤ (Module.annihilator S G ⊔ Ideal.span (Set.range w) ⊔
      Ideal.span (Set.range s)).radical) (l : ℤ) :
    Nonempty (Cohomology (polynomialOperator (G := G) s w) l ≃ₗ[S]
      Cohomology (fun i => algebraMap S (Module.End S G') (w i)) l) := by
  obtain ⟨e⟩ := nonempty_cohomologyEquiv_of_isLocalizedModule T
    (Finsupp.mapRange.linearMap (α := Fin d →₀ ℕ) ℓ) (mapRange_polynomialOperator s w ℓ)
    (fun a ha r hr => by
      have h : Ideal.span {r} ⊔ coboundaryIdeal (polynomialOperator s w) a = ⊤ := by
        by_contra h
        obtain ⟨P, hP, hP'⟩ := Ideal.exists_le_maximal _ h
        obtain ⟨c, hc⟩ := hT r hr
        refine hP.ne_top ((Ideal.eq_top_iff_one P).2 ?_)
        have h1 : c * r - 1 ∈ P := hP.isPrime.radical_le_iff.2 (le_sup_right.trans hP')
          (Ideal.radical_le_radical_iff.2 (le_radical_coboundaryIdeal ha) (ho hc))
        have h2 : r ∈ P := hP' (Ideal.mem_sup_left (Ideal.mem_span_singleton_self r))
        simpa using sub_mem (P.mul_mem_left c h2) h1
      obtain ⟨x, hx, b, hb, hxb⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      refine ⟨g, ?_⟩
      have h1 : a - r • g • a = b • a := by
        rw [eq_sub_of_add_eq' hxb, sub_smul, one_smul, smul_smul, mul_comm]
      rw [h1]
      exact hb) l
  obtain ⟨e'⟩ := nonempty_cohomologyEquiv_polynomial
    (fun i => algebraMap S (Module.End S G') (w i)) s (exists_pow_smul_eq_zero T ℓ hs) l
  exact ⟨e.trans e'⟩

end Localisation

end Koszul

end
