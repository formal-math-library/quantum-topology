import Canon.Lemmas.MainEquivalence.ProjectiveLine.Homology
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Spectrum.Prime.Module

/-!
# Support of the cohomology of a symbol on the projective line

Let a coherent sheaf on the cotangent bundle of the projective line over a ring be given. The
complex of its symbol has no cohomology over points where the support of the sheaf does not meet the
zero section, and no cohomology in the top degree where it meets it in finitely many points.

## Main results

* `LineSheaf.FormMap.notMem_support_homology`: empty fibres.
* `LineSheaf.FormMap.notMem_support_coker`: finite fibres.
-/

noncomputable section

open Polynomial

/-- Polynomials without common zeros in a fibre. -/
theorem Polynomial.exists_mul_add_mul_eq_C {S : Type*} [CommRing S] {p : Ideal S} [p.IsPrime]
    {P Q : S[X]} {s : S} (hs : s ∉ p) (hP : P - C s ∈ p.map C) {n : ℕ} (hQ : Q.natDegree ≤ n)
    (hn : Q.coeff n ∉ p) : ∃ r ∉ p, ∃ u v, P * u + Q * v = C r := by
  obtain ⟨u, v, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := P.natDegree + 1) P Q
    (Nat.le_succ _) hQ (.inl (Nat.succ_ne_zero _))
  refine ⟨_, fun h1 => ?_, u, v, h⟩
  have h2 : P.map (Ideal.Quotient.mk p) = C (Ideal.Quotient.mk p s) := by
    ext i
    have h3 := Ideal.mem_map_C_iff.1 hP i
    rw [coeff_map, ← map_C, coeff_map]
    exact Ideal.Quotient.eq.2 (by rwa [coeff_sub] at h3)
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← resultant_map_map, h2, resultant_C_left] at h1
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hs hn
  rw [coeff_map] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (pow_ne_zero _ hn))
    (pow_ne_zero _ hs) h1

section Algebra

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] {t x : T}
  (h : Algebra.adjoin S {t, x} = ⊤)

include h

theorem Polynomial.exists_aeval_add_mul (a : T) : ∃ (g : S[X]) (b : T), a = aeval t g + x * b := by
  induction (h ▸ Algebra.mem_top : a ∈ Algebra.adjoin S {t, x}) using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | rfl
    · exact ⟨X, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | algebraMap c => exact ⟨C c, 0, by simp⟩
  | add a a' _ _ ha ha' =>
    obtain ⟨g, b, rfl⟩ := ha
    obtain ⟨g', b', rfl⟩ := ha'
    exact ⟨g + g', b + b', by rw [map_add]; ring⟩
  | mul a a' _ _ ha ha' =>
    obtain ⟨g, b, rfl⟩ := ha
    obtain ⟨g', b', rfl⟩ := ha'
    exact ⟨g * g', b * (aeval t g' + x * b') + aeval t g * b', by rw [map_mul]; ring⟩

theorem Polynomial.exists_aeval_add_mul_of_mem {p : Ideal S} {a : T}
    (ha : a ∈ p.map (algebraMap S T)) :
    ∃ g ∈ p.map (C : S →+* S[X]), ∃ b : T, a = aeval t g + x * b := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨c, hc, rfl⟩ := ha
    exact ⟨C c, Ideal.mem_map_of_mem _ hc, 0, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, by simp⟩
  | add a a' _ _ ha ha' =>
    obtain ⟨g, hg, b, rfl⟩ := ha
    obtain ⟨g', hg', b', rfl⟩ := ha'
    exact ⟨g + g', add_mem hg hg', b + b', by rw [map_add]; ring⟩
  | smul c a _ ha =>
    obtain ⟨g, hg, b, rfl⟩ := ha
    obtain ⟨g', b', rfl⟩ := exists_aeval_add_mul h c
    exact ⟨g' * g, Ideal.mul_mem_left _ _ hg, b' * (aeval t g + x * b) + aeval t g' * b, by
      rw [map_mul, smul_eq_mul]
      ring⟩

variable {Q : Type*} [AddCommGroup Q] [Module T Q] [Module.Finite T Q]

/-- Modules without support on a fibre. -/
theorem Module.exists_aeval_smul_eq (p : PrimeSpectrum S)
    (hp : ∀ q ∈ Module.support T Q, x ∈ q.asIdeal → q.comap (algebraMap S T) ≠ p) :
    ∃ s ∉ p.asIdeal, ∃ P : S[X], P - C s ∈ p.asIdeal.map C ∧
      ∃ r : T, ∀ y : Q, aeval t P • y = x • r • y := by
  obtain ⟨_, h1, s, hs, rfl⟩ : ∃ a ∈ (Module.annihilator T Q ⊔ Ideal.span {x} ⊔
      p.asIdeal.map (algebraMap S T) : Ideal T), a ∈ p.asIdeal.primeCompl.map (algebraMap S T) := by
    by_contra! h1
    obtain ⟨q, hq, hIq, hd⟩ := Ideal.exists_le_prime_disjoint (Module.annihilator T Q ⊔
      Ideal.span {x} ⊔ p.asIdeal.map (algebraMap S T)) (p.asIdeal.primeCompl.map (algebraMap S T))
      (Set.disjoint_left.2 h1)
    refine hp ⟨q, hq⟩ (Module.mem_support_iff_of_finite.2 (le_sup_left.trans
      (le_sup_left.trans hIq))) (hIq (le_sup_left (α := Ideal T) (le_sup_right (α := Ideal T)
        (Ideal.mem_span_singleton_self x)))) (PrimeSpectrum.ext (le_antisymm (fun s hs => ?_)
        (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans hIq))))
    by_contra h2
    exact Set.disjoint_left.1 hd hs ⟨s, h2, rfl⟩
  obtain ⟨_, h2, u, hu, h3⟩ := Submodule.mem_sup.1 h1
  obtain ⟨α, hα, _, h4, rfl⟩ := Submodule.mem_sup.1 h2
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 h4
  obtain ⟨g, hg, b, rfl⟩ := exists_aeval_add_mul_of_mem h hu
  refine ⟨s, hs, C s - g, ?_, r + b, fun y => ?_⟩
  · rw [sub_sub_cancel_left]
    exact neg_mem hg
  · rw [map_sub, aeval_C, show algebraMap S T s - aeval t g = α + x * (r + b) by
      linear_combination -h3, add_smul, Module.mem_annihilator.1 hα, zero_add, mul_smul]

end Algebra

/-- Polynomials in endomorphisms that correspond under a linear map. -/
theorem LinearMap.apply_aeval {S Q Q' : Type*} [CommRing S] [AddCommGroup Q] [Module S Q]
    [AddCommGroup Q'] [Module S Q'] {f : Q →ₗ[S] Q'} {a : Module.End S Q} {b : Module.End S Q'}
    (h : ∀ x, f (a x) = b (f x)) (P : S[X]) (x : Q) : f (aeval a P x) = aeval b P (f x) := by
  induction P using Polynomial.induction_on' with
  | add P P' hP hP' => simp only [map_add, LinearMap.add_apply, hP, hP']
  | monomial i c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      LinearMap.apply_end_pow h]

namespace LineSheaf

variable {S N₀ N₁ N : Type*} [CommRing S] [AddCommGroup N₀] [Module S N₀]
  [AddCommGroup N₁] [Module S N₁] [AddCommGroup N] [Module S N] (L : LineSheaf S N₀ N₁ N)
  {p : Ideal S} [p.IsPrime] {P₀ P₁ : S[X]} {s₀ s₁ : S}

/-- **Sheaves with empty fibre** over a point are zero near the point. -/
theorem exists_notMem_smul_eq_zero (hs₀ : s₀ ∉ p) (hP₀ : P₀ - C s₀ ∈ p.map C)
    (h₀ : aeval L.coord₀ P₀ = 0) (hs₁ : s₁ ∉ p) (hP₁ : P₁ - C s₁ ∈ p.map C)
    (h₁ : aeval L.coord₁ P₁ = 0) (x : N₀) : ∃ r ∉ p, r • x = 0 := by
  obtain ⟨j, b, hb⟩ := L.exists_res₁ (L.res₀ x)
  obtain ⟨d, hd⟩ : ∃ d, d = P₁.natDegree := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ i ∈ Finset.range (d + 1), monomial (d - i) (P₁.coeff i) := ⟨_, rfl⟩
  have h2 : L.res₀ (aeval L.coord₀ Q x) = (L.coord ^ (j + d)) (L.res₁ (aeval L.coord₁ P₁ b)) := by
    rw [hQ, aeval_eq_sum_range (p := P₁), ← hd, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
      map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : j + d = d - i + j + i := by
      have := Finset.mem_range.1 hi
      lia
    rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      L.res₀_pow_coord₀, LinearMap.smul_apply, map_smul, map_smul, hi, pow_add _ _ i,
      LinearEquiv.mul_apply, L.pow_coord_res₁, pow_add, LinearEquiv.mul_apply, hb]
  rw [h₁, LinearMap.zero_apply, map_zero, map_zero] at h2
  obtain ⟨i, hi⟩ := L.exists_coord₀ _ h2
  have hQd : Q.natDegree ≤ d := by
    rw [hQ]
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.sub_le _ _)
  have hQc : Q.coeff d = P₁.coeff 0 := by
    rw [hQ, finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      rw [coeff_monomial, if_neg]
      have := Finset.mem_range.1 hk
      lia
    · simp
  obtain ⟨r, hr, u, v, h3⟩ := exists_mul_add_mul_eq_C hs₀ hP₀ (Q := X ^ i * Q) (n := d + i)
    (natDegree_mul_le.trans (by
      have := natDegree_X_pow_le (R := S) i
      lia)) (by
    rw [coeff_X_pow_mul, hQc]
    have h4 := Ideal.mem_map_C_iff.1 hP₁ 0
    rw [coeff_sub, coeff_C_zero] at h4
    exact fun h5 => hs₁ (sub_sub_cancel _ s₁ ▸ sub_mem h5 h4))
  refine ⟨r, hr, ?_⟩
  have h4 := LinearMap.congr_fun (congrArg (aeval L.coord₀) h3) x
  rw [mul_comm P₀, mul_comm (X ^ i * Q), map_add, map_mul, map_mul, map_mul, h₀, mul_zero, zero_add,
    map_pow, aeval_X, Module.End.mul_apply, Module.End.mul_apply, hi, map_zero, aeval_C,
    Module.algebraMap_end_apply] at h4
  exact h4.symm


omit [p.IsPrime] in
/-- Polynomials that vanish on an automorphism of a module over a residue ring. -/
theorem exists_C_add_X_mul {τ : N ≃ₗ[S] N} (hp : ∀ c ∈ p, ∀ y : N, c • y = 0) {j : ℕ} {g : S[X]}
    (hj : g.coeff j ∉ p) (hg : aeval τ.toLinearMap g = 0) :
    ∃ s ∉ p, ∃ G, aeval τ.toLinearMap (C s + X * G) = 0 := by
  induction j generalizing g with
  | zero => exact ⟨_, hj, g.divX, by rw [add_comm, X_mul_divX_add]; exact hg⟩
  | succ j ih =>
    by_cases h : g.coeff 0 ∈ p
    · refine ih (g := g.divX) (by rwa [coeff_divX]) (LinearMap.ext fun y => τ.injective ?_)
      have h1 := LinearMap.congr_fun hg y
      rw [← X_mul_divX_add g, map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply,
        Module.algebraMap_end_apply, hp _ h, add_zero] at h1
      exact h1.trans (map_zero τ).symm
    · exact ⟨_, h, g.divX, by rw [add_comm, X_mul_divX_add]; exact hg⟩

namespace FormMap

variable {L : LineSheaf S N₀ N₁ N}
  (ξ : L.FormMap) (hξ : ∀ y, ξ.op (L.coord y) = L.coord (ξ.op y))
  {T₀ T₁ : Type*} [CommRing T₀] [Algebra S T₀] [Module T₀ N₀] [IsScalarTower S T₀ N₀]
  [CommRing T₁] [Algebra S T₁] [Module T₁ N₁] [IsScalarTower S T₁ N₁]
  [Module.Finite T₀ N₀] [Module.Finite T₁ N₁] {t₀ x₀ : T₀} {t₁ x₁ : T₁}
  (h₀ : Algebra.adjoin S {t₀, x₀} = ⊤) (ht₀ : ∀ y, L.coord₀ y = t₀ • y)
  (hx₀ : ∀ y, ξ.op₀ y = x₀ • y)
  (h₁ : Algebra.adjoin S {t₁, x₁} = ⊤) (ht₁ : ∀ y, L.coord₁ y = t₁ • y)
  (hx₁ : ∀ y, ξ.op₁ y = x₁ • y)

include hξ h₀ ht₀ hx₀ ht₁ hx₁

omit [Algebra S T₁] [IsScalarTower S T₁ N₁] [Module.Finite T₁ N₁] in
/-- **Finite fibres**: there is no cohomology in the top degree over a point where the support of
the sheaf meets the zero section in finitely many points. -/
theorem notMem_support_coker (p : PrimeSpectrum S) {g : S[X]} (hg : g ∉ p.asIdeal.map C) {a : T₀}
    (hga : aeval t₀ g + a * x₀ ∈ Module.annihilator T₀ N₀) :
    p ∉ Module.support S (N ⧸ LinearMap.range ξ.e) := by
  have h := ξ.isSymbol hξ ht₀ hx₀ ht₁ hx₁
  have := ξ.finite_coker hξ h₀ ht₀ hx₀ ht₁ hx₁
  intro hp
  have hp' : p ∈ Module.support S ((N ⧸ LinearMap.range ξ.e) ⧸
      (p.asIdeal • ⊤ : Submodule S (N ⧸ LinearMap.range ξ.e))) := by
    rw [Module.support_quotient]
    exact ⟨hp, (PrimeSpectrum.mem_zeroLocus _ _).2 subset_rfl⟩
  obtain ⟨m, hm⟩ := Module.mem_support_iff'.1 hp'
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ m
  obtain ⟨U, hU⟩ : ∃ U, U = LinearMap.range ξ.op ⊔ p.asIdeal • (⊤ : Submodule S N) := ⟨_, rfl⟩
  have hUτ : U.map L.coord.toLinearMap = U := by
    have h1 : L.coord.toLinearMap ∘ₗ ξ.op = ξ.op ∘ₗ L.coord.toLinearMap :=
      LinearMap.ext fun y => (hξ y).symm
    rw [hU, Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range,
      ← LinearMap.range_comp, h1, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  obtain ⟨τ, hτ⟩ : ∃ τ : (N ⧸ U) ≃ₗ[S] N ⧸ U, ∀ y, U.mkQ (L.coord.toLinearMap y) = τ (U.mkQ y) :=
    ⟨Submodule.Quotient.equiv U U L.coord hUτ, fun _ => rfl⟩
  have hP (P : S[X]) (b : N₀) :
      U.mkQ (L.res₀ (aeval L.coord₀ P b)) = aeval τ.toLinearMap P (U.mkQ (L.res₀ b)) :=
    LinearMap.apply_aeval (f := U.mkQ ∘ₗ L.res₀) (fun b => (congrArg _ (L.res₀_coord₀ b)).trans
      (hτ _)) P b
  have hk (k : ℕ) (y : N) : U.mkQ ((L.coord ^ k) y) = (τ ^ k) (U.mkQ y) :=
    LinearMap.apply_equiv_pow hτ k y
  obtain ⟨j, hj⟩ : ∃ j, g.coeff j ∉ p.asIdeal := by
    rw [Ideal.mem_map_C_iff] at hg
    push Not at hg
    exact hg
  obtain ⟨s, hs, G, hG⟩ := exists_C_add_X_mul (τ := τ) (p := p.asIdeal) (fun c hc y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact (Submodule.Quotient.mk_eq_zero _).2 (hU ▸ Submodule.mem_sup_right
      (Submodule.smul_mem_smul hc trivial))) hj (LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨k, b, hb⟩ := L.exists_res₀ y
    refine (τ ^ k).injective ?_
    rw [LinearMap.zero_apply, map_zero]
    refine (LinearMap.apply_aeval (f := (τ ^ k).toLinearMap) (a := τ.toLinearMap)
      (b := τ.toLinearMap) (fun y => DFunLike.congr_fun (Commute.pow_self τ k).eq y) g _).trans ?_
    rw [LinearEquiv.coe_coe, ← hk, ← hb, ← hP]
    refine (Submodule.Quotient.mk_eq_zero _).2 (hU ▸ Submodule.mem_sup_left ⟨L.res₀ (-a • b), ?_⟩)
    have h1 := Module.mem_annihilator.1 hga b
    rw [add_smul, add_eq_zero_iff_eq_neg, mul_comm, mul_smul, ← smul_neg, ← neg_smul, ← hx₀] at h1
    rw [← ξ.res₀_op₀, ← h1, show L.coord₀ = Algebra.lsmul S S N₀ t₀ from LinearMap.ext ht₀,
      aeval_algHom_apply]
    rfl)
  obtain ⟨k, b, hb⟩ := L.exists_res₀ y
  have h1 : U.mkQ (s ^ k • y) = U.mkQ (L.res₀ (aeval L.coord₀ ((-G) ^ k) b)) := by
    have h2 : aeval τ.toLinearMap (C (s ^ k)) = aeval τ.toLinearMap ((-G) ^ k * X ^ k) := by
      rw [map_add, add_eq_zero_iff_eq_neg, ← map_neg] at hG
      rw [map_pow C, map_pow, hG, ← map_pow]
      congr 1
      ring
    have h3 := LinearMap.congr_fun h2 (U.mkQ y)
    rw [aeval_C, Module.algebraMap_end_apply, map_mul, Module.End.mul_apply, map_pow (aeval _) X,
      aeval_X, Module.End.pow_apply] at h3
    rw [hP, hb, hk, map_smul, LinearEquiv.pow_apply]
    exact h3
  refine hm (s ^ k) (fun h2 => hs (p.isPrime.mem_of_pow_mem _ h2)) ?_
  have h2 (y : N) (hy : y ∈ LinearMap.range ξ.e) :
      (Submodule.mkQ (p.asIdeal • ⊤) ∘ₗ (LinearMap.range ξ.e).mkQ) y = 0 := by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply _ y, (Submodule.Quotient.mk_eq_zero _).2 hy,
      map_zero]
  have h3 : U ≤ LinearMap.ker (Submodule.mkQ (p.asIdeal • ⊤) ∘ₗ (LinearMap.range ξ.e).mkQ) := by
    rw [hU]
    refine sup_le ?_ (Submodule.smul_le.2 fun c hc y _ => ?_)
    · rintro _ ⟨c, rfl⟩
      exact h2 _ ⟨(0, 0, -c), by simp⟩
    · rw [LinearMap.mem_ker, map_smul]
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hc trivial)
  have h4 := h3 ((Submodule.Quotient.eq U).1 h1)
  rw [LinearMap.mem_ker, map_sub, h2 (L.res₀ _) ⟨(aeval L.coord₀ ((-G) ^ k) b, 0, 0), by
    rw [e_apply, map_zero, map_zero, map_zero, map_zero, sub_zero, add_zero]⟩, sub_zero] at h4
  rw [← map_smul, ← map_smul]
  exact h4

include h₁ in
/-- **Empty fibres**: there is no cohomology over a point where the support of the sheaf does not
meet the zero section. -/
theorem notMem_support_homology (p : PrimeSpectrum S)
    (hp₀ : ∀ q ∈ Module.support T₀ N₀, x₀ ∈ q.asIdeal → q.comap (algebraMap S T₀) ≠ p)
    (hp₁ : ∀ q ∈ Module.support T₁ N₁, x₁ ∈ q.asIdeal → q.comap (algebraMap S T₁) ≠ p) :
    p ∉ Module.support S (ξ.d.Homology ξ.e) := by
  have h := ξ.isSymbol hξ ht₀ hx₀ ht₁ hx₁
  obtain ⟨s₀, hs₀, P₀, hP₀, r₀, hr₀⟩ := Module.exists_aeval_smul_eq h₀ p hp₀
  obtain ⟨s₁, hs₁, P₁, hP₁, r₁, hr₁⟩ := Module.exists_aeval_smul_eq h₁ p hp₁
  have k₀ (y : N₀) : aeval L.coord₀ P₀ y = ξ.op₀ (r₀ • y) := by
    rw [hx₀, ← hr₀, show L.coord₀ = Algebra.lsmul S S N₀ t₀ from LinearMap.ext ht₀,
      aeval_algHom_apply]
    rfl
  have k₁ (y : N₁) : aeval L.coord₁ P₁ y = ξ.op₁ (r₁ • y) := by
    rw [hx₁, ← hr₁, show L.coord₁ = Algebra.lsmul S S N₁ t₁ from LinearMap.ext ht₁,
      aeval_algHom_apply]
    rfl
  have c₀ : aeval h.cokernel.coord₀ P₀ = 0 := LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact (LinearMap.apply_aeval (f := Submodule.mkQ _) (a := L.coord₀) (fun _ => rfl) P₀
      y).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, (k₀ y).symm⟩)
  have c₁ : aeval h.cokernel.coord₁ P₁ = 0 := LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    exact (LinearMap.apply_aeval (f := Submodule.mkQ _) (a := L.coord₁) (fun _ => rfl) P₁
      y).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ⟨_, (k₁ y).symm⟩)
  have e₀ : aeval h.kernel.coord₀ P₀ = 0 := LinearMap.ext fun y => Subtype.ext <| by
    refine (LinearMap.apply_aeval (f := Submodule.subtype _) (b := L.coord₀) (fun _ => rfl) P₀
      y).trans ((k₀ _).trans ?_)
    rw [hx₀, smul_comm, ← hx₀]
    exact (congrArg _ y.2).trans (smul_zero _)
  have e₁ : aeval h.kernel.coord₁ P₁ = 0 := LinearMap.ext fun y => Subtype.ext <| by
    refine (LinearMap.apply_aeval (f := Submodule.subtype _) (b := L.coord₁) (fun _ => rfl) P₁
      y).trans ((k₁ _).trans ?_)
    rw [hx₁, smul_comm, ← hx₁]
    exact (congrArg _ y.2).trans (smul_zero _)
  rw [Module.notMem_support_iff']
  intro z
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨r, hr, hra⟩ := h.cokernel.exists_notMem_smul_eq_zero hs₀ hP₀ c₀ hs₁ hP₁ c₁
    (Submodule.mkQ _ z.1)
  obtain ⟨r', hr', hrb⟩ := h.cokernel.flip.exists_notMem_smul_eq_zero hs₁ hP₁ c₁ hs₀ hP₀ c₀
    (Submodule.mkQ _ z.2.1)
  rw [← map_smul] at hra hrb
  obtain ⟨α, hα⟩ := (Submodule.Quotient.mk_eq_zero _).1 hra
  obtain ⟨β, hβ⟩ := (Submodule.Quotient.mk_eq_zero _).1 hrb
  have hc : (r * r') • z - ξ.d (r' • α, r • β) =
      (0, 0, (r * r') • z.2.2 - (L.res₀ (r' • α) - L.res₁ (r • β))) := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change (r * r') • z.1 - ξ.op₀ (r' • α) = 0
      rw [map_smul, hα, smul_smul, mul_comm, sub_self]
    · change (r * r') • z.2.1 - ξ.op₁ (r • β) = 0
      rw [map_smul, hβ, smul_smul, sub_self]
  have hc0 : ξ.op ((r * r') • z.2.2 - (L.res₀ (r' • α) - L.res₁ (r • β))) = 0 := by
    have h1 := congrArg ξ.e hc
    rw [map_sub, map_smul, show ξ.e z = 0 from hz, smul_zero, ← LinearMap.comp_apply, ξ.e_comp_d,
      LinearMap.zero_apply, sub_zero, e_apply, map_zero, map_zero, map_zero, map_zero, zero_add,
      zero_sub, eq_comm, neg_eq_zero] at h1
    exact h1
  obtain ⟨i, y, hy⟩ := h.kernel.exists_res₀ ⟨_, hc0⟩
  obtain ⟨r'', hr'', h2⟩ := h.kernel.exists_notMem_smul_eq_zero hs₀ hP₀ e₀ hs₁ hP₁ e₁ y
  have h3 : r'' • (⟨_, hc0⟩ : LinearMap.ker ξ.op) = 0 := (h.kernel.coord ^ i).injective (by
    rw [map_smul, ← hy, ← map_smul, h2, map_zero, map_zero])
  refine ⟨r'' * (r * r'), p.isPrime.mul_notMem hr'' (p.isPrime.mul_notMem hr hr'), ?_⟩
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨r'' • (r' • α, r • β), ?_⟩
  rw [map_smul, ← sub_eq_zero, ← neg_eq_zero, neg_sub]
  change (r'' * (r * r')) • z - r'' • ξ.d (r' • α, r • β) = 0
  rw [mul_smul, ← smul_sub, hc]
  exact Prod.ext (smul_zero _) (Prod.ext (smul_zero _) (congrArg Subtype.val h3))

end FormMap

end LineSheaf
