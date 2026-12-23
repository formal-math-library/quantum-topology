import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Domain
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Graded
import Canon.Other.Proofs.Lemmas.Algebra.StandardFaces.Leading

/-!
# Threading between graded data

A linear map that sends each basis member to a non-zero multiple of the member at `N` times its
exponent, up to lower weight, is injective. If such a map is an algebra map from the part of class
zero of graded data on a commutative domain to the part of class zero of graded data on an
algebra, the algebra is a domain.
-/

noncomputable section

open Finset

namespace Canon.StandardFaces

variable {ι : Type*} {S : Shape ι} {k : Type*} [Field k]

namespace Data

/-- A linear map with leading terms at `N` times the exponents is injective. -/
theorem injective_of_leading {C A : Type*} [Ring C] [Algebra k C] [Ring A] [Algebra k A]
    (DC : Data S k C) (DA : Data S k A) {N : ℕ} [NeZero N] (Φ : C →ₗ[k] A)
    (h : ∀ s : S.L, ∃ u : k, u ≠ 0 ∧
      DA.deg (Φ (DC.basis s) - u • DA.basis ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2⟩) <
        ((N * S.weight s : ℕ) : WithBot ℕ)) :
    Function.Injective Φ := by
  classical
  refine (injective_iff_map_eq_zero Φ).2 fun c hc => ?_
  by_contra hne
  obtain ⟨z, hz, hzd⟩ := DC.exists_weight_eq_deg hne
  choose u hu hdeg using h
  let y : S.L := ⟨N • (z : ι → ℕ), S.nsmul_std N z z.2⟩
  have hterm : ∀ t, DC.basis.repr c t ≠ 0 → DA.basis.repr (Φ (DC.basis t)) y =
      if t = z then u t else 0 := by
    intro t ht
    have h0 : DA.basis.repr
        (Φ (DC.basis t) - u t • DA.basis ⟨N • (t : ι → ℕ), S.nsmul_std N t t.2⟩) y = 0 := by
      by_contra h'
      have hlt := (DA.le_deg h').trans_lt (hdeg t)
      have hle : S.weight t ≤ S.weight z := by exact_mod_cast (DC.le_deg ht).trans hzd.le
      refine absurd hlt (not_lt.2 (Nat.cast_le.2 ?_))
      rw [show S.weight y = N * S.weight z by simp only [y, map_nsmul, smul_eq_mul]]
      exact Nat.mul_le_mul_left N hle
    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, sub_eq_zero] at h0
    rw [h0, DA.basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with e₁ e₂ e₂
    · rw [mul_one]
    · refine absurd (Subtype.ext (funext fun i => ?_)) e₂
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_neZero N)
        (congrFun (congrArg Subtype.val e₁) i)
    · exact absurd (by subst e₂; rfl) e₁
    · rw [mul_zero]
  have hexp : DA.basis.repr (Φ c) y = DC.basis.repr c z * u z := by
    conv_lhs => rw [← DC.basis.linearCombination_repr c]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [sum_eq_single_of_mem z (Finsupp.mem_support_iff.2 hz) fun t ht htz => by
      rw [hterm t (Finsupp.mem_support_iff.1 ht), if_neg htz, mul_zero],
      hterm z hz, if_pos rfl]
  rw [hc, map_zero, Finsupp.zero_apply] at hexp
  exact mul_ne_zero hz (hu z) hexp.symm

variable {G : Type*} [AddCommGroup G] [Finite G] {cls : (ι → ℕ) →+ G} [Finite ι]

omit [Finite ι] in
/-- The basis of the part of class zero consists of the basis members of class zero. -/
lemma degreeZeroData_basis {B : Type*} [Ring B] [Algebra k B] {D : Data S k B}
    (hD : D.IsGraded cls) (s : (S.degreeZero cls).L) :
    ((degreeZeroData hD).basis s : B) = D.basis ⟨(s : ι → ℕ), s.2.1⟩ := by
  classical
  refine D.basis.repr.injective (Finsupp.ext fun t => ?_)
  have hs := basis_mem_degreeZero hD s
  rw [D.basis.repr_self]
  by_cases ht : cls t = 0
  · have h := degreeZeroData_repr hD ((degreeZeroData hD).basis s) ⟨(t : ι → ℕ), t.2, ht⟩
    rw [(degreeZeroData hD).basis.repr_self] at h
    rw [← h]
    rw [Finsupp.single_apply, Finsupp.single_apply]
    by_cases e : (s : ι → ℕ) = (t : ι → ℕ)
    · rw [if_pos (Subtype.ext e), if_pos (Subtype.ext e)]
    · rw [if_neg fun h => e (congrArg (fun x : S.L => (x : ι → ℕ)) h),
        if_neg fun h => e (congrArg (fun x : (S.degreeZero cls).L => (x : ι → ℕ)) h)]
  · rw [not_not.1 fun hne => ht (((degreeZeroData hD).basis s).2 t hne)]
    refine (Finsupp.single_eq_of_ne fun e => ht ?_).symm
    rw [e]
    exact s.2.2

/-- **Domain over a threaded part of class zero.** Graded data whose part of class zero is threaded
over that of a commutative domain with graded data of the same shape have no zero divisors; the
threading need not be central. -/
theorem isDomain_of_isGraded_threading {C A : Type*} [CommRing C] [IsDomain C] [Algebra k C]
    [Ring A] [Algebra k A] {DC : Data S k C} {DA : Data S k A} (hC : DC.IsGraded cls)
    (hA : DA.IsGraded cls) (N : ℕ) [NeZero N] (Φ : degreeZero hC →ₐ[k] A)
    (hzero : ∀ c, Φ c ∈ degreeZero hA)
    (hlead : ∀ s : (S.degreeZero cls).L, ∃ u : k, u ≠ 0 ∧
      DA.deg (Φ ⟨DC.basis ⟨s, s.2.1⟩, basis_mem_degreeZero hC s⟩ -
          u • DA.basis ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2.1⟩) <
        ((N * S.weight s : ℕ) : WithBot ℕ)) :
    IsDomain A := by
  let Ψ : degreeZero hC →ₐ[k] degreeZero hA := Φ.codRestrict _ hzero
  let : Module (degreeZero hC) (degreeZero hA) := Module.compHom _ Ψ.toRingHom
  have : IsScalarTower k (degreeZero hC) (degreeZero hA) := ⟨fun r c x => by
    show Ψ (r • c) * x = r • (Ψ c * x)
    rw [map_smul, smul_mul_assoc]⟩
  have : IsScalarTower (degreeZero hC) (degreeZero hA) (degreeZero hA) :=
    ⟨fun c x y => mul_assoc (Ψ c) x y⟩
  have hthr : IsThreading (degreeZeroData hC) (degreeZeroData hA) N := by
    intro s
    obtain ⟨u, hu, h⟩ := hlead s
    refine ⟨u, hu, ?_⟩
    rw [degreeZeroData_deg]
    refine lt_of_eq_of_lt (congrArg DA.deg ?_) h
    rw [Subalgebra.coe_sub, Subalgebra.coe_smul, degreeZeroData_basis hA,
      show ((RingHom.smulOneHom : degreeZero hC →+* degreeZero hA) ((degreeZeroData hC).basis s) :
          A) = (Ψ ((degreeZeroData hC).basis s) * 1 : degreeZero hA) from rfl, mul_one]
    exact congrArg (fun c => Φ c - _) (Subtype.ext (degreeZeroData_basis hC s))
  refine isDomain_of_isGraded hA fun F₀ hF₀ hd₀ x hx => ?_
  exact eq_zero_of_negligible hF₀ hd₀ hthr hx

omit [Finite ι] in
/-- An element of class zero is a combination of the basis members of class zero. -/
lemma mem_of_basis_mem_degreeZero {B V : Type*} [Ring B] [Algebra k B] [AddCommGroup V]
    [Module k V] {D : Data S k B} (hD : D.IsGraded cls) (T : B →ₗ[k] V) (W : Submodule k V)
    (h : ∀ s : (S.degreeZero cls).L, T (D.basis ⟨(s : ι → ℕ), s.2.1⟩) ∈ W) {x : B}
    (hx : x ∈ degreeZero hD) : T x ∈ W := by
  rw [← D.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine sum_mem fun t ht => ?_
  rw [map_smul]
  exact W.smul_mem _ (h ⟨t, t.2, hx t (Finsupp.mem_support_iff.1 ht)⟩)

/-- **Domain over a transferred part of class zero.** Let a linear map from a commutative domain
to an intermediate algebra be multiplicative on the part of class zero and send its basis members
there to non-zero multiples of the members at the same exponents. If a further algebra map takes
these members into class zero with leading members at `N` times the exponents, the last
algebra is a domain. -/
theorem isDomain_of_isGraded_transfer {C M A : Type*} [CommRing C] [IsDomain C] [Algebra k C]
    [Ring M] [Algebra k M] [Ring A] [Algebra k A] {DC : Data S k C} {DM : Data S k M}
    {DA : Data S k A} (hC : DC.IsGraded cls) (hA : DA.IsGraded cls) (N : ℕ) [NeZero N]
    (T : C →ₗ[k] M) (hT1 : T 1 = 1)
    (hTmul : ∀ x ∈ degreeZero hC, ∀ y ∈ degreeZero hC, T (x * y) = T x * T y)
    (hTb : ∀ s : (S.degreeZero cls).L, ∃ u : k, u ≠ 0 ∧
      T (DC.basis ⟨(s : ι → ℕ), s.2.1⟩) = u • DM.basis ⟨(s : ι → ℕ), s.2.1⟩)
    (Ch : M →ₐ[k] A)
    (hzero : ∀ s : (S.degreeZero cls).L, Ch (DM.basis ⟨(s : ι → ℕ), s.2.1⟩) ∈ degreeZero hA)
    (hlead : ∀ s : (S.degreeZero cls).L, ∃ u : k, u ≠ 0 ∧
      DA.deg (Ch (DM.basis ⟨(s : ι → ℕ), s.2.1⟩) -
          u • DA.basis ⟨N • (s : ι → ℕ), S.nsmul_std N s s.2.1⟩) <
        ((N * S.weight s : ℕ) : WithBot ℕ)) :
    IsDomain A := by
  let Φ : degreeZero hC →ₐ[k] A := AlgHom.ofLinearMap
    ((Ch.toLinearMap.comp T).comp (degreeZero hC).val.toLinearMap)
    (show Ch (T 1) = 1 by rw [hT1, map_one])
    fun x y => show Ch (T (x * y)) = Ch (T x) * Ch (T y) by rw [hTmul x x.2 y y.2, map_mul]
  have hΦ : ∀ c, Φ c = Ch.toLinearMap.comp T c := fun _ => rfl
  refine isDomain_of_isGraded_threading (hC := hC) (hA := hA) (N := N) (Φ := Φ)
    (hzero := fun c => ?_) (hlead := fun s => ?_)
  · rw [hΦ]
    refine mem_of_basis_mem_degreeZero hC _ (degreeZero hA).toSubmodule (fun s => ?_) c.2
    obtain ⟨u, -, hu⟩ := hTb s
    rw [LinearMap.comp_apply, hu, map_smul]
    exact Submodule.smul_mem _ _ (hzero s)
  · obtain ⟨v, hv, hvd⟩ := hlead s
    obtain ⟨u, hu, hub⟩ := hTb s
    refine ⟨u * v, mul_ne_zero hu hv, lt_of_le_of_lt ?_ hvd⟩
    rw [hΦ, LinearMap.comp_apply, hub, map_smul, mul_smul, ← smul_sub]
    exact DA.deg_smul_le _ _

end Data

end Canon.StandardFaces

end
