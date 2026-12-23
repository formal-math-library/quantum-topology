import Canon.NumberTheory.NumberField.IdeleGroup
import Canon.NumberTheory.ClassFieldTheory.Modulus

noncomputable section

open IsDedekindDomain HeightOneSpectrum Topology
open scoped RestrictedProduct nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- `W_m(p) = ℝ_{>0} ⊆ K_p^×` at a real prime `p`: the units positive under `K_p ≅ ℝ`.
Original citation: Milne (2020), Class Field Theory, p. 172.
See more: Sharifi, Algebraic Number Theory, Notation 10.5.1, Definition 10.5.2.
Catalogue: nt-con-wm-p-the-modulus-neighbourhood-of-1-at-a-prime-dividing-m. -/
def InfinitePlace.Completion.unitsPos {w : InfinitePlace K} (hw : w.IsReal) :
    Subgroup (w.Completion)ˣ where
  carrier := {a | 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (a : w.Completion)}
  one_mem' := by
    change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw ((1 : (w.Completion)ˣ) : _)
    rw [Units.val_one, map_one]; exact one_pos
  mul_mem' {a b} ha hb := by
    change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      ((a * b : (w.Completion)ˣ) : _)
    rw [Units.val_mul, map_mul]; exact mul_pos ha hb
  inv_mem' {a} ha := by
    change 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw ((a⁻¹ : (w.Completion)ˣ) : _)
    rw [Units.val_inv_eq_inv_val, map_inv₀]; exact inv_pos.2 ha

namespace Modulus

/-- `W_m(p) = U_p^{(m(p))} = 1 + p^{m(p)} O_p ⊆ K_p^×` at a finite prime `p` (for `p ∤ m`,
`U_p^{(0)} = U_p`): the `a` with `|a|_p = 1` and `ord_p(a - 1) ≥ m(p)`.
Original citation: Milne (2020), Class Field Theory, p. 172.
See more: Sharifi, Algebraic Number Theory, Notation 10.5.1, Definition 10.5.2.
Catalogue: nt-con-wm-p-the-modulus-neighbourhood-of-1-at-a-prime-dividing-m. -/
def localUnitsCongrOne (m : Modulus K) (v : HeightOneSpectrum (𝓞 K)) :
    Subgroup (v.adicCompletion K)ˣ where
  carrier := {a | Valued.v (a : v.adicCompletion K) = 1 ∧
    Valued.v ((a : v.adicCompletion K) - 1) ≤ WithZero.exp (-(m.finite v : ℤ))}
  one_mem' := ⟨by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [Units.val_mul, map_mul, ha.1, hb.1, one_mul], ?_⟩
    rw [Units.val_mul, show (a : v.adicCompletion K) * b - 1 = a * (b - 1) + (a - 1) by ring]
    exact Valuation.map_add_le _ (by rw [map_mul, ha.1, one_mul]; exact hb.2) ha.2
  inv_mem' {a} ha := by
    refine ⟨by rw [Units.val_inv_eq_inv_val, map_inv₀, ha.1, inv_one], ?_⟩
    rw [Units.val_inv_eq_inv_val, show (a : v.adicCompletion K)⁻¹ - 1 = (a : v.adicCompletion K)⁻¹ *
      (1 - a) by rw [mul_sub, mul_one, inv_mul_cancel₀ a.ne_zero], map_mul, map_inv₀, ha.1,
      inv_one, one_mul, Valuation.map_sub_swap]
    exact ha.2

/-- `I_m = {(a_p) ∈ I : a_p ∈ W_m(p) for all p ∣ m}`.
Original citation: Milne (2020), Class Field Theory, p. 172.
See more: Sharifi, Algebraic Number Theory, Notation 10.5.1, Definition 10.5.2.
Catalogue: nt-con-im-the-id-les-satisfying-the-modulus-congruence-at-primes-di. -/
def ideleCongrSubgroup (m : Modulus K) : Subgroup (IdeleGroup K) where
  carrier := {a | (∀ v, 0 < m.finite v → a.2.1 v ∈ m.localUnitsCongrOne v) ∧
    ∀ w (hw : w.IsReal), w ∈ m.infinite → a.1 w ∈ InfinitePlace.Completion.unitsPos hw}
  one_mem' := ⟨fun _ _ => one_mem _, fun _ _ _ => one_mem _⟩
  mul_mem' ha hb := ⟨fun v hv => mul_mem (ha.1 v hv) (hb.1 v hv),
    fun w hw h => mul_mem (ha.2 w hw h) (hb.2 w hw h)⟩
  inv_mem' ha := ⟨fun v hv => inv_mem (ha.1 v hv), fun w hw h => inv_mem (ha.2 w hw h)⟩

/-- `W_m = {a ∈ I_m : a_p ∈ U_p for all finite p ∤ m} = ∏_{p | ∞} K_p^× × ∏_{p ∣ m} W_m(p) ×
∏_{p ∤ m∞} U_p`.
Original citation: Milne (2020), Class Field Theory, p. 172.
See more: Sharifi, Algebraic Number Theory, Notation 10.5.1, Definition 10.5.2.
Catalogue: nt-con-wm-the-id-les-in-im-that-are-units-away-from-m. -/
def ideleUnitCongrSubgroup (m : Modulus K) : Subgroup (IdeleGroup K) :=
  m.ideleCongrSubgroup ⊓ IdeleGroup.supportedOn K m.finite.support

variable {S : Set (HeightOneSpectrum (𝓞 K))} {G : Type*} [Group G]

/-- `χ : I^S → G` admits the modulus `m`: `S(m) ⊆ S` and `χ(i(K_{m,1}) ∩ I^S) = 1`.
Original citation: Milne (2020), Class Field Theory, p. 173.
See more: Sharifi, Algebraic Number Theory, §7.4, Definition 7.4.7.
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
def IsModulusFor (m : Modulus K) (χ : idealsAwayFrom K S →* G) : Prop :=
  m.finiteSupport ⊆ S ∧ m.rayPrincipalIdeals.subgroupOf (idealsAwayFrom K S) ≤ χ.ker

end Modulus

variable {S : Set (HeightOneSpectrum (𝓞 K))} {G : Type*} [Group G]

/-- `χ : I^S → G` admits a modulus: some modulus `m` with `S(m) ⊆ S` has `χ(i(K_{m,1}) ∩ I^S) = 1`.
Original citation: Milne (2020), Class Field Theory, p. 173.
See more: Sharifi, Algebraic Number Theory, §7.4, Definition 7.4.7.
Catalogue: nt-def-homomorphism-admitting-a-modulus. -/
def AdmitsModulus (χ : idealsAwayFrom K S →* G) : Prop := ∃ m : Modulus K, m.IsModulusFor χ

/-- `χ : I^S → G` is admissible: for every neighbourhood `N` of `1` in `G` there are a modulus `m`
with `S(m) ⊆ S` and an `ε > 0` such that `χ((a)) ∈ N` for all `a ∈ K_{m,1}` with `(a) ∈ I^S` and
`|a - 1|_w < ε` at every infinite place `w`.
Original citation: Milne (2020), Class Field Theory, Remark 4.8.
See more: Sharifi, Algebraic Number Theory; Sutherland, 18.785 Number theory I (Fall 2021), Lecture
21.
Convention: the remark asks `χ((a)) ∈ N` for all of `K_{m,1}`, without `|a - 1|_w < ε`; its claims
hold with this condition only, which stands in Tate's Proposition 4.1, to which it refers.
Catalogue: nt-def-admissible-homomorphism-to-a-topological-abelian-group. -/
def IsAdmissibleHom [TopologicalSpace G] (χ : idealsAwayFrom K S →* G) : Prop :=
  ∀ N ∈ 𝓝 (1 : G), ∃ m : Modulus K, m.finiteSupport ⊆ S ∧ ∃ ε > 0, ∀ a ∈ m.unitsCongrOne,
    (∀ w : InfinitePlace K, w ((a : K) - 1) < ε) →
      ∀ h : toPrincipalIdeal (𝓞 K) K a ∈ idealsAwayFrom K S, χ ⟨_, h⟩ ∈ N

/-- The prime `p_v` as an invertible fractional ideal of `K`.
Original citation: Milne (2020), Class Field Theory, Remark 4.11.
See more: Sharifi, Algebraic Number Theory, §10.3, Definition 10.3.13.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
def primeIdealUnit (v : HeightOneSpectrum (𝓞 K)) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)

/-- The ideal of a finite idèle, `id(a) = ∏_v p_v^{ord_v(a_v)}`, `ord_v = -log ∘ v` for Mathlib's
multiplicative `v` (`v(π) = exp(-1)`).
Original citation: Milne (2020), Class Field Theory, Remark 4.11.
See more: Sharifi, Algebraic Number Theory, §10.3, Definition 10.3.13.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
def FiniteIdeleGroup.fractionalIdeal : FiniteIdeleGroup K →* (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  have hf (a : FiniteIdeleGroup K) : Function.HasFiniteMulSupport fun v =>
      primeIdealUnit v ^ (-WithZero.log (Valued.v (a.1 v : v.adicCompletion K))) :=
    (Filter.eventually_cofinite.1 a.2).subset fun v hv h => Function.mem_mulSupport.1 hv <| by
      rw [adicCompletionIntegers.mem_units_iff_valued_eq_one.1 h, WithZero.log_one, neg_zero,
        zpow_zero]
  { toFun a := ∏ᶠ v, primeIdealUnit v ^ (-WithZero.log (Valued.v (a.1 v : v.adicCompletion K)))
    map_one' := by
      show ∏ᶠ v : HeightOneSpectrum (𝓞 K), primeIdealUnit v ^
        (-WithZero.log (Valued.v ((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K))) = 1
      simp only [Units.val_one, map_one, WithZero.log_one, neg_zero, zpow_zero, finprod_one]
    map_mul' a b := by
      rw [← finprod_mul_distrib (hf a) (hf b)]
      refine finprod_congr fun v => ?_
      show primeIdealUnit v ^ (-WithZero.log (Valued.v (((a.1 v * b.1 v :
        (v.adicCompletion K)ˣ)) : v.adicCompletion K))) = _
      rw [Units.val_mul, map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 (a.1 v).ne_zero)
        ((Valuation.ne_zero_iff _).2 (b.1 v).ne_zero), neg_add, zpow_add] }

/-- The projection `C_n → C_m` for `m ∣ n`, induced by the inclusion `I^{S(n)} ⊆ I^{S(m)}`.
Original citation: Milne (2020), Class Field Theory, Remark 4.11.
See more: Sharifi, Algebraic Number Theory, §10.3, Definition 10.3.13.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
def Modulus.rayClassGroupMap {m n : Modulus K} (h : m ∣ n) : n.rayClassGroup →* m.rayClassGroup :=
  have hf : m.finite ≤ n.finite := (show _ ∧ m.infinite ⊆ n.infinite from h).1
  have hi : m.infinite ⊆ n.infinite := (show m.finite ≤ n.finite ∧ _ from h).2
  have hI : idealsAwayFrom K n.finiteSupport ≤ idealsAwayFrom K m.finiteSupport :=
    Subgroup.closure_mono fun _ ⟨v, hv, e⟩ =>
      ⟨v, fun hm => hv (Finset.mem_coe.2 (Finsupp.support_mono hf (Finset.mem_coe.1 hm))), e⟩
  have hK : n.unitsCongrOne ≤ m.unitsCongrOne := fun a ⟨ha, ha'⟩ =>
    ⟨fun v hv => (ha v (hv.trans_le (hf v))).trans (WithZero.exp_le_exp.2 (by
      have := hf v; omega)), fun w hw hm => ha' w hw (hi hm)⟩
  QuotientGroup.map _ _ (Subgroup.inclusion hI) fun _ hx => Subgroup.map_mono hK hx

variable (K) in
/-- The inverse limit `lim_m C_m` over the moduli ordered by divisibility: the compatible families.
Original citation: Milne (2020), Class Field Theory, Remark 4.11.
See more: Sharifi, Algebraic Number Theory, §10.3, Definition 10.3.13.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
def rayClassLimit : Subgroup (∀ m : Modulus K, m.rayClassGroup) where
  carrier := {x | ∀ ⦃m n : Modulus K⦄ (h : m ∣ n), Modulus.rayClassGroupMap h (x n) = x m}
  one_mem' _ _ _ := by simp only [Pi.one_apply, map_one]
  mul_mem' hx hy m n h := by simp only [Pi.mul_apply, map_mul, hx h, hy h]
  inv_mem' hx m n h := by simp only [Pi.inv_apply, map_inv, hx h]

variable (K) in
/-- The canonical `ψ : I → lim_m C_m`: its components `ψ_m : I → C_m` are continuous (`C_m`
discrete), kill `K^×`, and send `a` with `a_v = 1` for `v ∈ S(m) ∪ S_∞` to the class of `id(a)`.
Original citation: Milne (2020), Class Field Theory, Remark 4.11.
See more: Sharifi, Algebraic Number Theory, §10.3, Definition 10.3.13.
Catalogue: nt-con-the-canonical-homomorphism-i-lim-m-cm. -/
structure IdeleGroup.RayClassLimitHom where
  /-- The homomorphism `ψ = (ψ_m)_m`. -/
  toHom : IdeleGroup K →* rayClassLimit K
  /-- Each `ψ_m` is continuous for the discrete topology on `C_m`. -/
  isOpen_ker (m : Modulus K) : IsOpen {a | (toHom a).1 m = 1}
  /-- `ψ(K^×) = 1`. -/
  map_principal (x : Kˣ) : toHom (IdeleGroup.principal K x) = 1
  /-- `ψ_m(a) = [id(a)]` for `a_v = 1` at every `v ∈ S(m) ∪ S_∞`. -/
  map_of_trivialAt (m : Modulus K) (a : IdeleGroup K) (J : idealsAwayFrom K m.finiteSupport) :
    (∀ w, a.1 w = 1) → (∀ v ∈ m.finiteSupport, a.2.1 v = 1) →
      (J : (FractionalIdeal (𝓞 K)⁰ K)ˣ) = FiniteIdeleGroup.fractionalIdeal a.2 →
        (toHom a).1 m = (QuotientGroup.mk J : m.rayClassGroup)

end NumberField

end
