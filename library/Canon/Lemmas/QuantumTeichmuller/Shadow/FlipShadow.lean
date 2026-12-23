/-
Transport of representations of Chekhov–Fock algebras along a diagonal exchange on a Farey set.
-/
import Canon.Lemmas.QuantumTeichmuller.CoordinateChange
import Canon.Lemmas.QuantumTeichmuller.InnerGenerators
import Canon.Lemmas.QuantumTorus.FractionField
import Canon.Lemmas.QuantumTorus.RootOfUnity.FlipRepresentation
import Canon.QuantumTeichmuller.ClusterSeed

/-!
# Transport of representations along a diagonal exchange

Let `T'` be obtained from `T` by a diagonal exchange in the edge `i`, let `κ ^ 2` be a primitive
root of unity of odd order `N` with `κ ^ N = 1`, and let a representation `ρ` of the Chekhov–Fock
algebra of `T` have enough central denominators and send `X h ^ N` to the non-zero scalars `x h`.
If the numbers `x'` are obtained from `x` by the coordinate change at `q = 1`, there is exactly
one representation of the algebra of `T'` that is compatible with `ρ` along the coordinate
change, and it sends `X' h ^ N` to `x' h` (Bonahon–Liu, Lemmas 27 and 29).

## Main results

* `FareySet.IdealTriangulation.IsCoordinateChange.exists_takesValue_flip`: the values of the
  images of the generators.
* `FareySet.IdealTriangulation.IsCoordinateChange.existsUnique_flip_compatible`: the transported
  representation and its shadow.
-/

open CentralFractionEval Skein Skein.QuantumTorus

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T T' : IdealTriangulation G p cusp ι} {i : ι}

omit [DecidableEq ι] in
/-- The edge form on the inner edges vanishes on the diagonal. -/
theorem edgeFormInner_self (T : IdealTriangulation G p cusp ι)
    (a : {j : ι // T.IsInnerEdge j} → ℤ) : T.edgeFormInner a a = 0 :=
  T.edgeForm_self _

omit [DecidableEq ι] in
/-- The edge form on the inner edges is antisymmetric. -/
theorem edgeFormInner_swap (T : IdealTriangulation G p cusp ι)
    (a b : {j : ι // T.IsInnerEdge j} → ℤ) : T.edgeFormInner b a = -T.edgeFormInner a b := by
  have h := T.edgeFormInner_self (a + b)
  simp only [map_add, AddMonoidHom.add_apply, edgeFormInner_self] at h
  omega

/-- The relation between two generators of the Chekhov–Fock algebra on the inner edges. -/
theorem gen_mul_gen {R : Type*} [CommRing R] (κ : Rˣ) (T : IdealTriangulation G p cusp ι)
    (h i : ι) (hh : T.IsInnerEdge h) (hi : T.IsInnerEdge i) :
    InnerChekhovFock.gen κ T h hh * InnerChekhovFock.gen κ T i hi =
      ((κ ^ (2 * T.adjacency h i) : Rˣ) : R) •
        (InnerChekhovFock.gen κ T i hi * InnerChekhovFock.gen κ T h hh) := by
  have h1 : T.adjacency h i - T.adjacency i h = 2 * T.adjacency h i := by
    rw [T.adjacency_antisymm i h]
    ring
  change e κ T.edgeFormInner (Pi.single ⟨h, hh⟩ 1) * e κ T.edgeFormInner (Pi.single ⟨i, hi⟩ 1) = _
  rw [e_mul_e_comm, edgeFormInner_apply, edgeFormInner_apply,
    innerExtend_single, innerExtend_single, edgeForm_single_single, edgeForm_single_single, h1]
  rfl

variable {k : Type*} [Field k] {κ : kˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra k κ ≃ₐ[k] T.InnerFractionAlgebra k κ}
  {B : Type*} [Ring B] [Nontrivial B] [Algebra k B] {ρ : T.InnerChekhovFock k κ →ₐ[k] B}
  {N : ℕ} {x x' : ι → k}

/-- The images of the generators of `T'` in the fraction algebra of `T` take invertible values,
whose `N`-th powers are the numbers `x'`. -/
theorem IsCoordinateChange.exists_takesValue_flip (hΘ : IsCoordinateChange κ Θ)
    (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    (hf : T.IsFlip T' i) (hρ : HasCentralDenominators ρ)
    (hx : ∀ (h : ι) (hh : T.IsInnerEdge h), ρ (InnerChekhovFock.gen κ T h hh) ^ N = x h • 1)
    (hx0 : ∀ h, T.IsInnerEdge h → x h ≠ 0) (hu : 1 + x i ≠ 0) (hxi : x' i = (x i)⁻¹)
    (hxh : ∀ h, T.IsInnerEdge h → h ≠ i →
      x' h * (1 + (x i)⁻¹) ^ T.cornerCount i h = x h * (1 + x i) ^ T.cornerCount h i)
    (l : {j : ι // T'.IsInnerEdge j}) :
    ∃ M : Bˣ, TakesValue
        (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
        (Θ T T' (T'.innerFractionGen κ l.1 l.2)) (M : B) ∧
      (M : B) ^ N = x' l.1 • 1 := by
  have := T.isFareyAction
  obtain ⟨h, hh'⟩ := l
  have hi : T.IsInnerEdge i := hf.isInnerEdge
  have hi' : T'.IsInnerEdge i := hf.symm.isInnerEdge
  have hh : T.IsInnerEdge h := (hf.isInnerEdge_iff h).2 hh'
  have hj : Function.Injective (toFractionField κ T.edgeFormInner) := toFractionField_injective
  obtain ⟨f1, f2⟩ := hΘ.2.2.2 T T' i hi hi' hf
  have hu0 := hx0 i hi
  by_cases hne : h = i
  · subst hne
    rw [f1, hxi]
    exact exists_takesValue_inv (j := toFractionField κ T.edgeFormInner) hN hj hρ (hx h hi) hu0
  obtain ⟨p1, p2, p3, p4⟩ := f2 h hh hh' hne
  obtain ⟨c1, c2, c3⟩ := hf.cornerCount_of_adjacency h
  have hadj : T.adjacency h i = (T.cornerCount h i : ℤ) - T.cornerCount i h := rfl
  have hrel := gen_mul_gen κ T h i hh hi
  have hxh' := hxh h hh hne
  have hxi' : 1 + (x i)⁻¹ ≠ 0 := by
    intro h0
    apply hu
    have : x i * (1 + (x i)⁻¹) = 0 := by rw [h0, mul_zero]
    rwa [mul_add, mul_one, mul_inv_cancel₀ hu0, add_comm] at this
  rcases lt_trichotomy 0 (T.adjacency h i) with hs | hs | hs
  · rw [c1 hs, pow_zero, mul_one] at hxh'
    have hn : T.adjacency h i = (T.cornerCount h i : ℤ) := by rw [hadj, c1 hs]; simp
    rw [p1 hs, hn, Int.toNat_natCast]
    rw [hn, show (2 : ℤ) * (T.cornerCount h i : ℤ) = ((2 * T.cornerCount h i : ℕ) : ℤ) by
      push_cast; ring, zpow_natCast, Units.val_pow_eq_pow_val] at hrel
    obtain ⟨M, hM, hMN⟩ := exists_takesValue_flipProduct_mul
      (j := toFractionField κ T.edgeFormInner) hκ hκN hN hrel (hx i hi) (hx h hh) hu (hx0 h hh)
    refine ⟨M, hM, ?_⟩
    rw [hMN, hxh', mul_comm]
  · by_cases hc : T.cornerCount i h = 0
    · rw [p3 hs.symm hc]
      obtain ⟨M, hM, hMN⟩ := exists_takesValue_self (j := toFractionField κ T.edgeFormInner) hN
        (hx h hh) (hx0 h hh)
      refine ⟨M, hM, ?_⟩
      have hc' : T.cornerCount h i = 0 := by omega
      rw [hc, hc', pow_zero, pow_zero, mul_one, mul_one] at hxh'
      rw [hMN, hxh']
    · rw [p4 hs.symm hc]
      rw [← hs, mul_zero, zpow_zero, Units.val_one, one_smul] at hrel
      obtain ⟨M, hM, hMN⟩ := exists_takesValue_mul (j := toFractionField κ T.edgeFormInner) hN
        (a := InnerChekhovFock.gen κ T i hi) (b := InnerChekhovFock.gen κ T h hh) hrel.symm
        (hx i hi) (hx h hh) hu0 (hx0 h hh)
      refine ⟨M, hM, ?_⟩
      have hc1 : T.cornerCount i h = 1 := (c3 hs.symm).resolve_left hc
      have hc' : T.cornerCount h i = 1 := by omega
      rw [hc1, hc', pow_one, pow_one] at hxh'
      have hmul : x h * (1 + x i) = x i * x h * (1 + (x i)⁻¹) := by field_simp; ring
      rw [hMN, mul_right_cancel₀ hxi' (hxh'.trans hmul)]
  · have hn : T.adjacency h i = -(T.cornerCount i h : ℤ) := c2 hs
    have hc' : T.cornerCount h i = 0 := by omega
    rw [hc', pow_zero, mul_one] at hxh'
    rw [p2 hs, hn, neg_neg, Int.toNat_natCast]
    set v : {j : ι // T.IsInnerEdge j} → ℤ := Pi.single ⟨i, hi⟩ 1 with hv
    have hinv1 : InnerChekhovFock.gen κ T i hi * e κ T.edgeFormInner (-v) = 1 := by
      change e κ T.edgeFormInner v * e κ T.edgeFormInner (-v) = 1
      rw [e_mul_e_neg, edgeFormInner_self, neg_zero, zpow_zero, Units.val_one, one_smul]
    have hinv2 : e κ T.edgeFormInner (-v) * InnerChekhovFock.gen κ T i hi = 1 := by
      change e κ T.edgeFormInner (-v) * e κ T.edgeFormInner v = 1
      rw [e_neg_mul_e, edgeFormInner_self, neg_zero, zpow_zero, Units.val_one, one_smul]
    have hrel' : InnerChekhovFock.gen κ T h hh * e κ T.edgeFormInner (-v) =
        (κ : k) ^ (2 * T.cornerCount i h) •
          (e κ T.edgeFormInner (-v) * InnerChekhovFock.gen κ T h hh) := by
      change e κ T.edgeFormInner (Pi.single ⟨h, hh⟩ 1) * e κ T.edgeFormInner (-v) =
        _ • (_ * e κ _ _)
      rw [e_mul_e_comm, map_neg, map_neg, AddMonoidHom.neg_apply, hv, edgeFormInner_apply,
        edgeFormInner_apply, innerExtend_single, innerExtend_single, edgeForm_single_single,
        edgeForm_single_single, T.adjacency_antisymm i h, hn,
        show -(-(T.cornerCount i h : ℤ)) - -(-(-(T.cornerCount i h : ℤ))) =
          ((2 * T.cornerCount i h : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, Units.val_pow_eq_pow_val]
    have hpow : ρ (e κ T.edgeFormInner (-v)) ^ N = (x i)⁻¹ • 1 := by
      have hc : Commute (ρ (InnerChekhovFock.gen κ T i hi)) (ρ (e κ T.edgeFormInner (-v))) := by
        rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hinv1, hinv2]
      have h1 := hc.mul_pow N
      rw [← map_mul, hinv1, map_one, one_pow, hx i hi, smul_mul_assoc, one_mul] at h1
      rw [h1, smul_smul, inv_mul_cancel₀ hu0, one_smul]
    obtain ⟨M, hM, hMN⟩ := exists_takesValue_inv_flipProduct_mul
      (j := toFractionField κ T.edgeFormInner) hκ hκN hN hj hρ hrel' hpow (hx h hh) hxi'
      (hx0 h hh)
    refine ⟨M, ?_, ?_⟩
    · have hK : toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (-v)) =
          (T.innerFractionGen κ i hi)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        change toFractionField κ T.edgeFormInner (e κ T.edgeFormInner (-v)) *
          toFractionField κ T.edgeFormInner (InnerChekhovFock.gen κ T i hi) = 1
        rw [← map_mul, hinv2, map_one]
      rw [hK] at hM
      exact hM
    · rw [hMN, ← hxh', inv_mul_eq_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hxi')]

/-- **Transport along a diagonal exchange.** There is exactly one representation of the
Chekhov–Fock algebra of `T'` whose value at every element is that of its image in the fraction
algebra of `T`; it sends `X h ^ N` to `x' h`. -/
theorem IsCoordinateChange.existsUnique_flip_compatible (hΘ : IsCoordinateChange κ Θ)
    (hκ : IsPrimitiveRoot ((κ : k) ^ 2) N) (hκN : (κ : k) ^ N = 1) (hN : Odd N)
    (hf : T.IsFlip T' i) (hρ : HasCentralDenominators ρ)
    (hx : ∀ (h : ι) (hh : T.IsInnerEdge h), ρ (InnerChekhovFock.gen κ T h hh) ^ N = x h • 1)
    (hx0 : ∀ h, T.IsInnerEdge h → x h ≠ 0) (hu : 1 + x i ≠ 0) (hxi : x' i = (x i)⁻¹)
    (hxh : ∀ h, T.IsInnerEdge h → h ≠ i →
      x' h * (1 + (x i)⁻¹) ^ T.cornerCount i h = x h * (1 + x i) ^ T.cornerCount h i) :
    (∃! ρ' : T'.InnerChekhovFock k κ →ₐ[k] B, ∀ a, TakesValue
        (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' a)) ∧
    ∀ ρ' : T'.InnerChekhovFock k κ →ₐ[k] B, (∀ a, TakesValue
        (K := T.InnerFractionAlgebra k κ) (toFractionField κ T.edgeFormInner) ρ
        (Θ T T' (toFractionField κ T'.edgeFormInner a)) (ρ' a)) →
      ∀ (h : ι) (hh : T'.IsInnerEdge h), ρ' (InnerChekhovFock.gen κ T' h hh) ^ N = x' h • 1 := by
  have hval := hΘ.exists_takesValue_flip hκ hκN hN hf hρ hx hx0 hu hxi hxh
  choose M hM hMN using hval
  have : Fintype {j : ι // T'.IsInnerEdge j} := Fintype.ofFinite _
  refine ⟨existsUnique_algHom_takesValue (j' := toFractionField κ T'.edgeFormInner)
    (fun a b => T'.edgeFormInner_swap a b) toFractionField_injective hρ (Θ T T').toAlgHom M hM,
    fun ρ' hρ' h hh => ?_⟩
  have h1 := (hρ' (InnerChekhovFock.gen κ T' h hh)).unique toFractionField_injective (hM ⟨h, hh⟩)
  rw [h1, hMN]

end IdealTriangulation

end FareySet
