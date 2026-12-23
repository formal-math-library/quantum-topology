/-
Categorifications of the Verlinde ring of `SL_n`.
-/
import Canon.Lemmas.KazhdanWenzl.PieriScalar
import Canon.Lemmas.VerlindeSL.LevelZero
import Canon.Lemmas.VerlindeSL.AlcovePieri
import Canon.Lemmas.KazhdanWenzl.AlcoveBraidRel
import Canon.Lemmas.KazhdanWenzl.AlcoveHecke
import Canon.Lemmas.KazhdanWenzl.AlcoveLevelOne
import Canon.Lemmas.KazhdanWenzl.AlcoveLabels
import Canon.Lemmas.KazhdanWenzl.PieriCyclicType
import Canon.Lemmas.KazhdanWenzl.HeckeTwist
import Canon.Lemmas.TensorCat.GrothendieckEquivalence
import Canon.Lemmas.VerlindeSL.Rigid
import Canon.Lemmas.VerlindeSL.Semisimple
import Canon.Lemmas.VerlindeSL.VectorObject
import Canon.Lemmas.TensorCat.CategorificationIff

/-!
# Categorifications of the Verlinde ring of `SL_n`

Let `q` be a complex root of unity with `q ^ 2` of order `l ≥ n ≥ 2`. A fusion category `C`
whose Grothendieck ring is identified, simple classes to simple classes, with that of the
Verlinde category `VerlindeSL.Ver q n` is tensor equivalent to a Verlinde category
`VerlindeSL.Ver q' n` with the same based ring, with its associativity constraint twisted by a
3-cocycle on `ℤ/n`: `VerlindeSL.exists_isTensorEquivalent_twist_of_isCategorification`.

The proof follows Kazhdan and Wenzl. At level `l - n = 0` the ring is `ℤ` and both categories
are the category of vector spaces (`VerlindeSL.isTensorEquivalent_twist_of_level_zero`).
Otherwise the vector object of `Ver q n` has a Pieri system on the alcove diagrams
(`VerlindeSL.Ver.exists_alcovePieri`), which the isomorphism of based rings carries to an
object `X` of `C`. At level `1` the tensor powers of `X` and of the vector object have scalar
endomorphism algebras; at level at least `2` the projection of `X ⊗ X` onto the object of the
column with two cells satisfies the relation of the Hecke algebra with a parameter `q' ^ 2`
that is again a root of unity of order `l`, and the Hecke algebras map onto the endomorphism
algebras of the tensor powers of `X` with the same kernels as for the vector object of
`Ver q' n`. In both cases the two categories have equal Hecke data up to an `n`-th root of
unity, which a twist by a carry cocycle removes.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat QuantumGroup groupCohomology KazhdanWenzl

namespace VerlindeSL

/-- **Categorifications of the Verlinde ring of `SL_n`.** Let `n ≥ 2`, let `q` be a root of unity
with `q ^ 2` of order at least `n`, and let `C` be a fusion category over `ℂ` which, with an
isomorphism `i` from the Grothendieck ring of the Verlinde category `Ver q n`, is a
categorification of that ring based by the classes of the simple objects. Then `C` is tensor
equivalent to the Verlinde category of a root of unity `q'` with `q' ^ 2` of order at least `n`
and with the same based Grothendieck ring, with its associativity constraint twisted by a
normalized 3-cocycle on `ℤ/n`. -/
theorem exists_isTensorEquivalent_twist_of_isCategorification (n : ℕ) [NeZero n] (hn : 2 ≤ n) (q : ℂˣ)
    (hq : IsOfFinOrder q) (hℓ : n ≤ orderOf (q ^ 2)) (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C]
    (i : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing C)
    (hi : IsCategorification ℂ C (GrothendieckRing.simpleClasses (Ver q n).1) i) :
    ∃ q' : ℂˣ, IsOfFinOrder q' ∧ n ≤ orderOf (q' ^ 2) ∧
      (∃ e : GrothendieckRing (Ver q n).1 ≃+* GrothendieckRing (Ver q' n).1,
        IsBasedRingIso (GrothendieckRing.simpleClasses (Ver q n).1)
          (GrothendieckRing.simpleClasses (Ver q' n).1) e) ∧
      ∃ (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
        (hω : groupCohomology.IsNormalizedMulCocycle₃ ω),
        IsTensorEquivalent ℂ C ((grading q' n).Twist ω hω.1).1 := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hss : IsSemisimple C := hi.isSemisimple
  obtain ⟨l, hl⟩ : ∃ l, orderOf (q ^ 2) = l := ⟨_, rfl⟩
  rw [hl] at hℓ
  have h1 : (1 : ℂˣ) ^ n = 1 := one_pow n
  rcases hℓ.eq_or_lt with h0 | hnl
  · -- level `0`
    exact conclusion_of_isTensorEquivalent i hi.image_eq q hq (by rw [hl]; exact hℓ) 1 h1
      (isTensorEquivalent_twist_of_level_zero hn q (hl.trans h0.symm) C i hi _ _)
  have : IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by rw [hl]; exact hℓ)
  have : IsSemisimple (Ver q n).1 := Ver.isSemisimple
  obtain ⟨P₀, hP₀, hφ₀⟩ := Ver.exists_alcovePieri q n hn hl hnl
  obtain ⟨X, Q, hQ, -, -⟩ := hP₀.exists_of_ringEquiv i hi.image_eq
  have hpath := Alc.nonempty_pieriPath n l hn hnl
  have hX : 𝟙 (lpow X 1) ≠ 0 := by
    obtain ⟨p⟩ := hpath 1 (Alc.colLabel n l hnl (by omega))
    exact fun h => ((Q.id_lpow_eq_zero_iff 1).1 h).false ⟨_, p⟩
  have hzero : ∀ m m', ¬ m ≡ m' [MOD n] → ∀ f : lpow X m ⟶ lpow X m', f = 0 :=
    fun m m' hmm f => Q.hom_lpow_eq_zero_of_not_modEq n
      (fun {a a'} i i' g hne => by_contra fun hg => hne (hQ.level a a' i i' g hg)) f hmm
  have hret : ∀ S : C, Simple S → ∃ m, Nonempty (Retract S (lpow X m)) :=
    Q.exists_retract_lpow hpath hQ.exhaust
  rcases (Nat.succ_le_of_lt hnl).eq_or_lt with h1l | h2l
  · -- level `1`
    obtain rfl : l = n + 1 := h1l.symm
    have hzero' : ∀ m m', ¬ m ≡ m' [MOD n] →
        ∀ f : lpow (Ver.vectorObj q n) m ⟶ lpow (Ver.vectorObj q n) m', f = 0 :=
      fun m m' hmm f => P₀.hom_lpow_eq_zero_of_not_modEq n
        (fun {a a'} i i' g hne => by_contra fun hg => hne (hP₀.level a a' i i' g hg)) f hmm
    have hret' : ∀ S : (Ver q n).1, Simple S →
        ∃ m, Nonempty (Retract S (lpow (Ver.vectorObj q n) m)) :=
      P₀.exists_retract_lpow hpath hP₀.exhaust
    obtain ⟨φ, φ', hT, hT', hφ, hφ', hker, ν, ν', μ, μ', hν, hμ, hz, hz'⟩ :=
      PieriSystem.exists_heckeHom_of_alcove_level_one hn Q hQ P₀ hP₀ ((q : ℂ) ^ 2)
    have ht0 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
    have ht1 : 1 + (q : ℂ) ^ 2 ≠ 0 := by
      intro h
      have h2 : ((q ^ 2 : ℂˣ) : ℂ) ^ 2 = 1 := by
        rw [Units.val_pow_eq_pow_val]
        linear_combination ((q : ℂ) ^ 2 - 1) * h
      have h3 : (q ^ 2 : ℂˣ) ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h2)
      have h4 := orderOf_dvd_of_pow_eq_one h3
      rw [hl] at h4
      have := Nat.le_of_dvd (by norm_num) h4
      omega
    obtain ⟨ζ, hζ, hequiv⟩ := exists_isTensorEquivalent_carryTwist_of_hecke ht1 ht0 φ φ' hφ hφ'
      hT hT' hker hν hμ 1 hz hz' hzero hzero' hret hret' hX (grading q n)
      grading_component_vector
    exact conclusion_of_isTensorEquivalent i hi.image_eq q hq (by rw [hl]; omega) ζ hζ hequiv
  · -- level at least `2`
    have hl2 : n + 2 ≤ l := h2l
    obtain ⟨τ, hτ0, hbr, hprim⟩ := Q.exists_braidRel_of_alcove hn hl2
    obtain ⟨t, ht⟩ : ∃ t : ℂ, τ * (1 + t) ^ 2 = t := by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((1 - 2 * τ) ^ 2 - 4 * τ ^ 2)
      refine ⟨(1 - 2 * τ + s) / (2 * τ), ?_⟩
      field_simp
      linear_combination (-1 : ℂ) * hs
    have htp := hprim t ht
    have hl0 : 0 < l := by omega
    have ht0 : t ≠ 0 := htp.ne_zero hl0.ne'
    obtain ⟨q₀, hq₀⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 2) (by norm_num)
    have hq₀0 : q₀ ≠ 0 := by
      rintro rfl
      exact ht0 (by rw [← hq₀]; norm_num)
    obtain rfl : t = ((Units.mk0 q₀ hq₀0 : ℂˣ) : ℂ) ^ 2 := hq₀.symm
    set q' : ℂˣ := Units.mk0 q₀ hq₀0 with hq'
    have htp' : IsPrimitiveRoot (q' ^ 2) l := by
      rw [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val]
      exact htp
    have hl' : orderOf (q' ^ 2) = l := htp'.eq_orderOf.symm
    have hq'fin : IsOfFinOrder q' := by
      rw [isOfFinOrder_iff_pow_eq_one]
      exact ⟨2 * l, by omega, by rw [pow_mul, htp'.pow_eq_one]⟩
    have ht1 : 1 + (q' : ℂ) ^ 2 ≠ 0 := by
      intro h
      have h2 : ((q' : ℂ) ^ 2) ^ 2 = 1 := by linear_combination ((q' : ℂ) ^ 2 - 1) * h
      have h4 := htp.dvd_of_pow_eq_one 2 h2
      have := Nat.le_of_dvd (by norm_num) h4
      omega
    have : IsTensor ℂ (Ver q' n).1 := Ver.isTensor q' n hn (by rw [hl']; omega)
    have : IsSemisimple (Ver q' n).1 := Ver.isSemisimple
    obtain ⟨P', hP', hφ'ex⟩ := Ver.exists_alcovePieri q' n hn hl' hnl
    obtain ⟨φ', hT', hφ'⟩ := hφ'ex hl2
    have hzero' : ∀ m m', ¬ m ≡ m' [MOD n] →
        ∀ f : lpow (Ver.vectorObj q' n) m ⟶ lpow (Ver.vectorObj q' n) m', f = 0 :=
      fun m m' hmm f => P'.hom_lpow_eq_zero_of_not_modEq n
        (fun {a a'} i i' g hne => by_contra fun hg => hne (hP'.level a a' i i' g hg)) f hmm
    have hret' : ∀ S : (Ver q' n).1, Simple S →
        ∃ m, Nonempty (Retract S (lpow (Ver.vectorObj q' n) m)) :=
      P'.exists_retract_lpow hpath hP'.exhaust
    have hτ : τ = (q' : ℂ) ^ 2 / (1 + (q' : ℂ) ^ 2) ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 ht1)]
      exact ht
    rw [hτ] at hbr
    obtain ⟨φ, hT, hφ, hker, z, ν, ν', μ, μ', hν, hμ, hz, hz'⟩ :=
      Q.exists_heckeHom_of_alcove hn hl2 hQ.det P' hP'.det ht1 hbr φ' hT' hφ'
    obtain ⟨ζ, hζ, hequiv⟩ := exists_isTensorEquivalent_carryTwist_of_hecke ht1 ht0 φ φ' hφ hφ'
      hT hT' hker hν hμ z hz hz' hzero hzero' hret hret' hX (grading q' n)
      grading_component_vector
    exact conclusion_of_isTensorEquivalent i hi.image_eq q' hq'fin (by rw [hl']; omega) ζ hζ hequiv

end VerlindeSL
