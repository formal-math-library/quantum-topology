import Canon.Lemmas.SeibergWitten.TorsionSide.TorsionMatchClosed

/-!
# The centred value of a surgery

A band of value `± t ^ b ∏ (t ^ l - 1)` is centred when twice its shift and the exponents add up
to minus its centre; its centred value is then `± ∏ (T ^ l - T ^ (-l))`.  Along centred chains the
centred value of a surgery times the factors of the cores and of the cable is, with no power of
`T`, the Conway polynomial of the cable times the value at the unknot.

* `SeibergWitten.TorsionSide.CablePath.IsCentred`: chains of centred bands.
* `SeibergWitten.TorsionSide.BraidExteriors.exists_centred_value_mul_eq_conwayPolynomial`: the
  formula.
* `SeibergWitten.TorsionSide.BraidExteriors.exists_coeff_value_eq_sum_of_surgery`: with the
  torsion, the value of a homology `S¹ × S²`.
-/

open GroupRing AddMonoidAlgebra
open scoped LaurentPolynomial

namespace SeibergWitten.TorsionSide

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}} {J : Valuation 𝒯}

/-- A product of `t ^ l - 1` read in `T` is `T ^ (∑ l)` times the product of the factors. -/
theorem doubleHom_listDenominator (l : List ℤ) :
    doubleHom (listDenominator l) =
      HahnSeries.single l.sum 1 * (l.map Centring.factor).prod := by
  induction l with
  | nil =>
    rw [show (listDenominator [] : AddMonoidAlgebra ℤ ℤ) = 1 from rfl, map_one]
    exact (mul_one _).symm
  | cons a l ih =>
    have h : (HahnSeries.single (2 * a) 1 - 1 : LaurentSeries ℤ) =
        HahnSeries.single a (1 : ℤ) * Centring.factor a := by
      simp only [Centring.factor, mul_sub, HahnSeries.single_mul_single, mul_one, two_mul,
        add_neg_cancel]
      rfl
    rw [listDenominator_cons, map_mul, map_sub, map_one, doubleHom_single, ih, h, List.sum_cons,
      List.map_cons, List.prod_cons, show HahnSeries.single (a + l.sum) (1 : ℤ) =
        HahnSeries.single a 1 * HahnSeries.single l.sum 1 by
          rw [HahnSeries.single_mul_single, mul_one]]
    ring

namespace CablePath

/-- Every band of the chain is centred. -/
def IsCentred (Z : Centring 𝒯) : ∀ {E M : 𝒯.Piece} {cE : 𝒯.H E →+ ℤ} {cM : 𝒯.H M →+ ℤ}
    {m : List ℤ}, CablePath J E cE M cM m → Prop
  | _, _, _, _, _, refl _ _ => True
  | _, _, _, _, _, snoc (P := P) (cN := cN) (k := k) f p _ b _ _ =>
    p.IsCentred Z ∧ Z.centre P (cN.comp (𝒯.incl₂ f)) + (2 * b + k.sum) = 0

/-- **Centred chains of gluings**: the centred value is multiplied by `±` the factors. -/
theorem exists_value_eq {Z : Centring 𝒯} {E M : 𝒯.Piece} {cE : 𝒯.H E →+ ℤ} {cM : 𝒯.H M →+ ℤ}
    {m : List ℤ} (p : CablePath J E cE M cM m) (h : 𝒯.IsAdmissible E cE) (hp : p.IsCentred Z) :
    ∃ σ : ℤˣ, Z.value J M cM =
      HahnSeries.single 0 (σ : ℤ) * ((m.map Centring.factor).prod * Z.value J E cE) := by
  induction p with
  | refl c =>
    exact ⟨1, by simp⟩
  | @snoc M P N cE cN m k f p hP b ε hb ih =>
    rw [IsCentred] at hp
    obtain ⟨hp', hcentre⟩ := hp
    obtain ⟨σ, hσ⟩ := ih h hp'
    refine ⟨𝒯.glueSign f * ε * σ, ?_⟩
    rw [Centring.value_of_glue f cN (p.exists_valueAlong_eq h).1 hP hb, hσ, map_mul,
      doubleHom_single, doubleHom_listDenominator, List.map_append, List.prod_append,
      Units.val_mul, Units.val_mul]
    have key : HahnSeries.single 0 (𝒯.glueSign f : ℤ) *
        (HahnSeries.single (Z.centre P (cN.comp (𝒯.incl₂ f))) (1 : ℤ) *
          (HahnSeries.single (2 * b) (ε : ℤ) * HahnSeries.single k.sum (1 : ℤ))) *
        HahnSeries.single 0 (σ : ℤ) =
        HahnSeries.single 0 ((𝒯.glueSign f : ℤ) * ε * σ) := by
      simp only [HahnSeries.single_mul_single, one_mul, mul_one, add_zero, hcentre]
    linear_combination ((k.map Centring.factor).prod * (m.map Centring.factor).prod *
      Z.value J _ cE) * key

end CablePath

namespace BraidExteriors

open Burau

variable (B : BraidExteriors J) {n : ℕ} (β : Braid.BraidGroup (n + 1)) {Z : Centring 𝒯}
  {L M : 𝒯.Piece} {c : 𝒯.H M →+ ℤ} {cable : List ℤ}

/-- **The centred value of a surgery**: with the normalisation of `B` at `β` centred by `Z` and a
centred cable, the centred value of `M` times the factors of the cores and of the cable is `±` the
Conway polynomial of `β` times the value at the unknot. -/
theorem exists_centred_value_mul_eq_conwayPolynomial
    (hc : B.centre ⟨n + 1, β⟩ = Z.centre (B.piece ⟨n + 1, β⟩) (B.cls ⟨n + 1, β⟩))
    (p : FillPath 𝒯 L M) (hL : 𝒯.IsAdmissible L (c.comp p.incl))
    (q : CablePath J L (c.comp p.incl) (B.piece ⟨n + 1, β⟩) (B.cls ⟨n + 1, β⟩) cable)
    (hq : q.IsCentred Z) :
    ∃ σ : ℤˣ, ((p.cores.map c ++ cable).map Centring.factor).prod * Z.value J M c =
      HahnSeries.single 0 (σ : ℤ) * (B.normalized ⟨1, 1⟩ *
        Polynomial.aeval (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 : LaurentSeries ℤ)
          (conwayPolynomial β)) := by
  obtain ⟨σ₁, h₁⟩ := Centring.exists_value_mul_eq (Z := Z) (J := J) p c hL
  obtain ⟨σ₂, h₂⟩ := q.exists_value_eq hL hq
  refine ⟨B.sign ⟨n + 1, β⟩ * (σ₂ * σ₁), ?_⟩
  have hn : B.normalized ⟨n + 1, β⟩ = HahnSeries.single 0 (B.sign ⟨n + 1, β⟩ : ℤ) *
      Z.value J (B.piece ⟨n + 1, β⟩) (B.cls ⟨n + 1, β⟩) := by
    rw [normalized, Centring.value, hc, ← mul_assoc, HahnSeries.single_mul_single, zero_add,
      mul_one]
  rw [← B.normalized_eq_mul_conwayPolynomial, hn, h₂, h₁, List.map_append, List.prod_append,
    List.map_map, show Centring.factor ∘ ⇑c = fun g => Centring.factor (c g) from rfl]
  have key : HahnSeries.single 0 ((B.sign ⟨n + 1, β⟩ * (σ₂ * σ₁) : ℤˣ) : ℤ) *
      (HahnSeries.single 0 (B.sign ⟨n + 1, β⟩ : ℤ) *
        (HahnSeries.single 0 (σ₂ : ℤ) * HahnSeries.single 0 (σ₁ : ℤ))) =
      (1 : LaurentSeries ℤ) := by
    simp only [HahnSeries.single_mul_single, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      add_zero]
    rfl
  linear_combination -((cable.map Centring.factor).prod *
    (p.cores.map fun g => Centring.factor (c g)).prod * Z.value J M c) * key

/-- **The value of a homology `S¹ × S²` from a surgery and the torsion**: the term of degree `j`
is `± ∑ k a_{k-j}`, with `a` the coefficients of the Alexander polynomial. -/
theorem exists_coeff_value_eq_sum_of_surgery
    (hc : B.centre ⟨n + 1, β⟩ = Z.centre (B.piece ⟨n + 1, β⟩) (B.cls ⟨n + 1, β⟩))
    (hc₁ : B.centre ⟨1, 1⟩ = Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) {b : ℤ} {ε : ℤˣ}
    (hsolid : seriesAction (single 1 1 - 1) (J.valueAlong (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩)) =
      ⇑(single b (ε : ℤ) : AddMonoidAlgebra ℤ ℤ).coeff)
    (hcentre : Z.centre (B.piece ⟨1, 1⟩) (B.cls ⟨1, 1⟩) + 2 * b = 1)
    (p : FillPath 𝒯 L M) (hL : 𝒯.IsAdmissible L (c.comp p.incl))
    (q : CablePath J L (c.comp p.incl) (B.piece ⟨n + 1, β⟩) (B.cls ⟨n + 1, β⟩) cable)
    (hq : q.IsCentred Z) (hcable₀ : ∀ l ∈ cable, l ≠ 0)
    {Δ : ℤ[T;T⁻¹]} (hΔ : LaurentPolynomial.invert Δ = Δ) (hΔ₀ : Δ ≠ 0)
    {K : Type*} [CommRing K] [IsDomain K] (θ : ℤ[T;T⁻¹] →+* K) (hθ : Function.Injective θ)
    {τA τL τM : K}
    (hA : ∃ (ε : ℤˣ) (k : ℤ), τA * (θ (LaurentPolynomial.T 1) - 1) =
      ((ε : ℤ) : K) * θ (LaurentPolynomial.T k) * θ (Burau.alexander β))
    (hcable : ∃ (ε : ℤˣ) (k : ℤ),
      τA = ((ε : ℤ) : K) * θ (LaurentPolynomial.T k) * θ (listDenominator cable) * τL)
    (hsurg : ∃ (ε : ℤˣ) (k : ℤ), τM * θ (listDenominator (p.cores.map c)) =
      ((ε : ℤ) : K) * θ (LaurentPolynomial.T k) * τL)
    (hτM : ∃ (ε : ℤˣ) (k : ℤ), τM * (θ (LaurentPolynomial.T 1) - 1) ^ 2 =
      ((ε : ℤ) : K) * θ (LaurentPolynomial.T k) * θ Δ) :
    ∃ σ : ℤˣ, ∀ j : ℤ, (Z.value J M c).coeff (2 * j) =
      σ * ∑ᶠ i : ℕ, (i : ℤ) * Δ.coeff ((i : ℤ) - j) := by
  obtain ⟨hM, hcores, -⟩ := p.exists_valueAlong_eq (J := J) c hL
  obtain ⟨σ, hX⟩ := B.exists_centred_value_mul_eq_conwayPolynomial β hc p hL q hq
  obtain ⟨ε₀, hN⟩ := B.exists_normalized_unknot_mul_factor_eq hc₁ hsolid hcentre
  refine Centring.exists_coeff_value_eq_sum_of_torsion hM θ hθ β (fun a ha => ?_) hΔ hΔ₀ hA hcable
    hsurg hτM hN hX
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    exact hcores g hg
  · exact hcable₀ a ha

end BraidExteriors

end SeibergWitten.TorsionSide
