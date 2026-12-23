/-
The values of the graphs of the Laplacian with a form at the first point of the edge.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.TwoVertexThree.Weights

/-!
# The values of the graphs of the Laplacian

Let every basis element of degree `p` be the dual element of one of degree `3 - p`, let `a` have
degree one and `b` degree three, and let a two-form `θ` stand at the first point of the edge.  With
both components of the interaction joined by the edge the terms cancel.  With the edge between
`A⁰` and `B₀` the two remaining places add up: the graphs of the Laplacian at the second order give
four times `∫ χ_a ∧ χ^b ∧ θ`.

## Main results

* `QuantisationTheory.BVBFV.TwoVertexThree.IsMirrored.sum_graphValue`: the four times.
* `QuantisationTheory.BVBFV.TwoVertexThree.IsMirrored.sum_coeff_feynmanState`: **the second order.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TwoVertexThree

open _root_.BVBFV

/-- The two orders of the monomials. -/
def order (o : Bool) : Fin 2 → Bool :=
  ![o, !o]

/-- The vertices of the leaves when the edge joins the third places, the vertices of the two
leaves of the Laplacian given. -/
def thirdPlaces (v : Fin 2 × Fin 2) : Fin 4 → Fin 2 :=
  ![v.1, v.2, v.2 + 1, v.1 + 1]

/-- The vertices of the leaves when the edge joins the first component, the vertex of `A⁰`
given. -/
def firstPlaces (o : Bool) (v : Fin 2) : Fin 4 → Fin 2 :=
  ![bif o then 1 else 0, bif o then 0 else 1, v, v + 1]

theorem injective_order : Function.Injective order := by
  decide +kernel

theorem exists_order_of_ne : ∀ τ : Fin 2 → Bool, τ 0 ≠ τ 1 → ∃ o, order o = τ := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
theorem filter_isValid_zero : ∀ o : Bool,
    Finset.univ.filter (IsValid (order o) 0) =
      (Finset.univ : Finset (Fin 2 × Fin 2)).image thirdPlaces := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
theorem filter_isValid_one : ∀ o : Bool,
    Finset.univ.filter (IsValid (order o) 1) =
      (Finset.univ : Finset (Fin 2)).image (firstPlaces o) := by
  decide +kernel

theorem injective_thirdPlaces : Function.Injective thirdPlaces := by
  decide +kernel

theorem injective_firstPlaces (o : Bool) : Function.Injective (firstPlaces o) := by
  revert o
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- The sign of the graphs with the leaves of the Laplacian at one vertex. -/
theorem graphSign_loop : ∀ (o : Bool) (p : Fin 4),
    graphSign (order o) 0 (thirdPlaces (if o then 1 else 0, if o then 1 else 0)) p 1 3 =
      (-1) ^ ((p : ℕ) + 1) := by
  decide +kernel

/-- A product of a form, a function and a two-form, in the opposite order. -/
theorem wedgeValue_reverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c : HomForm V) (hb : b.1 = 0) (hc : c.1 = 2) {N : ℕ} (w : Fin N → V) :
    wedgeValue [c, b, a] w = wedgeValue [a, b, c] w := by
  obtain ⟨q, b⟩ := b
  obtain ⟨q', c⟩ := c
  subst hb hc
  rw [wedgeValue_swap ⟨2, c⟩ ⟨0, b⟩ [a], wedgeValue_swap a ⟨0, b⟩ [⟨2, c⟩],
    wedgeValue_cons_scalar, wedgeValue_cons_scalar, wedgeValue_swap ⟨2, c⟩ a []]
  simp

variable {P : PolarisedManifold 2} {G : GaugeData 2 P.M P.N}

variable (G) in
/-- The value of a graph without the universal constants. -/
def graphValue (θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ) (ra rb : G.Res)
    (τ : Fin 2 → Bool) (i : Fin 2) (r : G.Res) (place : Fin 4 → Fin 2) : ℝ :=
  (((graphSign τ i place (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) : ℤ) : ℝ) *
    (productIntegral (vertexForms τ i place (leafForms G r ra rb) θ 0) *
      productIntegral (vertexForms τ i place (leafForms G r ra rb) θ 1))

variable {θ : (x : P.M) → TangentSpace (𝓡∂ (2 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ} {ra rb r : G.Res}
  [DecidableEq G.Res]

omit [DecidableEq G.Res] in
/-- The product in the opposite order. -/
theorem productIntegral_reverse (hrb : G.deg rb = 3) (a : G.Res) :
    productIntegral [⟨2, θ⟩, leafB G rb, leafA G a] =
      productIntegral [leafA G a, leafB G rb, ⟨2, θ⟩] := by
  refine congrArg (Manifold.integral (𝓡∂ (2 + 1)) P.orientation) (funext fun x => ?_)
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [wedgeForm_apply, wedgeForm_apply]
  exact wedgeValue_reverse _ _ _ (show 2 + 1 - G.deg rb = 0 by omega) rfl _

/-- Mirrored coordinates pair with each other to one. -/
structure IsMirrored (G : GaugeData 2 P.M P.N) [DecidableEq G.Res] (mirror : G.Res → G.Res) :
    Prop where
  involutive : ∀ r, mirror (mirror r) = r
  deg_add : ∀ r, G.deg (mirror r) + G.deg r = 3
  leafA_mirror : ∀ r, leafA G (mirror r) = leafB G r
  pairing : ∀ a b, productIntegral [leafA G a, leafB G b] = if a = b then 1 else 0

namespace IsMirrored

variable {mirror : G.Res → G.Res} (h : IsMirrored G mirror)
include h

theorem leafB_mirror (r : G.Res) : leafB G (mirror r) = leafA G r := by
  rw [← h.leafA_mirror, h.involutive]

/-- The signs of the degrees cancel. -/
theorem sum_sign : ∑ r, (-1 : ℝ) ^ G.deg r = 0 := by
  have hneg : ∀ r, (-1 : ℝ) ^ G.deg (mirror r) = -(-1 : ℝ) ^ G.deg r := fun r => by
    have e : (-1 : ℝ) ^ G.deg (mirror r) * (-1) ^ G.deg r = -1 := by
      rw [← pow_add, h.deg_add]; norm_num
    rcases neg_one_pow_eq_or ℝ (G.deg r) with e' | e' <;> rw [e'] at e ⊢ <;> linarith
  refine Finset.sum_involution (fun r _ => mirror r) (fun r _ => by rw [hneg]; ring)
    (fun r _ _ e => ?_) (fun r _ => Finset.mem_univ _) fun r _ => h.involutive r
  have := h.deg_add r
  rw [e] at this
  omega

/-- The edge between the third places: the two orders, term by term. -/
theorem sum_graphValue_zero (hra : G.deg ra = 1) (hrb : G.deg rb = 3) (hr : G.deg r ≤ 3)
    (o : Bool) :
    ∑ v, graphValue G θ ra rb (order o) 0 r (thirdPlaces v) =
      productIntegral [leafA G ra, leafB G rb, ⟨2, θ⟩] *
        (-(-1 : ℝ) ^ G.deg r - (if r = rb then 1 else 0) + if r = ra then 1 else 0) := by
  have hne : ra ≠ rb := fun e => by rw [e, hrb] at hra; omega
  have h0 : productIntegral [leafA G ra, leafB G rb] = 0 := by rw [h.pairing, if_neg hne]
  have hsame : productIntegral [leafA G r, leafB G r] = 1 := by rw [h.pairing, if_pos rfl]
  have hsign : (((graphSign (order o) 0 (thirdPlaces (if o then 1 else 0, if o then 1 else 0))
      (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) : ℤ) : ℝ) = -(-1 : ℝ) ^ G.deg r := by
    rw [hra, hrb]
    rw [show G.deg r = ((⟨G.deg r, by omega⟩ : Fin 4) : ℕ) from rfl, graphSign_loop, pow_succ]
    simp
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  cases o
  · rw [show graphValue G θ ra rb (order false) 0 r (thirdPlaces (0, 0)) =
        -(-1 : ℝ) ^ G.deg r * (productIntegral [leafA G r, leafB G r] *
          productIntegral [leafA G ra, leafB G rb, ⟨2, θ⟩]) from
        congrArg (· * _) hsign,
      show graphValue G θ ra rb (order false) 0 r (thirdPlaces (1, 1)) =
        _ * (productIntegral [leafA G ra, leafB G rb] *
          productIntegral [leafA G r, leafB G r, ⟨2, θ⟩]) from rfl,
      show graphValue G θ ra rb (order false) 0 r (thirdPlaces (0, 1)) =
        (((graphSign (order false) 0 (thirdPlaces (0, 1)) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [leafA G ra, leafB G r] *
          productIntegral [leafA G r, leafB G rb, ⟨2, θ⟩]) from rfl,
      show graphValue G θ ra rb (order false) 0 r (thirdPlaces (1, 0)) =
        (((graphSign (order false) 0 (thirdPlaces (1, 0)) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [leafA G r, leafB G rb] *
          productIntegral [leafA G ra, leafB G r, ⟨2, θ⟩]) from rfl,
      h0, hsame, h.pairing, h.pairing]
    by_cases hb : r = rb
    · simp only [hb, hra, hrb, if_pos, if_neg (Ne.symm hne), if_neg hne,
        show graphSign (order false) 0 (thirdPlaces (1, 0)) 3 1 3 = -1 from by decide +kernel]
      norm_num
    · by_cases ha : r = ra
      · simp only [ha, hra, hrb, if_pos, if_neg hne,
          show graphSign (order false) 0 (thirdPlaces (0, 1)) 1 1 3 = 1 from by decide +kernel]
        norm_num
        ring
      · rw [if_neg hb, if_neg ha, if_neg (Ne.symm ha)]
        ring
  · rw [show graphValue G θ ra rb (order true) 0 r (thirdPlaces (1, 1)) =
        -(-1 : ℝ) ^ G.deg r * (productIntegral [leafA G ra, leafB G rb, ⟨2, θ⟩] *
          productIntegral [leafA G r, leafB G r]) from congrArg (· * _) hsign,
      show graphValue G θ ra rb (order true) 0 r (thirdPlaces (0, 0)) =
        _ * (productIntegral [leafA G r, leafB G r, ⟨2, θ⟩] *
          productIntegral [leafA G ra, leafB G rb]) from rfl,
      show graphValue G θ ra rb (order true) 0 r (thirdPlaces (1, 0)) =
        (((graphSign (order true) 0 (thirdPlaces (1, 0)) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [leafA G r, leafB G rb, ⟨2, θ⟩] *
          productIntegral [leafA G ra, leafB G r]) from rfl,
      show graphValue G θ ra rb (order true) 0 r (thirdPlaces (0, 1)) =
        (((graphSign (order true) 0 (thirdPlaces (0, 1)) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [leafA G ra, leafB G r, ⟨2, θ⟩] *
          productIntegral [leafA G r, leafB G rb]) from rfl,
      h0, hsame, h.pairing, h.pairing]
    by_cases hb : r = rb
    · simp only [hb, hra, hrb, if_pos, if_neg (Ne.symm hne), if_neg hne,
        show graphSign (order true) 0 (thirdPlaces (0, 1)) 3 1 3 = -1 from by decide +kernel]
      norm_num
    · by_cases ha : r = ra
      · simp only [ha, hra, hrb, if_pos, if_neg hne,
          show graphSign (order true) 0 (thirdPlaces (1, 0)) 1 1 3 = 1 from by decide +kernel]
        norm_num
        ring
      · rw [if_neg hb, if_neg ha, if_neg (Ne.symm ha)]
        ring

/-- The edge between `A⁰` and `B₀`: the terms add. -/
theorem sum_graphValue_one (hra : G.deg ra = 1) (hrb : G.deg rb = 3) (o : Bool) :
    ∑ v, graphValue G θ ra rb (order o) 1 r (firstPlaces o v) =
      productIntegral [leafA G ra, leafB G rb, ⟨2, θ⟩] *
        ((if r = ra then 1 else 0) + if r = mirror ra then 1 else 0) := by
  have hmir : G.deg (mirror ra) = 2 := by have := h.deg_add ra; omega
  have hneq : ra ≠ mirror ra := fun e => by rw [← e, hra] at hmir; omega
  have hiff : ra = mirror r ↔ r = mirror ra := by
    constructor <;> intro e <;> rw [e, h.involutive]
  have hW : productIntegral [leafA G ra, leafA G r] = if ra = mirror r then 1 else 0 := by
    rw [← h.leafB_mirror r, h.pairing]
  have hU : productIntegral [⟨2, θ⟩, leafB G rb, leafB G r] =
      productIntegral [leafA G (mirror r), leafB G rb, ⟨2, θ⟩] := by
    rw [← h.leafA_mirror r, productIntegral_reverse hrb]
  rw [Fin.sum_univ_two]
  cases o
  · rw [show graphValue G θ ra rb (order false) 1 r (firstPlaces false 0) =
        (((graphSign (order false) 1 (firstPlaces false 0) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [leafA G ra, leafB G r] *
          productIntegral [⟨2, θ⟩, leafB G rb, leafA G r]) from rfl,
      show graphValue G θ ra rb (order false) 1 r (firstPlaces false 1) =
        (((graphSign (order false) 1 (firstPlaces false 1) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [⟨2, θ⟩, leafB G rb, leafB G r] *
          productIntegral [leafA G ra, leafA G r]) from rfl]
    rw [hW, hU, h.pairing, productIntegral_reverse hrb r]
    by_cases ha : r = ra
    · simp only [ha, hra, hrb, if_pos, if_neg hneq,
        show graphSign (order false) 1 (firstPlaces false 0) 1 1 3 = 1 from by decide +kernel]
      norm_num
    · by_cases hm : r = mirror ra
      · simp only [hm, hmir, hra, hrb, h.involutive, if_pos, if_neg (Ne.symm hneq), if_neg hneq,
          show graphSign (order false) 1 (firstPlaces false 1) 2 1 3 = 1 from by decide +kernel]
        norm_num
      · rw [if_neg (Ne.symm ha), if_neg (mt hiff.1 hm), if_neg ha, if_neg hm]
        ring
  · rw [show graphValue G θ ra rb (order true) 1 r (firstPlaces true 1) =
        (((graphSign (order true) 1 (firstPlaces true 1) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [⟨2, θ⟩, leafB G rb, leafA G r] *
          productIntegral [leafA G ra, leafB G r]) from rfl,
      show graphValue G θ ra rb (order true) 1 r (firstPlaces true 0) =
        (((graphSign (order true) 1 (firstPlaces true 0) (G.deg r) (G.deg ra) (G.deg rb) : ℤˣ) :
            ℤ) : ℝ) * (productIntegral [leafA G ra, leafA G r] *
          productIntegral [⟨2, θ⟩, leafB G rb, leafB G r]) from rfl]
    rw [hW, hU, h.pairing, productIntegral_reverse hrb r]
    by_cases ha : r = ra
    · simp only [ha, hra, hrb, if_pos, if_neg hneq,
        show graphSign (order true) 1 (firstPlaces true 1) 1 1 3 = 1 from by decide +kernel]
      norm_num
    · by_cases hm : r = mirror ra
      · simp only [hm, hmir, hra, hrb, h.involutive, if_pos, if_neg (Ne.symm hneq), if_neg hneq,
          show graphSign (order true) 1 (firstPlaces true 0) 2 1 3 = 1 from by decide +kernel]
        norm_num
      · rw [if_neg (Ne.symm ha), if_neg (mt hiff.1 hm), if_neg ha, if_neg hm]
        ring

/-- **Four times the product.** -/
theorem sum_graphValue (hdeg : ∀ r, G.deg r ≤ 3) (hra : G.deg ra = 1) (hrb : G.deg rb = 3) :
    ∑ i : Fin 2, ∑ r : G.Res, ∑ τ : Fin 2 → Bool, ∑ place ∈ Finset.univ.filter (IsValid τ i),
        graphValue G θ ra rb τ i r place =
      4 * productIntegral [leafA G ra, leafB G rb, ⟨2, θ⟩] := by
  have hτ : ∀ (i : Fin 2) (r : G.Res),
      ∑ τ : Fin 2 → Bool, ∑ place ∈ Finset.univ.filter (IsValid τ i),
          graphValue G θ ra rb τ i r place =
        ∑ o : Bool, ∑ place ∈ Finset.univ.filter (IsValid (order o) i),
          graphValue G θ ra rb (order o) i r place := fun i r =>
    (Fintype.sum_of_injective order injective_order _ _ (fun τ hτ =>
      Finset.sum_eq_zero fun place hp => absurd
        (exists_order_of_ne τ ((isValid_iff τ i place).1 (Finset.mem_filter.1 hp).2).1) hτ)
      fun _ => rfl).symm
  have himage : ∀ (o : Bool) (r : G.Res),
      ∑ place ∈ Finset.univ.image (firstPlaces o), graphValue G θ ra rb (order o) 1 r place =
        ∑ v, graphValue G θ ra rb (order o) 1 r (firstPlaces o v) := fun o r =>
    Finset.sum_image (injective_firstPlaces o).injOn
  simp only [hτ, Fin.sum_univ_two (f := fun i : Fin 2 => ∑ _r : G.Res, _),
    filter_isValid_zero, filter_isValid_one,
    Finset.sum_image injective_thirdPlaces.injOn, himage, h.sum_graphValue_zero hra hrb (hdeg _),
    h.sum_graphValue_one hra hrb, Fintype.sum_bool]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, h.sum_sign,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The second order of the Laplacian** at `z^{0,a}` and `z⁺_{0,b}`, before the signs of its
terms, for a form at the first point of the edge. -/
theorem sum_coeff_feynmanState (hincl : G.incl = P.incl)
    (hchi : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chi r))
    (hdual : ∀ r, Manifold.IsSmoothForm (𝓡∂ (2 + 1)) (G.chiDual r))
    (hθ : Manifold.IsSmoothForm (𝓡∂ (2 + 1)) θ) (heta : G.eta = firstPoint θ)
    (hsm : IsSmoothOnTwoPoints P G.eta) (hdeg : ∀ r, G.deg r ≤ 3) (hra : G.deg ra = 1)
    (hrb : G.deg rb = 3) :
    ∑ i : Fin 2, ∑ r : G.Res, PowerSeries.coeff 2 (feynmanState (interaction P.M) G P.orientation
        P.boundaryOrientation (testList G i r ra rb)) =
      hbarMonomial ((Nat.factorial 2 : ℂ)⁻¹ * (pairConstant * (pairSign 2 : ℂ) *
        ((4 * productIntegral [leafA G ra, leafB G rb, ⟨2, θ⟩] : ℝ) : ℂ))) (-1) := by
  have hterm : ∀ i r, PowerSeries.coeff 2 (feynmanState (interaction P.M) G P.orientation
      P.boundaryOrientation (testList G i r ra rb)) =
      ∑ τ : Fin 2 → Bool, ∑ place ∈ Finset.univ.filter (IsValid τ i),
        hbarMonomial ((Nat.factorial 2 : ℂ)⁻¹ * (pairConstant * (pairSign 2 : ℂ) *
          ((graphValue G θ ra rb τ i r place : ℝ) : ℂ))) (-1) := fun i r => by
    rw [coeff_feynmanState, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [sum_isGraph, Finset.smul_sum]
    refine Finset.sum_congr rfl fun place hp => ?_
    rw [graphWeight_firstPoint hincl hchi hdual hθ heta hsm (Finset.mem_filter.1 hp).2,
      smul_hbarMonomial]
    rfl
  simp only [hterm, ← hbarMonomial_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
    h.sum_graphValue hdeg hra hrb]

end IsMirrored

end QuantisationTheory.BVBFV.TwoVertexThree

end
