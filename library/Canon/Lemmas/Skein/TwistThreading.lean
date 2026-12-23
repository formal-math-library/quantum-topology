/-
Twisting the framings of a link in three-space multiplies the brackets of its Chebyshev threadings
by powers of the twist eigenvalues.
-/
import Canon.Lemmas.Skein.CoreTwistChebyshev
import Canon.Lemmas.Skein.BlackboardCable
import Canon.Lemmas.Skein.KauffmanFraming
import Canon.Lemmas.LinkPoly.JonesAtOne
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.Diagram.ExistsCode

/-!
# Twists and the brackets of Chebyshev threadings

Adding `k i` full twists to the component `i` of a framed link of `ℝ³` multiplies the Kauffman
bracket of its threading by the Chebyshev polynomials `S_(j i)` by the product of the
`μ_(j i) ^ (k i)`, with `μ_e = (-1) ^ e A ^ (e (e + 2))`, over the Laurent polynomials with
integer coefficients, `A` being the variable.

The changes of framing of one component act by some power of `μ_e`, the same for all the colours
and all `e` (`Skein.exists_zpow_smul_thread_update_chebyshevS`).  The colours `X` show that this
power is the number of twists: the total framing changes by this number, and the bracket of a
link is not zero, its value at `A = 1` being a power of `-2` up to sign.

## Main results

* `LinkPoly.bracketAt_T_ne_zero`: the state sum of a diagram is not zero.
* `Skein.bracket_thread_twist_chebyshevS`: the twist formula.
-/

open Diagram Polynomial LaurentPolynomial
open scoped Manifold ContDiff

noncomputable section

/-- The Kauffman state sum of a diagram over the Laurent polynomials with integer coefficients is
not zero. -/
theorem LinkPoly.bracketAt_T_ne_zero (D : PD) : bracketAt (isUnit_T (R := ℤ) 1).unit D ≠ 0 := by
  intro h
  set ev : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (Int.castRingHom ℤ) 1 with hev
  have h1 : Units.map (ev : ℤ[T;T⁻¹] →* ℤ) (isUnit_T (R := ℤ) 1).unit = 1 := by
    refine Units.ext ?_
    rw [Units.coe_map, IsUnit.unit_spec]
    simp [hev]
  have h2 := congrArg ev h
  rw [map_bracketAt, h1, map_zero] at h2
  have h3 : bracketAt (1 : ℤˣ) D = ∑ s : D.State, (-2 : ℤ) ^ D.numCircles s := by
    unfold bracketAt
    refine Finset.sum_congr rfl fun s _ => ?_
    norm_num
  rw [h3, D.sum_neg_two_pow_numCircles] at h2
  simp at h2

namespace Skein

open KauffmanSphere

/-- The powers of `-A³` in the Laurent polynomials are distinct. -/
theorem neg_T_pow_three_zpow_injective :
    Function.Injective fun k : ℤ => ((-((isUnit_T (R := ℤ) 1).unit ^ 3)) ^ k : ℤ[T;T⁻¹]ˣ) := by
  intro a b h
  set ev : ℤ[T;T⁻¹] →+* ℚ :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2 two_ne_zero) with hev
  have hu : Units.map (ev : ℤ[T;T⁻¹] →* ℚ) (-((isUnit_T (R := ℤ) 1).unit ^ 3)) =
      Units.mk0 (-8) (by norm_num) := by
    refine Units.ext ?_
    rw [Units.coe_map, Units.val_neg, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_mk0]
    change ev (-(T 1) ^ 3) = -8
    simp [hev]
    norm_num
  have h1 := congrArg (fun u => ((Units.map (ev : ℤ[T;T⁻¹] →* ℚ) u : ℚˣ) : ℚ)) h
  simp only [map_zpow, hu, Units.val_zpow_eq_zpow_val, Units.val_mk0] at h1
  have h2 := congrArg abs h1
  simp only [abs_zpow, abs_neg, Nat.abs_ofNat] at h2
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 8) (by norm_num : (8 : ℚ) ≠ 1) h2

variable {n : ℕ}


/-- **Twists multiply the brackets of Chebyshev threadings.**  Adding `k i` full twists to the
component `i` of a framed link of `ℝ³` multiplies the bracket of the threading of `S_(j i)` along
its components, over the Laurent polynomials with `A` the variable, by the product of the
`((-1) ^ (j i) A ^ ((j i) (j i + 2))) ^ (k i)`. -/
theorem bracket_thread_twist_chebyshevS {A : ℤ[T;T⁻¹]ˣ}
    (hA : A = (isUnit_T (R := ℤ) 1).unit) (K : Knot.FramedLink E3 n) (k : Fin n → ℤ)
    (j : Fin n → ℕ) {w w' : ℝ} (hw : 0 < w) (hb : IsBandFamily 𝓘(ℝ, E3) (K.bandOfWidth w))
    (hw' : 0 < w') (hb' : IsBandFamily 𝓘(ℝ, E3) ((K.twist k).bandOfWidth w')) :
    SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A
        (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) ((K.twist k).bandOfWidth w')) =
      ((∏ i, ((-1) ^ (j i) * A ^ (j i * (j i + 2))) ^ (k i) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
        SkeinModule.bracket A (threadFamily (Manifold.Orientation.euclidean 3) A
          (fun i => Chebyshev.S ℤ[T;T⁻¹] (j i)) (K.bandOfWidth w)) := by
  classical
  set o := Manifold.Orientation.euclidean 3
  set Q : Fin n → (ℤ[T;T⁻¹])[X] := fun i => Chebyshev.S ℤ[T;T⁻¹] (j i) with hQ
  set μ : ℕ → ℤ[T;T⁻¹]ˣ := fun e => (-1) ^ e * A ^ (e * (e + 2)) with hμ
  set kS : Finset (Fin n) → Fin n → ℤ := fun S i => if i ∈ S then k i else 0 with hkS
  obtain ⟨P, oP, hP⟩ := PD.exists_isDiagramOf_link K.toLink
  suffices key : ∀ (S : Finset (Fin n)) (v : ℝ), 0 < v →
      IsBandFamily 𝓘(ℝ, E3) ((K.twist (kS S)).bandOfWidth v) →
      SkeinModule.bracket A (threadFamily o A Q ((K.twist (kS S)).bandOfWidth v)) =
        ((∏ i ∈ S, μ (j i) ^ k i : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) *
          SkeinModule.bracket A (threadFamily o A Q (K.bandOfWidth w)) by
    have e : kS Finset.univ = k := funext fun i => by simp [hkS]
    have h := key Finset.univ w' hw' (by rwa [e])
    rwa [e] at h
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro v hv hbv
    have e : kS ∅ = 0 := funext fun i => by simp [hkS]
    rw [e] at hbv ⊢
    rw [← K.isotopic_twist_zero.thread_bandOfWidth_eq o A hw hv hb hbv, Finset.prod_empty,
      Units.val_one, one_mul]
  | insert a S ha ih =>
    intro v hv hbv
    obtain ⟨ε, hε, hfam⟩ := (K.twist (kS S)).exists_pos_isBandFamily
    set u := min ε v with hu
    have hu0 : 0 < u := lt_min hε hv
    have hc := hfam u hu0 (min_le_left _ _)
    have hc' := (K.twist (kS (insert a S))).isBandFamily_bandOfWidth_of_le hu0 (min_le_right _ _)
      hbv
    -- the two families differ in the component `a` only
    have hne : ∀ i, i ≠ a → (K.twist (kS (insert a S))).bandOfWidth u i =
        (K.twist (kS S)).bandOfWidth u i := fun i hi => by
      funext p
      simp [Knot.FramedLink.bandOfWidth, Knot.FramedLink.twist_framing,
        Knot.FramedLink.twist_toLink, Knot.FramedLink.turnedField, hkS, hi]
    have hcore : ∀ s, (K.twist (kS (insert a S))).bandOfWidth u a (s, 0) =
        (K.twist (kS S)).bandOfWidth u a (s, 0) := fun s => by
      simp [Knot.FramedLink.bandOfWidth_zero_right, Knot.FramedLink.twist_toLink]
    obtain ⟨k₀, hk₀⟩ := exists_zpow_smul_thread_update_chebyshevS o finrank_euclideanSpace_fin
      A hc hc' a hne hcore
    -- the exponent is the number of twists added
    have hk : k₀ = k a := by
      have hupd : Function.update (fun _ : Fin n => (X : (ℤ[T;T⁻¹])[X])) a
          (Chebyshev.S ℤ[T;T⁻¹] ((1 : ℕ) : ℤ)) = fun _ => X := by simp
      have h1 := hk₀ (fun _ => X) 1
      rw [hupd, thread_X o A hc' _ (Knot.FramedLink.coe_bandLink _ u hc'),
        thread_X o A hc _ (Knot.FramedLink.coe_bandLink _ u hc)] at h1
      have h2 := congrArg (SkeinModule.bracket A) h1
      have hcode : ∀ (m : Fin n → ℤ) (h : IsBandFamily 𝓘(ℝ, E3) ((K.twist m).bandOfWidth u)),
          IsCode ((K.twist m).bandLink u h) P := fun m h => by
        refine ⟨_, (K.twist m).bandOfWidth u, h, oP, Knot.FramedLink.coe_bandLink _ u h, ?_⟩
        have hcoreL : coreLink ((K.twist m).bandOfWidth u) h = K.toLink :=
          Knot.Link.ext fun l t => by
            rw [coreLink_apply, Knot.FramedLink.bandOfWidth_zero_right,
              show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp]
            rfl
        rw [hcoreL]
        exact hP
      rw [map_smul, SkeinModule.bracket_mk, SkeinModule.bracket_mk,
        FramedLink.bracket_eq_of_isCode _ (hcode _ hc'),
        FramedLink.bracket_eq_of_isCode _ (hcode _ hc), smul_eq_mul, ← mul_assoc,
        K.framing_bandLink_twist _ hb hw hc' hu0, K.framing_bandLink_twist _ hb hw hc hu0,
        ← Units.val_mul, mul_left_inj' (hA ▸ LinkPoly.bracketAt_T_ne_zero P), Units.val_inj,
        pow_one, show (1 : ℕ) * (1 + 2) = 3 by rfl, neg_one_mul, ← zpow_add] at h2
      have hsum : ∑ i, kS (insert a S) i = ∑ i, kS S i + k a := by
        simp only [hkS, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_insert ha]
        ring
      rw [hA] at h2
      have h3 := neg_T_pow_three_zpow_injective h2
      rw [hsum] at h3
      linarith
    have h4 := hk₀ Q (j a)
    rw [hQ, Function.update_eq_self] at h4
    rw [(K.twist (kS (insert a S))).thread_bandOfWidth_eq o A hv hu0 hbv hc', h4, map_smul,
      ih u hu0 hc, smul_eq_mul, ← mul_assoc, ← Units.val_mul, Finset.prod_insert ha, hk]

end Skein
