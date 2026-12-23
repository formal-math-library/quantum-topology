/-
The closure pairing on the relative Kauffman skein module of the cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Closure
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ClosureIsotopy
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ClosureRelations
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.MotionMap
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Outer
import Canon.Lemmas.Skein.Kauffman.OrientedValue
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.Diagram.CircleCard

/-!
# The closure pairing of the cylinder

Let `ξ` be `2n` framed points on the lateral surface of the cylinder and `c` an outer system of
type `m'`: rectangles outside the cylinder joining the framed points in pairs.  A relative link
whose rectangles are cones over the framed points near their ends is closed up by `c` to a framed
link of `ℝ³`, and the Kauffman polynomial of the closure depends only on the class of the
relative link in the relative Kauffman skein module divided by the relations removing a trivial
component.  This gives a linear form on that quotient, the pairing with `m'`.  Its value on a
link of rectangles of type `m` is a power of `a` times the value of a link diagram with at most
`n` components, and with `n` components exactly when `m = m'`.

Without framed points the closure of the empty link is empty; the form is then `1` on the empty
link and `(a + a⁻¹) x⁻¹ - 1` times the Kauffman polynomial on the other links.

## Main results

* `Skein.RelKauffmanCylinder.exists_kauffman_scaled`: the Kauffman polynomial of framed links
  of `ℝ³` multiplied by a constant and extended by `1` to the empty link.
* `Skein.RelKauffmanCylinder.exists_classFunction_closure`: a function of framed links which is
  constant on isotopy classes gives, through the closure, a function of isotopy classes of
  relative links.
* `Skein.RelKauffmanCylinder.exists_linearMap_of_classFunction`: a function of isotopy classes
  of relative links which satisfies the three relations gives a linear form on the quotient
  module.
* `Skein.RelKauffmanCylinder.exists_form`: the closure pairing.
-/

open scoped Manifold ContDiff Topology

open Set Diagram LinkPoly.KauffmanDescent

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-! ## The closure -/

/-- The closure of a coned relative link by an outer system is a framed link. -/
theorem exists_framedLink_closure {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ) (m' : Equiv.Perm (Fin (2 * n))) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') {c : Fin n → ℝ × ℝ → E3} (hc : IsOuterSystem ε' ξ m' c) {L : Set E3}
    (hL : IsConedLink ξ ε L) : ∃ K : FramedLink 𝓘(ℝ, E3) E3, (K : Set E3) = L ∪ arcSet c := by
  obtain ⟨k, m, b, a, h, ha, rfl⟩ := hL
  obtain ⟨N, B, hB, hBs, -⟩ := exists_closure ξ hξ m' hε hε' hc h ha
  exact ⟨⟨bandSet B, N, B, hB, rfl⟩, hBs⟩

/-- **The closure of isotopy classes.**  A function of framed links of `ℝ³` which is constant on
isotopy classes induces, through the closure by an outer system, a function of isotopy classes of
relative links of the cylinder: its value at a class is the value of the function at the closure
of any coned link of the class. -/
theorem exists_classFunction_closure {n : ℕ} (ξ : Fin (2 * n) → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    (m' : Equiv.Perm (Fin (2 * n))) {ε' : ℝ} (hε' : 0 < ε') {c : Fin n → ℝ × ℝ → E3}
    (hc : IsOuterSystem ε' ξ m' c) {X : Type*} (G : FramedLink 𝓘(ℝ, E3) E3 → X)
    (hG : ∀ K K' : FramedLink 𝓘(ℝ, E3) E3, K.IsotopicB K' → G K = G K') :
    ∃ Ψ : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ → X,
      ∀ (L₀ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) (L : Set E3) (ε : ℝ) (K : FramedLink 𝓘(ℝ, E3) E3),
        0 < ε → IsConedLink ξ ε L → Directed.RelBandIsotopic 𝓘(ℝ, E3) cyl ξ L₀.1 L →
        (K : Set E3) = L ∪ arcSet c → Ψ (Quot.mk _ L₀) = G K := by
  classical
  -- the value of `G` at the framed link swept out by the closure, when there is one
  obtain ⟨Ψ₀, hΨ₀⟩ : ∃ Ψ₀ : Set E3 → X, ∀ (L : Set E3) (K : FramedLink 𝓘(ℝ, E3) E3),
      (K : Set E3) = L ∪ arcSet c → Ψ₀ L = G K := by
    refine ⟨fun L => if h : ∃ K : FramedLink 𝓘(ℝ, E3) E3, (K : Set E3) = L ∪ arcSet c then
      G h.choose else G ∅, fun L K hK => ?_⟩
    have h : ∃ K : FramedLink 𝓘(ℝ, E3) E3, (K : Set E3) = L ∪ arcSet c := ⟨K, hK⟩
    show (if h : ∃ K : FramedLink 𝓘(ℝ, E3) E3, (K : Set E3) = L ∪ arcSet c then
      G h.choose else G ∅) = G K
    rw [dif_pos h]
    exact congrArg G (FramedLink.ext (h.choose_spec.trans hK.symm))
  have hstep : ∀ ε : ℝ, 0 < ε → ∀ L L' : Set E3, ConedStep ξ ε L L' → Ψ₀ L = Ψ₀ L' := by
    intro ε hε L L' h
    obtain ⟨hL, hL'⟩ := h.isConedLink
    obtain ⟨K, hK⟩ := exists_framedLink_closure ξ hξ m' hε hε' hc hL
    obtain ⟨K', hK'⟩ := exists_framedLink_closure ξ hξ m' hε hε' hc hL'
    rw [hΨ₀ L K hK, hΨ₀ L' K' hK']
    exact hG K K' (isotopic_closure ξ hξ m' hε hε' hc h hK hK')
  obtain ⟨Ψ, hΨ⟩ := exists_classFunction ξ hξ hside Ψ₀ hstep
  refine ⟨Ψ, fun L₀ L ε K hε hL hiso hK => ?_⟩
  have hq : (Quot.mk _ L₀ : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ) =
      Quot.mk _ (⟨L, hL.isRelLink⟩ : Directed.RelLink 𝓘(ℝ, E3) cyl ξ) :=
    Quot.sound (Relation.EqvGen.rel L₀ ⟨L, hL.isRelLink⟩ hiso)
  rw [hq, hΨ ⟨L, hL.isRelLink⟩ ε hε hL, hΨ₀ L K hK]

/-! ## The Kauffman polynomial with the empty link -/

/-- The diagram without crossings and without loops has no component, and its value is `1`. -/
theorem exists_value_eq_one {R : Type*} [CommRing R] (κ : R) (a : Rˣ) (z d : R) :
    ∃ P : PD, P.numComponentsB = 0 ∧ value κ a z d P = 1 := by
  have h0 : (⟨0, fun e => e.1.elim0, fun e => e.1.elim0, fun e => e.1.elim0,
      PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 0⟩ : PD).numComponentsB = 0 :=
    (PD.numComponents_eq_zero_iff _).2 ⟨rfl, rfl⟩
  refine ⟨⟨0, fun e => e.1.elim0, fun e => e.1.elim0, fun e => e.1.elim0,
    PD.overOfOdd (fun c => c.elim0), PD.overOfOdd_rot _, 0⟩, h0, ?_⟩
  rw [value_of_numCrossings_eq_zero κ a z d rfl, h0, pow_zero]

/-- **The Kauffman polynomial, multiplied by a constant and extended to the empty link.**  For
units `a`, `x` of a commutative ring, an orientation of `ℝ³` and a constant `c₀`, the function
which is `1` on the empty link and `c₀` times the Kauffman polynomial on the other framed links
is constant on isotopy classes and satisfies the Kauffman skein relation and the framing
relation; a trivial component added to a link multiplies it by `δ = (a + a⁻¹) x⁻¹ - 1`, provided
`c₀ = δ` if the link is empty; and its value on a link made of `N > 0` bands is `c₀` times a
power of `a` times the value of a link diagram with `N` components. -/
theorem exists_kauffman_scaled (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R]
    (a x : Rˣ) (c₀ : R) :
    ∃ G : FramedLink 𝓘(ℝ, E3) E3 → R,
      (∀ K K' : FramedLink 𝓘(ℝ, E3) E3, K.IsotopicB K' → G K = G K') ∧
      (∀ Kp Km K0 Ki : FramedLink 𝓘(ℝ, E3) E3, IsKauffmanQuadruple o Kp Km K0 Ki →
        G Kp + G Km = (x : R) * (G K0 + G Ki)) ∧
      (∀ K K' : FramedLink 𝓘(ℝ, E3) E3, IsFramingTwist o K K' → G K' = (a : R) * G K) ∧
      (∀ K K' : FramedLink 𝓘(ℝ, E3) E3,
        (K = ∅ → c₀ = ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) →
        IsTrivialUnion o K K' →
        G K' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * G K) ∧
      G ∅ = 1 ∧
      ∀ (K : FramedLink 𝓘(ℝ, E3) E3) (N : ℕ) (B : Fin N → ℝ × ℝ → E3),
        IsBandFamily 𝓘(ℝ, E3) B → (K : Set E3) = bandSet B → 0 < N →
        ∃ (P : PD) (e : ℤ), P.numComponentsB = N ∧
          G K = c₀ * (((a ^ e : Rˣ) : R) * value (-1) a (x : R)
            (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) P) := by
  classical
  obtain ⟨F, ⟨hiso, hknot, htwist, hquad⟩, hloop, hval⟩ :=
    KauffmanSphere.exists_kauffman_value o a x
  have hG : ∀ K : FramedLink 𝓘(ℝ, E3) E3, K ≠ ∅ →
      (fun K : FramedLink 𝓘(ℝ, E3) E3 => if K = ∅ then (1 : R) else c₀ * F K) K = c₀ * F K :=
    fun K hK => if_neg hK
  refine ⟨fun K => if K = ∅ then 1 else c₀ * F K, fun K K' h => ?_, fun Kp Km K0 Ki h => ?_,
    fun K K' h => ?_, fun K K' h₀ h => ?_, if_pos rfl, fun K N B hB hK hN => ?_⟩
  · by_cases hK : K = ∅
    · have hK' : K' = ∅ := h.eq_empty_iff.1 hK
      rw [hK, hK']
    · rw [hG K hK, hG K' fun hK' => hK (h.eq_empty_iff.2 hK'), hiso K K' h]
  · obtain ⟨hp, hm, h0, hi⟩ := h.coe_nonempty
    rw [hG Kp (FramedLink.ne_empty_of_coe_nonempty hp),
      hG Km (FramedLink.ne_empty_of_coe_nonempty hm),
      hG K0 (FramedLink.ne_empty_of_coe_nonempty h0),
      hG Ki (FramedLink.ne_empty_of_coe_nonempty hi)]
    linear_combination c₀ * hquad Kp Km K0 Ki h
  · obtain ⟨hK, hK'⟩ := h.coe_nonempty
    rw [hG K (FramedLink.ne_empty_of_coe_nonempty hK),
      hG K' (FramedLink.ne_empty_of_coe_nonempty hK'), htwist K K' h]
    ring
  · rw [hG K' (FramedLink.ne_empty_of_coe_nonempty h.nonempty)]
    by_cases hK : K = ∅
    · subst hK
      show c₀ * F K' = _ * (if (∅ : FramedLink 𝓘(ℝ, E3) E3) = ∅ then (1 : R) else c₀ * F ∅)
      rw [if_pos rfl, hknot K' (isTrivialUnion_empty_iff.1 h), mul_one, mul_one]
      exact h₀ rfl
    · rw [hG K hK, hloop K K' hK h]
      ring
  · have hK0 : K ≠ ∅ := fun h =>
      hN.ne' ((bandSet_eq_empty_iff B).1 (hK.symm.trans ((FramedLink.eq_empty_iff K).1 h)))
    obtain ⟨P, e, hP, hF⟩ := hval K N B hB hK hN
    exact ⟨P, e, hP, by rw [hG K hK0, hF]⟩

/-! ## Linear forms on the quotient module -/

/-- **Linear forms from functions of classes.**  A function of isotopy classes of relative links
of the cylinder which satisfies the Kauffman skein relation, the framing relation and the
relation removing a trivial component induces a linear form on the relative Kauffman skein module
divided by the relations removing a trivial component. -/
theorem exists_linearMap_of_classFunction (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*}
    [CommRing R] (a x : Rˣ) {k : ℕ} (ξ : Fin k → ℝ → E3)
    (Ψ : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ → R)
    (hquad : ∀ Lp Lm L0 Li : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelKauffmanQuadruple o cyl ξ Lp.1 Lm.1 L0.1 Li.1 →
      Ψ (Quot.mk _ Lp) + Ψ (Quot.mk _ Lm) = (x : R) * (Ψ (Quot.mk _ L0) + Ψ (Quot.mk _ Li)))
    (htwist : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelFramingTwist o cyl ξ L.1 L'.1 →
      Ψ (Quot.mk _ L') = (a : R) * Ψ (Quot.mk _ L))
    (hunion : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelTrivialUnion o cyl ξ L.1 L'.1 →
      Ψ (Quot.mk _ L') =
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * Ψ (Quot.mk _ L)) :
    ∃ φ : (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R] R,
      ∀ L : Directed.RelLink 𝓘(ℝ, E3) cyl ξ, φ (qmk o ξ a x L) = Ψ (Quot.mk _ L) := by
  have hs : ∀ c : Directed.RelLinkClass 𝓘(ℝ, E3) cyl ξ,
      Finsupp.linearCombination R Ψ (Finsupp.single c 1) = Ψ c := fun c => by
    rw [Finsupp.linearCombination_single, one_smul]
  have hker : Submodule.span R (Directed.relKauffmanRelators o cyl ξ R a x) ≤
      LinearMap.ker (Finsupp.linearCombination R Ψ) := by
    rw [Submodule.span_le]
    rintro r (⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩ | ⟨L, T, -, h, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul, map_add, hs, hs, hs,
        hs, hquad Lp Lm L0 Li h, smul_eq_mul, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hs, hs, htwist L L' h,
        smul_eq_mul, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, map_smul, hs, hs, hunion L T h,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, Directed.RelKauffmanSkeinModule.mul_trivialFactor,
        sub_self]
  obtain ⟨φ₁, hφ₁⟩ : ∃ φ₁ : Directed.RelKauffmanSkeinModule o cyl ξ R a x →ₗ[R] R,
      ∀ L : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
        φ₁ (Directed.RelKauffmanSkeinModule.mk o cyl ξ R a x L) = Ψ (Quot.mk _ L) :=
    ⟨(Submodule.span R (Directed.relKauffmanRelators o cyl ξ R a x)).liftQ
      (Finsupp.linearCombination R Ψ) hker, fun L => hs _⟩
  have hker₂ : Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x ≤
      LinearMap.ker φ₁ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨L, L', h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hφ₁, hφ₁, hunion L L' h,
      smul_eq_mul, sub_self]
  exact ⟨(Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x).liftQ φ₁ hker₂,
    fun L => hφ₁ L⟩

/-! ## The closure pairing -/

/-- **The closure pairing.**  For `2n` framed points on the lateral surface of the
cylinder and a matching `m'` of them realised by a link of rectangles there is a linear form on
the relative Kauffman skein module divided by the relations removing a trivial component whose
value on every link of rectangles, of type `m` say, is a power of `a` times the value of a link
diagram with at most `n` components, with exactly `n` components if and only if `m = m'`, and
with at least one component unless `n = 0`.  The form is the Kauffman polynomial of the closure
of a coned relative link by an outer system of type `m'`; without framed points it is `1` on the
empty link and `(a + a⁻¹) x⁻¹ - 1` times the Kauffman polynomial on the others. -/
theorem exists_form (o : Manifold.Orientation 𝓘(ℝ, E3) E3) {R : Type*} [CommRing R] (a x : Rˣ)
    (n : ℕ) (ξ : Fin (2 * n) → ℝ → E3) (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1) (m' : Matching n)
    (hex : ∃ L : Set E3, IsMatched ξ m'.1 L) :
    ∃ φ : (Directed.RelKauffmanSkeinModule o cyl ξ R a x ⧸
        Directed.RelKauffmanSkeinModule.trivialComponentRelations o cyl ξ R a x) →ₗ[R] R,
      ∀ (m : Matching n) (L : Directed.RelLink 𝓘(ℝ, E3) cyl ξ), IsMatched ξ m.1 L.1 →
        ∃ (P : PD) (e : ℤ),
          φ (qmk o ξ a x L) =
              ((a ^ e : Rˣ) : R) * value (-1) a (x : R)
                (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) P ∧
          P.numComponentsB ≤ n ∧ (P.numComponentsB = n ↔ m = m') ∧
          (0 < n → 0 < P.numComponentsB) := by
  classical
  obtain ⟨ε', c, hε', hc⟩ := exists_isOuterSystem ξ hξ hside m' hex
  obtain ⟨G, hGiso, hGquad, hGtwist, hGunion, hGempty, hGval⟩ := exists_kauffman_scaled o a x
    (if n = 0 then ((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1 else 1)
  obtain ⟨Ψ, hΨ⟩ := exists_classFunction_closure ξ hξ hside m'.1 hε' hc G hGiso
  -- a closure is empty only if there are no framed points
  have hzero : ∀ (L : Set E3) (K : FramedLink 𝓘(ℝ, E3) E3), (K : Set E3) = L ∪ arcSet c →
      K = ∅ → n = 0 := by
    intro L K hK hK0
    by_contra hn
    have hmem : c ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ (K : Set E3) := by
      rw [hK]
      exact Or.inr ⟨⟨0, Nat.pos_of_ne_zero hn⟩, 0, 0, le_rfl, zero_le_one, by simp, rfl⟩
    rw [(FramedLink.eq_empty_iff K).1 hK0] at hmem
    exact hmem
  -- the Kauffman skein relation
  have hquad : ∀ Lp Lm L0 Li : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelKauffmanQuadruple o cyl ξ Lp.1 Lm.1 L0.1 Li.1 →
      Ψ (Quot.mk _ Lp) + Ψ (Quot.mk _ Lm) =
        (x : R) * (Ψ (Quot.mk _ L0) + Ψ (Quot.mk _ Li)) := by
    intro Lp Lm L0 Li h
    obtain ⟨ε, Lp', Lm', L0', Li', hε, hQ, hip, him, hi0, hii⟩ :=
      exists_isConedQuadruple o ξ hξ hside h
    obtain ⟨hcp, hcm, hc0, hci⟩ := hQ.isConedLink
    obtain ⟨Kp, hKp⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hcp
    obtain ⟨Km, hKm⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hcm
    obtain ⟨K0, hK0⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hc0
    obtain ⟨Ki, hKi⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hci
    rw [hΨ Lp Lp' ε Kp hε hcp hip hKp, hΨ Lm Lm' ε Km hε hcm him hKm,
      hΨ L0 L0' ε K0 hε hc0 hi0 hK0, hΨ Li Li' ε Ki hε hci hii hKi]
    exact hGquad Kp Km K0 Ki
      (isKauffmanQuadruple_closure o ξ hξ m'.1 hε hε' hc hQ hKp hKm hK0 hKi)
  -- the framing relation
  have htwist : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelFramingTwist o cyl ξ L.1 L'.1 →
      Ψ (Quot.mk _ L') = (a : R) * Ψ (Quot.mk _ L) := by
    intro L L' h
    obtain ⟨ε, T, T', hε, hT, hi, hi'⟩ := exists_isConedTwist o ξ hξ hside h
    obtain ⟨hcT, hcT'⟩ := hT.isConedLink
    obtain ⟨K, hK⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hcT
    obtain ⟨K', hK'⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hcT'
    rw [hΨ L T ε K hε hcT hi hK, hΨ L' T' ε K' hε hcT' hi' hK']
    exact hGtwist K K' (isFramingTwist_closure o ξ hξ m'.1 hε hε' hc hT hK hK')
  -- the relation removing a trivial component
  have hunion : ∀ L L' : Directed.RelLink 𝓘(ℝ, E3) cyl ξ,
      Directed.IsRelTrivialUnion o cyl ξ L.1 L'.1 →
      Ψ (Quot.mk _ L') =
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * Ψ (Quot.mk _ L) := by
    intro L L' h
    obtain ⟨ε, T, T', hε, hT, hi, hi'⟩ := exists_isConedTrivialUnion o ξ hξ hside h
    obtain ⟨K, hK⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hT.1
    obtain ⟨K', hK'⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hT.2.1
    rw [hΨ L T ε K hε hT.1 hi hK, hΨ L' T' ε K' hε hT.2.1 hi' hK']
    exact hGunion K K' (fun hK0 => if_pos (hzero T K hK hK0))
      (isTrivialUnion_closure o ξ hξ m'.1 hε hε' hc hT hK hK')
  obtain ⟨φ, hφ⟩ := exists_linearMap_of_classFunction o a x ξ Ψ hquad htwist hunion
  refine ⟨φ, fun m L hL => ?_⟩
  obtain ⟨ε, L', hε, hL', hiso⟩ := exists_isConedMatched ξ hξ hside hL
  obtain ⟨K, hK⟩ := exists_framedLink_closure ξ hξ m'.1 hε hε' hc hL'.isConedLink
  have hval : φ (qmk o ξ a x L) = G K :=
    (hφ L).trans (hΨ L L' ε K hε hL'.isConedLink hiso hK)
  obtain ⟨r, hpar, hr, rfl, hm⟩ := hL'
  obtain ⟨N, B, hB, hBs, hle, hiff, hpos⟩ := exists_closure_matched ξ hξ m m' hε hε' hc hpar
    hr hm
  have hKB : (K : Set E3) = bandSet B := hK.trans hBs.symm
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- no framed points: the closure is empty
    have hN : N = 0 := by omega
    have hK0 : K = ∅ := (FramedLink.eq_empty_iff K).2 (hKB.trans ((bandSet_eq_empty_iff B).2 hN))
    obtain ⟨P, hP, hPval⟩ := exists_value_eq_one (-1 : R) a (x : R)
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1)
    refine ⟨P, 0, ?_, ?_, ?_, ?_⟩
    · rw [hval, hK0, hGempty, hPval, zpow_zero, Units.val_one, one_mul]
    · rw [hP]
      exact Nat.zero_le n
    · rw [hP, ← hN]
      exact hiff
    · intro h
      omega
  · obtain ⟨P, e, hP, hPval⟩ := hGval K N B hB hKB (hpos hn)
    refine ⟨P, e, ?_, ?_, ?_, ?_⟩
    · rw [hval, hPval, if_neg hn.ne', one_mul]
    · rw [hP]
      exact hle
    · rw [hP]
      exact hiff
    · intro _
      rw [hP]
      exact hpos hn

end RelKauffmanCylinder

end Skein
