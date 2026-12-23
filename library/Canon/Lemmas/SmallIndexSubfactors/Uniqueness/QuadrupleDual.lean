import Canon.Lemmas.LambdaLattice.Conjugate
import Canon.Lemmas.SmallIndexSubfactors.Duality.Click
import Canon.Lemmas.SmallIndexSubfactors.Duality.DoubleDual
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleGraphs
import Canon.Lemmas.SmallIndexSubfactors.Uniqueness.QuadrupleTwist

/-!
# `2221` is self-dual and chiral

The twist number of a λ-lattice with the graphs `2221` is not real. It does not change under
isomorphism, it is conjugated in the conjugate lattice, and the transpose of the click keeps it
in the dual. So the lattice is not isomorphic to its conjugate, and it has the chirality of its
dual, to which it is therefore isomorphic.

## Main results

* `SmallIndexSubfactors.q2221_isomorphic_dual`
* `SmallIndexSubfactors.q2221_not_isomorphic_conjugate`
-/

open scoped ComplexConjugate
open PointedGraph

noncomputable section

namespace SmallIndexSubfactors

open LambdaLattice ConjugateSpace

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  {L : LambdaLattice 𝔄} {L' : LambdaLattice 𝔅}

/-- An injective star homomorphism that carries one algebra onto another carries minimal
projections to minimal projections. -/
theorem isMinimalProjection_apply (f : 𝔄 →⋆ₐ[ℂ] 𝔅) (hf : Function.Injective f)
    {B : StarSubalgebra ℂ 𝔄} {C : StarSubalgebra ℂ 𝔅} (hBC : ∀ x ∈ B, f x ∈ C)
    (hCB : ∀ y ∈ C, ∃ x ∈ B, f x = y) {p : 𝔄} (hp : IsMinimalProjection B p) :
    IsMinimalProjection C (f p) := by
  have h : B.map f = C := le_antisymm
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.1 hy; exact hBC x hx)
    fun y hy => StarSubalgebra.mem_map.2 (hCB y hy)
  exact h ▸ (Subfactor.isMinimalProjection_map_subalgebra_iff f hf hp.1).2 hp

/-- An isomorphism keeps the twist number. -/
theorem HasTwistNumber.of_isomorphic {c : ℂ} (h : HasTwistNumber L c) (e : L.Isomorphic L') :
    HasTwistNumber L' c := by
  obtain ⟨φ, halg, he, htr⟩ := e
  have hlight : ∀ i p, IsLightBranch L i p → IsLightBranch L' i (φ p) := fun i p hp =>
    ⟨isMinimalProjection_apply (φ : 𝔄 →⋆ₐ[ℂ] 𝔅) (EquivLike.injective φ)
      (fun x hx => (halg _ _ x).1 hx)
      (fun y hy => ⟨φ.symm y, (halg _ _ _).2 (by rwa [φ.apply_symm_apply]),
        φ.apply_symm_apply y⟩) hp.1, (htr p).trans hp.2⟩
  have hback : ∀ i p, IsLightBranch L' i p → IsLightBranch L i (φ.symm p) := fun i p hp =>
    ⟨isMinimalProjection_apply (φ.symm : 𝔅 →⋆ₐ[ℂ] 𝔄) (EquivLike.injective φ.symm)
      (fun x hx => (halg _ _ (φ.symm x)).2 (by rwa [φ.apply_symm_apply]))
      (fun y hy => ⟨φ y, (halg _ _ y).1 hy, φ.symm_apply_apply y⟩) hp.1,
      ((htr _).symm.trans (congrArg L'.tr (φ.apply_symm_apply p))).trans hp.2⟩
  obtain ⟨⟨p, q, hp, hq⟩, hc⟩ := h
  refine ⟨⟨φ p, φ q, hlight 0 p hp, hlight 1 q hq⟩, fun p q hp hq => ?_⟩
  rw [← hc _ _ (hback 0 p hp) (hback 1 q hq), ← htr]
  simp [asc, map_mul, he]

/-- The conjugate lattice has the conjugate twist number. -/
theorem HasTwistNumber.conjugate {c : ℂ} (h : HasTwistNumber L c) :
    HasTwistNumber L.conjugate (conj c) := by
  have hlight : ∀ i p, IsLightBranch L.conjugate i p ↔ IsLightBranch L i (toConj.symm p) := by
    intro i p
    constructor
    · rintro ⟨⟨hm, hs, h0, hmin⟩, ht⟩
      refine ⟨⟨hm, ⟨hs.1, hs.2⟩, h0, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨r, hr⟩ := hmin (toConj x) hx
        exact ⟨conj r, congrArg toConj.symm hr⟩
      · have := congrArg conj ht
        rwa [Complex.conj_ofReal, show conj (L.conjugate.tr p) = L.tr (toConj.symm p) from
          Complex.conj_conj _] at this
    · rintro ⟨⟨hm, hs, h0, hmin⟩, ht⟩
      refine ⟨⟨hm, ⟨hs.1, hs.2⟩, h0, fun x hx => ?_⟩, ?_⟩
      · obtain ⟨r, hr⟩ := hmin (toConj.symm x) hx
        exact ⟨conj r, (congrArg toConj hr).trans (toConj_smul r _)⟩
      · change conj (L.tr (toConj.symm p)) = _
        rw [ht, Complex.conj_ofReal]
  obtain ⟨⟨p, q, hp, hq⟩, hc⟩ := h
  refine ⟨⟨toConj p, toConj q, (hlight 0 _).2 hp, (hlight 1 _).2 hq⟩, fun p q hp hq => ?_⟩
  exact congrArg conj (hc _ _ ((hlight 0 p).1 hp) ((hlight 1 q).1 hq))

/-- The dual has the twist number of the lattice. -/
theorem HasTwistNumber.dual {c : ℂ} (h : HasTwistNumber L c) : HasTwistNumber L.dual c := by
  have hcoe : ∀ (i : ℕ) (p : L.dualCarrier), IsLightBranch L.dual i p →
      IsLightBranch L (i + 1) (p : 𝔄) := fun i p hp =>
    ⟨isMinimalProjection_apply L.dualCarrier.subtype Subtype.val_injective
      (fun x hx => by rw [Nat.add_right_comm]; exact hx)
      (fun y hy => by
        rw [Nat.add_right_comm] at hy
        obtain ⟨x, hx, rfl⟩ := L.exists_dualCarrier_eq hy
        exact ⟨x, hx, rfl⟩) hp.1, hp.2⟩
  have hlift : ∀ (i : ℕ) (x : 𝔄), IsLightBranch L (i + 1) x →
      ∃ y : L.dualCarrier, IsLightBranch L.dual i y ∧ (y : 𝔄) = x := fun i x hx => by
    obtain ⟨⟨hm, hs, h0, hmin⟩, ht⟩ := hx
    rw [Nat.add_right_comm] at hm hmin
    obtain ⟨y, hy, rfl⟩ := L.exists_dualCarrier_eq hm
    refine ⟨y, ⟨⟨hy, L.isStarProjection_coe_dualCarrier_iff.1 hs,
      fun e => h0 (congrArg Subtype.val e), fun z hz => ?_⟩, ht⟩, rfl⟩
    obtain ⟨r, hr⟩ := hmin (z : 𝔄) hz
    exact ⟨r, Subtype.ext hr⟩
  have hdown : ∀ x, IsLightBranch L 2 x → ∃ y, IsLightBranch L 0 y ∧ L.shift y = x := by
    rintro x ⟨⟨hm, hs, h0, hmin⟩, ht⟩
    obtain ⟨y, hy, rfl⟩ := exists_shift_eq (L := L) (i := 0) (j := 3) hm
    refine ⟨y, ⟨⟨hy, ⟨shift_injective (L := L) ?_, shift_injective (L := L) ?_⟩,
      fun e => h0 (by rw [e, shift_zero]), fun z hz => ?_⟩, by rw [← tr_shift]; exact ht⟩, rfl⟩
    · rw [shift_mul]; exact hs.1
    · rw [shift_star]; exact hs.2
    · obtain ⟨r, hr⟩ := hmin _ (shift_mem hz)
      exact ⟨r, shift_injective (L := L) (by rw [shift_mul, shift_mul, shift_smul]; exact hr)⟩
  have hup : ∀ x, IsLightBranch L 0 x → IsLightBranch L 2 (L.shift x) := fun x hx =>
    ⟨isMinimalProjection_apply L.shiftHom shift_injective (fun y hy => shift_mem hy)
      (fun y hy => exists_shift_eq (L := L) (i := 0) (j := 3) hy) hx.1,
      (tr_shift x).trans hx.2⟩
  obtain ⟨⟨p, q, hp, hq⟩, hc⟩ := h
  obtain ⟨p', hp', -⟩ := hlift 0 q hq
  obtain ⟨q', hq', -⟩ := hlift 1 _ (hup p hp)
  refine ⟨⟨p', q', hp', hq'⟩, fun a b ha hb => ?_⟩
  obtain ⟨y, hy, hyb⟩ := hdown _ (hcoe 1 b hb)
  rw [← hc y _ hy (hcoe 0 a ha)]
  change L.tr (((b * L.dual.asc 0 3 * a : L.dualCarrier) : 𝔄)) = _
  have hasc : ((L.dual.asc 0 3 : L.dualCarrier) : 𝔄) = L.asc 1 3 := by
    simp [asc, L.dual_e]
  push_cast
  rw [← hyb, hasc]
  have h1 := tr_click_shift_mul (L := L) (k := 3) (a := y) (x := (a : 𝔄)) hy.1.1 (hcoe 0 a ha).1.1
  rw [tr_click_mul _ (hcoe 0 a ha).1.1, tr_click_mul _ hy.1.1] at h1
  exact mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')) h1

variable (hst : L.IsStandard) (hd : L.modulus = q2221Modulus)
  (h : izumi2221.Isomorphic L.principalGraph) (h' : izumi2221.Isomorphic L.dual.principalGraph)
include hst hd h h'

/-- **`2221` is self-dual.** -/
theorem q2221_isomorphic_dual : L.Isomorphic L.dual := by
  have hdd : izumi2221.Isomorphic L.dual.dual.principalGraph := by
    obtain ⟨e, he, hadj⟩ := h
    obtain ⟨σ, hb, hσ⟩ := exists_wgraph_dual_dual_equiv L
    exact ⟨e.trans σ, (congrArg σ he).trans hb,
      fun v w => ((hσ (e v)).2.2 (e w)).trans (hadj v w)⟩
  obtain ⟨f, g, hm⟩ := q2221_exists_isShapeMatching hst hd h h'
  obtain ⟨f', g', hm'⟩ := q2221_exists_isShapeMatching (L := L.dual) (L.dual_isStandard hst)
    (L.dual_modulus.trans hd) h' hdd
  obtain ⟨_, _, -, -, ⟨V⟩⟩ := hm.exists_frames
  obtain ⟨_, _, -, -, ⟨V'⟩⟩ := hm'.exists_frames
  obtain ⟨c, k, hc, hk, him⟩ := q2221_exists_twistNumber V hd
  obtain ⟨c', k', hc', hk', him'⟩ := q2221_exists_twistNumber V' (L.dual_modulus.trans hd)
  rw [hc'.unique hc.dual] at him'
  have hsign : 0 < (q2221Chirality (q2221Graded.values V)).im ↔
      0 < (q2221Chirality (q2221Graded.values V')).im := by
    constructor <;> intro hp
    · exact pos_of_mul_pos_right (him' ▸ him ▸ mul_pos hk hp) hk'.le
    · exact pos_of_mul_pos_right (him ▸ him' ▸ mul_pos hk' hp) hk.le
  obtain ⟨σ, hσ⟩ := q2221_gaugeEq_of_sign (q2221Graded.isBiunitary_values V)
    (q2221Graded.isBiunitary_values V') hsign
  exact q2221Graded.isomorphic_of_gaugeEq L.dual_modulus.symm
    (show ∀ y y', q2221Side 0 y = true → q2221Side 0 y' = true → y = y' by decide) V V' σ hσ

/-- **`2221` is chiral.** -/
theorem q2221_not_isomorphic_conjugate : ¬ L.Isomorphic L.conjugate := by
  intro e
  obtain ⟨f, g, hm⟩ := q2221_exists_isShapeMatching hst hd h h'
  obtain ⟨_, _, -, -, ⟨V⟩⟩ := hm.exists_frames
  obtain ⟨c, k, hc, hk, him⟩ := q2221_exists_twistNumber V hd
  have hcc : c = conj c := (hc.of_isomorphic e).unique hc.conjugate
  have h0 : c.im = 0 := Complex.conj_eq_iff_im.1 hcc.symm
  rw [h0, eq_comm, mul_eq_zero] at him
  exact q2221Chirality_im_ne_zero (q2221Graded.isBiunitary_values V) (him.resolve_left hk.ne')

end SmallIndexSubfactors

end
