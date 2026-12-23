import Canon.Other.Proofs.Lemmas.CharacterVariety.AbelianTrace
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.RileyIdeal
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoGenerator
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.MeridianTube
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.KnotGroup

/-!
# Groups with the pair of generators of a two-bridge knot

A two-bridge pair generates the group, satisfies the relation of the knot, consists of elements
conjugate up to inversion and has every pair satisfying the relation as an image. The homomorphisms
to `ℂˣ` form a group and send the second generator to the first or to its inverse, so all do the
same: the abelian characters are one line, the zeros of the abelian form. The group of a
two-bridge knot at every base point has such a pair.

## Main results

* `Canon.CharacterVariety.IsTwoBridgePair.commute_iff`
* `Canon.CharacterVariety.exists_isTwoBridgePair`
-/

noncomputable section

open Polynomial
open scoped MatrixGroups

namespace Canon.CharacterVariety

open UnorientedVirtualTangleDiagram

/-- Two generators of a group with the universal property of a two-bridge knot group. -/
structure IsTwoBridgePair {G : Type} [Group G] (l : List ℤ) (a b : G) : Prop where
  closure_eq_top : Subgroup.closure ({a, b} : Set G) = ⊤
  relation : TwoBridgeRelation l (a, b)
  isConj : IsConj b a ∨ IsConj b a⁻¹
  exists_lift : ∀ (H : Type) [Group H] (u v : H), TwoBridgeRelation l (u, v) →
    ∃ φ : G →* H, φ a = u ∧ φ b = v

/-- The relation is kept by homomorphisms. -/
theorem twoBridgeRelation_map {G H : Type*} [Group G] [Group H] (φ : G →* H) {l : List ℤ}
    {a b : G} (h : TwoBridgeRelation l (a, b)) : TwoBridgeRelation l (φ a, φ b) := by
  have hmap := map_pairEnds φ true l (a, b)
  show pairEnds true l (φ a, φ b) 3 = _
  rw [← hmap, Function.comp_apply, Function.comp_apply, ← map_inv]
  exact congrArg φ h

theorem evalEval_squareExpand_abelianForm (b : ℤ) (x y : ℂ) :
    (squareExpand (abelianForm b)).evalEval x y = if Even b then y - 2 else x * x - 2 - y := by
  rw [evalEval_squareExpand, abelianForm]
  split_ifs <;> simp

/-- The roots of the relation polynomial are the zeros of the abelian form times the square
root. -/
theorem isRoot_relationPolynomial_iff {l : List ℤ} {m : ℤ} {Φ : ℤ[X][X]}
    (hΦ : IsSquareRoot ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1 Φ)
    (x y : ℂ) :
    (relationPolynomial l x).IsRoot y ↔ (squareExpand (abelianForm m * Φ)).evalEval x y = 0 := by
  obtain ⟨ε, hε⟩ := hΦ.sub_two
  set θ : ℤ[X][X] →+* ℂ := eval₂RingHom (eval₂RingHom (Int.castRingHom ℂ) (x * x)) y
  have h1 : (relationPolynomial l x).eval y = θ ((endTraces (C X : ℤ[X][X]) X true l).1 - 2) := by
    rw [eval_relationPolynomial, map_endTraces_eval₂, map_sub, map_ofNat]
    rfl
  rw [IsRoot.def, h1, hε, evalEval_squareExpand]
  show θ _ = 0 ↔ θ _ = 0
  simp [map_mul, map_pow, θ]

namespace IsTwoBridgePair

variable {G : Type} [Group G] {l : List ℤ} {a b : G}

theorem map {G' : Type} [Group G'] (h : IsTwoBridgePair l a b) (e : G ≃* G') :
    IsTwoBridgePair l (e a) (e b) := by
  refine ⟨?_, twoBridgeRelation_map e.toMonoidHom h.relation, ?_, fun H _ u v huv => ?_⟩
  · have hmap := MonoidHom.map_closure e.toMonoidHom ({a, b} : Set G)
    rw [h.closure_eq_top, Subgroup.map_top_of_surjective _ e.surjective, Set.image_pair] at hmap
    exact hmap.symm
  · rcases h.isConj with h' | h'
    · exact .inl (e.toMonoidHom.map_isConj h')
    · exact .inr (by simpa using e.toMonoidHom.map_isConj h')
  · obtain ⟨φ, hu, hv⟩ := h.exists_lift H u v huv
    exact ⟨φ.comp e.symm.toMonoidHom, by simpa using hu, by simpa using hv⟩

variable (h : IsTwoBridgePair l a b)

include h

theorem trace_eq {R : Type*} [CommRing R] (ρ : G →* SL(2, R)) :
    (ρ b).1.trace = (ρ a).1.trace := by
  rcases h.isConj with h' | h' <;> obtain ⟨c, hc⟩ := isConj_iff.1 h' <;>
    have hm := congrArg (fun g => (ρ g).1.trace) hc <;>
    simpa only [map_mul, map_inv, trace_conj_sl, trace_inv_sl] using hm

theorem apply_eq_or_eq_inv {H : Type*} [CommGroup H] (φ : G →* H) :
    φ b = φ a ∨ φ b = (φ a)⁻¹ := by
  rcases h.isConj with h' | h'
  · exact .inl (isConj_iff_eq.1 (φ.map_isConj h'))
  · exact .inr ((isConj_iff_eq.1 (φ.map_isConj h')).trans (map_inv φ a))

theorem isRoot (ρ : G →* SL(2, ℂ)) :
    (relationPolynomial l (ρ a).1.trace).IsRoot (ρ (a * b)).1.trace := by
  rw [map_mul]
  exact eval_relationPolynomial_eq_zero rfl (h.trace_eq ρ) (twoBridgeRelation_map ρ h.relation)

theorem exists_rep {x y : ℂ} (hxy : (relationPolynomial l x).IsRoot y) :
    ∃ ρ : G →* SL(2, ℂ), (ρ a).1.trace = x ∧ (ρ (a * b)).1.trace = y := by
  obtain ⟨u, v, huv, hu, -, hy⟩ := exists_pair_of_root hxy
  obtain ⟨ρ, rfl, rfl⟩ := h.exists_lift _ u v huv
  exact ⟨ρ, hu, by rw [map_mul]; exact hy⟩

theorem exists_units_hom {x y : ℂ} (hxy : (relationPolynomial l x).IsRoot y)
    (hy : y = 2 ∨ y = x * x - 2) :
    ∃ φ : G →* ℂˣ, (φ a : ℂ) + (φ a : ℂ)⁻¹ = x ∧
      (φ (a * b) : ℂ) + (φ (a * b) : ℂ)⁻¹ = y := by
  obtain ⟨c, d, hcd, hc, -, hy'⟩ := exists_units_of_root hxy hy
  obtain ⟨φ, rfl, rfl⟩ := h.exists_lift _ c d hcd
  exact ⟨φ, hc, by rw [map_mul]; exact hy'⟩

/-- A root on a line of abelian characters over `x = 5 / 2` gives a homomorphism to `ℂˣ` with first
value of square other than one and the second value that the line prescribes. -/
theorem exists_units_hom_apply_ne {y : ℂ} (hxy : (relationPolynomial l (5 / 2 : ℂ)).IsRoot y)
    (hy : y = 2 ∨ y = (5 / 2) * (5 / 2) - 2) :
    ∃ φ : G →* ℂˣ, φ a * φ a ≠ 1 ∧ (y = 2 → φ b = (φ a)⁻¹) ∧ (y ≠ 2 → φ b = φ a) := by
  obtain ⟨φ, ha, hab⟩ := h.exists_units_hom hxy hy
  have hne : (φ a : ℂ) ≠ 0 := (φ a).ne_zero
  have hsq : φ a * φ a ≠ 1 := fun h1 => by
    have h1' : (φ a : ℂ) * φ a = 1 := by rw [← Units.val_mul, h1, Units.val_one]
    field_simp at ha
    have : (φ a : ℂ) = 4 / 5 := by linear_combination (-1 / 5 : ℂ) * ha + (2 / 5 : ℂ) * h1'
    rw [this] at h1'
    norm_num at h1'
  refine ⟨φ, hsq, fun hy2 => ?_, fun hy2 => ?_⟩ <;>
    rcases h.apply_eq_or_eq_inv φ with hb | hb <;>
    first | exact hb | rw [map_mul, hb] at hab
  · refine absurd (Units.ext ?_) hsq
    rw [hy2, Units.val_mul] at hab
    rw [Units.val_mul, Units.val_one]
    field_simp at hab
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hab))
  · refine absurd ?_ hy2
    rw [← hab, mul_inv_cancel, Units.val_one]
    norm_num

/-- Two homomorphisms with opposite exponents have values of order at most two. -/
theorem mul_self_eq_one {H : Type*} [CommGroup H] {φ ψ : G →* H}
    (hφ : φ b = (φ a)⁻¹) (hψ : ψ b = ψ a) : φ a * φ a = 1 ∨ ψ a * ψ a = 1 := by
  rcases h.apply_eq_or_eq_inv (φ * ψ) with hb | hb <;>
    simp only [MonoidHom.mul_apply, hφ, hψ, _root_.mul_inv] at hb
  · exact .inl (mul_eq_one_iff_eq_inv.2 (mul_right_cancel hb).symm)
  · exact .inr (mul_eq_one_iff_eq_inv.2 (mul_left_cancel hb))

variable {m : ℤ} {Φ : ℤ[X][X]}
  (hΦ : IsSquareRoot ((continuedFractionPair l).2, m) (endTraces (C X : ℤ[X][X]) X true l).1 Φ)

include hΦ

/-- All homomorphisms to `ℂˣ` give characters on the zeros of the abelian form. -/
theorem evalEval_units (φ : G →* ℂˣ) :
    (squareExpand (abelianForm m)).evalEval ((φ a : ℂ) + (φ a : ℂ)⁻¹)
      ((φ (a * b) : ℂ) + (φ (a * b) : ℂ)⁻¹) = 0 := by
  have hne : (φ a : ℂ) ≠ 0 := (φ a).ne_zero
  set y₀ : ℂ := if Even m then 2 else (5 / 2) * (5 / 2) - 2 with hy₀
  have hroot : (relationPolynomial l (5 / 2 : ℂ)).IsRoot y₀ := by
    rw [isRoot_relationPolynomial_iff hΦ, map_mul, evalEval_mul,
      evalEval_squareExpand_abelianForm, hy₀]
    split_ifs <;> simp
  obtain ⟨ψ, hψ, hψ2, hψne⟩ := h.exists_units_hom_apply_ne hroot
    (by rw [hy₀]; split_ifs <;> simp)
  rw [evalEval_squareExpand_abelianForm, map_mul]
  by_cases hm : Even m
  · rw [if_pos hm]
    have hψb := hψ2 (by rw [hy₀, if_pos hm])
    have hb : φ b = (φ a)⁻¹ := by
      rcases h.apply_eq_or_eq_inv φ with hb | hb
      · refine hb.trans (mul_eq_one_iff_eq_inv.1 ?_)
        exact (h.mul_self_eq_one hψb hb).resolve_left hψ
      · exact hb
    rw [hb, mul_inv_cancel, Units.val_one]
    norm_num
  · rw [if_neg hm]
    have hψb := hψne (by rw [hy₀, if_neg hm]; norm_num)
    have hb : φ b = φ a := by
      rcases h.apply_eq_or_eq_inv φ with hb | hb
      · exact hb
      · refine hb.trans (mul_eq_one_iff_eq_inv.1 ?_).symm
        exact (h.mul_self_eq_one hb hψb).resolve_right hψ
    rw [hb, Units.val_mul]
    field_simp
    ring

/-- The characters of representations with commuting values are the zeros of the abelian form. -/
theorem commute_iff (χ : characterVariety G) :
    (∃ ρ : G →* SL(2, ℂ), (∀ g g', ρ g * ρ g' = ρ g' * ρ g) ∧ character ρ = χ.1) ↔
      (squareExpand (abelianForm m)).evalEval (χ.1 a) (χ.1 (a * b)) = 0 := by
  constructor
  · rintro ⟨ρ, hc, hχ⟩
    obtain ⟨c, hcρ⟩ := exists_units_trace_eq
      (G := ρ.range) (fun g g' => Subtype.ext (by
        obtain ⟨_, z, rfl⟩ := g
        obtain ⟨_, z', rfl⟩ := g'
        exact hc z z')) ρ.range.subtype
    have htr : ∀ g, χ.1 g = (c.comp ρ.rangeRestrict g : ℂ) + (c.comp ρ.rangeRestrict g : ℂ)⁻¹ :=
      fun g => by
        rw [← hχ, ← Units.val_inv_eq_inv_val]
        exact hcρ (ρ.rangeRestrict g)
    rw [htr, htr]
    exact h.evalEval_units hΦ _
  · intro h0
    obtain ⟨ρ₀, hρ₀⟩ := χ.2
    have hroot : (relationPolynomial l (χ.1 a)).IsRoot (χ.1 (a * b)) := by
      rw [isRoot_relationPolynomial_iff hΦ, map_mul, evalEval_mul, h0, zero_mul]
    obtain ⟨φ, hφa, hφab⟩ := h.exists_units_hom hroot (by
      rw [evalEval_squareExpand_abelianForm] at h0
      split_ifs at h0
      · exact .inl (sub_eq_zero.1 h0)
      · exact .inr (sub_eq_zero.1 h0).symm)
    refine ⟨diagonalHom.comp φ, fun g g' => ?_, ?_⟩
    · simp only [MonoidHom.comp_apply, ← map_mul, mul_comm (φ g)]
    · rw [← hρ₀]
      refine character_eq_of_two_generators h.closure_eq_top ?_ ?_ ?_
      · exact (trace_diagonalHom _).trans (hφa.trans (congrFun hρ₀ a).symm)
      · rw [h.trace_eq, h.trace_eq]
        exact (trace_diagonalHom _).trans (hφa.trans (congrFun hρ₀ a).symm)
      · exact (trace_diagonalHom _).trans (hφab.trans (congrFun hρ₀ (a * b)).symm)

end IsTwoBridgePair

/-- The group of a knot drawn by a closed rational tangle has at every base point a pair of the
tangle. -/
theorem exists_isTwoBridgePair {l : List ℤ} (K : Knot)
    (hrep : (denominatorClosure (rationalTangle l)).Represents K.1)
    (hc : 0 < (denominatorClosure (rationalTangle l)).numCrossings) :
    ∀ x : ↥(K.1.sphereImage)ᶜ, ∃ a b : knotGroup K.1.sphereImage x, IsTwoBridgePair l a b := by
  obtain ⟨D, x₀, hD, hiso, τ, hτ, -, -, hcore, e, -⟩ :=
    UnorientedDiagram.exists_tube_arcGen K.2 hrep hc
  obtain ⟨a, b, hrel, hconj, huniq, hexists⟩ :=
    LinkDiagram.exists_pair_of_denominatorClosure hD x₀ hiso
  have hP : IsTwoBridgePair l a b := by
    refine ⟨closure_pair_eq_top hrel huniq hexists, hrel, ?_, hexists⟩
    have hinv : ∀ {g g' : D.WirtingerGroup}, IsConj g g' → IsConj g⁻¹ g'⁻¹ := fun hg => by
      obtain ⟨c, rfl⟩ := isConj_iff.1 hg
      exact isConj_iff.2 ⟨c, by group⟩
    rcases hconj a (.inl rfl) with ha | ha <;> rcases hconj b (.inr rfl) with hb | hb
    · exact .inl (hb.trans ha.symm)
    · exact .inr (hb.trans (hinv ha.symm))
    · exact .inr (hb.trans (by simpa using hinv ha.symm))
    · exact .inl (hb.trans ha.symm)
  rw [← hcore]
  intro x
  have : PathConnectedSpace ↥(tubeCore τ)ᶜ := by
    rw [hcore]; exact K.1.pathConnectedSpace_compl_sphereImage
  exact ⟨_, _, hP.map (e.symm.trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x))⟩

end Canon.CharacterVariety

end
