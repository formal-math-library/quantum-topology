import Canon.Other.Proofs.Knot.Families.TwoBridge
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Bands
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.KnotGroup
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.Parity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.TwoBridge
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TorusKnotComplement

/-!
# The double twist knots with a band of at most one crossing

If `k` or `l` is `0`, `1` or `-1` then the group of the knot `J(k, l)` is that of the unknot or of
a `(2, n)` torus knot: some power of the product of two meridians is central and is no product of
commutators. So these knots are not hyperbolic.

## Main results

* `Canon.UnorientedVirtualTangleDiagram.exists_commute_of_doubleTwist_small`
* `Canon.Knot.two_le_natAbs_of_isHyperbolicKnot`
-/

noncomputable section

namespace Canon

namespace UnorientedVirtualTangleDiagram

variable {G : Type*} [Group G]

/-- If some number of half twists fixes a pair then the same power of the product of the pair
commutes with both elements. -/
theorem commute_of_halfTwist_zpow_eq {n : ℤ} {x : G × G} (h : (halfTwist ^ n) x = x) :
    Commute ((x.2 * x.1) ^ n) x.1 ∧ Commute ((x.2 * x.1) ^ n) x.2 := by
  have h2 : (halfTwist ^ (2 * n)) (x.1, x.2) = x := by
    rw [two_mul, zpow_add, Equiv.Perm.mul_apply, h, h]
  rw [halfTwist_zpow_two_mul, Prod.ext_iff] at h2
  exact ⟨mul_inv_eq_iff_eq_mul.1 h2.1, mul_inv_eq_iff_eq_mul.1 h2.2⟩

/-- Half twists with the same second meridian agree, as the product of the pair stays. -/
theorem halfTwist_zpow_sub_eq {i j : ℤ} {x : G × G}
    (h : ((halfTwist ^ i) x).2 = ((halfTwist ^ j) x).2) : (halfTwist ^ (i - j)) x = x := by
  have he : (halfTwist ^ i) x = (halfTwist ^ j) x := by
    refine Prod.ext ?_ h
    have h₁ := (halfTwist_zpow_mul i x).trans (halfTwist_zpow_mul j x).symm
    rw [h] at h₁
    exact mul_left_cancel h₁
  rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, he, ← Equiv.Perm.mul_apply, ← zpow_add,
    neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]

/-- On commuting meridians half twists exchange the two. -/
theorem halfTwist_zpow_apply_of_commute (n : ℤ) {A B : G} (h : Commute A B) :
    (halfTwist ^ n) (A, B) = if Even n then (A, B) else (B, A) := by
  have hm : ∀ m : ℤ, (halfTwist ^ (2 * m)) (A, B) = (A, B) := fun m => by
    have hA : Commute ((B * A) ^ m) A := (h.symm.mul_left (Commute.refl A)).zpow_left m
    have hB : Commute ((B * A) ^ m) B := ((Commute.refl B).mul_left h).zpow_left m
    rw [halfTwist_zpow_two_mul, hA.mul_inv_cancel, hB.mul_inv_cancel]
  rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [if_pos ⟨m, two_mul m⟩, hm]
  · rw [if_neg (Int.not_even_iff_odd.2 ⟨m, rfl⟩), add_comm (2 * m), zpow_add, Equiv.Perm.mul_apply,
      hm, zpow_one]
    show (B, B * A * B⁻¹) = (B, A)
    rw [h.symm.eq, mul_inv_cancel_right]

/-- The relation of the double twist code in half twists. -/
theorem twoBridgeRelation_doubleTwist_iff (k l : ℤ) (u v : G) :
    TwoBridgeRelation [0, k, -l] (u, v) ↔
      ((halfTwist ^ k) (((halfTwist ^ l) (u⁻¹, v)).2, v⁻¹)).2 = u⁻¹ := by
  simp [TwoBridgeRelation, pairEnds, addBand, show (3 : Fin 4) - 1 = 2 from rfl,
    show (0 : Fin 4) - 1 = 3 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]

/-- With a band of at most one crossing two meridians satisfying the relation have a word that
commutes with both and that some homomorphism to `ℤ` does not kill. -/
theorem exists_commute_of_doubleTwist_small {G : Type} [Group G] {k l : ℤ} {a b : G}
    (hrel : TwoBridgeRelation [0, k, -l] (a, b))
    (hlift : ∀ (H : Type) [Group H] (u v : H), TwoBridgeRelation [0, k, -l] (u, v) →
      ∃ φ : G →* H, φ a = u ∧ φ b = v)
    (heven : Even k ∨ Even l) (hsmall : k.natAbs < 2 ∨ l.natAbs < 2) :
    ∃ z : G, Commute z a ∧ Commute z b ∧ ∃ φ : G →* Multiplicative ℤ, φ z ≠ 1 := by
  rw [twoBridgeRelation_doubleTwist_iff] at hrel
  have hφ : ∀ e : ℤ, (((halfTwist ^ k) (((halfTwist ^ l) ((Multiplicative.ofAdd (1 : ℤ))⁻¹,
      Multiplicative.ofAdd e)).2, (Multiplicative.ofAdd e)⁻¹)).2 =
        (Multiplicative.ofAdd (1 : ℤ))⁻¹) → ∃ φ : G →* Multiplicative ℤ,
          φ a = Multiplicative.ofAdd 1 ∧ φ b = Multiplicative.ofAdd e := fun e he =>
    hlift _ _ _ ((twoBridgeRelation_doubleTwist_iff k l _ _).2 he)
  simp only [halfTwist_zpow_apply_of_commute _ (Commute.all (S := Multiplicative ℤ) _ _)] at hφ
  rcases hsmall with hk | hl
  · obtain rfl | hk : k = 0 ∨ (k = 1 ∨ k = -1) := by omega
    · obtain rfl : b = a := by simpa using hrel
      obtain ⟨φ, ha, -⟩ := hφ 1 (by simp)
      exact ⟨_, .refl _, .refl _, φ, by simp [ha]⟩
    · have hko : ¬Even k := by rcases hk with rfl | rfl <;> decide
      have hle : Even l := heven.resolve_left hko
      obtain ⟨φ, ha, hb⟩ := hφ (-1) (by simp [hko, hle])
      have heq : ((halfTwist ^ l) (a⁻¹, b)).2 = ((halfTwist ^ k) (a⁻¹, b)).2 := by
        generalize ((halfTwist ^ l) (a⁻¹, b)).2 = q at hrel ⊢
        rcases hk with rfl | rfl
        · simp [halfTwist] at hrel ⊢
          rw [← hrel]
          group
        · simpa [halfTwist, Equiv.Perm.inv_def] using hrel
      obtain ⟨h₁, h₂⟩ := commute_of_halfTwist_zpow_eq (halfTwist_zpow_sub_eq heq)
      refine ⟨_, by simpa using h₁.inv_right, h₂, φ, ?_⟩
      have hne : l - k ≠ 0 := fun h0 => hko (by rwa [← sub_eq_zero.1 h0])
      intro h0
      have := congrArg Multiplicative.toAdd h0
      simp [map_zpow, ha, hb] at this
      omega
  · obtain rfl | hl : l = 0 ∨ (l = 1 ∨ l = -1) := by omega
    · simp only [zpow_zero, Equiv.Perm.one_apply,
        halfTwist_zpow_apply_of_commute k ((Commute.refl b).inv_right)] at hrel
      obtain ⟨φ, ha, -⟩ := hφ (if Even k then 1 else -1) (by
        by_cases hk : Even k <;> simp [hk])
      refine ⟨a, .refl _, ?_, φ, by simp [ha]⟩
      split_ifs at hrel with hk
      · rw [← inv_inv a, ← hrel, inv_inv]
      · rw [← inv_inv a, ← hrel]
        exact (Commute.refl b).inv_left
    · have hlo : ¬Even l := by rcases hl with rfl | rfl <;> decide
      have hke : Even k := heven.resolve_right hlo
      obtain ⟨φ, ha, hb⟩ := hφ 1 (by simp [hke, hlo])
      set q := ((halfTwist ^ l) (a⁻¹, b)).2 with hq
      have heq : ((halfTwist ^ k) (q, b⁻¹)).2 = ((halfTwist ^ l) (q, b⁻¹)).2 := by
        rw [hrel, hq]
        rcases hl with rfl | rfl
        · simp [halfTwist, mul_assoc]
        · simp [halfTwist, Equiv.Perm.inv_def]
      obtain ⟨h₁, h₂⟩ := commute_of_halfTwist_zpow_eq (halfTwist_zpow_sub_eq heq)
      set z := (b⁻¹ * q) ^ (k - l) with hz
      have hzb : Commute z b := by simpa using h₂.inv_right
      refine ⟨z, ?_, hzb, φ, ?_⟩
      · have hza : Commute z a⁻¹ := by
          change Commute z q at h₁
          rw [hq] at h₁
          rcases hl with rfl | rfl
          · simp only [zpow_one, halfTwist, Equiv.coe_fn_mk] at h₁
            have := ((hzb.inv_right.mul_right h₁).mul_right hzb)
            simpa [mul_assoc] using this
          · simpa [halfTwist, Equiv.Perm.inv_def] using h₁
        simpa using hza.inv_right
      · have hne : k - l ≠ 0 := fun h0 => hlo (by rwa [← sub_eq_zero.1 h0])
        intro h0
        have hqd : φ q = Multiplicative.ofAdd (-1) := by
          rw [hq]
          rcases hl with rfl | rfl <;> simp [halfTwist, Equiv.Perm.inv_def, ha, hb]
        have := congrArg Multiplicative.toAdd h0
        simp [hz, map_zpow, hqd, hb] at this
        omega

end UnorientedVirtualTangleDiagram

namespace Knot

open UnorientedVirtualTangleDiagram

/-- A hyperbolic double twist knot has two bands of at least two crossings. -/
theorem two_le_natAbs_of_isHyperbolicKnot {K : Knot} {k l : ℤ} (h : K.1.IsDoubleTwist k l)
    (hhyp : IsHyperbolicKnot K.1.sphereImage) : 2 ≤ k.natAbs ∧ 2 ≤ l.natAbs := by
  by_contra hs
  rw [not_and_or, not_le, not_le] at hs
  change (denominatorClosure (rationalTangle [0, k, -l])).Represents K.1 at h
  have hc : 0 < (denominatorClosure (rationalTangle [0, k, -l])).numCrossings :=
    Nat.pos_of_ne_zero fun h0 => not_isUnknot_of_isHyperbolicKnot hhyp
      (h.isUnknot_of_numCrossings_le_one (h.numComponents_eq.trans K.2)
        (h0.le.trans zero_le_one))
  have hodd := odd_of_represents_denominatorClosure h hc
  have heven : Even k ∨ Even l := by
    simpa [continuedFractionPair, parity_simps] using hodd
  obtain ⟨D, x₀, hD, hiso, τ, hτ, -, -, hcore, e, -⟩ :=
    UnorientedDiagram.exists_tube_arcGen K.2 h hc
  obtain ⟨a, b, hrel, -, huniq, hexists⟩ :=
    LinkDiagram.exists_pair_of_denominatorClosure hD x₀ hiso
  obtain ⟨z, hza, hzb, φ, hφ⟩ := exists_commute_of_doubleTwist_small hrel hexists heven hs
  have hcen : ∀ g, g * z = z * g := fun g => by
    have hid : (MulAut.conj z).toMonoidHom = MonoidHom.id D.WirtingerGroup :=
      huniq _ _ _ (by simp [hza.eq]) (by simp [hzb.eq])
    have := DFunLike.congr_fun hid g
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply,
      MonoidHom.id_apply, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  obtain ⟨v, hv⟩ := hhyp.2
  rw [← hcore] at hv
  refine not_hasHyperbolicVolume_of_center _
    ⟨e.symm z, Subgroup.mem_center_iff.2 fun g => ?_, fun n hn hmem => ?_⟩ v hv
  · obtain ⟨g, rfl⟩ := e.symm.surjective g
    rw [← map_mul, ← map_mul, hcen g]
  · have hker := Abelianization.commutator_subset_ker (φ.comp e.toMonoidHom) hmem
    rw [MonoidHom.mem_ker, map_zpow] at hker
    have := congrArg Multiplicative.toAdd hker
    simp only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      e.apply_symm_apply, toAdd_zpow, toAdd_one, smul_eq_zero] at this
    exact this.elim hn fun h0 => hφ (toAdd_eq_zero.1 h0)

end Knot

end Canon

end
