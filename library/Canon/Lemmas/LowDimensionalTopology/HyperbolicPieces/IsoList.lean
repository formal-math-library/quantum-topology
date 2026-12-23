/-
Isomorphisms of certified lattices lie in finite lists up to inner automorphisms.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Certificate
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.ExtendConjugacy

/-!
# The finite list of isomorphisms

By rigidity an isomorphism of certified groups is a conjugation by an isometry.  If the horoballs
of the target are so small that their translations move less than any element moves the base
point of the source, the isometry takes the base point near the orbit of the target.  So after an
inner automorphism the isomorphism and its inverse take given elements into the lists of any
certificates of large enough radius.

## Main definitions

* `LowDimensionalTopology.LatticeData.IsSmallFor`: the horoballs of one certificate against the base point
  of another.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.exists_conj_dist_lt`.
* `LowDimensionalTopology.LatticeData.IsCertificate.exists_conj_mem_list`: the finite list.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

namespace LatticeData

variable {G G' J J' : Type*} [Group G] [Group G']

/-- The translations of the second data move the points of their horoballs less than an element
other than the identity moves the base point of the first. -/
structure IsSmallFor (D : LatticeData G J) (D' : LatticeData G' J')
    (ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)) : Prop where
  /-- Below twice the radius. -/
  le_twiceCosh : ∀ j, 1 + -lorentzProd (D'.fstVec j) (D'.fstVec j) / 2 ≤ D.twiceCosh
  /-- Below the displacement by the listed elements. -/
  le_displacement : ∀ j, ∀ u ∈ D.nearList, u ≠ 1 →
    1 + -lorentzProd (D'.fstVec j) (D'.fstVec j) / 2 ≤ cosh (dist (ρ u D.center) D.center)

namespace IsCertificate

variable {D : LatticeData G J} {D' : LatticeData G' J'}
    {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ' : G' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G} {K' : Subgroup G'}

/-- An isomorphism is, up to an inner automorphism, the conjugation by an isometry that moves
the one base point near the other. -/
theorem exists_conj_dist_lt [Finite J] [Finite J'] [K.Normal] [K.FiniteIndex]
    [K'.Normal] [K'.FiniteIndex] (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1) (h : D.IsCertificate ρ K)
    (h' : D'.IsCertificate ρ' K') (hsmall : D.IsSmallFor D' ρ) (φ : G ≃* G')
    (hK : K.map φ.toMonoidHom = K') :
    ∃ (γ : G') (Φ : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2),
        (∀ g x, Φ (ρ g x) = ρ' (γ⁻¹ * φ g * γ) (Φ x)) ∧
      dist (Φ D.center) D'.center < log D'.bigRadius := by
  obtain ⟨Φ, hΦ⟩ := exists_isometry_conj le_rfl h.injective h'.injective K K'
    (h.isTorsionFreeLattice htf) (h'.isTorsionFreeLattice htf') φ hK
  obtain ⟨γ, hγ⟩ | ⟨j, γ, hγ⟩ := h'.exists_near_or_mem (Φ D.center)
  · refine ⟨γ, (ρ' γ)⁻¹ * Φ, fun g x => ?_, ?_⟩
    · simp only [IsometryEquiv.mul_apply, hΦ, map_mul, map_inv, IsometryEquiv.apply_inv_self]
    · rw [IsometryEquiv.mul_apply, ← (ρ' γ).dist_eq, IsometryEquiv.apply_inv_self]
      exact hγ
  · exfalso
    set p := D'.fstGen j with hp
    set x := ρ' γ⁻¹ (Φ D.center) with hx
    have hx1 : level x (D'.null j) < 1 := by
      rw [← level_apply_linearRep (ρ' γ), hx, ← IsometryEquiv.mul_apply, ← map_mul,
        mul_inv_cancel, map_one]
      exact hγ
    have hdist : dist (ρ (φ.symm (γ * p * γ⁻¹)) D.center) D.center = dist (ρ' p x) x := by
      have hy : ρ' γ x = Φ D.center := by
        rw [hx, map_inv, IsometryEquiv.apply_inv_self]
      rw [← Φ.dist_eq, hΦ, φ.apply_symm_apply, ← (ρ' γ).dist_eq (ρ' p x) x, hy, map_mul, map_mul,
        IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← hx]
    have hbb : 0 < -lorentzProd (D'.fstVec j) (D'.fstVec j) := by
      refine (neg_nonneg.2 (lorentzProd_self_nonpos (h'.isFutureNull j)
        (h'.fstVec_perp j))).lt_of_ne fun hb => ?_
      have := h'.gram_pos j
      rw [gram, neg_eq_zero.1 hb.symm] at this
      linarith [sq_nonneg (lorentzProd (D'.fstVec j) (D'.sndVec j))]
    have hlt : cosh (dist (ρ' p x) x) < 1 + -lorentzProd (D'.fstVec j) (D'.fstVec j) / 2 := by
      rw [(h'.isTranslation_fst j).cosh_dist]
      have hlev := (h'.isFutureNull j).level_pos x
      nlinarith [mul_lt_mul_of_pos_right (pow_lt_one₀ hlev.le hx1 two_ne_zero) hbb]
    have hne : φ.symm (γ * p * γ⁻¹) ≠ 1 := by
      rw [ne_eq, map_eq_one_iff _ φ.symm.injective, conj_eq_one_iff]
      intro h1
      have := (h'.isTranslation_fst j).cosh_dist x
      rw [← hp, h1, map_one, IsometryEquiv.coe_one, id_eq, dist_self, cosh_zero] at this
      nlinarith [(h'.isFutureNull j).level_pos x, pow_pos ((h'.isFutureNull j).level_pos x) 2]
    rw [← hdist] at hlt
    rcases lt_or_ge (cosh (dist (ρ (φ.symm (γ * p * γ⁻¹)) D.center) D.center)) D.twiceCosh
      with hc | hc
    · exact hlt.not_ge (hsmall.le_displacement j _ (h.mem_ball_list hc) hne)
    · exact hlt.not_ge ((hsmall.le_twiceCosh j).trans hc)

omit [Group G] in
theorem cosh_dist_lt_of_dist_le {a b Q : ℝ} (hQ : 1 < Q) (hb : 0 ≤ b)
    (hab : b < a + 2 * log Q) : cosh b < Q ^ 2 * cosh a := by
  have hlog : 0 < 2 * log Q := mul_pos two_pos (log_pos hQ)
  calc cosh b < cosh (2 * log Q + a) := by
        rw [cosh_lt_cosh, abs_of_nonneg hb, abs_of_pos (by linarith)]
        linarith
    _ ≤ exp (2 * log Q) * cosh a := by
        rw [← cosh_add_sinh, cosh_add]
        nlinarith [sinh_lt_cosh (x := a), sinh_nonneg_iff.2 hlog.le]
    _ = Q ^ 2 * cosh a := by rw [two_mul, exp_add, exp_log (one_pos.trans hQ), sq]

/-- **The finite list.**  Up to an inner automorphism an isomorphism and its inverse carry given
elements into the lists of certificates of large radius with the same base points. -/
theorem exists_conj_mem_list [Finite J] [Finite J'] [K.Normal] [K.FiniteIndex]
    [K'.Normal] [K'.FiniteIndex] {I I' : Type*} (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1)
    {L : LatticeData G I} {L' : LatticeData G' I'} (h : D.IsCertificate ρ K)
    (h' : D'.IsCertificate ρ' K') (hsmall : D.IsSmallFor D' ρ) (hL : L.IsCertificate ρ K)
    (hL' : L'.IsCertificate ρ' K') (hc : L.center = D.center) (hc' : L'.center = D'.center)
    (S : Finset G) (S' : Finset G')
    (hS : ∀ s ∈ S, D'.bigRadius ^ 2 * cosh (dist (ρ s D.center) D.center) ≤ L'.twiceCosh)
    (hS' : ∀ s ∈ S', D'.bigRadius ^ 2 * cosh (dist (ρ' s D'.center) D'.center) ≤ L.twiceCosh)
    (φ : G ≃* G') (hK : K.map φ.toMonoidHom = K') :
    ∃ γ : G', (∀ s ∈ S, γ⁻¹ * φ s * γ ∈ L'.nearList) ∧
      ∀ s ∈ S', φ.symm (γ * s * γ⁻¹) ∈ L.nearList := by
  obtain ⟨γ, Φ, hΦ, hd⟩ := h.exists_conj_dist_lt htf htf' h' hsmall φ hK
  refine ⟨γ, fun s hs => hL'.mem_ball_list ?_, fun s hs => hL.mem_ball_list ?_⟩
  · rw [hc']
    refine (cosh_dist_lt_of_dist_le h'.one_lt_bigRadius (a := dist (ρ s D.center) D.center)
      dist_nonneg ?_).trans_le (hS s hs)
    have h1 := dist_triangle4 (ρ' (γ⁻¹ * φ s * γ) D'.center) (ρ' (γ⁻¹ * φ s * γ) (Φ D.center))
      (Φ D.center) D'.center
    rw [IsometryEquiv.dist_eq, dist_comm D'.center, ← hΦ, Φ.dist_eq] at h1
    linarith
  · rw [hc]
    refine (cosh_dist_lt_of_dist_le h'.one_lt_bigRadius (a := dist (ρ' s D'.center) D'.center)
      dist_nonneg ?_).trans_le (hS' s hs)
    rw [← Φ.dist_eq, hΦ, φ.apply_symm_apply,
      show γ⁻¹ * (γ * s * γ⁻¹) * γ = s by group]
    have h1 := dist_triangle4 (ρ' s (Φ D.center)) (ρ' s D'.center) D'.center (Φ D.center)
    rw [IsometryEquiv.dist_eq, dist_comm D'.center] at h1
    linarith

end IsCertificate

end LatticeData

end LowDimensionalTopology
