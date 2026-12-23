/-
Cusp stabilisers of certified lattices and their images under isomorphisms.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.IsoList
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.NullRays

/-!
# Cusp stabilisers

The stabiliser of a cusp in a certified group is the set of all elements that keep its null ray;
distinct cosets of stabilisers have different rays.  An isomorphism of certified groups carries
each stabiliser onto a conjugate of exactly one stabiliser, which makes the matrices of the ends
of an isomorphism well defined.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.mem_stab_iff`,
  `LowDimensionalTopology.LatticeData.IsCertificate.eq_of_conj_fst`: uniqueness.
* `LowDimensionalTopology.LatticeData.IsCertificate.exists_map_stab`: the images.
-/

open Real Set Metric Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology

namespace LatticeData

variable {G G' J J' : Type*} [Group G] [Group G'] {D : LatticeData G J} {D' : LatticeData G' J'}
  {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ' : G' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {K : Subgroup G} {K' : Subgroup G'}

namespace IsCertificate

theorem nullAt_isFutureNull (h : D.IsCertificate ρ K) (j : J) (g : G) :
    IsFutureNull (D.nullAt ρ j g) :=
  (h.isFutureNull j).map _

theorem fstVec_self_neg (h : D.IsCertificate ρ K) (j : J) :
    lorentzProd (D.fstVec j) (D.fstVec j) < 0 := by
  refine (lorentzProd_self_nonpos (h.isFutureNull j) (h.fstVec_perp j)).lt_of_ne fun hb => ?_
  have := h.gram_pos j
  rw [gram, hb, zero_mul] at this
  linarith [sq_nonneg (lorentzProd (D.fstVec j) (D.sndVec j))]

/-- Cusps with orthogonal null vectors are equal. -/
theorem eq_of_orthogonal (h : D.IsCertificate ρ K) {i j : J} {g : G}
    (hg : lorentzProd (D.null i) (D.nullAt ρ j g) = 0) : i = j ∧ g ∈ D.stab j := by
  obtain ⟨a, ha, he⟩ := (h.isFutureNull i).exists_smul_eq (h.nullAt_isFutureNull j g) hg
  exact h.eq_of_meet (he ▸ inter_horoball_nonempty_of_eq_smul (h.isFutureNull i) ha)

/-- The stabiliser of a cusp is the set of elements that keep its null vector. -/
theorem mem_stab_iff (h : D.IsCertificate ρ K) {j : J} {g : G} :
    g ∈ D.stab j ↔ D.nullAt ρ j g = D.null j :=
  ⟨h.linearRep_null_of_mem, fun hg =>
      (h.eq_of_orthogonal (by rw [hg]; exact (h.isFutureNull j).1)).2⟩

/-- The coset of a stabiliser is determined by one translation in its conjugate. -/
theorem eq_of_conj_fst (h : D.IsCertificate ρ K) {i j : J} {g : G}
    (hg : g⁻¹ * D.fstGen i * g ∈ D.stab j) : i = j ∧ g ∈ D.stab j := by
  refine h.eq_of_orthogonal ?_
  rw [lorentzProd_comm]
  refine (h.isTranslation_fst i).lorentzProd_eq_zero_of_fix (h.fstVec_perp i)
    (h.fstVec_self_neg i) ?_
  have h1 := h.linearRep_null_of_mem hg
  rw [map_mul, map_mul, mul_apply_eq_comp, map_mul, map_mul, mul_apply_eq_comp] at h1
  rw [nullAt]
  have h2 := congrArg (linearRep (ρ g)) h1
  rwa [← mul_apply_eq_comp (linearRep (ρ g)), ← map_mul, ← map_mul ρ, mul_inv_cancel, map_one,
    map_one, one_apply_eq_self] at h2

/-- There is a positive bound below the displacements of the points near the base point by the
elements of a torsion-free subgroup. -/
theorem exists_one_lt_le_cosh_dist (h : D.IsCertificate ρ K) [Finite J]
    [K.Normal] [K.FiniteIndex] (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) :
    ∃ c : ℝ, 1 < c ∧ ∀ u ∈ K, u ≠ 1 → ∀ x ∈ closedBall D.center (log D.bigRadius),
      c ≤ cosh (dist (ρ u x) x) := by
  have hlat := h.isTorsionFreeLattice htf
  have hR := log_pos h.one_lt_bigRadius
  set S := {q | q ∈ K.map ρ ∧ dist (q D.center) D.center ≤ 2 * log D.bigRadius + 1}
  have hS : S.Finite := hlat.finite_le _ _
  have hpos : ∀ q ∈ S, q ≠ 1 → ∃ c : ℝ, 1 < c ∧
      ∀ x ∈ closedBall D.center (log D.bigRadius), c ≤ cosh (dist (q x) x) := fun q hq hq1 => by
    obtain ⟨x₀, -, hmin⟩ := (isCompact_closedBall D.center (log D.bigRadius)).exists_isMinOn
      ⟨D.center, mem_closedBall_self hR.le⟩
      (f := fun x => cosh (dist (q x) x)) (by fun_prop)
    exact ⟨_, one_lt_cosh.2 (dist_ne_zero.2 fun he => hq1 (hlat.free q hq.1 x₀ he)), hmin⟩
  choose c hc hle using hpos
  classical
  obtain ⟨m, hm1, hm⟩ : ∃ m : ℝ, 1 < m ∧ ∀ q ∈ hS.toFinset,
      m ≤ if hq : q ∈ S ∧ q ≠ 1 then c q hq.1 hq.2 else cosh 1 := by
    refine ⟨(insert (cosh 1) (hS.toFinset.image fun q =>
      if hq : q ∈ S ∧ q ≠ 1 then c q hq.1 hq.2 else cosh 1)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 fun y hy => ?_, fun q hq => Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq))⟩
    rw [Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨q, -, rfl⟩
    · exact one_lt_cosh.2 one_ne_zero
    · split
      · exact hc _ _ _
      · exact one_lt_cosh.2 one_ne_zero
  refine ⟨min m (cosh 1), lt_min hm1 (one_lt_cosh.2 one_ne_zero), fun u hu hu1 x hx => ?_⟩
  have hq1 : ρ u ≠ 1 := fun he => hu1 (h.injective (he.trans (map_one ρ).symm))
  by_cases hd : dist (ρ u D.center) D.center ≤ 2 * log D.bigRadius + 1
  · have hqS : ρ u ∈ S := ⟨⟨u, hu, rfl⟩, hd⟩
    have := hm _ (hS.mem_toFinset.2 hqS)
    rw [dif_pos ⟨hqS, hq1⟩] at this
    exact (min_le_left _ _).trans (this.trans (hle _ hqS hq1 x hx))
  · refine (min_le_right _ _).trans ?_
    rw [cosh_le_cosh, abs_one, abs_of_nonneg dist_nonneg]
    rw [not_le] at hd
    have h1 := dist_triangle4 (ρ u D.center) (ρ u x) x D.center
    rw [IsometryEquiv.dist_eq, dist_comm D.center x] at h1
    linarith [mem_closedBall.1 hx]

/-- The null vector of a translation in the subgroup is on the ray of a translated cusp. -/
theorem exists_nullAt_orthogonal [Finite J'] [K'.Normal] [K'.FiniteIndex]
    (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1) (h' : D'.IsCertificate ρ' K') {u : G'} (huK : u ∈ K')
    (hu1 : u ≠ 1) {n b : (ℝ × EuclideanSpace ℝ (Fin 3))} (hm : IsFutureNull n)
    (htr : IsTranslation n b (ρ' u)) :
    ∃ (j' : J') (γ : G'), lorentzProd (D'.nullAt ρ' j' γ) n = 0 := by
  obtain ⟨c, hc, hle⟩ := h'.exists_one_lt_le_cosh_dist htf'
  set o := D'.center
  obtain ⟨a, ha, hsmall⟩ := htr.exists_pos_forall_cosh_dist_lt hm hc
  set B := horoball (a • n) with hB
  have hcover : B ⊆ ⋃ i : Σ _ : J', G', horoball (D'.nullAt ρ' i.1 i.2) := fun x hx => by
    obtain ⟨γ, hγ⟩ | ⟨j', γ, hγ⟩ := h'.exists_near_or_mem x
    · exfalso
      refine (hsmall x hx).not_ge ?_
      have := hle (γ⁻¹ * u * γ) (by simpa using ‹K'.Normal›.conj_mem u huK γ⁻¹)
        (by simpa [mul_assoc, inv_mul_eq_one] using hu1) (ρ' γ⁻¹ x) (by
          rw [mem_closedBall, ← (ρ' γ).dist_eq, map_inv, IsometryEquiv.apply_inv_self]
          exact hγ.le)
      rwa [map_mul, map_mul, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
        ← IsometryEquiv.mul_apply (ρ' γ), map_inv, mul_inv_cancel, IsometryEquiv.coe_one, id_eq,
        IsometryEquiv.dist_eq] at this
    · exact mem_iUnion.2 ⟨⟨j', γ⟩, hγ⟩
  have hpre : IsPreconnected B := isPreconnected_horoball (hm.smul ha)
  obtain ⟨x₀, -, hx₀⟩ : (Set.univ ∩ B).Nonempty := by
    obtain ⟨x, -, hx⟩ := exists_mem_ball_horoball (hm.smul ha) (x := o)
      (R := |log (level o (a • n))| + 1) (by positivity) (by
        have hp := (hm.smul ha).level_pos o
        calc level o (a • n) =
            exp (log (level o (a • n))) := (exp_log hp).symm
          _ < _ := exp_lt_exp.2
              (by linarith [le_abs_self (log (level o (a • n)))]))
    exact ⟨x, trivial, hx⟩
  obtain ⟨⟨j', γ⟩, hi⟩ := mem_iUnion.1 (hcover hx₀)
  refine ⟨j', γ, ?_⟩
  set U := horoball (D'.nullAt ρ' j' γ) with hU
  set V := ⋃ i : Σ _ : J', G', ⋃ (_ : horoball (D'.nullAt ρ' i.1 i.2) ≠ U),
    horoball (D'.nullAt ρ' i.1 i.2)
  have hsub : B ⊆ U := by
    refine hpre.subset_left_of_subset_union (isOpen_horoball _)
      (isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_horoball _)
      (?_ : Disjoint U V) ?_ ⟨x₀, hx₀, hi⟩
    · refine disjoint_iUnion_right.2 fun i => disjoint_iUnion_right.2 fun hne => ?_
      rw [disjoint_iff_inter_eq_empty]
      by_contra he
      obtain ⟨y, hy, hy'⟩ := nonempty_iff_ne_empty.2 he
      refine hne ?_
      obtain ⟨hij, hmem⟩ := h'.eq_of_meet (i := j') (j := i.1) (g := γ⁻¹ * i.2)
        ⟨ρ' γ⁻¹ y, by rw [mem_horoball, ← level_apply_linearRep (ρ' γ), map_inv,
          IsometryEquiv.apply_inv_self]; exact hy, by
          rw [mem_horoball, nullAt, map_mul, map_mul, mul_apply_eq_comp, level_apply_linearRep]
          exact hy'⟩
      rw [hU, ← hij, nullAt, show i.2 = γ * (γ⁻¹ * i.2) by group, map_mul, map_mul,
        mul_apply_eq_comp, h'.linearRep_null_of_mem (hij ▸ hmem : γ⁻¹ * i.2 ∈ D'.stab j'), nullAt]
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcover hx)
      by_cases he : horoball (D'.nullAt ρ' i.1 i.2) = U
      · exact Or.inl (he ▸ hxi)
      · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨he, hxi⟩⟩)
  have h0 := lorentzProd_eq_zero_of_subset (h'.nullAt_isFutureNull j' γ) (hm.smul ha) hsub
  rw [map_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left ha.ne'

/-- An isometry that conjugates one group to the other carries the horoball of each cusp, scaled
enough, into one horoball of the other. -/
theorem exists_horoball_subset [Finite J'] [K'.Normal] [K'.FiniteIndex]
    (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1)
    (h : D.IsCertificate ρ K) (h' : D'.IsCertificate ρ' K') (φ : G ≃* G')
    (hK : K.map φ.toMonoidHom = K') {Φ : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2}
    (hΦ : ∀ g x, Φ (ρ g x) = ρ' (φ g) (Φ x))
    (j : J) : ∃ (j' : J') (γ : G'),
      lorentzProd (D'.nullAt ρ' j' γ) (linearRep Φ (D.null j)) = 0 := by
  set u := φ (D.fstGen j) with hu
  have huK : u ∈ K' := hK ▸ Subgroup.mem_map_of_mem _ (h.fstGen_mem j)
  have hu1 : u ≠ 1 := by
    rw [hu, ne_eq, map_eq_one_iff _ φ.injective]
    intro h1
    have := (h.isTranslation_fst j).cosh_dist D.center
    rw [h1, map_one, IsometryEquiv.coe_one, id_eq, dist_self, cosh_zero] at this
    nlinarith [h.fstVec_self_neg j, pow_pos ((h.isFutureNull j).level_pos D.center) 2]
  have htr : IsTranslation (linearRep Φ (D.null j)) (linearRep Φ (D.fstVec j)) (ρ' u) := by
    have e : ρ' u = Φ * ρ (D.fstGen j) * Φ⁻¹ := by
      ext x
      simp [IsometryEquiv.mul_apply, hΦ, hu]
    exact e ▸ (h.isTranslation_fst j).conj Φ
  have hm : IsFutureNull (linearRep Φ (D.null j)) := (h.isFutureNull j).map Φ
  exact h'.exists_nullAt_orthogonal htf' huK hu1 hm htr

/-- **Images of cusp stabilisers.**  An isomorphism of certified groups carries each stabiliser
onto a conjugate of a stabiliser. -/
theorem exists_map_stab [Finite J] [Finite J'] [K.Normal] [K.FiniteIndex]
    [K'.Normal] [K'.FiniteIndex] (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ K', IsOfFinOrder g → g = 1) (h : D.IsCertificate ρ K)
    (h' : D'.IsCertificate ρ' K') (φ : G ≃* G') (hK : K.map φ.toMonoidHom = K') (j : J) :
    ∃ (j' : J') (γ : G'), ∀ g, g ∈ D.stab j ↔ γ⁻¹ * φ g * γ ∈ D'.stab j' := by
  obtain ⟨Φ, hΦ⟩ := exists_isometry_conj le_rfl h.injective h'.injective K K'
    (h.isTorsionFreeLattice htf) (h'.isTorsionFreeLattice htf') φ hK
  obtain ⟨j', γ, hγ⟩ := h.exists_horoball_subset htf' h' φ hK hΦ j
  obtain ⟨a, ha, hm⟩ := (h'.nullAt_isFutureNull j' γ).exists_smul_eq ((h.isFutureNull j).map Φ) hγ
  have hL : ∀ g v, linearRep Φ (linearRep (ρ g) v) = linearRep (ρ' (φ g)) (linearRep Φ v) :=
    fun g v => by
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
      congr 2
      ext x
      exact hΦ g x
  have hinj : ∀ {Ψ : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2} {v w : (ℝ × EuclideanSpace ℝ (Fin 3))},
      linearRep Ψ v = linearRep Ψ w → v = w := fun {Ψ v w} e => by
    simpa [linearRep_inv_apply] using congrArg (linearRep Ψ⁻¹) e
  refine ⟨j', γ, fun g => ?_⟩
  rw [h.mem_stab_iff, h'.mem_stab_iff]
  have e : linearRep (ρ' γ) (D'.nullAt ρ' j' (γ⁻¹ * φ g * γ)) =
      linearRep (ρ' (φ g)) (D'.nullAt ρ' j' γ) := by
    simp only [nullAt]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      show γ * (γ⁻¹ * φ g * γ) = φ g * γ by group]
  constructor
  · intro hg
    have := hL g (D.null j)
    rw [show linearRep (ρ g) (D.null j) = D.null j from hg, hm, map_smul] at this
    refine hinj (Ψ := ρ' γ) ?_
    rw [e]
    exact (smul_right_injective _ ha.ne' this).symm
  · intro hg
    rw [hg] at e
    refine hinj (Ψ := Φ) ?_
    rw [nullAt, hL, hm, map_smul]
    exact congrArg (a • ·) e.symm

end IsCertificate

end LatticeData

end LowDimensionalTopology
