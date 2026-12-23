import Canon.Lemmas.VonNeumann.StandardForm.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Supports of vectors of the cone

A projection `p` is carried by a vector `ξ` of the cone when `π(p) ξ = ξ` and `π(x) ξ = 0` forces
`x p = 0`. Every nonzero projection lies above a nonzero carried one, and a projection that is the
supremum of countably many orthogonal carried projections is carried.

## Main results

* `VonNeumannAlgebra.StandardForm.exists_carried_le`: carried projections are total.
* `VonNeumannAlgebra.StandardForm.exists_isCarried_of_countable`: countable orthogonal sums.
* `VonNeumannAlgebra.StandardForm.exists_carried_both_le`: projections carried in two standard
  forms at once are total.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

namespace StandardForm

variable (S : StandardForm M)

/-- A vector of the cone with support the projection `p`. -/
structure IsCarried (p : M.toStarSubalgebra) (ξ : S.space) : Prop where
  /-- `p` is a projection. -/
  isStarProjection : IsStarProjection p
  /-- The vector lies in the cone. -/
  mem_cone : ξ ∈ S.cone
  /-- `p` fixes the vector. -/
  rep_apply : S.rep p ξ = ξ
  /-- The vector separates the algebra to the left of `p`. -/
  mul_eq_zero : ∀ x, S.rep x ξ = 0 → x * p = 0

variable {S}

/-- The mirror image of `p` fixes the vector. -/
theorem IsCarried.right_apply {p : M.toStarSubalgebra} {ξ : S.space} (h : S.IsCarried p ξ) :
    (S.right p).unop ξ = ξ := by
  rw [S.right_apply_of_isSelfAdjoint h.isStarProjection.isSelfAdjoint, S.J_of_mem_cone ξ h.mem_cone,
    h.rep_apply, S.J_of_mem_cone ξ h.mem_cone]

/-- A nonzero projection under `p` does not kill the vector. -/
theorem IsCarried.rep_apply_ne_zero {p g : M.toStarSubalgebra} {ξ : S.space}
    (h : S.IsCarried p ξ) (hg : g ≠ 0) (hgp : g * p = g) : S.rep g ξ ≠ 0 := fun h0 =>
  hg (hgp.symm.trans (h.mul_eq_zero g h0))

variable (S)

/-- **Carried projections are total.** -/
theorem exists_carried_le {r : M.toStarSubalgebra} (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ p ξ, p ≠ 0 ∧ r * p = p ∧ S.IsCarried p ξ := by
  obtain ⟨η, hη, hη0⟩ : ∃ η ∈ S.cone, S.rep r ((S.right r).unop η) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h : S.rep r ∘L (S.right r).unop = 0 := S.eq_zero_of_forall_cone hc
    refine hr0 ?_
    have h' := S.mul_eq_zero_of_rep_mul_right hr.isSelfAdjoint fun v =>
      congrArg (fun A : S.space →L[ℂ] S.space => A v) h
    rwa [hr.isIdempotentElem.eq] at h'
  set ξ := S.rep r ((S.right r).unop η)
  have hξ : ξ ∈ S.cone := S.rep_right_mem_cone hr.isSelfAdjoint hη
  have hrξ : S.rep r ξ = ξ := by
    rw [← S.rep_mul_apply, hr.isIdempotentElem.eq]
  set W := Bicommutant.orbitClosure S.algebra.commutant.toStarSubalgebra ξ
  have hWmem : W.starProjection ∈ S.algebra := by
    refine (SetLike.ext_iff.1 (commutant_commutant S.algebra) _).1
      (mem_commutant_iff.2 fun g hg => ?_)
    exact Bicommutant.starProjection_orbitClosure_mem_centralizer _ ξ g hg
  obtain ⟨p, hp⟩ := IsNormalMap.mem_range.1 hWmem
  have hWξ : W.starProjection ξ = ξ :=
    Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure _ ξ)
  have hproj : IsStarProjection p :=
    ⟨S.rep_injective (by rw [map_mul, hp]; exact isStarProjection_starProjection.isIdempotentElem),
      S.rep_injective (by rw [map_star, hp]; exact isStarProjection_starProjection.isSelfAdjoint)⟩
  have hkill : ∀ x : M.toStarSubalgebra, S.rep x ξ = 0 → ∀ w ∈ W, S.rep x w = 0 := by
    intro x hx w hw
    have hw' : w ∈ closure (Bicommutant.orbit S.algebra.commutant.toStarSubalgebra ξ : Set S.space) :=
      hw
    refine (isClosed_eq (S.rep x).continuous continuous_const).closure_subset_iff.2 ?_ hw'
    rintro _ ⟨b, hb, rfl⟩
    have h := congrArg (fun A : S.space →L[ℂ] S.space => A ξ)
      (mem_commutant_iff.1 hb _ (S.rep_mem_algebra x))
    simp only [mul_apply_eq_comp] at h
    rw [Set.mem_ofPred_eq]
    exact h.trans (by rw [hx, map_zero])
  refine ⟨p, ξ, fun h0 => hη0 ?_, ?_, hproj, hξ, by rw [hp, hWξ], fun x hx => ?_⟩
  · rw [h0, map_zero] at hp
    rw [← hWξ, ← hp, zero_apply]
  · refine (S.rep_injective (ContinuousLinearMap.ext fun v => ?_))
    rw [S.rep_mul_apply, hp]
    have h1 := hkill (1 - r) (by rw [map_sub, map_one, sub_apply, one_apply_eq_self, hrξ,
      sub_self]) _ (W.starProjection_apply_mem v)
    rw [map_sub, map_one, sub_apply, one_apply_eq_self, sub_eq_zero] at h1
    exact h1.symm
  · refine S.rep_injective (ContinuousLinearMap.ext fun v => ?_)
    rw [S.rep_mul_apply, hp, map_zero, zero_apply, hkill x hx _ (W.starProjection_apply_mem v)]

/-- **A countable orthogonal sum of carried projections is carried.** -/
theorem exists_isCarried_of_countable {P : Set M.toStarSubalgebra} (hPc : P.Countable)
    (hP : ∀ p ∈ P, ∃ ξ, S.IsCarried p ξ) (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0)
    {e : M.toStarSubalgebra} (he : IsSupProjection (Subtype.val '' P) (e : H →L[ℂ] H)) :
    ∃ ξ, S.IsCarried e ξ := by
  classical
  choose ξ hξ using fun p : P => hP p p.2
  have : Countable P := hPc.to_subtype
  let _ : Encodable P := Encodable.ofCountable P
  let c : P → ℝ := fun p => (1 / 2) ^ Encodable.encode p / (‖ξ p‖ + 1)
  have hc : ∀ p, 0 < c p := fun p => by positivity
  have hsum : Summable fun p : P => (c p : ℂ) • ξ p := by
    refine Summable.of_norm_bounded
      ((summable_geometric_two).comp_injective Encodable.encode_injective) fun p => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc p).le, Function.comp_apply]
    have h1 : (0 : ℝ) ≤ (1 / 2) ^ Encodable.encode p := by positivity
    have h2 : (0 : ℝ) < ‖ξ p‖ + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    nlinarith [norm_nonneg (ξ p)]
  refine ⟨∑' p : P, (c p : ℂ) • ξ p, ?_, ?_, ?_, fun x hx => ?_⟩
  · exact ⟨Subtype.ext he.isStarProjection.isIdempotentElem,
      Subtype.ext he.isStarProjection.isSelfAdjoint⟩
  · refine S.isClosed_cone.mem_of_tendsto hsum.hasSum (.of_forall fun F => ?_)
    exact Finset.sum_induction _ (· ∈ S.cone) (fun _ _ => S.add_mem_cone) S.zero_mem_cone
      fun p _ => S.smul_mem_cone (hc p).le (hξ p).mem_cone
  · rw [(S.rep e).map_tsum hsum]
    refine tsum_congr fun p => ?_
    rw [map_smul]
    conv_lhs => rw [← (hξ p).rep_apply, ← S.rep_mul_apply]
    rw [show e * (p : M.toStarSubalgebra) = p from
      Subtype.ext (he.mul_eq _ ⟨_, p.2, rfl⟩), (hξ p).rep_apply]
  have hxp : ∀ p : P, x * (p : M.toStarSubalgebra) = 0 := fun p => by
    refine (hξ p).mul_eq_zero x ?_
    have hA := congrArg ((S.right (p : M.toStarSubalgebra)).unop) hx
    rw [← S.rep_right_comm, map_zero, ContinuousLinearMap.map_tsum _ hsum,
      tsum_eq_single p fun q hq => ?_, map_smul, (hξ p).right_apply, map_smul] at hA
    · exact (smul_eq_zero.1 hA).resolve_left (Complex.ofReal_ne_zero.2 (hc p).ne')
    · rw [map_smul, ← (hξ q).right_apply, ← mul_apply_eq_comp, ← MulOpposite.unop_mul,
        ← map_mul, horth q q.2 p p.2 fun h => hq (Subtype.ext h), map_zero, MulOpposite.unop_zero,
        zero_apply, smul_zero]
  refine Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  refine Set.EqOn.closure (f := (x : H →L[ℂ] H)) (g := fun _ => 0) (fun d hd => ?_)
    (x : H →L[ℂ] H).continuous continuous_const (he.apply_mem v)
  refine LinearMap.eqOn_span (f := (x : H →L[ℂ] H).toLinearMap) (g := 0) ?_ hd
  rintro _ ⟨_, ⟨p, hp, rfl⟩, u, rfl⟩
  exact congrArg (fun A : M.toStarSubalgebra => (A : H →L[ℂ] H) u) (hxp ⟨p, hp⟩)

/-- Only countably many orthogonal projections fail to kill a vector. -/
theorem countable_of_orthogonal {P : Set M.toStarSubalgebra} (hP : ∀ p ∈ P, IsStarProjection p)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) (ξ : S.space)
    (hne : ∀ p ∈ P, S.rep p ξ ≠ 0) : P.Countable := by
  classical
  have hsum : Summable fun p : P => (⟪ξ, S.rep p ξ⟫_ℂ).re := by
    have hval : ∀ p : P, (⟪ξ, S.rep p ξ⟫_ℂ).re = ‖S.rep p ξ‖ ^ 2 := fun p => by
      have h := (hP p p.2).map S.rep
      conv_lhs => rw [← h.isIdempotentElem.eq, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        h.isSelfAdjoint.star_eq]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    refine summable_of_sum_le (c := ‖ξ‖ ^ 2) (fun p => by rw [hval]; positivity) fun F => ?_
    have hF : IsStarProjection (∑ p ∈ F, (p : M.toStarSubalgebra)) := by
      constructor
      · show (∑ p ∈ F, (p : M.toStarSubalgebra)) * (∑ p ∈ F, (p : M.toStarSubalgebra)) = _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.sum_mul, Finset.sum_eq_single p (fun q _ hne => horth q q.2 p p.2 fun h =>
          hne (Subtype.ext h)) (fun h => absurd hp h), (hP p p.2).isIdempotentElem.eq]
      · rw [IsSelfAdjoint, star_sum]
        exact Finset.sum_congr rfl fun p _ => (hP p p.2).isSelfAdjoint.star_eq
    rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← map_sum]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [sq]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ξ)
    refine ((S.rep _).le_opNorm ξ).trans (mul_le_of_le_one_left (norm_nonneg ξ) ?_)
    exact IsStarProjection.norm_le _ (hF.map S.rep)
  have hsupp : Function.support (fun p : P => (⟪ξ, S.rep p ξ⟫_ℂ).re) = Set.univ := by
    refine Set.eq_univ_of_forall fun p h0 => hne p p.2 ?_
    have h := (hP p p.2).map S.rep
    dsimp only at h0
    rw [← h.isIdempotentElem.eq, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, h.isSelfAdjoint.star_eq] at h0
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans h0))
  have := hsum.countable_support
  rw [hsupp] at this
  exact Set.countable_coe_iff.1 (Set.countable_univ_iff.1 this)

variable (S' : StandardForm M)

/-- **Projections carried in two standard forms at once are total.** -/
theorem exists_carried_both_le {r : M.toStarSubalgebra} (hr : IsStarProjection r) (hr0 : r ≠ 0) :
    ∃ p, p ≠ 0 ∧ r * p = p ∧ (∃ ξ, S.IsCarried p ξ) ∧ ∃ η, S'.IsCarried p η := by
  obtain ⟨p, ξ, hp0, hrp, hξ⟩ := S.exists_carried_le hr hr0
  refine ⟨p, hp0, hrp, ⟨ξ, hξ⟩, ?_⟩
  obtain ⟨Q, hQ, hQorth, hQmax⟩ := exists_isStarProjection_maximal fun g : H →L[ℂ] H =>
    ∃ hg : g ∈ M, g ≠ 0 ∧ (p : H →L[ℂ] H) * g = g ∧ ∃ η, S'.IsCarried ⟨g, hg⟩ η
  obtain ⟨e, heM, he⟩ := exists_supProjection M (P := Q) fun g hg => (hQ g hg).2.1
  have hpp : IsStarProjection (p : H →L[ℂ] H) := hξ.isStarProjection.map M.toStarSubalgebra.subtype
  have hpe : (p : H →L[ℂ] H) * e = e := he.mul_eq_of_forall fun g hg => (hQ g hg).2.2.2.1
  have hsub : IsStarProjection ((p : H →L[ℂ] H) - e) :=
    he.isStarProjection.sub_of_mul_eq_right hpp hpe
  have hep : e = p := by
    by_contra hne
    let d : M.toStarSubalgebra := ⟨(p : H →L[ℂ] H) - e, sub_mem p.2 heM⟩
    have hd : IsStarProjection d :=
      ⟨Subtype.ext hsub.isIdempotentElem, Subtype.ext hsub.isSelfAdjoint⟩
    have hd0 : d ≠ 0 := fun h => hne (sub_eq_zero.1 (congrArg Subtype.val h)).symm
    obtain ⟨g, η, hg0, hgle, hη⟩ := S'.exists_carried_le hd hd0
    have hgle' : ((p : H →L[ℂ] H) - e) * g = g := congrArg Subtype.val hgle
    have hgp : IsStarProjection (g : H →L[ℂ] H) :=
      hη.isStarProjection.map M.toStarSubalgebra.subtype
    have hpg : (p : H →L[ℂ] H) * g = g := by
      rw [← hgle', ← mul_assoc, mul_sub, hpp.isIdempotentElem.eq, hpe]
    refine hg0 (Subtype.ext (hQmax g hgp ⟨g.2, fun h => hg0 (Subtype.ext h), hpg, η, hη⟩
      fun q hq => ?_))
    have hge : (g : H →L[ℂ] H) * ((p : H →L[ℂ] H) - e) = g := by
      have := congrArg star hgle'
      rwa [star_mul, hgp.isSelfAdjoint.star_eq, hsub.isSelfAdjoint.star_eq] at this
    rw [← hge, mul_assoc, sub_mul, (hQ q hq).2.2.2.1, he.mul_eq q hq, sub_self, mul_zero]
  subst hep
  refine S'.exists_isCarried_of_countable (P := {g : M.toStarSubalgebra | (g : H →L[ℂ] H) ∈ Q})
    ?_ ?_ (fun g hg g' hg' hne => Subtype.ext (hQorth _ hg _ hg' fun h => hne (Subtype.ext h))) ?_
  · refine S.countable_of_orthogonal (fun g hg => ?_) (fun g hg g' hg' hne =>
      Subtype.ext (hQorth _ hg _ hg' fun h => hne (Subtype.ext h))) ξ fun g hg => ?_
    · exact ⟨Subtype.ext (hQ _ hg).1.isIdempotentElem, Subtype.ext (hQ _ hg).1.isSelfAdjoint⟩
    · refine hξ.rep_apply_ne_zero (fun h => (hQ _ hg).2.2.1 (congrArg Subtype.val h)) ?_
      have := congrArg star (hQ _ hg).2.2.2.1
      rw [star_mul, (hQ _ hg).1.isSelfAdjoint.star_eq, hpp.isSelfAdjoint.star_eq] at this
      exact Subtype.ext this
  · intro g hg
    exact (hQ _ hg).2.2.2.2
  · have hset : Subtype.val '' {g : M.toStarSubalgebra | (g : H →L[ℂ] H) ∈ Q} = Q :=
      Set.ext fun g => ⟨fun ⟨g', hg', e⟩ => e ▸ hg', fun hg => ⟨⟨g, (hQ g hg).2.1⟩, hg, rfl⟩⟩
    rw [hset]
    exact he

end StandardForm

end VonNeumannAlgebra
