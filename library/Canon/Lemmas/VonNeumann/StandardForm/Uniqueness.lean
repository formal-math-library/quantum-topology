import Canon.Lemmas.VonNeumann.StandardForm.Corner
import Canon.Lemmas.VonNeumann.NormalHom.Structure

/-!
# Uniqueness of the standard form

Any two standard forms of a von Neumann algebra are unitarily equivalent by exactly one unitary
that intertwines the representations and carries one cone onto the other; it then intertwines
the conjugations and the right actions too (Haagerup).

The unitary is assembled from those between corners: the projections carried by vectors of both
cones have supremum `1`, the finite sums of an orthogonal family of them give a compatible family
of partial isometries, and these converge strongly.

## Main results

* `VonNeumannAlgebra.StandardForm.exists_unitary`: existence of the unitary.
* `VonNeumannAlgebra.StandardForm.unitary_unique`: its uniqueness.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

/-- Contractions converging strongly to the identity, applied to a converging family. -/
theorem tendsto_apply_apply_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {α : Type*} {l : Filter α} {A : α → E →L[ℂ] E} (hA : ∀ i v, ‖A i v‖ ≤ ‖v‖)
    (h : ∀ v, Tendsto (fun i => A i v) l (𝓝 v)) {a : α → E} {b : E}
    (ha : Tendsto a l (𝓝 b)) : Tendsto (fun i => A i (a i)) l (𝓝 b) := by
  have h2 : Tendsto (fun i => A i (a i - b)) l (𝓝 0) :=
    squeeze_zero_norm (fun i => hA i _) (by simpa using (ha.sub_const b).norm)
  have h3 := h2.add (h b)
  simp only [map_sub, sub_add_cancel, zero_add] at h3
  exact h3

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

namespace StandardForm

variable (S S' : StandardForm M)

/-- A linear map intertwining the cones intertwines the conjugations. -/
theorem map_J_of_mapsTo_cone (R : S.space →L[ℂ] S'.space) (h : ∀ ξ ∈ S.cone, R ξ ∈ S'.cone)
    (v : S.space) : R (S.J v) = S'.J (R v) := by
  refine S.cone_induction (P := fun v => R (S.J v) = S'.J (R v))
    (isClosed_eq (R.continuous.comp S.J.continuous) (S'.J.continuous.comp R.continuous))
    (fun a b ha hb => by simp only [map_add, ha, hb])
    (fun c a ha => by simp [map_smulₛₗ, ha]) (fun ξ hξ => ?_) v
  rw [S.J_of_mem_cone ξ hξ, S'.J_of_mem_cone _ (h ξ hξ)]

/-- A map of cones that intertwines one projection intertwines the compressions to its corner. -/
theorem map_rep_right_of_mapsTo_cone (R : S.space →L[ℂ] S'.space)
    (h : ∀ ξ ∈ S.cone, R ξ ∈ S'.cone) {p : M.toStarSubalgebra} (hp : IsSelfAdjoint p)
    (hR : ∀ v, R (S.rep p v) = S'.rep p (R v)) (v : S.space) :
    R (S.rep p ((S.right p).unop v)) = S'.rep p ((S'.right p).unop (R v)) := by
  rw [hR, S.right_apply_of_isSelfAdjoint hp, S.map_J_of_mapsTo_cone S' R h, hR,
    S.map_J_of_mapsTo_cone S' R h, S'.right_apply_of_isSelfAdjoint hp]

/-- A partial isometry from the corner of `p` in one standard form to that in the other, which
intertwines `p M p` and maps cone into cone. -/
structure IsPartialIntertwiner (p : M.toStarSubalgebra) (R : S.space →L[ℂ] S'.space) : Prop where
  /-- Its initial space is the corner. -/
  norm_apply : ∀ v, ‖R v‖ = ‖S.rep p ((S.right p).unop v)‖
  /-- It maps cone into cone. -/
  mem_cone : ∀ ξ ∈ S.cone, R ξ ∈ S'.cone
  /-- It intertwines the corner algebra. -/
  map_rep : ∀ x, p * x * p = x → ∀ v, R (S.rep x v) = S'.rep x (R v)

variable {S S'}

/-- The contraction property of a partial intertwiner. -/
theorem IsPartialIntertwiner.norm_apply_le {p : M.toStarSubalgebra} {R : S.space →L[ℂ] S'.space}
    (hR : S.IsPartialIntertwiner S' p R) (hp : IsStarProjection p) (v : S.space) :
    ‖R v‖ ≤ ‖v‖ := by
  rw [hR.norm_apply, ← S.starProjection_cornerRange p hp]
  exact Submodule.norm_starProjection_apply_le _ v

/-- A partial intertwiner factors through the corner. -/
theorem IsPartialIntertwiner.apply_proj {p : M.toStarSubalgebra} {R : S.space →L[ℂ] S'.space}
    (hR : S.IsPartialIntertwiner S' p R) (hp : IsStarProjection p) (v : S.space) :
    R (S.rep p ((S.right p).unop v)) = R v := by
  refine sub_eq_zero.1 (norm_eq_zero.1 ?_)
  have hidem : S.rep p ((S.right p).unop (S.rep p ((S.right p).unop v))) =
      S.rep p ((S.right p).unop v) := by
    rw [← S.mem_cornerRange, ← S.starProjection_cornerRange p hp]
    exact Submodule.starProjection_apply_mem _ v
  rw [← map_sub, hR.norm_apply, map_sub, map_sub, hidem, sub_self, norm_zero]

variable (S S')

/-- **Uniqueness on a corner**: an isometry of the corner space of `p` into the other corner
space that intertwines `p M p` and the cones is the given unitary. -/
theorem eq_cornerUnitary {p : M.toStarSubalgebra} [CompleteSpace (cornerSpace p)]
    (hp : (cornerSpace p).starProjection = (p : H →L[ℂ] H)) {ξ : S.space} (hξ : S.IsCarried p ξ)
    (U : S.cornerRange p ≃ₗᵢ[ℂ] S'.cornerRange p)
    (hU : ∀ T w, U (S.cornerRep p hp T w) = S'.cornerRep p hp T (U w))
    (hUC : ∀ w : S.cornerRange p, (w : S.space) ∈ S.cone ↔ (U w : S'.space) ∈ S'.cone)
    (R : S.space →L[ℂ] S'.space) (hmem : ∀ w : S.cornerRange p, R w ∈ S'.cornerRange p)
    (hnorm : ∀ w : S.cornerRange p, ‖R w‖ = ‖w‖) (hC : ∀ η ∈ S.cone, R η ∈ S'.cone)
    (hR : ∀ T (w : S.cornerRange p), R (S.rep (cornerLift p hp T) w) =
      S'.rep (cornerLift p hp T) (R w)) (w : S.cornerRange p) : R w = U w := by
  let R₀ : S.cornerRange p →L[ℂ] S'.cornerRange p :=
    (R ∘L (S.cornerRange p).subtypeL).codRestrict _ hmem
  let Ui : S'.cornerRange p →L[ℂ] S.cornerRange p :=
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUi : ∀ T v, Ui (S'.cornerRep p hp T v) = S.cornerRep p hp T (Ui v) := fun T v =>
    U.injective (by
      show U (U.symm _) = U (S.cornerRep p hp T (U.symm v))
      rw [U.apply_symm_apply, hU, U.apply_symm_apply])
  have h1 : Ui ∘L R₀ = 1 := by
    refine (S.isConeConjugation_corner p hp hξ).eq_one_of_isometry
      (S.isCyclicSeparating_corner p hp hξ) (fun v => (U.symm.norm_map (R₀ v)).trans (hnorm v))
      (mem_commutant_iff.2 fun g hg => ContinuousLinearMap.ext fun v => ?_) fun η hη => ?_
    · obtain ⟨T, rfl⟩ := IsNormalMap.mem_range.1 hg
      show S.cornerRep p hp T (Ui (R₀ v)) = Ui (R₀ (S.cornerRep p hp T v))
      rw [← hUi]
      exact congrArg Ui (Subtype.ext (hR T v).symm)
    · show ((U.symm (R₀ η) : S.cornerRange p) : S.space) ∈ S.cone
      rw [hUC, U.apply_symm_apply]
      exact hC _ hη
  have h2 : U.symm (R₀ w) = w :=
    congrArg (fun A : S.cornerRange p →L[ℂ] S.cornerRange p => A w) h1
  calc R w = (R₀ w : S'.space) := rfl
    _ = (U w : S'.space) := congrArg Subtype.val
      ((U.apply_symm_apply (R₀ w)).symm.trans (congrArg U h2))

/-- A map that is a partial intertwiner for a larger projection agrees on the corner of a smaller
one with the unitary of that corner. -/
theorem IsPartialIntertwiner.eq_cornerUnitary {g p : M.toStarSubalgebra}
    [CompleteSpace (cornerSpace p)] {hp : (cornerSpace p).starProjection = (p : H →L[ℂ] H)}
    {ξ : S.space} (hξ : S.IsCarried p ξ) {U : S.cornerRange p ≃ₗᵢ[ℂ] S'.cornerRange p}
    (hU : ∀ T w, U (S.cornerRep p hp T w) = S'.cornerRep p hp T (U w))
    (hUC : ∀ w : S.cornerRange p, (w : S.space) ∈ S.cone ↔ (U w : S'.space) ∈ S'.cone)
    {R : S.space →L[ℂ] S'.space} (hR : S.IsPartialIntertwiner S' g R) (hg : IsStarProjection g)
    (hgp : g * p = p) (w : S.cornerRange p) : R w = U w := by
  have hps := hξ.isStarProjection
  have hpg : p * g = p := by
    have := congrArg star hgp
    rwa [star_mul, hg.isSelfAdjoint.star_eq, hps.isSelfAdjoint.star_eq] at this
  have hfix : ∀ x, p * x * p = x → g * x * g = x := fun x hx => by
    rw [← hx]
    calc g * (p * x * p) * g = (g * p) * x * (p * g) := by simp only [mul_assoc]
      _ = p * x * p := by rw [hgp, hpg]
  have hp' : ∀ v, R (S.rep p v) = S'.rep p (R v) :=
    hR.map_rep p (hfix p (by rw [hps.isIdempotentElem.eq, hps.isIdempotentElem.eq]))
  refine S.eq_cornerUnitary S' hp hξ U hU hUC R (fun w => ?_) (fun w => ?_) hR.mem_cone
    (fun T w => hR.map_rep _ (hfix _ (by rw [self_mul_cornerLift, cornerLift_mul_self])) w) w
  · rw [S'.mem_cornerRange, ← S.map_rep_right_of_mapsTo_cone S' R hR.mem_cone
      hps.isSelfAdjoint hp', (S.mem_cornerRange p).1 w.2]
  · obtain ⟨h1, h2⟩ := S.rep_apply_of_mem_cornerRange p hps w.2
    have hq : (S.right g).unop (w : S.space) = w := by
      conv_lhs => rw [← h2, ← mul_apply_eq_comp (S.right g).unop, ← MulOpposite.unop_mul,
        ← map_mul, hpg, h2]
    have hl : S.rep g (w : S.space) = w := by
      conv_lhs => rw [← h1, ← S.rep_mul_apply, hgp, h1]
    rw [hR.norm_apply, hq, hl]
    rfl

/-- **Partial intertwiners exist** for projections carried in both standard forms, and agree on
smaller corners. -/
theorem exists_isPartialIntertwiner {p : M.toStarSubalgebra} {ξ : S.space}
    (hξ : S.IsCarried p ξ) {η : S'.space} (hη : S'.IsCarried p η) :
    ∃ R, S.IsPartialIntertwiner S' p R ∧ ∀ g G, IsStarProjection g → g * p = p →
      S.IsPartialIntertwiner S' g G → ∀ v, R v = G (S.rep p ((S.right p).unop v)) := by
  have hps := hξ.isStarProjection
  obtain ⟨_, hW⟩ := exists_starProjection_cornerSpace hps
  have : CompleteSpace (cornerSpace p) := (ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (hps.map M.toStarSubalgebra.subtype).isIdempotentElem).completeSpace_coe
  have hp : (cornerSpace p).starProjection = (p : H →L[ℂ] H) := hW.symm
  obtain ⟨U, hU, hUC⟩ := S.exists_corner_intertwiner p hp hξ S' hη
  let P := (S.cornerRange p).orthogonalProjectionOnto
  have hP : ∀ v, (P v : S.space) = S.rep p ((S.right p).unop v) := fun v =>
    (Submodule.coe_orthogonalProjectionOnto_apply _ v).trans (S.starProjection_cornerRange p hps v)
  refine ⟨(S'.cornerRange p).subtypeL ∘L U.toContinuousLinearEquiv.toContinuousLinearMap ∘L P,
    ⟨fun v => ?_, fun ζ hζ => ?_, fun x hx v => ?_⟩, fun g G hg hgp hG v => ?_⟩
  · show ‖((U (P v) : S'.cornerRange p) : S'.space)‖ = _
    rw [← hP]
    exact U.norm_map (P v)
  · refine (hUC _).1 ?_
    show ((P ζ : S.cornerRange p) : S.space) ∈ S.cone
    rw [hP]
    exact S.rep_right_mem_cone hps.isSelfAdjoint hζ
  · obtain ⟨T, hT⟩ := exists_cornerLift_eq p hp x
    rw [hx] at hT
    have e : P (S.rep x v) = S.cornerRep p hp T (P v) := Subtype.ext (by
      rw [coe_cornerRep_apply, hP, hP, ← hT, ← S.rep_right_comm (cornerLift p hp T) p,
        ← S.rep_mul_apply, ← S.rep_mul_apply, cornerLift_mul_self, self_mul_cornerLift])
    show ((U (P (S.rep x v)) : S'.cornerRange p) : S'.space) = S'.rep x (U (P v) : S'.space)
    rw [e, hU, coe_cornerRep_apply, hT]
  · show ((U (P v) : S'.cornerRange p) : S'.space) = _
    rw [← hG.eq_cornerUnitary S S' hξ hU hUC hg hgp (P v), hP]

/-- Finite orthogonal sums of projections carried in both standard forms are carried in both. -/
theorem exists_isCarried_sum {P : Set M.toStarSubalgebra}
    (hP : ∀ p ∈ P, ∃ ξ, S.IsCarried p ξ) (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0)
    (F : Finset P) : ∃ ξ, S.IsCarried (∑ p ∈ F, (p : M.toStarSubalgebra)) ξ := by
  classical
  have hproj : ∀ p ∈ P, IsStarProjection p := fun p hp => (hP p hp).choose_spec.isStarProjection
  set F' : Set M.toStarSubalgebra := ↑(F.image Subtype.val)
  have hF' : F' ⊆ P := fun p hp => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact q.2
  refine S.exists_isCarried_of_countable (P := F') (Finset.countable_toSet _)
    (fun p hp => hP p (hF' hp)) (fun p hp q hq => horth p (hF' hp) q (hF' hq)) ?_
  set e := ∑ p ∈ F, (p : M.toStarSubalgebra)
  have hfix : ∀ q ∈ F, e * (q : M.toStarSubalgebra) = q := fun q hq => by
    rw [Finset.sum_mul, Finset.sum_eq_single q (fun r _ hne => horth r r.2 q q.2 fun h =>
      hne (Subtype.ext h)) (fun h => absurd hq h), (hproj q q.2).isIdempotentElem.eq]
  have he : IsStarProjection e := by
    constructor
    · show e * e = e
      conv_lhs => arg 2; rw [show e = ∑ p ∈ F, (p : M.toStarSubalgebra) from rfl]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hfix
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun p _ => (hproj p p.2).isSelfAdjoint.star_eq
  refine ⟨he.map M.toStarSubalgebra.subtype, ?_, fun v => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact congrArg Subtype.val (hfix q hq)
  · rw [AddSubmonoidClass.coe_finsetSum, sum_apply]
    refine Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun q hq => ?_)
    exact Submodule.subset_span
      ⟨_, ⟨q, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hq), rfl⟩, v, rfl⟩

/-- An orthogonal family of projections carried in both standard forms, with supremum `1`. -/
theorem exists_carried_family : ∃ P : Set M.toStarSubalgebra,
    (∀ p ∈ P, (∃ ξ, S.IsCarried p ξ) ∧ ∃ η, S'.IsCarried p η) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) ∧
      IsSupProjection (Subtype.val '' P) (1 : H →L[ℂ] H) := by
  obtain ⟨Q, hQ, hQorth, hQmax⟩ := exists_isStarProjection_maximal fun g : H →L[ℂ] H =>
    ∃ hg : g ∈ M, (∃ ξ, S.IsCarried ⟨g, hg⟩ ξ) ∧ ∃ η, S'.IsCarried ⟨g, hg⟩ η
  obtain ⟨e, heM, he⟩ := exists_supProjection M (P := Q) fun g hg => (hQ g hg).2.choose
  have he1 : e = 1 := by
    by_contra hne
    let d : M.toStarSubalgebra := ⟨1 - e, sub_mem (one_mem M) heM⟩
    have hsub := he.isStarProjection.one_sub
    have hd : IsStarProjection d :=
      ⟨Subtype.ext hsub.isIdempotentElem, Subtype.ext hsub.isSelfAdjoint⟩
    have hd0 : d ≠ 0 := fun h => hne (sub_eq_zero.1 (congrArg Subtype.val h)).symm
    obtain ⟨g, hg0, hdg, hgS, hgS'⟩ := S.exists_carried_both_le S' hd hd0
    have hgp : IsStarProjection (g : H →L[ℂ] H) :=
      hgS.choose_spec.isStarProjection.map M.toStarSubalgebra.subtype
    have hge : (g : H →L[ℂ] H) * (1 - e) = g := by
      have hdg' : (1 - e) * (g : H →L[ℂ] H) = g := congrArg Subtype.val hdg
      have := congrArg star hdg'
      rwa [star_mul, hgp.isSelfAdjoint.star_eq, hsub.isSelfAdjoint.star_eq] at this
    refine hg0 (Subtype.ext (hQmax g hgp ⟨g.2, hgS, hgS'⟩ fun q hq => ?_))
    rw [← hge, mul_assoc, sub_mul, one_mul, he.mul_eq q hq, sub_self, mul_zero]
  subst he1
  have hset : Subtype.val '' {g : M.toStarSubalgebra | (g : H →L[ℂ] H) ∈ Q} = Q :=
    Set.ext fun g => ⟨fun ⟨g', hg', h⟩ => h ▸ hg',
      fun hg => ⟨⟨g, (hQ g hg).2.choose⟩, hg, rfl⟩⟩
  exact ⟨{g | (g : H →L[ℂ] H) ∈ Q}, fun p hp => (hQ _ hp).2.choose_spec,
    fun p hp q hq hne => Subtype.ext (hQorth _ hp _ hq fun h => hne (Subtype.ext h)),
    by rw [hset]; exact he⟩

/-- The partial sums of such a family act as the identity in the limit. -/
theorem tendsto_rep_sum {P : Set M.toStarSubalgebra} (hP : ∀ p ∈ P, IsStarProjection p)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0)
    (hsup : IsSupProjection (Subtype.val '' P) (1 : H →L[ℂ] H)) (v : S.space) :
    Tendsto (fun F : Finset P => S.rep (∑ p ∈ F, (p : M.toStarSubalgebra)) v) atTop (𝓝 v) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F₀, hF₀P, hF₀⟩ :=
    IsNormalMap.isCompletelyAdditive S.rep S.rep_normal P 1 hP horth hsup v ε hε
  refine ⟨F₀.subtype (· ∈ P), fun F hF => ?_⟩
  have hsum : ∑ p ∈ F₀.subtype (· ∈ P), (p : M.toStarSubalgebra) = ∑ p ∈ F₀, p :=
    Finset.sum_subtype_of_mem (fun p => p) fun p hp => hF₀P (Finset.mem_coe.2 hp)
  set e₀ := ∑ p ∈ F₀.subtype (· ∈ P), (p : M.toStarSubalgebra)
  set e := ∑ p ∈ F, (p : M.toStarSubalgebra)
  have hfix : ∀ q ∈ F, e * (q : M.toStarSubalgebra) = q := fun q hq => by
    rw [Finset.sum_mul, Finset.sum_eq_single q (fun r _ hne => horth r r.2 q q.2 fun h =>
      hne (Subtype.ext h)) (fun h => absurd hq h), (hP q q.2).isIdempotentElem.eq]
  have hee : e * e₀ = e₀ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq => hfix q (hF hq)
  have he : IsStarProjection (1 - e) := by
    refine IsStarProjection.one_sub ⟨?_, ?_⟩
    · show e * e = e
      conv_lhs => arg 2; rw [show e = ∑ p ∈ F, (p : M.toStarSubalgebra) from rfl]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hfix
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun p _ => (hP p p.2).isSelfAdjoint.star_eq
  have hval : v - S.rep e v = S.rep (1 - e) (v - S.rep e₀ v) := by
    have h1 : (1 - e) * (1 - e₀) = 1 - e := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hee, sub_sub_sub_cancel_right]
    calc v - S.rep e v = S.rep (1 - e) v := by rw [map_sub, map_one, sub_apply, one_apply_eq_self]
      _ = S.rep ((1 - e) * (1 - e₀)) v := by rw [h1]
      _ = _ := by rw [S.rep_mul_apply, map_sub S.rep 1 e₀, map_one, sub_apply, one_apply_eq_self]
  rw [dist_eq_norm', hval]
  refine lt_of_le_of_lt ((S.rep (1 - e)).le_opNorm _ |>.trans
    (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ (he.map S.rep)))) ?_
  rw [hsum, map_sum, sum_apply]
  simpa using hF₀

/-- The corners of the partial sums exhaust the space. -/
theorem tendsto_rep_right_sum {P : Set M.toStarSubalgebra} (hP : ∀ p ∈ P, IsStarProjection p)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0)
    (hsup : IsSupProjection (Subtype.val '' P) (1 : H →L[ℂ] H)) (v : S.space) :
    Tendsto (fun F : Finset P => S.rep (∑ p ∈ F, (p : M.toStarSubalgebra))
      ((S.right (∑ p ∈ F, (p : M.toStarSubalgebra))).unop v)) atTop (𝓝 v) := by
  have hproj : ∀ F : Finset P, IsStarProjection (∑ p ∈ F, (p : M.toStarSubalgebra)) := fun F => by
    constructor
    · show (∑ p ∈ F, (p : M.toStarSubalgebra)) * ∑ p ∈ F, (p : M.toStarSubalgebra) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q hq => by
        rw [Finset.sum_mul, Finset.sum_eq_single q (fun r _ hne => horth r r.2 q q.2 fun h =>
          hne (Subtype.ext h)) (fun h => absurd hq h), (hP q q.2).isIdempotentElem.eq]
    · rw [IsSelfAdjoint, star_sum]
      exact Finset.sum_congr rfl fun p _ => (hP p p.2).isSelfAdjoint.star_eq
  refine tendsto_apply_apply_of_norm_le (fun F w => ?_)
    (S.tendsto_rep_sum hP horth hsup) ?_
  · exact ((S.rep _).le_opNorm w).trans
      (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ ((hproj F).map S.rep)))
  · have h := (S.J.continuous.tendsto _).comp (S.tendsto_rep_sum hP horth hsup (S.J v))
    rw [S.J_J] at h
    exact h.congr fun F => (S.right_apply_of_isSelfAdjoint (hproj F).isSelfAdjoint v).symm

/-- An isometry of a standard form commuting with the algebra and preserving the cone is the
identity. -/
theorem eq_id_of_isometry (R : S.space →L[ℂ] S.space) (hnorm : ∀ v, ‖R v‖ = ‖v‖)
    (hC : ∀ ξ ∈ S.cone, R ξ ∈ S.cone) (hR : ∀ x v, R (S.rep x v) = S.rep x (R v))
    (v : S.space) : R v = v := by
  obtain ⟨P, hP, horth, hsup⟩ := S.exists_carried_family S
  have hproj : ∀ p ∈ P, IsStarProjection p := fun p hp =>
    (hP p hp).1.choose_spec.isStarProjection
  have hlim := S.tendsto_rep_right_sum hproj horth hsup v
  refine tendsto_nhds_unique ((R.continuous.tendsto v).comp hlim) (hlim.congr fun F => ?_)
  obtain ⟨ξ, hξ⟩ := S.exists_isCarried_sum (fun p hp => (hP p hp).1) horth F
  set e := ∑ p ∈ F, (p : M.toStarSubalgebra)
  obtain ⟨_, hW⟩ := exists_starProjection_cornerSpace hξ.isStarProjection
  have : CompleteSpace (cornerSpace e) := (ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (hξ.isStarProjection.map M.toStarSubalgebra.subtype).isIdempotentElem).completeSpace_coe
  have hE : S.rep e ((S.right e).unop v) ∈ S.cornerRange e := by
    rw [← S.starProjection_cornerRange e hξ.isStarProjection]
    exact Submodule.starProjection_apply_mem _ v
  have h := S.eq_cornerUnitary S hW.symm hξ (LinearIsometryEquiv.refl ℂ _)
    (fun T w => rfl) (fun w => Iff.rfl) R
    (fun w => by
      rw [S.mem_cornerRange, ← S.map_rep_right_of_mapsTo_cone S R hC
        hξ.isStarProjection.isSelfAdjoint (hR e), (S.mem_cornerRange e).1 w.2])
    (fun w => hnorm w) hC (fun T w => hR _ w) ⟨_, hE⟩
  exact h.symm

/-- An isometric intertwiner of the representations and the cones. -/
theorem exists_isometry : ∃ U : S.space →ₗᵢ[ℂ] S'.space,
    (∀ x v, U (S.rep x v) = S'.rep x (U v)) ∧ ∀ ξ ∈ S.cone, U ξ ∈ S'.cone := by
  classical
  obtain ⟨P, hP, horth, hsup⟩ := S.exists_carried_family S'
  have hproj : ∀ p ∈ P, IsStarProjection p := fun p hp =>
    (hP p hp).1.choose_spec.isStarProjection
  let e : Finset P → M.toStarSubalgebra := fun F => ∑ p ∈ F, (p : M.toStarSubalgebra)
  choose ξ hξ using fun F : Finset P => S.exists_isCarried_sum (fun p hp => (hP p hp).1) horth F
  choose η hη using fun F : Finset P => S'.exists_isCarried_sum (fun p hp => (hP p hp).2) horth F
  choose R hR hcomp using fun F : Finset P => S.exists_isPartialIntertwiner S' (hξ F) (hη F)
  have hep : ∀ F, IsStarProjection (e F) := fun F => (hξ F).isStarProjection
  have hmono : ∀ F G : Finset P, F ≤ G → e G * e F = e F := fun F G h => by
    show e G * ∑ p ∈ F, (p : M.toStarSubalgebra) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    show (∑ p ∈ G, (p : M.toStarSubalgebra)) * q = q
    rw [Finset.sum_mul, Finset.sum_eq_single q (fun r _ hne => horth r r.2 q q.2 fun h' =>
      hne (Subtype.ext h')) (fun h' => absurd (h hq) h'), (hproj q q.2).isIdempotentElem.eq]
  have hE := S.tendsto_rep_right_sum hproj horth hsup
  have hcauchy : ∀ v, CauchySeq fun F => R F v := fun v => Metric.cauchySeq_iff'.2 fun ε hε => by
    obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.1 (hE v) ε hε
    refine ⟨F₀, fun G hG => ?_⟩
    rw [dist_eq_norm, hcomp F₀ (e G) (R G) (hep G) (hmono F₀ G hG) (hR G) v, ← map_sub]
    refine lt_of_le_of_lt ((hR G).norm_apply_le (hep G) _) ?_
    have h := hF₀ F₀ le_rfl
    rwa [dist_eq_norm'] at h
  choose f hf using fun v => cauchySeq_tendsto_of_complete (hcauchy v)
  have hnorm : ∀ v, ‖f v‖ = ‖v‖ := fun v =>
    tendsto_nhds_unique (hf v).norm ((hE v).norm.congr fun F => ((hR F).norm_apply v).symm)
  let U : S.space →ₗᵢ[ℂ] S'.space :=
    { toFun := f
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b))
        (((hf a).add (hf b)).congr fun F => (map_add (R F) a b).symm)
      map_smul' := fun c a => tendsto_nhds_unique (hf (c • a))
        (((hf a).const_smul c).congr fun F => (map_smul (R F) c a).symm)
      norm_map' := hnorm }
  have hrep : ∀ (y : M.toStarSubalgebra) F, e F * y * e F = y → ∀ v,
      f (S.rep y v) = S'.rep y (f v) := fun y F hy v => by
    refine tendsto_nhds_unique (hf _) ((((S'.rep y).continuous.tendsto _).comp (hf v)).congr' ?_)
    filter_upwards [eventually_ge_atTop F] with G hG
    have h1 := hmono F G hG
    have h2 : e F * e G = e F := by
      have := congrArg star h1
      rwa [star_mul, (hep G).isSelfAdjoint.star_eq, (hep F).isSelfAdjoint.star_eq] at this
    refine ((hR G).map_rep y ?_ v).symm
    rw [← hy]
    calc e G * (e F * y * e F) * e G = (e G * e F) * y * (e F * e G) := by simp only [mul_assoc]
      _ = e F * y * e F := by rw [h1, h2]
  have happrox : ∀ (T : StandardForm M) (x : M.toStarSubalgebra) (v : T.space),
      Tendsto (fun F => T.rep (e F * x * e F) v) atTop (𝓝 (T.rep x v)) := fun T x v => by
    have h := tendsto_apply_apply_of_norm_le (A := fun F => T.rep (e F))
      (fun F w => ((T.rep _).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg _)
        (IsStarProjection.norm_le _ ((hep F).map T.rep))))
      (T.tendsto_rep_sum hproj horth hsup)
      (((T.rep x).continuous.tendsto v).comp (T.tendsto_rep_sum hproj horth hsup v))
    exact h.congr fun F => by rw [T.rep_mul_apply, T.rep_mul_apply]; rfl
  refine ⟨U, fun x v => ?_, fun ζ hζ =>
    S'.isClosed_cone.mem_of_tendsto (hf ζ) (.of_forall fun F => (hR F).mem_cone ζ hζ)⟩
  refine tendsto_nhds_unique (((U.continuous.tendsto _).comp (happrox S x v)))
    ((happrox S' x (U v)).congr fun F => ?_)
  refine (hrep (e F * x * e F) F ?_ v).symm
  simp only [← mul_assoc, (hep F).isIdempotentElem.eq]
  simp only [mul_assoc, (hep F).isIdempotentElem.eq]

/-- **Uniqueness of the standard form.** Two standard forms of the same algebra are related by a
unitary that intertwines the representations, the conjugations and the right actions and carries
cone onto cone. -/
theorem exists_unitary : ∃ U : S.space ≃ₗᵢ[ℂ] S'.space,
    (∀ x v, U (S.rep x v) = S'.rep x (U v)) ∧ (∀ v, U (S.J v) = S'.J (U v)) ∧
      (∀ y v, U ((S.right y).unop v) = (S'.right y).unop (U v)) ∧
      ∀ ξ, ξ ∈ S.cone ↔ U ξ ∈ S'.cone := by
  obtain ⟨U, hU, hUC⟩ := S.exists_isometry S'
  obtain ⟨V, hV, hVC⟩ := S'.exists_isometry S
  have hUV : ∀ w, U (V w) = w := fun w =>
    S'.eq_id_of_isometry (U.toContinuousLinearMap ∘L V.toContinuousLinearMap)
      (fun a => (U.norm_map _).trans (V.norm_map a)) (fun ζ hζ => hUC _ (hVC ζ hζ))
      (fun x a => by
        show U (V (S'.rep x a)) = S'.rep x (U (V a))
        rw [hV, hU]) w
  have hVU : ∀ v, V (U v) = v := fun v => U.injective (hUV (U v))
  let Ue : S.space ≃ₗᵢ[ℂ] S'.space :=
    LinearIsometryEquiv.ofSurjective U fun w => ⟨V w, hUV w⟩
  have hJ : ∀ v, U (S.J v) = S'.J (U v) :=
    S.map_J_of_mapsTo_cone S' U.toContinuousLinearMap hUC
  refine ⟨Ue, hU, hJ, fun y v => ?_, fun ξ => ⟨hUC ξ, fun h => ?_⟩⟩
  · show U ((S.right y).unop v) = (S'.right y).unop (U v)
    rw [S.right_apply, S'.right_apply, hJ, hU, hJ]
  · rw [← hVU ξ]
    exact hVC _ h

/-- The unitary between two standard forms is unique. -/
theorem unitary_unique {U V : S.space ≃ₗᵢ[ℂ] S'.space}
    (hU : ∀ x v, U (S.rep x v) = S'.rep x (U v)) (hUC : ∀ ξ ∈ S.cone, U ξ ∈ S'.cone)
    (hV : ∀ x v, V (S.rep x v) = S'.rep x (V v)) (hVC : ∀ ξ, ξ ∈ S.cone ↔ V ξ ∈ S'.cone) :
    U = V := by
  refine LinearIsometryEquiv.ext fun v => ?_
  let R : S.space →L[ℂ] S.space := V.symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    U.toContinuousLinearEquiv.toContinuousLinearMap
  have h : V.symm (U v) = v := S.eq_id_of_isometry R
    (fun a => (V.symm.norm_map _).trans (U.norm_map a))
    (fun ζ hζ => (hVC _).2 (by
      show V (V.symm (U ζ)) ∈ S'.cone
      rw [V.apply_symm_apply]
      exact hUC ζ hζ))
    (fun x a => V.injective (by
      show V (V.symm (U (S.rep x a))) = V (S.rep x (V.symm (U a)))
      rw [V.apply_symm_apply, hU, hV, V.apply_symm_apply])) v
  calc U v = V (V.symm (U v)) := (V.apply_symm_apply _).symm
    _ = V v := by rw [h]

end StandardForm

end VonNeumannAlgebra
