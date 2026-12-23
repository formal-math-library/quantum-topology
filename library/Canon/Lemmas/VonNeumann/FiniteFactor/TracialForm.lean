import Canon.Lemmas.VonNeumann.FiniteFactor.TailTrace
import Canon.Lemmas.VonNeumann.NormalHom.CompletelyAdditive
import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness
import Canon.Lemmas.VonNeumann.TracialGNS

/-!
# A tracial vector in every standard form

The tracial value of `TailHoms` gives a normal faithful representation of the finite factor with a
cyclic separating tracial vector, hence a standard form in which the conjugation fixes the vectors
of the projections. By uniqueness of the standard form every standard form of the factor has a
nonzero vector on which each projection acts alike from the left and from the right.

## Main results

* `VonNeumannAlgebra.StandardForm.pullback`: a standard form along an isomorphism.
* `VonNeumannAlgebra.TailHoms.exists_tracial_vector`: the tracial vector.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

universe u

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- A standard form of the target of an isomorphism is one of the source. -/
def StandardForm.pullback (S : StandardForm N) (ρ : NormalStarAlgHom M N)
    (hρ : Function.Bijective ρ) : StandardForm M where
  space := S.space
  rep := S.rep.comp ρ.toStarAlgHom
  rep_injective := S.rep_injective.comp hρ.1
  rep_normal := S.rep_normal.comp ρ
  mem_range_rep z hz := by
    have hr : Set.range (S.rep.comp ρ.toStarAlgHom) = Set.range S.rep := by
      rw [StarAlgHom.coe_comp, Set.range_comp, show Set.range ρ.toStarAlgHom = Set.univ from
        hρ.2.range_eq, Set.image_univ]
    rw [hr] at hz ⊢
    exact S.mem_range_rep z hz
  J := S.J
  J_J := S.J_J
  cone := S.cone
  cone_eq := S.cone_eq
  right := S.right.comp ρ.toStarAlgHom
  right_apply y ξ := by
    show (S.right (ρ y)).unop ξ = S.J (S.rep (ρ (star y)) (S.J ξ))
    rw [S.right_apply, map_star ρ.toStarAlgHom]
  right_normal := S.right_normal.comp ρ
  mem_commutant z := by
    have hr : Set.range (S.rep.comp ρ.toStarAlgHom) = Set.range S.rep := by
      rw [StarAlgHom.coe_comp, Set.range_comp, show Set.range ρ.toStarAlgHom = Set.univ from
        hρ.2.range_eq, Set.image_univ]
    rw [hr, S.mem_commutant]
    refine ⟨fun ⟨y, hy⟩ => ?_, fun ⟨y, hy⟩ => ⟨ρ y, hy⟩⟩
    obtain ⟨x, rfl⟩ := hρ.2 y
    exact ⟨x, hy⟩
  right_of_mem_center c hc := S.right_of_mem_center (ρ c) (mem_commutant_iff.2 fun g hg => by
    obtain ⟨x, hx⟩ := hρ.2 ⟨g, hg⟩
    have h1 : ρ x * ρ c = ρ c * ρ x := by
      rw [← map_mul ρ.toStarAlgHom, ← map_mul ρ.toStarAlgHom]
      exact congrArg ρ (Subtype.ext (mem_commutant_iff.1 hc _ x.2))
    rw [hx] at h1
    exact congrArg Subtype.val h1)
  J_of_mem_cone := S.J_of_mem_cone
  mul_right_mem_cone a ξ hξ := by
    have := S.mul_right_mem_cone (ρ a) ξ hξ
    rwa [← map_star ρ.toStarAlgHom] at this

namespace TailHoms

variable {α : ℕ → M.toStarSubalgebra →⋆ₐ[ℂ] (H →L[ℂ] H)} {U : Ultrafilter ℕ}
  (h : TailHoms M α U) [Nontrivial H] [TopologicalSpace.SeparableSpace H]
  (hM : M.IsFiniteFactor) (hns : ∃ x ∈ M, ∀ c : ℂ, x ≠ c • (1 : H →L[ℂ] H))

include h

omit [TopologicalSpace.SeparableSpace H] in
/-- Left multiplication is bounded for the value. -/
theorem tail_mul_le {a b : H →L[ℂ] H} (ha : a ∈ M) (hb : b ∈ M) :
    (h.tail (star (a * b) * (a * b))).re ≤ ‖a‖ ^ 2 * (h.tail (star b * b)).re := by
  have haa := mul_mem (star_mem ha) ha
  obtain ⟨y, hy, hyy⟩ := exists_star_mul_self_of_le M haa (star_mul_self_le_norm_sq a)
  have h1 := h.tail_star_mul_self_nonneg (mul_mem hy hb)
  have e : star (y * b) * (y * b) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) • (star b * b) - star (a * b) * (a * b) := by
    calc star (y * b) * (y * b) = star b * (star y * y) * b := by
          simp only [star_mul, mul_assoc]
      _ = _ := by
          rw [hyy, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
          simp only [star_mul, mul_assoc]
  have hbb := mul_mem (star_mem hb) hb
  rw [e, h.tail_sub (M.toStarSubalgebra.smul_mem hbb _)
    (mul_mem (star_mem (mul_mem ha hb)) (mul_mem ha hb)), h.tail_smul _ hbb] at h1
  have h2 := (Complex.nonneg_iff.1 h1).1
  rw [Complex.sub_re, Complex.re_ofReal_mul] at h2
  linarith

include hM hns

/-- The data of the representation of the value. -/
@[reducible] def tracialData : TracialData H where
  alg := M.toStarSubalgebra
  tr :=
    { toFun := fun x => h.tail x
      map_add' := fun x y => h.tail_add x.2 y.2
      map_smul' := fun c x => h.tail_smul c x.2 }
  tr_one := h.tail_one
  tr_mul_comm a b := h.tail_mul_comm hM hns a.2 b.2
  tr_star a := h.tail_star a.2
  tr_nonneg a := h.tail_star_mul_self_nonneg a.2
  tr_bound a b := h.tail_mul_le a.2 b.2

/-- The representation of the value. -/
def tailRep : M.toStarSubalgebra →⋆ₐ[ℂ]
    ((h.tracialData hM hns).Space →L[ℂ] (h.tracialData hM hns).Space) :=
  (h.tracialData hM hns).repHom

/-- The vectors of the algebra: the squared norm of a projection applied to one. -/
theorem norm_tailRep_vec_sq_le (p b : M.toStarSubalgebra) (hp : IsStarProjection (p : H →L[ℂ] H)) :
    ‖h.tailRep hM hns p ((h.tracialData hM hns).vec b)‖ ^ 2 ≤
      ‖(b : H →L[ℂ] H)‖ ^ 2 * (h.tail (p : H →L[ℂ] H)).re := by
  rw [show h.tailRep hM hns p ((h.tracialData hM hns).vec b) =
    (h.tracialData hM hns).vec (p * b) from (h.tracialData hM hns).rep_vec p b,
    TracialData.norm_vec_sq]
  show (h.tail (star ((p : H →L[ℂ] H) * b) * ((p : H →L[ℂ] H) * b))).re ≤ _
  rw [h.tail_mul_comm hM hns (star_mem (mul_mem p.2 b.2)) (mul_mem p.2 b.2)]
  have h1 := h.tail_mul_le (a := star (b : H →L[ℂ] H)) (star_mem b.2) p.2
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, norm_star, star_mul, star_star,
    hp.isSelfAdjoint.star_eq] at h1
  convert h1 using 3
  rw [star_mul, hp.isSelfAdjoint.star_eq]

/-- The representation of the value is normal. -/
theorem isNormalMap_tailRep : IsNormalMap fun x => h.tailRep hM hns x := by
  classical
  refine isNormalMap_of_isCompletelyAdditive _ fun P e hP horth he η ε hε => ?_
  set P' : Set (H →L[ℂ] H) := Subtype.val '' P
  have hp' : ∀ p ∈ P', IsStarProjection p := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨congrArg Subtype.val (hP p hp).isIdempotentElem.eq,
      congrArg Subtype.val (hP p hp).isSelfAdjoint.star_eq⟩
  have horth' : ∀ p ∈ P', ∀ q ∈ P', p ≠ q → p * q = 0 := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    exact congrArg Subtype.val (horth p hp q hq fun h' => hpq (congrArg Subtype.val h'))
  have hP'M : ∀ p ∈ P', p ∈ M := by rintro _ ⟨p, -, rfl⟩; exact p.2
  obtain ⟨ξ, hξ⟩ := TopologicalSpace.exists_dense_seq H
  choose G hGP hG using fun i n : ℕ =>
    exists_finset_norm_apply_sub_sum_lt he hp' horth' (ξ i) (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  set F : ℕ → Finset (H →L[ℂ] H) := fun n =>
    (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).biUnion fun c => G c.1 c.2
  have hFP : ∀ n, ↑(F n) ⊆ P' := fun n => by
    intro p hp
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.1 hp
    exact hGP c.1 c.2 hc
  have hFmono : ∀ n, F n ⊆ F (n + 1) := fun n => Finset.biUnion_subset_biUnion_of_subset_left _
    (Finset.product_subset_product (Finset.range_subset_range.2 (by omega))
      (Finset.range_subset_range.2 (by omega)))
  set Q : ℕ → H →L[ℂ] H := fun n => (e : H →L[ℂ] H) - ∑ p ∈ F n, p
  have hSp : ∀ n, IsStarProjection (∑ p ∈ F n, p) ∧ ∀ q ∈ F n, (∑ p ∈ F n, p) * q = q := fun n =>
    isStarProjection_sum (fun p hp => hp' p (hFP n hp))
      fun p hp q hq => horth' p (hFP n hp) q (hFP n hq)
  have hQp : ∀ n, IsStarProjection (Q n) := fun n =>
    he.isStarProjection_sub_sum hp' horth' (hFP n)
  have hQM : ∀ n, Q n ∈ M := fun n => sub_mem e.2 (sum_mem fun p hp => hP'M p (hFP n hp))
  have hdec : ∀ n, Q n * Q (n + 1) = Q (n + 1) := fun n => by
    have h1 : (e : H →L[ℂ] H) * ∑ p ∈ F (n + 1), p = ∑ p ∈ F (n + 1), p :=
      he.mul_sum_eq (hFP (n + 1))
    have h2 : (∑ p ∈ F n, p) * (e : H →L[ℂ] H) = ∑ p ∈ F n, p := by
      simpa [he.isStarProjection.isSelfAdjoint.star_eq, (hSp n).1.isSelfAdjoint.star_eq]
        using congrArg star (he.mul_sum_eq (hFP n))
    have h3 : (∑ p ∈ F n, p) * ∑ p ∈ F (n + 1), p = ∑ p ∈ F n, p := by
      have h4 : (∑ p ∈ F (n + 1), p) * ∑ p ∈ F n, p = ∑ p ∈ F n, p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q hq => (hSp (n + 1)).2 q (hFmono n hq)
      simpa [(hSp n).1.isSelfAdjoint.star_eq, (hSp (n + 1)).1.isSelfAdjoint.star_eq]
        using congrArg star h4
    simp only [Q]
    rw [mul_sub, sub_mul, sub_mul, he.isStarProjection.isIdempotentElem.eq, h1, h2, h3]
    abel
  have hlim : ∀ v, Tendsto (fun n => Q n v) atTop (𝓝 0) := fun v => by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨i, hi⟩ := hξ.exists_dist_lt v (half_pos hδ)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hδ)
    refine ⟨max i m, fun n hn => ?_⟩
    rw [dist_eq_norm, sub_zero]
    have h1 : ‖Q n (ξ i)‖ < δ / 2 := by
      refine lt_trans ?_ hm
      simp only [Q, sub_apply]
      exact hG i m (F n) (hFP n) fun p hp => Finset.mem_biUnion.2
        ⟨(i, m), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
          Finset.mem_range.2 (by omega)⟩, hp⟩
    have h2 : ‖Q n (v - ξ i)‖ ≤ ‖v - ξ i‖ :=
      ((Q n).le_of_opNorm_le (hQp n).norm_le _).trans (one_mul _).le
    rw [dist_eq_norm] at hi
    calc ‖Q n v‖ = ‖Q n (v - ξ i) + Q n (ξ i)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖Q n (v - ξ i)‖ + ‖Q n (ξ i)‖ := norm_add_le _ _
      _ < δ := by linarith
  have ht := h.tendsto_tail_zero hM hns Q hQM hQp hdec hlim
  -- approximate by a vector of the algebra
  obtain ⟨b, hb⟩ := (h.tracialData hM hns).denseRange_vec.exists_dist_lt η (half_pos hε)
  obtain ⟨n, hn⟩ := ((ht.const_mul (‖(b : H →L[ℂ] H)‖ ^ 2)).eventually_lt_const
    (show ‖(b : H →L[ℂ] H)‖ ^ 2 * 0 < (ε / 2) ^ 2 by rw [mul_zero]; positivity)).exists
  set F' : Finset M.toStarSubalgebra := (F n).preimage Subtype.val Subtype.val_injective.injOn
  have hFsum : (((∑ p ∈ F', p : M.toStarSubalgebra)) : H →L[ℂ] H) = ∑ p ∈ F n, p := by
    push_cast
    refine Finset.sum_preimage _ _ _ (fun p => p) fun p hp hpr => ?_
    exact absurd (Subtype.range_coe ▸ hP'M p (hFP n hp)) hpr
  refine ⟨F', fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, hqp⟩ := hFP n (Finset.mem_preimage.1 hp)
    exact Subtype.val_injective hqp ▸ hq
  set θ := h.tailRep hM hns
  have hq : IsStarProjection ((e - ∑ p ∈ F', p : M.toStarSubalgebra) : H →L[ℂ] H) := by
    rw [AddSubgroupClass.coe_sub, hFsum]; exact hQp n
  have h1 : ‖θ (e - ∑ p ∈ F', p) ((h.tracialData hM hns).vec b)‖ < ε / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (half_pos hε).le
      ((h.norm_tailRep_vec_sq_le hM hns _ b hq).trans_lt ?_)
    rwa [AddSubgroupClass.coe_sub, hFsum]
  have hle : ‖θ (e - ∑ p ∈ F', p)‖ ≤ 1 := (norm_starAlgHom_le θ _).trans hq.norm_le
  have h2 : θ e η - ∑ p ∈ F', θ p η = θ (e - ∑ p ∈ F', p) η := by
    rw [map_sub, map_sum, sub_apply, sum_apply]
  rw [h2]
  rw [dist_eq_norm] at hb
  set w := (h.tracialData hM hns).vec b with hw
  calc ‖θ (e - ∑ p ∈ F', p) η‖ = ‖θ (e - ∑ p ∈ F', p) (η - w) + θ (e - ∑ p ∈ F', p) w‖ := by
        rw [← map_add, sub_add_cancel]
    _ ≤ ‖θ (e - ∑ p ∈ F', p) (η - w)‖ + ‖θ (e - ∑ p ∈ F', p) w‖ := norm_add_le _ _
    _ < ε := by
        have := ((θ (e - ∑ p ∈ F', p)).le_of_opNorm_le hle (η - w)).trans (one_mul _).le
        linarith

/-- **A tracial vector in every standard form.** -/
theorem exists_tracial_vector (S : StandardForm M) : ∃ Ω : S.space, Ω ≠ 0 ∧
    ∀ p : M.toStarSubalgebra, IsStarProjection p → (S.right p).unop Ω = S.rep p Ω := by
  set D := h.tracialData hM hns
  have hn : IsNormalMap fun x => h.tailRep hM hns x := h.isNormalMap_tailRep hM hns
  set θ := h.tailRep hM hns with hθ
  have hΩ1 : ‖D.Ω‖ = 1 := D.norm_Ω
  have hinj : Function.Injective θ := by
    obtain ⟨z, -, hzc, hz1, hker, -⟩ := IsNormalMap.exists_central_projection_ker θ hn
    obtain ⟨c, hc⟩ := hM.centre z z.2 (mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (hzc ⟨g, hg⟩).eq)
    have hz : z = c • (1 : M.toStarSubalgebra) := Subtype.ext hc
    have hc1 : c = 1 := by
      have h1 : θ z D.Ω = D.Ω := by rw [hz1]; rfl
      rw [hz, map_smul, map_one, smul_apply, one_apply_eq_self] at h1
      exact smul_left_injective ℂ (show D.Ω ≠ 0 from fun h0 => by simp [h0] at hΩ1)
        (show c • D.Ω = (1 : ℂ) • D.Ω by rw [one_smul]; exact h1)
    rw [injective_iff_map_eq_zero]
    intro x hx
    simpa [hz, hc1] using (hker x).1 hx
  set N := IsNormalMap.range θ hn
  have hvec : ∀ x, θ x D.Ω = D.vec x := fun x => D.rep_Ω x
  have hΩ : TomitaTakesaki.IsCyclicSeparating N D.Ω := by
    refine TomitaTakesaki.IsCyclicSeparating.of_separating ?_ fun x hx h0 => ?_
    · refine D.denseRange_vec.mono ?_
      rintro _ ⟨b, rfl⟩
      exact ⟨θ b, ⟨b, rfl⟩, hvec b⟩
    · obtain ⟨a, rfl⟩ := IsNormalMap.mem_range.1 hx
      exact D.eq_zero_of_apply_Ω_eq_zero (D.rep_mem_vnAlg a) h0
  set K := hΩ.subspace with hK
  have hJ : ∀ p : M.toStarSubalgebra, IsStarProjection p → K.J (θ p D.Ω) = θ p D.Ω := by
    intro p hp
    have hps : star p = p := hp.isSelfAdjoint.star_eq
    have hpa : IsSelfAdjoint (θ p) := by rw [isSelfAdjoint_iff, ← map_star, hps]
    have hP : K.P (θ p D.Ω) = θ p D.Ω :=
      K.P_eq_self_iff.2 (hΩ.apply_mem_subspace (IsNormalMap.mem_range.2 ⟨p, rfl⟩) hpa)
    have hQ : K.Q (θ p D.Ω) = 0 := by
      rw [TomitaTakesaki.StandardSubspace.Q_apply, K.P_eq_zero, smul_zero]
      intro w hw
      have hw' : w ∈ closure (TomitaTakesaki.selfAdjointOrbit N D.Ω : Set D.Space) := hw
      have hcl : IsClosed {w : D.Space | (⟪(-Complex.I) • θ p D.Ω, w⟫_ℂ).re = 0} :=
        isClosed_eq (Complex.continuous_re.comp (continuous_const.inner continuous_id))
          continuous_const
      refine hcl.closure_subset_iff.2 ?_ hw'
      rintro _ ⟨a, ha, has, rfl⟩
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 ha
      have hxs : star x = x := hinj (by rw [map_star]; exact has)
      show (⟪(-Complex.I) • θ p D.Ω, θ x D.Ω⟫_ℂ).re = 0
      have hps' : star (p : H →L[ℂ] H) = p := congrArg Subtype.val hps
      have hxs' : star (x : H →L[ℂ] H) = x := congrArg Subtype.val hxs
      have h1 : (h.tail (star (p : H →L[ℂ] H) * x)).im = 0 := by
        rw [hps', ← Complex.conj_eq_iff_im, ← Complex.star_def, ← h.tail_star (mul_mem p.2 x.2),
          star_mul, hps', hxs', h.tail_mul_comm hM hns x.2 p.2]
      rw [inner_smul_left, hvec, hvec, TracialData.inner_vec]
      change (_ * h.tail (star (p : H →L[ℂ] H) * x)).re = 0
      simp [h1]
    have hR : K.R (θ p D.Ω) = θ p D.Ω := by
      rw [TomitaTakesaki.StandardSubspace.R_apply, hP, hQ, add_zero]
    have hT : K.T (θ p D.Ω) = θ p D.Ω := by
      rw [TomitaTakesaki.StandardSubspace.T, K.isGapOperator.fc_apply_of_fixed hR (by fun_prop)]
      norm_num
    refine (congrArg (fun w => K.J w) hT.symm).trans ?_
    rw [K.J_T, TomitaTakesaki.StandardSubspace.D_apply, hP, hQ, sub_zero]
  have hJΩ : K.J D.Ω = D.Ω := by
    have := hJ 1 (.one _)
    rwa [map_one, one_apply_eq_self] at this
  let S₀ : StandardForm M := hΩ.standardForm.pullback (IsNormalMap.toRange θ hn)
    ⟨fun x y hxy => hinj (congrArg Subtype.val hxy), IsNormalMap.toRange_surjective θ hn⟩
  have hfix : ∀ p : M.toStarSubalgebra, IsStarProjection p →
      (S₀.right p).unop D.Ω = S₀.rep p D.Ω := fun p hp => by
    refine (S₀.right_apply p D.Ω).trans ?_
    rw [hp.isSelfAdjoint.star_eq]
    show K.J (θ p (K.J D.Ω)) = θ p D.Ω
    rw [hJΩ, hJ p hp]
  obtain ⟨V, hV, -, hVr, -⟩ := StandardForm.exists_unitary S₀ S
  refine ⟨V D.Ω, fun h0 => ?_, fun p hp => ?_⟩
  · have := V.norm_map D.Ω
    rw [h0, norm_zero] at this
    exact zero_ne_one (this.trans hΩ1)
  · exact (hVr p D.Ω).symm.trans ((congrArg V (hfix p hp)).trans (hV p D.Ω))

end TailHoms

end VonNeumannAlgebra

end
