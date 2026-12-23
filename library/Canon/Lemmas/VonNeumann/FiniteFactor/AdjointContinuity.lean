import Canon.Lemmas.VonNeumann.FiniteFactor.Halving

/-!
# The adjoint is strongly continuous on bounded parts of a finite factor

If the adjoints of a bounded family in a finite factor tend to zero on every vector, so does the
family. The proof needs neither a trace nor separability: given a nonzero vector `z`, a maximal
orthogonal family of partial isometries `w` with `2 * ‖w z‖ ^ 2 ≤ ‖star w z‖ ^ 2` leaves over a
corner of the factor on which `z` behaves like a tracial vector, and finitely many copies of the
corner fill the factor.

## Main results

* `VonNeumannAlgebra.IsFiniteFactor.one_mem_of_ideal`: a finite factor is algebraically simple.
* `VonNeumannAlgebra.IsFiniteFactor.exists_corner`: the corner with an almost tracial vector.
* `VonNeumannAlgebra.IsFiniteFactor.tendsto_apply_of_tendsto_star_apply`: continuity of the
  adjoint.
-/

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- **A finite factor is algebraically simple**: a set of operators closed under addition and
under multiplication by `M` on both sides contains the identity as soon as it contains a nonzero
projection of `M`. -/
theorem IsFiniteFactor.one_mem_of_ideal (hM : M.IsFiniteFactor) {e : H →L[ℂ] H} (heM : e ∈ M)
    (he : IsStarProjection e) (he0 : e ≠ 0) (I : Set (H →L[ℂ] H))
    (hadd : ∀ x ∈ I, ∀ y ∈ I, x + y ∈ I) (hl : ∀ m ∈ M, ∀ x ∈ I, m * x ∈ I)
    (hr : ∀ m ∈ M, ∀ x ∈ I, x * m ∈ I) (heI : e ∈ I) : (1 : H →L[ℂ] H) ∈ I := by
  classical
  obtain ⟨P, hP, horth, hmax⟩ :=
    exists_isStarProjection_maximal fun p => ProjEquiv M.toStarSubalgebra e p
  have hne : ∀ p, ProjEquiv M.toStarSubalgebra e p → p ≠ 0 := fun p hp hp0 =>
    he0 (hp0 ▸ hp.projLE he).eq_zero
  have hfin : P.Finite := by
    by_contra hinf
    let r := Set.Infinite.natEmbedding P hinf
    refine hne (r 0) (hP _ (r 0).2).2 (hM.eq_zero_of_orthogonal_sequence (fun n => r n)
      (fun n => (hP _ (r n).2).1) (fun i j hij => horth _ (r i).2 _ (r j).2 fun h =>
        hij (r.injective (Subtype.ext h))) fun n => ?_)
    exact (hP _ (r n).2).2.symm.trans (hP _ (r n).2).1 (hP _ (r (n + 1)).2).2
  have hPF : ∀ p, p ∈ hfin.toFinset ↔ p ∈ P := fun p => hfin.mem_toFinset
  obtain ⟨hq, hqp⟩ := isStarProjection_sum (F := hfin.toFinset)
    (fun p hp => (hP p ((hPF p).1 hp)).1)
    (fun p hp p' hp' h => horth p ((hPF p).1 hp) p' ((hPF p').1 hp') h)
  set q := ∑ p ∈ hfin.toFinset, p with hqdef
  have hqM : q ∈ M := sum_mem fun p hp => (hP p ((hPF p).1 hp)).2.mem_right
  have hqI : q ∈ I := by
    refine Finset.sum_induction _ (· ∈ I) (fun a b ha hb => hadd a ha b hb)
      (by simpa using hl 0 (zero_mem M) e heI) fun p hp => ?_
    obtain ⟨hp1, v, hv, h1, h2⟩ := hP p ((hPF p).1 hp)
    have h3 : v * e * star v = p := by rw [mul_eq_of_star_mul_self he h1, h2]
    rw [← h3]
    exact hr _ (star_mem hv) _ (hl _ hv _ heI)
  rcases hM.projLE_total heM (sub_mem (one_mem M) hqM) he hq.one_sub with h | h
  · obtain ⟨r, hr1, hr2, hr3⟩ := h.exists_projEquiv he
    refine absurd (hmax r hr1 hr2 fun p hp => ?_) (hne r hr2)
    have h1 : r * (1 - q) = r := by
      simpa [hr1.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hr3
    rw [← h1, mul_assoc, sub_mul, one_mul, hqp p ((hPF p).2 hp), sub_self, mul_zero]
  · obtain ⟨v, hv, h1, h2⟩ := h
    have h3 : star v * (e * v) ∈ I := hl _ (star_mem hv) _ (hr _ hv _ heI)
    rw [h2, h1] at h3
    simpa using hadd _ hqI _ h3

/-- The squared norm of a value as an inner product. -/
theorem norm_apply_sq_eq (x : H →L[ℂ] H) (v : H) : ‖x v‖ ^ 2 = (⟪v, (star x * x) v⟫_ℂ).re := by
  rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Every vector `z` is fixed by a projection of `M` on which all elements of `M` that kill `z`
vanish. -/
theorem exists_cyclicProj (M : VonNeumannAlgebra H) (z : H) :
    ∃ s ∈ M, IsStarProjection s ∧ s z = z ∧ ∀ x ∈ M, x z = 0 → x * s = 0 := by
  let S : Submodule ℂ H := Submodule.map
    ((apply ℂ H z : (H →L[ℂ] H) →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] H)
    (StarSubalgebra.toSubalgebra M.commutant.toStarSubalgebra).toSubmodule
  have hS : ∀ ξ ∈ S, ∃ a ∈ M.commutant, a z = ξ := fun ξ ⟨a, ha, h⟩ => ⟨a, ha, h⟩
  refine ⟨S.topologicalClosure.starProjection, closureProj_mem S M fun y hy ξ hξ => ?_,
    isStarProjection_closureProj S, closureProj_apply_of_mem S ⟨1, one_mem M.commutant, rfl⟩,
    fun x hx hxz => mul_closureProj_eq_zero S fun ξ hξ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hS ξ hξ
    exact ⟨y * a, (mul_mem hy ha : y * a ∈ M.commutant), rfl⟩
  · obtain ⟨a, ha, rfl⟩ := hS ξ hξ
    rw [← mul_apply_eq_comp, ← (mem_iff_forall_commutant M).1 hx a ha, mul_apply_eq_comp, hxz,
      map_zero]

/-- A family of partial isometries of `M` with orthogonal initial and orthogonal final projections
has a strong sum, a partial isometry of `M`, and the adjoints sum to its adjoint. -/
theorem exists_partialIsometry_sum {ι : Type*} (M : VonNeumannAlgebra H) (a : ι → H →L[ℂ] H)
    (haM : ∀ i, a i ∈ M) (hpi : ∀ i, a i * star (a i) * a i = a i)
    (hin : ∀ i j, i ≠ j → a i * star (a j) = 0) (hout : ∀ i j, i ≠ j → star (a i) * a j = 0) :
    ∃ S ∈ M, S * star S * S = S ∧ (∀ i, S * star (a i) = a i * star (a i)) ∧
      (∀ i, star S * a i = star (a i) * a i) ∧ (∀ v, HasSum (fun i => a i v) (S v)) ∧
        ∀ v, HasSum (fun i => star (a i) v) (star S v) := by
  obtain ⟨S, hSM, hS, hSa⟩ := exists_orthogonal_sum M a haM hpi hin hout
  obtain ⟨T, -, hT, hTa⟩ := exists_orthogonal_sum M (fun i => star (a i))
    (fun i => star_mem (haM i)) (fun i => by simpa [mul_assoc] using congrArg star (hpi i))
    (fun i j h => by simpa using hout i j h) fun i j h => by simpa using hin i j h
  have hTS : T = star S := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℂ fun w => ?_
    rw [star_eq_adjoint, adjoint_inner_left, ← inner_conj_symm]
    refine (((hT v).mapL (innerSL ℂ w)).star.unique ?_)
    convert (hS w).mapL (innerSL ℂ v) using 2 with i
    · rw [innerSL_apply_apply, innerSL_apply_apply, star_eq_adjoint, adjoint_inner_right]
      exact inner_conj_symm _ _
    · exact (innerSL_apply_apply ℂ v (S w)).symm
  subst hTS
  have h₁ : ∀ i, S * star (a i) = a i * star (a i) := fun i => ContinuousLinearMap.ext fun v => by
    simpa using hTa i v
  refine ⟨S, hSM, ContinuousLinearMap.ext fun v => ?_, h₁,
    fun i => ContinuousLinearMap.ext fun v => hSa i v, hS, hT⟩
  refine (((hS v).mapL (S * star S)).unique ?_)
  convert hS v using 2 with i
  rw [mul_apply_eq_comp, hSa, ← mul_apply_eq_comp, h₁, ← mul_apply_eq_comp, hpi]

/-- The squared norms of the summands add up to the squared norm of an orthogonal sum. -/
theorem hasSum_norm_sq {ι : Type*} {a : ι → H →L[ℂ] H} {S : H →L[ℂ] H}
    (hSa : ∀ i, star S * a i = star (a i) * a i) {v : H} (hS : HasSum (fun i => a i v) (S v)) :
    HasSum (fun i => ‖a i v‖ ^ 2) (‖S v‖ ^ 2) := by
  have h := ((hS.mapL (star S)).mapL (innerSL ℂ v)).mapL Complex.reCLM
  simp only [← mul_apply_eq_comp, hSa, innerSL_apply_apply, Complex.reCLM_apply,
    ← norm_apply_sq_eq] at h
  exact h

/-- **Almost tracial corners.** For a nonzero vector `z` a finite factor has nonzero projections
`e` and `f` such that `‖star w z‖ ^ 2 ≤ 2 * ‖w z‖ ^ 2` for its partial isometries `w` from under
`e` to under `f`, and such that `f z` separates the elements of `M` under `f`. -/
theorem IsFiniteFactor.exists_corner (hM : M.IsFiniteFactor) {z : H} (hz : z ≠ 0) :
    ∃ e ∈ M, ∃ f ∈ M, IsStarProjection e ∧ IsStarProjection f ∧ e ≠ 0 ∧ f ≠ 0 ∧
      (∀ x ∈ M, x (f z) = 0 → x * f = 0) ∧
      ∀ w ∈ M, w * star w * w = w → w * e = w → f * w = w →
        ‖star w z‖ ^ 2 ≤ 2 * ‖w z‖ ^ 2 := by
  obtain ⟨s, hsM, hs, hsz, hsx⟩ := exists_cyclicProj M z
  have hss := hs.isIdempotentElem.eq
  have hsa := hs.isSelfAdjoint.star_eq
  -- a maximal family of partial isometries that violate the estimate
  let good : Set (Set (H →L[ℂ] H)) := {W | (∀ w ∈ W, w ∈ M ∧ w * star w * w = w ∧ s * w = w ∧
    w * s = w ∧ 2 * ‖w z‖ ^ 2 ≤ ‖star w z‖ ^ 2) ∧
    ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → w * star w' = 0 ∧ star w * w' = 0}
  obtain ⟨W, hW⟩ := zorn_subset good fun c hc hch => by
    refine ⟨⋃₀ c, ⟨fun p ⟨s, hs, hps⟩ => (hc hs).1 p hps, ?_⟩, fun s hs =>
      Set.subset_sUnion_of_mem hs⟩
    rintro p ⟨s, hs, hps⟩ q ⟨t, ht, hqt⟩ hne
    rcases hch.total hs ht with h | h
    · exact (hc ht).2 p (h hps) q hqt hne
    · exact (hc hs).2 p hps q (h hqt) hne
  obtain ⟨hWw, hWW⟩ := hW.prop
  obtain ⟨S, hSM, hSpi, hSa, hSa', hS, hS'⟩ := exists_partialIsometry_sum M
    (fun w : W => (w : H →L[ℂ] H)) (fun w => (hWw w w.2).1) (fun w => (hWw w w.2).2.1)
    (fun i j hij => (hWW i i.2 j j.2 fun h => hij (Subtype.ext h)).1)
    (fun i j hij => (hWW i i.2 j j.2 fun h => hij (Subtype.ext h)).2)
  have hSs : S * s = S := by
    ext v
    refine (hS (s v)).unique ?_
    convert hS v using 2 with w
    rw [← mul_apply_eq_comp, (hWw w w.2).2.2.2.1]
  have hsS : s * S = S := by
    ext v
    refine ((hS v).mapL s).unique ?_
    convert hS v using 2 with w
    rw [← mul_apply_eq_comp, (hWw w w.2).2.2.1]
  have hsum : 2 * ‖S z‖ ^ 2 ≤ ‖star S z‖ ^ 2 :=
    hasSum_le (fun w : W => (hWw w w.2).2.2.2.2) ((hasSum_norm_sq hSa' (hS z)).mul_left 2)
      (hasSum_norm_sq (by simpa using hSa) (hS' z))
  have hP := isStarProjection_star_mul_self_of_partialIsometry hSpi
  have hQ := isStarProjection_mul_star hP rfl
  have hsP : s * (star S * S) = star S * S := by
    have := congrArg star (show star S * S * s = star S * S by rw [mul_assoc, hSs])
    simpa [hsa, mul_assoc] using this
  have hsQ : s * (S * star S) = S * star S := by rw [← mul_assoc, hsS]
  have hz' : 0 < ‖z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
  -- neither side is exhausted
  have hnot : ¬ (star S * S = s ∧ S * star S = s) := fun ⟨h1, h2⟩ => by
    have e1 := norm_apply_sq_eq S z
    have e2 := norm_apply_sq_eq (star S) z
    rw [star_star, h2] at e2
    rw [h1] at e1
    have e3 : (⟪z, s z⟫_ℂ).re = ‖z‖ ^ 2 := by
      rw [hsz, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [e1, e2, e3] at hsum
    linarith
  have hPs : star S * S ≠ s := fun h =>
    hnot ⟨h, hM.eq_of_projEquiv hs hsQ ⟨S, hSM, h, rfl⟩⟩
  have hQs : S * star S ≠ s := fun h =>
    hnot ⟨hM.eq_of_projEquiv hs hsP ⟨star S, star_mem hSM, by rw [star_star, h], by
      rw [star_star]⟩, h⟩
  refine ⟨s - star S * S, sub_mem hsM (mul_mem (star_mem hSM) hSM), s - S * star S,
    sub_mem hsM (mul_mem hSM (star_mem hSM)), hP.sub_of_mul_eq_right hs hsP,
    hQ.sub_of_mul_eq_right hs hsQ, fun h => hPs (sub_eq_zero.1 h).symm,
    fun h => hQs (sub_eq_zero.1 h).symm, fun x hx hxz => ?_, fun w hwM hw hwe hfw => ?_⟩
  · have h1 := hsx (x * (s - S * star S)) (mul_mem hx (sub_mem hsM (mul_mem hSM (star_mem hSM))))
      hxz
    have h2 : S * star S * s = S * star S := by
      simpa [hsa, mul_assoc] using congrArg star hsQ
    rwa [mul_assoc, sub_mul, hss, h2] at h1
  · by_contra hcon
    rw [not_le] at hcon
    -- otherwise the family grows
    have h1 : ∀ a ∈ W, w * star a = 0 := fun a ha => by
      have e1 := hSa' ⟨a, ha⟩
      have e2 : star a * a * star a = star a := by
        simpa [mul_assoc] using congrArg star (hWw a ha).2.1
      have e3 : s * star a = star a := by simpa [hsa] using congrArg star (hWw a ha).2.2.2.1
      rw [← hwe, mul_assoc, sub_mul, e3, mul_assoc, hSa ⟨a, ha⟩, ← mul_assoc, e1, e2, sub_self,
        mul_zero]
    have h2 : ∀ a ∈ W, star w * a = 0 := fun a ha => by
      have e1 : star w * (s - S * star S) = star w := by
        simpa [hsa] using congrArg star hfw
      rw [← e1, mul_assoc, sub_mul, (hWw a ha).2.2.1, mul_assoc, hSa' ⟨a, ha⟩, ← mul_assoc,
        hSa ⟨a, ha⟩, (hWw a ha).2.1, sub_self, mul_zero]
    have hmem : w ∈ W := by
      refine hW.2 (y := insert w W) ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
        (Set.subset_insert w W) (Set.mem_insert w W)
      · rcases ha with rfl | ha
        · refine ⟨hwM, hw, ?_, ?_, hcon.le⟩
          · rw [← hfw, ← mul_assoc, mul_sub, hss, hsQ]
          · rw [← hwe, mul_assoc, sub_mul, hss, mul_assoc, hSs]
        · exact hWw a ha
      · rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact absurd rfl hab
        · exact ⟨h1 b hb, h2 b hb⟩
        · exact ⟨by simpa using congrArg star (h1 a ha), by simpa using congrArg star (h2 a ha)⟩
        · exact hWW a ha b hb hab
    have hw0 : w = 0 := by rw [← hw, h1 w hmem, zero_mul]
    simp [hw0] at hcon

/-- **Spectral cuts.** For `t > 0` an element `x` of `M` has a part `w`, a partial isometry of `M`
with smaller initial and final projections, that carries `x` up to `t`. -/
theorem exists_spectral_cut (M : VonNeumannAlgebra H) {x : H →L[ℂ] H} (hx : x ∈ M) {t : ℝ}
    (ht : 0 < t) :
    ∃ w ∈ M, w * star w * w = w ∧ (∀ e, x * e = x → w * e = w) ∧ (∀ f, f * x = x → f * w = w) ∧
      ∀ z, ‖star x z‖ ^ 2 ≤ t * ‖z‖ ^ 2 + ‖x‖ ^ 2 * ‖star w z‖ ^ 2 ∧
        t * ‖w z‖ ^ 2 ≤ ‖x z‖ ^ 2 := by
  set a := x * star x with ha
  have haM : a ∈ M := mul_mem hx (star_mem hx)
  have ha0 : 0 ≤ a := mul_star_self_nonneg x
  have hasa : IsSelfAdjoint a := ha0.isSelfAdjoint
  have hna : ‖a‖ = ‖x‖ ^ 2 := by rw [ha, CStarRing.norm_self_mul_star, sq]
  -- the functions of the spectrum
  set g : ℝ → ℝ := fun r => max (r - t) 0 with hg
  set h : ℝ → ℝ := fun r => max (r - t) 0 / max r t with hh
  set k : ℝ → ℝ := fun r => (Real.sqrt (max r t))⁻¹ with hk
  have hpos : ∀ r : ℝ, 0 < max r t := fun r => lt_of_lt_of_le ht (le_max_right _ _)
  have hgc : Continuous g := by fun_prop
  have hhc : Continuous h := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun r => (hpos r).ne'
  have hkc : Continuous k := by
    refine Continuous.inv₀ (by fun_prop) fun r => (Real.sqrt_pos.2 (hpos r)).ne'
  have hspec : ∀ r ∈ spectrum ℝ a, 0 ≤ r ∧ r ≤ ‖x‖ ^ 2 := fun r hr =>
    ⟨spectrum_nonneg_of_nonneg ha0 hr, by
      have h1 := spectrum.norm_le_norm_mul_of_mem hr
      rw [hna, Real.norm_eq_abs] at h1
      exact (le_abs_self r).trans (h1.trans (mul_le_of_le_one_right (sq_nonneg _) norm_id_le))⟩
  have hgh : cfc g a = a * cfc h a := by
    have h1 := cfc_mul (fun r => r) h a (by fun_prop) hhc.continuousOn
    rw [cfc_id' ℝ a] at h1
    rw [← h1]
    refine cfc_congr fun r _ => ?_
    simp only [hg, hh]
    rcases le_total r t with hr | hr
    · simp [max_eq_right (sub_nonpos.2 hr)]
    · rw [max_eq_left hr, mul_div_cancel₀ _ (ht.trans_le hr).ne']
  have hkak : cfc k a * a * cfc k a * cfc g a = cfc g a := by
    have h1 : cfc k a * a * cfc k a = cfc (fun r => k r * r * k r) a := by
      rw [cfc_mul (fun r => k r * r) k a (by fun_prop) hkc.continuousOn,
        cfc_mul k (fun r => r) a hkc.continuousOn (by fun_prop), cfc_id' ℝ a]
    rw [h1, ← cfc_mul (fun r => k r * r * k r) g a ((hkc.mul continuous_id).mul hkc).continuousOn
      hgc.continuousOn]
    refine cfc_congr fun r _ => ?_
    simp only [hg, hk]
    rcases le_or_gt r t with hr | hr
    · simp [max_eq_right (sub_nonpos.2 hr)]
    · have h2 : 0 < r := ht.trans hr
      have h3 : (Real.sqrt r)⁻¹ * r * (Real.sqrt r)⁻¹ = 1 := by
        have := (Real.sqrt_pos.2 h2).ne'
        field_simp
        rw [Real.sq_sqrt h2.le]
      rw [max_eq_left hr.le, h3, one_mul]
  have hak : ‖cfc k a‖ ^ 2 * t ≤ 1 := by
    have h1 : ‖cfc k a‖ ≤ (Real.sqrt t)⁻¹ := norm_cfc_le (by positivity) fun r _ => by
      rw [hk, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt (le_max_right _ _))
    calc ‖cfc k a‖ ^ 2 * t ≤ (Real.sqrt t)⁻¹ ^ 2 * t := by gcongr
      _ = 1 := by rw [inv_pow, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  -- the spectral projection
  set S : Submodule ℂ H := LinearMap.range ((cfc g a : H →L[ℂ] H) : H →ₗ[ℂ] H) with hS
  set p := S.topologicalClosure.starProjection with hp
  have hpp : IsStarProjection p := isStarProjection_closureProj S
  have hpM : p ∈ M := by
    refine closureProj_mem S M ?_
    rintro y hy _ ⟨η, rfl⟩
    refine ⟨y η, ?_⟩
    simpa using (congrArg (fun T : H →L[ℂ] H => T η)
      ((mem_iff_forall_commutant M).1 (cfc_mem M haM g) y hy)).symm
  have hpg : p * cfc g a = cfc g a := closureProj_mul_eq_self S fun ξ => ⟨ξ, rfl⟩
  have hfix : ∀ T : H →L[ℂ] H, T * cfc g a = cfc g a → T * p = p := fun T hT =>
    mul_closureProj_eq_self S (by
      rintro _ ⟨η, rfl⟩
      simpa using congrArg (fun T : H →L[ℂ] H => T η) hT)
  have hks : star (cfc k a) = cfc k a := (IsSelfAdjoint.cfc (f := k) (a := a)).star_eq
  have hww : p * cfc k a * x * star (p * cfc k a * x) = p := by
    calc p * cfc k a * x * star (p * cfc k a * x)
        = p * (cfc k a * (x * star x) * cfc k a * p) := by
          simp only [star_mul, hks, hpp.isSelfAdjoint.star_eq, mul_assoc]
      _ = p := by rw [← ha, hfix _ hkak, hpp.isIdempotentElem.eq]
  refine ⟨p * cfc k a * x, mul_mem (mul_mem hpM (cfc_mem M haM k)) hx, ?_, fun e he => by
    rw [mul_assoc, he], fun f hf => ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [hww, ← mul_assoc, ← mul_assoc, hpp.isIdempotentElem.eq]
  · rw [← mul_assoc, ← mul_assoc, hfix f (by rw [hgh, ← mul_assoc, ha, ← mul_assoc, hf])]
  · have h1 : a = cfc (fun r => min r t) a + cfc g a := by
      rw [← cfc_add a (fun r => min r t) g (by fun_prop) hgc.continuousOn]
      conv_lhs => rw [← cfc_id' ℝ a]
      refine cfc_congr fun r _ => ?_
      simp only [hg]
      rcases le_total r t with hr | hr
      · simp [min_eq_left hr, max_eq_right (sub_nonpos.2 hr)]
      · simp [min_eq_right hr, max_eq_left (sub_nonneg.2 hr)]
    have h2 : ‖cfc (fun r => min r t) a‖ ≤ t := norm_cfc_le ht.le fun r hr => by
      rw [Real.norm_of_nonneg (le_min (hspec r hr).1 ht.le)]
      exact min_le_right _ _
    have h3 : ‖cfc g a‖ ≤ ‖x‖ ^ 2 := norm_cfc_le (sq_nonneg _) fun r hr => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self r ht.le).trans (hspec r hr).2) (sq_nonneg _)
    have h4 : ∀ (T : H →L[ℂ] H) (u : H), (⟪u, T u⟫_ℂ).re ≤ ‖T‖ * ‖u‖ ^ 2 := fun T u =>
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by
        rw [sq, ← mul_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg u)))
    have h5 : ⟪z, cfc g a z⟫_ℂ = ⟪p z, cfc g a (p z)⟫_ℂ := by
      have e1 : cfc g a * p = cfc g a := by
        simpa [hpp.isSelfAdjoint.star_eq, (IsSelfAdjoint.cfc (f := g) (a := a)).star_eq] using
          congrArg star hpg
      rw [← mul_apply_eq_comp, e1]
      conv_lhs => rw [← hpg, mul_apply_eq_comp, ← hpp.isSelfAdjoint.star_eq, star_eq_adjoint,
        adjoint_inner_right]
    have h6 : ‖star (p * cfc k a * x) z‖ ^ 2 = ‖p z‖ ^ 2 := by
      rw [norm_apply_sq_eq, star_star, hww, norm_apply_sq_eq, hpp.isSelfAdjoint.star_eq,
        hpp.isIdempotentElem.eq]
    rw [h6, norm_apply_sq_eq, star_star, ← ha]
    calc (⟪z, a z⟫_ℂ).re
        = (⟪z, cfc (fun r => min r t) a z⟫_ℂ).re + (⟪p z, cfc g a (p z)⟫_ℂ).re := by
          conv_lhs => rw [h1, add_apply, inner_add_right, Complex.add_re, h5]
      _ ≤ t * ‖z‖ ^ 2 + ‖x‖ ^ 2 * ‖p z‖ ^ 2 := by
          refine add_le_add ((h4 _ z).trans ?_) ((h4 _ (p z)).trans ?_) <;> gcongr
  · have h1 : ‖(p * cfc k a * x) z‖ ≤ ‖cfc k a‖ * ‖x z‖ := by
      rw [mul_assoc, mul_apply_eq_comp, mul_apply_eq_comp]
      refine (p.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hpp.norm_le).trans ?_)
      exact ContinuousLinearMap.le_opNorm _ _
    calc t * ‖(p * cfc k a * x) z‖ ^ 2 ≤ t * (‖cfc k a‖ * ‖x z‖) ^ 2 := by gcongr
      _ = ‖cfc k a‖ ^ 2 * t * ‖x z‖ ^ 2 := by ring
      _ ≤ ‖x z‖ ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hak

/-- An estimate for partial isometries between two projections holds, in a weaker form, for all
elements of `M` between them. -/
theorem norm_star_apply_sq_le {e f x : H →L[ℂ] H} {z : H}
    (h : ∀ w ∈ M, w * star w * w = w → w * e = w → f * w = w → ‖star w z‖ ^ 2 ≤ 2 * ‖w z‖ ^ 2)
    (hx : x ∈ M) (hxe : x * e = x) (hfx : f * x = x) :
    ‖star x z‖ ^ 2 ≤ (‖z‖ ^ 2 + 2 * ‖x‖ ^ 2) * ‖x z‖ := by
  have key : ∀ t : ℝ, 0 < t → ‖star x z‖ ^ 2 ≤ t * ‖z‖ ^ 2 + 2 * ‖x‖ ^ 2 * (‖x z‖ ^ 2 / t) := by
    intro t ht
    obtain ⟨w, hwM, hw, hwe, hfw, hcut⟩ := exists_spectral_cut M hx ht
    obtain ⟨h1, h2⟩ := hcut z
    have h3 := h w hwM hw (hwe e hxe) (hfw f hfx)
    have h4 : ‖w z‖ ^ 2 ≤ ‖x z‖ ^ 2 / t := (le_div_iff₀' ht).2 h2
    calc ‖star x z‖ ^ 2 ≤ t * ‖z‖ ^ 2 + ‖x‖ ^ 2 * ‖star w z‖ ^ 2 := h1
      _ ≤ t * ‖z‖ ^ 2 + ‖x‖ ^ 2 * (2 * (‖x z‖ ^ 2 / t)) := by gcongr; linarith
      _ = t * ‖z‖ ^ 2 + 2 * ‖x‖ ^ 2 * (‖x z‖ ^ 2 / t) := by ring
  rcases (norm_nonneg (x z)).eq_or_lt with h0 | h0
  · have h1 : Tendsto (fun t : ℝ => t * ‖z‖ ^ 2) (𝓝[>] 0) (𝓝 (0 * ‖z‖ ^ 2)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h1
    rw [← h0, mul_zero]
    refine ge_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    simpa [← h0] using key t ht
  · have h1 := key _ h0
    rwa [sq ‖x z‖, mul_div_cancel_right₀ _ h0.ne', mul_comm, ← add_mul] at h1

/-- **The adjoint is strongly continuous on bounded parts of a finite factor**: if the adjoints of
a bounded family tend to zero on every vector, so does the family. -/
theorem IsFiniteFactor.tendsto_apply_of_tendsto_star_apply (hM : M.IsFiniteFactor) {ι : Type*}
    {l : Filter ι} {y : ι → H →L[ℂ] H} (hyM : ∀ i, y i ∈ M) {C : ℝ} (hC : ∀ i, ‖y i‖ ≤ C)
    (hy : ∀ v, Tendsto (fun i => star (y i) v) l (𝓝 0)) (v : H) :
    Tendsto (fun i => y i v) l (𝓝 0) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using tendsto_const_nhds
  obtain ⟨e, heM, f, hfM, he, hf, he0, hf0, hsep, hw⟩ := hM.exists_corner hv
  -- the family tends to zero on `m (f v)` for `m` in `M`
  have h1 : ∀ m ∈ M, Tendsto (fun i => y i (m (f v))) l (𝓝 0) := by
    intro m hm
    have key := hM.one_mem_of_ideal heM he he0
      {x | ∀ b ∈ M, Tendsto (fun i => x (b (y i (m (f v))))) l (𝓝 0)}
      (fun x hx x' hx' b hb => by simpa using (hx b hb).add (hx' b hb))
      (fun a _ x hx b hb => by
        simpa [Function.comp_def] using (a.continuous.tendsto 0).comp (hx b hb))
      (fun a ha x hx b hb => hx (a * b) (mul_mem ha hb)) (fun b hb => ?_)
    · simpa using key 1 (one_mem M)
    set x : ι → H →L[ℂ] H := fun i => f * star m * star (y i) * (star b * e) with hxdef
    have hxs : ∀ i, star (x i) v = e (b (y i (m (f v)))) := fun i => by
      simp [hxdef, he.isSelfAdjoint.star_eq, hf.isSelfAdjoint.star_eq]
    have hxv : Tendsto (fun i => x i v) l (𝓝 0) := by
      simpa [hxdef, Function.comp_def] using
        ((f * star m).continuous.tendsto 0).comp (hy ((star b * e) v))
    set K := ‖f * star m‖ * C * ‖star b * e‖
    have hxK : ∀ i, ‖x i‖ ≤ K := fun i =>
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left ((norm_star _).trans_le (hC i)) (norm_nonneg _)))
          (norm_nonneg _))
    have hbound : ∀ i, ‖star (x i) v‖ ^ 2 ≤ (‖v‖ ^ 2 + 2 * K ^ 2) * ‖x i v‖ := fun i =>
      (norm_star_apply_sq_le hw
        (mul_mem (mul_mem (mul_mem hfM (star_mem hm)) (star_mem (hyM i)))
          (mul_mem (star_mem hb) heM))
        (by simp only [mul_assoc, he.isIdempotentElem.eq])
        (by simp only [← mul_assoc, hf.isIdempotentElem.eq])).trans (by
          have := hxK i
          gcongr)
    have hsq : Tendsto (fun i => ‖star (x i) v‖ ^ 2) l (𝓝 0) :=
      squeeze_zero (fun i => sq_nonneg _) hbound (by simpa using hxv.norm.const_mul _)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [hxs, Real.sqrt_sq] using hsq.sqrt
  -- the vectors with this property form a dense subspace
  let D : Submodule ℂ H :=
    { carrier := {u | Tendsto (fun i => y i u) l (𝓝 0)}
      add_mem' := fun {a b} ha hb => by simpa using Tendsto.add ha hb
      zero_mem' := by simpa using tendsto_const_nhds
      smul_mem' := fun c u hu => by simpa using Tendsto.const_smul hu c }
  have hDM : D.topologicalClosure.starProjection ∈ M := closureProj_mem D M fun b hb u hu => by
    have h2 : ∀ i, y i (b u) = b (y i u) := fun i =>
      (congrArg (fun T : H →L[ℂ] H => T u) ((mem_iff_forall_commutant M).1 (hyM i) b hb)).symm
    show Tendsto (fun i => y i (b u)) l (𝓝 0)
    simpa [h2, Function.comp_def] using (b.continuous.tendsto 0).comp hu
  have hD1 : D.topologicalClosure.starProjection = 1 := by
    by_contra hne
    obtain ⟨m, hm, hne'⟩ := exists_mul_mul_ne_zero M hM.centre hfM hf0
      (sub_ne_zero.2 (Ne.symm hne))
    refine hne' (hsep _ (mul_mem (sub_mem (one_mem M) hDM) hm) ?_)
    have h2 := closureProj_apply_of_mem D (h1 m hm)
    simp [h2]
  have hvD : v ∈ closure (D : Set H) := by
    have h2 := D.topologicalClosure.starProjection_apply_mem v
    rwa [hD1] at h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < |C| + 1 := by positivity
  obtain ⟨d, hd, hvd⟩ := Metric.mem_closure_iff.1 hvD (ε / 2 / (|C| + 1)) (by positivity)
  have hd' : Tendsto (fun i => y i d) l (𝓝 0) := hd
  filter_upwards [Metric.tendsto_nhds.1 hd' (ε / 2) (by positivity)] with i hi
  rw [dist_zero_right] at hi ⊢
  have h2 : ‖y i (v - d)‖ ≤ (|C| + 1) * dist v d := by
    rw [dist_eq_norm]
    exact (y i).le_of_opNorm_le ((hC i).trans ((le_abs_self C).trans (by linarith))) _
  have h3 := mul_lt_mul_of_pos_left hvd hpos
  rw [mul_div_cancel₀ _ hpos.ne'] at h3
  calc ‖y i v‖ = ‖y i (v - d) + y i d‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖y i (v - d)‖ + ‖y i d‖ := norm_add_le _ _
    _ < ε := by linarith

end VonNeumannAlgebra
