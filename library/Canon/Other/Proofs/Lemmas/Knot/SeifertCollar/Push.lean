import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Chart
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Carrier
import Mathlib.Topology.Homotopy.Equiv

/-!
# A Seifert surface pushed off its boundary

Charts along the link give flat coordinates in which the surface is a half plane. Pushing into the
half plane, one chart after another, shows that the surface less the link is homotopy equivalent
to the whole surface by the inclusion, so it is path connected.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology unitInterval
open Set Filter Metric

namespace Canon

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Euclidean three-space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- At a point of the link there are coordinates in which the surface is the half plane
`α = 0 ≤ β` and the link is its edge, and a vector along which `β` has slope one. -/
theorem exists_halfPlane_chart {k : Space} (hk : k ∈ L.image) :
    ∃ (φ : OpenPartialHomeomorph Space Space) (α β : Space →L[ℝ] ℝ) (m : Space),
      k ∈ φ.source ∧ α m = 0 ∧ β m = 1 ∧ α (φ k) = 0 ∧ β (φ k) = 0 ∧
      (∀ y ∈ φ.source, y ∈ F.carrier ↔ α (φ y) = 0 ∧ 0 ≤ β (φ y)) ∧
      ∀ y ∈ φ.source, y ∈ L.image ↔ α (φ y) = 0 ∧ β (φ y) = 0 := by
  obtain ⟨V, hV, hkV, f, h, hf, hh, hcar, himg, hn, hw⟩ :=
    F.exists_adapted_chart (F.image_subset hk)
  obtain ⟨hd, hker⟩ := hn k ⟨F.image_subset hk, hkV⟩
  obtain ⟨m, hm, hm'⟩ := hw k ⟨hk, hkV⟩
  set n := F.normal k
  have hnn : ⟪n, n⟫ = (1 : ℝ) := F.inner_normal_self (F.image_subset hk)
  have hnm : ⟪n, m⟫ = (0 : ℝ) :=
    (mul_eq_zero.1 ((hker m).symm.trans hm)).resolve_left hd.ne'
  have hm0 : m ≠ 0 := fun e => by rw [e, map_zero] at hm'; exact lt_irrefl _ hm'
  set α : Space →L[ℝ] ℝ := innerSL ℝ n with hα
  set β : Space →L[ℝ] ℝ := (‖m‖ ^ 2)⁻¹ • innerSL ℝ m with hβ
  have hαn : α n = 1 := by rw [hα, innerSL_apply_apply, hnn]
  have hαm : α m = 0 := by simp [hα, hnm]
  have hβm : β m = 1 := by simp [hβ, hm0]
  have hβn : β n = 0 := by simp [hβ, real_inner_comm n m, hnm]
  set g : Space → Space := fun y => y + (f y - α y) • n + (h y - β y) • m
  have hf' := hf.contDiffAt (hV.mem_nhds hkV)
  have hh' := hh.contDiffAt (hV.mem_nhds hkV)
  have hg : ContDiffAt ℝ 1 g k :=
    (contDiffAt_id.add (((hf'.of_le (by simp)).sub α.contDiff.contDiffAt).smul
      contDiffAt_const)).add
      (((hh'.of_le (by simp)).sub β.contDiff.contDiffAt).smul contDiffAt_const)
  have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ _ + (fderiv ℝ f k - α).smulRight n +
      (fderiv ℝ h k - β).smulRight m) k :=
    ((hasFDerivAt_id k).add ((((hf'.differentiableAt (by simp)).hasFDerivAt).sub
      α.hasFDerivAt).smul_const n)).add
      ((((hh'.differentiableAt (by simp)).hasFDerivAt).sub β.hasFDerivAt).smul_const m)
  have hinj : Function.Injective (fderiv ℝ g k) := by
    rw [hgd.fderiv, injective_iff_map_eq_zero]
    intro v hv
    simp only [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply] at hv
    have h1 := congrArg α hv
    simp only [map_add, map_smul, smul_eq_mul, hαn, hαm, map_zero] at h1
    have hfv : fderiv ℝ f k v = 0 := by linarith
    have hαv : α v = 0 := (mul_eq_zero.1 ((hker v).symm.trans hfv)).resolve_left hd.ne'
    rw [hfv, hαv, sub_zero, zero_smul, add_zero] at hv
    have h2 := congrArg β hv
    simp only [map_add, map_smul, smul_eq_mul, hβm, map_zero] at h2
    have hhv : fderiv ℝ h k v = 0 := by linarith
    rw [hhv, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hv
    have h3 := congrArg (fderiv ℝ h k) hv
    rw [hhv, map_smul, smul_eq_mul] at h3
    rw [hv, (mul_eq_zero.1 h3.symm).resolve_right hm'.ne', zero_smul]
  let A : Space ≃L[ℝ] Space := LinearEquiv.toContinuousLinearEquiv
    (LinearEquiv.ofBijective (fderiv ℝ g k).toLinearMap
      ⟨hinj, LinearMap.surjective_of_injective hinj⟩)
  have hA : HasFDerivAt g (A : Space →L[ℝ] Space) k := by
    rw [show (A : Space →L[ℝ] Space) = fderiv ℝ g k from ContinuousLinearMap.ext fun v => rfl]
    exact (hg.differentiableAt one_ne_zero).hasFDerivAt
  set φ := (hg.toOpenPartialHomeomorph g hA one_ne_zero).restrOpen V hV with hφ
  have hcoe : ⇑φ = g := rfl
  have hsV : φ.source ⊆ V := by
    rw [hφ, OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  have hαg : ∀ y, α (g y) = f y := fun y => by
    simp only [g, map_add, map_smul, smul_eq_mul, hαn, hαm]; ring
  have hβg : ∀ y, β (g y) = h y := fun y => by
    simp only [g, map_add, map_smul, smul_eq_mul, hβn, hβm]; ring
  have hk0 := ((Set.ext_iff.1 himg k).1 ⟨hk, hkV⟩).2
  refine ⟨φ, α, β, m, ?_, hαm, hβm, ?_, ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [hφ, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hg.mem_toOpenPartialHomeomorph_source hA one_ne_zero, hkV⟩
  · rw [hcoe, hαg, hk0.1]
  · rw [hcoe, hβg, hk0.2]
  · rw [hcoe, hαg, hβg]
    exact ⟨fun hyc => ((Set.ext_iff.1 hcar y).1 ⟨hyc, hsV hy⟩).2,
      fun hfh => ((Set.ext_iff.1 hcar y).2 ⟨hsV hy, hfh⟩).1⟩
  · rw [hcoe, hαg, hβg]
    exact ⟨fun hyc => ((Set.ext_iff.1 himg y).1 ⟨hyc, hsV hy⟩).2,
      fun hfh => ((Set.ext_iff.1 himg y).2 ⟨hsV hy, hfh⟩).1⟩

/-- Near a point of the link the surface can be pushed into itself so that the points nearby leave
the link and a point that stays on the link does not move. -/
lemma exists_push_near {k : Space} (hk : k ∈ L.image) :
    ∃ B ∈ 𝓝 k, ∃ P : C(I × F.carrier, F.carrier), (∀ p, P (0, p) = p) ∧
      ∀ t p, (P (t, p) : Space) ∈ L.image → P (t, p) = p ∧ (t = 0 ∨ (p : Space) ∉ B) := by
  obtain ⟨φ, α, β, m, hks, hαm, hβm, -, -, hcar, himg⟩ := F.exists_halfPlane_chart hk
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target _ (φ.map_source hks)
  have hm : 0 < ‖m‖ := norm_pos_iff.2 fun e => by simp [e] at hβm
  set b : Space → ℝ := fun z => max 0 (r / 2 - ‖z - φ k‖) / ‖m‖ with hb
  have hb0 : ∀ z, 0 ≤ b z := fun z => div_nonneg (le_max_left _ _) hm.le
  set S := φ.source ∩ φ ⁻¹' ball (φ k) r with hS
  have hSo : IsOpen S := φ.isOpen_inter_preimage isOpen_ball
  have hin : ∀ (t : I) (y : Space), y ∈ S → φ y + ((t : ℝ) * b (φ y)) • m ∈ ball (φ k) r := by
    intro t y hy
    have hy' : ‖φ y - φ k‖ < r := mem_ball_iff_norm.1 hy.2
    rw [mem_ball_iff_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg t.2.1 (hb0 _)), mul_assoc, hb,
      div_mul_cancel₀ _ hm.ne']
    rcases le_total (r / 2 - ‖φ y - φ k‖) 0 with h | h
    · rw [max_eq_left h, mul_zero, add_zero]; exact hy'
    · rw [max_eq_right h]
      nlinarith [mul_le_of_le_one_left h t.2.2]
  obtain ⟨mv, hmv₁, hmv₂⟩ : ∃ mv : I × F.carrier → Space,
      (∀ q, (q.2 : Space) ∈ S → mv q = φ.symm (φ q.2 + ((q.1 : ℝ) * b (φ q.2)) • m)) ∧
        ∀ q, (q.2 : Space) ∉ S → mv q = q.2 := by
    classical
    exact ⟨fun q => if (q.2 : Space) ∈ S then φ.symm (φ q.2 + ((q.1 : ℝ) * b (φ q.2)) • m) else q.2,
      fun q hq => if_pos hq, fun q hq => if_neg hq⟩
  have hval : ∀ (t : I) (p : F.carrier), (p : Space) ∈ S →
      mv (t, p) ∈ φ.source ∧ φ (mv (t, p)) = φ p + ((t : ℝ) * b (φ p)) • m := fun t p hp => by
    have := hball (hin t p hp)
    rw [hmv₁ (t, p) hp]
    exact ⟨φ.map_target this, φ.right_inv this⟩
  have hmemc : ∀ q, mv q ∈ F.carrier := by
    rintro ⟨t, p⟩
    by_cases hp : (p : Space) ∈ S
    · obtain ⟨h1, h2⟩ := hval t p hp
      obtain ⟨hα, hβ⟩ := (hcar p hp.1).1 p.2
      rw [hcar _ h1, h2, map_add, map_add, map_smul, map_smul, hαm, hβm, smul_eq_mul, smul_eq_mul,
        hα, mul_zero, add_zero, mul_one]
      exact ⟨rfl, add_nonneg hβ (mul_nonneg t.2.1 (hb0 _))⟩
    · rw [hmv₂ (t, p) hp]
      exact p.2
  have hK : IsClosed (φ.symm '' closedBall (φ k) (r / 2)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono
      ((closedBall_subset_ball (by linarith)).trans hball))).isClosed
  have hzero : ∀ (y : Space), y ∈ S → y ∉ φ.symm '' closedBall (φ k) (r / 2) → b (φ y) = 0 := by
    intro y hy hyK
    have : r / 2 < ‖φ y - φ k‖ := not_le.1 fun hle =>
      hyK ⟨φ y, mem_closedBall_iff_norm.2 hle, φ.left_inv hy.1⟩
    rw [hb]
    simp [max_eq_left (sub_nonpos.2 this.le)]
  have hc : Continuous mv := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : (q.2 : Space) ∈ S
    · have ho : ∀ᶠ q' : I × F.carrier in 𝓝 q, (q'.2 : Space) ∈ S :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (hSo.mem_nhds hq)
      refine ContinuousAt.congr ?_ (ho.mono fun q' hq' => (hmv₁ q' hq').symm)
      have hφc : ContinuousAt (fun q' : I × F.carrier => φ q'.2) q :=
        (φ.continuousAt hq.1).comp (f := fun q' : I × F.carrier => (q'.2 : Space))
          (continuous_subtype_val.comp continuous_snd).continuousAt
      have hbc : Continuous b := by rw [hb]; fun_prop
      exact (φ.continuousAt_symm (hball (hin q.1 q.2 hq))).comp
        (f := fun q' : I × F.carrier => φ q'.2 + ((q'.1 : ℝ) * b (φ q'.2)) • m)
        (hφc.add (((continuous_subtype_val.comp continuous_fst).continuousAt.mul
          (hbc.continuousAt.comp hφc)).smul continuousAt_const))
    · have hqK : (q.2 : Space) ∉ φ.symm '' closedBall (φ k) (r / 2) := by
        rintro ⟨z, hz, hze⟩
        have hzb : z ∈ ball (φ k) r := closedBall_subset_ball (by linarith) hz
        exact hq (hze ▸ ⟨φ.map_target (hball hzb), by rwa [mem_preimage, φ.right_inv (hball hzb)]⟩)
      have ho : ∀ᶠ q' : I × F.carrier in 𝓝 q,
          (q'.2 : Space) ∉ φ.symm '' closedBall (φ k) (r / 2) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt.eventually
          (hK.isOpen_compl.mem_nhds hqK)
      refine ((continuous_subtype_val.comp continuous_snd).continuousAt).congr
        (ho.mono fun q' hq' => ?_)
      by_cases hq'S : (q'.2 : Space) ∈ S
      · rw [hmv₁ q' hq'S, hzero _ hq'S hq', mul_zero, zero_smul, add_zero, φ.left_inv hq'S.1]
        rfl
      · rw [hmv₂ q' hq'S]
        rfl
  obtain ⟨hhalf, hball'⟩ : φ k ∈ ball (φ k) (r / 2) ∧ ball (φ k) (r / 2) ⊆ ball (φ k) r :=
    ⟨mem_ball_self (half_pos hr), ball_subset_ball (half_le_self hr.le)⟩
  have hB : φ.source ∩ φ ⁻¹' ball (φ k) (r / 2) ∈ 𝓝 k :=
    (φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hks, hhalf⟩
  let P : C(I × F.carrier, F.carrier) := ⟨fun q => ⟨mv q, hmemc q⟩, hc.subtype_mk hmemc⟩
  have hP : ∀ q, (P q : Space) = mv q := fun q => rfl
  refine ⟨_, hB, P, fun p => Subtype.ext ((hP (0, p)).trans ?_), fun t p ht => ?_⟩
  · by_cases hp : (p : Space) ∈ S
    · rw [hmv₁ (0, p) hp, Icc.coe_zero, zero_mul, zero_smul, add_zero]
      exact φ.left_inv hp.1
    · exact hmv₂ (0, p) hp
  rw [hP] at ht
  by_cases hp : (p : Space) ∈ S
  swap
  · exact ⟨Subtype.ext ((hP (t, p)).trans (hmv₂ (t, p) hp)),
      Or.inr fun hpB => hp ⟨hpB.1, hball' hpB.2⟩⟩
  obtain ⟨h1, h2⟩ := hval t p hp
  obtain ⟨-, hβ⟩ := (hcar p hp.1).1 p.2
  have hsum := ((himg _ h1).1 ht).2
  rw [h2, map_add, map_smul, hβm, smul_eq_mul, mul_one] at hsum
  have h0 : (t : ℝ) * b (φ p) = 0 := by nlinarith [mul_nonneg t.2.1 (hb0 (φ p))]
  refine ⟨Subtype.ext ((hP (t, p)).trans ?_), ?_⟩
  · rw [hmv₁ (t, p) hp]
    simp only [h0, zero_smul, add_zero]
    exact φ.left_inv hp.1
  · rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl (Subtype.ext h)
    · refine Or.inr fun hpB => ?_
      have hlt : 0 < r / 2 - ‖φ p - φ k‖ := sub_pos.2 (mem_ball_iff_norm.1 hpB.2)
      rw [hb] at h
      exact (div_pos (hlt.trans_le (le_max_right _ _)) hm).ne' h

/-- A Seifert surface can be pushed into itself so that at all positive times it misses the
link. -/
theorem exists_homotopy_off_link : ∃ P : C(I × F.carrier, F.carrier), (∀ p, P (0, p) = p) ∧
    ∀ t p, (P (t, p) : Space) ∈ L.image → t = 0 ∧ (p : Space) ∈ L.image := by
  obtain ⟨P, hP0, hP⟩ := L.isCompact_image.induction_on
    (p := fun s => ∃ P : C(I × F.carrier, F.carrier), (∀ p, P (0, p) = p) ∧
      ∀ t p, (P (t, p) : Space) ∈ L.image → P (t, p) = p ∧ (t = 0 ∨ (p : Space) ∉ s))
    ⟨⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ _ _ => ⟨rfl, Or.inr fun h => h⟩⟩
    (fun s t hst ⟨P, h0, h⟩ => ⟨P, h0, fun u p hu =>
      ⟨(h u p hu).1, (h u p hu).2.imp id fun hp hps => hp (hst hps)⟩⟩)
    (fun s t ⟨P, h0, h⟩ ⟨Q, k0, k⟩ => ⟨Q.comp (ContinuousMap.fst.prodMk P),
      fun p => by simp [h0, k0], fun u p hu => by
        change (Q (u, P (u, p)) : Space) ∈ L.image at hu
        have hQ := k u (P (u, p)) hu
        rw [show Q (u, P (u, p)) = P (u, p) from hQ.1] at hu
        obtain ⟨hp, hp'⟩ := h u p hu
        refine ⟨hQ.1.trans hp, ?_⟩
        rcases hp' with h' | h'
        · exact Or.inl h'
        rcases hQ.2 with h'' | h''
        · exact Or.inl h''
        · exact Or.inr fun hps => hps.elim h' (hp ▸ h'')⟩)
    (fun k hk => by
      obtain ⟨B, hB, P, h0, h⟩ := F.exists_push_near hk
      exact ⟨B, mem_nhdsWithin_of_mem_nhds hB, P, h0, h⟩)
  refine ⟨P, hP0, fun t p ht => ?_⟩
  obtain ⟨he, hor⟩ := hP t p ht
  have hp : (p : Space) ∈ L.image := by rwa [he] at ht
  exact ⟨hor.resolve_right (not_not_intro hp), hp⟩

/-- The surface less the link is homotopy equivalent to the surface by the inclusion. -/
theorem exists_homotopyEquiv_interior :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(F.carrier \ L.image) F.carrier,
      ∀ p, (e p : Space) = p := by
  obtain ⟨P, hP0, hP⟩ := F.exists_homotopy_off_link
  set incl : C(↥(F.carrier \ L.image), F.carrier) :=
    ⟨fun p => ⟨p, p.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  set r : C(F.carrier, ↥(F.carrier \ L.image)) :=
    ⟨fun p => ⟨P (1, p), (P (1, p)).2, fun h => one_ne_zero (hP 1 p h).1⟩,
      (continuous_subtype_val.comp (P.continuous.comp (Continuous.prodMk_right _))).subtype_mk _⟩
  refine ⟨⟨incl, r, ?_, ?_⟩, fun p => rfl⟩
  · exact ContinuousMap.Homotopic.symm ⟨⟨⟨fun q : I × ↥(F.carrier \ L.image) =>
      ⟨P (q.1, incl q.2), (P _).2, fun h => q.2.2.2 (hP _ _ h).2⟩,
      (continuous_subtype_val.comp (P.continuous.comp
        (continuous_fst.prodMk (incl.continuous.comp continuous_snd)))).subtype_mk _⟩,
      fun p => Subtype.ext (by simp [hP0]; rfl), fun p => rfl⟩⟩
  · exact ContinuousMap.Homotopic.symm ⟨⟨P, hP0, fun p => rfl⟩⟩

/-- The surface less the link is path connected. -/
theorem isPathConnected_interior : IsPathConnected (F.carrier \ L.image) := by
  obtain ⟨P, hP0, hP⟩ := F.exists_homotopy_off_link
  have := F.pathConnectedSpace_carrier
  obtain ⟨x, hx⟩ := F.isConnected.nonempty
  have hr : IsPathConnected (range fun p : F.carrier => (P (1, p) : Space)) :=
    isPathConnected_range (continuous_subtype_val.comp
      (P.continuous.comp (Continuous.prodMk_right _)))
  have hsub : (range fun p : F.carrier => (P (1, p) : Space)) ⊆ F.carrier \ L.image := by
    rintro _ ⟨p, rfl⟩
    exact ⟨(P (1, p)).2, fun h => one_ne_zero (hP 1 p h).1⟩
  refine ⟨P (1, ⟨x, hx⟩), hsub ⟨_, rfl⟩, fun {y} hy => ?_⟩
  refine ((hr.joinedIn _ ⟨⟨x, hx⟩, rfl⟩ _ ⟨⟨y, hy.1⟩, rfl⟩).mono hsub).trans ?_
  refine JoinedIn.symm ⟨⟨⟨fun t => P (t, ⟨y, hy.1⟩), continuous_subtype_val.comp
    (P.continuous.comp (Continuous.prodMk_left _))⟩, by simp [hP0], rfl⟩,
    fun t => ⟨(P _).2, fun h => hy.2 (hP _ _ h).2⟩⟩

end SeifertSurface

end Canon
