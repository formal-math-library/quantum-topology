/-
Sets where a field does not move, for another field and another frame.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumSeries
import Canon.Lemmas.SeibergWitten.LargeField.WeakTorsion
import Canon.Lemmas.SeibergWitten.LargeField.Zeros
import Canon.Lemmas.SeibergWitten.VortexEnd.StaticSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.ZeroCutoffs
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd

/-!
# Another field in a set where nothing moves

A field with zeros has a vacuum off them, and a surface that does not move has a section. If the
field is turned by unit quaternions, far from its zeros and from the surface, then the vacuum and
the section are turned, too. The frame may change where neither is.

## Main definitions

* `SeibergWitten.VortexEnd.StillSet.IsTurn`: fields that come from that of the set by turns.
* `SeibergWitten.VortexEnd.StillSet.turned`: the set for such a field.

## Main result

* `SeibergWitten.VortexEnd.StillSet.HasSurface.turned`
-/

open Complex Filter Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {J : Type*}

/-- Near the domain of `N` the unit quaternions `r` turn its field into `F`, up to the factor `l`.
Nothing is turned near the flat coordinates. The vector field `u'` has the components of `u`, and
near the domain the frames agree. -/
structure StillSet.IsTurn (N : StillSet he u J)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (u' : (y : Y) → TangentSpace (𝓡 3) y) (F : Y → Fin 3 → ℝ) (r : Y → ℍ[ℝ]) (l : Y → ℝ) :
    Prop where
  direction_eq : direction he' u' = direction he u
  contMDiff_field : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ F
  contMDiff_turn : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ r
  contMDiff_factor : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l
  norm_eq_one (y : Y) : ‖r y‖ = 1
  pos (y : Y) : 0 < l y
  eventually_eq : ∀ᶠ y in 𝓝ˢ N.domain, (∀ k, e' k y = e k y) ∧
    imQ (F y) * r y = l y • (r y * imQ (N.field y))
  eventually_eq_one (j : J) : ∀ᶠ y in 𝓝ˢ ((N.chart j).toFun '' closure (N.chart j).region),
    F y = N.field y ∧ r y = 1 ∧ l y = 1

variable {N : StillSet he u J} {F : Y → Fin 3 → ℝ} {r : Y → ℍ[ℝ]} {l : Y → ℝ}

/-- Nothing changes near the flat coordinates. -/
private theorem StillSet.IsTurn.subset_interior (h : N.IsTurn he' u' F r l) (j : J) :
    (N.chart j).toFun '' closure (N.chart j).region ⊆ interior
      {y | (∀ k, e' k y = e k y) ∧ F y = N.field y ∧ r y = 1 ∧ l y = 1} := by
  refine subset_interior_iff_mem_nhdsSet.2 ?_
  filter_upwards [h.eventually_eq_one j, h.eventually_eq.filter_mono (nhdsSet_mono
    (subset_union_of_subset_right (subset_iUnion _ j) _))] with y h1 h2 using ⟨h2.1, h1⟩

/-- **The set where nothing moves**, for the turned field. -/
def StillSet.turned (h : N.IsTurn he' u' F r l) : StillSet he' u' J where
  carrier := N.carrier
  field := F
  chart j :=
    { N.chart j with
      source := (N.chart j).source ∩ (N.chart j).toFun ⁻¹'
        interior {y | (∀ k, e' k y = e k y) ∧ F y = N.field y ∧ r y = 1 ∧ l y = 1}
      isFlatLine :=
        have h1 := (N.chart j).isFlatLine
        { isFlatRegion :=
            { h1.isFlatRegion with
              isOpen := h1.isFlatRegion.contMDiffOn.continuousOn.isOpen_inter_preimage
                h1.isFlatRegion.isOpen isOpen_interior
              contMDiffOn := h1.isFlatRegion.contMDiffOn.mono inter_subset_left
              mfderiv_apply p hp q := by
                simp only [h1.isFlatRegion.mfderiv_apply p hp.1 q, (interior_subset hp.2).1] }
          injOn := h1.injOn.mono inter_subset_left
          isFlatFrame := h1.isFlatFrame
          direction_eq p hp := (congrFun h.direction_eq _).trans (h1.direction_eq p hp.1)
          rate_ne_zero := h1.rate_ne_zero
          contDiff := h1.contDiff
          field_apply p hp := (interior_subset hp.2).2.1.trans (h1.field_apply p hp.1) }
      closure_subset p hp := ⟨(N.chart j).closure_subset hp, h.subset_interior j ⟨p, hp, rfl⟩⟩ }
  core := N.core
  vacuum y := √(l y) • (r y * N.vacuum y)
  isClosed_carrier := N.isClosed_carrier
  isCompact_core := N.isCompact_core
  carrier_subset := N.carrier_subset
  disjoint i j hij := (N.disjoint hij).mono (image_mono inter_subset_left)
    (image_mono inter_subset_left)
  exists_pow_le := N.exists_pow_le
  eventually_vacuum := by
    filter_upwards [N.eventually_vacuum, h.eventually_eq.filter_mono
      (nhdsSet_mono subset_union_left)] with y h1 h2
    have h3 : r y * star (r y) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h.norm_eq_one, one_mul,
        Quaternion.coe_one]
    refine ⟨h.contMDiff_field y, ((Real.contDiffAt_sqrt (h.pos y).ne').comp_contMDiffAt
      (h.contMDiff_factor y)).smul (contMDiffAt_mul (h.contMDiff_turn y) h1.2.1),
      smul_ne_zero (Real.sqrt_pos.2 (h.pos y)).ne' (mul_ne_zero (norm_ne_zero_iff.1
        (by rw [h.norm_eq_one]; exact one_ne_zero)) h1.2.2.1), ?_⟩
    rw [h.direction_eq, Quaternion.star_smul, star_mul, smul_mul_assoc, smul_mul_smul_comm,
      Real.mul_self_sqrt (h.pos y).le, ← mul_assoc, mul_assoc (r y), mul_assoc (r y), h1.2.2.2,
      ← smul_mul_assoc, ← h2.2, mul_assoc, h3, mul_one]
  eventually_eq_smul j := by
    filter_upwards [N.eventually_eq_smul j] with y h1 ⟨p, hp, hpy⟩
    obtain ⟨v, a, b, ha, hb, hv, h2, h3⟩ := h1 ⟨p, hp.1, hpy⟩
    obtain ⟨-, h5, h6, h7⟩ := hpy ▸ interior_subset hp.2
    refine ⟨v, a, b, ha, hb, hv, h5.trans h2, ?_⟩
    rw [h6, h7, Real.sqrt_one, one_smul, one_mul]
    exact h3.trans (congrArg (fun n => b • alphaPart v n _) (congrFun h.direction_eq y).symm)

variable (ht : N.IsTurn he' u' F r l)

/-- The turned field is as slow as the first one. -/
theorem StillSet.IsSlow.turned {δ : ℝ} (h : N.IsSlow δ) : (N.turned ht).IsSlow δ := h

/-- Functions that cut off the zeros of the first field do so for the turned one. -/
theorem StillSet.AreCutoffs.turned {η : ℝ} {b : J → Y → ℝ} (h : N.AreCutoffs η b) :
    (N.turned ht).AreCutoffs η b where
  contMDiff := h.contMDiff
  mem_Icc := h.mem_Icc
  tsupport_subset := h.tsupport_subset
  exists_eventually_eq := h.exists_eventually_eq
  exists_slow j := by
    obtain ⟨Λ, hΛ, c, hc, h1⟩ := h.exists_slow j
    refine ⟨Λ, hΛ, c, hc, fun p hp hpb => ⟨(h1 p hp hpb).1, fun hp1 hp2 i => ?_⟩⟩
    have h2 := (h1 p hp hpb).2 hp1 hp2 i
    rwa [frameDeriv, ← (interior_subset (ht.subset_interior j ⟨p, subset_closure hp, rfl⟩)).1] at h2

variable {ι : Type*} {T : ι → LinearTube e} {k : ι → ℕ} {ν : ι → ℝ} {V V' Z U : Set Y}
  {v v' : Y → Fin 3 → ℝ} {μ : Y → ℝ} {s : Y → ℍ[ℝ]}

/-- Sections near a point do not depend on the frame elsewhere. -/
private theorem isSectionAt_congr_frame (hu : direction he' u' = direction he u)
    {T' : ι → LinearTube e'} (hT : ∀ i, (T' i).toFun = (T i).toFun) {p : ℝ × Y}
    (h : IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) p)
    (he'e : ∀ᶠ y in 𝓝 p.2, ∀ k, e' k y = e k y) :
    IsSectionAt he' u' v T' k (univ ×ˢ Z) (fun _ => s) p := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ k, e' k q.2 = e k q.2 := continuousAt_snd.eventually he'e
  have h2 {q : ℝ × Y} (hq : ∀ k, e' k q.2 = e k q.2) :
      pathDeriv e' (fun _ => s) q.1 q.2 = pathDeriv e (fun _ => s) q.1 q.2 := by
    funext a
    simp only [pathDeriv, frameDeriv, hq]
  refine ⟨h.eventually_contMDiffAt, ?_, ?_, ?_, fun hp => ?_, fun i t hi ht => ?_⟩
  · simpa only [hu] using h.eventually_imQ_mul
  · simpa only [hT] using h.eventually_eq_zero_iff
  · filter_upwards [h.eventually_defect, h1] with q h3 h4 h5 a
    rw [defect, h2 h4]
    exact h3 h5 a
  · rw [h2 h1.self_of_nhds]
    exact h.exists_ne_zero hp
  · simpa only [hT] using h.exists_eq i t hi (by rwa [← hT])

variable [T2Space Y] [CompactSpace Y] [Finite ι]

/-- **A surface that does not move**, for the turned field. -/
theorem StillSet.HasSurface.turned
    (h : N.HasSurface (fun _ => v) (fun _ => μ) T k k k ν V (univ ×ˢ Z) (fun _ _ _ => 0)
      (fun _ _ _ => 0) fun _ => s)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v') (hvr : ∀ y, imQ (v' y) * r y = r y * imQ (v y))
    (hU : IsOpen U) (hUe : ∀ y ∈ U, (∀ k, e' k y = e k y) ∧ r y = 1 ∧ l y = 1)
    (hsU : ∀ y ∉ V, s y = 0 → y ∈ U) (hT : ∀ i, ∀ y ∈ (T i).image (T i).radius, y ∈ U)
    (hsT : ∀ i, ∃ d : ℤ, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → s (T i p) =
      orbitSpinor (exp (2 * Real.pi * I * d * p.1 / (T i).period) * p.2 ^ k i))
    (hV' : IsClosed V') (hVV' : V ⊆ interior V') (hV'N : V' ⊆ interior N.carrier) :
    (N.turned ht).HasSurface (fun _ => v') (fun _ y => l y * μ y)
      (fun i => (T i).congr fun y hy => (hUe y (hT i y hy)).1) k k k ν V' (univ ×ˢ Z)
      (fun _ _ _ => 0) (fun _ _ _ => 0) fun _ y => r y * s y := by
  have hμ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ := h.isSteady_length.contMDiff.comp
    (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s := h.isSteady.contMDiff.comp
    (f := fun y : Y => ((0 : ℝ), y)) (contMDiff_const.prodMk contMDiff_id)
  have hx : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => r y * s y := fun y =>
    contMDiffAt_mul (ht.contMDiff_turn y) (hs y)
  have hv1 {y : Y} (hy : r y = 1) : v' y = v y := by
    have h1 := hvr y
    rw [hy, mul_one, one_mul] at h1
    rw [← imVec_imQ (v' y), h1, imVec_imQ]
  have hUx {y : Y} (hy : y ∈ U) : r y * s y = s y ∧ v' y = v y :=
    ⟨by rw [(hUe y hy).2.1, one_mul], hv1 (hUe y hy).2.1⟩
  have hx0 (y : Y) : r y * s y = 0 ↔ s y = 0 := by
    have h1 : r y ≠ 0 := norm_ne_zero_iff.1 (by rw [ht.norm_eq_one]; exact one_ne_zero)
    simp [h1]
  have hxn (y : Y) : ‖r y * s y‖ = ‖s y‖ := by rw [norm_mul, ht.norm_eq_one, one_mul]
  have hxv (y : Y) : imQ (v' y) * (r y * s y) = r y * s y * imQ (direction he' u' y) := by
    rw [ht.direction_eq, ← mul_assoc, hvr, mul_assoc, h.imQ_mul 0 y, mul_assoc]
  have hNd : N.carrier ⊆ N.domain := N.carrier_subset.trans (union_subset_union interior_subset
    (iUnion_mono fun j => image_mono subset_closure))
  let T' (i : ι) : LinearTube e' := (T i).congr fun y hy => (hUe y (hT i y hy)).1
  have hσ : IsSurfaceSection he' u' (fun _ => v') T' k k k ν V' (univ ×ˢ Z) (fun _ _ _ => 0)
      (fun _ _ _ => 0) fun _ y => r y * s y := by
    refine isSurfaceSection_const (ht.direction_eq ▸ hn) hv' (fun y => ?_) hx hxv (fun y hy => ?_)
      (fun y hy hy0 w hw hw0 => ?_) (fun y hy i t hi => h.ne_core (0, y) ⟨trivial, hy⟩ i t hi)
      (fun i => ?_) fun i hi t => h.rotation_eq i (.inl hi) t
    · have h1 := congrArg norm (hvr y)
      rw [norm_mul, norm_mul, ht.norm_eq_one, mul_one, one_mul, norm_imQ (h.dotProduct_self 0 y),
        norm_imQ_eq, Real.sqrt_eq_one] at h1
      exact h1
    · have hyV : y ∉ V := fun h1 => hy (interior_subset (hVV' h1))
      have h1 := h.isMovingSectionAt (0, y) hyV
      by_cases hyU : y ∈ U
      · have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), y), p.2 ∈ U :=
          continuousAt_snd.eventually (hU.eventually_mem hyU)
        have h3 : IsSectionAt he' u' v T' k (univ ×ˢ Z) (fun _ => s) (0, y) :=
          isSectionAt_congr_frame ht.direction_eq (T := T) (T' := T') (fun _ => rfl) h1
            ((hU.eventually_mem hyU).mono fun z hz => (hUe z hz).1)
        exact (h3.congr (τ := fun _ y => r y * s y) (h2.mono fun p hp => (hUx hp).1)).congr_field
          (h2.mono fun p hp => ⟨(hUx hp).2, Iff.rfl⟩)
      · have h2 : s y ≠ 0 := fun h2 => hyU (hsU y hyV h2)
        refine isMovingSectionAt_of_ne_zero ?_ (mt (hx0 y).1 h2) fun i t hi hy => h2 ?_
        · filter_upwards [h1.eventually_eq_zero_iff,
            (hs.continuous.comp continuous_snd).continuousAt.eventually_ne h2] with p h3 h4
          exact ⟨(hx p.2).comp p contMDiffAt_snd, hxv p.2, fun h5 => h4 (h3.2 (.inl h5))⟩
        · exact h1.eventually_eq_zero_iff.self_of_nhds.2 (.inr ⟨i, t, hi, hy⟩)
    · have hyN := hNd (interior_subset (hV'N hy))
      have h2 := (ht.eventually_eq.self_of_nhdsSet y hyN).1
      have hs0 := (hx0 y).1 hy0
      have hvs : imQ (v y) * star (r y) = star (r y) * imQ (v' y) := by
        have h3 : star (r y) * r y = 1 := by
          rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one, one_mul,
            Quaternion.coe_one]
        have h4 : r y * star (r y) = 1 := by
          rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ht.norm_eq_one, one_mul,
            Quaternion.coe_one]
        rw [← one_mul (imQ (v y)), ← h3, mul_assoc (star (r y)), ← hvr, mul_assoc, mul_assoc, h4,
          mul_one]
      have h3 (a : ℍ[ℝ]) : pathDeriv e' (fun _ y => r y * s y) 0 y a =
          r y * pathDeriv e (fun _ => s) 0 y a := by
        have h4 := VortexSurface.pathDeriv_bilin (e := e) (f := fun _ => r) (g := fun _ => s)
          (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (t := 0) (y := y)
          ((ht.contMDiff_turn.comp contMDiff_snd).mdifferentiableAt (by simp))
          ((hs.comp contMDiff_snd).mdifferentiableAt (by simp)) a
        rw [hs0, map_zero, zero_add] at h4
        refine .trans ?_ h4
        simp only [pathDeriv, frameDeriv, h2]
        rfl
      obtain ⟨c, hc, h1⟩ := h.exists_le
      have h4 := h1 0 y (fun i hi => disjoint_left.1 (h.disjoint_domain i) (.inr hyN) (image_mono
        (fun p hp => lt_trans (b := (T i).radius / 3) hp (by linarith [(T i).radius_pos])) hi))
        (by rwa [hs0, norm_zero]) (star (r y) * w)
        (by rw [← mul_assoc, hvs, mul_assoc, hw, ht.direction_eq, mul_assoc])
      have h5 : normalVector e (fun _ => s) 0 y (star (r y) * w) = 0 := by
        simp only [normalVector]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [← inner_mul_eq_inner_star_mul, ← h3, inner_pathDeriv_eq_zero hw0, zero_smul]
      rw [h5, norm_zero, norm_mul, norm_star, ht.norm_eq_one, one_mul] at h4
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h4 hc)
    · obtain ⟨d, hd⟩ := hsT i
      exact ⟨d, fun p hp => (hUx (hT i _ ⟨p, hp, rfl⟩)).1.trans (hd p hp)⟩
  have hc (j : J) {p : ℝ × ℂ} (hp : p ∈ closure (N.chart j).region) :
      ∀ᶠ y in 𝓝 ((N.chart j).toFun p), F y = N.field y ∧ r y = 1 ∧ l y = 1 :=
    (isOpen_interior.eventually_mem (ht.subset_interior j ⟨p, hp, rfl⟩)).mono
      fun y hy => (interior_subset hy).2
  exact { hσ with
    exists_vacuum_eq := by
      obtain ⟨c, hc, h1⟩ := h.exists_vacuum_eq
      refine ⟨c, hc, (h1.filter_mono (nhdsSet_mono (sdiff_subset_sdiff_right
        (hVV'.trans interior_subset)))).mono fun y h2 t => ?_⟩
      rw [hxn]
      refine ⟨(h2 t).1, ?_⟩
      change √(l y) • (r y * N.vacuum y) = _
      rw [(h2 t).2, Real.sqrt_mul (ht.pos y).le, mul_smul_comm, smul_smul, mul_div_assoc]
    eventually_eq := fun j p hp hpV => by
      filter_upwards [h.eventually_eq j p hp fun h1 => hpV (interior_subset (hVV' h1)), hc j hp]
        with y h1 h2 t
      change F y = _ ∧ _ = _ • alphaPart _ _ (N.chart j).spinor
      rw [h2.1, h2.2.1, h2.2.2, hv1 h2.2.1, one_mul, one_mul, ht.direction_eq]
      exact h1 t
    isClosed := hV'
    subset_interior := hV'N
    isSteady_length := .const he' (ht.contMDiff_factor.mul hμ)
    exists_pos := by
      obtain ⟨c, hc, h1⟩ := h.exists_pos
      obtain ⟨c', hc', h2⟩ := isCompact_univ.exists_forall_le'
        ht.contMDiff_factor.continuous.continuousOn fun y _ => ht.pos y
      exact ⟨c' * c, mul_pos hc' hc, fun t y => mul_le_mul (h2 y trivial) (h1 t y) hc.le
        (ht.pos y).le⟩
    exists_abs_sub_le := by
      obtain ⟨M, hM⟩ := h.exists_abs_sub_le
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
        ((ht.contMDiff_factor.continuous.mul hμ.continuous).sub continuous_const).continuousOn
      obtain ⟨c, hc, h1⟩ := (isOpen_interior.union hU).isClosed_compl.isCompact.exists_forall_le'
        (f := fun y => ‖s y‖ ^ 2) (hs.continuous.norm.pow 2).continuousOn (a := 0) fun y hy => by
          have h1 := not_or.1 hy
          exact pow_pos (norm_pos_iff.2 fun h2 => h1.2 (hsU y (fun h3 => h1.1 (hVV' h3)) h2)) 2
      refine ⟨max M (B / c), fun t y hy => ?_⟩
      have h2 : y ∉ interior V' := fun h2 => hy (interior_subset h2)
      rw [hxn]
      by_cases hyU : y ∈ U
      · rw [(hUe y hyU).2.2, one_mul]
        exact (hM t y fun h3 => h2 (hVV' h3)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      · refine ((hB y trivial).trans ?_).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        have h3 := h1 y (not_or.2 ⟨h2, hyU⟩)
        rw [div_mul_eq_mul_div, le_div_iff₀ hc]
        exact mul_le_mul_of_nonneg_left h3 ((norm_nonneg _).trans (hB y trivial))
    isAdapted := fun i t => ⟨fun p hp => (congrFun ht.direction_eq _).trans
      ((h.isAdapted i t).direction_eq p hp), fun p hp =>
        (hUx (hT i _ ⟨p, hp, rfl⟩)).2.trans ((h.isAdapted i t).field_eq p hp), fun _ _ => rfl⟩
    length_eq_one := fun i t p hp => by
      change l (T i p) * μ (T i p) = 1
      rw [(hUe _ (hT i _ ⟨p, hp, rfl⟩)).2.2, one_mul, h.length_eq_one i t p hp]
    disjoint_tube := h.disjoint_tube
    disjoint_domain := fun i => (h.disjoint_domain i).mono_left (union_subset
      ((hV'N.trans interior_subset).trans (hNd.trans subset_union_right)) subset_union_right)
    exists_norm_sub_line_le := by
      obtain ⟨M, hM⟩ := h.exists_norm_sub_line_le
      refine ⟨M, fun j p hp hpN => ?_⟩
      have h1 := (N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.continuousAt
        ((N.chart j).isFlatLine.isFlatRegion.isOpen.mem_nhds ((N.chart j).closure_subset hp))
      filter_upwards [hM j p hp hpN, h1.eventually (hc j hp)] with a h2 h3 t
      change ‖v' ((N.chart j).toFun a) - _‖ ≤ _
      rw [hv1 h3.2.1]
      exact h2 t }

end SeibergWitten.VortexEnd
