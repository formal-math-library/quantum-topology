/-
Thickened Seifert surfaces of genus one.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links5.Proofs.ThickSurface.Torus
import Canon.Lemmas.FurtherTheorems.IntegralForm.Proofs.PositiveEmbedding
import Canon.Lemmas.Skein.TorusFrameCover
import Canon.Published5.ThickSurface

/-!
# Thickened Seifert surfaces of genus one

A thickened Seifert surface of genus one may be parametrised by the product of a torus with one
hole and a closed interval, or by that of the complement of a disc and a line.

## Main results

* `Links5.exists_isThickSurface_iff`: a knot has one kind of thickened surface exactly when it has
  the other.
-/

open Set Function Topology Filter Module Manifold
open Canon.CassonHeegaard (thickCoord thickDomain puncture surfaceBoundary)
open scoped Manifold ContDiff Real

noncomputable section

namespace Links5.ThickSurface

/-- The angle coordinates as the covering of the thickened torus in a frame. -/
theorem thickCoord_eq_frameCover :
    thickCoord = Skein.frameCover ((2 * π)⁻¹, 0) (0, (2 * π)⁻¹) := by
  funext v
  have h (x : ℝ) : 2 * π * (x * (2 * π)⁻¹) = x := by
    rw [mul_comm x, mul_inv_cancel_left₀ (by positivity)]
  rw [Skein.frameCover_apply, thickCoord, mul_zero, mul_zero, add_zero, zero_add, h, h]

/-- The angle coordinates preserve the orientation. -/
theorem preserves_thickCoord : (Orientation.euclidean 3).Preserves
    (Surface.torusOrientation.prod Manifold3.realLine) thickCoord :=
  thickCoord_eq_frameCover ▸ Skein.preserves_frameCover (by
    simp only [mul_zero, sub_zero]
    positivity)

/-- The angle coordinates are smooth. -/
theorem contMDiff_thickCoord :
    ContMDiff (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ thickCoord := by
  have h (i : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  exact ((contMDiff_circleExp.comp (h 0)).prodMk (contMDiff_circleExp.comp (h 1))).prodMk (h 2)

/-- Every point has angle coordinates. -/
theorem surjective_thickCoord : Surjective thickCoord := fun ⟨⟨a, b⟩, t⟩ => by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective a
  obtain ⟨y, rfl⟩ := Circle.exp_surjective b
  exact ⟨!₂[x, y, t], rfl⟩

/-- The complement of the thickened disc is open. -/
theorem isOpen_thickDomain : IsOpen thickDomain := by
  have h : IsCompact {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 ≤ 1} := by
    refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))
      |>.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun v hv => ?_
    have hv' : v.1 ^ 2 + v.2 ^ 2 ≤ 1 := hv
    exact ⟨abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith)),
      abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))⟩
  exact (h.image (by fun_prop)).isClosed.isOpen_compl.preimage continuous_fst

/-- The boundary of the surface is a circle at height `0`. -/
theorem surfaceBoundary_eq : surfaceBoundary =
    range (fun t : ℝ => (Circle.exp (2 * Real.cos t), Circle.exp (2 * Real.sin t))) ×ˢ {0} := by
  ext ⟨p, t⟩
  simp [surfaceBoundary, eq_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The thickened surfaces over the complement of a disc, in terms of orientations at points. -/
theorem isThickSurface_toOther_iff (o : Orientation (𝓡 3) M) (K : Set M)
    (e : (Circle × Circle) × ℝ → M) :
    Canon.CassonHeegaard.IsThickSurface o.toOther K e ↔ InjOn e thickDomain ∧
      (∀ p ∈ thickDomain, ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p ∧
        (Surface.torusOrientation.prod Manifold3.realLine).PreservesAt o e p) ∧
      e '' surfaceBoundary = K := by
  have key (v : EuclideanSpace ℝ (Fin 3))
      (hs : ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e (thickCoord v)) :
      (∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3,
        Canon.IsPositiveFrame (o.toOther.orient (e (thickCoord v))) fun i =>
          Canon.differential (𝓡 3) (𝓡 3) (e ∘ thickCoord) v
            (EuclideanSpace.single (Fin.cast h i) 1)) ↔
        (Surface.torusOrientation.prod Manifold3.realLine).PreservesAt o e (thickCoord v) := by
    have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
    have h1 : (∃ h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3,
        Canon.IsPositiveFrame (o.toOther.orient (e (thickCoord v))) fun i =>
          Canon.differential (𝓡 3) (𝓡 3) (e ∘ thickCoord) v
            (EuclideanSpace.single (Fin.cast h i) 1)) ↔
        (Orientation.euclidean 3).PreservesAt o (e ∘ thickCoord) v :=
      (exists_prop_of_true h3).trans (FurtherTheorems.IntegralForm.isPositiveFrame_single_iff h3
        (Canon.differential (𝓡 3) (𝓡 3) (e ∘ thickCoord) v))
    have hd := hs.mdifferentiableAt (by simp)
    have hd' := contMDiff_thickCoord.mdifferentiable (by simp) v
    exact h1.trans ⟨fun h => (preserves_thickCoord v).of_comp_right h hd hd',
      fun h => h.comp (preserves_thickCoord v) hd hd'⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun p hp => ?_, h4⟩
    obtain ⟨v, rfl⟩ := surjective_thickCoord p
    have hs := (h2 _ hp).contMDiffAt (isOpen_thickDomain.mem_nhds hp)
    exact ⟨hs, (key v hs).1 (h3 v hp)⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨h1, fun p hp => (h2 p hp).1.contMDiffWithinAt,
      fun v hv => (key v (h2 _ hv).1).2 (h2 _ hv).2, h4⟩

/-- The sum of the cosines of the angles is continuous. -/
theorem continuous_re_add_re :
    Continuous fun p : Circle × Circle => (p.1 : ℂ).re + (p.2 : ℂ).re := by
  fun_prop

/-- The boundary of the torus with one hole. -/
theorem frontier_holedTorus : frontier Published5.holedTorus =
    {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} := by
  refine (frontier_le_subset_eq continuous_re_add_re continuous_const).antisymm fun p hp => ?_
  have hp' : (p.1 : ℂ).re + (p.2 : ℂ).re = 1 := hp
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure hp'.le, ?_⟩
  obtain ⟨w, hw, rfl⟩ := exists_anglePoint_eq p
  rw [hp', mul_one] at hw
  have hc : Continuous fun s : ℝ => anglePoint levelAngle (s • w) := by
    have h (i : Fin 2) : Continuous fun s : ℝ => levelAngle ((s • w) i) :=
      continuous_const.mul (Real.continuous_arcsin.comp
        ((continuous_id.mul continuous_const).div_const _))
    exact (Circle.exp.continuous.comp (h 0)).prodMk (Circle.exp.continuous.comp (h 1))
  have ht : Tendsto (fun s : ℝ => anglePoint levelAngle (s • w)) (𝓝[<] 1)
      (𝓝 (anglePoint levelAngle w)) := by
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs h
  have h1 : ‖s • w‖ ^ 2 = 4 * s ^ 2 := by
    rw [norm_smul, mul_pow, hw, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  have h3 : ‖s • w‖ < 2 := lt_of_pow_lt_pow_left₀ 2 zero_le_two (by linarith)
  have h4 := re_add_re_anglePoint (mem_ball_zero_iff.2 (h3.trans (by norm_num : (2 : ℝ) < 5 / 2)))
  have h5 : ((anglePoint levelAngle (s • w)).1 : ℂ).re +
    ((anglePoint levelAngle (s • w)).2 : ℂ).re ≤ 1 := h
  linarith

/-- A thickened surface over the complement of a disc restricts to one over a torus with one
hole. -/
theorem exists_isThickSurface_of_other {o : Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    {e : (Circle × Circle) × ℝ → M}
    (he : Canon.CassonHeegaard.IsThickSurface o.toOther K.carrier e) :
    ∃ e', Published5.IsThickSurface o K e' := by
  obtain ⟨h1, h2, h3⟩ := (isThickSurface_toOther_iff o K.carrier e).1 he
  obtain ⟨g, hg, -, hgp, hgK⟩ := exists_diffeomorph one_lt_two
  have hmem {p : (Circle × Circle) × ℝ} (hp : p ∈ Published5.holedTorus ×ˢ Icc (-1 : ℝ) 1) :
      Prod.map g.symm id p ∈ thickDomain := fun h => by
    have h4 := hgp _ h
    rw [Prod.map_fst, g.apply_symm_apply] at h4
    exact h4.not_ge hp.1
  have hl (p : (Circle × Circle) × ℝ) :
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map g.symm id) p :=
    (g.symm.isLocalDiffeomorph p.1).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.2)
  refine ⟨e ∘ Prod.map g.symm id, fun p hp q hq h => ?_, fun p hp => ⟨?_, ?_⟩, ?_⟩
  · exact g.symm.injective.prodMap injective_id (h1 (hmem hp) (hmem hq) h)
  · exact IsLocalDiffeomorphAt.comp _ _ (hl p) ((h2 _ (hmem hp)).2.isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint (eventually_of_mem
        (isOpen_thickDomain.mem_nhds (hmem hp)) fun q hq => (h2 q hq).1))
  · refine (h2 _ (hmem hp)).2.comp (Orientation.PreservesAt.prodMap ?_
      (Orientation.preservesAt_id _ _) (g.symm.mdifferentiable (by simp) _) mdifferentiableAt_id)
      ((h2 _ (hmem hp)).1.mdifferentiableAt (by simp)) ((hl p).mdifferentiableAt (by simp))
    exact hg.of_inverse g.apply_symm_apply (g.mdifferentiable (by simp))
      (g.symm.mdifferentiable (by simp)) p.1
  · rw [← h3, frontier_holedTorus, ← hgK, image_comp, prodMap_image_prod, image_id,
      ← image_comp, surfaceBoundary_eq, show g.symm ∘ g = id from funext g.symm_apply_apply,
      image_id]

/-- A thickened surface over the torus with one hole is still one over a neighbourhood. -/
theorem exists_forall_lt [T2Space M] {o : Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    {e : (Circle × Circle) × ℝ → M} (he : Published5.IsThickSurface o K e) :
    ∃ c > 1, InjOn e ({p | (p.1 : ℂ).re + (p.2 : ℂ).re < c} ×ˢ Icc (-1) 1) ∧
      ∀ p ∈ {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re < c} ×ˢ Icc (-1 : ℝ) 1,
        ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p ∧
          (Surface.torusOrientation.prod Manifold3.realLine).PreservesAt o e p := by
  have hc : IsCompact (Published5.holedTorus ×ˢ Icc (-1 : ℝ) 1) :=
    (isClosed_le continuous_re_add_re continuous_const).isCompact.prod isCompact_Icc
  obtain ⟨U, hU, hUe⟩ := he.injOn.exists_mem_nhdsSet hc
    (fun p hp => (he.isLocalDiffeomorphAt p hp).1.contMDiffAt.continuousAt) fun p hp => by
      obtain ⟨Φ, hpΦ, hΦ⟩ := (he.isLocalDiffeomorphAt p hp).1
      exact ⟨Φ.source, Φ.open_source.mem_nhds hpΦ, Φ.injOn.congr hΦ.symm⟩
  have hV : ∀ᶠ p in 𝓝ˢ (Published5.holedTorus ×ˢ Icc (-1 : ℝ) 1),
      ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e p ∧
        (Surface.torusOrientation.prod Manifold3.realLine).PreservesAt o e p := by
    refine eventually_nhdsSet_iff_forall.2 fun p hp => Eventually.and ?_
      ((he.isLocalDiffeomorphAt p hp).2.eventually
        ((he.isLocalDiffeomorphAt p hp).1.contMDiffAt.of_le (by simp)))
    obtain ⟨Φ, hpΦ, hΦ⟩ := (he.isLocalDiffeomorphAt p hp).1
    filter_upwards [Φ.open_source.mem_nhds hpΦ] with q hq
    exact (Φ.contMDiffOn_toFun.congr hΦ).contMDiffAt (Φ.open_source.mem_nhds hq)
  obtain ⟨N, hN, hPN, hNU⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hU hV)
  have hZ : IsCompact ((univ : Set (Circle × Circle)) ×ˢ Icc (-1 : ℝ) 1 \ N) :=
    (isCompact_univ.prod isCompact_Icc).diff hN
  obtain ⟨c, hc1, hcN⟩ : ∃ c > 1,
      {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re < c} ×ˢ Icc (-1 : ℝ) 1 ⊆ N := by
    rcases ((univ : Set (Circle × Circle)) ×ˢ Icc (-1 : ℝ) 1 \ N).eq_empty_or_nonempty with h | h
    · exact ⟨2, one_lt_two, fun p hp => sdiff_eq_empty.1 h ⟨mem_univ _, hp.2⟩⟩
    · obtain ⟨z, hz, hmin⟩ := hZ.exists_isMinOn h
        (continuous_re_add_re.comp continuous_fst).continuousOn
      refine ⟨_, not_le.1 fun h1 => hz.2 (hPN ⟨h1, hz.1.2⟩), fun p hp => ?_⟩
      by_contra hpN
      have h1 : (z.1.1 : ℂ).re + (z.1.2 : ℂ).re ≤ (p.1.1 : ℂ).re + (p.1.2 : ℂ).re :=
        hmin ⟨⟨mem_univ _, hp.2⟩, hpN⟩
      exact h1.not_gt hp.1
  exact ⟨c, hc1, hUe.mono fun p hp => (hNU (hcN hp)).1, fun p hp => (hNU (hcN hp)).2⟩

/-- A thickened surface over a torus with one hole gives one over the complement of a disc. -/
theorem exists_other_of_isThickSurface [T2Space M] {o : Orientation (𝓡 3) M}
    {K : Knot.Link (𝓡 3) M 1} {e : (Circle × Circle) × ℝ → M}
    (he : Published5.IsThickSurface o K e) :
    ∃ e', Canon.CassonHeegaard.IsThickSurface o.toOther K.carrier e' := by
  obtain ⟨c, hc, h1, h2⟩ := exists_forall_lt he
  obtain ⟨g, hg, hgp, -, hgK⟩ := exists_diffeomorph hc
  let σ : ℝ → ℝ := fun t => 2 / π * Real.arctan t
  have hπ : 0 < 2 / π := by positivity
  have hσ (t : ℝ) : σ t ∈ Icc (-1) 1 := by
    have h3 : 2 / π * (π / 2) = 1 := by field_simp
    constructor
    · nlinarith [Real.neg_pi_div_two_lt_arctan t]
    · nlinarith [Real.arctan_lt_pi_div_two t]
  have hσi : Injective σ := fun s t h => Real.arctan_injective (mul_left_cancel₀ hπ.ne' h)
  have hσd (t : ℝ) : HasDerivAt σ (2 / π * (1 / (1 + t ^ 2))) t :=
    (Real.hasDerivAt_arctan t).const_mul _
  have hmem {p : (Circle × Circle) × ℝ} (hp : p ∈ thickDomain) : Prod.map g σ p ∈
      {p : Circle × Circle | (p.1 : ℂ).re + (p.2 : ℂ).re < c} ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨hgp _ hp, hσ _⟩
  have hs : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map g σ) := g.contMDiff.prodMap (contDiff_const.mul Real.contDiff_arctan).contMDiff
  refine ⟨e ∘ Prod.map g σ, (isThickSurface_toOther_iff o K.carrier _).2
    ⟨fun p hp q hq h => g.injective.prodMap hσi (h1 (hmem hp) (hmem hq) h), fun p hp =>
      ⟨(h2 _ (hmem hp)).1.comp p (hs p), (h2 _ (hmem hp)).2.comp ((hg _).prodMap
        (Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hσd _) (by positivity) _)
        (g.mdifferentiable (by simp) _) (hσd _).differentiableAt.mdifferentiableAt)
        ((h2 _ (hmem hp)).1.mdifferentiableAt (by simp)) (hs.mdifferentiable (by simp) p)⟩, ?_⟩⟩
  rw [← he.image_frontier, image_comp, surfaceBoundary_eq, prodMap_image_prod, hgK,
    frontier_holedTorus, image_singleton, show σ 0 = 0 by simp [σ]]

end Links5.ThickSurface

namespace Links5

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Thickened Seifert surfaces of genus one.**  A knot in an oriented 3-manifold bounds a
thickened torus with one hole exactly when it bounds a thickened complement of a disc. -/
theorem exists_isThickSurface_iff (o : Orientation (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) :
    (∃ e, Published5.IsThickSurface o K e) ↔
      ∃ e, Canon.CassonHeegaard.IsThickSurface o.toOther K.carrier e :=
  ⟨fun ⟨_, he⟩ => ThickSurface.exists_other_of_isThickSurface he,
    fun ⟨_, he⟩ => ThickSurface.exists_isThickSurface_of_other he⟩

end Links5
