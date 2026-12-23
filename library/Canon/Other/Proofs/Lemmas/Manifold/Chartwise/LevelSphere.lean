import Canon.Other.Proofs.Lemmas.Knot.Alexander.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SmoothBall
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Level spheres

A level sphere is a topological sphere in a smooth 3-manifold that is the zero set, on an open
set, of a smooth function whose differential vanishes at none of those zeros. By Alexander's
theorem a level sphere inside a chart onto the whole space is the unit sphere of such a chart
with the same domain; one inside the ball of a chart bounds a ball inside that ball.

## Main definitions

* `Canon.IsLevelSphere`

## Main results

* `Canon.IsLevelSphere.exists_chart`, `Canon.IsLevelSphere.boundsSmoothBallIn_of_subset`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A topological sphere that is the regular zero set of a smooth function on an open set. -/
structure IsLevelSphere (Z : Set N) : Prop where
  /-- It is a sphere. -/
  nonempty_homeomorph : Nonempty (Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- It is a regular level. -/
  exists_levelFunction : ∃ (U : Set N) (f : N → ℝ), IsOpen U ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
    (∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) ∧ Z = {x | x ∈ U ∧ f x = 0}

variable {Z : Set N}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A sphere is compact and connected. -/
theorem isCompact_and_isConnected_of_homeomorph (h : Nonempty (Z ≃ₜ sphere (0 : E3) 1)) :
    IsCompact Z ∧ IsConnected Z := by
  obtain ⟨e⟩ := h
  have hs : IsConnected (sphere (0 : E3) 1) := isConnected_sphere (by
    rw [← Module.finrank_eq_rank ℝ E3, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
  have := isConnected_iff_connectedSpace.1 hs
  have := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E3) 1)
  have hZ : Z = range fun x => (e.symm x : N) := by
    rw [range_comp' Subtype.val, e.symm.surjective.range_eq, image_univ, Subtype.range_coe]
  rw [hZ]
  exact ⟨isCompact_range (by fun_prop), isConnected_range (by fun_prop)⟩

/-- A level sphere is compact. -/
theorem IsLevelSphere.isCompact (h : IsLevelSphere Z) : IsCompact Z :=
  (isCompact_and_isConnected_of_homeomorph h.nonempty_homeomorph).1

/-- A level sphere is connected. -/
theorem IsLevelSphere.isConnected (h : IsLevelSphere Z) : IsConnected Z :=
  (isCompact_and_isConnected_of_homeomorph h.nonempty_homeomorph).2

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Composed with a partial diffeomorphism, a function stays regular. -/
theorem mfderiv_comp_ne_zero {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N] {e : OpenPartialHomeomorph P N}
    (he : ContMDiffOn I J ∞ e e.source) (he' : ContMDiffOn J I ∞ e.symm e.target)
    {f : N → ℝ} {g : P → ℝ} {p : P} (hp : p ∈ e.source)
    (hg : g =ᶠ[𝓝 p] f ∘ e) (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f (e p))
    (h : mfderiv J 𝓘(ℝ, ℝ) f (e p) ≠ 0) : mfderiv I 𝓘(ℝ, ℝ) g p ≠ 0 := by
  intro h0
  rw [hg.mfderiv_eq] at h0
  have hes := ((he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hp))).mdifferentiableAt
    (by simp))
  have hge : MDifferentiableAt I 𝓘(ℝ, ℝ) (f ∘ e) (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact hf.comp p ((he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp))
  have hev : f =ᶠ[𝓝 (e p)] (f ∘ e) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hp)] with y hy
    simp [e.right_inv hy]
  refine h ?_
  rw [hev.mfderiv_eq, mfderiv_comp (e p) hge hes, e.left_inv hp, h0]
  exact ContinuousLinearMap.zero_comp _

/-- A diffeomorphism carries level spheres to level spheres. -/
theorem IsLevelSphere.image (h : IsLevelSphere Z) (Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) :
    IsLevelSphere (Ψ '' Z) := by
  obtain ⟨⟨e⟩, U, f, hU, hf, hr, rfl⟩ := h
  refine ⟨⟨(Ψ.toHomeomorph.image _).symm.trans e⟩, Ψ '' U, f ∘ Ψ.symm,
    Ψ.toHomeomorph.isOpenMap _ hU, hf.comp Ψ.symm.contMDiff.contMDiffOn ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  · rintro _ ⟨x, hx, rfl⟩ h0
    have h0' : f x = 0 := by simpa using h0
    exact mfderiv_comp_ne_zero (e := Ψ.symm.toHomeomorph.toOpenPartialHomeomorph)
      Ψ.symm.contMDiff.contMDiffOn Ψ.contMDiff.contMDiffOn (mem_univ _) EventuallyEq.rfl
      (by simpa using (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (by change mfderiv _ _ f (Ψ.symm (Ψ x)) ≠ 0; rw [Ψ.symm_apply_apply]; exact hr x hx h0')
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem Ψ hx.1, by simpa using hx.2⟩
    · rintro ⟨⟨x, hx, rfl⟩, h0⟩
      exact mem_image_of_mem Ψ ⟨hx, by simpa using h0⟩

/-- A level sphere inside a chart onto the whole space is the unit sphere of a chart with the
same domain. -/
theorem IsLevelSphere.exists_chart (h : IsLevelSphere Z) {φ : OpenPartialHomeomorph N E3}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source) (hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target)
    (ht : φ.target = univ) (hZ : Z ⊆ φ.source) :
    ∃ Φ : OpenPartialHomeomorph N E3, ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target ∧ Φ.target = univ ∧ Φ.source = φ.source ∧
      Z = Φ.symm '' sphere 0 1 := by
  obtain ⟨⟨e⟩, U, f, hU, hf, hr, rfl⟩ := h
  have hc := isCompact_and_isConnected_of_homeomorph ⟨e⟩
  set Z := {x | x ∈ U ∧ f x = 0}
  let L : E3 ≃L[ℝ] ℂ × ℝ := Knot.cylCoord
  let ψ : OpenPartialHomeomorph (ℂ × ℝ) N := (φ.transHomeomorph L.toHomeomorph).symm
  have hψs : ψ.source = univ := by ext p; simp [ψ, ht]
  have hψ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ψ ψ.source :=
    (hφ'.comp L.symm.contDiff.contMDiff.contMDiffOn fun p _ => ht ▸ mem_univ _).congr
      fun p _ => rfl
  have hψ' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ ψ.symm ψ.target :=
    ((L.contDiff.contMDiff.comp_contMDiffOn hφ).mono fun p hp => by simpa [ψ] using hp).congr
      fun p _ => rfl
  have hψsrc : ∀ p, p ∈ ψ.source := fun p => hψs ▸ mem_univ p
  set S : Set (ℂ × ℝ) := ψ ⁻¹' Z
  have hψS : ψ '' S = Z := by
    refine (image_preimage_subset _ _).antisymm fun x hx => ?_
    have hxt : x ∈ ψ.target := by simpa [ψ] using hZ hx
    exact ⟨ψ.symm x, by rwa [mem_preimage, ψ.right_inv hxt], ψ.right_inv hxt⟩
  have hψc : Continuous ψ := continuousOn_univ.1 (hψs ▸ ψ.continuousOn)
  have hS : S = ψ.symm '' Z := by
    rw [← hψS, ← image_comp]
    exact ((image_congr fun p _ => ψ.left_inv (hψsrc p)).trans (image_id _)).symm
  have hSc : ContinuousOn ψ.symm Z := ψ.continuousOn_symm.mono fun x hx => by
    simpa [ψ] using hZ hx
  have hfd : ContDiffOn ℝ ∞ (f ∘ ψ) (ψ ⁻¹' U) := contMDiffOn_iff_contDiffOn.1
    (hf.comp (hψ.mono fun p _ => hψsrc p) fun p hp => hp)
  let u : Alexander.DefiningFunction S :=
    { toFun := f ∘ ψ
      dom := ψ ⁻¹' U
      isOpen_dom := hU.preimage hψc
      subset_dom := fun p hp => hp.1
      contDiffOn := hfd
      mem_iff := fun p hp => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
      fderiv_ne_zero := fun p hp h0 => by
        have := mfderiv_comp_ne_zero hψ hψ' (hψsrc p) (EventuallyEq.refl (𝓝 p) (f ∘ ψ))
          ((hf.contMDiffAt (hU.mem_nhds hp.1)).mdifferentiableAt (by simp)) (hr _ hp.1 hp.2)
        rw [mfderiv_eq_fderiv] at this
        exact this h0 }
  classical
  let g : ℂ × ℝ → ℂ × ℝ := fun q => if hq : L.symm q ∈ sphere (0 : E3) 1 then
    ψ.symm (e.symm ⟨L.symm q, hq⟩) else 0
  have hmem : ∀ q ∈ Alexander.roundSphere, L.symm q ∈ sphere (0 : E3) 1 := fun q hq => by
    rw [← Knot.image_cylCoord_sphere] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    rwa [L.symm_apply_apply]
  have hgc : ContinuousOn g Alexander.roundSphere := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hSc.comp_continuous (f := fun q : Alexander.roundSphere =>
      ((e.symm ⟨L.symm q, hmem q q.2⟩ : Z) : N))
      (continuous_subtype_val.comp (e.symm.continuous.comp
        ((L.symm.continuous.comp continuous_subtype_val).subtype_mk _)))
      fun q => Subtype.coe_prop _).congr fun q => ?_
    simp only [g, domRestrict]
    rw [dif_pos (hmem q q.2)]
    rfl
  have hgi : InjOn g Alexander.roundSphere := fun a ha b hb hab => by
    simp only [g, hmem a ha, hmem b hb, dite_true] at hab
    have h1 := Subtype.ext (ψ.symm.injOn (by simpa [ψ] using hZ (Subtype.coe_prop _))
      (by simpa [ψ] using hZ (Subtype.coe_prop _)) hab)
    exact L.symm.injective (Subtype.ext_iff.1 (e.symm.injective h1))
  have hgS : g '' Alexander.roundSphere = S := by
    rw [hS]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      simp only [g, hmem q hq, dite_true]
      exact mem_image_of_mem _ (Subtype.coe_prop _)
    · rintro ⟨x, hx, rfl⟩
      refine ⟨L (e ⟨x, hx⟩), ?_, ?_⟩
      · rw [← Knot.image_cylCoord_sphere]
        exact mem_image_of_mem _ (e ⟨x, hx⟩).2
      · simp [g]
  obtain ⟨F, hF⟩ := Alexander.isRoundable_of_separatedByCircles u
    (hS ▸ hc.1.image_of_continuousOn hSc) (hS ▸ hc.2.image _ hSc)
    (hgS ▸ Alexander.separatedByCircles_image hgc hgi)
  let D : E3 ≃ₘ[ℝ] E3 := ((L.toDiffeomorph).trans F).trans L.symm.toDiffeomorph
  refine ⟨φ.transHomeomorph D.symm.toHomeomorph, ?_, ?_, ?_, rfl, ?_⟩
  · exact (D.symm.contMDiff.comp_contMDiffOn hφ).congr fun x _ => rfl
  · exact (hφ'.comp D.contMDiff.contMDiffOn fun x _ => ht ▸ mem_univ _).congr fun x _ => rfl
  · ext x; simp [ht]
  · rw [← hψS, ← hF, ← Knot.image_cylCoord_sphere, ← image_comp, ← image_comp]
    exact image_congr fun x _ => rfl

variable [T2Space N]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A connected set off the sphere of a chart is in its open ball or off its closed ball. -/
theorem subset_ball_or_compl_closedBall {Φ : OpenPartialHomeomorph N E3} (ht : Φ.target = univ)
    {Y : Set N} (hY : IsPreconnected Y) (hd : Disjoint Y (Φ.symm '' sphere 0 1)) :
    Y ⊆ Φ.symm '' ball 0 1 ∨ Y ⊆ (Φ.symm '' closedBall 0 1)ᶜ := by
  refine hY.subset_or_subset (Φ.symm.isOpen_image_of_subset_source isOpen_ball
    (by simp [ht])) ((isCompact_closedBall (0 : E3) 1).image_of_continuousOn
      (Φ.continuousOn_symm.mono (by simp [ht]))).isClosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) fun y hy => ?_
  by_cases hy' : y ∈ Φ.symm '' closedBall 0 1
  · obtain ⟨p, hp, rfl⟩ := hy'
    rw [← ball_union_sphere] at hp
    rcases hp with hp | hp
    · exact Or.inl (mem_image_of_mem _ hp)
    · exact absurd (mem_image_of_mem _ hp) (disjoint_left.1 hd hy)
  · exact Or.inr hy'

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A connected set off the sphere of a chart which leaves the chart is off its closed ball. -/
theorem disjoint_closedBall_of_notMem {Φ : OpenPartialHomeomorph N E3} (ht : Φ.target = univ)
    {Y : Set N} (hY : IsPreconnected Y) (hd : Disjoint Y (Φ.symm '' sphere 0 1)) {x : N}
    (hx : x ∈ Y) (hxs : x ∉ Φ.source) : Disjoint (Φ.symm '' closedBall 0 1) Y := by
  rcases subset_ball_or_compl_closedBall ht hY hd with h | h
  · obtain ⟨p, -, rfl⟩ := h hx
    exact absurd (Φ.map_target (ht ▸ mem_univ p)) hxs
  · exact disjoint_left.2 fun y hy hy' => h hy' hy

/-- A level sphere inside the closed ball of a chart bounds a smooth ball in it. -/
theorem IsLevelSphere.boundsSmoothBallIn_of_subset (h : IsLevelSphere Z)
    {Φ₀ : OpenPartialHomeomorph N E3} (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ₀ Φ₀.source)
    (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ₀.symm Φ₀.target) (ht : Φ₀.target = univ)
    (hZ : Z ⊆ Φ₀.symm '' closedBall 0 1) :
    BoundsSmoothBallIn (Φ₀.symm '' closedBall 0 1) Z := by
  obtain ⟨Φ, h1, h2, h3, h4, rfl⟩ := h.exists_chart hΦ hΦ' ht (hZ.trans (by
    rintro _ ⟨p, -, rfl⟩; exact Φ₀.map_target (ht ▸ mem_univ p)))
  refine ⟨Φ, h1, h2, h3, rfl, fun y hy => ?_⟩
  by_contra hy'
  -- the outside of the big ball avoids the small one
  set Y : Set N := Φ₀.symm '' {p | 1 < ‖p‖}
  have hY : IsPreconnected Y :=
    (Alexander.isConnected_roundExterior.1.isPreconnected.image Knot.cylCoord.symm
      Knot.cylCoord.symm.continuous.continuousOn).image Φ₀.symm
      (Φ₀.continuousOn_symm.mono (by simp [ht])) |> fun h => by
        convert h using 1
        rw [← image_comp]
        ext z
        constructor
        · rintro ⟨p, hp, rfl⟩
          refine ⟨Knot.cylCoord p, ?_, by simp⟩
          change 1 < Alexander.sqNorm _
          rw [Knot.sqNorm_cylCoord, one_lt_sq_iff₀ (norm_nonneg _)]
          exact hp
        · rintro ⟨q, hq, rfl⟩
          refine ⟨Knot.cylCoord.symm q, ?_, rfl⟩
          have hq' : 1 < Alexander.sqNorm q := hq
          rw [← Knot.cylCoord.apply_symm_apply q, Knot.sqNorm_cylCoord,
            one_lt_sq_iff₀ (norm_nonneg _)] at hq'
          exact hq'
  have hd : Disjoint Y (Φ.symm '' sphere 0 1) := disjoint_left.2 fun z hz hz' => by
    obtain ⟨p, hp, rfl⟩ := hz
    obtain ⟨q, hq, hqp⟩ := hZ hz'
    rw [Φ₀.symm.injOn (by simp [ht]) (by simp [ht]) hqp] at hq
    exact not_lt.2 (mem_closedBall_zero_iff.1 hq) hp
  obtain ⟨p, hp, rfl⟩ := hy
  have hps : Φ.symm p ∈ Φ₀.source := h4 ▸ Φ.map_target (h3 ▸ mem_univ p)
  have hpY : Φ.symm p ∈ Y := ⟨Φ₀ (Φ.symm p), not_le.1 fun hle => hy'
    ⟨Φ₀ (Φ.symm p), mem_closedBall_zero_iff.2 hle, Φ₀.left_inv hps⟩, Φ₀.left_inv hps⟩
  rcases subset_ball_or_compl_closedBall h3 hY hd with hin | hout
  · -- a bounded outside
    have hK : IsCompact (Φ₀ '' (Φ.symm '' closedBall 0 1)) :=
      ((isCompact_closedBall (0 : E3) 1).image_of_continuousOn
        (Φ.continuousOn_symm.mono (by simp [h3]))).image_of_continuousOn (Φ₀.continuousOn.mono (by
          rintro _ ⟨q, -, rfl⟩; exact h4 ▸ Φ.map_target (h3 ▸ mem_univ q)))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨v, hv⟩ := exists_ne (0 : E3)
    set q : E3 := ((max R 1 + 1) / ‖v‖) • v
    have hq : ‖q‖ = max R 1 + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith [le_max_right R 1])
        (norm_nonneg v)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
    have hmem : q ∈ Φ₀ '' (Φ.symm '' closedBall 0 1) :=
      ⟨Φ₀.symm q, image_mono ball_subset_closedBall (hin ⟨q, by
        change 1 < ‖q‖; rw [hq]; linarith [le_max_right R 1], rfl⟩),
        Φ₀.right_inv (ht ▸ mem_univ q)⟩
    have := mem_closedBall_zero_iff.1 (hR hmem)
    linarith [le_max_left R 1]
  · exact hout hpY (mem_image_of_mem _ hp)

omit [T2Space N] in
/-- A bounded ball is pulled back by a diffeomorphism fixed outside the region. -/
theorem BoundsSmoothBallIn.of_image {O : Set N} (Ψ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΨ : ∀ y ∉ O, Ψ y = y)
    (h : BoundsSmoothBallIn O (Ψ '' Z)) : BoundsSmoothBallIn O Z := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Ψ.toHomeomorph.toOpenPartialHomeomorph.trans Φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h1.comp Ψ.contMDiff.contMDiffOn fun x hx => hx.2).congr fun x _ => rfl
  · exact (Ψ.symm.contMDiff.comp_contMDiffOn (h2.mono fun y hy => hy.1)).congr fun x _ => rfl
  · ext x; simp [h3]
  · change Z = (Ψ.symm ∘ Φ.symm) '' sphere 0 1
    rw [image_comp, ← h4]
    simp [← image_comp]
  · change (Ψ.symm ∘ Φ.symm) '' closedBall 0 1 ⊆ O
    rw [image_comp]
    rintro _ ⟨y, hy, rfl⟩
    by_contra hn
    have e := hΨ _ hn
    rw [Ψ.apply_symm_apply] at e
    exact hn (e ▸ h5 hy)

end Canon

end
