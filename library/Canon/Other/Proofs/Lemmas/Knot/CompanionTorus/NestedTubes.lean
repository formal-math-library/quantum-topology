import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.PatternProduct
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.Extension

/-!
# Nested tubes of one knot

A tube inside another is read in the outer solid torus. A motion supported in the open solid
torus makes it smooth. If the boundary torus carries the fundamental group of the complement of
the inner core, as it does when the cores are equal, the region between the two is a product.

## Main results

* `Canon.exists_product_of_nested_tubes`: the region between the two tubes is a product.
* `Canon.exists_product_of_bijective_nested`: the same under the hypothesis on fundamental groups.
* `Canon.exists_tamed_nested_tube`: the inner tube, read and tamed.
* `Canon.bijective_map_boundary_compl_core`: the boundary and the complement of the core.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval

namespace Canon

open SphereThree Smoothing SolidTorus
open Manifold.CollaredDisc (direction coe_direction contMDiffOn_direction)

/-- A reparametrisation of `Circle × ℂ` into a tube of radius `ρ > 1` which keeps the unit solid
torus and its boundary. -/
theorem exists_reparametrisation_unitTube {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ q : Circle × ℂ → Circle × ℂ, IsOpenEmbedding q ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ q ∧
      (∀ p, ‖(q p).2‖ < ρ) ∧ (∀ z, q (z, 0) = (z, 0)) ∧
      q '' (univ ×ˢ ball 0 1) = univ ×ˢ ball 0 1 ∧
      q '' (univ ×ˢ sphere 0 1) = univ ×ˢ sphere 0 1 := by
  set c : ℝ := (√(ρ ^ 2 - 1))⁻¹ with hc
  have hsq : 0 < ρ ^ 2 - 1 := by nlinarith
  have hc0 : 0 < c := by positivity
  let m : Circle × ℂ → Circle × ℂ := fun p => (p.1, c • p.2)
  let e : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc0.ne') : ℂ ≃L[ℝ] ℂ).toDiffeomorph
  have hm : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ m := fun p =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1)
      (e.isLocalDiffeomorph p.2)
  have hmo : IsOpenEmbedding m := IsOpenEmbedding.id.prodMap e.toHomeomorph.isOpenEmbedding
  refine ⟨squeezeTube ρ ∘ m, (isOpenEmbedding_squeezeTube ρ).comp hmo,
    fun p => (hm p).comp (K := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := Circle × ℂ) (isLocalDiffeomorph_squeezeTube
      (one_pos.trans hρ) _), fun p => norm_squeezeTube_lt (one_pos.trans hρ) _,
    fun z => by simp [m], ?_⟩
  have hformula : ∀ p : Circle × ℂ, squeezeTube ρ (m p) =
      (p.1, (ρ * c / √(1 + c ^ 2 * ‖p.2‖ ^ 2)) • p.2) := fun p => by
    refine Prod.ext rfl ?_
    show OpenPartialHomeomorph.univBall (0 : ℂ) ρ (c • p.2) = _
    rw [OpenPartialHomeomorph.univBall, dif_pos (one_pos.trans hρ)]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply, mul_pow,
      abs_of_pos hc0, div_eq_mul_inv]
    ring
  have hc2 : c ^ 2 * (ρ ^ 2 - 1) = 1 := by
    rw [hc, inv_pow, Real.sq_sqrt hsq.le, inv_mul_cancel₀ hsq.ne']
  have hsign : ∀ p : Circle × ℂ, ‖(squeezeTube ρ (m p)).2‖ ^ 2 - 1 =
      (‖p.2‖ ^ 2 - 1) / (1 + c ^ 2 * ‖p.2‖ ^ 2) := fun p => by
    rw [hformula, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    linear_combination ‖p.2‖ ^ 2 * hc2
  have hsurj : ∀ p : Circle × ℂ, ‖p.2‖ ≤ 1 → ∃ p', squeezeTube ρ (m p') = p := fun p hp => by
    have h : p.2 ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) ρ).target := by
      rw [OpenPartialHomeomorph.univBall_target _ (one_pos.trans hρ)]
      exact mem_ball_zero_iff.2 (hp.trans_lt hρ)
    refine ⟨(p.1, e.symm ((OpenPartialHomeomorph.univBall (0 : ℂ) ρ).symm p.2)),
      Prod.ext rfl ?_⟩
    show OpenPartialHomeomorph.univBall (0 : ℂ) ρ (e (e.symm _)) = _
    rw [e.apply_symm_apply]
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) ρ).right_inv h
  have hlt : ∀ p, ‖(squeezeTube ρ (m p)).2‖ < 1 ↔ ‖p.2‖ < 1 := fun p => by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sub_neg, hsign, div_lt_iff₀ (by positivity), zero_mul,
      sub_neg, sq_lt_one_iff₀ (norm_nonneg _)]
  have heq : ∀ p, ‖(squeezeTube ρ (m p)).2‖ = 1 ↔ ‖p.2‖ = 1 := fun p => by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← sub_eq_zero, hsign,
      div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  constructor <;> ext p <;> constructor
  · rintro ⟨p', hp', rfl⟩
    exact ⟨mem_univ _, mem_ball_zero_iff.2 ((hlt p').2 (mem_ball_zero_iff.1 hp'.2))⟩
  · rintro ⟨-, hp⟩
    rw [mem_ball_zero_iff] at hp
    obtain ⟨p', rfl⟩ := hsurj p hp.le
    exact ⟨p', ⟨mem_univ _, mem_ball_zero_iff.2 ((hlt p').1 hp)⟩, rfl⟩
  · rintro ⟨p', hp', rfl⟩
    exact ⟨mem_univ _, mem_sphere_zero_iff_norm.2 ((heq p').2 (mem_sphere_zero_iff_norm.1 hp'.2))⟩
  · rintro ⟨-, hp⟩
    rw [mem_sphere_zero_iff_norm] at hp
    obtain ⟨p', rfl⟩ := hsurj p hp.le
    exact ⟨p', ⟨mem_univ _, mem_sphere_zero_iff_norm.2 ((heq p').1 hp)⟩, rfl⟩

/-- A tube inside the tube `g`, read by `g` in the solid torus, becomes smooth after a motion `Ψ`
that is the identity outside the open solid torus. -/
theorem exists_tamed_nested_tube (hH : ∀ k ≤ 3, HandleStraightens k)
    {g f : Circle × ℂ → SphereThree} (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1)) :
    ∃ (Ψ : Circle × ℂ ≃ₜ Circle × ℂ) (w : Circle × ℂ → Circle × ℂ),
      (∀ p, 1 ≤ ‖p.2‖ → Ψ p = p) ∧ IsOpenEmbedding w ∧
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ w ∧
      (∀ p, Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) w p)) ∧
      (∀ p, ‖(w p).2‖ < 1) ∧
      w '' (univ ×ˢ {0}) = Ψ '' (g ⁻¹' (f '' (univ ×ˢ {0}))) ∧
      g '' (Ψ.symm '' (w '' (univ ×ˢ ball 0 1))) = f '' (univ ×ˢ ball 0 1) ∧
      g '' (Ψ.symm '' (w '' (univ ×ˢ sphere 0 1))) = f '' (univ ×ˢ sphere 0 1) := by
  -- a thicker inner tube still inside
  obtain ⟨ρ, hρ, hρsub⟩ : ∃ ρ > 1, univ ×ˢ ball (0 : ℂ) ρ ⊆ f ⁻¹' (g '' (univ ×ˢ ball 0 1)) := by
    have hopen : IsOpen (f ⁻¹' (g '' (univ ×ˢ ball (0 : ℂ) 1))) :=
      (hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage hf.continuous
    obtain ⟨U, V, -, hV, hU, hVc, hUV⟩ := generalized_tube_lemma isCompact_univ
      (isCompact_closedBall (0 : ℂ) 1) hopen (image_subset_iff.1 hsub)
    obtain ⟨δ, hδ, hδV⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hV hVc
    refine ⟨δ + 1, by linarith, fun p hp => hUV ⟨hU hp.1, hδV ?_⟩⟩
    rw [thickening_closedBall hδ zero_le_one, mem_ball_zero_iff]
    exact mem_ball_zero_iff.1 hp.2
  obtain ⟨q, hq, -, hqn, hq0, hqb, hqs⟩ := exists_reparametrisation_unitTube hρ
  let u : Circle × ℂ → Circle × ℂ := fun p => invFun g (f (q p))
  have hgu : ∀ p, g (u p) = f (q p) ∧ ‖(u p).2‖ < 1 := fun p => by
    obtain ⟨x, hx, hxe⟩ := hρsub (show q p ∈ univ ×ˢ ball (0 : ℂ) ρ from
      ⟨mem_univ _, mem_ball_zero_iff.2 (hqn p)⟩)
    have : u p = x := by
      show invFun g (f (q p)) = x
      rw [← hxe, leftInverse_invFun hg.injective]
    rw [this]
    exact ⟨hxe, mem_ball_zero_iff.1 hx.2⟩
  have hu : IsOpenEmbedding u := (IsOpenEmbedding.of_comp_iff u hg).1
    ((show g ∘ u = f ∘ q from funext fun p => (hgu p).1) ▸ hf.comp hq)
  -- taming in the sphere
  let T : Circle × ℂ → SphereThree := toSphereThree ∘ UnknotTube.tube
  have hT : IsOpenEmbedding T :=
    isOpenEmbedding_toSphereThree.comp UnknotTube.isOpenEmbedding_tube
  have hTd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T := fun p =>
    (UnknotTube.isLocalDiffeomorph_tube p).comp (K := 𝓡 3) (P := SphereThree)
      (CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)
  obtain ⟨Φ, -, ⟨L, -, hLsub, hL⟩, hΦ⟩ := exists_areIsotopic_isLocalDiffeomorphAt hH
    UnknotTube.isOpenEmbedding_tube UnknotTube.isLocalDiffeomorph_tube (hT.comp hu)
    (fun x => toSphereThree_ne_northPole _)
    ((isCompact_univ (X := Circle)).prod (isCompact_closedBall (0 : ℂ) 2))
  have hLs : ∀ y ∈ range (T ∘ u), Φ y ∈ range (T ∘ u) ∧ Φ.symm y ∈ range (T ∘ u) := fun y hy => by
    refine ⟨?_, ?_⟩ <;> by_contra h
    · exact h ((Φ.injective (hL _ fun h' => h (hLsub h'))).symm ▸ hy)
    · exact h ((show Φ.symm y = y from
        (hL _ fun h' => h (hLsub h')).symm.trans (Φ.apply_symm_apply y)).symm ▸ hy)
  have hTmem : ∀ y, y ∈ range T ↔ Φ y ∈ range T := fun y => by
    by_cases hy : y ∈ range (T ∘ u)
    · exact iff_of_true (range_comp_subset_range _ _ hy) (range_comp_subset_range _ _ (hLs y hy).1)
    · rw [hL y fun h => hy (hLsub h)]
  let Ψ : Circle × ℂ ≃ₜ Circle × ℂ :=
    (hT.isEmbedding.toHomeomorph.trans (Φ.subtype hTmem)).trans hT.isEmbedding.toHomeomorph.symm
  have hΨ : ∀ p, T (Ψ p) = Φ (T p) := fun p =>
    congrArg Subtype.val (hT.isEmbedding.toHomeomorph.apply_symm_apply _)
  have hΨid : ∀ p, 1 ≤ ‖p.2‖ → Ψ p = p := fun p hp => hT.injective (by
    rw [hΨ]
    refine hL _ fun h => ?_
    obtain ⟨x, hx⟩ := hLsub h
    rw [← hT.injective hx] at hp
    exact absurd (hgu x).2 hp.not_gt)
  obtain ⟨q₂, hq₂, hq₂d, hq₂n, hq₂0, hq₂b, hq₂s⟩ := exists_reparametrisation_unitTube one_lt_two
  have hwd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (Ψ ∘ u ∘ q₂) :=
      fun p => by
    refine (hq₂d p).comp (K := (𝓡 1).prod 𝓘(ℝ, ℂ)) (P := Circle × ℂ) (g := Ψ ∘ u) ?_
    refine (hTd _).of_comp (Ψ.continuous.comp hu.continuous).continuousAt ?_
    exact (hΦ (q₂ p) ⟨mem_univ _, mem_closedBall_zero_iff.2 (hq₂n p).le⟩).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => hΨ (u x))
  have hpull : ∀ s : Set (Circle × ℂ), q₂ '' s = s → q '' s = s →
      g '' (Ψ.symm '' ((Ψ ∘ u ∘ q₂) '' s)) = f '' s := fun s h₂ h₁ => by
    rw [image_comp Ψ, image_comp u, h₂, ← image_comp Ψ.symm, Ψ.symm_comp_self, image_id,
      ← image_comp,
      show g ∘ u = f ∘ q from funext fun x => (hgu x).1, image_comp, h₁]
  refine ⟨Ψ, Ψ ∘ u ∘ q₂, hΨid, Ψ.isOpenEmbedding.comp (hu.comp hq₂), hwd.contMDiff,
    fun p => ((hwd p).mfderivToContinuousLinearEquiv (by simp)).injective, fun p => ?_, ?_,
    hpull _ hq₂b hqb, hpull _ hq₂s hqs⟩
  · by_contra! h
    have := hΨid _ h
    have e := Ψ.injective this
    simp only [comp_apply] at h e
    rw [e] at h
    exact h.not_gt (hgu (q₂ p)).2
  · rw [image_comp Ψ, image_comp u]
    congr 1
    have hzero : (univ : Set Circle) ×ˢ ({0} : Set ℂ) = range fun z => (z, 0) := by
      ext ⟨z, v⟩
      simp [eq_comm]
    have h₁ : q '' (univ ×ˢ {0}) = univ ×ˢ {0} := by
      rw [hzero, ← range_comp]
      exact congrArg range (funext hq0)
    have h₂ : q₂ '' (univ ×ˢ {0}) = univ ×ˢ {0} := by
      rw [hzero, ← range_comp]
      exact congrArg range (funext hq₂0)
    rw [h₂, ← hg.injective.preimage_image (s := u '' _), ← image_comp g,
      show g ∘ u = f ∘ q from funext fun p => (hgu p).1, image_comp f, h₁]

/-- The boundary torus includes in the complement of the core as a homotopy equivalence. -/
theorem bijective_map_boundary_compl_core
    (ι : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}}))
    (hι : ∀ x, (ι x : SolidTorus) = boundaryMap x) (x : Torus) :
    Bijective (FundamentalGroup.map ι x) := by
  let A : Torus → {p : SolidTorus // (p.2 : ℂ) ≠ 0} := fun y =>
    ⟨boundaryMap y, by simp [boundaryMap]⟩
  have hdir : Continuous fun p : {p : SolidTorus // (p.2 : ℂ) ≠ 0} => direction (p.1.2 : ℂ) :=
    contMDiffOn_direction.continuousOn.comp_continuous (by fun_prop) fun p => p.2
  have hG : ∀ (s : I) (p : {p : SolidTorus // (p.2 : ℂ) ≠ 0}),
      0 < (1 - (s : ℝ)) + (s : ℝ) * ‖(p.1.2 : ℂ)‖ ∧
        (1 - (s : ℝ)) + (s : ℝ) * ‖(p.1.2 : ℂ)‖ ≤ 1 := fun s p => by
    have h₁ : 0 < ‖(p.1.2 : ℂ)‖ := norm_pos_iff.2 p.2
    have h₂ : ‖(p.1.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2.2
    constructor <;> nlinarith [s.2.1, s.2.2]
  let G : I × {p : SolidTorus // (p.2 : ℂ) ≠ 0} → {p : SolidTorus // (p.2 : ℂ) ≠ 0} := fun sp =>
    ⟨(sp.2.1.1, ⟨((1 - (sp.1 : ℝ)) + (sp.1 : ℝ) * ‖(sp.2.1.2 : ℂ)‖) •
        (direction (sp.2.1.2 : ℂ) : ℂ), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hG _ _).1.le]
      exact (hG _ _).2)⟩), smul_ne_zero (hG _ _).1.ne' (Circle.coe_ne_zero _)⟩
  have hGc : Continuous G := by
    have := hdir.comp (continuous_snd (X := I))
    fun_prop
  let e₀ : ContinuousMap.HomotopyEquiv Torus {p : SolidTorus // (p.2 : ℂ) ≠ 0} :=
    { toFun := ⟨A, (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
      invFun := ⟨fun p => (p.1.1, direction (p.1.2 : ℂ)), by fun_prop⟩
      left_inv := by
        convert ContinuousMap.Homotopic.refl (ContinuousMap.id Torus) using 1
        exact ContinuousMap.ext fun y => Prod.ext rfl (direction_coe y.2)
      right_inv := ⟨⟨⟨G, hGc⟩, fun p => ?_, fun p => ?_⟩⟩ }
  · let e := e₀.trans ((Homeomorph.refl SolidTorus).subtype
      (q := fun p : SolidTorus => (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0})
      fun p => by simp).toHomotopyEquiv
    have he : e.toFun = ι := ContinuousMap.ext fun y => Subtype.ext ((hι y).symm ▸ rfl)
    rw [← he]
    exact (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    show ((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) * _) • (direction (p.1.2 : ℂ) : ℂ) =
      (direction (p.1.2 : ℂ) : ℂ)
    simp
  · refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    show ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * _) • (direction (p.1.2 : ℂ) : ℂ) = p.1.2
    rw [coe_direction p.2, smul_smul]
    simp [norm_ne_zero_iff.2 p.2]

/-- A motion that fixes the outside of the open solid torus keeps the boundary torus carrying the
fundamental group of the complement. -/
theorem bijective_map_boundary_motion (Ψ : Circle × ℂ ≃ₜ Circle × ℂ)
    (hΨ : ∀ p, 1 ≤ ‖p.2‖ → Ψ p = p) {C : Set (Circle × ℂ)}
    (ι₀ : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C}))
    (hι₀ : ∀ x, (ι₀ x : SolidTorus) = boundaryMap x)
    (hπ : ∀ x, Bijective (FundamentalGroup.map ι₀ x)) {S : Set (Circle × ℂ)} (hS : S = Ψ '' C)
    (ι : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ S}))
    (hι : ∀ x, (ι x : SolidTorus) = boundaryMap x) (x : Torus) :
    Bijective (FundamentalGroup.map ι x) := by
  subst hS
  have hmem : ∀ p, ‖p.2‖ ≤ 1 → ‖(Ψ p).2‖ ≤ 1 ∧ ‖(Ψ.symm p).2‖ ≤ 1 := fun p hp => by
    refine ⟨?_, ?_⟩ <;> by_contra! h
    · rw [Ψ.injective (hΨ _ h.le)] at h
      exact absurd hp h.not_ge
    · rw [← hΨ _ h.le, Ψ.apply_symm_apply] at h
      exact absurd hp h.not_ge
  let c : SolidTorus → Circle × ℂ := fun p => (p.1, p.2)
  have hc : ∀ p, ‖(c p).2‖ ≤ 1 := fun p => mem_closedBall_zero_iff.1 p.2.2
  let ΨS : SolidTorus ≃ₜ SolidTorus :=
    { toFun := fun p => ((Ψ (c p)).1, ⟨(Ψ (c p)).2, mem_closedBall_zero_iff.2 (hmem _ (hc p)).1⟩)
      invFun := fun p => ((Ψ.symm (c p)).1,
        ⟨(Ψ.symm (c p)).2, mem_closedBall_zero_iff.2 (hmem _ (hc p)).2⟩)
      left_inv := fun p => by
        have := Ψ.symm_apply_apply (c p)
        exact Prod.ext (congrArg Prod.fst this :) (Subtype.ext (congrArg Prod.snd this :))
      right_inv := fun p => by
        have := Ψ.apply_symm_apply (c p)
        exact Prod.ext (congrArg Prod.fst this :) (Subtype.ext (congrArg Prod.snd this :))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let E := ΨS.subtype (q := fun p : SolidTorus => (p.1, (p.2 : ℂ)) ∉ Ψ '' C)
    (p := fun p : SolidTorus => (p.1, (p.2 : ℂ)) ∉ C) fun p => by
      rw [show ((ΨS p).1, ((ΨS p).2 : ℂ)) = Ψ (c p) from rfl, Ψ.injective.mem_set_image]
  obtain rfl : ι = (⟨E, E.continuous⟩ : C(_, _)).comp ι₀ := ContinuousMap.ext fun y =>
    Subtype.ext (by
      rw [hι]
      show boundaryMap y = ΨS (ι₀ y).1
      have h := hΨ (c (boundaryMap y)) (Circle.norm_coe y.2).ge
      rw [hι₀]
      refine Prod.ext (congrArg Prod.fst h).symm (Subtype.ext ?_)
      exact (congrArg Prod.snd h).symm)
  have hE : ∀ z, Bijective (FundamentalGroup.map (⟨E, E.continuous⟩ : C(_, _)) z) := fun z =>
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E.toHomotopyEquiv).fullyFaithfulFunctor
      |>.map_bijective _ _
  convert (hE (ι₀ x)).comp (hπ x) using 1
  funext γ
  exact Path.Homotopic.Quotient.map_comp

/-- The region between a tube and a tube inside it is a product where the boundary torus carries
the fundamental group of the complement `C` of the inner core. -/
theorem exists_product_of_bijective_nested (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {g f : Circle × ℂ → SphereThree} (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1)) {C : Set (Circle × ℂ)}
    (hC : g ⁻¹' (f '' (univ ×ˢ {0})) = C)
    (ι₀ : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C}))
    (hι₀ : ∀ x, (ι₀ x : SolidTorus) = boundaryMap x)
    (hπ₀ : ∀ x, Bijective (FundamentalGroup.map ι₀ x)) :
    ∃ h : Torus × I → SphereThree, IsClosedEmbedding h ∧
      (∀ x : Torus, h (x, 0) = g (x.1, (x.2 : ℂ))) ∧
      (∀ x, h (x, 1) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      range h = g '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) := by
  obtain ⟨Ψ, w, hΨ, hw, hws, hwd, hwr, hwc, hwb, hwo⟩ :=
    exists_tamed_nested_tube hH hg hf hsub
  let c : SolidTorus → Circle × ℂ := fun p => (p.1, p.2)
  have hcr : range c = univ ×ˢ closedBall 0 1 := by
    ext p
    exact ⟨fun ⟨q, hq⟩ => hq ▸ ⟨mem_univ _, q.2.2⟩, fun hp => ⟨(p.1, ⟨p.2, hp.2⟩), rfl⟩⟩
  have hce : IsClosedEmbedding c :=
    (IsClosedEmbedding.id.prodMap isClosed_closedBall.isClosedEmbedding_subtypeVal)
  let ι : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ w '' (univ ×ˢ {0})}) :=
    ⟨fun x => ⟨boundaryMap x, fun ⟨q, _, hq⟩ =>
      (hwr q).ne ((congrArg (fun p => ‖p.2‖) hq).trans (Circle.norm_coe x.2))⟩,
      (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
  have hπ : ∀ x, Bijective (FundamentalGroup.map ι x) :=
    bijective_map_boundary_motion Ψ hΨ ι₀ hι₀ hπ₀ (hC ▸ hwc) ι fun _ => rfl
  obtain ⟨h, hh, h0, h1, hr⟩ := exists_product_of_bijective hH hw hws hwd hwr (fun _ => rfl) hπ
  have hG : Injective (g ∘ Ψ.symm) := hg.injective.comp Ψ.symm.injective
  refine ⟨g ∘ Ψ.symm ∘ c ∘ h, (Continuous.isClosedEmbedding ?_ ?_), fun x => ?_, fun x => ?_, ?_⟩
  · exact hg.continuous.comp (Ψ.symm.continuous.comp (hce.continuous.comp hh.continuous))
  · exact hG.comp (hce.injective.comp hh.injective)
  · show g (Ψ.symm (c (h (x, 0)))) = g (x.1, x.2)
    rw [h0]
    congr 1
    exact Ψ.symm_apply_eq.2 (hΨ _ (Circle.norm_coe x.2).ge).symm
  · rw [← hwo]
    exact mem_image_of_mem g (mem_image_of_mem _ (h1 x))
  · rw [← hwb, show g ∘ Ψ.symm ∘ c ∘ h = (g ∘ Ψ.symm) ∘ c ∘ h from rfl, range_comp, range_comp, hr,
      ← image_comp g, show c '' {p | (p.1, (p.2 : ℂ)) ∉ w '' (univ ×ˢ ball 0 1)} =
        univ ×ˢ closedBall 0 1 \ w '' (univ ×ˢ ball 0 1) by
        rw [← hcr]; exact image_compl_preimage (f := c) (s := w '' (univ ×ˢ ball 0 1)),
      image_sdiff hG, image_comp g Ψ.symm]
    congr 1
    congr 1
    refine Subset.antisymm ?_ fun p hp => ⟨Ψ p, ?_, Ψ.symm_apply_apply p⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨mem_univ _, mem_closedBall_zero_iff.2 (le_of_not_gt fun h => ?_)⟩
      rw [← hΨ _ h.le, Ψ.apply_symm_apply] at h
      exact (mem_closedBall_zero_iff.1 hp.2).not_gt h
    · refine ⟨mem_univ _, mem_closedBall_zero_iff.2 (le_of_not_gt fun h => ?_)⟩
      rw [Ψ.injective (hΨ _ h.le)] at h
      exact (mem_closedBall_zero_iff.1 hp.2).not_gt h

/-- The region between two nested tubes of one knot is a product. -/
theorem exists_product_of_nested_tubes (hH : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    {g f : Circle × ℂ → SphereThree} (hg : IsOpenEmbedding g) (hf : IsOpenEmbedding f)
    (hcore : (range fun z => f (z, 0)) = range fun z => g (z, 0))
    (hsub : f '' (univ ×ˢ closedBall 0 1) ⊆ g '' (univ ×ˢ ball 0 1)) :
    ∃ h : Torus × I → SphereThree, IsClosedEmbedding h ∧
      (∀ x : Torus, h (x, 0) = g (x.1, (x.2 : ℂ))) ∧
      (∀ x, h (x, 1) ∈ f '' (univ ×ˢ sphere 0 1)) ∧
      range h = g '' (univ ×ˢ closedBall 0 1) \ f '' (univ ×ˢ ball 0 1) := by
  have hzero : (univ : Set Circle) ×ˢ ({0} : Set ℂ) = range fun z => (z, 0) := by
    ext ⟨z, v⟩
    simp [eq_comm]
  let ι : C(Torus, {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ (univ : Set Circle) ×ˢ {0}}) :=
    ⟨fun x => ⟨boundaryMap x, fun h => Circle.coe_ne_zero x.2 h.2⟩,
      (continuous_fst.prodMk (Continuous.subtype_mk (by fun_prop) _)).subtype_mk _⟩
  refine exists_product_of_bijective_nested hH hg hf hsub ?_ ι (fun _ => rfl)
    (bijective_map_boundary_compl_core ι fun _ => rfl)
  rw [hzero, ← range_comp, show f ∘ (fun z => (z, (0 : ℂ))) = fun z => f (z, 0) from rfl, hcore,
    show (fun z => g (z, (0 : ℂ))) = g ∘ fun z => (z, (0 : ℂ)) from rfl, range_comp,
    hg.injective.preimage_image]

end Canon
