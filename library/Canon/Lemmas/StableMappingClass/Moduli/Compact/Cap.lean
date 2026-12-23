/-
Capping the ends of a Riemann surface by discs.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.OpenGluing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PuncturedCover
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Capping the ends of a Riemann surface

Finitely many ends of a Riemann surface, each parametrised holomorphically by an annulus
`r < |u| < 1`, are filled in by unit discs.  When the rest of the surface is compact, the result is
a compact Riemann surface in which the old surface is open and every cap has a coordinate that
extends the given parameter of its end.

## Main results

* `StableMappingClass.Moduli.exists_capped`: the capped surface.
-/

open Set Function Metric Topology Filter Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {m : ℕ}

/-- The centre of the disc that caps the end `p`. -/
private def capCentre (p : Fin m) : ℂ :=
  ((4 * (p : ℝ) : ℝ) : ℂ)

/-- The discs round different centres are disjoint. -/
private theorem eq_of_mem_ball_capCentre {z : ℂ} {p q : Fin m} (hp : z ∈ ball (capCentre p) 1)
    (hq : z ∈ ball (capCentre q) 1) : p = q := by
  rw [mem_ball, Complex.dist_eq] at hp hq
  have h : ‖capCentre p - capCentre q‖ < 2 := by
    have := norm_sub_le (z - capCentre q) (z - capCentre p)
    rw [sub_sub_sub_cancel_left] at this
    linarith
  rw [capCentre, capCentre, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h
  have hlt : |((p : ℤ) : ℝ) - ((q : ℤ) : ℝ)| < 1 := by push_cast; linarith
  rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff,
    sub_eq_zero] at hlt
  exact Fin.ext (by exact_mod_cast hlt)

/-- The disjoint discs that cap the ends. -/
private def capDiscs (m : ℕ) : TopologicalSpace.Opens ℂ :=
  ⟨⋃ p : Fin m, ball (capCentre p) 1, isOpen_iUnion fun _ => isOpen_ball⟩

/-- The disc in which a point of `capDiscs m` lies. -/
private def capIndex (w : capDiscs m) : Fin m :=
  (mem_iUnion.1 w.2).choose

/-- A point lies in the disc of its index. -/
private theorem mem_ball_capIndex (w : capDiscs m) : (w : ℂ) ∈ ball (capCentre (capIndex w)) 1 :=
  (mem_iUnion.1 w.2).choose_spec

/-- The parameter of a point of a disc in that disc. -/
private theorem sub_capCentre_mem_ball (w : capDiscs m) :
    (w : ℂ) - capCentre (capIndex w) ∈ ball (0 : ℂ) 1 := by
  simpa [dist_eq_norm] using mem_ball_capIndex w

/-- A translation of the plane is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_sub_const (a z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun v : ℂ => v - a) z := by
  have h : ∀ b : ℂ, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω fun v : ℂ => v + b := fun b =>
    (contDiff_id.add contDiff_const).contMDiff
  refine ⟨{ toPartialEquiv := (Equiv.addRight (-a)).toPartialEquiv
            open_source := isOpen_univ
            open_target := isOpen_univ
            contMDiffOn_toFun := (h (-a)).contMDiffOn
            contMDiffOn_invFun := ?_ }, mem_univ _, fun v _ => sub_eq_add_neg v a⟩
  exact ((h a).congr fun v => by simp).contMDiffOn

/-- **Ends capped by discs.**  Annuli `r p < |u| < 1` parametrise disjoint ends of the Riemann
surface `Y` by `Φ p`, the part up to `s p < 1` of each end is closed, and what lies outside the
parts below `s p` is compact.  Then `Y` is open in a compact Riemann surface, which is covered by
`Y` and by disjoint coordinate discs whose coordinates extend the parameters of the ends. -/
theorem exists_capped {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    (r s : Fin m → ℝ) (hr : ∀ p, 0 ≤ r p) (hrs : ∀ p, r p < s p) (hs : ∀ p, s p < 1)
    (Φ : Fin m → ℂ → Y)
    (hΦ : ∀ p, ∀ u ∈ ring (r p) 1, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (Φ p) u)
    (hinj : ∀ p, InjOn (Φ p) (ring (r p) 1))
    (hdisj : Pairwise (Disjoint on fun p => Φ p '' ring (r p) 1))
    (hclosed : ∀ p, IsClosed (Φ p '' {u | r p < ‖u‖ ∧ ‖u‖ ≤ s p}))
    (hcpt : IsCompact (⋃ p, Φ p '' ring (r p) (s p))ᶜ) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (j : Y → X) (c : Fin m → OpenPartialHomeomorph X ℂ),
      IsOpenEmbedding j ∧ (∀ y, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω j y) ∧
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ (c p).target = ball 0 1) ∧
      Pairwise (Disjoint on fun p => (c p).source) ∧
      (∀ p, ∀ u ∈ ring (r p) 1, (c p).symm u = j (Φ p u)) ∧
      range j ∪ (⋃ p, (c p).source) = univ ∧
      ∀ p u, ‖u‖ ≤ r p → (c p).symm u ∉ range j := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : CompactSpace Y := isCompact_univ_iff.1 (by simpa using hcpt)
    exact ⟨Y, inferInstance, inferInstance, inferInstance, this, id, Fin.elim0,
      IsOpenEmbedding.id, fun y => ((Diffeomorph.refl 𝓘(ℂ) Y ω).isLocalDiffeomorph) y,
      fun p => p.elim0, fun p => p.elim0, fun p => p.elim0, by simp, fun p => p.elim0⟩
  have hmem : ∀ (p : Fin m) {u : ℂ}, u ∈ ball (0 : ℂ) 1 → u + capCentre p ∈ capDiscs m :=
    fun p u hu => mem_iUnion.2 ⟨p, by simpa [dist_eq_norm] using hu⟩
  have : Nonempty (capDiscs m) := ⟨⟨_, hmem ⟨0, hm⟩ (mem_ball_self one_pos)⟩⟩
  -- where a disc is glued and by which map
  let U : TopologicalSpace.Opens (capDiscs m) :=
    ⟨⋃ p, (fun w : capDiscs m => (w : ℂ) - capCentre p) ⁻¹' ring (r p) 1,
      isOpen_iUnion fun p => (isOpen_ring _ _).preimage (by fun_prop)⟩
  let σ : capDiscs m → Y := fun w => Φ (capIndex w) ((w : ℂ) - capCentre (capIndex w))
  have hidx : ∀ (w : capDiscs m) p, (w : ℂ) - capCentre p ∈ ball (0 : ℂ) 1 → capIndex w = p :=
    fun w p hp => eq_of_mem_ball_capCentre (mem_ball_capIndex w) (by simpa [dist_eq_norm] using hp)
  have hU : ∀ {w : capDiscs m},
      w ∈ U → (w : ℂ) - capCentre (capIndex w) ∈ ring (r (capIndex w)) 1 := by
    intro w hw
    obtain ⟨p, hp⟩ := mem_iUnion.1 hw
    rwa [hidx w p (mem_ball_zero_iff.2 hp.2)]
  have hlocal : ∀ w ∈ U, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω σ w := by
    intro w hw
    set p := capIndex w with hp
    have h1 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
        ((fun v : ℂ => v - capCentre p) ∘ (Subtype.val : capDiscs m → ℂ)) w :=
      IsLocalDiffeomorphAt.comp 𝓘(ℂ) ℂ (isLocalDiffeomorph_subtype_val _ w)
        (isLocalDiffeomorphAt_sub_const _ _)
    have h2 : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω
        (Φ p ∘ (fun v : ℂ => v - capCentre p) ∘ (Subtype.val : capDiscs m → ℂ)) w :=
      IsLocalDiffeomorphAt.comp 𝓘(ℂ) Y h1 (hΦ p _ (hU hw))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h2 ?_
    filter_upwards [(isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (mem_ball_capIndex w)] with v hv
    simp [σ, hidx v p (by simpa [dist_eq_norm] using hv)]
  have hinjU : InjOn σ U := by
    intro w hw w' hw' h
    by_cases hww : capIndex w = capIndex w'
    · have h' : Φ (capIndex w') ((w : ℂ) - capCentre (capIndex w')) = σ w' := by
        rw [← hww]; exact h
      exact Subtype.ext (sub_left_injective (hinj _ (hww ▸ hU hw) (hU hw') h'))
    · exact absurd (⟨_, hU hw', h.symm⟩ : σ w ∈ Φ (capIndex w') '' ring (r (capIndex w')) 1)
        (Set.disjoint_left.1 (hdisj hww) (mem_image_of_mem _ (hU hw)))
  -- the gluing
  have hev : ∀ w (hw : w ∈ U), ∀ᶠ y in 𝓝 (σ w),
      y ∈ σ '' U ∧ invFunOn σ U y = (hlocal w hw).localInverse y := by
    intro w hw
    set h := hlocal w hw
    have h1 : h.localInverse (σ w) = w := h.localInverse_left_inv h.localInverse_mem_target
    filter_upwards [h.localInverse_contMDiffAt.continuousAt.eventually
        (by rw [h1]; exact U.isOpen.mem_nhds hw),
      h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy hy'
    have h3 : σ (h.localInverse y) = y := h.localInverse_right_inv hy'
    have h4 : y ∈ σ '' U := ⟨_, hy, h3⟩
    exact ⟨h4, hinjU (invFunOn_mem h4) hy ((invFunOn_eq h4).trans h3.symm)⟩
  have hopen : IsOpen (σ '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    exact (hev w hw).mono fun y hy => hy.1
  have hsm : ∀ y ∈ σ '' U, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (invFunOn σ U) y := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hlocal w hw).localInverse_contMDiffAt.congr_of_eventuallyEq
      ((hev w hw).mono fun y hy => hy.2)
  have hσc : ContinuousOn σ U := fun w hw =>
    (hlocal w hw).contMDiffAt.continuousAt.continuousWithinAt
  let D : OpenGluing (capDiscs m) Y := OpenGluing.ofInjOn U σ hinjU hσc hopen
    fun y hy => (hsm y hy).continuousAt.continuousWithinAt
  have htrans : HasContMDiffTransitions 𝓘(ℂ) ω D.proj := by
    refine hasContMDiffTransitions_sumElim (hasContMDiffTransitions_of_injective D.inl_injective)
      (hasContMDiffTransitions_of_injective D.inr_injective) ?_ ?_
    · intro a b hab
      obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 hab
      exact ⟨D.σ, (hlocal a ha).contMDiffAt, rfl, D.inr_σ_eventuallyEq ha⟩
    · intro b a hab
      obtain ⟨ha, rfl⟩ := D.inl_eq_inr_iff.1 hab.symm
      exact ⟨D.τ, hsm _ (mem_image_of_mem σ ha), D.τ_σ a ha,
        D.inl_τ_eventuallyEq (D.σ_mem a ha)⟩
  have hman : IsManifold 𝓘(ℂ) ω D.Space :=
    isManifold_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj htrans
  have hproj : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω D.proj :=
    isLocalDiffeomorph_chartedSpace D.isLocalHomeomorph_proj D.surjective_proj htrans
  have hinl : ∀ w, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω D.inl w := fun w =>
    (isLocalDiffeomorphAt_comp_inl_iff (f := D.proj)).2 (hproj (Sum.inl w))
  have hinr : ∀ y, IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω D.inr y := fun y =>
    (isLocalDiffeomorphAt_comp_inr_iff (f := D.proj)).2 (hproj (Sum.inr y))
  -- Hausdorff and compact
  have : T2Space D.Space := by
    refine D.t2Space fun w y hw hy => ?_
    set p := capIndex w with hp
    have hwr : ‖(w : ℂ) - capCentre p‖ ≤ r p := not_lt.1 fun h =>
      hw (mem_iUnion.2 ⟨p, h, mem_ball_zero_iff.1 (sub_capCentre_mem_ball w)⟩)
    refine ⟨Subtype.val ⁻¹' ball (capCentre p) (s p), (Φ p '' {u | r p < ‖u‖ ∧ ‖u‖ ≤ s p})ᶜ,
      isOpen_ball.preimage continuous_subtype_val, (hclosed p).isOpen_compl,
      mem_ball.2 (by rw [dist_eq_norm]; linarith [hrs p]), ?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hu.2.trans_lt (hs p))
      have hi : capIndex (⟨_, hmem p hu1⟩ : capDiscs m) = p := hidx _ p (by simpa using hu1)
      refine hy ⟨⟨_, hmem p hu1⟩, mem_iUnion.2 ⟨p, ?_⟩, ?_⟩
      · simpa [ring] using And.intro hu.1 (hu.2.trans_lt (hs p))
      · simp [σ, hi]
    · intro v hv hvU hvB
      have hv' : ‖(v : ℂ) - capCentre p‖ < s p := by rwa [← dist_eq_norm]
      have hi : capIndex v = p := hidx v p (mem_ball_zero_iff.2 (hv'.trans (hs p)))
      have hvU' := hU hvU
      rw [hi] at hvU'
      exact hvB ⟨_, ⟨hvU'.1, hv'.le⟩, by
        change Φ p _ = σ v
        simp [σ, hi]⟩
  have : CompactSpace D.Space := by
    have hK : IsCompact (Subtype.val ⁻¹' ⋃ p, closedBall (capCentre p) (s p) :
        Set (capDiscs m)) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_of_subset]
      · exact isCompact_iUnion fun p => isCompact_closedBall _ _
      · rw [Subtype.range_coe]
        exact iUnion_subset fun p => (closedBall_subset_ball (hs p)).trans
          (subset_iUnion (fun q : Fin m => ball (capCentre q) 1) p)
    refine D.compactSpace hK hcpt (fun w => ?_) fun y => ?_
    · rcases le_or_gt ‖(w : ℂ) - capCentre (capIndex w)‖ (s (capIndex w)) with h | h
      · exact Or.inl (mem_iUnion.2 ⟨capIndex w, by simpa [dist_eq_norm] using h⟩)
      · have hw : w ∈ U := mem_iUnion.2 ⟨capIndex w, (hrs _).trans h,
          mem_ball_zero_iff.1 (sub_capCentre_mem_ball w)⟩
        refine Or.inr ⟨hw, ?_⟩
        rw [mem_compl_iff, mem_iUnion]
        rintro ⟨q, u, hu, hu'⟩
        by_cases hq : q = capIndex w
        · subst hq
          rw [← hinj _ ⟨hu.1, hu.2.trans (hs _)⟩ (hU hw) hu'] at h
          exact absurd hu.2 (not_lt.2 h.le)
        · exact Set.disjoint_left.1 (hdisj hq)
            (⟨u, ⟨hu.1, hu.2.trans (hs _)⟩, hu'⟩ : D.σ w ∈ Φ q '' ring (r q) 1)
            (mem_image_of_mem _ (hU hw))
    · by_cases hy : y ∈ ⋃ p, Φ p '' ring (r p) (s p)
      · obtain ⟨p, u, hu, rfl⟩ := by simpa only [mem_iUnion] using hy
        have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hu.2.trans (hs p))
        let v : capDiscs m := ⟨_, hmem p hu1⟩
        have hi : capIndex v = p := hidx v p (by simpa [v] using hu1)
        have hvU : v ∈ U :=
          mem_iUnion.2 ⟨p, by simpa [v, ring] using And.intro hu.1 (hu.2.trans (hs p))⟩
        have hσv : σ v = Φ p u := by simp [σ, hi, v]
        refine Or.inr ⟨⟨v, hvU, hσv⟩, ?_⟩
        rw [← hσv, show D.τ (σ v) = v from D.τ_σ v hvU]
        exact mem_iUnion.2 ⟨p, by simpa [v] using hu.2.le⟩
      · exact Or.inl hy
  -- the coordinates of the caps
  let c : Fin m → OpenPartialHomeomorph D.Space ℂ := fun p =>
    (((IsOpenEmbedding.toOpenPartialHomeomorph D.inl D.isOpenEmbedding_inl).symm ≫ₕ
      (capDiscs m).openPartialHomeomorphSubtypeCoe ⟨Classical.arbitrary _⟩) ≫ₕ
      (Homeomorph.addRight (-capCentre p)).toOpenPartialHomeomorph) ≫ₕ
      OpenPartialHomeomorph.ofSet (ball 0 1) isOpen_ball
  have htarget : ∀ p, (c p).target = ball 0 1 := by
    intro p
    ext u
    simp only [c, mfld_simps]
    exact ⟨fun h => h.1, fun h => ⟨h, by simpa [Homeomorph.addRight_symm] using hmem p h⟩⟩
  have hsymm : ∀ p u (hu : u ∈ ball (0 : ℂ) 1), (c p).symm u = D.inl ⟨_, hmem p hu⟩ := by
    intro p u hu
    simp only [c, mfld_simps]
    congr 1
    apply Subtype.ext
    exact (((capDiscs m).openPartialHomeomorphSubtypeCoe _).right_inv
      (by simpa [Homeomorph.addRight_symm] using hmem p hu)).trans
      (by simp [Homeomorph.addRight_symm])
  have hsource : ∀ p, (c p).source =
      D.inl '' {w : capDiscs m | (w : ℂ) - capCentre p ∈ ball (0 : ℂ) 1} := by
    intro p
    ext x
    constructor
    · intro hx
      have h := (c p).map_source hx
      rw [htarget] at h
      rw [← (c p).left_inv hx, hsymm p _ h]
      exact ⟨_, by simpa using h, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have h := (c p).map_target (htarget p ▸ hw)
      rw [hsymm p _ hw] at h
      convert h using 2
      exact Subtype.ext (by simp)
  have hcw : ∀ p (w : capDiscs m), (w : ℂ) - capCentre p ∈ ball (0 : ℂ) 1 →
      c p (D.inl w) = (w : ℂ) - capCentre p := by
    intro p w hw
    have h1 : (c p).symm ((w : ℂ) - capCentre p) = D.inl w :=
      (hsymm p _ hw).trans (congrArg D.inl (Subtype.ext (by simp)))
    rw [← h1, (c p).right_inv (htarget p ▸ hw)]
  refine ⟨D.Space, inferInstance, inferInstance, { toIsManifold := hman, toT2Space := ‹_› },
    ‹_›, D.inr, c, D.isOpenEmbedding_inr, hinr, fun p => ⟨?_, htarget p⟩, ?_, ?_, ?_, ?_⟩
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · rw [hsource]
      rintro _ ⟨w, hw, rfl⟩
      refine ContMDiffAt.contMDiffWithinAt ((hinl w).contMDiffAt_comp_iff.1 ?_)
      refine (((isLocalDiffeomorphAt_sub_const (capCentre p) _).contMDiffAt).comp w
        contMDiff_subtype_val.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_ball.preimage (continuous_subtype_val.sub continuous_const))
        ).mem_nhds hw] with v hv
      exact hcw p v hv
    · rw [htarget]
      intro u hu
      refine ContMDiffAt.contMDiffWithinAt ?_
      have hlift : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Function.extend (Subtype.val : capDiscs m → ℂ)
          D.inl (fun _ => D.inl ⟨_, hmem p hu⟩) ∘ fun v => v + capCentre p) u := by
        refine ContMDiffAt.comp u ?_ ((contDiff_id.add contDiff_const).contMDiff.contMDiffAt)
        refine ((isLocalDiffeomorph_subtype_val (capDiscs m) ⟨_, hmem p hu⟩
          ).contMDiffAt_comp_iff).1 ?_
        simpa [Subtype.val_injective.extend_comp] using (hinl _).contMDiffAt
      refine hlift.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hu] with v hv
      rw [hsymm p v hv]
      exact (Subtype.val_injective.extend_apply D.inl _ ⟨_, hmem p hv⟩).symm
  · intro p q hpq
    simp only [onFun, hsource]
    rw [disjoint_image_iff D.inl_injective, Set.disjoint_left]
    intro w hw hw'
    exact hpq ((hidx w p hw).symm.trans (hidx w q hw'))
  · intro p u hu
    have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hu.2
    rw [hsymm p u hu1]
    refine D.inl_eq_inr_iff.2 ⟨mem_iUnion.2 ⟨p, by simpa using hu⟩, ?_⟩
    change σ _ = Φ p u
    simp [σ, hidx ⟨_, hmem p hu1⟩ p (by simpa using hu1)]
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨w | y, rfl⟩ := D.surjective_proj x
    · exact Or.inr (mem_iUnion.2 ⟨capIndex w, (hsource _).symm ▸
        ⟨w, sub_capCentre_mem_ball w, rfl⟩⟩)
    · exact Or.inl (mem_range_self y)
  · rintro p u hu ⟨y, hy⟩
    have hu1 : u ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hu.trans_lt ((hrs p).trans (hs p)))
    rw [hsymm p u hu1] at hy
    have hv := hU (D.inl_eq_inr_iff.1 hy.symm).1
    rw [hidx ⟨_, hmem p hu1⟩ p (by simpa using hu1)] at hv
    exact absurd (by simpa using hv.1) (not_lt.2 hu)

end StableMappingClass.Moduli
