/-
The strands of the mapping cylinder of a diffeomorphism which keeps the directions of banded
points.
-/
import Canon.Lemmas.Bordism.GluingCongr
import Canon.Lemmas.CGP.CylinderIsotopy
import Canon.Lemmas.CGP.CylinderPullLagrangian
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.ArcReparam
import Canon.Lemmas.Manifold.SlideAlongArc
import Canon.Lemmas.WRT.PointStateSpace.Relabel

/-!
# Sliding banded points onto their parametrisations

A diffeomorphism `f` which preserves banded points with their directions is a diffeomorphism `g`
keeping the parametrisations followed by a slide of the intervals along themselves.  The track of
the slide identifies the mapping cylinder of `g` and its straight strands with that of `f` and
its slid strands, so the two have the same operators.

## Main results

* `WRT.BandedPoints.IsPreserved.exists_isCarried_operator_iff`: the reduction to such a
  diffeomorphism.
-/

open scoped Manifold ContDiff
open BordismB Set Real

noncomputable section

namespace WRT.BandedPoints

variable {S : ExtendedSurface} {P : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

/-- For every diffeomorphism `f` which preserves the banded points there is one keeping the
parametrisations with the same operators: `f` is it followed by a slide of the intervals along
themselves, whose track identifies the mapping cylinders with their strands. -/
theorem IsPreserved.exists_isCarried_operator_iff (hfP : P.IsPreserved f)
    (hf : S.surface.orientation.Preserves S.surface.orientation f) :
    ∃ (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hg : S.surface.orientation.Preserves S.surface.orientation g), P.IsCarried P g ∧
      ∀ (p : ℕ) (A : ℂˣ) (n : ℤ) (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P),
        PointStateSpace.IsMappingClassOperator p A P f hf n T ↔
          PointStateSpace.IsMappingClassOperator p A P g hg n T := by
  have hfP' := hfP
  obtain ⟨σ, hσ, hint⟩ := hfP
  -- the changes of parameter
  have hre : ∀ i', ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv ψ t) ∧
      ψ (-1) = -1 ∧ ψ 1 = 1 ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, f (P.interval (σ.symm i') t) = P.interval i' (ψ t) := by
    intro i'
    obtain ⟨him, hstart⟩ := hint (σ.symm i')
    rw [σ.apply_symm_apply] at him hstart
    refine Manifold.exists_reparam_of_image_eq
      (f.contMDiff.comp_contMDiffOn (P.contMDiffOn_interval _))
      (fun t ht h0 => P.mfderivWithin_interval_ne_zero (σ.symm i') t ht ?_)
      (fun t ht s hs h => (P.interval_injective _ _ t ht s hs (f.injective h)).2)
      (P.contMDiffOn_interval i') (P.mfderivWithin_interval_ne_zero i')
      (fun t ht s hs h => (P.interval_injective _ _ t ht s hs h).2)
      ((image_comp f _ _).trans him) hstart
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
      (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
    change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (⇑f ∘ P.interval (σ.symm i')) (Icc (-1) 1) t = 0 at h0
    rw [mfderiv_comp_mfderivWithin t (f.contMDiff.mdifferentiableAt (by simp))
      ((P.contMDiffOn_interval _ t ht).mdifferentiableWithinAt (by simp)) hu] at h0
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := DFunLike.congr_fun h0 v
    exact ((f.mfderivToContinuousLinearEquiv (by simp) _).injective
      (h1.trans (map_zero _).symm) : _)
  choose ψ hψ hψ' hψ₀ hψ₁ hψf using hre
  obtain ⟨D, hD, hD₀, hDo, hDγ⟩ := Manifold.exists_diffeotopy_slide P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective hψ hψ' hψ₀ hψ₁
  have hψmem : ∀ i, ∀ v ∈ Icc (-1 : ℝ) 1, ψ i v ∈ Icc (-1 : ℝ) 1 := fun i v hv => by
    have := (Manifold.SlideAlongArc.IsReparam.mk (hψ i) (hψ' i) (hψ₀ i) (hψ₁ i)).slide_mem 1 hv
    rwa [Manifold.SlideAlongArc.slide_one] at this
  set g := f.trans (D 1).symm with hgdef
  have hg : S.surface.orientation.Preserves S.surface.orientation g :=
    Manifold.Orientation.Preserves.diffeomorph_trans hf (hDo _ 1).diffeomorph_symm
  have hgP : P.IsCarried P g := by
    refine ⟨σ, hσ, fun i t ht => (D 1).injective ?_⟩
    have h := hψf (σ i) t ht
    rw [σ.symm_apply_apply] at h
    show D 1 ((D 1).symm (f (P.interval i t))) = D 1 (P.interval (σ i) t)
    rw [(D 1).apply_symm_apply, hDγ (σ i) 1 t ht, smoothTransition.one_of_one_le le_rfl,
      Manifold.SlideAlongArc.slide_one, h]
  -- the identification of the mapping cylinders
  obtain ⟨Φ, hΦ, -, hΦo⟩ := CGP.exists_cylinderTrack S.surface D hD hD₀
  obtain ⟨ho, ε, hε, hin, hout⟩ := CGP.isCylinderMap_relabelIn_cylinder g hg
  have bottom : ∀ w : Icc (0 : ℝ) 1 × S.surface.carrier, (w.1 : ℝ) ≤ 1 / 3 →
      (Φ w).2 = D 1 w.2 := fun w hw => by
    rw [hΦ, CGP.isotopyTime_of_le hw]
  have top : ∀ w : Icc (0 : ℝ) 1 × S.surface.carrier, 2 / 3 ≤ (w.1 : ℝ) → (Φ w).2 = w.2 :=
    fun w hw => by rw [hΦ, CGP.isotopyTime_of_ge hw]; exact hD₀ _
  have hcyl : CGP.IsCylinderMap ((BordismB.cylinder S.surface).relabelIn g hg) f
      ((cylinderDiffeomorph S.surface).trans Φ) := by
    refine ⟨ho.diffeomorph_trans hΦo, min ε (1 / 3), lt_min hε (by norm_num),
      fun r hr => ?_, fun r hr => ?_⟩ <;>
      have ht : r.1.1 0 < 1 / 3 := hr.trans_le (min_le_right _ _) <;>
      have h0 : (0 : ℝ) ≤ r.1.1 0 := r.1.2
    · obtain ⟨h₁, h₂⟩ := hin r (hr.trans_le (min_le_left _ _))
      refine ⟨(congrArg (fun w => (w.1 : ℝ)) (hΦ _)).trans h₁, (bottom _ ?_).trans ?_⟩
      · refine h₁.le.trans ?_
        rw [div_le_iff₀ (by linarith)]; linarith
      · exact (congrArg (D 1) h₂).trans ((D 1).apply_symm_apply _)
    · obtain ⟨h₁, h₂⟩ := hout r (hr.trans_le (min_le_left _ _))
      refine ⟨(congrArg (fun w => (w.1 : ℝ)) (hΦ _)).trans h₁, (top _ ?_).trans h₂⟩
      refine le_trans ?_ h₁.ge
      rw [le_sub_comm, div_le_iff₀ (by linarith)]; linarith
  have hχ := hcyl.isBordismEquiv (CGP.isCylinderMap_relabelIn_cylinder f hf)
  set χ : (BordismB.cylinder S.surface).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (BordismB.cylinder S.surface).carrier :=
    ((cylinderDiffeomorph S.surface).trans Φ).trans (cylinderDiffeomorph S.surface).symm
    with hχdef
  have hχq : ∀ w, cylinderDiffeomorph S.surface (χ w) = Φ (cylinderDiffeomorph S.surface w) :=
    fun w => (cylinderDiffeomorph S.surface).apply_symm_apply _
  have hmove : ∀ i' (τ : ℝ), ∀ v ∈ Icc (-1 : ℝ) 1, D (CGP.isotopyTime τ) (P.interval i' v) =
      P.interval i' (v + slideTime τ * (ψ i' v - v)) := fun i' τ v hv => hDγ i' _ v hv
  have hstrands : χ '' P.strands = P.slidStrands f := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨i', k, u, hu, hx⟩ := mem_cableSet_iff.1 hw
      obtain ⟨i, rfl⟩ := σ.surjective i'
      have hk := Skein.cableStrand_congr (hσ i) (k := k) (k' := finCongr (hσ i) k) rfl u
      have hv := Skein.cableStrand_mem_Icc k hu
      refine ⟨i, σ i, finCongr (hσ i) k, u, hu, _, hψmem (σ i) _ hv, ?_, ?_⟩
      · have h := hψf (σ i) _ hv
        rw [σ.symm_apply_apply] at h
        rw [← hk]
        exact h
      · rw [hχq, hΦ, ← hk]
        show D _ (cylinderDiffeomorph S.surface w).2 = _
        rw [← hx]
        exact hmove _ _ _ hv
    · rintro ⟨i, i', k, u, hu, a, ha, he, hq⟩
      have hv := Skein.cableStrand_mem_Icc k hu
      have h := hψf (σ i) _ hv
      rw [σ.symm_apply_apply] at h
      obtain ⟨rfl, rfl⟩ := P.interval_injective i' (σ i) a ha _ (hψmem (σ i) _ hv)
        (he.symm.trans h)
      refine ⟨(cylinderDiffeomorph S.surface).symm ((cylinderDiffeomorph S.surface q).1,
        P.interval (σ i) (Skein.cableStrand _ k u)), ?_, ?_⟩
      · refine mem_cableSet_iff.2 ⟨σ i, finCongr (hσ i).symm k, u, hu, ?_⟩
        rw [Diffeomorph.apply_symm_apply]
        exact congrArg (P.interval (σ i)) (Skein.cableStrand_congr (hσ i).symm rfl u).symm
      · refine (cylinderDiffeomorph S.surface).injective ?_
        show cylinderDiffeomorph S.surface (χ _) = cylinderDiffeomorph S.surface q
        rw [hχq, Diffeomorph.apply_symm_apply, hΦ]
        exact Prod.ext rfl ((hmove _ _ _ hv).trans hq.symm)
  have hpull : ((BordismB.cylinder S.surface).relabelIn g hg).pullLagrangian S.lagrangian =
      ((BordismB.cylinder S.surface).relabelIn f hf).pullLagrangian S.lagrangian :=
    hχ.pullLagrangian_eq _
  refine ⟨g, hg, hgP, fun p A n T => ⟨fun ⟨_, hT⟩ => ⟨hgP.isPreserved, fun F X LX hLX j₁ j₂ hgl
    hset => ?_⟩, fun ⟨_, hT⟩ => ⟨hfP', fun F X LX hLX j₁ j₂ hgl hset => ?_⟩⟩⟩
  · obtain ⟨hgl, β, hβ, hw⟩ := hgl
    refine hT F X LX hLX (j₁ ∘ (Diffeomorph.refl _ _ _).symm) (j₂ ∘ χ.symm)
      ⟨hgl.of_equiv_source (W₂' := (BordismB.cylinder S.surface).relabelIn f hf)
        (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
        ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ χ hχ.1 hχ.2.1 hχ.2.2,
        β, hβ, ?_⟩ ?_
    · exact hw.trans (congrArg (fun L => F.2.1.weight + n - β.maslovIndexB
        (F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian) S.lagrangian L) hpull)
    · rw [hset, hgP.slidStrands_eq, ← hstrands, image_image]
      simp
  · obtain ⟨hgl, β, hβ, hw⟩ := hgl
    refine hT F X LX hLX (j₁ ∘ (Diffeomorph.refl _ _ _).symm) (j₂ ∘ χ.symm.symm)
      ⟨hgl.of_equiv_source (W₂' := (BordismB.cylinder S.surface).relabelIn g hg)
        (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
        ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ χ.symm hχ.symm.1 hχ.symm.2.1
        hχ.symm.2.2, β, hβ, ?_⟩ ?_
    · exact hw.trans (congrArg (fun L => F.2.1.weight + n - β.maslovIndexB
        (F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian) S.lagrangian L) hpull.symm)
    · rw [hset, hgP.slidStrands_eq, ← hstrands, image_image]
      rfl

end WRT.BandedPoints
