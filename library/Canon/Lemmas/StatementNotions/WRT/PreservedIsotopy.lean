/-
Diffeomorphisms isotopic through those preserving banded points have the same operators.
-/
import Canon.Lemmas.StatementNotions.Manifold.SlideFamily
import Canon.Lemmas.WRT.PointStateSpace.SlidStrands

/-!
# Isotopies through diffeomorphisms preserving banded points

An isotopy through diffeomorphisms which preserve the banded points with their directions is,
followed by a smooth family of slides of the intervals along themselves, an isotopy through
diffeomorphisms keeping the parametrisations.  The track of such an isotopy keeps the straight
strands, and the track of a slide carries them onto slid strands, so the two ends have the same
operators: the operator depends only on the class in the ribbon mapping class group.

## Main results

* `StatementNotions.operator_iff_of_diffeotopy`: a diffeotopy carrying the strands.
* `StatementNotions.exists_param_family`: the changes of parameter along an isotopy.
* `StatementNotions.operator_iff_of_preserved_isotopy`: the invariance.
-/

open scoped Manifold ContDiff
open BordismB Set Real WRT
open Manifold.SlideAlongArc (IsReparam slide slide_zero slide_one)

noncomputable section

namespace StatementNotions

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- A diffeomorphism `g` which keeps the parametrisations, followed by the end of a diffeotopy
`H` whose track carries the straight strands onto the slid strands of the composite, has the
operators of the composite. -/
theorem operator_iff_of_diffeotopy
    {f g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsPreserved f)
    (hg : S.surface.orientation.Preserves S.surface.orientation g) (hgP : P.IsCarried P g)
    (H : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.surface.carrier => H p.1 p.2)
    (hH₀ : ∀ x, H 0 x = x) (hfg : ∀ x, f x = H 1 (g x))
    (hstr : ∀ q, (H (CGP.isotopyTime (cylinderDiffeomorph S.surface q).1)).symm
      (cylinderDiffeomorph S.surface q).2 ∈ P.cableSet ↔ q ∈ P.slidStrands f)
    (p : ℕ) (A : ℂˣ) (n : ℤ) (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P) :
    PointStateSpace.IsMappingClassOperator p A P f hf n T ↔
      PointStateSpace.IsMappingClassOperator p A P g hg n T := by
  obtain ⟨Φ, hΦ, hΦs, hΦo⟩ := CGP.exists_cylinderTrack S.surface H hH hH₀
  obtain ⟨ho, ε, hε, hin, hout⟩ := CGP.isCylinderMap_relabelIn_cylinder g hg
  have bottom : ∀ w : Icc (0 : ℝ) 1 × S.surface.carrier, (w.1 : ℝ) ≤ 1 / 3 →
      (Φ w).2 = H 1 w.2 := fun w hw => by
    rw [hΦ, CGP.isotopyTime_of_le hw]
  have top : ∀ w : Icc (0 : ℝ) 1 × S.surface.carrier, 2 / 3 ≤ (w.1 : ℝ) → (Φ w).2 = w.2 :=
    fun w hw => by rw [hΦ, CGP.isotopyTime_of_ge hw]; exact hH₀ _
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
      · exact (congrArg (H 1) h₂).trans (hfg _).symm
    · obtain ⟨h₁, h₂⟩ := hout r (hr.trans_le (min_le_left _ _))
      refine ⟨(congrArg (fun w => (w.1 : ℝ)) (hΦ _)).trans h₁, (top _ ?_).trans h₂⟩
      refine le_trans ?_ h₁.ge
      rw [le_sub_comm, div_le_iff₀ (by linarith)]; linarith
  have hχ := hcyl.isBordismEquiv (CGP.isCylinderMap_relabelIn_cylinder f hf)
  set χ : (BordismB.cylinder S.surface).carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      (BordismB.cylinder S.surface).carrier :=
    ((cylinderDiffeomorph S.surface).trans Φ).trans (cylinderDiffeomorph S.surface).symm
    with hχdef
  have hpull : ((BordismB.cylinder S.surface).relabelIn g hg).pullLagrangian S.lagrangian =
      ((BordismB.cylinder S.surface).relabelIn f hf).pullLagrangian S.lagrangian :=
    hχ.pullLagrangian_eq _
  have hmem : ∀ q, χ.symm q ∈ P.strands ↔ q ∈ P.slidStrands f := fun q => by
    rw [← hstr q]
    show (cylinderDiffeomorph S.surface ((cylinderDiffeomorph S.surface).symm
      (Φ.symm (cylinderDiffeomorph S.surface q)))).2 ∈ P.cableSet ↔ _
    rw [Diffeomorph.apply_symm_apply, hΦs]
  have hstrands : χ '' P.strands = P.slidStrands f := by
    ext q
    rw [← hmem q]
    exact ⟨fun ⟨w, hw, h⟩ => by rwa [← h, χ.symm_apply_apply],
      fun h => ⟨_, h, χ.apply_symm_apply q⟩⟩
  refine ⟨fun ⟨_, hT⟩ => ⟨hgP.isPreserved, fun F X LX hLX j₁ j₂ hgl hset => ?_⟩,
    fun ⟨_, hT⟩ => ⟨hfP, fun F X LX hLX j₁ j₂ hgl hset => ?_⟩⟩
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

/-- A family of diffeomorphisms preserving the banded points permutes them in one way, and the
changes of parameter along the intervals form a smooth family. -/
theorem exists_param_family
    (F : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.surface.carrier => F p.1 p.2)
    (hFP : ∀ t, P.IsPreserved (F t)) :
    ∃ (σ : Equiv.Perm (Fin P.count)) (ψ : Fin P.count → ℝ × ℝ → ℝ),
      (∀ i, P.colour (σ i) = P.colour i) ∧ (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
        (∀ i t, IsReparam fun v => ψ i (t, v)) ∧
        ∀ i t, ∀ v ∈ Icc (-1 : ℝ) 1,
          F t (P.interval (σ.symm i) v) = P.interval i (ψ i (t, v)) := by
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  choose τ hτc hτ using hFP
  -- the permutation does not change
  have hτeq : ∀ t, τ t = τ 0 := fun t => Equiv.ext fun i => by
    have hfin : (range fun j => P.interval j (-1)).Finite := finite_range _
    have h := isPreconnected_univ.constant_of_mapsTo (S := (univ : Set ℝ)) hfin.isDiscrete
      (f := fun t => F t (P.interval i (-1)))
      (hF.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _ => ⟨τ t i, ((hτ t i).2).symm⟩) (mem_univ t) (mem_univ 0)
    simp only [(hτ t i).2, (hτ 0 i).2] at h
    exact (P.interval_injective _ _ _ hm _ hm h).1
  obtain ⟨σ, rfl⟩ : ∃ σ, σ = τ 0 := ⟨_, rfl⟩
  have hint : ∀ t i, F t '' (P.interval i '' Icc (-1) 1) = P.interval (τ 0 i) '' Icc (-1) 1 ∧
      F t (P.interval i (-1)) = P.interval (τ 0 i) (-1) := fun t i => hτeq t ▸ hτ t i
  choose r hr hrγ using fun i => exists_arc_parameter (P.contMDiffOn_interval i)
    (P.mfderivWithin_interval_ne_zero i)
    fun a ha b hb h => (P.interval_injective i i a ha b hb h).2
  let f : Fin P.count → ℝ × ℝ → ℝ := fun i q => r i (F q.1 (P.interval ((τ 0).symm i) q.2))
  have hfd : ∀ i, ContDiffOn ℝ ∞ (f i) (univ ×ˢ Icc (-1 : ℝ) 1) := fun i => by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun q : ℝ × ℝ => (q.1, P.interval ((τ 0).symm i) q.2)) (univ ×ˢ Icc (-1 : ℝ) 1) :=
      contMDiffOn_fst.prodMk
        ((P.contMDiffOn_interval _).comp contMDiffOn_snd fun q hq => hq.2)
    have h2 := ((hr i).comp hF).comp_contMDiffOn h1
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2
    exact h2.contDiffOn
  choose ψ hψ hψe using fun i => SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := ℝ) (V := ℝ) convex_univ (by rw [interior_univ]; exact ⟨0, trivial⟩) isClosed_univ
    (by norm_num : (-1 : ℝ) < 1) (hfd i)
  have hψd : ∀ i, ContDiff ℝ ∞ (ψ i) := fun i => by
    have h := hψ i
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have key : ∀ i t, IsReparam (fun v => ψ i (t, v)) ∧ ∀ v ∈ Icc (-1 : ℝ) 1,
      F t (P.interval ((τ 0).symm i) v) = P.interval i (ψ i (t, v)) := fun i t => by
    obtain ⟨him, hstart⟩ := hint t ((τ 0).symm i)
    rw [Equiv.apply_symm_apply] at him hstart
    obtain ⟨φ, hφ, hφ', hφ₀, hφ₁, hφe⟩ := Manifold.exists_reparam_of_image_eq
      ((F t).contMDiff.comp_contMDiffOn (P.contMDiffOn_interval _))
      (fun u hu h0 => P.mfderivWithin_interval_ne_zero ((τ 0).symm i) u hu (by
        have hu' : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) u :=
          (uniqueDiffOn_Icc (by norm_num) u hu).uniqueMDiffWithinAt
        change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (⇑(F t) ∘ P.interval ((τ 0).symm i))
          (Icc (-1) 1) u = 0 at h0
        rw [mfderiv_comp_mfderivWithin u ((F t).contMDiff.mdifferentiableAt (by simp))
          ((P.contMDiffOn_interval _ u hu).mdifferentiableWithinAt (by simp)) hu'] at h0
        refine ContinuousLinearMap.ext fun v => ?_
        exact (((F t).mfderivToContinuousLinearEquiv (by simp) _).injective
          ((DFunLike.congr_fun h0 v).trans (map_zero _).symm) : _)))
      (fun a ha b hb h => (P.interval_injective _ _ a ha b hb ((F t).injective h)).2)
      (P.contMDiffOn_interval i) (P.mfderivWithin_interval_ne_zero i)
      (fun a ha b hb h => (P.interval_injective _ _ a ha b hb h).2)
      ((image_comp (F t) _ _).trans him) hstart
    have hmem : ∀ v ∈ Icc (-1 : ℝ) 1, φ v ∈ Icc (-1 : ℝ) 1 := fun v hv => by
      have h := (IsReparam.mk hφ hφ' hφ₀ hφ₁).slide_mem 1 hv
      rwa [slide_one] at h
    have heq : ∀ v ∈ Icc (-1 : ℝ) 1, ψ i (t, v) = φ v := fun v hv => by
      rw [hψe i t trivial v hv]
      show r i (F t (P.interval ((τ 0).symm i) v)) = φ v
      rw [show F t (P.interval ((τ 0).symm i) v) = P.interval i (φ v) from hφe v hv]
      exact hrγ i _ (hmem v hv)
    have hline : ContDiff ℝ ∞ fun v => ψ i (t, v) :=
      (hψd i).comp (contDiff_const.prodMk contDiff_id)
    refine ⟨⟨hline, fun v hv => ?_, (heq _ hm).trans hφ₀,
      (heq 1 ⟨by norm_num, le_rfl⟩).trans hφ₁⟩, fun v hv => ?_⟩
    · have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) v hv
      rw [← (hline.differentiable (by simp) v).derivWithin hu,
        derivWithin_congr heq (heq v hv), (hφ.differentiable (by simp) v).derivWithin hu]
      exact hφ' v hv
    · rw [heq v hv]
      exact hφe v hv
  exact ⟨τ 0, ψ, hτc 0, hψd, fun i t => (key i t).1, fun i t => (key i t).2⟩

/-- **Isotopy invariance.**  The two ends of an isotopy through orientation-preserving
diffeomorphisms which preserve the banded points have the same operators. -/
theorem operator_iff_of_preserved_isotopy
    (F : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S.surface.carrier => F p.1 p.2)
    (hFo : ∀ t, S.surface.orientation.Preserves S.surface.orientation (F t))
    (hFP : ∀ t, P.IsPreserved (F t))
    (p : ℕ) (A : ℂˣ) (n : ℤ) (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P) :
    PointStateSpace.IsMappingClassOperator p A P (F 0) (hFo 0) n T ↔
      PointStateSpace.IsMappingClassOperator p A P (F 1) (hFo 1) n T := by
  obtain ⟨σ, ψ, hσ, hψ, hψr, hFψ⟩ := exists_param_family F hF hFP
  obtain ⟨D, hD, hDsymm, hD₀, hDo, hDγ⟩ := exists_slide_family P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective hψ hψr
  have hψmem : ∀ i t, ∀ v ∈ Icc (-1 : ℝ) 1, ψ i (t, v) ∈ Icc (-1 : ℝ) 1 := fun i t v hv => by
    have h := (hψr i t).slide_mem 1 hv
    rwa [slide_one] at h
  -- the isotopy keeping the parametrisations
  let G : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier :=
    fun t => (F (smoothTransition t)).trans (D t 1).symm
  have hGo : ∀ t, S.surface.orientation.Preserves S.surface.orientation (G t) := fun t =>
    Manifold.Orientation.Preserves.diffeomorph_trans (hFo _) (hDo _ t 1).diffeomorph_symm
  have hGP : ∀ t, P.IsCarried P (G t) := fun t => ⟨σ, hσ, fun i v hv => (D t 1).injective (by
    show D t 1 ((D t 1).symm (F (smoothTransition t) (P.interval i v))) =
      D t 1 (P.interval (σ i) v)
    rw [(D t 1).apply_symm_apply, hDγ (σ i) t 1 v hv, smoothTransition.one_of_one_le le_rfl,
      slide_one, ← hFψ (σ i) _ v hv, σ.symm_apply_apply])⟩
  -- a preserving diffeomorphism and its reduction
  have hred : ∀ t u, smoothTransition t = u →
      (PointStateSpace.IsMappingClassOperator p A P (F u) (hFo u) n T ↔
        PointStateSpace.IsMappingClassOperator p A P (G t) (hGo t) n T) := by
    rintro t _ rfl
    refine operator_iff_of_diffeotopy _ (hFP _) _ (hGP t) (fun s => D t s)
      (hD.comp (((contMDiff_const (c := t)).prodMk_space contMDiff_fst).prodMk contMDiff_snd))
      (hD₀ t) (fun x => ((D t 1).apply_symm_apply _).symm) (fun q => ?_) p A n T
    set u := smoothTransition t
    have hmove : ∀ i, ∀ (τ : ℝ), ∀ v ∈ Icc (-1 : ℝ) 1,
        D t (CGP.isotopyTime τ) (P.interval i v) =
          P.interval i (v + BandedPoints.slideTime τ * (ψ i (u, v) - v)) :=
      fun i τ v hv => hDγ i t _ v hv
    constructor
    · intro h
      obtain ⟨i', k, v, hv, hx⟩ := BandedPoints.mem_cableSet_iff.1 h
      obtain ⟨i, rfl⟩ := σ.surjective i'
      have hk := Skein.cableStrand_congr (hσ i) (k := k) (k' := finCongr (hσ i) k) rfl v
      have hmem := Skein.cableStrand_mem_Icc k hv
      refine ⟨i, σ i, finCongr (hσ i) k, v, hv, _, hψmem (σ i) u _ hmem, ?_, ?_⟩
      · have h := hFψ (σ i) u _ hmem
        rw [σ.symm_apply_apply] at h
        rw [← hk]
        exact h
      · rw [← hk, ← hmove _ _ _ hmem]
        exact ((Equiv.eq_symm_apply (D t _).toEquiv).1 hx).symm
    · rintro ⟨i, i', k, v, hv, a, ha, he, hq⟩
      have hmem := Skein.cableStrand_mem_Icc k hv
      have h := hFψ (σ i) u _ hmem
      rw [σ.symm_apply_apply] at h
      obtain ⟨rfl, rfl⟩ := P.interval_injective i' (σ i) a ha _ (hψmem (σ i) u _ hmem)
        (he.symm.trans h)
      rw [hq, ← hmove _ _ _ hmem, Diffeomorph.symm_apply_apply]
      refine BandedPoints.mem_cableSet_iff.2 ⟨σ i, finCongr (hσ i).symm k, v, hv, ?_⟩
      exact congrArg (P.interval (σ i)) (Skein.cableStrand_congr (hσ i).symm rfl v).symm
  -- the isotopy keeping the parametrisations
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × S.surface.carrier => G q.1 q.2 :=
    hDsymm.comp ((contMDiff_fst.prodMk_space (contMDiff_const (c := (1 : ℝ)))).prodMk
      (hF.comp ((smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  have hiso : PointStateSpace.IsMappingClassOperator p A P (G 1) (hGo 1) n T ↔
      PointStateSpace.IsMappingClassOperator p A P (G 0) (hGo 0) n T := by
    refine operator_iff_of_diffeotopy _ (hGP 1).isPreserved _ (hGP 0)
      (fun t => (G 0).symm.trans (G t))
      (hG.comp (contMDiff_fst.prodMk ((G 0).symm.contMDiff.comp contMDiff_snd)))
      (fun x => (G 0).apply_symm_apply x)
      (fun x => (congrArg (G 1) ((G 0).symm_apply_apply x)).symm) (fun q => ?_) p A n T
    rw [(hGP 1).slidStrands_eq]
    exact ((hGP 0).apply_mem_cableSet_iff _).trans ((hGP _).symm.apply_mem_cableSet_iff _)
  exact (hred 0 0 (smoothTransition.zero_of_nonpos le_rfl)).trans
    (hiso.symm.trans (hred 1 1 (smoothTransition.one_of_one_le le_rfl)).symm)

end StatementNotions
