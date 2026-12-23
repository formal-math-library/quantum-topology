/-
A diffeomorphism of a thickened surface that is isotopic to the identity and keeps the coupons of a
ribbon diagram climbing moves the diagram to an isotopic one.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Turned.Motion
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Turned.TubeMaps
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.Turned.UprightMotion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CompactIsotopy

/-!
# Diffeomorphisms that keep coupons climbing

Let a diffeomorphism `h` of `M × ℝ`, for an oriented surface `M`, be isotopic to the identity
between the heights `0` and `1`, and let it carry the coupons of a ribbon diagram over `M` to
climbing squares. On the way of the isotopy the coupons may turn over. But they can be contracted,
turned in small balls so that they go on climbing, turned back and expanded again. So the image of
the diagram under `h` is isotopic to the diagram.

## Main results

* `Links5.SurfaceSkein.exists_ribbonIsotopic_mapSpace`.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (IsIsotopicToIdIn)
open Published5 (RibbonIsotopic)

variable {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

omit [T2Space M] in
/-- The diffeomorphisms of an isotopy that starts at the identity keep the orientation. -/
theorem det3_spaceMapDeriv_isotopy_pos
    {Φ : ℝ → ((M × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ), 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)⟯ (M × ℝ))}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞
      (fun p : ℝ × M × ℝ => Φ p.1 p.2)) (h0 : ∀ x, Φ 0 x = x) (t : ℝ) (x : M × ℝ) :
    0 < det3 (spaceMapDeriv (Φ t) x (1, 0, 0)) (spaceMapDeriv (Φ t) x (0, 1, 0))
      (spaceMapDeriv (Φ t) x (0, 0, 1)) := by
  set P : ℝ → Prop := fun s => 0 < det3 (spaceMapDeriv (Φ s) x (1, 0, 0))
    (spaceMapDeriv (Φ s) x (0, 1, 0)) (spaceMapDeriv (Φ s) x (0, 0, 1)) with hP
  have hconst : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    set G : ℝ → M × ℝ → M × ℝ := fun s y => Φ s ((Φ s₀).symm y) with hG
    have hGs : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) ∞
        (fun z : ℝ × M × ℝ => G z.1 z.2) :=
      hΦ.comp (contMDiff_fst.prodMk ((Φ s₀).symm.contMDiff.comp contMDiff_snd))
    have h1 := eventually_det3_spaceMapDeriv_pos isOpen_univ hGs.contMDiffOn
      (mem_univ (s₀, Φ s₀ x)) (by
        have e : ∀ᶠ y in 𝓝 (Φ s₀ x), G s₀ y = y :=
          Filter.Eventually.of_forall fun y => (Φ s₀).apply_symm_apply y
        simp [spaceMapDeriv_of_eventually_eq_id e, det3])
    have h2 : Filter.Tendsto (fun s => (s, Φ s₀ x)) (𝓝 s₀) (𝓝 (s₀, Φ s₀ x)) :=
      (Continuous.prodMk_left (Φ s₀ x)).continuousAt
    filter_upwards [h2.eventually h1] with s hs
    have e (v : ℝ × ℝ × ℝ) : spaceMapDeriv (Φ s) x v =
        spaceMapCLM (G s) (Φ s₀ x) (spaceMapDeriv (Φ s₀) x v) := by
      have h3 := spaceMapDeriv_comp (Θ := Φ s₀) (Ψ := G s) (q := x)
        ((hGs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
        ((Φ s₀).contMDiff.mdifferentiableAt (by simp)) v
      rw [spaceMapCLM_apply, ← h3]
      simp only [hG, (Φ s₀).symm_apply_apply]
    have h4 := det3_map (spaceMapCLM (G s) (Φ s₀ x)) (spaceMapDeriv (Φ s₀) x (1, 0, 0))
      (spaceMapDeriv (Φ s₀) x (0, 1, 0)) (spaceMapDeriv (Φ s₀) x (0, 0, 1))
    rw [← e, ← e, ← e] at h4
    exact propext ((iff_of_eq (congrArg (0 < ·) h4)).trans (mul_pos_iff_of_pos_left hs))
  have h := hconst.apply_eq_of_preconnectedSpace t 0
  refine (show P t = P 0 from h).mpr ?_
  simp [hP, spaceMapDeriv_of_eventually_eq_id (Filter.Eventually.of_forall h0), det3]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens M) C}

/-- **Diffeomorphisms that keep coupons climbing.** A diffeomorphism of `M × ℝ` that is isotopic to
the identity between the heights `0` and `1` and carries the coupons of a ribbon diagram to climbing
squares moves the diagram to an isotopic one. -/
theorem exists_ribbonIsotopic_mapSpace (S : SurfaceDiagram (⊤ : Opens M) A B)
    {h : M × ℝ → M × ℝ}
    (hh : IsIsotopicToIdIn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (univ ×ˢ Ioo (0 : ℝ) 1) h)
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < (spaceDeriv (h ∘ S.plaque c) q (0, 1)).2.2) :
    ∃ E : SurfaceDiagram (⊤ : Opens M) A B, RibbonIsotopic S E ∧
      E.figure = S.figure.mapSpace h := by
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, L, hL, hLin, hLfix⟩ := hh
  have hΦdet := det3_spaceMapDeriv_isotopy_pos hΦ hΦ0
  obtain ⟨T, W, hW, hWflat, hT, hTflat, hTdet, hTinj, hTN⟩ := exists_stillTubes S.contMDiff_plaque
    S.plaque_immersion S.plaque_upward
    (fun c c' q hq q' hq' e => S.plaque_injective c c' q q' hq hq' e)
    (isOpen_univ.prod isOpen_Ioo (s := (univ : Set M)) (t := Ioo (0 : ℝ) 1))
    fun c q hq => ⟨mem_univ _, (S.plaque_mem c q hq).2⟩
  have hflat (q : ℝ × ℝ) : HasFDerivAt flatSquare ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
  have hflats : ContDiff ℝ ∞ flatSquare := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  -- the height after the isotopy, in the coordinates of a tube
  set f : Fin S.graph.coupons → ℝ → ℝ × ℝ × ℝ → ℝ := fun c σ v => (Φ σ (T c v)).2 with hf
  have hTd (c) {v} (hv : v ∈ W) :=
    ((hT c).contMDiffAt (hW.mem_nhds hv)).mdifferentiableAt (n := ∞) (by simp)
  have hfs (c : Fin S.graph.coupons) :
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => f c z.1 z.2) (univ ×ˢ W) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hΦ.comp_contMDiffOn
      (contDiff_fst.contMDiff.contMDiffOn.prodMk
        ((hT c).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2))))
  have hcrit (c : Fin S.graph.coupons) (σ : ℝ) (v) (hv : v ∈ W) : fderiv ℝ (f c σ) v ≠ 0 := by
    intro h0
    have hd := hTdet c v hv
    have h1 := det3_map (spaceMapCLM (Φ σ) (T c v)) (spaceDeriv (T c) v (1, 0, 0))
      (spaceDeriv (T c) v (0, 1, 0)) (spaceDeriv (T c) v (0, 0, 1))
    have h2 (w : ℝ × ℝ × ℝ) : (spaceMapCLM (Φ σ) (T c v) (spaceDeriv (T c) v w)).2.2 = 0 := by
      rw [← spaceDeriv_comp_space ((Φ σ).contMDiff.mdifferentiableAt (by simp)) (hTd c hv)]
      exact congrArg (fun l => l w) h0
    have h3 := mul_pos (hΦdet σ (T c v)) hd
    simp only [← spaceMapCLM_apply] at h3
    rw [← h1] at h3
    simp [det3, h2] at h3
  have hfd (c : Fin S.graph.coupons) (σ : ℝ) {v} (hv : v ∈ W) : DifferentiableAt ℝ (f c σ) v :=
    DifferentiableAt.comp (g := fun z : ℝ × ℝ × ℝ × ℝ => f c z.1 z.2) v
      (((hfs c).contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, hv⟩)).differentiableAt
        (by simp)) (hasFDerivAt_prodMk_right (𝕜 := ℝ) σ v).differentiableAt
  have hfup (c : Fin S.graph.coupons) (σ : ℝ) (q) (hq : q ∈ unitSquare) :
      fderiv ℝ (f c σ) (flatSquare q) (fderiv ℝ flatSquare q (0, 1)) =
        (spaceDeriv (Φ σ ∘ S.plaque c) q (0, 1)).2.2 := by
    have h1 : (fun p => (Φ σ (S.plaque c p)).2) = f c σ ∘ flatSquare :=
      funext fun p => by simp only [hf, Function.comp_apply, hTflat]
    show _ = fderiv ℝ (fun p => (Φ σ (S.plaque c p)).2) q (0, 1)
    rw [h1, fderiv_comp q (hfd c σ (hWflat q hq)) (hflat q).differentiableAt]
    rfl
  have hΦ0' : ⇑(Φ 0) = id := funext hΦ0
  choose k K hk hKc hKW hkid hk0 hk1 hkinj hkdet hkup using fun c =>
    exists_uprightMotion hW (hfs c) (hcrit c) hflats (fun q _ u v huv => by
        rw [(hflat q).fderiv] at huv
        simpa [Prod.ext_iff] using huv)
      (fun q _ q' _ hqq => by simpa [flatSquare, Prod.ext_iff] using hqq)
      (image_subset_iff.2 hWflat)
      (fun q hq => by rw [hfup c 0 q hq, hΦ0']; exact S.plaque_upward c q hq)
      fun q hq => by rw [hfup c 1 q hq]; exact hup c q hq
  obtain ⟨R, hR, hRT, hRout, hRinj, hRdet⟩ :=
    exists_tubeMaps hW hT hTdet hTinj hk hKc hKW hkid hkinj hkdet
  have hRt (t : ℝ) : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (R t) :=
    hR.comp (contMDiff_const.prodMk contMDiff_id)
  have hRid (t : ℝ) (ht : ∀ c, k c t = id) (x : M × ℝ) : R t x = x := by
    by_cases hx : ∀ c, x ∉ T c '' K c
    · exact hRout t x hx
    · push Not at hx
      obtain ⟨c, v, hv, rfl⟩ := hx
      rw [hRT t c v (hKW c hv), ht c, id]
  -- the whole motion
  set J : ℝ → M × ℝ → M × ℝ := fun t x => Φ (turnTime (moveTime t)) (R t x) with hJ
  have hJs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => J z.1 z.2) :=
    hΦ.comp (((contDiff_turnTime.comp contDiff_moveTime).contMDiff.comp contMDiff_fst).prodMk hR)
  have hJinj (t : ℝ) : Function.Injective (J t) := (Φ _).injective.comp (hRinj t)
  set Z : Set (M × ℝ) := L ∪ ⋃ c, T c '' K c with hZ
  have hZc : IsClosed Z := hL.isClosed.union (isClosed_iUnion_of_finite fun c =>
    ((hKc c).image_of_continuousOn ((hT c).continuousOn.mono (hKW c))).isClosed)
  have hZin : Z ⊆ univ ×ˢ Ioo (0 : ℝ) 1 := union_subset hLin (iUnion_subset fun c =>
    image_subset_iff.2 fun v hv => hTN c (hKW c hv))
  have hJfix (t : ℝ) (x : M × ℝ) (hx : x ∉ Z) : J t x = x := by
    simp only [hZ, mem_union, mem_iUnion, not_or, not_exists] at hx
    simp only [hJ, hRout t x hx.2, hLfix _ x hx.1]
  have h1 : J 1 = Φ 1 := funext fun x => by
    have hτ : moveTime 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [hJ, hτ, turnTime_one, hRid 1 hk1]
  refine (exists_ribbonIsotopyStep_of_motion S hJs (fun x => ?_)
    (fun t _ => (hJinj t).injOn) (fun t _ x _ _ hx => ⟨trivial, ?_⟩) (fun t _ top a _ => ?_)
    (fun t _ x _ => ?_) fun t _ c q hq => ?_).imp
      fun E hE => ⟨.rel _ _ (.inr hE.1), h1 ▸ hE.2⟩
  · have hτ : moveTime 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [hJ, hτ, turnTime_zero, hRid 0 hk0, hΦ0]
  · by_contra hout
    have h := hJinj t (hJfix t (J t x) fun hz => hout (hZin hz).2)
    rw [h] at hout
    exact hout hx
  · have hn : ((a.1.proj, level top) : M × ℝ) ∉ Z := fun h => by
      have h' := (hZin h).2
      cases top <;> simp [level] at h'
    filter_upwards [hZc.isOpen_compl.mem_nhds hn] with x hx using hJfix t x hx
  · have e (v : ℝ × ℝ × ℝ) : spaceMapDeriv (J t) x v =
        spaceMapCLM (Φ (turnTime (moveTime t))) (R t x) (spaceMapDeriv (R t) x v) :=
      spaceMapDeriv_comp ((Φ _).contMDiff.mdifferentiableAt (by simp))
        ((hRt t).mdifferentiableAt (by simp)) v
    rw [e, e, e, det3_map]
    exact mul_pos (hΦdet _ _) (hRdet t x)
  · have hJt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (J t) :=
      (Φ _).contMDiff.comp (hRt t)
    rw [← spaceMapCLM_apply, ← spaceDeriv_comp_space (hJt.mdifferentiableAt (by simp))
      ((S.contMDiff_plaque c).mdifferentiableAt (by simp))]
    have e : (fun p => (J t (S.plaque c p)).2) =ᶠ[𝓝 q]
        fun p => f c (turnTime (moveTime t)) (k c t (flatSquare p)) := by
      filter_upwards [hflats.continuous.continuousAt.preimage_mem_nhds
        (hW.mem_nhds (hWflat q hq))] with p hp
      simp only [hJ, hf, ← hTflat, hRT t c _ hp]
    show 0 < fderiv ℝ (fun p => (J t (S.plaque c p)).2) q (0, 1)
    rw [e.fderiv_eq]
    exact hkup c t q hq

end Links5.SurfaceSkein

end
