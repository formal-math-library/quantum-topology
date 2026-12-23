import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.GlueAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.OpenImage
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.Push
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.TubeCut
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.LevelDisc

/-!
# Dehn's lemma for a disc nonsingular near its boundary

Where handles can be straightened, a singular disc whose outer annulus is embedded, tame and apart
from the rest of the disc has the same rim as an embedded one: the disc is pushed into the
interior off a thin solid torus about the middle circle of the annulus, a neighbourhood of it is
made smooth, and the disc which the loop theorem gives on the torus is joined to the rim along the
torus and the annulus.

## Main results

* `Canon.DehnLemma.exists_pushed_disc`
* `Canon.DehnLemma.exists_tube_equation`
* `Canon.DehnLemma.exists_disc_on_torus`
* `Canon.DehnLemma.exists_isEmbedding_of_nonsingular_annulus`
-/

noncomputable section

open Set Metric Filter Topology
open TopologicalSpace (Opens)
open scoped Manifold ContDiff unitInterval

namespace Canon.DehnLemma

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev D2 : Set E2 := closedBall 0 1
private abbrev S1 : Set E2 := sphere 0 1

variable {M : Type*} [TopologicalSpace M]

/-- The inner part of a disc with an interior collar is pushed into the interior within an open
set that holds it. -/
theorem exists_pushed_disc (hM : IsTopologicalManifoldWithBoundary 3 M) (f : C(D2, M)) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t)
    (hcollar : ∀ x : D2, s ≤ ‖(x : E2)‖ → ‖(x : E2)‖ ≤ t → f x ∈ manifoldInterior 3 M)
    {V : Set M} (hV : IsOpen V) (hfV : ∀ x : D2, ‖(x : E2)‖ ≤ s → f x ∈ V) :
    ∃ F : C(D2, M), (∀ x : D2, s < ‖(x : E2)‖ → F x = f x) ∧
      (∀ x : D2, ‖(x : E2)‖ ≤ t → F x ∈ manifoldInterior 3 M) ∧
      ∀ x : D2, ‖(x : E2)‖ ≤ s → F x ∈ V := by
  classical
  let Z := {x : D2 | ‖(x : E2)‖ ≤ s}
  have hZ : IsClosed Z := isClosed_le (by fun_prop) continuous_const
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace Z := isCompact_iff_compactSpace.1 hZ.isCompact
  obtain ⟨g, hgf, hg⟩ := exists_map_manifoldInterior hM
    (f.comp ⟨fun x : Z ↦ (x : D2), continuous_subtype_val⟩)
    (L := {x : Z | ‖((x : D2) : E2)‖ = s})
    (isClosed_eq (by fun_prop) continuous_const)
    (fun x hx ↦ hcollar x (le_of_eq hx.symm) ((le_of_eq hx).trans hst)) hV fun x ↦ hfV x x.2
  have hm : ∀ x : E2, 0 < max s ‖x‖ := fun x ↦ lt_max_of_lt_left hs
  have hret : ∀ x : D2, ‖(s / max s ‖(x : E2)‖) • (x : E2)‖ ≤ s := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hs (hm _)).le, div_mul_eq_mul_div,
      div_le_iff₀ (hm _)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le
  have hretD : ∀ x : D2, ‖(s / max s ‖(x : E2)‖) • (x : E2)‖ ≤ 1 := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (div_pos hs (hm _)).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (hm _)).2 (le_max_left _ _))).trans
      (mem_closedBall_zero_iff.1 x.2)
  let ret : C(D2, Z) := ⟨fun x ↦ ⟨⟨_, mem_closedBall_zero_iff.2 (hretD x)⟩, hret x⟩,
    ((((continuous_const.div (continuous_const.max continuous_subtype_val.norm)
      fun x ↦ (hm _).ne').smul continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  have hretv : ∀ x (hx : x ∈ Z), ret x = ⟨x, hx⟩ := fun x hx ↦ by
    refine Subtype.ext (Subtype.ext ?_)
    show (s / max s ‖(x : E2)‖) • (x : E2) = x
    rw [max_eq_left hx, div_self hs.ne', one_smul]
  let F : D2 → M := fun x ↦ if ‖(x : E2)‖ ≤ s then g (ret x) else f x
  have hF : Continuous F := by
    refine continuous_if_le (f := fun x : D2 ↦ ‖(x : E2)‖) (g := fun _ ↦ s) (by fun_prop)
      continuous_const (g.comp ret).continuous.continuousOn f.continuous.continuousOn fun x hx ↦ ?_
    rw [hretv x hx.le]
    exact hgf hx
  refine ⟨⟨F, hF⟩, fun x hx ↦ if_neg hx.not_ge, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases h : ‖(x : E2)‖ ≤ s
    · rw [ContinuousMap.coe_mk, show F x = _ from if_pos h]
      exact (hg _).1
    · rw [ContinuousMap.coe_mk, show F x = _ from if_neg h]
      exact hcollar x (not_le.1 h).le hx
  · rw [ContinuousMap.coe_mk, show F x = _ from if_pos hx]
    exact (hg _).2

/-- An open piece of a manifold with coordinates about a round torus carries a smooth equation of
the torus, regular and negative only inside it. -/
theorem exists_tube_equation {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {O : Opens E3} {V : Opens O} {g : V → N}
    (hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g) (hgi : Function.Injective g) {ρ ε : ℝ} (hε : 0 < ε)
    (hερ : ε < ρ) (hax : ∀ p ∈ O, 0 < axisDist p)
    (hcpt : IsCompact {p | torusEq ρ (2 * ε) p ≤ 0})
    (hKmem : ∀ p, torusEq ρ (2 * ε) p ≤ 0 → ∃ v : V, ((v : O) : E3) = p) :
    ∃ Hf : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Hf ∧
      (∀ w, Hf w = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Hf w ≠ 0) ∧
      (∀ w, Hf w = 0 ↔ ∃ v, g v = w ∧ torusEq ρ ε ((v : O) : E3) = 0) ∧
      ∀ w, (∀ v, g v = w → 0 ≤ torusEq ρ ε ((v : O) : E3)) → 0 ≤ Hf w := by
  classical
  let i : V → E3 := fun v ↦ (v : O)
  have hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i := fun v ↦
    (V.isLocalDiffeomorph_val v).comp (K := 𝓡 3) (P := E3) (O.isLocalDiffeomorph_val v)
  let Hf : N → ℝ := Function.extend g (tubeCut ρ ε ∘ i) fun _ ↦ expNegInvGlue 1
  have hHg : ∀ v, Hf (g v) = tubeCut ρ ε (i v) := fun v ↦ hgi.extend_apply _ _ v
  have hHoff : ∀ w, w ∉ range g → Hf w = expNegInvGlue 1 := fun w hw ↦
    Function.extend_apply' _ _ _ hw
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Hf := fun w ↦ by
    by_cases hw : w ∈ range g
    · obtain ⟨v, rfl⟩ := hw
      have hcut : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (tubeCut ρ ε ∘ i) v :=
        (contDiffAt_tubeCut (hax _ (v : O).2)).contMDiffAt.comp v (hi v).contMDiffAt
      have hv : (hg v).localInverse (g v) = v :=
        (hg v).localInverse_left_inv (hg v).localInverse_mem_target
      refine ((hv.symm ▸ hcut : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (tubeCut ρ ε ∘ i)
        ((hg v).localInverse (g v))).comp (g v) (hg v).localInverse_contMDiffAt
        ).congr_of_eventuallyEq ?_
      filter_upwards [(hg v).localInverse_eventuallyEq_right] with z hz
      exact (congrArg Hf hz).symm.trans (hHg _)
    · let T : Set N := g '' ((fun v ↦ i v) ⁻¹' {p | torusEq ρ (2 * ε) p ≤ 0})
      have hT : IsClosed T := by
        refine IsCompact.isClosed (IsCompact.image ?_ hg.contMDiff.continuous)
        exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).isInducing.isCompact_preimage'
          hcpt fun p hp ↦ hKmem p hp
      refine (contMDiffAt_const (c := expNegInvGlue 1)).congr_of_eventuallyEq ?_
      filter_upwards [hT.isOpen_compl.mem_nhds fun h ↦ hw (image_subset_range _ _ h)] with z hz
      by_cases hzr : z ∈ range g
      · obtain ⟨v, rfl⟩ := hzr
        rw [hHg]
        refine tubeCut_of_le hε ?_
        have := not_le.1 fun h : torusEq ρ (2 * ε) (i v) ≤ 0 ↦ hz (mem_image_of_mem g h)
        unfold torusEq at this ⊢
        nlinarith
      · exact hHoff z hzr
  have hlev : ∀ w, Hf w = 0 → ∃ v, g v = w ∧ torusEq ρ ε (i v) = 0 := fun w hw ↦ by
    by_cases hwr : w ∈ range g
    · obtain ⟨v, rfl⟩ := hwr
      exact ⟨v, rfl, (tubeCut_eq_zero_iff hε).1 ((hHg v).symm.trans hw)⟩
    · exact absurd ((hHoff w hwr).symm.trans hw) (expNegInvGlue.pos_of_pos one_pos).ne'
  refine ⟨Hf, hHs, ?_, fun w ↦ ⟨hlev w, ?_⟩, fun w hw ↦ ?_⟩
  · intro w hw h0
    obtain ⟨v, rfl, hv⟩ := hlev w hw
    apply fderiv_tubeCut_ne_zero hε hερ hv
    have hv' : (hi v).localInverse (i v) = v :=
      (hi v).localInverse_left_inv (hi v).localInverse_mem_target
    have hcomp : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (g ∘ (hi v).localInverse) (i v) :=
      (hg.contMDiff _).comp (i v) (hi v).localInverse_contMDiffAt
    have heq : tubeCut ρ ε =ᶠ[𝓝 (i v)] Hf ∘ g ∘ (hi v).localInverse := by
      filter_upwards [(hi v).localInverse_eventuallyEq_right] with z hz
      exact ((hHg _).trans (congrArg (tubeCut ρ ε) hz)).symm
    rw [← mfderiv_eq_fderiv, heq.mfderiv_eq, mfderiv_comp (i v)
      ((hHs _).mdifferentiableAt (by simp)) (hcomp.mdifferentiableAt (by simp))]
    have key : ∀ z, z = v → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Hf (g z) = 0 := by
      rintro z rfl
      exact h0
    erw [key _ hv']
    exact ContinuousLinearMap.zero_comp _
  · rintro ⟨v, rfl, hv⟩
    rwa [hHg, tubeCut_eq_zero_iff hε]
  · by_cases hwr : w ∈ range g
    · obtain ⟨v, rfl⟩ := hwr
      rw [hHg, tubeCut_nonneg_iff hε]
      exact hw v rfl
    · exact (hHoff w hwr).symm ▸ expNegInvGlue.nonneg 1

/-- In coordinates about a round torus, a singular disc which keeps outside the torus and has
the inner equator as rim gives an embedded disc with the outer equator as rim, off a closed set
that meets the torus in the outer equator only, save on the rim. -/
theorem exists_disc_on_torus (H : ∀ k ≤ 3, Smoothing.HandleStraightens k) [T2Space M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) {O : Opens E3} {j : E3 → M}
    (hjc : ContinuousOn j O) (hji : InjOn j O) {ρ ε : ℝ} (hε : 0 < ε) (hερ : ε < ρ)
    (hcpt : IsCompact {p | torusEq ρ (2 * ε) p ≤ 0}) (hsub : {p | torusEq ρ (2 * ε) p ≤ 0} ⊆ O)
    (hax : ∀ p ∈ O, 0 < axisDist p) {Bg : Set M} (hBg : IsClosed Bg)
    (houter : ∀ p, torusEq ρ ε p = 0 → (j p ∈ Bg ↔ p 2 = 0 ∧ ρ < axisDist p))
    (F : C(D2, M)) (hFi : ∀ x, F x ∈ manifoldInterior 3 M) (hFBg : ∀ x, F x ∉ Bg)
    (hFtube : ∀ x, ∀ p ∈ O, torusEq ρ ε p < 0 → j p ≠ F x)
    (hFrim : ∀ u : S1, F ⟨u, sphere_subset_closedBall u.2⟩ = j (roundPoint (ρ - ε) 0 u)) :
    ∃ g : D2 → M, Continuous g ∧ Function.Injective g ∧
      (∀ u : S1, g ⟨u, sphere_subset_closedBall u.2⟩ = j (roundPoint (ρ + ε) 0 u)) ∧
      ∀ x, g x ∈ Bg → ‖(x : E2)‖ = 1 := by
  classical
  have hmono : ∀ p, torusEq ρ ε p ≤ 0 → torusEq ρ (2 * ε) p ≤ 0 := fun p hp ↦ by
    unfold torusEq at hp ⊢
    nlinarith
  -- a smooth neighbourhood of the singular disc
  have hjo : IsOpenEmbedding fun x : O ↦ j x := hM.isOpenEmbedding_of_injective hjc hji
  obtain ⟨W, cs, hmfd, hCW, V, g, hKV, hgj, hg⟩ :=
    Smoothing.exists_smoothNeighbourhood H hjo
      (K := Subtype.val ⁻¹' {p | torusEq ρ (2 * ε) p ≤ 0})
      (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hcpt
        (by simpa using hsub))
      (C := range F) (isCompact_range F.continuous) (by rintro _ ⟨x, rfl⟩; exact hFi x)
  have hgi : Function.Injective g := fun a b h ↦ Subtype.ext (hjo.injective
    ((hgj a).symm.trans ((congrArg Subtype.val h).trans (hgj b))))
  have hge : IsOpenEmbedding g :=
    .of_continuous_injective_isOpenMap hg.contMDiff.continuous hgi hg.isOpenMap
  let i : V → E3 := fun v ↦ (v : O)
  have hKmem : ∀ p, torusEq ρ (2 * ε) p ≤ 0 → ∃ v : V, i v = p := fun p hp ↦
    ⟨⟨⟨p, hsub hp⟩, hKV hp⟩, rfl⟩
  obtain ⟨Hf, hHs, hreg, hlev, hnn⟩ := exists_tube_equation hg hgi hε hερ hax hcpt hKmem
  let Wset : Set W := {w | (w : M) ∉ Bg}
  have hWset : IsOpen Wset := (hBg.preimage continuous_subtype_val).isOpen_compl
  -- the level is the torus less its outer equator
  let lev := {w : W // w ∈ Wset ∧ Hf w = 0}
  have hmemg : ∀ w : lev, (w : W) ∈ range g := fun w ↦
    ((hlev _).1 w.2.2).imp fun _ h ↦ h.1
  let Λ : C(lev, openAnnulus ρ ε) := ⟨fun w ↦ ⟨i (hge.isEmbedding.toHomeomorph.symm
      ⟨w, hmemg w⟩), by
    set v := hge.isEmbedding.toHomeomorph.symm ⟨w, hmemg w⟩
    have hv : g v = w :=
      congrArg Subtype.val (hge.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmemg w⟩)
    obtain ⟨v', hv', h0⟩ := (hlev _).1 w.2.2
    obtain rfl : v' = v := hgi (hv'.trans hv.symm)
    exact ⟨h0, fun h ↦ w.2.1 (hv ▸ (hgj v).symm ▸ (houter _ h0).2 h)⟩⟩, by fun_prop⟩
  have hΘ : ∀ p : openAnnulus ρ ε, ∃ v : V, i v = p ∧ g v ∈ Wset ∧ Hf (g v) = 0 := fun p ↦ by
    obtain ⟨v, hv⟩ := hKmem p (hmono p p.2.1.le)
    exact ⟨v, hv, fun (h : (g v : M) ∈ Bg) ↦
      p.2.2 ((houter p p.2.1).1 (by rwa [hgj v, show ((v : O) : E3) = p from hv] at h)),
      (hlev _).2 ⟨v, rfl, (congrArg (torusEq ρ ε) hv).trans p.2.1⟩⟩
  choose vp hvp hvW hvH using hΘ
  have hvc : Continuous vp :=
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).continuous_iff.2 (by
      simpa only [Function.comp_def, ← show ∀ v : V, i v = ((v : O) : E3) from fun _ ↦ rfl, hvp]
        using continuous_subtype_val)
  let Θ : C(openAnnulus ρ ε, lev) :=
    ⟨fun p ↦ ⟨g (vp p), hvW p, hvH p⟩, (hg.contMDiff.continuous.comp hvc).subtype_mk _⟩
  have hii : Function.Injective i := Subtype.val_injective.comp Subtype.val_injective
  have hΘΛ : ∀ w, Θ (Λ w) = w := fun w ↦ Subtype.ext (by
    show g (vp (Λ w)) = w
    rw [hii (hvp (Λ w))]
    exact congrArg Subtype.val (hge.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmemg w⟩))
  have hΛΘ : ∀ p, Λ (Θ p) = p := fun p ↦ Subtype.ext (by
    have : hge.isEmbedding.toHomeomorph.symm ⟨g (vp p), mem_range_self _⟩ = vp p :=
      hge.isEmbedding.toHomeomorph.symm_apply_apply _
    exact (congrArg i this).trans (hvp p))
  have hval : ∀ w : lev, j (Λ w) = (w : W) := fun w ↦ (hgj _).symm.trans
    (congrArg (fun w : range g ↦ ((w : W) : M))
      (hge.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hmemg w⟩))
  have hΘv : ∀ p, ((Θ p : W) : M) = j p := fun p ↦ (hgj _).trans (congrArg j (hvp p))
  clear_value Λ Θ
  -- the singular disc in the level's outer side
  let FW : E2 → W := fun x ↦ if hx : x ∈ D2 then ⟨F ⟨x, hx⟩, hCW (mem_range_self _)⟩ else
    ⟨F ⟨0, mem_closedBall_self zero_le_one⟩, hCW (mem_range_self _)⟩
  have hFWv : ∀ x (hx : x ∈ D2), (FW x : M) = F ⟨x, hx⟩ := fun x hx ↦ by
    simp [FW, mem_closedBall_zero_iff.1 hx]
  have hFWc : ContinuousOn FW D2 := continuousOn_iff_continuous_domRestrict.2
    (IsEmbedding.subtypeVal.continuous_iff.2 (by
      rw [show Subtype.val ∘ D2.domRestrict FW = F from funext fun x ↦ hFWv x x.2]
      exact F.continuous))
  have hFWm : MapsTo FW D2 {w | w ∈ Wset ∧ 0 ≤ Hf w} := fun x hx ↦ by
    exact ⟨fun h ↦ hFBg _ (hFWv x hx ▸ h), hnn _ fun v hv ↦ not_lt.1 fun hlt ↦
      hFtube _ _ (v : O).2 hlt (((hgj v).symm.trans (congrArg Subtype.val hv)).trans (hFWv x hx))⟩
  obtain ⟨O', _, φ, δ, -, hO'W, -, hφc, hφi, hφr, hφrim, -, -, hδ, hδn⟩ :=
    exists_smooth_levelDisc hWset hHs.contMDiffOn (fun w _ ↦ hreg w) hFWc hFWm
      (Θ.comp (longitude hε hερ))
      (fun u ↦ by
        refine Subtype.ext ?_
        rw [hFWv _ (sphere_subset_closedBall u.2), hFrim]
        exact hΘv _)
      (fun hn ↦ not_nullhomotopic_longitude hε hερ (by
        convert hn.comp_right Λ using 1
        ext1 u
        exact (hΛΘ _).symm))
  -- down to the outer equator along the torus
  have hδi : Function.Injective δ := fun a b h ↦ Subtype.ext
    (congrArg (fun p : D2 ↦ (p : E2)) (hφi ((hδ a).symm.trans
      ((congrArg Subtype.val h).trans (hδ b)))))
  obtain ⟨B, hBc, hBi, hB0, hB1, hBt⟩ := exists_annulus_on_torus hε hερ (Λ.comp δ)
    (fun a b h ↦ hδi ((hΘΛ _).symm.trans ((congrArg Θ h).trans (hΘΛ _)))) fun hn ↦ hδn (by
      convert hn.comp_right Θ using 1
      ext1 u
      exact (hΘΛ _).symm)
  have hBO : ∀ x, B x ∈ O := fun x ↦ hsub (hmono _ (hBt x).1.le)
  have hrimeq : (fun x : D2 ↦ (φ x : M)) '' {p | ‖(p : E2)‖ = 1} =
      (fun x ↦ j (B x)) '' {x | x.2 = 1} := by
    rw [show (fun x ↦ j (B x)) '' {x | x.2 = 1} = j '' (B '' {x | x.2 = 1}) from
      (image_image j B _).symm, hB1, ← range_comp]
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, (hval (δ ⟨p, mem_sphere_zero_iff_norm.2 hp⟩)).trans
        (congrArg Subtype.val (hδ ⟨p, mem_sphere_zero_iff_norm.2 hp⟩))⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨u, sphere_subset_closedBall u.2⟩, mem_sphere_zero_iff_norm.1 u.2,
        ((hval (δ u)).trans (congrArg Subtype.val (hδ u))).symm⟩
  obtain ⟨g', hg'c, hg'i, hg'r, hg'0⟩ := exists_disc_union_annulus
    (φ := fun x ↦ (φ x : M)) (continuous_subtype_val.comp hφc)
    (Subtype.val_injective.comp hφi) (B := fun x ↦ j (B x)) (hjc.comp_continuous hBc hBO)
    (fun a b h ↦ hBi (hji (hBO a) (hBO b) h)) hrimeq (by
      rintro _ ⟨⟨p, rfl⟩, x, hx⟩
      obtain ⟨v, hv⟩ := hKmem _ (hmono _ (hBt x).1.le)
      have hgv : g v = φ p := Subtype.ext ((hgj v).trans ((congrArg j hv).trans hx))
      have h0 : Hf (φ p) = 0 := (hlev _).2 ⟨v, hgv, (congrArg (torusEq ρ ε) hv).trans (hBt x).1⟩
      exact hrimeq.subset (mem_image_of_mem _ ((hφrim p).1 h0)))
  refine ⟨g', hg'c, hg'i, fun u ↦ (hg'0 u).trans (congrArg j (hB0 u)), fun x hx ↦ ?_⟩
  rcases hg'r.subset ⟨x, rfl⟩ with ⟨p, hp⟩ | ⟨b, hb⟩
  · exact absurd ((congrArg (· ∈ Bg) hp).mpr hx) (hO'W (hφr.le (mem_range_self p)).1)
  · have hb0 : b.2 = 0 := (hBt b).2 ((houter _ (hBt b).1).1 ((congrArg (· ∈ Bg) hb).mpr hx))
    obtain ⟨u, t⟩ := b
    obtain rfl : t = 0 := hb0
    have : x = ⟨u, sphere_subset_closedBall u.2⟩ := hg'i (hb.symm.trans (hg'0 u).symm)
    rw [this]
    exact mem_sphere_zero_iff_norm.1 u.2

/-- Dehn's lemma for a disc nonsingular near its boundary, where handles can be straightened. -/
theorem exists_isEmbedding_of_nonsingular_annulus (H : ∀ k ≤ 3, Smoothing.HandleStraightens k)
    (hM : IsTopologicalManifoldWithBoundary 3 M) (f : C(D2, M)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {A : Set D2} (hA : A = {x : D2 | r ≤ ‖(x : E2)‖}) (hinj : InjOn f A)
    (hpre : f ⁻¹' (f '' A) = A)
    (htame : ∃ h : A × Icc (-1 : ℝ) 1 → M,
      IsEmbedding h ∧ ∀ a : A, h (a, ⟨0, by norm_num⟩) = f a) :
    ∃ g : D2 → M, IsEmbedding g ∧ ∀ x : D2, ‖(x : E2)‖ = 1 → g x = f x := by
  classical
  have := hM.t2Space
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hcore : ∀ a b : D2, r ≤ ‖(a : E2)‖ → f a = f b → a = b := fun a b ha h ↦ by
    have haA : a ∈ A := hA ▸ ha
    exact hinj haA (hpre.le ⟨a, haA, h⟩) h
  obtain ⟨h, hh, hh0⟩ := htame
  let u₀ : E2 := EuclideanSpace.single 0 1
  obtain ⟨j, hjc, hji, hjf, hjeq⟩ := exists_annulus_coordinates hA hh hh0
    ⟨⟨u₀, by simp [u₀]⟩, hA.symm.le (show r ≤ ‖u₀‖ by simp [u₀, hr1.le])⟩
  have hji' : ∀ x : D2, r < ‖(x : E2)‖ → ‖(x : E2)‖ < 1 → f x ∈ manifoldInterior 3 M :=
    fun x h1 h2 ↦ by
      rw [← hjf x h1 h2]
      exact (hM.isOpen_image (annulusSlab r).isOpen hjc hji).2
        (mem_image_of_mem j ⟨by rwa [axisDist_flat], by rwa [axisDist_flat], by simp [flat]⟩)
  -- the middle circle, and an inner disc short of it
  obtain ⟨ρ, hrρ, hρ1⟩ := exists_between hr1
  obtain ⟨s, hrs, hsρ⟩ := exists_between hrρ
  have hcl : ∀ t : ℝ, IsClosed {x : D2 | ‖(x : E2)‖ ≤ t} ∧ IsClosed {x : D2 | t ≤ ‖(x : E2)‖} :=
    fun t ↦ ⟨isClosed_le (by fun_prop) continuous_const,
      isClosed_le continuous_const (by fun_prop)⟩
  set Ω : Set E3 := annulusSlab r ∩ j ⁻¹' (f '' {x | ‖(x : E2)‖ ≤ s})ᶜ
  have hΩ : IsOpen Ω := hjc.isOpen_inter_preimage (annulusSlab r).isOpen
    ((hcl s).1.isCompact.image f.continuous).isClosed.isOpen_compl
  obtain ⟨ε, hε, hερ, hεη, hcpt, hsub⟩ := exists_thin_tube (hr.trans hrρ) hΩ (fun x hx ↦ by
      have hx' : flat x ∈ annulusSlab r :=
        ⟨by rwa [axisDist_flat, hx], by rwa [axisDist_flat, hx], by simp [flat]⟩
      refine ⟨hx', fun ⟨y, hy, he⟩ ↦ ?_⟩
      have hxD : x ∈ D2 := mem_closedBall_zero_iff.2 (by linarith)
      have : (⟨x, hxD⟩ : D2) = y := hcore _ _ (by simp [hx, hrρ.le]) (by
        rw [he]
        exact (hjf ⟨x, hxD⟩ (by simp [hx, hrρ]) (by simp [hx, hρ1])).symm)
      subst this
      simp [hx, not_le.2 hsρ] at hy)
    (η := min (ρ - s) (1 - ρ) / 3) (by have := lt_min (sub_pos.2 hsρ) (sub_pos.2 hρ1); linarith)
  have hεs : 3 * ε < ρ - s := by have := min_le_left (ρ - s) (1 - ρ); linarith
  have hε1 : 3 * ε < 1 - ρ := by have := min_le_right (ρ - s) (1 - ρ); linarith
  set Bg : Set M := f '' {x | ρ + ε ≤ ‖(x : E2)‖}
  have hBg : IsClosed Bg := ((hcl _).2.isCompact.image f.continuous).isClosed
  set T : Set M := j '' {p | torusEq ρ (2 * ε) p ≤ 0}
  have hT : IsClosed T :=
    (hcpt.image_of_continuousOn (hjc.mono fun p hp ↦ (hsub hp).1)).isClosed
  obtain ⟨F₀, hF₀f, hF₀i, hF₀V⟩ := exists_pushed_disc hM f (t := ρ) (hr.trans hrs) hsρ.le
    (fun x h1 h2 ↦ hji' x (hrs.trans_le h1) (h2.trans_lt hρ1))
    (hT.union hBg).isOpen_compl (fun x hx ↦ by
      rintro (⟨p, hp, he⟩ | ⟨y, hy, he⟩)
      · exact (hsub hp).2 (he ▸ mem_image_of_mem f hx)
      · have := hcore y x (by linarith [show ρ + ε ≤ ‖(y : E2)‖ from hy]) he
        subst this
        linarith [show ρ + ε ≤ ‖(y : E2)‖ from hy, show ‖(y : E2)‖ ≤ s from hx])
  have hb : ∀ t : ℝ, 0 ≤ t → ∀ x : D2, ‖t • (x : E2)‖ ≤ t := fun t ht x ↦ by
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht (mem_closedBall_zero_iff.1 x.2)
  let scale : C(D2, D2) := ⟨fun x ↦ ⟨(ρ - ε) • (x : E2), mem_closedBall_zero_iff.2
    ((hb _ (by linarith) x).trans (by linarith))⟩, by fun_prop⟩
  have hscale : ∀ x, ‖(scale x : E2)‖ ≤ ρ - ε := fun x ↦ hb _ (by linarith) x
  have houter : ∀ p, torusEq ρ ε p = 0 → (j p ∈ Bg ↔ p 2 = 0 ∧ ρ < axisDist p) := by
    intro p hp
    have hpO : p ∈ annulusSlab r :=
      (hsub (show torusEq ρ (2 * ε) p ≤ 0 by unfold torusEq at hp ⊢; nlinarith)).1
    constructor
    · rintro ⟨y, hy, he⟩
      have hy' : ρ + ε ≤ ‖(y : E2)‖ := hy
      rw [hjeq p hpO y (by linarith) he.symm, axisDist_flat]
      exact ⟨by simp [flat], by linarith⟩
    · rintro ⟨hz, hax⟩
      have ha : axisDist p = ρ + ε := by
        unfold torusEq at hp
        rw [hz] at hp
        nlinarith
      have hpD : planeProj p ∈ D2 :=
        mem_closedBall_zero_iff.2 (norm_planeProj p ▸ hpO.2.1.le)
      refine ⟨⟨planeProj p, hpD⟩, (norm_planeProj p ▸ ha.ge : ρ + ε ≤ ‖planeProj p‖), ?_⟩
      rw [← hjf _ (by simp [norm_planeProj, hpO.1]) (by simp [norm_planeProj, hpO.2.1]),
        flat_planeProj hz]
  obtain ⟨g₁, hg₁c, hg₁i, hg₁0, hg₁Bg⟩ := exists_disc_on_torus H hM hjc hji hε hερ hcpt
    (fun p hp ↦ (hsub hp).1) (fun p hp ↦ hr.trans hp.1) hBg houter (F₀.comp scale)
    (fun x ↦ hF₀i _ ((hscale x).trans (by linarith))) (fun x h ↦ by
      by_cases hs' : ‖(scale x : E2)‖ ≤ s
      · exact hF₀V _ hs' (.inr h)
      · rw [ContinuousMap.comp_apply, hF₀f _ (not_le.1 hs')] at h
        obtain ⟨y, hy, he⟩ := h
        have := hcore y _ (by linarith [show ρ + ε ≤ ‖(y : E2)‖ from hy]) he
        subst this
        linarith [show ρ + ε ≤ ‖(scale x : E2)‖ from hy, hscale x])
    (fun x p hp hlt he ↦ by
      by_cases hs' : ‖(scale x : E2)‖ ≤ s
      · refine hF₀V _ hs' (.inl ⟨p, ?_, he⟩)
        show torusEq ρ (2 * ε) p ≤ 0
        unfold torusEq at hlt ⊢
        nlinarith
      · rw [ContinuousMap.comp_apply, hF₀f _ (not_le.1 hs')] at he
        rw [hjeq p hp _ (hrs.trans (not_le.1 hs')).le he] at hlt
        have := hscale x
        simp only [torusEq, axisDist_flat] at hlt
        simp [flat] at hlt
        nlinarith)
    (fun u ↦ by
      set v := scale ⟨u, sphere_subset_closedBall u.2⟩ with hv
      have hn : ‖(v : E2)‖ = ρ - ε := by
        simp [hv, scale, norm_smul, abs_of_nonneg (show (0 : ℝ) ≤ ρ - ε by linarith),
          mem_sphere_zero_iff_norm.1 u.2]
      rw [ContinuousMap.comp_apply, ← hv, hF₀f _ (by linarith),
        ← hjf _ (by linarith) (by linarith), ← flat_smul]
      simp [hv, scale])
  -- out to the rim along the annulus
  have hτ : ∀ t : I, ρ + ε ≤ (1 - (t : ℝ)) + t * (ρ + ε) ∧ (1 - (t : ℝ)) + t * (ρ + ε) ≤ 1 :=
    fun t ↦ ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  let out : S1 × I → D2 := fun q ↦ ⟨((1 - (q.2 : ℝ)) + q.2 * (ρ + ε)) • (q.1 : E2), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      Real.norm_of_nonneg (by linarith [(hτ q.2).1])]
    exact (hτ q.2).2⟩
  have hout : ∀ q, ‖(out q : E2)‖ = (1 - (q.2 : ℝ)) + q.2 * (ρ + ε) := fun q ↦ by
    simp only [out]
    rw [norm_smul, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      Real.norm_of_nonneg (by linarith [(hτ q.2).1])]
  have houti : Function.Injective out := fun a b he ↦ by
    have ht := congrArg (fun x : D2 ↦ ‖(x : E2)‖) he
    simp only [hout] at ht
    have h2 : a.2 = b.2 := Subtype.ext (by
      have : ((a.2 : ℝ) - b.2) * (ρ + ε - 1) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith)))
    refine Prod.ext (Subtype.ext ?_) h2
    have he' := congrArg Subtype.val he
    simp only [out, h2] at he'
    exact smul_right_injective E2 (by linarith [(hτ b.2).1] : (1 - (b.2 : ℝ)) + b.2 * (ρ + ε) ≠ 0)
      he'
  have hout1 : ∀ u : S1, j (roundPoint (ρ + ε) 0 u) = f (out (u, 1)) := fun u ↦ by
    rw [← flat_smul, ← hjf (out (u, 1)) (by rw [hout]; simp; linarith)
      (by rw [hout]; simp; linarith)]
    simp [out]
  obtain ⟨g, hgc, hgi, -, hg0⟩ := exists_disc_union_annulus (φ := g₁) hg₁c hg₁i
    (B := f ∘ out) (f.continuous.comp (by fun_prop))
    (fun a b he ↦ houti (hcore _ _ (by linarith [hout a, (hτ a.2).1]) he)) (by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, rfl⟩ : ∃ u : S1, x = ⟨u, sphere_subset_closedBall u.2⟩ :=
          ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
        exact ⟨(u, 1), rfl, ((hg₁0 u).trans (hout1 u)).symm⟩
      · rintro ⟨⟨u, t⟩, (rfl : t = 1), rfl⟩
        exact ⟨⟨u, sphere_subset_closedBall u.2⟩, mem_sphere_zero_iff_norm.1 u.2,
          (hg₁0 u).trans (hout1 u)⟩) (by
      rintro _ ⟨⟨x, rfl⟩, q, hq⟩
      have hx := hg₁Bg x ⟨out q, (hτ q.2).1.trans (hout q).ge, hq⟩
      obtain ⟨u, rfl⟩ : ∃ u : S1, x = ⟨u, sphere_subset_closedBall u.2⟩ :=
        ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
      exact ⟨(u, 1), rfl, ((hg₁0 u).trans (hout1 u)).symm⟩)
  refine ⟨g, (hgc.isClosedEmbedding hgi).isEmbedding, fun x hx ↦ ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : S1, x = ⟨u, sphere_subset_closedBall u.2⟩ :=
    ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
  rw [hg0, Function.comp_apply]
  congr 1
  exact Subtype.ext (by simp [out])

end Canon.DehnLemma
