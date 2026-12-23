/-
The endgame for two caps whose classes make a simple loop.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BridgeEndgame
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LoopDescent
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LoopHomotopy
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Chain

/-!
# Two caps and a simple loop

A low arc and a high arc have middle corners of one foot, and their outer corners have one foot
too: the knot is the two arcs with a fall and a rise. If the projected arcs, put together, deform
off the crossing of the fall to a simple loop, then the knot is isotopic into the level.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_germ_loop`
* `Manifold3.SeifertIsotopy.IsBandPushed.isImprovable_of_arcClass_loop`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] {h : M → ℝ}
  {γ : ℝ → M} {Θ : ℝ → M → M} {α : ℕ} {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)}
  {ψ : C(ℝ × ℝ, Cover)} {c c' d d' T : ℝ} {η : I}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] in
/-- Two moments of one height less than a period apart have different feet. -/
theorem Thin.IsKnotFlow.levelProj_ne_of_lt (hΘ : IsKnotFlow h γ Θ c d)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) {u v : ℝ} (he : h (γ u) = h (γ v)) (huv : u < v)
    (hv : v < u + 1) : levelProj h Θ T (γ u) ≠ levelProj h Θ T (γ v) := fun hf => by
  obtain ⟨k, hk⟩ := hγi v u (hΘ.eq_of_levelProj_eq he.symm hf.symm)
  exact huv.ne' (eq_of_eq_add_int hk (by linarith) (by linarith))

namespace IsBandPushed

variable {hp : IsBandPushed h γ Θ a c d T Φ ψ c' d' η}

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [CompactSpace M] in
/-- When the outer corners have one foot, it is a crossing other than that of the middle ones. -/
theorem foot_mem_range_and_ne (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d) (hreg₀ : IsRegularLevel (h ∘ a) t₀)
    (hreg₁ : IsRegularLevel (h ∘ a) t₁) (hfin : (range γ ∩ h ⁻¹' {T}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {e p q e' p' q' : ℝ}
    {w w' : ℝ → ℝ × ℝ} (hlow : IsSideArc (h ∘ a) t₀ e p q w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e' p' q' w')
    {z₀ z₁ z₁' z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {L : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)}
    {H : Path.Homotopic.Quotient (hp.push z₁') (hp.push z₂)}
    (hL : hp.IsArcClass w z₀ z₁ L) (hH : hp.IsArcClass w' z₁' z₂ H)
    (hmid : hp.foot z₁' = hp.foot z₁) (hfoot : hp.foot z₀ = hp.foot z₂) :
    (hp.foot z₀ : M) ∈ range γ ∧ hp.foot z₁ ≠ hp.foot z₀ := by
  obtain ⟨μ, μ', A₀, A₁, B₁, A₂, B₂, B₃, hμ, hμ', hlow', hhigh', hA, hAB, hBA, hAB', -, -, -, -,
    -, -, hf₀, hf₁, -, -, hwin⟩ := exists_windows B hh hfin ht hc hd hknot hreg₀ hreg₁ hlow hhigh
      hL hH (congrArg Subtype.val hmid)
  obtain ⟨hB₂, -⟩ := hwin (congrArg Subtype.val hfoot)
  have hA₁t : h (γ A₁) = t₀ := by rw [← hμ A₁]; exact hlow'.apply_ends.1
  have hB₁t : h (γ B₁) = t₀ := by rw [← hμ B₁]; exact hlow'.apply_ends.2
  refine ⟨?_, fun he => ?_⟩
  · show levelProj h Θ T (a z₀) ∈ range γ
    rw [← hf₀]
    exact (hp.flow.levelProj_mem_range_iff hp.level
      (by rw [hA₁t]; exact ⟨hc, by linarith⟩)).2 (mem_range_self A₁)
  · refine hp.flow.levelProj_ne_of_lt (T := T) B.knot_injective (hA₁t.trans hB₁t.symm) hAB
      (by linarith) ?_
    rw [hf₀, hf₁]
    exact (congrArg Subtype.val he).symm

/-- **Two caps whose germs make a simple loop.** The middle corners have one foot and so have the
outer ones. The classes, continued by the germs and put together, are homotopic off the crossing
of the outer corners to a simple loop. Then the knot is isotopic into the level `T`. -/
theorem isImprovable_of_germ_loop (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d)
    (hT : 2 * T = t₀ + t₁) (hreg₀ : IsRegularLevel (h ∘ a) t₀)
    (hreg₁ : IsRegularLevel (h ∘ a) t₁) (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ} (hU : T ∈ U)
    {e p q e' p' q' : ℝ} {w w' : ℝ → ℝ × ℝ} (hlow : IsSideArc (h ∘ a) t₀ e p q w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e' p' q' w')
    {z₀ z₁ z₁' z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {pL : Path (hp.push z₀) (hp.push z₁)} {pH : Path (hp.push z₁') (hp.push z₂)}
    (hL : hp.IsArcClass w z₀ z₁ (Path.Homotopic.Quotient.mk pL))
    (hH : hp.IsArcClass w' z₁' z₂ (Path.Homotopic.Quotient.mk pH))
    (hmid : hp.foot z₁' = hp.foot z₁) (hfoot : hp.foot z₀ = hp.foot z₂)
    (x : Path (hp.foot z₀) (hp.foot z₂)) (hx : IsSimplePath x)
    (hPx : IsHomotopicOff {hp.foot z₀}
      ((((hp.germ z₀).trans (pL.map continuous_subtype_val)).trans (hp.germ z₁).symm).trans
        ((((hp.germ z₁').trans (pH.map continuous_subtype_val)).trans (hp.germ z₂).symm).cast
          hmid.symm rfl)) x) :
    IsImprovable h γ U := by
  set S := {y : {y : M // h y = T} | (y : M) ∈ range γ}
  have hfinT := hfin T hp.level
  obtain ⟨hmem, hne⟩ := foot_mem_range_and_ne B hh ht hc hd hreg₀ hreg₁ hfinT hknot hlow hhigh
    hL hH hmid hfoot
  obtain ⟨μ, μ', A₀, A₁, B₁, A₂, B₂, B₃, hμ, hμ', hlow', hhigh', hA, -, hBA, -, -, hfall, hA₀,
    hrise, hfall', -, hf₀, -, -, -, hwin⟩ := exists_windows B hh hfinT ht hc hd hknot hreg₀
      hreg₁ hlow hhigh hL hH (congrArg Subtype.val hmid)
  obtain ⟨hB₂, hB₃⟩ := hwin (congrArg Subtype.val hfoot)
  obtain ⟨pL', X, hpL, hX, hXoff⟩ := hL.exists_foot B hfinT fun y hy => hlow.arc.inside y hy
  obtain ⟨pH', X', hpH, hX', hXoff'⟩ := hH.exists_foot B hfinT fun y hy => hhigh.arc.inside y hy
  have hK : ({hp.foot z₀} : Set {y : M // h y = T}) ⊆ S := singleton_subset_iff.2 hmem
  -- the classes may be taken for the paths of their feet
  have hoffS : ∀ {a b : LevelOff h γ T} (r : Path a b), IsOffInside {hp.foot z₀}
      (r.map continuous_subtype_val) := fun r u _ _ hm => (r u).2 (hK hm)
  have hgerm : ∀ z, IsOffInside {hp.foot z₀} (hp.germ z) :=
    fun z s h0 _ hm => hp.germ_notMem z h0 (hK hm)
  have hpush : ∀ z, (hp.push z : {y : M // h y = T}) ∉ ({hp.foot z₀} : Set {y : M // h y = T}) :=
    fun z hm => (hp.push z).2 (hK hm)
  have hswap : ∀ {za zb : ↥(bandDomain (h ∘ a) c' d')} {r r' : Path (hp.push za) (hp.push zb)},
      r.Homotopic r' → IsHomotopicOff {hp.foot z₀}
        (((hp.germ za).trans (r.map continuous_subtype_val)).trans (hp.germ zb).symm)
        (((hp.germ za).trans (r'.map continuous_subtype_val)).trans (hp.germ zb).symm) :=
    fun {za zb r r'} hr => ((IsHomotopicOff.refl (hgerm za)).trans_congr
      (IsHomotopicOff.of_homotopic_map (P := {hp.foot z₀})
        (⟨Subtype.val, continuous_subtype_val⟩ : C(LevelOff h γ T, {y : M // h y = T}))
        (fun y hm => y.2 (hK hm)) hr) (hpush za)).trans_congr
      (.refl (hgerm zb).symm) (hpush zb)
  obtain ⟨F, hF⟩ := (((hXoff.mono hK).trans
      (hswap (Path.Homotopic.Quotient.exact hpL.symm))).trans_congr
    (((hXoff'.mono hK).trans (hswap (Path.Homotopic.Quotient.exact hpH.symm))).cast hmid.symm rfl)
    (fun hm => hne hm)).trans hPx
  set G : ℝ × ℝ → M := fun z =>
    (F (projIcc 0 1 zero_le_one z.1, projIcc 0 1 zero_le_one ((z.2 + 1) / 4)) : M)
  have hu : ∀ {r : ℝ}, r ∈ Icc (-1 : ℝ) 3 → (r + 1) / 4 ∈ Icc (0 : ℝ) 1 := fun hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hG0 : ∀ r : ℝ, G (0, r) =
      (X.trans (X'.cast hmid.symm rfl)) (projIcc 0 1 zero_le_one ((r + 1) / 4)) := fun r => by
    simp [G]
  have hG1 : ∀ r : ℝ, G (1, r) = x (projIcc 0 1 zero_le_one ((r + 1) / 4)) := fun r => by
    simp [G]
  have hP := isTurnPair_of_sideArc o B hh hreg₀ hreg₁ hp.flow hfin hμ hμ' hlow' hhigh' hc ht hd
    hp.level
  set W : ℝ → M := fun r => levelProj h Θ T (a (w r))
  set W' : ℝ → M := fun r => levelProj h Θ T (a (w' r))
  have hW0 : W (-1) = hp.foot z₀ := by rw [← X.source, hX 0]; norm_num [W]
  have hW1 : W' 1 = W (-1) := by rw [hW0, hfoot, ← X'.target, hX' 1]; norm_num [W']
  have hlev : ∀ y, h y = T → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0 := fun y hy =>
    (hp.flow.isBandFlow (t := T) (δ := (t₁ - t₀) / 2) (by linarith) (by linarith)
      (by linarith)).mfderiv_ne_zero hh hp.flow.smooth (by rw [hy, sub_self, abs_zero]; linarith)
  have hGl : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, r) = W r := fun r hr => by
    rw [hG0, projIcc_of_mem zero_le_one (hu ⟨hr.1, by linarith [hr.2]⟩), Path.trans_apply,
      dif_pos (show (r + 1) / 4 ≤ 1 / 2 by linarith [hr.2]), hX]
    show levelProj h Θ T (a (w _)) = levelProj h Θ T (a (w r))
    congr 3
    ring
  have hGr : ∀ r ∈ Icc (-1 : ℝ) 1, G (0, 2 + r) = W' r := fun r hr => by
    rw [hG0, projIcc_of_mem zero_le_one (hu ⟨by linarith [hr.1], by linarith [hr.2]⟩),
      Path.trans_apply]
    split_ifs with h2
    · obtain rfl : r = -1 := by linarith [hr.1, show (2 + r + 1) / 4 ≤ (1 / 2 : ℝ) from h2]
      rw [show (⟨2 * ((2 + -1 + 1) / 4 : ℝ), _⟩ : I) = 1 from Subtype.ext (by norm_num), X.target,
        ← hmid, ← X'.source, hX']
      norm_num [W']
    · rw [Path.cast_coe, hX']
      show levelProj h Θ T (a (w' _)) = levelProj h Θ T (a (w' r))
      congr 3
      ring
  have hGend : ∀ s ∈ Icc (0 : ℝ) 1, G (s, -1) = W (-1) ∧ G (s, 3) = W (-1) := fun s _ => by
    simp only [G]
    rw [projIcc_of_le_left zero_le_one (by norm_num : ((-1 : ℝ) + 1) / 4 ≤ 0),
      projIcc_of_right_le zero_le_one (by norm_num : (1 : ℝ) ≤ (3 + 1) / 4)]
    constructor
    · rw [show (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) = 0 from rfl, Path.Homotopy.source, hW0]
    · rw [show (⟨1, right_mem_Icc.2 zero_le_one⟩ : I) = 1 from rfl, Path.Homotopy.target, hW0,
        hfoot]
  have hGoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (-1 : ℝ) 3, G (s, r) ≠ W (-1) := fun s _ r hr => by
    intro hm
    refine hF _ _ ?_ ?_ (Subtype.ext (hm.trans hW0)) <;>
      rw [projIcc_of_mem zero_le_one (hu (Ioo_subset_Icc_self hr))]
    · exact show (0 : ℝ) < (r + 1) / 4 by linarith [hr.1]
    · exact show (r + 1) / 4 < (1 : ℝ) by linarith [hr.2]
  have hGinj : InjOn (fun r => G (1, r)) (Ico (-1) 3) := fun r hr r' hr' he => by
    simp only [hG1] at he
    have hlt : ∀ {s : ℝ}, s ∈ Ico (-1 : ℝ) 3 →
        projIcc 0 1 zero_le_one ((s + 1) / 4) ≠ (1 : I) := fun {s} hs h1 => by
      rw [projIcc_of_mem zero_le_one (hu (Ico_subset_Icc_self hs))] at h1
      have h2 : (s + 1) / 4 = (1 : ℝ) := congrArg Subtype.val h1
      linarith [hs.2]
    rcases hx _ _ (Subtype.ext he) with h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · rw [projIcc_of_mem zero_le_one (hu (Ico_subset_Icc_self hr)),
        projIcc_of_mem zero_le_one (hu (Ico_subset_Icc_self hr'))] at h1
      have h2 : (r + 1) / 4 = (r' + 1) / 4 := congrArg Subtype.val h1
      linarith
    · exact (hlt hr' h1).elim
    · exact (hlt hr h1).elim
  obtain ⟨D, Tw, ζ, H, hζ, hζ1, hDs, hper, hDt, hDv, hDinj, hTw, hTwt, hTw1, hTwend, hTwoff,
    hTwinj, hTwv, hTwl, hTwr, hH', hHt, hHl, hHr, hH1, hHend, hHoff⟩ :=
    exists_loop_family_of_homotopy (G := G) hh hlev hp.flow.smooth
      (hp.flow.isBandFlow (t := T) (δ := (t₁ - t₀) / 2) (by linarith) (by linarith) (by linarith))
      hP.smooth_low hP.smooth_high hP.level_low hP.level_high hP.regular_low hP.regular_high
      rfl hW1 (continuous_subtype_val.comp (F.continuous.comp (by fun_prop))).continuousOn
      (fun z _ => (F _).2) hGl hGr hGend hGoff hGinj
  obtain ⟨f, hf, hfT⟩ := exists_isotopic_level_of_loop_homotopy B.knot_smooth B.knot_period
      B.knot_injective B.knot_immersed hh hp.flow hfinT hP hc ht hd hT hA hBA hB₂ hB₃ hfall hA₀
      hrise hfall' hζ hζ1 hDs hper hDt hDv hDinj hTw hTwt hTw1 hTwend hTwoff hTwinj hTwv hTwl
      hTwr hH' hHt hHl hHr hH1 hHend hHoff
  exact ⟨f, hf, Or.inr ⟨T, hU, hfT⟩⟩

/-- **Two caps whose classes make a simple loop.** The product of the classes of a low and a high
arc at a common middle corner, continued by the germs of the outer corners, which have one foot,
is homotopic off their crossing to a simple loop. Then the knot is isotopic into the level `T`. -/
theorem isImprovable_of_arcClass_loop (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hc : c ≤ t₀) (hd : t₁ ≤ d)
    (hT : 2 * T = t₀ + t₁) (hreg₀ : IsRegularLevel (h ∘ a) t₀)
    (hreg₁ : IsRegularLevel (h ∘ a) t₁) (hfin : ∀ v ∈ Icc c d, (range γ ∩ h ⁻¹' {v}).Finite)
    (hknot : ∀ s, h (γ s) ∈ Icc t₀ t₁ → deriv (h ∘ γ) s ≠ 0) {U : Set ℝ} (hU : T ∈ U)
    {e p q e' p' q' : ℝ} {w w' : ℝ → ℝ × ℝ} (hlow : IsSideArc (h ∘ a) t₀ e p q w)
    (hhigh : IsSideArc (fun z => -(h ∘ a) z) (-t₁) e' p' q' w')
    {z₀ z₁ z₂ : ↥(bandDomain (h ∘ a) c' d')}
    {L : Path.Homotopic.Quotient (hp.push z₀) (hp.push z₁)}
    {H : Path.Homotopic.Quotient (hp.push z₁) (hp.push z₂)}
    (hL : hp.IsArcClass w z₀ z₁ L) (hH : hp.IsArcClass w' z₁ z₂ H)
    (P : Path (hp.push z₀) (hp.push z₂)) (hLH : L.trans H = Path.Homotopic.Quotient.mk P)
    (hfoot : hp.foot z₀ = hp.foot z₂) (x : Path (hp.foot z₀) (hp.foot z₂)) (hx : IsSimplePath x)
    (hPx : IsHomotopicOff {hp.foot z₀}
      (((hp.germ z₀).trans (P.map continuous_subtype_val)).trans (hp.germ z₂).symm) x) :
    IsImprovable h γ U := by
  set S := {y : {y : M // h y = T} | (y : M) ∈ range γ}
  obtain ⟨hmem, hne⟩ := foot_mem_range_and_ne B hh ht hc hd hreg₀ hreg₁ (hfin T hp.level) hknot
    hlow hhigh hL hH rfl hfoot
  induction L using Path.Homotopic.Quotient.ind with | mk pL =>
  induction H using Path.Homotopic.Quotient.ind with | mk pH =>
  have hi : ∀ {za zb : ↥(bandDomain (h ∘ a) c' d')} (r : Path (hp.push za) (hp.push zb)),
      IsOffInside S (((hp.germ za).trans (r.map continuous_subtype_val)).trans
        (hp.germ zb).symm) := fun {za zb} r =>
    ((show IsOffInside S (hp.germ za) from fun s h0 _ => hp.germ_notMem za h0).trans
      (show IsOffInside S (r.map continuous_subtype_val) from fun u _ _ hm => (r u).2 hm)
      fun hm => (hp.push za).2 hm).trans
      (show IsOffInside S (hp.germ zb) from fun s h0 _ => hp.germ_notMem zb h0).symm
      fun hm => (hp.push zb).2 hm
  refine isImprovable_of_germ_loop o B hh ht hc hd hT hreg₀ hreg₁ hfin hknot hU hlow hhigh hL hH
    rfl hfoot x hx ?_
  refine ((IsHomotopicOff.join_germs (K := S) (hp.germ z₀) (hp.germ z₁) (hp.germ z₂)
    (fun s h0 _ => hp.germ_notMem z₀ h0) (fun s h0 => hp.germ_notMem z₁ h0)
    (fun s h0 _ => hp.germ_notMem z₂ h0)
    (Path.Homotopic.Quotient.exact (by rw [Path.Homotopic.Quotient.mk_trans]; exact hLH))
    (.refl (hi pL)) (.refl (hi pH))).mono ?_).trans hPx
  rintro y (rfl : y = hp.foot z₀)
  exact ⟨hmem, hne.symm⟩

end IsBandPushed

end Manifold3.SeifertIsotopy
