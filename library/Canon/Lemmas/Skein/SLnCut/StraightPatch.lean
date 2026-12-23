import Canon.Lemmas.Skein.SLnCut.CoordFrame
import Canon.Lemmas.Skein.SLnCut.StraightenPath
import Canon.Lemmas.Skein.SLnCut.StrandSplice
import Canon.Lemmas.Skein.SLnCut.SweepVelocity
import Canon.Lemmas.Skein.SLnCut.SweepEvents

/-!
# Patches which make a crossing straight

Near a time at which a strand crosses the levels of a wall chart transversally, patches make it
straight and horizontal with upward framing.  The patches keep `x` monotone.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_straightPatch`: the patches.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

section Patch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n nC nE : ℕ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE}
  {t₀ ρ R : ℝ} {N : Set (S × ℝ)}

/-- A window of a strand is one for every smaller neighbourhood. -/
theorem IsStrandWindow.mono (h : IsStrandWindow c e κ t₀ ρ N) {N' : Set (S × ℝ)} (hN : N' ⊆ N) :
    IsStrandWindow c e κ t₀ ρ N' :=
  ⟨h.lt_half, h.inside, fun p hp => h.interior p (hN hp),
    fun κ' t ht hp => h.only κ' t ht (hN hp)⟩

variable [IsManifold I ∞ S] {G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Near a time the changed drawing is the patch, at a translated time, or the old drawing. -/
theorem IsStrandPatch.splice_cases (hG : IsStrandPatch c e κ t₀ ρ R N G)
    (hW : IsStrandWindow c e κ t₀ ρ N) (hp : IsWebParam n c e) (κ' : Fin nC ⊕ Fin nE) (t : ℝ) :
    (∃ a, κ' = κ ∧ t - a ∈ Ioo (-ρ) ρ ∧ t - a = strandOffset κ t₀ t ∧
      strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ'
        =ᶠ[𝓝 t] fun z => G (z - a)) ∨
    ((κ' = κ → ρ ≤ |strandOffset κ t₀ t|) ∧
      strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ'
        =ᶠ[𝓝 t] strandCurve c e κ') := by
  rw [strandCurve_splice]
  by_cases hκ : κ' = κ
  case neg => exact .inr ⟨fun h => absurd h hκ, by rw [if_neg hκ]⟩
  subst hκ
  rw [if_pos rfl]
  rcases lt_or_ge (|strandOffset κ' t₀ t|) ρ with h | h
  case inr => exact .inr ⟨fun _ => h, hG.eventually_splice_eq h⟩
  refine .inl ⟨t - strandOffset κ' t₀ t, rfl, by simpa using abs_lt.1 h, sub_sub_cancel _ _, ?_⟩
  filter_upwards [eventually_strandOffset_eq h hW.lt_half.le,
    (show ContinuousAt (fun z : ℝ => |z - (t - strandOffset κ' t₀ t)|) t by
      fun_prop).eventually_lt_const (show |t - (t - strandOffset κ' t₀ t)| < ρ by simpa using h)]
    with z hz hz'
  rw [hG.splice_eq_of_lt hp (by rwa [hz]), hz]

/-- A patch which is the strand itself changes nothing. -/
theorem IsStrandPatch.splice_eq_self (hG : IsStrandPatch c e κ t₀ ρ R N G) (hp : IsWebParam n c e)
    (h : ∀ s, |s| < R → G s = strandCurve c e κ (t₀ + s)) :
    spliceCircles c κ t₀ R G = c ∧ spliceEdges e κ t₀ R G = e := by
  have key : ∀ κ', strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ' =
      strandCurve c e κ' := by
    intro κ'
    rw [strandCurve_splice]
    split_ifs with hκ
    · subst hκ
      funext t
      by_cases ht : |strandOffset κ' t₀ t| < R
      · rw [hG.splice_eq_of_lt hp (ht.trans hG.lt), h _ ht,
          IsStrandWindow.curve_eq_add_offset hp]
      · exact IsStrandPatch.splice_eq_of_le (not_lt.1 ht)
    · rfl
  exact ⟨funext fun i => key (.inl i), funext fun j => key (.inr j)⟩

end Patch

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n nC nE : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {A : Set S} {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Patches which make a crossing straight**, in a set as small as wanted: for every `u` a patch
with monotone `x` which keeps the point at the time `0`, for `u = 0` the strand, for `u = 1`
straight with upward framing near the time `0`. -/
theorem IsSweepWindow.exists_straightPatch (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hp : IsWebParam n c e) {κ : Fin nC ⊕ Fin nE} {t₀ : ℝ} {r : Coords}
    (ht₀ : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1)
    (hκr : (strandCurve c e κ t₀).proj = ψ r)
    (hd₀ : deriv (coordX ψ (strandCurve c e κ)) t₀ ≠ 0) {O : Set (S × ℝ)} (hO : IsOpen O)
    (hrO : ψ r ∈ O) :
    ∃ (ρ R r₀ k : ℝ) (N : Set (S × ℝ)) (Γ Φ : ℝ × ℝ → Coords),
      0 < r₀ ∧ r₀ < R ∧ k ≠ 0 ∧ IsOpen N ∧ N ⊆ O ∧ ψ r ∈ N ∧
      IsStrandWindow c e κ t₀ ρ N ∧
      (∀ u, IsStrandPatch c e κ t₀ ρ R N fun s => coordFrame ψ (Γ (u, s)) (Φ (u, s))) ∧
      ContDiffOn ℝ ∞ Γ (univ ×ˢ Ioo (-ρ) ρ) ∧ ContinuousOn Φ (univ ×ˢ Ioo (-ρ) ρ) ∧
      (∀ u, ∀ s ∈ Ioo (-ρ) ρ, 0 < k * deriv (fun z => Γ (u, z)) s 0) ∧
      (∀ u, Γ (u, 0) = r) ∧
      (∀ s ∈ Ioo (-ρ) ρ, coordFrame ψ (Γ (0, s)) (Φ (0, s)) = strandCurve c e κ (t₀ + s)) ∧
      ∀ s, |s| ≤ r₀ → Γ (1, s) = r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
        Φ (1, s) = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hF := hw.isWallChart.isFibreChart
  set F := strandCurve c e κ
  set J := strandTimes κ
  have hfr : IsFramedCurve F J := by
    rcases κ with i | j
    exacts [(hp.1 i).1, (hp.2.1 j).1]
  have hJ : J ∈ 𝓝 t₀ := by
    rcases κ with i | j
    exacts [univ_mem, Icc_mem_nhds (ht₀ j rfl).1 (ht₀ j rfl).2]
  have hr0 : (F t₀).proj ∈ range ψ := hκr ▸ mem_range_self r
  -- the strand in coordinates
  set γ : ℝ → Coords := fun s => fibreInv ψ (F (t₀ + s)).proj with hγdef
  set φ : ℝ → Coords := fun s => fibreCoord ψ (F (t₀ + s)).proj (F (t₀ + s)).2
  have hγ0 : γ 0 = r := by
    simp only [hγdef, add_zero]
    rw [hκr, hF.fibreInv_apply]
  have hadd : Tendsto (fun s : ℝ => t₀ + s) (𝓝 0) (𝓝 t₀) := by
    simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ => t₀ + s)
  obtain ⟨T₀, hT₀J, hT₀, ht₀T⟩ := _root_.mem_nhds_iff.1 (inter_mem hJ
    (((hfr.1.contMDiffAt hJ).continuousAt).preimage_mem_nhds (hF.isOpen_range.mem_nhds hr0)))
  have hderiv : ∀ u ∈ T₀, HasDerivAt (fun z => fibreInv ψ (F z).proj) (curveCoord ψ F J u) u :=
    fun u hu => (hw.hasDerivWithinAt_curveCoord hfr (hT₀J hu).1 (hT₀J hu).2).hasDerivAt
      (mem_of_superset (hT₀.mem_nhds hu) fun z hz => (hT₀J hz).1)
  have hκ0 : curveCoord ψ F J t₀ 0 ≠ 0 := by rwa [← hw.deriv_coordX hfr hJ hr0]
  have hpos : ∀ᶠ u in 𝓝 t₀, 0 < curveCoord ψ F J t₀ 0 * curveCoord ψ F J u 0 := by
    have hud : UniqueDiffOn ℝ J := by
      rcases κ with i | j
      exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]
    have hc : ContinuousAt (fun u => curveCoord ψ F J t₀ 0 * curveCoord ψ F J u 0) t₀ :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp
        ((hw.continuousWithinAt_curveCoord hfr hud (mem_of_mem_nhds hJ) hr0).continuousAt hJ)
        ).const_mul _ |>.congr (Eventually.of_forall fun u => rfl)
    exact hc.eventually_const_lt (mul_self_pos.2 hκ0)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ),
      t₀ + s ∈ T₀ ∧ 0 < curveCoord ψ F J t₀ 0 * curveCoord ψ F J (t₀ + s) 0 :=
    hadd.eventually ((hT₀.eventually_mem ht₀T).and hpos)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨ρ, ⟨⟨N₀, hN₀, hrN₀, hW₀⟩, hρlt⟩, hρ⟩ :=
    (((exists_isStrandWindow ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)) hp κ ht₀).and
      ((eventually_lt_nhds hρ₀).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  replace hρ : 0 < ρ := hρ
  have hin : ∀ s ∈ Ioo (-ρ) ρ, t₀ + s ∈ T₀ ∧
      0 < curveCoord ψ F J t₀ 0 * curveCoord ψ F J (t₀ + s) 0 := fun s hs =>
    hball (by rw [Real.dist_eq, sub_zero]; exact lt_trans (abs_lt.2 hs) hρlt)
  have hdγ : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt γ (curveCoord ψ F J (t₀ + s)) s := fun s hs =>
    (hderiv _ (hin s hs).1).comp_const_add t₀ s
  have hd0 : deriv γ 0 = curveCoord ψ F J t₀ := by
    rw [(hdγ 0 ⟨neg_lt_zero.2 hρ, hρ⟩).deriv, add_zero]
  set N := N₀ ∩ O
  have hN : IsOpen N := hN₀.inter hO
  have hrN : ψ r ∈ N := ⟨hκr ▸ hrN₀, hrO⟩
  have hW := hW₀.mono (N' := N) inter_subset_left
  have hγsmooth : ContDiffOn ℝ ∞ γ (Ioo (-ρ) ρ) := fun s hs =>
    (((hF.contMDiffAt_fibreInv (hT₀J (hin s hs).1).2).comp s
      (((hfr.1.contMDiffAt (mem_of_superset (hT₀.mem_nhds (hin s hs).1) fun z hz => (hT₀J hz).1))
        ).comp (f := fun z : ℝ => t₀ + z) s (contMDiff_const.add contMDiff_id).contMDiffAt)
      ).contDiffAt).contDiffWithinAt
  have hφcont : ContinuousOn φ (Ioo (-ρ) ρ) := fun s hs =>
    continuousWithinAt_fibreCoord hF (P := fun z => (F (t₀ + z)).proj)
      (g := fun z => (F (t₀ + z)).2)
      (((hfr.2.1.continuousAt (mem_of_superset (hT₀.mem_nhds (hin s hs).1)
        fun z hz => (hT₀J hz).1)).comp (f := fun z : ℝ => t₀ + z)
          (by fun_prop)).continuousWithinAt) (hT₀J (hin s hs).1).2
  have hli : ∀ s ∈ Ioo (-ρ) ρ, LinearIndependent ℝ ![deriv γ s, φ s] := fun s hs => by
    rw [(hdγ s hs).deriv]
    exact (linearIndependent_fibreCoord_iff hF (hT₀J (hin s hs).1).2).2
      (hfr.2.2 _ (hT₀J (hin s hs).1).1)
  have hx : ∀ s ∈ Ioo (-ρ) ρ, 0 < deriv γ 0 0 * deriv γ s 0 := fun s hs => by
    rw [hd0, (hdγ s hs).deriv]
    exact (hin s hs).2
  obtain ⟨R, hR, hRρ, r₀, hr₀, hr₀R, Γ, Φ, hΓ, hΦ, hΓΦ, hΓ0, hΓ1⟩ :=
    exists_straightening hρ hγsmooth hφcont hli hx
      (N := ψ ⁻¹' N) ((hN.preimage hF.contMDiff.continuous).mem_nhds (by rwa [hγ0]))
  have hslice : ∀ u : ℝ, ContDiffOn ℝ ∞ (fun s => Γ (u, s)) (Ioo (-ρ) ρ) := fun u =>
    hΓ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨trivial, hs⟩
  have hX : ∀ u : ℝ, ∀ z ∈ Ioo (-ρ) ρ,
      HasDerivAt (fun z => Γ (u, z) 0) (deriv (fun z => Γ (u, z)) z 0) z := fun u z hz =>
    (EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z
      (((hslice u).differentiableOn (by simp)).differentiableAt
        (Ioo_mem_nhds hz.1 hz.2)).hasDerivAt
  have hm : ∀ u : ℝ, InjOn (fun z => Γ (u, z)) (Ioo (-ρ) ρ) := fun u => by
    have hmono : StrictMonoOn (fun z => deriv γ 0 0 * Γ (u, z) 0) (Ioo (-ρ) ρ) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun z hz => ((hX u z hz).const_mul _).continuousAt.continuousWithinAt) fun z hz => ?_
      rw [interior_Ioo] at hz
      rw [((hX u z hz).const_mul _).deriv]
      exact (hΓΦ u z hz).2.2.1
    exact fun z hz z' hz' h =>
      hmono.injOn hz hz' (congrArg (fun v : Coords => deriv γ 0 0 * v 0) h)
  have hstrand : ∀ s ∈ Ioo (-ρ) ρ, coordFrame ψ (γ s) (φ s) = F (t₀ + s) := fun s hs =>
    coordFrame_fibreCoord hF (hT₀J (hin s hs).1).2
  refine ⟨ρ, R, r₀, deriv γ 0 0, N, Γ, Φ, hr₀, hr₀R,
    by rw [hd0]; exact hκ0, hN, inter_subset_right, hrN, hW, fun u =>
    { lt := by linarith
      isFramedCurve := isFramedCurve_coordFrame hw.isWallChart isOpen_Ioo (hslice u)
        (hΦ.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨trivial, hs⟩)
        fun s hs => (hΓΦ u s hs).2.2.2
      eq_of_le := fun s hs hsρ => by
        obtain ⟨h1, h2⟩ := (hΓΦ u s (abs_lt.1 hsρ)).1 (.inr hs)
        rw [h1, h2, hstrand s (abs_lt.1 hsρ)]
      mem := fun s hs => (hΓΦ u s (abs_lt.1 (hs.trans_le (by linarith)))).2.1 hs.le
      injOn := fun s hs s' hs' hss => hm u hs hs' (hF.injective hss) },
    hΓ, hΦ, fun u s hs => (hΓΦ u s hs).2.2.1, fun u => (hΓ0 u).trans hγ0, fun s hs => ?_,
    fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := (hΓΦ 0 s hs).1 (.inl le_rfl)
    rw [h1, h2, hstrand s hs]
  · obtain ⟨h1, h2⟩ := hΓ1 1 le_rfl s hs
    exact ⟨by rw [h1, hγ0], h2⟩

end Skein.SLnCut
