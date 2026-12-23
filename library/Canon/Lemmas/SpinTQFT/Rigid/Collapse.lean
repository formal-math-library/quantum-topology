/-
The collapse of a bicollar, lifted to the oriented frames.
-/
import Canon.Lemmas.Manifold.FramePush
import Canon.Lemmas.Manifold.FrameBundleTransport
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Basic

/-!
# The collapse of a bicollar on the oriented frames

Let `β : ℝ × N → M` be an open embedding which is a local diffeomorphism, with `N` compact.  The
homotopy of `M` which carries `β (t, y)` for `|t| ≤ 1` onto `β (0, y)`, stretches `1 ≤ |t| ≤ 2`
and fixes the rest is lifted to the oriented frames: a frame over `β (t, y)` is moved along the
line through `y` with constant coordinates in `ℝ × N`.

## Main definitions

* `Manifold.seamProfile τ t`: the height at time `τ` of the point that starts at height `t`.
* `Manifold.OrientedFrameBundle.translate`: frames of `ℝ × N` moved along the lines.

## Main results

* `Manifold.Orientation.toFun_prod_eq`: an orientation of `ℝ × N` is constant along the lines.
* `Manifold.OrientedFrameBundle.exists_collapse`: the lifted collapse.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The height at time `τ` of the point that starts at height `t` in the collapse of a bicollar:
the identity at time `0`; at time `1` it vanishes on `[-1, 1]` and is the identity outside
`(-2, 2)`. -/
def seamProfile (τ t : ℝ) : ℝ :=
  (1 - τ) * t + τ * (max 0 (min (2 * t - 2) t) + min 0 (max (2 * t + 2) t))

theorem continuous_seamProfile : Continuous (uncurry seamProfile) := by
  unfold seamProfile Function.uncurry
  fun_prop

@[simp]
theorem seamProfile_zero_left (t : ℝ) : seamProfile 0 t = t := by
  simp [seamProfile]

/-- The collapse fixes the heights outside `(-2, 2)`. -/
theorem seamProfile_of_two_le_abs (τ : ℝ) {t : ℝ} (ht : 2 ≤ |t|) : seamProfile τ t = t := by
  rcases le_abs'.1 ht with h | h
  · rw [seamProfile, max_eq_left ((min_le_right _ _).trans (by linarith)),
      max_eq_right (show 2 * t + 2 ≤ t by linarith), min_eq_right (show t ≤ 0 by linarith)]
    ring
  · rw [seamProfile, min_eq_right (show t ≤ 2 * t - 2 by linarith),
      max_eq_right (show 0 ≤ t by linarith),
      min_eq_left ((show (0 : ℝ) ≤ t by linarith).trans (le_max_right _ _))]
    ring

/-- At time `1` the heights in `[-1, ∞)` become nonnegative. -/
theorem seamProfile_one_nonneg {t : ℝ} (ht : -1 ≤ t) : 0 ≤ seamProfile 1 t := by
  have h : 0 ≤ max (2 * t + 2) t := (by linarith : (0 : ℝ) ≤ 2 * t + 2).trans (le_max_left _ _)
  rw [seamProfile, min_eq_left h]
  simp

/-- At time `1` the heights in `(-∞, 1]` become nonpositive. -/
theorem seamProfile_one_nonpos {t : ℝ} (ht : t ≤ 1) : seamProfile 1 t ≤ 0 := by
  have h : min (2 * t - 2) t ≤ 0 := (min_le_left _ _).trans (by linarith)
  rw [seamProfile, max_eq_left h]
  simp

/-- The collapse keeps nonpositive heights nonpositive. -/
theorem seamProfile_nonpos {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {t : ℝ} (ht : t ≤ 0) :
    seamProfile τ t ≤ 0 := by
  have h : min (2 * t - 2) t ≤ 0 := (min_le_right _ _).trans ht
  rw [seamProfile, max_eq_left h, zero_add]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) ht)
    (mul_nonpos_of_nonneg_of_nonpos h0 (min_le_left _ _))

/-- The collapse keeps nonnegative heights nonnegative. -/
theorem seamProfile_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ seamProfile τ t := by
  have h : 0 ≤ max (2 * t + 2) t := ht.trans (le_max_right _ _)
  rw [seamProfile, min_eq_left h, add_zero]
  exact add_nonneg (mul_nonneg (by linarith) ht) (mul_nonneg h0 (le_max_left _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- An orientation of `ℝ × N` is constant along the lines. -/
theorem Orientation.toFun_prod_eq (oT : Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)) (a b : ℝ) (y : N) :
    (show _root_.Orientation ℝ (ℝ × F) (Fin (finrank ℝ (ℝ × F))) from oT.toFun (a, y)) =
      oT.toFun (b, y) := by
  let f : ℝ → _root_.Orientation ℝ (ℝ × F) (Fin (finrank ℝ (ℝ × F))) := fun s => oT.toFun (s, y)
  suffices h : IsLocallyConstant f from h.apply_eq_of_preconnectedSpace a b
  refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun c => ?_
  have hev := (oT.locally_const (c, y))
  have hline : Tendsto (fun s : ℝ => (s, y)) (𝓝 c) (𝓝 (c, y)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hline.eventually hev] with s hs
  obtain ⟨A, hA, hAo⟩ := hs
  have hid : ∀ v : ℝ × F, A v = v := fun v => by
    refine (hA v).trans ?_
    show tangentCoordChange (𝓘(ℝ, ℝ).prod J) ((c, y) : ℝ × N) (c, y) (s, y) v = v
    refine tangentCoordChange_self ?_
    rw [extChartAt_source, prodChartedSpace_chartAt]
    exact ⟨(chartAt_self_eq (H := ℝ)).symm ▸ mem_univ _, mem_chart_source _ _⟩
  have hA1 : A = LinearEquiv.refl ℝ (ℝ × F) := LinearEquiv.ext hid
  rw [hA1] at hAo
  exact (DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := ℝ × F) _) _).symm.trans hAo

namespace OrientedFrameBundle

variable {oT : Orientation (𝓘(ℝ, ℝ).prod J) (ℝ × N)}

/-- A frame of `ℝ × N` moved by `a` along the lines, with the same coordinates. -/
def translate : C(ℝ × OrientedFrameBundle oT, OrientedFrameBundle oT) where
  toFun z := ⟨((z.1 + z.2.1.1.1, z.2.1.1.2),
      fun i => ⟨(z.1 + z.2.1.1.1, z.2.1.1.2), ((z.2.1.2 i).2 : ℝ × F)⟩), by
    obtain ⟨b, hb, hv⟩ := z.2.2
    refine ⟨b, hb.trans (Orientation.toFun_prod_eq oT _ _ _), fun i => ?_⟩
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show ((z.2.1.2 i).2 : ℝ × F) = b i
    rw [hv i]⟩
  continuous_toFun := by
    have hz : Continuous fun z : ℝ × OrientedFrameBundle oT => z.2.1 :=
      continuous_subtype_val.comp continuous_snd
    have hx : Continuous fun z : ℝ × OrientedFrameBundle oT =>
        ((z.1 + z.2.1.1.1, z.2.1.1.2) : ℝ × N) :=
      (continuous_fst.add (continuous_fst.comp (continuous_fst.comp hz))).prodMk
        (continuous_snd.comp (continuous_fst.comp hz))
    refine (hx.prodMk (continuous_pi fun i => ?_)).subtype_mk _
    have hvi : Continuous fun z : ℝ × OrientedFrameBundle oT => z.2.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp hz)
    have h := (contMDiff_equivTangentBundleProd (n := 0) (I := 𝓘(ℝ, ℝ)) (I' := J) (M := ℝ)
      (M' := N)).continuous.comp hvi
    have hline : Continuous fun z : ℝ × OrientedFrameBundle oT =>
        (⟨z.1 + z.2.1.1.1, ((z.2.1.2 i).2 : ℝ × F).1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
      rw [← (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).comp_continuous_iff]
      exact (continuous_fst.add (continuous_fst.comp (continuous_fst.comp hz))).prodMk
        (continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
          (continuous_fst.comp h)))
    have hfix : Continuous fun z : ℝ × OrientedFrameBundle oT =>
        (⟨z.2.1.1.2, ((z.2.1.2 i).2 : ℝ × F).2⟩ : TangentBundle J N) := by
      refine (continuous_snd.comp h).congr fun z => ?_
      obtain ⟨b, -, hv⟩ := z.2.2
      show (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ J N (z.2.1.2 i)).2 = _
      rw [hv i]
      rfl
    exact (contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓘(ℝ, ℝ)) (I' := J) (M := ℝ)
      (M' := N)).continuous.comp (hline.prodMk hfix)

/-- The base point of a moved frame. -/
@[simp]
theorem proj_translate (a : ℝ) (p : OrientedFrameBundle oT) :
    proj (translate (a, p)) = (a + p.1.1.1, p.1.1.2) :=
  rfl

/-- Moving by `0` does nothing. -/
theorem translate_zero (p : OrientedFrameBundle oT) : translate (0, p) = p := by
  refine eq_of_forall_vec_eq _ _ ?_ fun i => rfl
  show ((0 + p.1.1.1, p.1.1.2) : ℝ × N) = p.1.1
  rw [zero_add]

variable {β : ℝ × N → M}

/-- The frames over the image of an injective local diffeomorphism come from frames upstairs,
continuously. -/
theorem exists_continuous_rightInverse_pushMap [Nonempty N]
    (hβ : IsOpenEmbedding β) (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I 1 β)
    (hor : oT.Preserves o β) (hdim : finrank ℝ (ℝ × F) = finrank ℝ E) :
    ∃ back : C({p : OrientedFrameBundle o // proj p ∈ range β}, OrientedFrameBundle oT),
      ∀ p, pushMap hor hd.contMDiff hdim (back p) = p.1 := by
  let g : M → ℝ × N := Function.invFun β
  have hgβ : ∀ z, g (β z) = z := Function.leftInverse_invFun hβ.injective
  have hg : ContMDiffOn I (𝓘(ℝ, ℝ).prod J) 1 g (range β) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨Φ, hz, heq⟩ := hd z
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hz' : β z ∈ Φ.target := by rw [heq hz]; exact Φ.map_source hz
    refine ((Φ.symm.contMDiffOn_toFun _ hz').contMDiffAt (Φ.open_target.mem_nhds hz')).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hz'] with x hx
    have h1 : β (Φ.symm x) = x := (heq (Φ.map_target hx)).trans (Φ.right_inv hx)
    show g x = Φ.symm x
    conv_lhs => rw [← h1]
    exact hgβ _
  have hR : IsOpen (range β) := hβ.isOpen_range
  have hU : UniqueMDiffOn I (range β) := hR.uniqueMDiffOn
  have hTg : ContinuousOn (tangentMap I (𝓘(ℝ, ℝ).prod J) g)
      (Bundle.TotalSpace.proj ⁻¹' range β) := by
    refine (hg.continuousOn_tangentMapWithin le_rfl hU).congr fun v hv => ?_
    refine (tangentMapWithin_eq_tangentMap (hU _ hv) ?_).symm
    exact ((hg _ hv).contMDiffAt (hR.mem_nhds hv)).mdifferentiableAt (by simp)
  -- vectors that come from above
  have hinv : ∀ v : TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × N),
      tangentMap I (𝓘(ℝ, ℝ).prod J) g (tangentMap (𝓘(ℝ, ℝ).prod J) I β v) = v := by
    intro v
    rw [← tangentMap_comp_at v
      (((hg _ (mem_range_self v.1)).contMDiffAt (hR.mem_nhds (mem_range_self v.1))).mdifferentiableAt
        (by simp)) (hd.contMDiff.mdifferentiable (by simp) _)]
    have e : g ∘ β = id := funext hgβ
    rw [e, tangentMap_id]
    rfl
  have hback : ∀ p : {p : OrientedFrameBundle o // proj p ∈ range β},
      ∃ p₀ : OrientedFrameBundle oT, pushMap hor hd.contMDiff hdim p₀ = p.1 ∧
        p₀.1 = (g p.1.1.1, fun i => tangentMap I (𝓘(ℝ, ℝ).prod J) g (p.1.1.2 (Fin.cast hdim i))) := by
    rintro ⟨p, z, hz⟩
    obtain ⟨⟨⟨x, v⟩, b, hb, hv⟩, rfl⟩ : ∃ p' : OrientedFrameBundle o, p' = p := ⟨p, rfl⟩
    have hzx : β z = x := hz
    subst hzx
    obtain ⟨A, hA, hAo⟩ := hor z
    let b₀ : Basis (Fin (finrank ℝ (ℝ × F))) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod J) z) :=
      (b.map A.symm).reindex (finCongr hdim.symm)
    have hAv : ∀ i, tangentMap (𝓘(ℝ, ℝ).prod J) I β ⟨z, b₀ i⟩ = v (Fin.cast hdim i) := fun i => by
      rw [show v (Fin.cast hdim i) = ⟨β z, b (Fin.cast hdim i)⟩ from hv _]
      show (⟨β z, mfderiv (𝓘(ℝ, ℝ).prod J) I β z (b₀ i)⟩ : TangentBundle I M) = _
      congr 1
      rw [← hA]
      simp [b₀]
    have ho : b₀.orientation = oT.toFun z := by
      have h1 : ((b₀.map A).reindex (finCongr A.finrank_eq)).orientation = o.toFun (β z) := by
        rw [← hb]
        congr 1
        refine Basis.eq_of_apply_eq fun i => ?_
        simp only [b₀, Basis.reindex_apply, Basis.map_apply, LinearEquiv.apply_symm_apply]
        exact congrArg b (Fin.ext rfl)
      rw [← hAo, Basis.orientation_reindex, Basis.orientation_map] at h1
      exact (Equiv.injective _) ((Equiv.injective _) h1)
    have hmk : ((g (β z), fun i => tangentMap I (𝓘(ℝ, ℝ).prod J) g (v (Fin.cast hdim i))) :
        (ℝ × N) × (Fin (finrank ℝ (ℝ × F)) → TangentBundle (𝓘(ℝ, ℝ).prod J) (ℝ × N))) =
          (z, fun i => ⟨z, b₀ i⟩) :=
      Prod.ext (hgβ z) (funext fun i => (congrArg _ (hAv i).symm).trans (hinv _))
    refine ⟨⟨(z, fun i => ⟨z, b₀ i⟩), b₀, ho, fun _ => rfl⟩, ?_, hmk.symm⟩
    exact Subtype.ext (Prod.ext rfl (funext fun i =>
      (hAv (Fin.cast hdim.symm i)).trans (congrArg v (by simp))))
  choose back hback hval using hback
  refine ⟨⟨back, IsInducing.subtypeVal.continuous_iff.2 ?_⟩, hback⟩
  refine Continuous.congr ?_ fun p => (hval p).symm
  have hp : Continuous fun p : {p : OrientedFrameBundle o // proj p ∈ range β} => p.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  refine (hg.continuousOn.comp_continuous (continuous_fst.comp hp) fun p => p.2).prodMk
    (continuous_pi fun i => ?_)
  refine hTg.comp_continuous ((continuous_apply _).comp (continuous_snd.comp hp)) fun p => ?_
  obtain ⟨b, -, hv⟩ := p.1.2
  show (p.1.1.2 (Fin.cast hdim i)).1 ∈ range β
  rw [hv]
  exact p.2

variable (o) in
/-- **The collapse of a bicollar on the oriented frames.** -/
theorem exists_collapse [Nonempty N] [CompactSpace N] [T2Space M]
    (hβ : IsOpenEmbedding β) (hd : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) I 1 β)
    (hor : oT.Preserves o β) (hdim : finrank ℝ (ℝ × F) = finrank ℝ E) :
    ∃ (C : C(OrientedFrameBundle o, OrientedFrameBundle o))
      (K : (ContinuousMap.id (OrientedFrameBundle o)).Homotopy C),
      (∀ τ p, proj p ∉ range β → K (τ, p) = p) ∧
      ∀ τ p t y, proj p = β (t, y) → proj (K (τ, p)) = β (seamProfile τ t, y) := by
  classical
  obtain ⟨back, hback⟩ := exists_continuous_rightInverse_pushMap hβ hd hor hdim
  let P := pushMap hor hd.contMDiff hdim
  let R := OrientedFrameBundle o
  let m : unitInterval × {p : R // proj p ∈ range β} → R := fun z =>
    P (translate (seamProfile z.1 (back z.2).1.1.1 - (back z.2).1.1.1, back z.2))
  let f : unitInterval × R → R := fun z =>
    if h : proj z.2 ∈ range β then m (z.1, ⟨z.2, h⟩) else z.2
  have hb0 : ∀ (p : {p : R // proj p ∈ range β}) t y, proj p.1 = β (t, y) →
      (back p).1.1 = (t, y) := fun p t y h => hβ.injective ((congrArg proj (hback p)).trans h)
  have hm : Continuous m := by
    have hb : Continuous fun z : unitInterval × {p : R // proj p ∈ range β} => back z.2 :=
      back.continuous.comp continuous_snd
    have ht : Continuous fun z : unitInterval × {p : R // proj p ∈ range β} =>
        (back z.2).1.1.1 :=
      continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp hb))
    exact P.continuous.comp (translate.continuous.comp
      (((continuous_seamProfile.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk ht)).sub ht).prodMk hb))
  have hfix : ∀ τ p t y, proj p = β (t, y) → 2 ≤ |t| → f (τ, p) = p := by
    intro τ p t y hp ht
    have hmem : proj p ∈ range β := ⟨_, hp.symm⟩
    simp only [f, dif_pos hmem, m, hb0 ⟨p, hmem⟩ t y hp, seamProfile_of_two_le_abs _ ht, sub_self,
      translate_zero]
    exact hback _
  let S : Set (unitInterval × R) := {z | proj z.2 ∈ range β}
  let T : Set (unitInterval × R) := {z | proj z.2 ∉ β '' (Icc (-2) 2 ×ˢ univ)}
  have hS : IsOpen S := hβ.isOpen_range.preimage (proj.continuous.comp continuous_snd)
  have hcl : IsClosed (β '' (Icc (-2 : ℝ) 2 ×ˢ (univ : Set N))) :=
    ((isCompact_Icc.prod isCompact_univ).image hβ.continuous).isClosed
  have hT : IsOpen T := hcl.isOpen_compl.preimage (proj.continuous.comp continuous_snd)
  have hfT : ∀ z ∈ T, f z = z.2 := by
    intro z hz
    by_cases h : proj z.2 ∈ range β
    · obtain ⟨⟨t, y⟩, hty⟩ := h
      refine hfix z.1 z.2 t y hty.symm (le_of_not_gt fun hlt => hz ⟨(t, y), ⟨?_, mem_univ _⟩, hty⟩)
      exact ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩
    · simp only [f, dif_neg h]
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ S
    · refine ContinuousOn.continuousAt ?_ (hS.mem_nhds hz)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (hm.comp ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk fun w => w.2))).congr fun w => ?_
      show m (w.1.1, ⟨w.1.2, w.2⟩) = f w.1
      exact (dif_pos (show proj w.1.2 ∈ range β from w.2) :
        f w.1 = m (w.1.1, ⟨w.1.2, w.2⟩)).symm
    · have hzT : z ∈ T := fun ⟨w, _, hw⟩ => hz ⟨w, hw⟩
      exact continuousAt_snd.congr ((hT.eventually_mem hzT).mono fun w hw => (hfT w hw).symm)
  refine ⟨⟨fun p => f (1, p), hf.comp (by fun_prop)⟩,
    { toFun := f
      continuous_toFun := hf
      map_zero_left := fun p => ?_
      map_one_left := fun _ => rfl }, fun τ p hp => ?_, fun τ p t y hp => ?_⟩
  · by_cases h : proj p ∈ range β
    · simp only [f, dif_pos h, m, Icc.coe_zero, seamProfile_zero_left, sub_self, translate_zero]
      exact hback _
    · simp only [f, dif_neg h]
      rfl
  · exact dif_neg hp
  · have hmem : proj p ∈ range β := ⟨_, hp.symm⟩
    show proj (f (τ, p)) = _
    simp only [f, dif_pos hmem, m]
    show β (seamProfile τ (back ⟨p, hmem⟩).1.1.1 - (back ⟨p, hmem⟩).1.1.1 +
      (back ⟨p, hmem⟩).1.1.1, (back ⟨p, hmem⟩).1.1.2) = _
    rw [hb0 ⟨p, hmem⟩ t y hp, sub_add_cancel]

end OrientedFrameBundle

end Manifold
