/-
The fibre of an angle about a knot, outside the tube, as a surface with boundary.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.CappedFun
import Canon.Lemmas.Manifold.AngularFibre
import Canon.Lemmas.Manifold.OrientedLevel
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.FurtherNotions.ClosureFrame.ShellLoop

/-!
# The fibre of an angle

A smooth map of the complement of a knot to the circle has `1` as a regular value and depends, in a
tube of the knot, on the angle of the disc coordinate alone.  The part of its fibre over `1` outside
the tube is a compact surface, whose boundary is the longitude.

## Main results

* `Supplements.exists_fibreSurface`: the surface.
* `Supplements.exists_longitude`: its boundary.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements

open GaugeAnalysis.KnotExterior

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {φ : ℂ → ℂ} {θ : M → ℂ}
  (hφ : HasFDerivAt (fun z => (φ z).im) Complex.imCLM 1) (hφ1 : ∀ z, ‖z‖ = 1 → (φ z = 1 ↔ z = 1))
  (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ K.carrierᶜ) (hn : ∀ y ∉ K.carrier, ‖θ y‖ = 1)
  (hr : ∀ y ∉ K.carrier, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0)
  (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = φ (w / ‖w‖))

include hφ in
/-- The angle turns with the disc coordinate. -/
theorem hasFDerivAt_im_angle (t : ℝ) : HasFDerivAt (fun p : ℝ × ℂ => (φ (p.2 / ‖p.2‖)).im)
    (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 1) := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => ‖w‖⁻¹) 1 :=
    ((contDiffAt_norm ℝ one_ne_zero (n := 1)).differentiableAt one_ne_zero).inv (by simp)
  have h2 := h1.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (1 : ℂ))
  have h3 : HasFDerivAt (fun w : ℂ => (φ (w / ‖w‖)).im) Complex.imCLM 1 := by
    have h4 := HasFDerivAt.comp (g := fun z => (φ z).im) (f := fun w : ℂ => ‖w‖⁻¹ • w) (1 : ℂ)
      (by simpa using hφ) h2
    refine (h4.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq
      (.of_forall fun w => ?_)
    · simp
    · simp [div_eq_inv_mul]
  exact HasFDerivAt.comp (g := fun w : ℂ => (φ (w / ‖w‖)).im) (t, (1 : ℂ)) h3 hasFDerivAt_snd

include hφ1 hT in
omit [IsManifold (𝓡 3) ∞ M] in
/-- The fibre meets the boundary of the tube in the longitude. -/
theorem exists_apply_one_eq {y : M} (h0 : levelFn T y = 0) (h1 : θ y = 1) :
    ∃ t : ℝ, T 0 (t, 1) = y := by
  obtain ⟨t, w, hw, rfl⟩ := (levelFn_eq_zero_iff T y).1 h0
  rw [hT t w (norm_ne_zero_iff.1 (hw ▸ one_ne_zero)) (by rw [hw]; norm_num), hw,
    Complex.ofReal_one, div_one, hφ1 w hw] at h1
  exact ⟨t, h1 ▸ rfl⟩

include hφ hθ hT in
omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the angle along the longitude. -/
theorem mfderiv_im_angle [T2Space M] (t : ℝ) (v : ℝ × ℂ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (θ y).im) (T 0 (t, 1))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) v) = v.2.im := by
  have hK : T 0 (t, 1) ∉ K.carrier := GaugeAnalysis.KnotClosure.notMem_carrier (T := T)
    ((mem_exterior_iff T _).2 ((levelFn_eq_zero_iff T _).2 ⟨t, 1, by simp, rfl⟩).ge)
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (θ y).im) (T 0 (t, 1)) :=
    Complex.imCLM.mdifferentiableAt.comp (T 0 (t, 1))
      ((hθ.contMDiffAt (K.isClosed_carrier.isOpen_compl.mem_nhds hK)).mdifferentiableAt (by simp))
  have h2 := DFunLike.congr_fun (mfderiv_comp (t, (1 : ℂ)) h1
    ((T.contMDiff_self 0 _).mdifferentiableAt (by simp))) v
  refine h2.symm.trans ?_
  have h3 : ((fun y => (θ y).im) ∘ T 0) =ᶠ[𝓝 (t, (1 : ℂ))]
      fun p : ℝ × ℂ => (φ (p.2 / ‖p.2‖)).im := by
    have h4 : ContinuousAt (fun p : ℝ × ℂ => ‖p.2‖) (t, 1) := by fun_prop
    filter_upwards [h4.eventually (Ioo_mem_nhds (a := 0) (b := 2) (by simp) (by simp))] with p hp
    show (θ (T 0 (p.1, p.2))).im = _
    rw [hT p.1 p.2 (norm_pos_iff.1 hp.1) hp.2.le]
  rw [h3.mfderiv_eq, mfderiv_eq_fderiv, (hasFDerivAt_im_angle hφ t).fderiv]
  rfl

include hφ hφ1 hθ hn hr hT in
/-- **The fibre outside the tube is a compact surface**, whose boundary is the longitude. -/
theorem exists_fibreSurface [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F) (j : F → M),
      IsEmbedding j ∧ range j = {y | 0 ≤ levelFn T y ∧ θ y = 1} ∧ ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x)) ∧
      (𝓡∂ 2).boundary F = {x | levelFn T (j x) = 0} := by
  have hKo := K.isClosed_carrier.isOpen_compl
  have hθa : ∀ y ∉ K.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ y := fun y hy =>
    hθ.contMDiffAt (hKo.mem_nhds hy)
  have hK : ∀ y, 0 ≤ levelFn T y → y ∉ K.carrier := fun y hy =>
    GaugeAnalysis.KnotClosure.notMem_carrier ((mem_exterior_iff T y).2 hy)
  -- the fibre as a surface
  let U : TopologicalSpace.Opens M := ⟨K.carrierᶜ ∩ {y | 0 < (θ y).re},
    (Complex.continuous_re.comp_continuousOn hθ.continuousOn).isOpen_inter_preimage hKo isOpen_Ioi⟩
  let g : U → ℝ := fun y => (θ y).im
  have hg1 : ∀ y : U, g y = 0 ↔ θ y = 1 := fun y => by
    refine ⟨fun h => Complex.ext ?_ h, fun h => by simp [g, h]⟩
    rw [← abs_of_pos (show 0 < (θ y).re from y.2.2), Complex.abs_re_eq_norm.2 h, hn _ y.2.1,
      Complex.one_re]
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun y => Complex.imCLM.contMDiff.contMDiffAt.comp y
    ((hθa _ y.2.1).comp y contMDiff_subtype_val.contMDiffAt)
  have hgd : ∀ y : U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (θ y).im) (y : M) := fun y => by
    have h := mfderiv_comp y (Complex.imCLM.mdifferentiableAt.comp (y : M)
      ((hθa _ y.2.1).mdifferentiableAt (by simp)))
        ((contMDiff_subtype_val (U := U) (n := ∞) y).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact h
  obtain ⟨S, _, _, _, -, ι, hι, hιr, hιs, hιi⟩ := Manifold.exists_orientedLevel (k := 2)
    (o.restrictOpens U) hgs (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun y hy => by
      rw [hgd]
      exact Manifold.mfderiv_im_ne_zero ((hθa _ y.2.1).mdifferentiableAt (by simp)) ((hg1 y).1 hy)
        (hr _ y.2.1 ((hg1 y).1 hy))) (by simp)
  let i : S → M := fun s => ι s
  have hi : IsEmbedding i := IsEmbedding.subtypeVal.comp hι
  have his : ContMDiff (𝓡 2) (𝓡 3) ∞ i := contMDiff_subtype_val.comp hιs
  have hir : ∀ y, y ∈ range i ↔ y ∉ K.carrier ∧ θ y = 1 := fun y => by
    refine ⟨?_, fun ⟨hy, h1⟩ => ?_⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(ι s).2.1, (hg1 _).1 (hιr.le ⟨s, rfl⟩)⟩
    · obtain ⟨s, hs⟩ := hιr.ge ((hg1 ⟨y, hy, by simp [h1]⟩).2 h1)
      exact ⟨s, congrArg Subtype.val hs⟩
  have hid : ∀ s, Injective (mfderiv (𝓡 2) (𝓡 3) i s) := fun s => by
    have h := mfderiv_comp s ((contMDiff_subtype_val (U := U) (n := ∞) (ι s)).mdifferentiableAt
      (by simp)) ((hιs s).mdifferentiableAt (by simp))
    rw [Manifold.mfderiv_opens_subtype_val] at h
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) =>
      Injective L) h).mpr (hιi s)
  -- the part outside the tube
  let h : S → ℝ := levelFn T ∘ i
  have hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := (contMDiff_levelFn T).comp his
  have hreg : ∀ s, h s = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h s) := fun s hs => by
    obtain ⟨hsK, hs1⟩ := (hir _).1 ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := exists_apply_one_eq T hφ1 hT hs hs1
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 2) (𝓡 3) i s
    let d (f : M → ℝ) (y : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y
    let R : EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 1) ((0 : ℝ), (1 : ℂ))
    have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (θ y).im) (i s) :=
      Complex.imCLM.mdifferentiableAt.comp (i s) ((hθa _ hsK).mdifferentiableAt (by simp))
    have hle : D.range ≤ (d (fun y => (θ y).im) (i s)).ker := by
      rintro _ ⟨v, rfl⟩
      have h1 := mfderiv_comp s him ((his s).mdifferentiableAt (by simp))
      rw [show (fun y => (θ y).im) ∘ i = fun _ => 0 from funext fun s => by
        simp [((hir _).1 ⟨s, rfl⟩).2], mfderiv_const] at h1
      exact (DFunLike.congr_fun h1 v).symm
    have hR : R ∈ D.range := by
      rw [Submodule.eq_of_le_of_finrank_le hle]
      · show d (fun y => (θ y).im) (i s) R = 0
        rw [← ht]
        exact (mfderiv_im_angle T hφ hθ hT t (0, 1)).trans Complex.one_im
      · have h1 : d (fun y => (θ y).im) (i s) ≠ 0 := Manifold.mfderiv_im_ne_zero
          ((hθa _ hsK).mdifferentiableAt (by simp)) hs1 (hr _ hsK hs1)
        have h2 := LinearMap.finrank_range_add_finrank_ker
          (d (fun y => (θ y).im) (i s)).toLinearMap
        rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h =>
          h1 (ContinuousLinearMap.coe_injective h)), finrank_top, finrank_self,
          finrank_euclideanSpace_fin] at h2
        have h3 : finrank ℝ D.range = 2 := (LinearMap.finrank_range_of_inj (f := D.toLinearMap)
          (hid s)).trans finrank_euclideanSpace_fin
        exact Nat.le_of_add_le_add_left (h2.le.trans (by rw [h3]))
    obtain ⟨v, hv⟩ := hR
    let N : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h s
    have h2 : N v = 2 := by
      have h1 := mfderiv_comp s (((contMDiff_levelFn T) (i s)).mdifferentiableAt (by simp))
        ((his s).mdifferentiableAt (by simp))
      have h3 := mfderiv_comp (t, (1 : ℂ)) (((contMDiff_levelFn T) (T 0 (t, 1))).mdifferentiableAt
        (by simp)) ((T.contMDiff_self 0 _).mdifferentiableAt (by simp))
      have h4 := mfderiv_levelFn_comp T (t := t) (w := 1) (by simp) (0, 1)
      rw [h3] at h4
      refine (DFunLike.congr_fun h1 v).trans (Eq.trans ?_ (h4.trans
        (show (2 : ℝ) * ((1 : ℂ).re * (1 : ℂ).re + (1 : ℂ).im * (1 : ℂ).im) = 2 by norm_num)))
      show d (levelFn T) (i s) (D v) = d (levelFn T) (T 0 (t, 1)) R
      rw [ht]
      exact congrArg _ hv
    exact fun r : ℝ => ⟨(r / 2) • v, (N.map_smul _ _).trans (by rw [h2]; simp)⟩
  obtain ⟨_, _, hv, hvi, hb, -⟩ := Manifold.exists_manifold_superlevel (m := 1)
    (K := {s | 0 ≤ h s}) hh (fun _ => Iff.rfl) hreg
  have : T2Space S := hi.t2Space
  have hj : IsEmbedding fun s : {s | 0 ≤ h s} => i s := hi.comp IsEmbedding.subtypeVal
  have hjr : range (fun s : {s | 0 ≤ h s} => i s) = {y | 0 ≤ levelFn T y ∧ θ y = 1} := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.2, ((hir _).1 ⟨s, rfl⟩).2⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨s, rfl⟩ := (hir y).2 ⟨hK y h0, h1⟩
      exact ⟨⟨s, h0⟩, rfl⟩
  refine ⟨{s | 0 ≤ h s}, inferInstance, inferInstance, ?_, inferInstance, inferInstance,
    fun s => i s, hj, hjr, his.comp hv, fun s => ?_, hb⟩
  · have h0 : IsClosed {y | 0 ≤ levelFn T y} := isClosed_le continuous_const
      (contMDiff_levelFn T).continuous
    have h1 : IsClosed {y | 0 ≤ levelFn T y ∧ θ y = 1} :=
      (hθ.continuousOn.mono fun y hy => hK y hy).preimage_isClosed_of_isClosed h0 isClosed_singleton
    exact isCompact_univ_iff.1 (hj.isCompact_iff.2 (by rw [image_univ, hjr]; exact h1.isCompact))
  · have h1 := mfderiv_comp s ((his s).mdifferentiableAt (by simp))
      ((hv s).mdifferentiableAt (by simp))
    show Injective (mfderiv (𝓡∂ 2) (𝓡 3) (i ∘ Subtype.val) s)
    rw [h1]
    exact (hid s).comp (hvi s).1

include hφ1 hT in
omit [IsManifold (𝓡 3) ∞ M] in
/-- The boundary of the surface is the longitude. -/
theorem exists_longitude {F : Type} [TopologicalSpace F] {j : F → M} (hj : IsEmbedding j)
    (hjr : range j = {y | 0 ≤ levelFn T y ∧ θ y = 1}) :
    ∃ γ : C(Circle, F), Injective γ ∧ range γ = {x | levelFn T (j x) = 0} ∧
      ∀ t : ℝ, j (γ (Circle.exp t)) = T 0 (t, 1) := by
  have h0 : ∀ t : ℝ, levelFn T (T 0 (t, 1)) = 0 := fun t =>
    (levelFn_eq_zero_iff T _).2 ⟨t, 1, by simp, rfl⟩
  have hl : ∀ t : ℝ, ∃ x, j x = T 0 (t, 1) := fun t => hjr.ge ⟨(h0 t).ge, by
    rw [hT t 1 one_ne_zero (by simp), hφ1 _ (by simp)]
    simp⟩
  choose l hl using hl
  have hlc : Continuous l := hj.isInducing.continuous_iff.2 (by
    rw [show j ∘ l = fun t => T 0 (t, 1) from funext hl]
    exact (T.contMDiff_self 0).continuous.comp (by fun_prop))
  obtain ⟨c, hc⟩ := FurtherNotions.ClosureFrame.exists_circleMap (Y := Unit) (f := fun p => l p.1)
    (hlc.comp continuous_fst) fun t _ => hj.injective (by rw [hl, hl]; exact T.periodic 0 t 1)
  have hγ : ∀ t, j (c (Circle.exp t, ())) = T 0 (t, 1) := fun t =>
    (congrArg j (hc t ())).trans (hl t)
  refine ⟨c.comp ⟨fun z => (z, ()), by fun_prop⟩, fun z w h => ?_,
    Set.ext fun x => ⟨?_, fun hx => ?_⟩, hγ⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨-, -, m, hm⟩ := T.injective ((hγ s).symm.trans ((congrArg j h).trans (hγ t)))
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (congrArg (levelFn T) (hγ t)).trans (h0 t)
  · obtain ⟨t, ht⟩ := exists_apply_one_eq T hφ1 hT hx (hjr.le ⟨x, rfl⟩).2
    exact ⟨Circle.exp t, hj.injective ((hγ t).trans ht)⟩

end Supplements

end
