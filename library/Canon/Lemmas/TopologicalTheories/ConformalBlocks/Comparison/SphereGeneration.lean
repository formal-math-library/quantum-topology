/-
The mapping classes of the standard marked spheres are words in twists and half twists.
-/
import Canon.Lemmas.BordismPresentation.Model.PlaneSmale
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.PlanarWords
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.Orientation.FixedPoint

/-!
# Generation of the mapping classes of the standard marked spheres

Half twists bring the first standard point back.  The germ at a fixed first point is moved
linearly to that of the identity through germs which keep upward; the rest is supported in the
plane opposite that point, where Smale's isotopy makes it the end of a motion, hence a word.

## Main results

* `BordismB.MarkedSurface.exists_isotopic_eventually_eq`: straightening the germ at the first
  point.
* `BordismB.MarkedSurface.isWord`: every diffeomorphism of a standard marked sphere is a word.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter Set
open FarTopology.ConformalBlocks.PlanarMotion

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-- The centre of the chart at a standard point is that point. -/
theorem equatorChart_standardAngle_zero {n : ℕ} (j : Fin n) :
    equatorChart (standardAngle n j) ((0 : ℝ) : ℂ) = standardPoint n j := Subtype.ext <| by
  show chartVec (standardAngle n j) _ = _
  have h := chartVec_tan (standardAngle n j) 0 (by simp)
  simp only [zero_div, Real.tan_zero, add_zero] at h
  rw [h, standardPoint_val]

variable {m : ℕ}

/-- **The germ at the first point**, read in the chart centred there: it fixes the centre, its
differential has positive determinant and keeps upward. -/
theorem exists_germ (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
    (hp : φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0) :
    ∃ (g : ℂ → ℂ) (W : Set ℂ), IsOpen W ∧ (0 : ℂ) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧ g 0 = 0 ∧
      0 < (fderiv ℝ g 0 1).re ∧ (∃ c : ℝ, 0 < c ∧ fderiv ℝ g 0 Complex.I = c • Complex.I) ∧
      ∀ z ∈ W, φ.1 (equatorChart (standardAngle (m + 1) 0) z) =
        equatorChart (standardAngle (m + 1) 0) (g z) := by
  set α := standardAngle (m + 1) 0 with hα
  set e := equatorChart α with he
  let ψ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier := φ.1
  have hx : e ((0 : ℝ) : ℂ) = standardPoint (m + 1) 0 := equatorChart_standardAngle_zero 0
  have hx' : e 0 = standardPoint (m + 1) 0 := by simpa using hx
  set g : ℂ → ℂ := fun z => equatorCoord α (ψ (e z)).1 with hg
  set W : Set ℂ := {z | ⟪Surface.equatorPoint α, (ψ (e z)).1⟫ ≠ -1}
  have hW : IsOpen W := isOpen_ne_fun (continuous_const.inner (continuous_subtype_val.comp
    (ψ.continuous.comp (contMDiff_equatorChart α).continuous))) continuous_const
  have hW0 : (0 : ℂ) ∈ W := by
    show ⟪Surface.equatorPoint α, (ψ (e 0)).1⟫ ≠ -1
    rw [hx', show ψ (standardPoint (m + 1) 0) = _ from hp, ← hx']
    exact inner_chartVec_ne α 0
  have hgs : ContDiffOn ℝ ∞ g W := fun z hz => by
    have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) ∞
        fun z : ℂ => (ψ (e z)).1 :=
      (contMDiff_coe_sphere (n := 2) (m := ∞)).comp (ψ.contMDiff.comp (contMDiff_equatorChart α))
    exact ((contDiffAt_equatorCoord hz).comp (g := equatorCoord α) (f := fun z : ℂ => (ψ (e z)).1)
      z hc.contDiff.contDiffAt).contDiffWithinAt
  have hge : ∀ z ∈ W, φ.1 (e z) = e (g z) := fun z hz =>
    (Subtype.ext (chartVec_equatorCoord (mem_sphere_zero_iff_norm.1 (ψ (e z)).2) hz)).symm
  have hg0 : g 0 = 0 := by
    show equatorCoord α (ψ (e 0)).1 = 0
    rw [hx', show ψ (standardPoint (m + 1) 0) = _ from hp, ← hx']
    exact equatorCoord_chartVec α 0
  have hgd : DifferentiableAt ℝ g 0 :=
    (hgs.contDiffAt (hW.mem_nhds hW0)).differentiableAt (by simp)
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) ψ (standardPoint (m + 1) 0)
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e 0
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ g 0 with hA
  have hTB : ∀ v, T (B v) = B (A v) := fun v => by
    have e1 : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun z => ψ (e z)) 0 v : EuclideanSpace ℝ (Fin 2)) =
        T (B v) := by
      refine (mfderiv_comp_apply (0 : ℂ) (ψ.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_equatorChart α).mdifferentiableAt (by simp)) v).trans ?_
      exact congrArg (fun p => (mfderiv (𝓡 2) (𝓡 2) ψ p :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (B v)) hx'
    rw [← e1]
    have hev : (fun z => ψ (e z)) =ᶠ[𝓝 (0 : ℂ)] e ∘ g :=
      eventually_of_mem (hW.mem_nhds hW0) fun z hz => hge z hz
    rw [hev.mfderiv_eq]
    exact mfderiv_equatorChart_comp_apply α hgd.hasFDerivAt hg0 v
  have hdet : 0 < LinearMap.det A.toLinearMap := by
    have hB : Function.Bijective B := bijective_mfderiv_equatorChart α 0
    let Be : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearEquiv.ofBijective B.toLinearMap hB
    have h : T.toLinearMap = (Be : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ A.toLinearMap ∘ₗ
        (Be.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) := LinearMap.ext fun v => by
      show T v = B (A (Be.symm v))
      rw [← hTB]
      exact congrArg T (Be.apply_symm_apply v).symm
    have hpos : 0 < LinearMap.det T.toLinearMap :=
      φ.2.1.det_pos_of_fixed (y := standardPoint (m + 1) 0) hp fun _ => rfl
    rwa [h, LinearMap.det_conj] at hpos
  obtain ⟨a, ha, hna⟩ := exists_mfderiv_equatorChart_I (0 : Fin (m + 1)) α 0 hx
  obtain ⟨r, hr, hrw⟩ := exists_smul_mfderiv_standardVector φ hp
  have hAI : A Complex.I = r • Complex.I := by
    have hB : Function.Injective B := (bijective_mfderiv_equatorChart α 0).1
    refine hB ?_
    let w : EuclideanSpace ℝ (Fin 2) := standardVector (m + 1) 0
    have hBI : B Complex.I = a • w := by
      rw [Complex.ofReal_zero] at hna
      exact hna
    have hTw : T w = r • w := hrw
    rw [← hTB, B.map_smul, hBI, T.map_smul, hTw, smul_comm]
  refine ⟨g, W, hW, hW0, hgs, hg0, ?_, ⟨r, hr, hAI⟩, hge⟩
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two] at hdet
  simp [LinearMap.toMatrix_apply, hAI] at hdet
  show 0 < (A 1).re
  nlinarith

/-- Families supported in the chart about a centre, away from finitely many points, extend over
the sphere. -/
theorem exists_chartFamily (α : ℝ) {O : Set ℂ} {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily O Θ) :
    ∃ Φ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) _ ∞ ∧
        (∀ t z, Φ t (equatorChart α z) = equatorChart α (Θ t z)) ∧
        ∀ t, ∀ p, p ∉ equatorChart α '' O → ∀ᶠ q in 𝓝 p, Φ t q = q := by
  obtain ⟨hs, h0, ⟨Θ', hs', hinv⟩, C, hC, hCO, hid⟩ := hΘ
  have hid' : ∀ t, ∀ z ∉ C, Θ' t z = z := fun t z hz => by
    conv_lhs => rw [← hid t z hz]
    exact (hinv t z).1
  set e := equatorChart α
  have hemb := isOpenEmbedding_equatorChart α
  have hsF := Port.contMDiff_extendById (contMDiff_equatorChart α) hemb
    (bijective_mfderiv_equatorChart α) (g := Θ) hs hC hid
  have hsH := Port.contMDiff_extendById (contMDiff_equatorChart α) hemb
    (bijective_mfderiv_equatorChart α) (g := Θ') hs' hC hid'
  have hcomp : ∀ (f g : ℂ → ℂ), (∀ z, g (f z) = z) →
      ∀ p, Port.extendById e g (Port.extendById e f p) = p := fun f g hfg p => by
    by_cases hp : p ∈ range e
    · obtain ⟨z, rfl⟩ := hp
      rw [Port.extendById_apply hemb.injective, Port.extendById_apply hemb.injective, hfg]
    · have h : ∀ k : ℂ → ℂ, Port.extendById e k p = p := fun k =>
        Function.extend_apply' _ _ _ hp
      rw [h, h]
  refine ⟨fun t =>
    { toFun := Port.extendById e (Θ t)
      invFun := Port.extendById e (Θ' t)
      left_inv := hcomp _ _ fun z => (hinv t z).1
      right_inv := hcomp _ _ fun z => (hinv t z).2
      contMDiff_toFun := hsF.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsH.comp (contMDiff_const.prodMk contMDiff_id) }, hsF, hsH, ?_,
    fun t z => Port.extendById_apply hemb.injective _ z, fun t p hp => ?_⟩
  · refine Diffeomorph.ext fun p => ?_
    show Port.extendById e (Θ 0) p = p
    by_cases hp : p ∈ range e
    · obtain ⟨z, rfl⟩ := hp
      rw [Port.extendById_apply hemb.injective, h0]
    · exact Function.extend_apply' _ _ _ hp
  · filter_upwards [(hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds
      (fun h => hp (image_mono hCO h))] with q hq
    exact Port.extendById_of_notMem hemb hid hq

/-- **Straightening the germ at a fixed first point**: the diffeomorphism is isotopic to one
which is the identity near that point. -/
theorem exists_isotopic_eventually_eq
    (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
    (hp : φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) 0) :
    ∃ ψ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)),
      Morphism.Isotopic φ ψ ∧ ∀ᶠ p in 𝓝 (standardPoint (m + 1) 0), ψ.1 p = p := by
  obtain ⟨g, W, hW, hW0, hgs, hg0, ha, ⟨c, hc, hgI⟩, hge⟩ := exists_germ φ hp
  set α := standardAngle (m + 1) 0
  have hx : equatorChart α ((0 : ℝ) : ℂ) = standardPoint (m + 1) 0 :=
    equatorChart_standardAngle_zero 0
  have hx' : equatorChart α 0 = standardPoint (m + 1) 0 := by simpa using hx
  set O : Set ℂ := ⋂ l : Fin m, {z | equatorChart α z ≠ standardPoint (m + 1) l.succ}
  have hO : IsOpen O := isOpen_iInter_of_finite fun l =>
    isOpen_ne_fun (contMDiff_equatorChart α).continuous continuous_const
  have hO0 : (0 : ℂ) ∈ O := mem_iInter.2 fun l h =>
    (Fin.succ_ne_zero l) (standardPoint_injective _ (h.symm.trans hx'))
  set f : ℝ → ℂ → ℂ := fun s y => y + s • (g y - y) with hf
  have hfs : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ W) :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul
      ((hgs.comp contDiff_snd.contDiffOn fun q hq => hq.2).sub contDiff_snd.contDiffOn))
  set A := fderiv ℝ g 0 with hA
  have hfd : ∀ s, HasFDerivAt (f s)
      (ContinuousLinearMap.id ℝ ℂ + s • (A - ContinuousLinearMap.id ℝ ℂ)) 0 := fun s =>
    (hasFDerivAt_id 0).add ((((hgs.contDiffAt (hW.mem_nhds hW0)).differentiableAt
      (by simp)).hasFDerivAt.sub (hasFDerivAt_id 0)).const_smul s)
  have hmix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, 0 < u → 0 < 1 - s + s * u := fun s hs u hu => by
    rcases hs.2.lt_or_eq with h | h
    · nlinarith [hs.1]
    · rw [h, sub_self, zero_add, one_mul]
      exact hu
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({0} : Set ℂ),
      Function.Bijective (fderiv ℝ (f s) y) := fun s hs y hy => by
    obtain rfl : y = 0 := hy
    rw [(hfd s).fderiv]
    refine (fun h => ⟨h, (LinearMap.injective_iff_surjective (f :=
      (ContinuousLinearMap.id ℝ ℂ + s • (A - ContinuousLinearMap.id ℝ ℂ)).toLinearMap)).1 h⟩) ?_
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hAv : A v = v.re • A 1 + v.im • A Complex.I := by
      rw [← A.map_smul, ← A.map_smul, ← A.map_add]
      congr 1
      simp
    have e1 := congrArg Complex.re hv
    have e2 := congrArg Complex.im hv
    simp [hAv, hgI] at e1 e2
    have h1 : v.re = 0 := by
      have := hmix s hs _ ha
      have e : v.re * (1 - s + s * (A 1).re) = 0 := by linear_combination e1
      exact (mul_eq_zero.1 e).resolve_right this.ne'
    have h2 : v.im = 0 := by
      have := hmix s hs _ hc
      have e : v.im * (1 - s + s * c) = 0 := by
        rw [h1] at e2
        linear_combination e2
      exact (mul_eq_zero.1 e).resolve_right this.ne'
    exact Complex.ext h1 h2
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, hτ0, hτ1, hτI, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (K := {0}) (W := W) (O := O) (V := ∅)
      isCompact_singleton hW (singleton_subset_iff.2 hW0) hfs
      (fun y _ => by simp [hf]) hO isOpen_empty (fun _ y hy => (hy.1 : False).elim)
      (fun _ _ => injOn_singleton _ _) hder
      (fun s _ y hy => .inl (by obtain rfl : y = 0 := hy; simpa [hf, hg0] using hO0))
      (A₀ := ∅) isClosed_empty (fun _ _ _ hy => (hy.1 : False).elim)
      (fun _ _ _ _ h => h.elim)
  rw [nhdsSet_singleton] at hag
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦe, hΦid⟩ := exists_chartFamily α hΘ
  have hpres : ∀ t, (Manifold.sphereOrientation 2).Preserves (Manifold.sphereOrientation 2) (Φ t) :=
    fun t => (Manifold.sphereOrientation 2).preserves_of_diffeomorph_family Φ hΦ hΦ0 t
  have hmark : ∀ t, Morphism.IsMarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1))
      (Φ t) := fun t => by
    refine isMarkedDiffeo_of_charts (Φ t) (hpres t) (_root_.Equiv.refl _) fun j => ?_
    induction j using Fin.cases with
    | zero =>
      have hev : Θ t =ᶠ[𝓝 (0 : ℂ)] f (τ t) := hag.mono fun y hy => hy t
      refine ⟨α, α, 0, 0, 1 - τ t + τ t * c, Θ t, fderiv ℝ (Θ t) 0, hmix _ (hτI t) c hc, ?_, hx,
        hx, ?_, by simpa using ((hΘ.contDiff t).differentiable (by simp) 0).hasFDerivAt,
        .of_forall (hΦe t)⟩
      · rw [hev.fderiv_eq, (hfd (τ t)).fderiv]
        simp [hgI]
        ring
      · rw [Complex.ofReal_zero, hev.eq_of_nhds]
        simp [hf, hg0]
    | succ l =>
      refine ⟨standardAngle (m + 1) l.succ, standardAngle (m + 1) l.succ, 0, 0, 1, id,
        ContinuousLinearMap.id ℝ ℂ, one_pos, by simp, equatorChart_standardAngle_zero _,
        equatorChart_standardAngle_zero _, rfl, hasFDerivAt_id _, ?_⟩
      exact ((contMDiff_equatorChart _).continuous.tendsto' _ _
        (equatorChart_standardAngle_zero l.succ)).eventually
          (hΦid t _ fun ⟨z, hz, hze⟩ => mem_iInter.1 hz l hze)
  let G : ℝ → Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)) := fun t =>
    ⟨φ.1.trans (Φ t).symm, φ.2.trans (hmark t).symm⟩
  refine ⟨G 1, ⟨G, hΦ'.comp (contMDiff_fst.prodMk (φ.1.contMDiff.comp contMDiff_snd)),
    Morphism.MarkedDiffeo.ext_apply fun p => ?_, rfl⟩, ?_⟩
  · show (Φ 0).symm (φ.1 p) = φ.1 p
    rw [hΦ0]
    rfl
  · show ∀ᶠ p : (ClosedOrientedManifold.sphere 2).carrier in 𝓝 (standardPoint (m + 1) 0),
      (Φ 1).symm (φ.1 p) = p
    rw [← hx', ← (isOpenEmbedding_equatorChart α).map_nhds_eq, eventually_map]
    filter_upwards [hag, hW.mem_nhds hW0] with y hy hyW
    show (Φ 1).symm (φ.1 (equatorChart α y)) = equatorChart α y
    have h1 : Θ 1 y = g y := by
      rw [hy 1, hτ1]
      simp [hf]
    exact (congrArg (Φ 1).symm ((hge y hyW).trans
      (((congrArg (equatorChart α) h1).symm).trans (hΦe 1 y).symm))).trans
        ((Φ 1).symm_apply_apply _)

/-- A diffeomorphism which is the identity near the first point is a word. -/
theorem isWord_of_eventually_eq
    (φ : Morphism.MarkedDiffeo (standardSphere (m + 1)) (standardSphere (m + 1)))
    (h : ∀ᶠ p in 𝓝 (standardPoint (m + 1) 0), φ.1 p = p) : IsWord φ := by
  obtain ⟨F, hF, hFe⟩ := exists_planeFamily (m := m) (fun _ => φ.1)
    (φ.1.contMDiff.comp contMDiff_snd) h fun _ _ hp => hp
  obtain ⟨H, hH, hl, -⟩ := hF.exists_symm
  obtain ⟨R, hR⟩ := hF.exists_radius
  obtain ⟨G, Gi, hG, hGi, hl', hr', hG0, hG1, L, hL, hGL⟩ :=
    BordismPresentation.PlaneSmale.exists_isotopy_to_compactlySupported
      (f := F 0) (fi := H 0) (hF.contDiff.comp (contDiff_const.prodMk contDiff_id))
      (hH.contDiff.comp (contDiff_const.prodMk contDiff_id)) (hl 0) (isCompact_closedBall (0 : ℂ) R)
      fun z hz => hR 0 z (le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
  obtain ⟨S, hS⟩ := hL.isBounded.exists_norm_le
  have hGf : IsPlaneFamily G := ⟨hG, ⟨Gi, hGi, hl', hr'⟩, S + 1, fun t z hz =>
    hGL t z fun hzL => by linarith [hS z hzL]⟩
  obtain ⟨a, ha⟩ := exists_isMotion (markPoint m) hGf hG0
  exact isWord_of_isMotion ha ⟨h.self_of_nhds, fun z => by rw [hG1]; exact hFe 0 z⟩

/-- A diffeomorphism is a word when its composite with a word is one. -/
theorem isWord_of_trans {n : ℕ} [NeZero n]
    {φ h : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)} (hh : IsWord h)
    (hφ : IsWord (φ.trans h)) : IsWord φ := by
  have he : (φ.trans h).trans ⟨h.1.symm, h.2.symm⟩ = φ :=
    Morphism.MarkedDiffeo.ext_apply fun p => Diffeomorph.symm_apply_apply h.1 (φ.1 p)
  exact he ▸ hφ.comp hh.inv

/-- **Every diffeomorphism of a standard marked sphere is a word** in the twists at points and
the half twists of consecutively numbered points. -/
theorem isWord {n : ℕ} [NeZero n]
    (φ : Morphism.MarkedDiffeo (standardSphere n) (standardSphere n)) : IsWord φ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  suffices h : ∀ (l : ℕ) (φ : Morphism.MarkedDiffeo (standardSphere (m + 1))
      (standardSphere (m + 1))) (hl : l < m + 1),
      φ.1 (standardPoint (m + 1) 0) = standardPoint (m + 1) ⟨l, hl⟩ → IsWord φ by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.1 ((φ.2.apply_mem_points_iff _).2
      (Finset.mem_map.2 ⟨0, Finset.mem_univ _, rfl⟩ :
        standardPoint (m + 1) 0 ∈ standardPoints (m + 1)))
    exact h j φ j.isLt hj.symm
  intro l
  induction l with
  | zero =>
    intro φ _ hp
    obtain ⟨ψ, hψ, hev⟩ := exists_isotopic_eventually_eq φ hp
    exact .isotopic hψ.symm (isWord_of_eventually_eq ψ hev)
  | succ l ih =>
    intro φ hl hp
    have hn : 2 ≤ m + 1 := by omega
    have hj : ((⟨l, by omega⟩ : Fin (m + 1)) : ℕ) + 1 < m + 1 := hl
    obtain ⟨h, hw, hh⟩ : ∃ h : Morphism.MarkedDiffeo (standardSphere (m + 1))
        (standardSphere (m + 1)), IsWord h ∧
          h.1 (standardPoint (m + 1) ⟨l + 1, hl⟩) = standardPoint (m + 1) ⟨l, by omega⟩ := by
      refine ⟨_, .half hn ⟨l, by omega⟩ hj, ?_⟩
      rw [halfTurn_apply]
      refine congrArg (standardPoint (m + 1)) ?_
      rw [show (⟨l + 1, hl⟩ : Fin (m + 1)) = ⟨l, by omega⟩ + 1 from Fin.ext (by
        rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by simp; omega))]), _root_.Equiv.swap_apply_right]
    have hq : (φ.trans h).1 (standardPoint (m + 1) 0) = standardPoint (m + 1) ⟨l, by omega⟩ :=
      (congrArg h.1 hp).trans hh
    exact isWord_of_trans hw (ih (φ.trans h) (by omega) hq)

end MarkedSurface

end BordismB
