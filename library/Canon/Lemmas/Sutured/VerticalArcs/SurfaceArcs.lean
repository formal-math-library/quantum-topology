/-
The trace of a good decomposing surface in a collar, read in the plane over the collar.
-/
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Sutured.Decomposition.Adapted
import Canon.Lemmas.Sutured.Decomposition.Outer.NormalPart
import Canon.Lemmas.Sutured.Decomposition.SurfaceCarrier
import Canon.Lemmas.Sutured.VerticalArcs.CurveArcs

/-!
# Crossing arcs over a collar

The plane is the universal cover of a collar.  There a good decomposing surface is the zero set of
the coordinate across it, regular and transversal to the edges of the strip over the annulus, and
in the strip it consists of crossing paths, as the circles that are homologous to the suture would
be boundary components that miss `R₊`.  So a strip motion makes it vertical up to height three.

## Main definitions

* `Sutured.SuturedManifold.collarCover γ i`: the plane over the collar.

## Main results

* `Sutured.DecomposingSurface.IsGood.exists_stripMotion_collarCover`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Complex

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace SuturedManifold

variable (γ)

/-- The plane over the collar of an annulus, with the angle as real part. -/
def collarCover (i : Fin γ.numAnnuli) (z : ℂ) : M :=
  γ.collar i (Circle.exp z.re, z.im)

/-- The plane over a collar maps smoothly to the manifold. -/
theorem contMDiff_collarCover (i : Fin γ.numAnnuli) :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ (γ.collarCover i) :=
  (γ.collar i).contMDiff.comp
    ((contMDiff_circleExp.comp reCLM.contMDiff).prodMk imCLM.contMDiff)

/-- Two points of the plane are over one point exactly when they differ by turns. -/
theorem collarCover_eq_iff (i : Fin γ.numAnnuli) (z w : ℂ) :
    γ.collarCover i z = γ.collarCover i w ↔ ∃ k : ℤ, z = w + k * (2 * π : ℝ) := by
  rw [collarCover, collarCover, (γ.collar_isEmbedding i).injective.eq_iff, Prod.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
    exact ⟨k, Complex.ext (by simp [hk]) (by simpa using h2)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Circle.exp_eq_exp.2 ⟨k, by simp⟩, by simp⟩

/-- The plane over a collar maps to the boundary. -/
theorem collarCover_mem_boundary (i : Fin γ.numAnnuli) (z : ℂ) :
    γ.collarCover i z ∈ (𝓡∂ 3).boundary M :=
  γ.collar_subset i (mem_range_self _)

/-- Every point of the collar comes from the plane. -/
theorem exists_collarCover_eq (i : Fin γ.numAnnuli) (p : Circle × ℝ) :
    ∃ z : ℂ, z.im = p.2 ∧ γ.collarCover i z = γ.collar i p := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.1
  exact ⟨⟨θ, p.2⟩, rfl, by simp [collarCover, hθ]⟩

/-- Over a point of an annulus there are only points of the strip. -/
theorem collarCover_mem_annulus (i : Fin γ.numAnnuli) (z : ℂ) :
    γ.collarCover i z ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ↔ |z.im| ≤ 1 := by
  rw [collarCover, (γ.collar_isEmbedding i).injective.mem_set_image, abs_le]
  rfl

/-- Continuous paths in a collar lift to the plane. -/
theorem exists_lift_collarCover (i : Fin γ.numAnnuli) {a b : ℝ} (hab : a ≤ b) {c : ℝ → M}
    (hc : ContinuousOn c (Icc a b)) (hmem : MapsTo c (Icc a b) (range (γ.collar i))) :
    ∃ e : ℝ → ℂ, Continuous e ∧ ∀ t ∈ Icc a b, γ.collarCover i (e t) = c t := by
  let E := (γ.collar_isEmbedding i).toHomeomorph
  let g : C(ℝ, Circle × ℝ) := ⟨fun t => E.symm ⟨c (projIcc a b hab t), hmem (projIcc a b hab t).2⟩,
    E.symm.continuous.comp ((hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun t => (projIcc a b hab t).2).subtype_mk _)⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (g a).1
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ((ContinuousMap.fst : C(Circle × ℝ, Circle)).comp g) a θ hθ
  refine ⟨fun t => (L t : ℂ) + (g t).2 * I, by fun_prop, fun t ht => ?_⟩
  have h1 : Circle.exp (L t) = (g t).1 := congrFun hL t
  have h2 : γ.collar i (g t) = c t := by
    show γ.collar i (E.symm _) = _
    rw [← (γ.collar_isEmbedding i).toHomeomorph_apply_coe, E.apply_symm_apply,
      Subtype.coe_mk, projIcc_of_mem hab ht]
  rw [← h2, collarCover]
  simp [h1]

/-- The plane goes openly into the boundary. -/
theorem image_mem_nhds_collarCover (i : Fin γ.numAnnuli) {z : ℂ} {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    (Subtype.val ⁻¹' (γ.collarCover i '' N) : Set ((𝓡∂ 3).boundary M)) ∈
      𝓝 ⟨γ.collarCover i z, γ.collarCover_mem_boundary i z⟩ := by
  let := boundaryCharts M
  have := isManifold_boundaryCharts M
  have h1 : IsOpenMap (γ.collarToBoundary i) := (γ.isLocalDiffeomorph_collarToBoundary i).isOpenMap
  have h2 : IsOpenMap fun z : ℂ => (Circle.exp z.re, z.im) :=
    (Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  refine Filter.mem_of_superset ((h1.comp h2).image_mem_nhds hN) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, rfl⟩

/-- The differential of the plane over a collar is injective. -/
theorem injective_mfderiv_collarCover (i : Fin γ.numAnnuli) (z : ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (γ.collarCover i) z) ∧
      @id (EuclideanSpace ℝ (Fin 3)) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (γ.collarCover i) z (1 : ℂ)) =
        @id (EuclideanSpace ℝ (Fin 3)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3)
          (fun s : ℝ => γ.collar i (Circle.exp z.re * Circle.exp s, z.im)) 0 (1 : ℝ)) := by
  have hq : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (γ.collarCover i) z :=
    (γ.contMDiff_collarCover i z).mdifferentiableAt (by simp)
  set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (γ.collarCover i) z with hA
  have hline : ∀ (v : ℂ) (c : ℝ → M) (t : ℝ) (w : ℝ → ℂ), (∀ s, c s = γ.collarCover i (w s)) →
      w t = z → HasDerivAt w v t →
        A v = (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
    intro v c t w hc hw hd
    subst hw
    have h := hq.hasMFDerivAt.comp t hd.hasFDerivAt.hasMFDerivAt
    rw [show γ.collarCover i ∘ w = c from funext fun s => (hc s).symm] at h
    rw [h.mfderiv]
    exact congrArg A (by simp : v = ContinuousLinearMap.toSpanSingleton ℝ v 1)
  have h1 := hline 1 (fun s => γ.collar i (Circle.exp z.re * Circle.exp s, z.im)) 0
    (fun s => z + s) (fun s => by simp [collarCover, Circle.exp_add]) (by simp)
    (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z)
  have hI := hline I (fun s => γ.collar i (Circle.exp z.re, s)) z.im
    (fun s => (z.re : ℂ) + s * I) (fun s => by simp [collarCover]) (re_add_im z)
    (by simpa using ((hasDerivAt_id z.im).ofReal_comp.mul_const I).const_add (z.re : ℂ))
  obtain ⟨u, hu, e1, eI⟩ := γ.exists_velocity_eq_mfderiv_collar i (Circle.exp z.re) z.im
  refine ⟨?_, h1⟩
  let D : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (Circle.exp z.re, z.im)
  have hD1 : A 1 = D (u, 0) := h1.trans e1
  have hDI : A I = D (0, 1) := hI.trans eI
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have h2 : A v = D (v.re • u, v.im) := by
    conv_lhs =>
      rw [show v = v.re • (1 : ℂ) + v.im • I by simp, map_add, map_smul, map_smul, hD1, hDI]
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h3 : ((v.re • u, v.im) : EuclideanSpace ℝ (Fin 1) × ℝ) = 0 :=
    γ.injective_mfderiv_collar i _ ((h2.symm.trans hv).trans (map_zero D).symm)
  rw [Prod.mk_eq_zero, smul_eq_zero, or_iff_left hu] at h3
  exact Complex.ext h3.1 h3.2

end SuturedManifold

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The surface is where the coordinate across it vanishes. -/
theorem mem_carrier_iff [Nonempty S.Surface] (p : M) :
    p ∈ S.carrier ↔ p ∈ range S.tube ∧ (invFun S.tube p).2 = 0 := by
  have hinj := S.isDecomposingTube.2.1.injective
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨mem_range_self a, by rw [leftInverse_invFun hinj a]; exact ha⟩
  · rintro ⟨⟨a, rfl⟩, h⟩
    rw [leftInverse_invFun hinj a] at h
    exact ⟨a, h, rfl⟩

/-- Over a collar the surface is a curve of regular zeros, transversal to the edges. -/
theorem exists_isCrossingCurve (i : Fin γ.numAnnuli) :
    ∃ U f, IsCrossingCurve U f (γ.collarCover i ⁻¹' S.carrier) := by
  set Γ := γ.collarCover i ⁻¹' S.carrier with hΓ
  have hclosed : IsClosed Γ := S.isClosed_carrier.preimage (γ.contMDiff_collarCover i).continuous
  have hper : ∀ z ∈ Γ, ∀ k : ℤ, z + k * (2 * π : ℝ) ∈ Γ := fun z hz k => by
    rw [hΓ, mem_preimage, (γ.collarCover_eq_iff i _ z).2 ⟨k, rfl⟩]
    exact hz
  rcases isEmpty_or_nonempty S.Surface with hS | hS
  · have he : ∀ z, z ∉ Γ := fun z ⟨a, _, _⟩ => hS.false a.1
    exact ⟨∅, fun _ => 0, isOpen_empty, contDiffOn_const, hclosed, hper,
      fun z => ⟨fun h => absurd h (he z), fun h => h.1.elim⟩, fun z hz => absurd hz (he z),
      fun z hz => absurd hz (he z)⟩
  obtain ⟨hts, hto, htd, htb, -, hfib, -⟩ := S.isDecomposingTube
  set U := γ.collarCover i ⁻¹' range S.tube with hU
  have hUo : IsOpen U := hto.isOpen_range.preimage (γ.contMDiff_collarCover i).continuous
  set g : ℂ → S.Surface × ℝ := fun z => invFun S.tube (γ.collarCover i z) with hgdef
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g U :=
    (Manifold.contMDiffOn_invFun_of_isOpenEmbedding hto hts htd).comp
      (γ.contMDiff_collarCover i).contMDiffOn fun z hz => hz
  have hgt : ∀ z ∈ U, S.tube (g z) = γ.collarCover i z := fun z hz => invFun_eq hz
  have hf : ContDiffOn ℝ ∞ (fun z => (g z).2) U :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hg)
  -- the differential of the inverse of the neighbourhood
  have key : ∀ z ∈ Γ, fderiv ℝ (fun z => (g z).2) z ≠ 0 ∧
      (|z.im| = 1 → fderiv ℝ (fun z => (g z).2) z 1 ≠ 0) := by
    intro z hz
    obtain ⟨hzU, hz0⟩ := (S.mem_carrier_iff _).1 hz
    have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g z :=
      ((hg z hzU).contMDiffAt (hUo.mem_nhds hzU)).mdifferentiableAt (by simp)
    set B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv 𝓘(ℝ, ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g z with hB
    set T : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (g z) with hT
    set A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (γ.collarCover i) z with hA
    have hTB : ∀ v, A v = T (B v) := fun v => by
      have h : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 3) (S.tube ∘ g) z _ :=
        ((hts (g z)).mdifferentiableAt (by simp)).hasMFDerivAt.comp z hgd.hasMFDerivAt
      have h' := h.congr_of_eventuallyEq (f₁ := γ.collarCover i) (by
        filter_upwards [hUo.mem_nhds hzU] with w hw using (hgt w hw).symm)
      rw [hA, h'.mfderiv]
      rfl
    have hBinj : Injective B := fun v w h => (γ.injective_mfderiv_collarCover i z).1
      (show A v = A w by rw [hTB, hTB, h])
    have hB2 : ∀ v, (B v).2 = fderiv ℝ (fun z => (g z).2) z v := fun v => by
      have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (Prod.snd ∘ g) z _ :=
        (hasMFDerivAt_snd (g z)).comp z hgd.hasMFDerivAt
      rw [← mfderiv_eq_fderiv]
      exact (DFunLike.congr_fun h.mfderiv v).symm
    have hbd : (g z).1 ∈ (𝓡∂ 2).boundary S.Surface :=
      (htb (g z)).1 (by rw [hgt z hzU]; exact γ.collarCover_mem_boundary i z)
    have hB1 : ∀ v, (B v).1 0 = 0 := fun v => by
      have h : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (Prod.fst ∘ g) z _ :=
        (hasMFDerivAt_fst (g z)).comp z hgd.hasMFDerivAt
      have h0 := Manifold.mfderiv_apply_zero_eq_zero h.mdifferentiableAt
        BoundarylessManifold.isInteriorPoint hbd v
      rw [h.mfderiv] at h0
      exact h0
    refine ⟨fun h0 => ?_, fun h1 h0 => ?_⟩
    · set p := (B 1).1 1 with hp
      set r := (B I).1 1 with hr
      have hv : B (r • (1 : ℂ) - p • I) = 0 := by
        rw [map_sub, map_smul, map_smul]
        refine Prod.ext ?_ ?_
        · refine PiLp.ext fun k => ?_
          fin_cases k <;> simp [hB1, ← hp, ← hr, mul_comm]
        · simp [hB2, h0]
      have hc := hBinj (hv.trans (map_zero B).symm)
      have hp0 : p = 0 := by simpa using congrArg Complex.im hc
      refine one_ne_zero (hBinj (a₁ := (1 : ℂ)) (a₂ := 0) ?_)
      rw [map_zero]
      refine Prod.ext ?_ (by simp [hB2, h0])
      refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [hB1, ← hp, hp0]
    · have hg0 : g z = ((g z).1, 0) := Prod.ext rfl hz0
      obtain ⟨c, hc⟩ := S.exists_fibreVelocity_eq_smul hbd (z := Circle.exp z.re) (t := z.im)
        ((abs_eq zero_le_one).1 h1) (show γ.collar i _ = _ by rw [← hg0, hgt z hzU]; rfl)
      have hv : S.fibreVelocity (g z).1 =
          (T (0, 1) : EuclideanSpace ℝ (Fin 3)) := by
        rw [hT, hg0]
        rfl
      have hA1 := (γ.injective_mfderiv_collarCover i z).2
      have h2 : T (0, 1) = T (c • B 1) := by
        rw [map_smul, ← hTB, ← hv]
        exact hc.trans (congrArg (c • ·) hA1.symm)
      have h3 := congrArg Prod.snd ((htd (g z)).1 h2)
      rw [Prod.smul_snd, hB2, h0, smul_zero] at h3
      exact one_ne_zero h3
  exact ⟨U, fun z => (g z).2, hUo, hf, hclosed, hper, fun z => S.mem_carrier_iff _,
    fun z hz => (key z hz).1, fun z hz => (key z hz).2⟩

variable {S}

/-- An injective path in the trace over an annulus is off the edges at inner times. -/
theorem abs_im_lt_of_path {i : Fin γ.numAnnuli} {c : ℝ → M} {a b s : ℝ} (hs : s ∈ Ioo a b)
    (hc : ContinuousOn c (Icc a b)) (hi : InjOn c (Icc a b))
    (hmem : ∀ t ∈ Icc a b, c t ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) {z : ℂ}
    (hz : γ.collarCover i z = c s) : |z.im| < 1 := by
  obtain ⟨U, f, h⟩ := S.exists_isCrossingCurve i
  obtain ⟨e, he, hec⟩ := γ.exists_lift_collarCover i (hs.1.trans hs.2).le hc fun t ht => by
    obtain ⟨p, -, hp⟩ := (hmem t ht).2
    exact ⟨p, hp⟩
  have key := h.abs_im_lt_of_path hs he.continuousOn
    (fun x hx y hy hxy => hi hx hy (by rw [← hec x hx, ← hec y hy, hxy]))
    (fun t ht => by
      show γ.collarCover i (e t) ∈ S.carrier
      rw [hec t ht]
      exact (hmem t ht).1)
    fun t ht => (γ.collarCover_mem_annulus i _).1 (by rw [hec t ht]; exact (hmem t ht).2)
  obtain ⟨k, hk⟩ := (γ.collarCover_eq_iff i _ _).1
    ((hec s (Ioo_subset_Icc_self hs)).trans hz.symm)
  simpa [hk] using key

/-- A component of the trace in an annulus that is a circle misses the edges. -/
theorem abs_im_lt_of_circle {i : Fin γ.numAnnuli} {C : Set M} (Φ : ↥C ≃ₜ Circle)
    (hC : C ⊆ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) {z : ℂ}
    (hz : γ.collarCover i z ∈ C) : |z.im| < 1 := by
  set w := Φ ⟨_, hz⟩ with hw
  refine abs_im_lt_of_path (c := fun θ => (Φ.symm (w * Circle.exp θ) : M)) (a := -1) (b := 1)
    (s := 0) (by norm_num) (by fun_prop) (fun x hx y hy hxy => ?_) (fun θ _ => hC (Φ.symm _).2)
    (by simp [hw])
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (mul_left_cancel (Φ.symm.injective (Subtype.ext hxy)))
  have hp : (2 : ℝ) < 2 * π := by linarith [Real.two_le_pi]
  have : k = 0 := by
    by_contra hk0
    have h3 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h4 : |(k : ℝ)| * (2 * π) ≤ 2 := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hk]
    nlinarith
  simpa [this] using hk

/-- Points of the trace in the strip that a connected piece joins are over one component. -/
theorem collarCover_mem_component {i : Fin γ.numAnnuli} {y : M} {P : Set ℂ}
    (hP : IsPreconnected P) (hPΓ : P ⊆ γ.collarCover i ⁻¹' S.carrier)
    (hP1 : ∀ w ∈ P, |w.im| ≤ 1) {a b : ℂ} (ha : a ∈ P) (hb : b ∈ P)
    (hay : γ.collarCover i a ∈ connectedComponentIn
      (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y) :
    γ.collarCover i b ∈ connectedComponentIn
      (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y := by
  rw [connectedComponentIn_eq hay]
  refine (hP.image _
    (γ.contMDiff_collarCover i).continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ ha) ?_ (mem_image_of_mem _ hb)
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨hPΓ hw, (γ.collarCover_mem_annulus i w).2 (hP1 w hw)⟩

/-- No component of the trace of a good surface in an annulus is a circle like the suture. -/
theorem IsGood.not_isSutureLikeCircle (hS : S.IsGood) (i : Fin γ.numAnnuli) {y : M}
    (hy : y ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    ¬IsSutureLikeCircle γ S.tube i
      (connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y) := by
  set C := connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y with hC
  rintro ⟨⟨Φ⟩, -, -⟩
  obtain ⟨U, f, h⟩ := S.exists_isCrossingCurve i
  obtain ⟨⟨⟨x, t⟩, ht, hxy⟩, hyA⟩ := hy
  obtain rfl : t = 0 := ht
  have hx : x ∈ (𝓡∂ 2).boundary S.Surface := (S.isDecomposingTube.2.2.2.1 (x, 0)).1 (by
    obtain ⟨p, -, hp⟩ := hyA
    rw [hxy, ← hp]
    exact γ.collar_subset i (mem_range_self p))
  set T : Set S.Surface := {x | S.tube (x, 0) ∈ C} with hT
  have hτ : Continuous fun x => S.tube (x, (0 : ℝ)) :=
    S.isDecomposingTube.1.continuous.comp (continuous_id.prodMk continuous_const)
  have hCsub := connectedComponentIn_subset (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y
  have hCc : IsClosed C := by
    have : CompactSpace ↥C := Φ.symm.compactSpace
    exact (isCompact_iff_compactSpace.2 this).isClosed
  have hyC : y ∈ C := mem_connectedComponentIn ⟨⟨(x, 0), rfl, hxy⟩, hyA⟩
  have hopen : ∀ b : (𝓡∂ 2).boundary S.Surface, (b : S.Surface) ∈ T →
      Subtype.val ⁻¹' T ∈ 𝓝 b := by
    intro b hbT
    obtain ⟨p, -, hp⟩ := (hCsub hbT).2
    obtain ⟨z, -, hz⟩ := γ.exists_collarCover_eq i p
    have hqz : γ.collarCover i z = S.tube (b, 0) := hz.trans hp
    have hzC : γ.collarCover i z ∈ C := hqz ▸ hbT
    have hz1 := abs_im_lt_of_circle Φ hCsub hzC
    have hN := (h.eventually_exists_preconnected (hCsub hzC).1 hz1.le).and
      ((continuous_abs.comp continuous_im).continuousAt.eventually_lt continuousAt_const
        (show |z.im| < 1 from hz1))
    let τ : (𝓡∂ 2).boundary S.Surface → (𝓡∂ 3).boundary M := fun x =>
      ⟨S.tube (x, 0), (S.isDecomposingTube.2.2.2.1 (x.1, 0)).2 x.2⟩
    have hτc : Continuous τ := (hτ.comp continuous_subtype_val).subtype_mk _
    have hτb : τ b = ⟨γ.collarCover i z, γ.collarCover_mem_boundary i z⟩ := Subtype.ext hqz.symm
    filter_upwards [hτc.continuousAt.preimage_mem_nhds
      (hτb ▸ γ.image_mem_nhds_collarCover i hN)] with x hxN
    obtain ⟨w, ⟨hw, hw1⟩, hwx⟩ := hxN
    obtain ⟨P, hP, hPΓ, hP1, hzP, hwP⟩ := hw
      (show γ.collarCover i w ∈ S.carrier from hwx ▸ ⟨((x : S.Surface), 0), rfl, rfl⟩) hw1.le
    show S.tube ((x : S.Surface), 0) ∈ C
    rw [show S.tube ((x : S.Surface), 0) = γ.collarCover i w from hwx.symm]
    exact collarCover_mem_component hP hPΓ hP1 hzP hwP hzC
  -- the boundary component of `x` stays in `C`, which misses `R₊`
  have hclopen : IsClopen (Subtype.val ⁻¹' T : Set ((𝓡∂ 2).boundary S.Surface)) :=
    ⟨(hCc.preimage hτ).preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 hopen⟩
  have hK : connectedComponentIn ((𝓡∂ 2).boundary S.Surface) x ⊆ T := by
    rw [connectedComponentIn_eq_image hx]
    exact image_subset_iff.2 (hclopen.connectedComponent_subset
      (show S.tube (x, 0) ∈ C from hxy ▸ hyC))
  obtain ⟨x', hx', hR⟩ := hS.meets_rPlus x hx
  have hx'C : S.tube (x', 0) ∈ C := hK hx'
  obtain ⟨p, -, hp⟩ := (hCsub hx'C).2
  obtain ⟨z, hzp, hz⟩ := γ.exists_collarCover_eq i p
  have h1 := abs_im_lt_of_circle Φ hCsub (hz.trans hp ▸ hx'C : γ.collarCover i z ∈ C)
  rw [← hp, γ.mem_rPlus_iff] at hR
  rw [hzp, abs_lt] at h1
  linarith [h1.2]

/-- A strip motion makes a surface vertical over a collar up to height three when no component of
its trace in the annulus is a circle like the suture. -/
theorem exists_stripMotion_collarCover_of_forall_not_circle (i : Fin γ.numAnnuli)
    (hno : ∀ y ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}, ¬IsSutureLikeCircle γ S.tube i
      (connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y)) :
    ∃ G, IsStripMotion G ∧ ∀ z z' : ℂ, |z.im| ≤ 3 → |z'.im| ≤ 3 → z.re = z'.re →
      z ∈ G 1 '' (γ.collarCover i ⁻¹' S.carrier) →
        z' ∈ G 1 '' (γ.collarCover i ⁻¹' S.carrier) := by
  obtain ⟨U, f, h⟩ := S.exists_isCrossingCurve i
  refine h.exists_stripMotion fun z hz hz1 => ?_
  set y := γ.collarCover i z with hy
  have hyF : y ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
    ⟨hz, (γ.collarCover_mem_annulus i z).2 hz1⟩
  rcases S.isDecomposingTube.2.2.2.2.2.2 i y hyF with hC | hC
  swap
  · exact absurd hC (hno y hyF)
  obtain ⟨⟨φ, w₀, w₁, h0, h1⟩, -⟩ := hC
  have hCsub := connectedComponentIn_subset (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y
  set c : ℝ → M := fun t => (φ (projIcc 0 1 zero_le_one t) : M) with hc
  have hcmem : ∀ t, c t ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := fun t =>
    hCsub (φ _).2
  obtain ⟨e, he, hec⟩ := γ.exists_lift_collarCover i zero_le_one (c := c) (by fun_prop)
    fun t _ => by
      obtain ⟨p, -, hp⟩ := (hcmem t).2
      exact ⟨p, hp⟩
  have hend : ∀ (t : ℝ) (w : Circle) (s : ℝ), t ∈ Icc (0 : ℝ) 1 → c t = γ.collar i (w, s) →
      (e t).im = s := fun t w s ht h => by
    obtain ⟨z', hz', hq⟩ := γ.exists_collarCover_eq i (w, s)
    obtain ⟨k, hk⟩ := (γ.collarCover_eq_iff i _ _).1 ((hec t ht).trans (h.trans hq.symm))
    simp [hk, hz']
  refine ⟨e, ⟨he.continuousOn, fun t ht => ?_, fun t ht => ?_,
    hend 0 w₀ _ (by simp) (by simpa [hc] using h0), hend 1 w₁ _ (by simp) (by simpa [hc] using h1),
    fun s hs t ht k hk => ?_, fun P hP hPΓ hP1 ⟨a, ha, s, hs, k, hk⟩ b hb => ?_⟩, ?_⟩
  · show γ.collarCover i (e t) ∈ S.carrier
    rw [hec t ht]
    exact (hcmem t).1
  · exact (γ.collarCover_mem_annulus i _).1 (by rw [hec t ht]; exact (hcmem t).2)
  · have hst : s = t := by
      have h2 : c s = c t := by
        rw [← hec s hs, ← hec t ht, (γ.collarCover_eq_iff i _ _).2 ⟨k, hk⟩]
      simpa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] using φ.injective (Subtype.ext h2)
    subst hst
    refine ⟨rfl, ?_⟩
    simpa [Real.pi_ne_zero] using hk
  · have haC : γ.collarCover i a ∈
        connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) y := by
      rw [(γ.collarCover_eq_iff i _ _).2 ⟨k, hk⟩, hec s hs]
      exact (φ _).2
    have hbC := collarCover_mem_component hP hPΓ hP1 ha hb haC
    obtain ⟨r, hr⟩ := φ.surjective ⟨_, hbC⟩
    exact ⟨r, r.2, (γ.collarCover_eq_iff i _ _).1 (by
      rw [hec r r.2]
      simp [hc, hr])⟩
  · obtain ⟨r, hr⟩ := φ.surjective ⟨y, mem_connectedComponentIn hyF⟩
    exact ⟨r, r.2, (γ.collarCover_eq_iff i _ _).1 (by
      rw [hec r r.2]
      simp [hc, hr, hy])⟩

/-- A strip motion makes a good surface vertical over a collar up to height three. -/
theorem IsGood.exists_stripMotion_collarCover (hS : S.IsGood) (i : Fin γ.numAnnuli) :
    ∃ G, IsStripMotion G ∧ ∀ z z' : ℂ, |z.im| ≤ 3 → |z'.im| ≤ 3 → z.re = z'.re →
      z ∈ G 1 '' (γ.collarCover i ⁻¹' S.carrier) →
        z' ∈ G 1 '' (γ.collarCover i ⁻¹' S.carrier) :=
  exists_stripMotion_collarCover_of_forall_not_circle i fun _ hy => hS.not_isSutureLikeCircle i hy

end DecomposingSurface

end Sutured
