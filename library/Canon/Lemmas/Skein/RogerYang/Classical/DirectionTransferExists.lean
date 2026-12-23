/-
The construction of a direction transfer.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Skein.RogerYang.Classical.DirectionTransfer
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting

/-!
# Existence of direction transfers

A closed surface is a smooth retract of an open set of a Euclidean space.  A short step along a
tangent vector, retracted to the surface, does not come back to its starting point, so the end of
its lift to the hyperbolic plane gives a direction there.  The chord to a nearby point of a
differentiable curve is a short step along the mean velocity, which is homotopic to the velocity.

## Main definitions

* `Skein.RogerYang.Classical.IsGoodStep`: the steps that do not come back.

## Main statements

* `Skein.RogerYang.Classical.exists_isDirectionTransfer`: the construction.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

section Steps

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {W : Set E} {R : E → F}

/-- The step of length `τ` from `b` along `w` is good: all shorter steps stay in `W` and none
comes back under `R`. -/
def IsGoodStep (W : Set E) (R : E → F) (b w : E) (τ : ℝ) : Prop :=
  ∀ σ ∈ Ioc 0 τ, b + σ • w ∈ W ∧ R (b + σ • w) ≠ R b

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Shorter steps are good. -/
theorem IsGoodStep.mono {b w : E} {τ τ' : ℝ} (h : IsGoodStep W R b w τ) (hτ : τ' ≤ τ) :
    IsGoodStep W R b w τ' :=
  fun σ hσ => h σ ⟨hσ.1, hσ.2.trans hτ⟩

/-- Near a vector that the derivative does not kill, short steps are good. -/
theorem eventually_isGoodStep (hW : IsOpen W) (hR : ContDiffOn ℝ 1 R W) {b₀ w₀ : E}
    (hb : b₀ ∈ W) (hw : fderiv ℝ R b₀ w₀ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in 𝓝 (b₀, w₀), IsGoodStep W R q.1 q.2 c := by
  set A := fderiv ℝ R b₀
  have hs : HasStrictFDerivAt R A b₀ :=
    (hR.contDiffAt (hW.mem_nhds hb)).hasStrictFDerivAt one_ne_zero
  have hm : 0 < ‖A w₀‖ := norm_pos_iff.2 hw
  set ε := ‖A w₀‖ / (2 * (‖w₀‖ + 1))
  have hε : 0 < ε := by positivity
  have h1 := (hs.isLittleO.def hε)
  have hcont : Tendsto (fun z : (E × E) × ℝ => (z.1.1 + z.2 • z.1.2, z.1.1))
      (𝓝 ((b₀, w₀), 0)) (𝓝 (b₀, b₀)) := by
    have : Continuous fun z : (E × E) × ℝ => (z.1.1 + z.2 • z.1.2, z.1.1) := by fun_prop
    simpa using this.tendsto ((b₀, w₀), (0 : ℝ))
  have h2 := hcont.eventually (h1.and
    (continuous_fst.continuousAt.eventually (hW.mem_nhds (show (b₀, b₀).1 ∈ W from hb))))
  rw [nhds_prod_eq] at h2
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 h2
  obtain ⟨c, hc, hcQ⟩ := Metric.eventually_nhds_iff.1 hQ
  have h3 : ∀ᶠ q : E × E in 𝓝 (b₀, w₀), ‖A w₀‖ / 2 < ‖A q.2‖ ∧ ‖q.2‖ < ‖w₀‖ + 1 :=
    ((A.continuous.comp continuous_snd).norm.continuousAt.eventually
      (lt_mem_nhds (show ‖A w₀‖ / 2 < ‖A (Prod.snd (b₀, w₀))‖ from half_lt_self hm))).and
      (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by simp)))
  refine ⟨c / 2, half_pos hc, (hP.and h3).mono fun q hq σ hσ => ?_⟩
  obtain ⟨hle, hmem⟩ := hPQ hq.1 (hcQ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ.1]
    linarith [hσ.2]) : Q σ)
  refine ⟨hmem, fun e => ?_⟩
  simp only [e, sub_self, add_sub_cancel_left, map_smul, zero_sub, norm_neg, norm_smul] at hle
  have h4 : ε * ‖q.2‖ < ‖A q.2‖ := by
    have h5 : ε * (‖w₀‖ + 1) = ‖A w₀‖ / 2 := by
      simp only [ε]
      field_simp
    nlinarith [hq.2.1, hq.2.2]
  have : ‖σ‖ * (ε * ‖q.2‖) < ‖σ‖ * ‖A q.2‖ := mul_lt_mul_of_pos_left h4 (norm_pos_iff.2 hσ.1.ne')
  linarith

/-- Short steps are good near a compact set of vectors that the derivative does not kill. -/
theorem exists_isGoodStep_of_isCompact (hW : IsOpen W) (hR : ContDiffOn ℝ 1 R W)
    {C : Set (E × E)} (hC : IsCompact C) (hCG : ∀ q ∈ C, q.1 ∈ W ∧ fderiv ℝ R q.1 q.2 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in 𝓝ˢ C, IsGoodStep W R q.1 q.2 c := by
  refine hC.induction_on (p := fun s => ∃ c : ℝ, 0 < c ∧ ∀ᶠ q in 𝓝ˢ s, IsGoodStep W R q.1 q.2 c)
    ⟨1, one_pos, by simp⟩ ?_ ?_ fun q hq => ?_
  · rintro s t hst ⟨c, hc, h⟩
    exact ⟨c, hc, h.filter_mono (nhdsSet_mono hst)⟩
  · rintro s t ⟨c, hc, h⟩ ⟨c', hc', h'⟩
    refine ⟨min c c', lt_min hc hc', ?_⟩
    rw [nhdsSet_union, eventually_sup]
    exact ⟨h.mono fun _ hq => hq.mono (min_le_left _ _),
      h'.mono fun _ hq => hq.mono (min_le_right _ _)⟩
  · obtain ⟨c, hc, h⟩ := eventually_isGoodStep hW hR (hCG q hq).1 (hCG q hq).2
    obtain ⟨O, hO, hOo, hqO⟩ := eventually_nhds_iff.1 h
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hqO), c, hc,
      eventually_nhdsSet_iff_forall.2 fun p hp => eventually_nhds_iff.2 ⟨O, hO, hOo, hp⟩⟩

/-- A continuous choice of good steps. -/
theorem exists_continuous_isGoodStep [FiniteDimensional ℝ E] (hW : IsOpen W)
    (hR : ContDiffOn ℝ 1 R W) :
    ∃ δ : C({q : E × E // q.1 ∈ W ∧ fderiv ℝ R q.1 q.2 ≠ 0}, ℝ),
      ∀ q, 0 < δ q ∧ IsGoodStep W R q.1.1 q.1.2 (δ q) :=
  exists_continuous_forall_mem_convex_of_local_const
    (t := fun q : {q : E × E // q.1 ∈ W ∧ fderiv ℝ R q.1 q.2 ≠ 0} =>
      {c | 0 < c ∧ IsGoodStep W R q.1.1 q.1.2 c})
    (fun q => OrdConnected.convex ⟨fun _ ha _ hb _ hx =>
      ⟨lt_of_lt_of_le ha.1 hx.1, hb.2.mono hx.2⟩⟩)
    fun q => by
      obtain ⟨c, hc, hev⟩ := eventually_isGoodStep hW hR q.2.1 q.2.2
      exact ⟨c, (continuous_subtype_val.continuousAt.eventually hev).mono fun _ h => ⟨hc, h⟩⟩

end Steps

section Lifts

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {p : ℍ → S}

/-- A family of paths in the open surface lifts to the plane from given starting points. -/
theorem exists_lift_family (hι : IsEmbedding ι) (cov : IsCoveringMap p) {X : Type*}
    [TopologicalSpace X] (z : C(X, ℍ)) (G : C(unitInterval × X, Sbar)) (hG : ∀ q, G q ∈ range ι)
    (h0 : ∀ x, G (0, x) = ι (p (z x))) :
    ∃ L : C(unitInterval × X, ℍ), (∀ x, L (0, x) = z x) ∧ ∀ q, ι (p (L q)) = G q := by
  choose g hg using hG
  have hgc : Continuous g := hι.continuous_iff.2 (G.continuous.congr fun q => (hg q).symm)
  have h0' : ∀ x, (⟨g, hgc⟩ : C(unitInterval × X, S)) (0, x) = p (z x) := fun x =>
    hι.injective ((hg _).trans (h0 x))
  exact ⟨cov.liftHomotopy ⟨g, hgc⟩ z h0', fun x => cov.liftHomotopy_zero _ _ h0' x, fun q => by
    rw [← hg q]
    exact congrArg ι (congrFun (cov.liftHomotopy_lifts _ _ h0') q)⟩

/-- A lifted path and a translate with the same start and the same image agree. -/
theorem lift_smul_eq (hι : IsEmbedding ι) (cov : IsCoveringMap p) {T : SL(2, ℝ)}
    (hT : ∀ w, p (T • w) = p w) {f g : unitInterval → ℍ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ σ, ι (p (f σ)) = ι (p (g σ))) (h0 : f 0 = T • g 0) (σ : unitInterval) : f σ = T • g σ :=
  congrFun (cov.eq_of_comp_eq hf ((continuous_const_smul T).comp hg)
    (funext fun τ => (hι.injective (h τ)).trans (hT _).symm) 0 h0) σ

end Lifts

section Euclidean

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {n : ℕ} {e : Sbar → EuclideanSpace ℝ (Fin n)}

/-- A tangent vector in the coordinates of a map to a Euclidean space: the image of its foot and
the image of the vector. -/
def embVec (e : Sbar → EuclideanSpace ℝ (Fin n)) (ξ : TangentBundle (𝓡 2) Sbar) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  tangentBundleModelSpaceHomeomorph (𝓡 n) (tangentMap (𝓡 2) (𝓡 n) e ξ)

/-- These coordinates are continuous. -/
theorem continuous_embVec (he : ContMDiff (𝓡 2) (𝓡 n) ∞ e) : Continuous (embVec e) :=
  (tangentBundleModelSpaceHomeomorph (𝓡 n)).continuous.comp
    (he.continuous_tangentMap (by simp))

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The velocity in these coordinates of a differentiable curve. -/
theorem hasDerivAt_embVec (he : ContMDiff (𝓡 2) (𝓡 n) ∞ e) {y : ℝ → Sbar} {ε : ℝ}
    (hy : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) y ε) :
    HasDerivAt (fun t => e (y t))
      (embVec e ⟨y ε, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) y ε (1 : ℝ)⟩).2 ε := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) (e ∘ y) ε :=
    (he.mdifferentiableAt (by simp)).comp ε hy
  have h1 := (mdifferentiableAt_iff_differentiableAt.1 hc).hasFDerivAt.hasDerivAt
  rw [← mfderiv_eq_fderiv, mfderiv_comp ε (he.mdifferentiableAt (by simp)) hy] at h1
  exact h1

variable {r : EuclideanSpace ℝ (Fin n) → Sbar} {W : Set (EuclideanSpace ℝ (Fin n))}

omit [IsManifold (𝓡 2) ∞ Sbar] in
/-- The retraction fixes the tangent vectors of the surface, which are not zero. -/
theorem fderiv_embVec (he : ContMDiff (𝓡 2) (𝓡 n) ∞ e) (hW : IsOpen W)
    (hr : ContMDiffOn (𝓡 n) (𝓡 2) ∞ r W) (hmem : ∀ x, e x ∈ W) (hinv : ∀ x, r (e x) = x)
    (ξ : TangentBundle (𝓡 2) Sbar) (hξ : ξ.2 ≠ 0) :
    fderiv ℝ (e ∘ r) (e ξ.1) (embVec e ξ).2 ≠ 0 := by
  have he1 : MDifferentiableAt (𝓡 2) (𝓡 n) e ξ.1 := he.mdifferentiableAt (by simp)
  have hr1 : MDifferentiableAt (𝓡 n) (𝓡 2) r (e ξ.1) :=
    (hr.contMDiffAt (hW.mem_nhds (hmem _))).mdifferentiableAt (by simp)
  have hre : MDifferentiableAt (𝓡 n) (𝓡 n) (e ∘ r) (e ξ.1) :=
    MDifferentiableAt.comp (e ξ.1) ((hinv ξ.1).symm ▸ he1) hr1
  have h1 : fderiv ℝ (e ∘ r) (e ξ.1) (embVec e ξ).2 = (embVec e ξ).2 := by
    have h := mfderiv_comp ξ.1 hre he1
    have hid : (e ∘ r) ∘ e = e := funext fun x => by simp [hinv]
    rw [hid] at h
    rw [← mfderiv_eq_fderiv]
    exact (congrArg (fun L => L ξ.2) h).symm
  rw [h1]
  intro h0
  have h := mfderiv_comp ξ.1 hr1 he1
  have hid : r ∘ e = id := funext hinv
  rw [hid, mfderiv_id] at h
  have h2 := congrArg (fun L => L ξ.2) h
  change ξ.2 = mfderiv (𝓡 n) (𝓡 2) r (e ξ.1) (embVec e ξ).2 at h2
  exact hξ (h2.trans ((congrArg _ h0).trans (map_zero _)))

end Euclidean

section Existence

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [CompactSpace Sbar] [T2Space Sbar] {S : Type*} [TopologicalSpace S]
  {ι : S → Sbar} {p : ℍ → S}

/-- **Direction transfers exist** for every covering of an open subsurface by the hyperbolic
plane. -/
theorem exists_isDirectionTransfer (hι : IsOpenEmbedding ι) (cov : IsCoveringMap p) :
    ∃ D, IsDirectionTransfer ι p D := by
  classical
  have : Nonempty Sbar := ⟨ι (p UpperHalfPlane.I)⟩
  obtain ⟨n, e, W₀, r, he, hW₀, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction
    (n := 2) (M := Sbar)
  have hrc : ContinuousOn r W₀ := hr.continuousOn
  set W : Set (EuclideanSpace ℝ (Fin n)) := W₀ ∩ r ⁻¹' range ι with hWdef
  have hW : IsOpen W := hrc.isOpen_inter_preimage hW₀ hι.isOpen_range
  set R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := e ∘ r
  have hR : ContDiffOn ℝ 1 R W :=
    ((contMDiffOn_iff_contDiffOn.1 (he.comp_contMDiffOn hr)).mono inter_subset_left).of_le
      (by simp)
  obtain ⟨δ, hδ⟩ := exists_continuous_isGoodStep hW hR
  have hrW : ContinuousOn r W := hrc.mono inter_subset_left
  -- the coordinates of a lifted vector
  let X := ↥(tangentPoints ι p)
  let B : X → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) := fun q =>
    (e (ι (p q.1.1)), (embVec e q.1.2.1).2)
  have hBc : Continuous B :=
    (he.continuous.comp (hι.continuous.comp (cov.continuous.comp
      (continuous_fst.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp ((continuous_embVec he).comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))))
  have hBW : ∀ q : X, (B q).1 ∈ W := fun q => ⟨hmem _, by
    show r (e _) ∈ range ι
    rw [hinv]
    exact mem_range_self _⟩
  have hB0 : ∀ q : X, fderiv ℝ R (B q).1 (B q).2 ≠ 0 := fun q => by
    have h := fderiv_embVec he hW₀ hr hmem hinv q.1.2.1 q.1.2.2
    have e' : q.1.2.1.1 = ι (p q.1.1) := q.2.symm
    rwa [e'] at h
  let d : X → ℝ := fun q => δ ⟨B q, hBW q, hB0 q⟩
  have hdc : Continuous d := δ.continuous.comp (hBc.subtype_mk _)
  have hd : ∀ q, 0 < d q ∧ IsGoodStep W R (B q).1 (B q).2 (d q) := fun q => hδ _
  -- steps stay in the open surface
  have hGW : ∀ x : unitInterval × X,
      (B x.2).1 + ((x.1 : ℝ) * d x.2) • (B x.2).2 ∈ W := fun x => by
    rcases x.1.2.1.eq_or_lt with h | h
    · simpa [← h] using hBW x.2
    · exact ((hd x.2).2 _ ⟨mul_pos h (hd x.2).1,
        mul_le_of_le_one_left (hd x.2).1.le x.1.2.2⟩).1
  obtain ⟨L, hL0, hL⟩ := exists_lift_family hι.isEmbedding cov
    (⟨fun q : X => q.1.1, continuous_fst.comp continuous_subtype_val⟩ : C(X, ℍ))
    ⟨fun x => r ((B x.2).1 + ((x.1 : ℝ) * d x.2) • (B x.2).2), hrW.comp_continuous
      ((hBc.fst.comp continuous_snd).add (((continuous_subtype_val.comp continuous_fst).mul
        (hdc.comp continuous_snd)).smul (hBc.snd.comp continuous_snd))) hGW⟩
    (fun x => (hGW x).2) (fun q => by simp [B, hinv])
  let D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ := fun q =>
    if h : q ∈ tangentPoints ι p then secantDir q.1 (L (1, ⟨q, h⟩)) else 0
  have hD : ∀ q : X, D q.1 = secantDir q.1.1 (L (1, q)) := fun q => dif_pos q.2
  refine ⟨D, ⟨?_, fun q hq => ?_, fun T hT q hq => ?_, ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun q => (hD q).symm
    exact continuousOn_univ.1 (continuousOn_secantDir
      (continuous_fst.comp continuous_subtype_val).continuousOn
      (L.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
  · rw [hD ⟨q, hq⟩]
    refine secantDir_ne_zero fun hz => (hd ⟨q, hq⟩).2 _ ⟨(hd ⟨q, hq⟩).1, le_rfl⟩ |>.2 ?_
    have h := hL (1, ⟨q, hq⟩)
    rw [hz] at h
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul] at h
    show e (r _) = e (r (e _))
    rw [hinv, ← h]
  · have hq' : (T • q.1, q.2) ∈ tangentPoints ι p := (congrArg ι (hT q.1)).trans hq
    rw [hD ⟨q, hq⟩, hD ⟨_, hq'⟩]
    have hBeq : B ⟨_, hq'⟩ = B ⟨q, hq⟩ := by simp [B, hT]
    have hdeq : d ⟨_, hq'⟩ = d ⟨q, hq⟩ := congrArg δ (Subtype.ext hBeq)
    have h := lift_smul_eq hι.isEmbedding cov hT (f := fun σ => L (σ, ⟨_, hq'⟩))
      (g := fun σ => L (σ, ⟨q, hq⟩)) (L.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun σ => by rw [hL, hL]; simp only [ContinuousMap.coe_mk, hBeq, hdeq])
      (by simp [hL0]) 1
    rw [h]
    exact carriesFrame_secantDir T _ _
  -- the path whose lift gives the homotopy, for any curve
  let path : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → unitInterval →
      EuclideanSpace ℝ (Fin n) := fun z v y ε s σ =>
    let w := (embVec e v.1).2
    let b := e (ι (p z))
    let τ := if h : (z, v) ∈ tangentPoints ι p then
      d ⟨(z, v), h⟩ + min 1 (2 * s) * (ε - d ⟨(z, v), h⟩) else 0
    let t : ℝ := projIcc (0 : ℝ) 1 zero_le_one (2 * s - 1)
    b + ((σ : ℝ) * τ) • ((1 - t) • w + t • (if (σ : ℝ) * ε = 0 then w else
      ((σ : ℝ) * ε)⁻¹ • (e (y ((σ : ℝ) * ε)) - b)))
  let Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ := fun z v y ε s =>
    if h : ∃ l : C(unitInterval, ℍ), l 0 = z ∧ ∀ σ, ι (p (l σ)) = r (path z v y ε s σ) then
      secantDir z (h.choose 1) else 0
  refine ⟨Φ, ?_⟩
  intro K hK z v y η hη hzc hvc hzv hyd hyc hy0
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let q₀ : K → X := fun x => ⟨(z x, v x), hzv x x.2⟩
  have hq₀ : Continuous q₀ := (hzc.domRestrict.prodMk hvc.domRestrict).subtype_mk _
  have hb : ∀ x : K, (B (q₀ x)).1 = e (y x 0) := fun x =>
    congrArg e ((hzv x x.2).trans (congrArg Bundle.TotalSpace.proj (hy0 x x.2)).symm)
  -- the velocities and their means
  let vel : (ℝ × ℝ) × ℝ → TangentBundle (𝓡 2) Sbar := fun q =>
    ⟨y q.1 q.2, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (y q.1) q.2 (1 : ℝ)⟩
  let f : K → ℝ → EuclideanSpace ℝ (Fin n) := fun x u =>
    (embVec e (vel (x, projIcc 0 η hη.le u))).2
  have hf : Continuous (fun q : K × ℝ => f q.1 q.2) :=
    ((continuous_embVec he).comp (hyc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_snd)))
      fun q => mk_mem_prod q.1.2 (Subtype.coe_prop _))).snd
  have hf0 : ∀ x, f x 0 = (B (q₀ x)).2 := fun x => by
    show (embVec e (vel (x.1, ↑(projIcc 0 η hη.le 0)))).2 = (embVec e (v x.1).1).2
    rw [projIcc_left, ← hy0 x x.2]
  let Sl : K → ℝ → EuclideanSpace ℝ (Fin n) := fun x ε => ∫ u in (0 : ℝ)..1, f x (ε * u)
  have hSl : Continuous (fun q : K × ℝ => Sl q.1 q.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := MeasureTheory.volume)
      (f := fun (q : K × ℝ) u => f q.1 (q.2 * u))
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).mul continuous_snd))) 0 1
  have hSl0 : ∀ x, Sl x 0 = (B (q₀ x)).2 := fun x => by simp [Sl, hf0]
  have hSly : ∀ x, ∀ ε ∈ Icc 0 η, (B (q₀ x)).1 + ε • Sl x ε = e (y x ε) := fun x ε hε => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := ε)
      (f := fun u => e (y x u)) (f' := f x) (fun u hu => ?_)
      ((hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 ε)
    · simp only [Sl]
      rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one, h, hb,
        add_sub_cancel]
    · rw [uIcc_of_le hε.1] at hu
      have hu' : u ∈ Icc 0 η := ⟨hu.1, hu.2.trans hε.2⟩
      simp only [f, projIcc_of_mem hη.le hu']
      exact hasDerivAt_embVec he (hyd x x.2 u hu')
  -- good steps near the velocities
  obtain ⟨c, hc, hev⟩ := exists_isGoodStep_of_isCompact hW hR
    (C := range fun x => B (q₀ x)) (isCompact_range (hBc.comp hq₀))
    (by rintro _ ⟨x, rfl⟩; exact ⟨hBW _, hB0 _⟩)
  obtain ⟨O, hO, hCO, hgood⟩ := eventually_nhdsSet_iff_exists.1 hev
  let slope : K → ℝ → ℝ → EuclideanSpace ℝ (Fin n) := fun x t ε =>
    (1 - t) • (B (q₀ x)).2 + t • Sl x ε
  have hslope : Continuous fun a : ℝ × (K × ℝ) => slope a.2.1 a.2.2 a.1 := by
    exact ((continuous_const.sub continuous_snd.snd).smul
      ((hBc.comp hq₀).snd.comp continuous_snd.fst)).add
      (continuous_snd.snd.smul (hSl.comp (continuous_snd.fst.prodMk continuous_fst)))
  have htube : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ a ∈ (univ : Set (K × unitInterval)),
      ((B (q₀ a.1)).1, slope a.1 a.2 ε) ∈ O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun a _ => ?_
    refine (Continuous.continuousAt ?_).eventually_mem (hO.mem_nhds ?_)
    · exact ((hBc.comp hq₀).fst.comp continuous_snd.fst).prodMk
        (hslope.comp (continuous_fst.prodMk (continuous_snd.fst.prodMk
          (continuous_subtype_val.comp continuous_snd.snd))))
    · have : slope a.1 a.2 0 = (B (q₀ a.1)).2 := by
        simp only [slope, hSl0, ← add_smul, sub_add_cancel, one_smul]
      exact this ▸ hCO ⟨a.1, rfl⟩
  obtain ⟨ρ, hρ, hρO⟩ := Metric.eventually_nhds_iff.1 htube
  set ε₀ := min η (min c (ρ / 2))
  refine ⟨ε₀, ⟨lt_min hη (lt_min hc (half_pos hρ)), min_le_left _ _⟩, ?_⟩
  have hgood2 : ∀ (x : K) (t : unitInterval) (σ : ℝ), σ ∈ Icc 0 ε₀ →
      IsGoodStep W R (B (q₀ x)).1 (slope x t σ) c := fun x t σ hσ => by
    refine hgood _ (hρO ?_ (x, t) (mem_univ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hσ.1]
    linarith [hσ.2, min_le_left c (ρ / 2), min_le_right c (ρ / 2), min_le_right η (min c (ρ / 2))]
  have hend : ∀ (x : K) (u : ℝ), u ∈ Icc 0 ε₀ →
      r ((B (q₀ x)).1 + u • Sl x u) = y x u := fun x u hu => by
    rw [hSly x u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩, hinv]
  -- the steps from the velocity to the chord
  let A := K × Ioc 0 ε₀ × unitInterval
  let tt : unitInterval → unitInterval := fun s => projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)
  let τ : A → ℝ := fun a =>
    d (q₀ a.1) + min 1 (2 * (a.2.2 : ℝ)) * ((a.2.1 : ℝ) - d (q₀ a.1))
  let Γ : unitInterval × A → EuclideanSpace ℝ (Fin n) := fun a =>
    (B (q₀ a.2.1)).1 + ((a.1 : ℝ) * τ a.2) • slope a.2.1 (tt a.2.2.2) ((a.1 : ℝ) * a.2.2.1)
  have hσε : ∀ (σ : unitInterval) (ε : Ioc 0 ε₀), (σ : ℝ) * ε ∈ Icc 0 ε₀ := fun σ ε =>
    ⟨mul_nonneg σ.2.1 ε.2.1.le, (mul_le_of_le_one_left ε.2.1.le σ.2.2).trans ε.2.2⟩
  have hτ : ∀ a : A, 0 < τ a ∧ ∀ σ : unitInterval,
      IsGoodStep W R (B (q₀ a.1)).1 (slope a.1 (tt a.2.2) ((σ : ℝ) * a.2.1)) (τ a) := by
    rintro ⟨x, ⟨ε, hε⟩, s⟩
    have hd0 := hd (q₀ x)
    have hεc : ε ≤ c := hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rcases le_total (2 * (s : ℝ)) 1 with hs | hs
    · have h1 : tt s = 0 := projIcc_of_le_left _ (by linarith)
      have h2 : τ (x, ⟨ε, hε⟩, s) = (1 - 2 * (s : ℝ)) * d (q₀ x) + 2 * (s : ℝ) * ε := by
        simp only [τ, min_eq_right hs]
        ring
      refine ⟨?_, fun σ => ?_⟩
      · rw [h2]
        rcases s.2.1.eq_or_lt with h | h
        · rw [← h]
          linarith [hd0.1]
        · nlinarith [hd0.1, hε.1]
      have h0 : slope x (tt s) ((σ : ℝ) * ε) = (B (q₀ x)).2 := by
        simp only [slope, h1, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      rw [h0, h2]
      rcases le_total ε (d (q₀ x)) with h | h
      · exact hd0.2.mono (by nlinarith [s.2.1])
      · have hg := hgood2 x 0 0 ⟨le_rfl, (hε.1.trans_le hε.2).le⟩
        simp only [slope, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero] at hg
        exact hg.mono (by nlinarith [s.2.1])
    · have h1 : τ (x, ⟨ε, hε⟩, s) = ε := by
        simp only [τ, min_eq_left hs]
        ring
      rw [h1]
      exact ⟨hε.1, fun σ => (hgood2 x _ _ (hσε σ ⟨ε, hε⟩)).mono hεc⟩
  have hΓW : ∀ a, Γ a ∈ W := fun a => by
    rcases a.1.2.1.eq_or_lt with h | h
    · simpa [Γ, ← h] using hBW _
    · exact ((hτ a.2).2 a.1 _ ⟨mul_pos h (hτ a.2).1,
        mul_le_of_le_one_left (hτ a.2).1.le a.1.2.2⟩).1
  have hεc' : Continuous fun a : A => (a.2.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hsc' : Continuous fun a : A => (a.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hτc : Continuous τ :=
    ((hdc.comp hq₀).comp continuous_fst).add ((continuous_const.min (continuous_const.mul hsc')).mul
      (hεc'.sub ((hdc.comp hq₀).comp continuous_fst)))
  have hΓc : Continuous Γ :=
    ((hBc.comp hq₀).fst.comp continuous_snd.fst).add
      (((continuous_subtype_val.comp continuous_fst).mul (hτc.comp continuous_snd)).smul
        (hslope.comp (((continuous_subtype_val.comp continuous_fst).mul
          (hεc'.comp continuous_snd)).prodMk
          (continuous_snd.fst.prodMk (continuous_subtype_val.comp
            ((continuous_projIcc (h := zero_le_one) (a := (0 : ℝ)) (b := 1)).comp
              (((continuous_const (y := (2 : ℝ))).mul (hsc'.comp continuous_snd)).sub
                (continuous_const (y := (1 : ℝ))))))))))
  obtain ⟨L', hL'0, hL'⟩ := exists_lift_family hι.isEmbedding cov
    (⟨fun a : A => z a.1, hzc.domRestrict.comp continuous_fst⟩ : C(_, ℍ))
    ⟨fun a => r (Γ a), hrW.comp_continuous hΓc hΓW⟩ (fun a => (hΓW a).2)
    (fun a => by
      show r (Γ (0, a)) = ι (p (z a.1))
      simp [Γ, B, q₀, hinv])
  have hne : ∀ a, L' (1, a) ≠ z a.1 := fun a h => by
    refine ((hτ a).2 1 _ ⟨(hτ a).1, le_rfl⟩).2 ?_
    have h' := hL' (1, a)
    rw [h] at h'
    simp only [ContinuousMap.coe_mk, Γ, Icc.coe_one, one_mul] at h' ⊢
    show e (r _) = e (r (e (ι (p (z a.1)))))
    rw [hinv, h']
  -- the field of homotopies is the lift
  have hpath : ∀ (a : A) (σ : unitInterval),
      path (z a.1) (v a.1) (y a.1) a.2.1 a.2.2 σ = Γ (σ, a) := by
    rintro ⟨x, ⟨ε, hε⟩, s⟩ σ
    simp only [path, Γ, dif_pos (hzv x x.2)]
    refine congrArg (fun u => (B (q₀ x)).1 +
      ((σ : ℝ) * τ (x, ⟨ε, hε⟩, s)) • ((1 - (tt s : ℝ)) • (B (q₀ x)).2 + (tt s : ℝ) • u)) ?_
    split_ifs with h0
    · rw [h0, hSl0]
    · rw [← hSly x _ ⟨(hσε σ ⟨ε, hε⟩).1, (hσε σ ⟨ε, hε⟩).2.trans (min_le_left _ _)⟩,
        add_sub_cancel_left, inv_smul_smul₀ h0]
  have hΦ : ∀ a : A, Φ (z a.1) (v a.1) (y a.1) a.2.1 a.2.2 = secantDir (z a.1) (L' (1, a)) := by
    intro a
    have hex : ∃ l : C(unitInterval, ℍ), l 0 = z a.1 ∧
        ∀ σ, ι (p (l σ)) = r (path (z a.1) (v a.1) (y a.1) a.2.1 a.2.2 σ) :=
      ⟨L'.comp ⟨fun σ => (σ, a), by fun_prop⟩, hL'0 a, fun σ => by rw [hpath]; exact hL' (σ, a)⟩
    simp only [Φ, dif_pos hex]
    have h := lift_smul_eq hι.isEmbedding cov (T := 1) (fun w => by rw [one_smul])
      (f := fun σ => hex.choose σ) (g := fun σ => L' (σ, a)) hex.choose.continuous
      (L'.continuous.comp (continuous_id.prodMk continuous_const))
      (fun σ => by rw [hex.choose_spec.2, hpath, hL']; rfl)
      (by show hex.choose 0 = (1 : SL(2, ℝ)) • L' (0, a); rw [hex.choose_spec.1, one_smul, hL'0]
          rfl) 1
    rw [h, one_smul]
  refine ⟨?_, fun ε hε => ⟨fun x hx s hs => ?_, fun x hx => ?_,
    fun x hx x' hx' T hT hTz hv hyy s hs => ?_, fun cc hcc hc0 hcy x hx => ?_⟩⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun q =>
      (hΦ (⟨q.1.1.1, q.2.1.1⟩, ⟨q.1.1.2, q.2.1.2⟩, ⟨q.1.2, q.2.2⟩)).symm
    exact continuousOn_univ.1 (continuousOn_secantDir
      (hzc.comp_continuous
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
        fun q => q.2.1.1).continuousOn
      (L'.continuous.comp (continuous_const.prodMk
        (((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
            ((continuous_snd.comp continuous_subtype_val).subtype_mk _))))).continuousOn)
  · rw [hΦ (⟨x, hx⟩, ⟨ε, hε⟩, ⟨s, hs⟩)]
    exact secantDir_ne_zero (hne _)
  · refine (hΦ (⟨x, hx⟩, ⟨ε, hε⟩, 0)).trans ((hD (q₀ ⟨x, hx⟩)).symm ▸ ?_)
    refine congrArg (secantDir (z x)) ?_
    have h := lift_smul_eq hι.isEmbedding cov (T := 1) (fun w => by rw [one_smul])
      (f := fun σ => L' (σ, (⟨x, hx⟩, ⟨ε, hε⟩, 0))) (g := fun σ => L (σ, q₀ ⟨x, hx⟩))
      (L'.continuous.comp (continuous_id.prodMk continuous_const))
      (L.continuous.comp (continuous_id.prodMk continuous_const)) (fun σ => ?_)
      (by show L' (0, _) = (1 : SL(2, ℝ)) • L (0, _); rw [hL'0, hL0, one_smul]; rfl) 1
    · simpa using h
    rw [hL', hL]
    simp [Γ, slope, τ, tt, q₀, projIcc_of_le_left]
  · rw [hΦ (⟨x, hx⟩, ⟨ε, hε⟩, ⟨s, hs⟩), hΦ (⟨x', hx'⟩, ⟨ε, hε⟩, ⟨s, hs⟩)]
    have hBeq : B (q₀ ⟨x', hx'⟩) = B (q₀ ⟨x, hx⟩) := by
      simp only [B, q₀]
      rw [← hTz, hT, hv]
    have hdeq : d (q₀ ⟨x', hx'⟩) = d (q₀ ⟨x, hx⟩) := congrArg δ (Subtype.ext hBeq)
    have hSeq : ∀ u ∈ Icc 0 ε, Sl ⟨x', hx'⟩ u = Sl ⟨x, hx⟩ u := fun u hu => by
      rcases hu.1.eq_or_lt with rfl | hu0
      · rw [hSl0, hSl0, hBeq]
      refine smul_right_injective _ hu0.ne' ?_
      have hη' := (hu.2.trans hε.2).trans (min_le_left _ _)
      have h1 := hSly ⟨x', hx'⟩ u ⟨hu.1, hη'⟩
      have h2 := hSly ⟨x, hx⟩ u ⟨hu.1, hη'⟩
      rw [hBeq] at h1
      exact add_left_cancel (h1.trans ((congrArg e (hyy u hu)).trans h2.symm))
    have h := lift_smul_eq hι.isEmbedding cov hT
      (f := fun σ => L' (σ, (⟨x', hx'⟩, ⟨ε, hε⟩, ⟨s, hs⟩)))
      (g := fun σ => L' (σ, (⟨x, hx⟩, ⟨ε, hε⟩, ⟨s, hs⟩)))
      (L'.continuous.comp (continuous_id.prodMk continuous_const))
      (L'.continuous.comp (continuous_id.prodMk continuous_const))
      (fun σ => by
        rw [hL', hL']
        simp only [ContinuousMap.coe_mk, Γ, slope, τ, hBeq, hdeq, hSeq _
          (show (σ : ℝ) * ε ∈ Icc 0 ε from ⟨mul_nonneg σ.2.1 hε.1.le,
            mul_le_of_le_one_left hε.1.le σ.2.2⟩)])
      ((hL'0 (⟨x', hx'⟩, ⟨ε, hε⟩, ⟨s, hs⟩)).trans (by rw [hL'0]; exact hTz.symm)) 1
    rw [h, ← hTz]
    exact carriesFrame_secantDir T _ _
  set a : A := (⟨x, hx⟩, ⟨ε, hε⟩, 1)
  have hone : L' (1, a) = cc x ε := by
    have hmem : ∀ σ : unitInterval, (σ : ℝ) * ε ∈ Icc 0 ε := fun σ =>
      ⟨mul_nonneg σ.2.1 hε.1.le, mul_le_of_le_one_left hε.1.le σ.2.2⟩
    have hcσ : Continuous fun σ : unitInterval => cc x ((σ : ℝ) * ε) :=
      hcc.comp_continuous (f := fun σ : unitInterval => ((x : ℝ × ℝ), (σ : ℝ) * ε)) (by fun_prop)
        fun σ => mk_mem_prod hx (hmem σ)
    have h := lift_smul_eq hι.isEmbedding cov (T := 1) (fun w => by rw [one_smul])
      (f := fun σ => L' (σ, a)) (g := fun σ => cc x ((σ : ℝ) * ε))
      (L'.continuous.comp (continuous_id.prodMk continuous_const)) hcσ (fun σ => ?_)
      (by
        show L' (0, a) = (1 : SL(2, ℝ)) • cc x (((0 : unitInterval) : ℝ) * ε)
        rw [hL'0, one_smul, Icc.coe_zero, zero_mul]
        exact (hc0 x hx).symm) 1
    · simpa using h
    rw [hL', hcy x hx _ (hmem σ), ← hend ⟨x, hx⟩ _ (hσε σ ⟨ε, hε⟩)]
    simp only [ContinuousMap.coe_mk, Γ, slope, τ, tt, a]
    norm_num
  exact ⟨hone ▸ hne a, hone ▸ hΦ a⟩

end Existence

end Skein.RogerYang.Classical
