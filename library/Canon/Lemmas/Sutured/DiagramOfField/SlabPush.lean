/-
An isotopy of a regular level carried out by a change of the field in a slab above it.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.Sutured.DiagramOfField.Circle
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates

/-!
# Pushing a level through a slab

An isotopy of compact support of the level zero of a height flow is carried out in a slab above
the level: the field is changed on a compact set of the slab, keeping the rate of the height, so
that a point moved by the isotopy flows forward to where the point itself used to flow.  The
changed set meets only orbits through the support of the isotopy.

## Main results

* `Sutured.IsHeightFlow.exists_pushedField_track`: the field, the effect on the forward limits and
  the track of the moved forward halves; `Sutured.IsHeightFlow.exists_pushedField` without it.
* `Sutured.IsHeightFlow.tendsto_congr_above`: forward limits see the field above the start only.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The velocities at time zero of a smooth family of curves, one from each point of an open set,
form a smooth field there. -/
theorem contMDiffOn_initialVelocity {G : ℝ × M → M} {W : Set (ℝ × M)} (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ G W) {U : Set M}
    (hUW : ∀ x ∈ U, ((0 : ℝ), x) ∈ W) (h0 : ∀ x ∈ U, G (0, x) = x) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x,
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => G (t, x)) 0 (1 : ℝ)⟩ : TangentBundle (𝓡∂ 3) M)) U := by
  set K := 𝓘(ℝ, ℝ).prod (𝓡∂ 3)
  have hsec : ContMDiff (𝓡∂ 3) K.tangent ∞ fun q : M =>
      (⟨((0 : ℝ), q), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))⟩ : TangentBundle K (ℝ × M)) :=
    (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (I' := 𝓡∂ 3) (M := ℝ) (M' := M)
      (n := ∞)).comp
      ((contMDiff_const (c := (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ))).prodMk
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 3) : M → Type _)))
  refine ((hG.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hW.uniqueMDiffOn).comp
    hsec.contMDiffOn fun x hx => hUW x hx).congr fun x hx => ?_
  simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hW (hUW x hx)]
  refine Bundle.TotalSpace.ext (h0 x hx).symm (heq_of_eq ?_)
  have hd := (hG.contMDiffAt (hW.mem_nhds (hUW x hx))).mdifferentiableAt (by simp)
  exact DFunLike.congr_fun (hd.hasMFDerivAt.comp (0 : ℝ)
    ((hasMFDerivAt_id (I := 𝓘(ℝ)) (0 : ℝ)).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 3) x (0 : ℝ)))).mfderiv (1 : ℝ)

/-- The point at height `b` of the forward half that starts at the image of `x` after a push
along `φ` in the slab between `ε / 4` and `ε / 2`: it crosses the height `b` where the forward
half of the place of `x` at the moment belonging to `b` does. -/
def slabTrack {S : Type*} (g : M → ℝ) (Θ : ℝ → M → M) (ι : S → M) (φ : ℝ → S → S) (ε b : ℝ)
    (x : S) : M :=
  levelPoint g Θ b (ι (φ (1 - SmoothReparam.step (ε / 4) (ε / 2) b) x))

variable [T2Space M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M}

/-- A forward half that ends at a height is unchanged by a change of the field elsewhere. -/
theorem IsHeightFlow.eqOn_congr_above (h : IsHeightFlow v g Θ)
    {v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Ξ : ℝ → M → M} (h' : IsHeightFlow v' g Ξ) {q p : M}
    (ht : Tendsto (fun t => Θ t q) atTop (𝓝 p))
    (hvv : ∀ x, g q ≤ g x → g x ≤ g p → v' x = v x) :
    EqOn (fun t => Ξ t q) (fun t => Θ t q) (Ici 0) := by
  have hle : ∀ t, g (Θ t q) ≤ g p := fun t =>
    (h.monotone_height q).ge_of_tendsto ((h.contMDiff_height.continuous.tendsto p).comp ht) t
  intro t (ht0 : 0 ≤ t)
  have hc : IsMIntegralCurveOn (fun r => Θ r q) v' (Icc 0 t) := fun r hr => by
    have hge : g q ≤ g (Θ r q) := by simpa [h.map_zero] using h.monotone_height q hr.1
    rw [hvv _ hge (hle r)]
    exact (h.isMIntegralCurve q r).hasMFDerivWithinAt
  have h1 := h'.eq_flow_of_Icc hc (right_mem_Icc.2 ht0)
  simpa [h.map_zero] using h1.symm

/-- A forward limit above the start depends on the field only between the two heights. -/
theorem IsHeightFlow.tendsto_congr_above (h : IsHeightFlow v g Θ)
    {v' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Ξ : ℝ → M → M} (h' : IsHeightFlow v' g Ξ) {q p : M}
    (hvv : ∀ x, g q ≤ g x → g x ≤ g p → v' x = v x) :
    Tendsto (fun t => Ξ t q) atTop (𝓝 p) ↔ Tendsto (fun t => Θ t q) atTop (𝓝 p) := by
  suffices key : ∀ {u u' : ∀ x : M, TangentSpace (𝓡∂ 3) x} {A B : ℝ → M → M},
      IsHeightFlow u g A → IsHeightFlow u' g B → (∀ x, g q ≤ g x → g x ≤ g p → u' x = u x) →
      Tendsto (fun t => A t q) atTop (𝓝 p) → Tendsto (fun t => B t q) atTop (𝓝 p) from
    ⟨key h' h fun x h1 h2 => (hvv x h1 h2).symm, key h h' hvv⟩
  intro u u' A B hA hB huu ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht0
  exact (hA.eqOn_congr_above hB ht huu ht0).symm

variable [CompactSpace M]

/-- **Pushing a level through a slab, with the track.**  An isotopy `Φ` of compact support of the
level zero is carried out by a field that differs from the given one on a compact set of the slab
above the level only, with the same rate of the height: the moved point has the forward limits
above the slab of the point, and the points of its forward half are those of the slab track. -/
theorem IsHeightFlow.exists_pushedField_track (h : IsHeightFlow v g Θ)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {s ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ s) (hvw : ∀ q, |g q| ≤ s → v q = w q)
    (hne : ∀ q, g q ∈ Icc (-ε) ε → v q ≠ 0)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0})
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Set S} (hL : IsCompact L) (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ (C : Set M) (u : ∀ q : M, TangentSpace (𝓡∂ 3) q), IsCompact C ∧
      C ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Icc (ε / 4) (ε / 2)} ∧
      (∀ q ∈ C, ∃ t, Θ t q ∈ ι '' L) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q ∉ C, u q = w q) ∧
      (∀ q ∈ C, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (u q)) =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w q))) ∧
      ∀ (v' : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Ξ : ℝ → M → M), IsHeightFlow v' g Ξ →
        (∀ q, |g q| ≤ s → v' q = u q) → ∀ p, ε ≤ g p → g p ≤ s → ∀ x : S,
          (Tendsto (fun t => Ξ t (ι (Φ.map 1 x))) atTop (𝓝 p) ↔
            Tendsto (fun t => Θ t (ι x)) atTop (𝓝 p)) ∧
          (Tendsto (fun t => Θ t (ι x)) atTop (𝓝 p) → ∀ t, 0 ≤ t →
            Ξ t (ι (Φ.map 1 x)) =
              slabTrack g Θ ι (fun σ => Φ.map σ) ε (g (Ξ t (ι (Φ.map 1 x)))) x) := by
  classical
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨∅, w, isCompact_empty, empty_subset _, fun _ hq => hq.elim, hw, fun _ _ => rfl,
      fun _ hq => hq.elim,
      fun _ _ _ _ _ _ _ x => isEmptyElim x⟩
  have hgc := h.contMDiff_height.continuous
  set Ω := {q | q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Ioo (-ε) ε} with hΩ
  have hΩo : IsOpen Ω :=
    (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).inter (isOpen_Ioo.preimage hgc)
  have hnz : ∀ q ∈ Ω, v q ≠ 0 := fun q hq => hne q (Ioo_subset_Icc_self hq.2)
  have hex : ∀ q ∈ Ω, ∀ b ∈ Icc (-ε) ε, ∃ t, g (Θ t q) = b := fun q hq b hb =>
    h.exists_time_of_slab hne (Ioo_subset_Icc_self hq.2) hb
  have habs : ∀ q ∈ Ω, |g q| ≤ s := fun q hq => (abs_lt.2 hq.2).le.trans hεs
  have hιm : ∀ x, ι x ∈ Ω := fun x => by
    have hx := hιr.subset (mem_range_self x)
    exact ⟨hx.1, by rw [hx.2]; exact neg_lt_zero.2 hε, by rw [hx.2]; exact hε⟩
  have hι0 : ∀ x, g (ι x) = 0 := fun x => (hιr.subset (mem_range_self x)).2
  have h0mem : (0 : ℝ) ∈ Icc (-ε) ε := ⟨(neg_lt_zero.2 hε).le, hε.le⟩
  have hlpΩ : ∀ q ∈ Ω, ∀ b ∈ Ioo (-ε) ε, levelPoint g Θ b q ∈ Ω := fun q hq b hb =>
    ⟨h.levelPoint_mem_interior hq.1,
      (height_levelPoint (hex q hq b (Ioo_subset_Icc_self hb))).symm ▸ hb⟩
  -- the crossing point on the surface
  set P : M → S := fun q => invFun ι (levelPoint g Θ 0 q) with hP
  have hιP : ∀ q ∈ Ω, ι (P q) = levelPoint g Θ 0 q := fun q hq => invFun_eq (f := ι)
    (hιr.symm.subset ⟨h.levelPoint_mem_interior hq.1, height_levelPoint (hex q hq 0 h0mem)⟩)
  have hPι : ∀ x, ∀ b ∈ Ioo (-ε) ε, P (levelPoint g Θ b (ι x)) = x := fun x b hb => by
    refine hιe.injective ((hιP _ (hlpΩ _ (hιm x) b hb)).trans ?_)
    rw [h.levelPoint_levelPoint (hnz _ (hιm x)) (hex _ (hιm x) 0 h0mem),
      h.levelPoint_self (hnz _ (hιm x)) (hι0 x)]
  have hPs : ∀ q ∈ Ω, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ P q := fun q hq => by
    obtain ⟨π, hπs, hπe⟩ := hπ (P q)
    have hlp : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (levelPoint g Θ 0) q :=
      (h.contMDiffAt_levelPoint hq.1 (hnz q hq) (hex q hq 0 h0mem)).comp q
        (f := fun x : M => ((0 : ℝ), x)) (contMDiffAt_const.prodMk contMDiffAt_id)
    have he : ι ∘ P =ᶠ[𝓝 q] levelPoint g Θ 0 :=
      eventually_of_mem (hΩo.mem_nhds hq) hιP
    have hPc : ContinuousAt P q :=
      hιe.isInducing.continuousAt_iff.2 (hlp.continuousAt.congr he.symm)
    refine contMDiffAt_iff_target.2 ⟨hPc, ?_⟩
    refine (ContMDiffAt.comp (g := π) q ((hιP q hq) ▸ hπs) hlp).congr_of_eventuallyEq ?_
    filter_upwards [hPc.eventually hπe, he] with x hx hx'
    show extChartAt 𝓘(ℝ, ℂ) (P q) (P x) = π (levelPoint g Θ 0 x)
    rw [← hx', comp_apply, hx]
    simp
  -- the moving point over a height
  set σ : ℝ → ℝ := fun b => 1 - SmoothReparam.step (ε / 4) (ε / 2) b with hσ
  have h42 : ε / 4 < ε / 2 := by linarith
  have hσs : ContDiff ℝ ∞ σ := contDiff_const.sub (SmoothReparam.contDiff_step _ _)
  have hσ1 : ∀ b ≤ ε / 4, σ b = 1 := fun b hb => by
    simp [hσ, SmoothReparam.step_of_le h42 hb]
  have hσ0 : ∀ b, ε / 2 ≤ b → σ b = 0 := fun b hb => by
    simp [hσ, SmoothReparam.step_of_ge h42 hb]
  set X : ℝ × M → S := fun y => Φ.map (σ (g y.2 + y.1)) ((Φ.map (σ (g y.2))).symm (P y.2))
  set G : ℝ × M → M := fun y => levelPoint g Θ (g y.2 + y.1) (ι (X y)) with hG
  set W := {y : ℝ × M | y.2 ∈ Ω ∧ g y.2 + y.1 ∈ Ioo (-ε) ε}
  have hWo : IsOpen W := (hΩo.preimage continuous_snd).inter
    (isOpen_Ioo.preimage ((hgc.comp continuous_snd).add continuous_fst))
  have hGs : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ G W := fun y hy => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hg2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ × M => g y.2) y :=
      h.contMDiff_height.contMDiffAt.comp y contMDiffAt_snd
    have hσa := hσs.contMDiff
    have hX : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℂ) ∞ X y :=
      Φ.contMDiff_map.contMDiffAt.comp y
        (f := fun y : ℝ × M => (σ (g y.2 + y.1), (Φ.map (σ (g y.2))).symm (P y.2)))
        ((hσa.contMDiffAt.comp y (hg2.add contMDiffAt_fst)).prodMk
          (Φ.contMDiff_symm.contMDiffAt.comp y (f := fun y : ℝ × M => (σ (g y.2), P y.2))
            ((hσa.contMDiffAt.comp y hg2).prodMk ((hPs _ hy.1).comp y contMDiffAt_snd))))
    exact (h.contMDiffAt_levelPoint (hιm _).1 (hnz _ (hιm _))
      (hex _ (hιm _) _ (Ioo_subset_Icc_self hy.2))).comp y
      (f := fun y : ℝ × M => (g y.2 + y.1, ι (X y)))
      ((hg2.add contMDiffAt_fst).prodMk (hι.contMDiffAt.comp y hX))
  have hW0 : ∀ q ∈ Ω, ((0 : ℝ), q) ∈ W := fun q hq => ⟨hq, by simpa using hq.2⟩
  have hlp0 : ∀ q ∈ Ω, ∀ b ∈ Icc (-ε) ε,
      levelPoint g Θ b (ι (P q)) = levelPoint g Θ b q := fun q hq b hb => by
    rw [hιP q hq, h.levelPoint_levelPoint (hnz q hq) (hex q hq b hb)]
  have hG0 : ∀ q ∈ Ω, G (0, q) = q := fun q hq => by
    have hX0 : X (0, q) = P q := by
      show Φ.map (σ (g q + 0)) ((Φ.map (σ (g q))).symm (P q)) = P q
      rw [add_zero]
      exact (Φ.map (σ (g q))).toEquiv.apply_symm_apply _
    show levelPoint g Θ (g q + 0) (ι (X (0, q))) = q
    rw [hX0, add_zero, hlp0 q hq _ (Ioo_subset_Icc_self hq.2), h.levelPoint_self (hnz q hq) rfl]
  set V : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r => G (r, q)) 0 (1 : ℝ))
      with hV
  have hVs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, V q⟩ : TangentBundle (𝓡∂ 3) M)) Ω :=
    contMDiffOn_initialVelocity hWo hGs hW0 hG0
  set a : M → ℝ := fun q => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w q)) with ha
  have has : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ a :=
    contMDiffOn_univ.1 (Manifold.contMDiffOn_mfderiv_apply_field h.contMDiff_height
      hw.contMDiffOn)
  have hapos : ∀ q ∈ Ω, 0 < a q := fun q hq => by
    have := h.mfderiv_pos q (hnz q hq)
    rwa [hvw q (habs q hq)] at this
  have hGd : ∀ q ∈ Ω, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r => G (r, q)) 0
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V q)) := fun q hq => by
    have hd := ((hGs.contMDiffAt (hWo.mem_nhds (hW0 q hq))).comp (0 : ℝ)
      (f := fun r : ℝ => (r, q)) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
      (by simp)
    refine hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show _ = (1 : ℝ) • V q
    rw [one_smul]
    rfl
  -- the rate of the height
  have hgV : ∀ q ∈ Ω, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (V q)) = 1 := fun q hq => by
    have h1 : HasDerivAt (fun r => g (G (r, q)))
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (G (0, q)) (V q)) 0 :=
      Manifold.hasDerivAt_comp_of_hasMFDerivAt
        ((h.contMDiff_height _).mdifferentiableAt (by simp)) (hGd q hq)
    have h2 : HasDerivAt (fun r => g (G (r, q))) 1 0 := by
      refine ((hasDerivAt_id (0 : ℝ)).const_add (g q)).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_const_add (g q)).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (show g q + 0 ∈ Ioo (-ε) ε by simpa using hq.2))] with r hr
      exact height_levelPoint (hex _ (hιm _) _ (Ioo_subset_Icc_self hr))
    have h3 := h1.unique h2
    rwa [hG0 q hq] at h3
  set C := (fun y : ℝ × S => levelPoint g Θ y.1 (ι y.2)) '' (Icc (ε / 4) (ε / 2) ×ˢ L) with hC
  have h4m : ∀ b ∈ Icc (ε / 4) (ε / 2), b ∈ Ioo (-ε) ε := fun b hb =>
    ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hCc : IsCompact C := (isCompact_Icc.prod hL).image_of_continuousOn fun y hy =>
    ((h.contMDiffAt_levelPoint (hιm y.2).1 (hnz _ (hιm y.2))
      (hex _ (hιm y.2) _ (Ioo_subset_Icc_self (h4m _ hy.1)))).continuousAt.comp
      (f := fun y : ℝ × S => (y.1, ι y.2)) (continuous_fst.prodMk
        (hι.continuous.comp continuous_snd)).continuousAt).continuousWithinAt
  have hCsub : C ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Icc (ε / 4) (ε / 2)} := by
    rintro _ ⟨⟨b, x⟩, ⟨hb, -⟩, rfl⟩
    exact ⟨h.levelPoint_mem_interior (hιm x).1,
      (height_levelPoint (hex _ (hιm x) b (Ioo_subset_Icc_self (h4m b hb)))).symm ▸ hb⟩
  have hCL : ∀ q ∈ C, ∃ t, Θ t q ∈ ι '' L := by
    rintro _ ⟨⟨b, x⟩, ⟨-, hx⟩, rfl⟩
    exact ⟨-levelTime g Θ b (ι x), x, hx, (h.flow_neg_flow _ _).symm⟩
  have hCΩ : C ⊆ Ω := fun q hq => ⟨(hCsub hq).1, h4m _ (hCsub hq).2⟩
  -- off the compact set nothing changes
  have hVw : ∀ q ∈ Ω, q ∉ C → a q • V q = w q := fun q hq hqC => by
    have hev : (fun r => G (r, q)) =ᶠ[𝓝 (0 : ℝ)] fun r => levelPoint g Θ (g q + r) q := by
      have hσc : g q ∉ Icc (ε / 4) (ε / 2) → ∀ᶠ r in 𝓝 (0 : ℝ), σ (g q + r) = σ (g q) := by
        intro hnot
        rcases not_and_or.1 hnot with hlt | hgt
        · rw [not_le] at hlt
          filter_upwards [eventually_lt_nhds (show (0 : ℝ) < ε / 4 - g q by linarith)] with r hr
          rw [hσ1 _ hlt.le, hσ1 _ (by linarith)]
        · rw [not_le] at hgt
          filter_upwards [eventually_gt_nhds (show ε / 2 - g q < (0 : ℝ) by linarith)] with r hr
          rw [hσ0 _ hgt.le, hσ0 _ (by linarith)]
      have hXP : ∀ᶠ r in 𝓝 (0 : ℝ), X (r, q) = P q := by
        by_cases hb : g q ∈ Icc (ε / 4) (ε / 2)
        · have hPL : P q ∈ Lᶜ := fun hPL => hqC ⟨(g q, P q), ⟨hb, hPL⟩, by
            show levelPoint g Θ (g q) (ι (P q)) = q
            rw [hlp0 q hq _ (Ioo_subset_Icc_self hq.2), h.levelPoint_self (hnz q hq) rfl]⟩
          refine Eventually.of_forall fun r => ?_
          show Φ.map _ ((Φ.map (σ (g q))).symm (P q)) = P q
          have hfix : (Φ.map (σ (g q))).symm (P q) = P q :=
            (Φ.map (σ (g q))).toEquiv.symm_apply_eq.2 (Φ.map_eq_self _ _ hPL).symm
          rw [hfix, Φ.map_eq_self _ _ hPL]
        · filter_upwards [hσc hb] with r hr
          show Φ.map (σ (g q + r)) ((Φ.map (σ (g q))).symm (P q)) = P q
          rw [hr]
          exact (Φ.map (σ (g q))).toEquiv.apply_symm_apply _
      filter_upwards [hXP, (continuous_const_add (g q)).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (show g q + 0 ∈ Ioo (-ε) ε by simpa using hq.2))] with r hr hr'
      show levelPoint g Θ (g q + r) (ι (X (r, q))) = _
      rw [hr, hlp0 q hq _ (Ioo_subset_Icc_self hr')]
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r => levelPoint g Θ (g q + r) q) 0
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((a q)⁻¹ • w q)) := by
      have h1 := h.hasMFDerivAt_levelPoint (c := g q + 0) hq.1 (hnz q hq)
        (eventually_of_mem (isOpen_Ioo.mem_nhds (by simpa using hq.2)) fun b hb =>
          hex q hq b (Ioo_subset_Icc_self hb))
      have h2 := h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (g q)).hasFDerivAt.hasMFDerivAt
      refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
      have key : ∀ y : M, y = q → ((show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g y (v y))⁻¹ •
          (show EuclideanSpace ℝ (Fin 3) from v y)) = (a q)⁻¹ • w q := by
        rintro _ rfl
        rw [hvw _ (habs _ hq)]
        rfl
      show (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) (1 : ℝ)) • _ =
        (1 : ℝ) • ((a q)⁻¹ • w q)
      rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      refine (one_smul ℝ _).trans (Eq.trans ?_ (one_smul ℝ _).symm)
      exact key _ (by rw [add_zero]; exact h.levelPoint_self (hnz q hq) rfl)
    have h3 : (V q : EuclideanSpace ℝ (Fin 3)) = (a q)⁻¹ • w q := by
      have := DFunLike.congr_fun ((hd.congr_of_eventuallyEq hev).mfderiv) (1 : ℝ)
      exact this.trans (one_smul ℝ _)
    show a q • V q = w q
    rw [show V q = (a q)⁻¹ • w q from h3, smul_inv_smul₀ (hapos q hq).ne']
  set u : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => if q ∈ Ω then a q • V q else w q with hu
  have huΩ : ∀ q ∈ Ω, u q = a q • V q := fun q hq => if_pos hq
  have huw : ∀ q ∉ C, u q = w q := fun q hqC => by
    by_cases hq : q ∈ Ω
    · rw [huΩ q hq, hVw q hq hqC]
    · exact if_neg hq
  have hus : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) := fun q => by
    by_cases hq : q ∈ C
    · exact ((has.contMDiffOn.smul_section hVs).contMDiffAt
        (hΩo.mem_nhds (hCΩ hq))).congr_of_eventuallyEq
        (eventually_of_mem (hΩo.mem_nhds (hCΩ hq)) fun x hx => by simp [huΩ x hx])
    · exact hw.contMDiffAt.congr_of_eventuallyEq
        (eventually_of_mem (hCc.isClosed.isOpen_compl.mem_nhds hq) fun x hx => by simp [huw x hx])
  have hau : ∀ q ∈ Ω, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (u q)) = a q := fun q hq => by
    rw [huΩ q hq, map_smul]
    exact (congrArg (a q * ·) (hgV q hq)).trans (mul_one _)
  refine ⟨C, u, hCc, hCsub, hCL, hus, huw, fun q hq => hau q (hCΩ hq), ?_⟩
  intro v' Ξ h' hv' p hp1 hp2 x
  -- the path of a moving point
  set c : ℝ → M := fun b => levelPoint g Θ b (ι (Φ.map (σ b) x)) with hc
  have hcΩ : ∀ b ∈ Ioo (-ε) ε, c b ∈ Ω := fun b hb => hlpΩ _ (hιm _) b hb
  have hcg : ∀ b ∈ Ioo (-ε) ε, g (c b) = b := fun b hb =>
    height_levelPoint (hex _ (hιm _) b (Ioo_subset_Icc_self hb))
  have hcd : ∀ b ∈ Ioo (-ε) ε, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c b
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (c b))) := fun b hb => by
    have hfun : (fun r => G (r, c b)) ∘ (fun t => t - b) = c := by
      funext t
      show levelPoint g Θ (g (c b) + (t - b))
        (ι (Φ.map (σ (g (c b) + (t - b))) ((Φ.map (σ (g (c b)))).symm (P (c b))))) = c t
      rw [hcg b hb, add_sub_cancel, hPι _ b hb,
        show (Φ.map (σ b)).symm (Φ.map (σ b) x) = x from
          (Φ.map (σ b)).toEquiv.symm_apply_apply x]
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun r => G (r, c b)) ((fun t : ℝ => t - b) b)
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (c b))) := by
      rw [show (fun t : ℝ => t - b) b = 0 from sub_self b]
      exact hGd _ (hcΩ b hb)
    have h2 := h1.comp (f := fun t : ℝ => t - b) b
      ((hasDerivAt_id b).sub_const b).hasFDerivAt.hasMFDerivAt
    rw [hfun] at h2
    refine h2.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) (1 : ℝ)) • V (c b) = (1 : ℝ) • V (c b)
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  set δ := 3 * ε / 4 with hδ
  have hδm : δ ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
  have hv'u : ∀ q ∈ Ω, v' q = u q := fun q hq => hv' q (habs q hq)
  have hnz' : ∀ q, g q ∈ Icc (-ε) ε → v' q ≠ 0 := fun q hq h0 => by
    have hqs : |g q| ≤ s := (abs_le.2 hq).trans hεs
    rw [hv' q hqs] at h0
    by_cases hqΩ : q ∈ Ω
    · refine (hapos q hqΩ).ne' ((hau q hqΩ).symm.trans ?_)
      rw [h0]
      exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q).map_zero
    · have h1 : u q = w q := if_neg hqΩ
      exact hne q hq (by rw [hvw q hqs, ← h1, h0])
  have hex' : ∀ q ∈ Ω, ∀ b ∈ Icc (-ε) ε, ∃ t, g (Ξ t q) = b := fun q hq b hb =>
    h'.exists_time_of_slab hnz' (Ioo_subset_Icc_self hq.2) hb
  have hnzΩ' : ∀ q ∈ Ω, v' q ≠ 0 := fun q hq => hnz' q (Ioo_subset_Icc_self hq.2)
  -- the new crossing point is constant on the path
  have hzero : ∀ b ∈ Ioo (-ε) ε, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun t => levelPoint g Ξ δ (c t)) b
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : TangentSpace (𝓡∂ 3) (c b))) := by
    intro b hb
    have hq := hcΩ b hb
    have hm : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Ξ δ) (c b) :=
      ((h'.contMDiffAt_levelPoint hq.1 (hnzΩ' _ hq)
        (hex' _ hq δ (Ioo_subset_Icc_self hδm))).comp (c b) (f := fun y : M => (δ, y))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Ξ δ) (c b) with hD
    have hDv : D (v' (c b)) = 0 := by
      have hm' : HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) (levelPoint g Ξ δ) (Ξ 0 (c b)) D := by
        rw [h'.map_zero]
        exact hm.hasMFDerivAt
      have h1 := hm'.comp (0 : ℝ) (h'.isMIntegralCurve (c b) 0)
      have h2 : (levelPoint g Ξ δ ∘ fun t => Ξ t (c b)) = fun _ => levelPoint g Ξ δ (c b) :=
        funext fun t => h'.levelPoint_flow (hnzΩ' _ hq) (hex' _ hq δ (Ioo_subset_Icc_self hδm)) t
      rw [h2] at h1
      have h3 := DFunLike.congr_fun (h1.mfderiv.symm.trans
        (hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 3) (levelPoint g Ξ δ (c b)) (0 : ℝ)).mfderiv)
        (1 : ℝ)
      have h4 : (v' (Ξ 0 (c b)) : EuclideanSpace ℝ (Fin 3)) = v' (c b) := by rw [h'.map_zero]
      rw [← h4]
      refine Eq.trans ?_ h3
      show D (v' (Ξ 0 (c b))) = D ((1 : ℝ) • v' (Ξ 0 (c b)))
      exact (congrArg D (one_smul ℝ _)).symm
    have h1 := hm.hasMFDerivAt.comp b (hcd b hb)
    refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
    show D ((1 : ℝ) • V (c b)) = (1 : ℝ) • (0 : EuclideanSpace ℝ (Fin 3))
    have hVv : (V (c b) : EuclideanSpace ℝ (Fin 3)) = (a (c b))⁻¹ • v' (c b) := by
      rw [hv'u _ hq, huΩ _ hq]
      exact (inv_smul_smul₀ (hapos _ hq).ne' _).symm
    rw [one_smul, one_smul, hVv]
    exact (D.map_smul _ _).trans ((congrArg ((a (c b))⁻¹ • ·) hDv).trans (smul_zero _))
  have hconst : EqOn (fun t => levelPoint g Ξ δ (c t)) (fun _ => levelPoint g Ξ δ (c δ))
      (Ioo (-ε) ε) := by
    have hzs : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1
        (fun q => (⟨q, (0 : TangentSpace (𝓡∂ 3) q)⟩ : TangentBundle (𝓡∂ 3) M)) :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 3) : M → Type _)).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    refine Manifold.eqOn_Ioo_of_isMIntegralCurveOn hzs hδm
      (fun b hb => (hzero b hb).hasMFDerivWithinAt) (fun b _ => ?_) rfl
    refine HasMFDerivAt.hasMFDerivWithinAt ((hasMFDerivAt_const (I := 𝓘(ℝ)) (I' := 𝓡∂ 3)
      (levelPoint g Ξ δ (c δ)) b).congr_mfderiv (ContinuousLinearMap.ext_ring ?_))
    exact (one_smul ℝ (0 : EuclideanSpace ℝ (Fin 3))).symm
  -- the two orbits meet at the upper level
  have hc0 : c 0 = ι (Φ.map 1 x) := by
    show levelPoint g Θ 0 (ι (Φ.map (σ 0) x)) = _
    rw [hσ1 0 (by linarith), h.levelPoint_self (hnz _ (hιm _)) (hι0 _)]
  have hcδ : c δ = levelPoint g Θ δ (ι x) := by
    show levelPoint g Θ δ (ι (Φ.map (σ δ) x)) = _
    rw [hσ0 δ (by linarith), Φ.map_zero]
  have hmeet : levelPoint g Ξ δ (c 0) = levelPoint g Θ δ (ι x) := by
    rw [← hcδ]
    exact (hconst (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.2 hε, hε⟩)).trans
      (h'.levelPoint_self (hnzΩ' _ (hcΩ δ hδm)) (hcg δ hδm))
  have hshift : ∀ {A : ℝ → M → M} {z : M} (T : ℝ), (∀ r t, A (r + t) z = A r (A t z)) →
      (Tendsto (fun t => A t z) atTop (𝓝 p) ↔
        Tendsto (fun t => A t (A T z)) atTop (𝓝 p)) := fun {A z} T hA => by
    constructor
    · intro ht
      simpa only [comp_def, hA, id_eq] using
        ht.comp (tendsto_atTop_add_const_right atTop T tendsto_id)
    · intro ht
      refine (ht.comp (tendsto_atTop_add_const_right atTop (-T) tendsto_id)).congr fun t => ?_
      show A (t + -T) (A T z) = A t z
      rw [← hA, neg_add_cancel_right]
  have hgδ : g (levelPoint g Θ δ (ι x)) = δ :=
    height_levelPoint (hex _ (hιm x) δ (Ioo_subset_Icc_self hδm))
  have hagree : ∀ y, g (levelPoint g Θ δ (ι x)) ≤ g y → g y ≤ g p → v' y = v y :=
    fun y hy1 hy2 => by
      rw [hgδ] at hy1
      have hys : |g y| ≤ s := abs_le.2 ⟨by linarith, hy2.trans hp2⟩
      rw [hv' y hys, hvw y hys, huw y fun hyC => by linarith [(hCsub hyC).2.2]]
  refine ⟨?_, fun ht t ht0 => ?_⟩
  swap
  · have hy0 := hnzΩ' _ (hιm (Φ.map 1 x))
    have hgy : 0 ≤ g (Ξ t (ι (Φ.map 1 x))) := by
      simpa [h'.map_zero, hι0] using h'.monotone_height (ι (Φ.map 1 x)) ht0
    rcases le_or_gt (g (Ξ t (ι (Φ.map 1 x)))) δ with hle | hlt
    · set b := g (Ξ t (ι (Φ.map 1 x))) with hbdef
      have hbm : b ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
      have he : Ξ t (ι (Φ.map 1 x)) = c b := by
        have h1 : levelPoint g Ξ b (c 0) = Ξ t (ι (Φ.map 1 x)) := by
          rw [hc0]
          show Ξ (levelTime g Ξ b _) _ = _
          rw [h'.levelTime_eq hy0 hbdef.symm]
        rw [← h1, ← h'.levelPoint_levelPoint (c := b) (hnzΩ' _ (hcΩ 0 ⟨by linarith, hε⟩))
          (hex' _ (hcΩ 0 ⟨by linarith, hε⟩) b (Ioo_subset_Icc_self hbm)) δ,
          show levelPoint g Ξ δ (c 0) = levelPoint g Ξ δ (c b) from
            (hconst (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)).trans (hconst hbm).symm,
          h'.levelPoint_levelPoint (hnzΩ' _ (hcΩ b hbm))
            (hex' _ (hcΩ b hbm) b (Ioo_subset_Icc_self hbm)),
          h'.levelPoint_self (hnzΩ' _ (hcΩ b hbm)) (hcg b hbm)]
      exact he
    · set T := levelTime g Ξ δ (ι (Φ.map 1 x))
      set T' := levelTime g Θ δ (ι x)
      have hT : T ≤ t := (h'.strictMono_height hy0).le_iff_le.1 (by
        rw [show g (Ξ T (ι (Φ.map 1 x))) = δ from
          height_levelPoint (hex' _ (hιm _) δ (Ioo_subset_Icc_self hδm))]
        exact hlt.le)
      have hT' : 0 ≤ T' := (h.strictMono_height (hnz _ (hιm x))).le_iff_le.1 (by
        rw [show g (Θ T' (ι x)) = δ from hgδ]
        simp only [h.map_zero, hι0]
        linarith)
      suffices hΞ : Ξ t (ι (Φ.map 1 x)) = Θ (t - T + T') (ι x) by
        show _ = levelPoint g Θ _ (ι (Φ.map (σ _) x))
        rw [hσ0 _ (by linarith), Φ.map_zero, levelPoint, hΞ,
          h.levelTime_eq (hnz _ (hιm x)) rfl]
      calc Ξ t (ι (Φ.map 1 x)) = Ξ (t - T) (levelPoint g Ξ δ (ι (Φ.map 1 x))) := by
            show _ = Ξ (t - T) (Ξ T _)
            rw [← h'.map_add, sub_add_cancel]
        _ = Θ (t - T) (levelPoint g Θ δ (ι x)) := by
            rw [← hc0, hmeet]
            exact h.eqOn_congr_above h' (by
              simpa [comp_def, levelPoint, h.map_add] using
                ht.comp (tendsto_atTop_add_const_right atTop T' tendsto_id))
              hagree (show (0 : ℝ) ≤ t - T by linarith)
        _ = Θ (t - T + T') (ι x) := by
            show Θ (t - T) (Θ T' (ι x)) = _
            rw [h.map_add]
  rw [hshift (A := Ξ) (levelTime g Ξ δ (ι (Φ.map 1 x))) fun r t => h'.map_add r t _,
    hshift (A := Θ) (levelTime g Θ δ (ι x)) fun r t => h.map_add r t _]
  change Tendsto (fun t => Ξ t (levelPoint g Ξ δ (ι (Φ.map 1 x)))) atTop (𝓝 p) ↔
    Tendsto (fun t => Θ t (levelPoint g Θ δ (ι x))) atTop (𝓝 p)
  rw [← hc0, hmeet]
  exact h.tendsto_congr_above h' hagree

/-- **Pushing a level through a slab.**  The moved point has the forward limits above the slab of
the point. -/
theorem IsHeightFlow.exists_pushedField (h : IsHeightFlow v g Θ)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡∂ 3) M))
    {s ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ s) (hvw : ∀ q, |g q| ≤ s → v q = w q)
    (hne : ∀ q, g q ∈ Icc (-ε) ε → v q ≠ 0)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → M}
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ ι) (hιe : Topology.IsEmbedding ι)
    (hιr : range ι = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0})
    (hπ : ∀ z, ∃ π : M → ℂ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ π (ι z) ∧
      ∀ᶠ x in 𝓝 z, π (ι x) = chartAt ℂ z x)
    {L : Set S} (hL : IsCompact L) (Φ : FloerAnalysis.Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Lᶜ) :
    ∃ (C : Set M) (u : ∀ q : M, TangentSpace (𝓡∂ 3) q), IsCompact C ∧
      C ⊆ {q | q ∈ (𝓡∂ 3).interior M ∧ g q ∈ Icc (ε / 4) (ε / 2)} ∧
      (∀ q ∈ C, ∃ t, Θ t q ∈ ι '' L) ∧
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q ∉ C, u q = w q) ∧
      (∀ q ∈ C, (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (u q)) =
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (w q))) ∧
      ∀ (v' : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Ξ : ℝ → M → M), IsHeightFlow v' g Ξ →
        (∀ q, |g q| ≤ s → v' q = u q) → ∀ p, ε ≤ g p → g p ≤ s → ∀ x : S,
          (Tendsto (fun t => Ξ t (ι (Φ.map 1 x))) atTop (𝓝 p) ↔
            Tendsto (fun t => Θ t (ι x)) atTop (𝓝 p)) := by
  obtain ⟨C, u, hC, hCsub, hCL, hu, hoff, hrate, hfwd⟩ :=
    h.exists_pushedField_track hw hε hεs hvw hne hι hιe hιr hπ hL Φ
  exact ⟨C, u, hC, hCsub, hCL, hu, hoff, hrate, fun v' Ξ h' hv' p hp hps x =>
    (hfwd v' Ξ h' hv' p hp hps x).1⟩

end Sutured
