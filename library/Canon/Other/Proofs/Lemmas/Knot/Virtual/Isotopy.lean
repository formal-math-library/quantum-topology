import Canon.Other.Proofs.Knot.Virtual.SurfaceLink
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Isotopy of links in a thickened surface

Isotopy is an equivalence relation, and it is carried along by smooth embeddings of an open part of
the surface.

## Main results

* `Canon.SurfaceLink.IsIsotopic.refl`, `.symm`, `.trans`;
* `Canon.IsSurfaceLinkFamily.map`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace Canon

variable {S S' : ClosedOrientedManifold 2}

/-- Reparametrised and renumbered, a family of links stays one. -/
theorem IsSurfaceLinkFamily.reparam {n m : ℕ}
    {γ : Fin n → ℝ → ThickenedSurface S} (h : IsSurfaceLinkFamily γ) (e : Fin m ≃ Fin n)
    (r : Fin m → CircleReparam) :
    IsSurfaceLinkFamily fun i t => γ (e i) ((r i).toFun t) := by
  refine ⟨fun i => (h.smooth _).comp (r i).smooth.contMDiff, fun i t => ?_, fun i t => ?_,
    fun i j a b hab => ?_⟩
  · show γ _ _ = γ _ _
    rw [(r i).map_add_one]
    exact h.periodic _ _
  · show curveVelocity thickenedModel (γ (e i) ∘ (r i).toFun) t ≠ 0
    rw [curveVelocity_comp ((h.smooth _ _).mdifferentiableAt (by simp)) ((r i).differentiable t)]
    exact smul_ne_zero ((r i).deriv_pos t).ne' (h.velocity_ne_zero _ _)
  · obtain ⟨hij, k, hk⟩ := h.eq_imp _ _ _ _ hab
    obtain rfl := e.injective hij
    exact ⟨rfl, k, (r i).strictMono.injective (by rw [(r i).map_add_int]; exact hk)⟩

/-- A family of curves over an open part of the surface is carried to one by `f × id`, for a
smooth `f` that embeds that part. -/
theorem IsSurfaceLinkFamily.map {n : ℕ} {γ : Fin n → ℝ → ThickenedSurface S}
    (h : IsSurfaceLinkFamily γ) {f : S.carrier → S'.carrier} {U : Set S.carrier} (hU : IsOpen U)
    (hγ : ∀ i t, (γ i t).1 ∈ U) (hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f U) (hinj : InjOn f U)
    (hd : ∀ x ∈ U, Function.Injective (mfderiv (𝓡 2) (𝓡 2) f x)) :
    IsSurfaceLinkFamily fun i t => ((f (γ i t).1, (γ i t).2) : ThickenedSurface S') where
  smooth i := (hf.comp_contMDiff (contMDiff_fst.comp (h.smooth i)) (hγ i)).prodMk
    (contMDiff_snd.comp (h.smooth i))
  periodic i t := congrArg (fun y => (f y.1, y.2)) (h.periodic i t)
  velocity_ne_zero i t h0 := h.velocity_ne_zero i t (by
    have hfd := (hf.contMDiffAt (hU.mem_nhds (hγ i t))).mdifferentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hF : MDifferentiableAt thickenedModel thickenedModel
        (Prod.map f (id : openUnitInterval → openUnitInterval)) (γ i t) :=
      hfd.prodMap' mdifferentiableAt_id
    have hFd := mfderiv_prodMap (I := 𝓡 2) (I' := 𝓘(ℝ)) (J := 𝓡 2) (J' := 𝓘(ℝ))
      (p := γ i t) (g := (id : openUnitInterval → openUnitInterval)) hfd mdifferentiableAt_id
    have hinjF : Function.Injective (mfderiv thickenedModel thickenedModel
        (Prod.map f (id : openUnitInterval → openUnitInterval)) (γ i t)) := by
      rw [hFd, mfderiv_id]
      exact (hd _ (hγ i t)).prodMap Function.injective_id
    refine hinjF (Eq.trans ?_ (map_zero _).symm)
    refine Eq.trans ?_ h0
    unfold curveVelocity
    exact (congrArg (fun A => A (1 : ℝ))
      (mfderiv_comp t hF ((h.smooth i t).mdifferentiableAt (by simp)))).symm)
  eq_imp i j s t he := h.eq_imp i j s t
    (Prod.ext (hinj (hγ i s) (hγ j t) (congrArg Prod.fst he :)) (congrArg Prod.snd he :))

namespace SurfaceLink

variable {L L' L'' : SurfaceLink S}

/-- A link is isotopic to itself. -/
theorem IsIsotopic.refl (L : SurfaceLink S) : L.IsIsotopic L :=
  ⟨Equiv.refl _, fun _ => CircleReparam.id, fun i p => L.curve i p.2,
    fun i => (L.isFamily.smooth i).comp contDiff_snd.contMDiff, fun _ => L.isFamily,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- An isotopy can be run backwards. -/
theorem IsIsotopic.symm (h : L.IsIsotopic L') :
    L'.IsIsotopic L := by
  obtain ⟨e, r, Φ, hs, hfam, h0, h1⟩ := h
  refine ⟨e.symm, fun j => (r (e.symm j)).symm,
    fun j p => Φ (e.symm j) (1 - p.1, (r (e.symm j)).symm.toFun p.2), fun j => ?_, fun s => ?_,
    fun j t => ?_, fun j t => ?_⟩
  · exact (hs _).comp ((contDiff_const.sub contDiff_fst).prodMk
      ((r (e.symm j)).symm.smooth.comp contDiff_snd)).contMDiff
  · refine ⟨fun j => ((hfam (1 - s)).smooth _).comp (r (e.symm j)).symm.smooth.contMDiff,
      fun j t => ?_, fun j t => ?_, fun j k a b hab => ?_⟩
    · show Φ _ (_, _) = Φ _ (_, _)
      rw [(r (e.symm j)).symm.map_add_one]
      exact (hfam (1 - s)).periodic _ _
    · show curveVelocity thickenedModel
        ((fun u => Φ (e.symm j) (1 - s, u)) ∘ (r (e.symm j)).symm.toFun) t ≠ 0
      rw [curveVelocity_comp (((hfam (1 - s)).smooth _ _).mdifferentiableAt (by simp))
        ((r (e.symm j)).symm.differentiable t)]
      exact smul_ne_zero ((r (e.symm j)).symm.deriv_pos t).ne'
        ((hfam (1 - s)).velocity_ne_zero _ _)
    · obtain ⟨hjk, m, hm⟩ := (hfam (1 - s)).eq_imp _ _ _ _ hab
      obtain rfl := e.symm.injective hjk
      exact ⟨rfl, m, (r (e.symm j)).symm.strictMono.injective
        (by rw [(r (e.symm j)).symm.map_add_int]; exact hm)⟩
  · show Φ (e.symm j) (1 - 0, (r (e.symm j)).symm.toFun t) = _
    rw [sub_zero, h1, e.apply_symm_apply]
    exact congrArg _ ((r (e.symm j)).toFun_symm t)
  · show Φ (e.symm j) (1 - 1, _) = _
    rw [sub_self, h0]

/-- Two isotopies can be run one after the other. -/
theorem IsIsotopic.trans
    (h : L.IsIsotopic L') (h' : L'.IsIsotopic L'') : L.IsIsotopic L'' := by
  obtain ⟨e, r, Φ, hs, hfam, h0, h1⟩ := h
  obtain ⟨e', r', Ψ, hs', hfam', h0', h1'⟩ := h'
  let X : Fin L.numComponents → ℝ × ℝ → ThickenedSurface S := fun i p =>
    if p.1 < 1 / 2 then Φ i (Real.smoothTransition (3 * p.1), p.2)
    else Ψ (e i) (Real.smoothTransition (3 * p.1 - 2), (r i).toFun p.2)
  refine ⟨e.trans e', fun i => (r i).trans (r' (e i)), X, fun i p => ?_, fun s => ?_,
    fun i t => ?_, fun i t => ?_⟩
  · have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞
        fun q : ℝ × ℝ => Φ i (Real.smoothTransition (3 * q.1), q.2) :=
      (hs i).comp ((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd).contMDiff
    have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickenedModel ∞ fun q : ℝ × ℝ =>
        Ψ (e i) (Real.smoothTransition (3 * q.1 - 2), (r i).toFun q.2) :=
      (hs' (e i)).comp ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
        ((r i).smooth.comp contDiff_snd)).contMDiff
    rcases lt_or_ge p.1 (1 / 2) with hp | hp
    · refine (hA p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
      exact if_pos hq
    · refine (hB p).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 / 3 : ℝ) < p.1 by linarith)] with q hq
      simp only [X]
      split_ifs with hq'
      · rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), h1, h0']
      · rfl
  · by_cases hh : s < 1 / 2
    · simpa only [X, if_pos hh] using hfam (Real.smoothTransition (3 * s))
    · simpa only [X, if_neg hh] using
        (hfam' (Real.smoothTransition (3 * s - 2))).reparam e r
  · simp only [X]
    rw [if_pos (by norm_num), mul_zero, Real.smoothTransition.zero, h0]
  · simp only [X]
    rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num), h1']
    rfl

end SurfaceLink

end Canon
