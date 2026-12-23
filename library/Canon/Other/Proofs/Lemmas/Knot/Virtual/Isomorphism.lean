import Canon.Other.Proofs.Knot.Virtual.StableEquivalence
import Canon.Other.Proofs.Lemmas.Knot.Virtual.Isotopy

/-!
# Isomorphism of links in thickened surfaces

Isomorphism of links in thickened surfaces is an equivalence relation, it keeps irreducibility,
and a link isotopic to the one of a pair gives an isomorphic pair.

## Main definitions

* `Canon.LinkInThickenedSurface.replaceLink`: the pair with the link moved by an isotopy.

## Main results

* `Canon.LinkInThickenedSurface.IsIsomorphic.refl`, `.symm`, `.trans`.
* `Canon.LinkInThickenedSurface.IsIrreducible.of_isIsomorphic`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {S S' : ClosedOrientedManifold 2}

/-- The image of a family of links under the product of a diffeomorphism with the identity. -/
theorem IsSurfaceLinkFamily.map_diffeomorph {n : ℕ} {γ : Fin n → ℝ → ThickenedSurface S}
    (h : IsSurfaceLinkFamily γ) (f : Diffeomorph (𝓡 2) (𝓡 2) S.carrier S'.carrier ∞) :
    IsSurfaceLinkFamily fun i t => ((f (γ i t).1, (γ i t).2) : ThickenedSurface S') :=
  h.map isOpen_univ (fun _ _ => mem_univ _) f.contMDiff.contMDiffOn f.injective.injOn fun x _ =>
    (f.mfderivToContinuousLinearEquiv (by simp) x).injective

namespace LinkInThickenedSurface

variable {L L' L'' : LinkInThickenedSurface}

/-- A pair is isomorphic to itself. -/
theorem IsIsomorphic.refl (L : LinkInThickenedSurface) : L.IsIsomorphic L :=
  ⟨Diffeomorph.refl _ _ _, L.link, isOrientationPreserving_id _,
    ⟨Equiv.refl _, fun _ => CircleReparam.id, fun _ _ => rfl⟩, .refl _⟩

/-- Isomorphism is symmetric. -/
theorem IsIsomorphic.symm (h : L.IsIsomorphic L') : L'.IsIsomorphic L := by
  obtain ⟨f, M, ho, ⟨e, r, hM⟩, hiso⟩ := h
  obtain ⟨e', r', Φ, hs, hfam, h0, h1⟩ := hiso.symm
  refine ⟨f.symm, ⟨_, _, L'.link.isFamily.map_diffeomorph f.symm⟩, fun y => ?_,
    ⟨Equiv.refl _, fun _ => CircleReparam.id, fun _ _ => rfl⟩, e'.trans e.symm,
    fun i => (r' i).trans (r (e.symm (e' i))).symm,
    fun i z => (f.symm (Φ i z).1, (Φ i z).2), fun i => ?_,
    fun s => (hfam s).map_diffeomorph f.symm, fun i t => by simp only [h0], fun i t => ?_⟩
  · have hp := ho (f.symm y)
    rw [f.apply_symm_apply] at hp
    refine hp.symm fun v => ?_
    have hc := mfderiv_comp y (f.contMDiff.mdifferentiable (by simp) (f.symm y))
      (f.symm.contMDiff.mdifferentiable (by simp) y)
    rw [show (f : L.surface.carrier → L'.surface.carrier) ∘ f.symm = id from
      funext f.apply_symm_apply, mfderiv_id] at hc
    exact (congrFun (congrArg DFunLike.coe hc) v).symm
  · exact (f.symm.contMDiff.comp (contMDiff_fst.comp (hs i))).prodMk
      (contMDiff_snd.comp (hs i))
  · set u := (r (e.symm (e' i))).symm.toFun ((r' i).toFun t)
    have hu := hM (e.symm (e' i)) u
    rw [show (r (e.symm (e' i))).toFun u = (r' i).toFun t from CircleReparam.toFun_symm _ _,
      e.apply_symm_apply] at hu
    simp only [h1, hu]
    exact Prod.ext (f.symm_apply_apply _) rfl

/-- Isomorphism is transitive. -/
theorem IsIsomorphic.trans (h : L.IsIsomorphic L') (h' : L'.IsIsomorphic L'') :
    L.IsIsomorphic L'' := by
  obtain ⟨f, M, ho, ⟨e, r, hM⟩, e₁, r₁, Φ, hs, hfam, h0, h1⟩ := h
  obtain ⟨f', M', ho', ⟨e', r', hM'⟩, hi'⟩ := h'
  refine ⟨f.trans f', ⟨_, _, M.isFamily.map_diffeomorph f'⟩,
    ho'.comp ho (f'.contMDiff.mdifferentiable (by simp)) (f.contMDiff.mdifferentiable (by simp)),
    ⟨e, r, fun i t => ?_⟩, SurfaceLink.IsIsotopic.trans ⟨e₁.trans e',
      fun i => (r₁ i).trans (r' (e₁ i)), fun i z => (f' (Φ i z).1, (Φ i z).2), fun i => ?_,
      fun s => (hfam s).map_diffeomorph f', fun i t => by simp only [h0], fun i t => ?_⟩ hi'⟩
  · show (f' (M.curve (e i) ((r i).toFun t)).1, (M.curve (e i) ((r i).toFun t)).2) = _
    rw [hM i t]
    rfl
  · exact (f'.contMDiff.comp (contMDiff_fst.comp (hs i))).prodMk (contMDiff_snd.comp (hs i))
  · simp only [h1]
    exact (hM' (e₁ i) ((r₁ i).toFun t)).symm

/-- Irreducibility passes to isomorphic pairs. -/
theorem IsIrreducible.of_isIsomorphic (hL : L.IsIrreducible) (h : L.IsIsomorphic L') :
    L'.IsIrreducible :=
  fun L₁ L₂ h₁ => hL L₁ L₂ (h.trans h₁)

/-- The pair whose link is moved to an isotopic one. -/
def replaceLink (L : LinkInThickenedSurface) (M : SurfaceLink L.surface)
    (h : L.link.IsIsotopic M) : LinkInThickenedSurface where
  surface := L.surface
  link := M
  meets_component x := by
    obtain ⟨i, t, hit⟩ := L.meets_component x
    obtain ⟨e, r, Φ, hs, -, h0, h1⟩ := h
    refine ⟨e i, (r i).toFun t, connectedComponent_eq hit ▸ ?_⟩
    have hc := (isPreconnected_range
      (continuous_fst.comp (hs i).continuous)).subset_connectedComponent ⟨(0, t), rfl⟩
      ⟨(1, t), rfl⟩
    simpa only [comp_apply, h0, h1, SurfaceLink.shadow] using hc

/-- Moving the link by an isotopy gives an isomorphic pair. -/
theorem isIsomorphic_replaceLink (L : LinkInThickenedSurface) {M : SurfaceLink L.surface}
    (h : L.link.IsIsotopic M) : L.IsIsomorphic (L.replaceLink M h) :=
  ⟨Diffeomorph.refl _ _ _, L.link, isOrientationPreserving_id _,
    ⟨Equiv.refl _, fun _ => CircleReparam.id, fun _ _ => rfl⟩, h⟩

end LinkInThickenedSurface

end Canon
