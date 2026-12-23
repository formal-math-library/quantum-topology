/-
The bands of a drawn link are pushed to bands of the surface.
-/
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.Wall.ParamDiffeo
import Canon.Lemmas.MixedLemmas.Skein.FlatDrawing
import Canon.Lemmas.MixedLemmas.Skein.ForwardFlow
import Canon.Lemmas.MixedLemmas.Skein.GraphBands

/-!
# The bands of a drawn link

The push of the thickened surface along a forward flow is the first coordinate of a diffeomorphism
of `F × ℝ` that keeps the heights, the shear.  It carries a drawn link to the graph of a smooth
function, so the bands of the link are pushed to disjoint embedded bands of the surface `F`.

## Main results

* `MixedLemmas.Skein.IsForwardFlow.shear`: the shear as a diffeomorphism.
* `MixedLemmas.Skein.IsForwardFlow.isBandSystem_push`: the bands of a drawn link are pushed to bands.
* `MixedLemmas.Skein.IsFlatlyDrawnBy.exists_isBandSystem`: the curves are their centre lines.
* `MixedLemmas.Skein.IsFlatlyDrawnBy.isDrawnBy`: the curves are a diagram of the link.
* `MixedLemmas.Skein.IsDiagramOf.injOn_fst`: diagrams without crossings.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein

noncomputable section

namespace MixedLemmas.Skein

/-- The centre lines of bands lie on the bands. -/
theorem relCoreSet_subset_bandSystemSet {X : Type*} {n m : ℕ} (c : Fin n → ℝ × ℝ → X)
    (a : Fin m → ℝ × ℝ → X) : relCoreSet c a ⊆ bandSystemSet c a := by
  rintro _ (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
  · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨⟨h0, h1⟩, by norm_num⟩, rfl⟩)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F} {φ : ℝ → F → F}

/-- The shear of the thickened surface along a forward flow, at the time `u`: a point at the height
`h` moves at this height with the flow for the time `u * exp h`. -/
def IsForwardFlow.shear (h : IsForwardFlow o B φ) (u : ℝ) :
    (F × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (F × ℝ) where
  toFun x := (φ (u * Real.exp x.2) x.1, x.2)
  invFun x := (φ (-(u * Real.exp x.2)) x.1, x.2)
  left_inv x := Prod.ext (h.apply_neg_apply _ _) rfl
  right_inv x := Prod.ext (by simpa using h.apply_neg_apply (-(u * Real.exp x.2)) x.1) rfl
  contMDiff_toFun := (h.1.comp ((((contDiff_const (c := u)).mul
    Real.contDiff_exp).contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd
  contMDiff_invFun := (h.1.comp ((((contDiff_const (c := u)).mul
    Real.contDiff_exp).neg.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd

/-- **The bands of a drawn link are pushed to bands of the surface.** -/
theorem IsForwardFlow.isBandSystem_push (h : IsForwardFlow o B φ) {η : F → ℝ}
    (hη : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η) {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (hs : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hgr : ∀ x ∈ bandSystemSet c a, x.2 = η (push φ x)) :
    IsBandSystem (𝓡∂ 2) (fun i p => push φ (c i p)) fun j p => push φ (a j p) := by
  have h1 : ∀ x, (h.shear 1 x).1 = push φ x := fun x => by
    show φ (1 * Real.exp x.2) x.1 = _
    rw [one_mul]
    rfl
  have h2 := isBandSystem_fst_of_graph (hs.comp_diffeomorph (h.shear 1)) hη ?_
  · simpa only [h1] using h2
  · have h3 := TangleStack.bandSystemSet_comp (h.shear 1) c a
    simp only [Function.comp_def] at h3
    rw [h3]
    rintro _ ⟨x, hx, rfl⟩
    rw [h1]
    exact hgr x hx

/-- **A drawn link is a flat band about the curves.**  Curves that draw a link are the centre lines
of disjoint embedded bands of the surface. -/
theorem IsFlatlyDrawnBy.exists_isBandSystem {L : MarkedLink (𝓡∂ 2) B} {C : Set F}
    (h : IsFlatlyDrawnBy o L C) : ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → F) (a : Fin m → ℝ × ℝ → F),
      IsBandSystem (𝓡∂ 2) c a ∧ C = relCoreSet c a := by
  obtain ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, -, hgr, hC⟩ := h
  refine ⟨n, m, _, _, hφ.isBandSystem_push hη hp.1 (hL ▸ hgr), ?_⟩
  rw [hC]
  ext y
  constructor
  · rintro ⟨_, ⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩, rfl⟩
    exacts [Or.inl ⟨i, s, rfl⟩, Or.inr ⟨j, s, h0, h1, rfl⟩]
  · rintro (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
    exacts [⟨_, Or.inl ⟨i, s, rfl⟩, rfl⟩, ⟨_, Or.inr ⟨j, s, h0, h1, rfl⟩, rfl⟩]

/-- **A flat link is drawn by its push.**  A link that is pushed onto the curves of a diagram has
this diagram. -/
theorem IsFlatlyDrawnBy.isDrawnBy {L : MarkedLink (𝓡∂ 2) B} {D : SurfaceDiagram B}
    (h : IsFlatlyDrawnBy o L D.carrier) : IsDrawnBy o L D := by
  obtain ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, hends, hgr, hC⟩ := h
  have hs := hφ.isBandSystem_push hη hp.1 (hL ▸ hgr)
  have h0 : ∀ x ∈ L.1, (fibrePush φ η x).2 = 0 := fun x hx => sub_eq_zero.2 (hgr x hx)
  have hcore : relCoreSet (fun i p => fibrePush φ η (c i p)) (fun j p => fibrePush φ η (a j p)) =
      fibrePush φ η '' relCoreSet c a := relCoreSet_comp _ _ _
  have h1 : ∀ x ∈ relCoreSet (fun i p => fibrePush φ η (c i p)) fun j p => fibrePush φ η (a j p),
      x.2 = 0 := by
    rw [hcore]
    rintro _ ⟨x, hx, rfl⟩
    exact h0 x (hL ▸ relCoreSet_subset_bandSystemSet c a hx)
  refine ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, hends, fun i p hp' => ?_, hs.2.2.1, fun j p hp' _ => ?_,
    ?_, fun x hx y hy _ hlt => ?_⟩
  · have h2 := hs.1.2.2.1 i p.1 p.2 (abs_le.2 hp'.2)
    rwa [← mfderivWithin_eq_mfderiv (TangleStack.uniqueMDiffOn_bandRect p hp')
      ((hs.1.1 i).mdifferentiable (by simp) p)] at h2
  · exact h0 _ (hL ▸ Or.inr (mem_iUnion.2 ⟨j, p, hp', rfl⟩))
  · rw [hcore, image_image]
    exact hC
  · rw [h1 x hx, h1 y hy] at hlt
    exact hlt.false.elim

/-- **The centre lines of bands with a diagram without crossings project injectively.** -/
theorem IsDiagramOf.injOn_fst {D : SurfaceDiagram B} {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
    {a : Fin m → ℝ × ℝ → F × ℝ} (h : IsDiagramOf o D c a) (hD : D.crossings = ∅) :
    InjOn Prod.fst (relCoreSet c a) := by
  have h1 : ∀ x ∈ relCoreSet c a, ∀ y ∈ relCoreSet c a, x.1 = y.1 → ¬ y.2 < x.2 :=
    fun x hx y hy e hlt => by
      obtain ⟨f, hf, hfx, hf0, -, hfD, hfm, -⟩ := h.2.2.2.2 x hx y hy e hlt
      exact hD.subset (show x.1 ∈ D.crossings from ⟨f, hf, hfx, hf0, hfD, hfm⟩)
  exact fun x hx y hy e => Prod.ext e
    (le_antisymm (not_lt.1 (h1 x hx y hy e)) (not_lt.1 (h1 y hy x hx e.symm)))

end MixedLemmas.Skein
