/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Closure.Cut
import Canon.Lemmas.Skein.SplittingPushLift
import Canon.Lemmas.Surface.NormalCurve

/-!
# The surface inside its closure

The inclusion of a glued space of ideal triangles in a closure of it is injective and immersive,
and off the boundary of the surface it has a smooth local inverse, so that it keeps crossings of
interior edges transverse.

## Main statements

* `Surface.ClosurePattern.incl_injective`: the inclusion is injective.
* `Surface.ClosurePattern.mfderiv_incl_injective`: the inclusion is an immersion.
* `Surface.ClosurePattern.isTransverseAtB_incl`: a transverse crossing of an interior edge stays
  transverse in the closure.
-/

universe u t

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} (P : ClosurePattern side₀)
  [hs₀ : Fact (SideLeTwo side₀)]

/-- The inclusion of the surface in its closure is injective. -/
theorem incl_injective : Function.Injective P.incl := by
  intro z z' hzz
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨g, y, rfl⟩ := exists_rep z'
  rw [incl_mk, incl_mk] at hzz
  rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1 hzz with
    ⟨e, rfl⟩ | ⟨k, l, hne, hkl, hx, hy, h1, h2⟩
  · rw [Sum.inl.inj e]
  · simp only [side_inl, Label.old.injEq] at hkl
    exact mk_eq_mk_of_glued ⟨k, l, fun e => hne (by
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨congrArg Sum.inl e.1, e.2⟩), hkl, hx, hy, h1, h2⟩

/-- The inclusion of the surface in its closure is smooth. -/
theorem contMDiff_incl : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ P.incl :=
  contMDiff_map _ _ _ _ _

/-- The differential of the inclusion of the surface in its closure is injective. -/
theorem mfderiv_incl_injective (z : IdealRealization side₀) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) P.incl z) := by
  obtain ⟨L, hL, hd⟩ := exists_hasMFDerivAt_map (side₁ := side₀) (side := P.side) Sum.inl
    Sum.inl_injective Label.old (fun _ _ => rfl) z
  have he : mfderiv (𝓡∂ 2) (𝓡∂ 2) P.incl z = L := hd.mfderiv
  rw [he]
  exact ((LinearMap.equivOfDetNeZero _ hL.ne').injective : _)

/-- A point of the surface which lies in the wall of the closure lies on its boundary. -/
theorem mem_boundary_of_incl_mem_wall {z : IdealRealization side₀} (hz : P.incl z ∈ P.wall) :
    z ∈ (𝓡∂ 2).boundary (IdealRealization side₀) := by
  obtain ⟨f, x, rfl⟩ := exists_rep z
  obtain ⟨y, X, k, -, hX⟩ := hz
  rw [incl_mk] at hX
  rcases (mk_eq_mk_iff (P.sideLeTwo_side hs₀.out)).1 hX with
    ⟨e, -⟩ | ⟨k', l, -, hkl, -, hl, -, -⟩
  · simp at e
  · rcases (P.side_eq_old_iff (p := (Sum.inr y, k'))).1 hkl with ⟨g, j, hg, -⟩ | ⟨b, -, hb⟩
    · simp at hg
    · have hbd : (f, l) = b.1 := b.2 (f, l) hb.symm
      exact (mk_mem_boundary_iff f x).2 ⟨l, hl, by
        have h1 := b.2
        rw [← hbd] at h1
        exact h1⟩

variable [Finite F]

/-- **A transverse crossing of an interior edge stays transverse in the closure.** -/
theorem isTransverseAtB_incl (hsurj : ∀ e, ∃ f k, side₀ f k = e) {γ : ℝ → IdealRealization side₀}
    {t : ℝ} (hint : γ t ∉ (𝓡∂ 2).boundary (IdealRealization side₀)) {e₀ : E}
    (hte : γ t ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀)
    (h : Skein.IsTransverseAtB (𝓡∂ 2) ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀)
      γ t) :
    Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet (Label.old e₀))
      (fun τ => P.incl (γ τ)) t := by
  classical
  have := (P.triangulation hsurj).finite_edges
  obtain ⟨g, hgsm, hgj, hjg, -⟩ := (P.isWallCut hsurj).isCutMap.exists_section
  obtain ⟨r₀, hr₀⟩ := P.exists_isSummand_cutIncl
  have hwall : IsClosed P.wall := by
    rw [P.wall_eq_iUnion hsurj]
    exact isClosed_iUnion_of_finite fun e => (P.triangulation hsurj).isClosed_edgeSet e.1
  set N' : Set (IdealRealization P.side) := P.wallᶜ ∩ g ⁻¹' range P.cutIncl with hN'
  have hN'o : IsOpen N' :=
    hgsm.continuousOn.isOpen_inter_preimage hwall.isOpen_compl hr₀.isClopen_range.isOpen
  set G : IdealRealization P.side → IdealRealization side₀ := fun z =>
    if hz : z ∈ range P.incl then hz.choose else r₀ (g z) with hG
  have hGincl : ∀ x, G (P.incl x) = x := fun x => by
    have hz : P.incl x ∈ range P.incl := mem_range_self x
    simp only [G, dif_pos hz]
    exact P.incl_injective hz.choose_spec
  have hN'G : ∀ z ∈ N', ∃ x, z = P.incl x ∧ G z = r₀ (g z) ∧ x = r₀ (g z) := by
    rintro z ⟨hzw, x, hx⟩
    have hz : z = P.incl x := by rw [← hjg z hzw, ← hx, P.proj_cutIncl]
    exact ⟨x, hz, by rw [← hx, hr₀.leftInverse, hz, hGincl], by rw [← hx, hr₀.leftInverse]⟩
  have hGsm : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ G N' :=
    ((hr₀.contMDiff_retraction.contMDiffOn (s := univ)).comp (hgsm.mono inter_subset_left)
      (subset_univ _)).congr fun z hz => by
      obtain ⟨x, -, h1, -⟩ := hN'G z hz
      exact h1
  have hw : P.incl (γ t) ∉ P.wall := fun h1 => hint (P.mem_boundary_of_incl_mem_wall h1)
  have hmem : P.incl (γ t) ∈ N' := by
    refine ⟨hw, γ t, ?_⟩
    rw [← P.proj_cutIncl, hgj]
    rw [P.proj_cutIncl]
    exact hw
  have hedge : ∀ x, P.incl x ∈ N' → (P.incl x ∈ (P.triangulation hsurj).edgeSet (Label.old e₀) ↔
      x ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀) := by
    intro x hx
    constructor
    · rintro ⟨f, k, X, hfk, hXk, hX⟩
      rcases (P.side_eq_old_iff (p := (f, k))).1 hfk with ⟨f', k', hf, hfs⟩ | ⟨b, hb, -⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf
        exact ⟨f', k, X, hfs, hXk, P.incl_injective hX⟩
      · refine absurd ?_ hx.1
        rw [Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨⟨b, 0⟩, X, 2 + 2, hXk, hX⟩
    · rintro ⟨f, k, X, hfk, hXk, hX⟩
      refine ⟨Sum.inl f, k, X, congrArg Label.old hfk, hXk, ?_⟩
      rw [← hX]
      rfl
  have h1 := Skein.IsTransverseAtB.comp_of_leftInverse (I' := 𝓡∂ 2) (j := P.incl) (g := G)
    (N' := N') (c := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀)
    (c' := (P.triangulation hsurj).edgeSet (Label.old e₀) ∩ N') hGincl hN'o hGsm
    inter_subset_right (fun z hz => ?_) (γ := γ) (t := t) ⟨(hedge _ hmem).2 hte, hmem⟩ h
  · obtain ⟨U, hU, φ, hφ, hcU, d, hd, hder⟩ := h1
    refine ⟨U ∩ N', Filter.inter_mem hU (hN'o.mem_nhds hmem), φ, hφ.mono inter_subset_left,
      ?_, d, hd, hder⟩
    ext z
    have h2 := Set.ext_iff.1 hcU z
    simp only [mem_inter_iff, mem_ofPred_eq] at h2 ⊢
    tauto
  · obtain ⟨x, hzx, hGz, hx⟩ := hN'G z hz
    rw [hGz, ← hx]
    subst hzx
    exact ⟨fun h2 => (hedge x hz).1 h2.1, fun h2 => ⟨(hedge x hz).2 h2, hz⟩⟩

end Surface.ClosurePattern
