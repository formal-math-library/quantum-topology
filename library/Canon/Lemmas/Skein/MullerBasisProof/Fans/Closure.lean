/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerBasisProof.Fans.Pieces

/-!
# Closing up curves and arcs in the fans without crossings

Disjoint closed curves and arcs of the surface whose ends are numbered against the direction of
the boundary sides are closed up in the fans of a closure to a curve system of the closure: the
curves and arcs together with a drawing of the strands without crossings.

## Main statement

* `Surface.ClosurePattern.IsFanInput.exists_isCurveSystem`: the closed-up curve system.
-/

universe u t

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization
open IdealTriangulation (arcEnd)

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} {P : ClosurePattern side₀}
  [Finite F] [hs₀ : Fact (SideLeTwo side₀)] {hsurj : ∀ e, ∃ f k, side₀ f k = e} {n m : ℕ}
  {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
  {e : Fin m × Bool ≃ P.End}

/-- **Closing up in the fans.**  For an input of fans there are a drawing without crossings `A`
whose strands join the ends of their chords and a curve system `U` of the closure which consists
of the curves, the arcs and the strands of `A`; it meets the surface in the curves and arcs only,
it crosses the edges transversally at the sides of the triangles of the fans, and it crosses all
edges transversally as soon as the curves and arcs cross the interior edges transversally. -/
theorem IsFanInput.exists_isCurveSystem (h : P.IsFanInput hsurj c γ e) :
    ∃ (A : P.StrandArc → ℝ → Fin 3 → ℝ) (N : ℕ) (U : Fin N → ℝ → IdealRealization P.side),
      P.IsFanDrawing A ∧ (∃ σ, P.IsEndParam hsurj γ e σ ∧
        (∀ s, A s 0 = P.strandPt σ (s, false)) ∧ ∀ s, A s 1 = P.strandPt σ (s, true)) ∧
      IsCurveSystem U ∧
      ⋃ i, range (U i) =
        P.incl '' ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) ∪ P.fanArcSet A ∧
      P.incl ⁻¹' (⋃ i, range (U i)) = (⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1 ∧
      (∀ i t e', U i t ∈ (P.triangulation hsurj).edgeSet e' → U i t ∈ P.wall →
        Skein.IsTransverseAtB (𝓡∂ 2) ((P.triangulation hsurj).edgeSet e') (U i) t) ∧
      ((∀ i, (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsEdgeTransverse (c i)) →
        (∀ k, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ e₀,
          γ k x ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀ →
          Skein.IsTransverseAtB (𝓡∂ 2)
            ((IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet e₀) (γ k) x) →
        ∀ i, (P.triangulation hsurj).IsEdgeTransverse (U i)) := by
  classical
  set lam := P.triangulation hsurj
  have hbl : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty P.boundary_eq_empty
  obtain ⟨A, α, mate, ρ, hA, hAσ, hα, hαl, hαr, hmeet, hsα, hγα⟩ := h.exists_isMatedArcs
  obtain ⟨n', V, hV, hVset, hVloc⟩ := hα.exists_isCurveSystem
  have hc := h.isCurveSystem
  -- the closed curves of the surface do not meet the arcs
  have hne : ∀ i j t t', P.incl (c i t) ≠ V j t' := by
    intro i j t t' heq
    obtain ⟨p, x, w, hx, -, h1, -⟩ := hVloc j t'
    have h2 : V j t' = α p x := by
      have h3 := h1 x ⟨by linarith [hx.1, hα.rho_pos], by linarith [hx.2, hα.rho_pos]⟩
      simpa using h3
    rw [h2] at heq
    rcases p with k | s
    · rw [hαl k x hx] at heq
      exact h.ne_curve k i t x hx (P.incl_injective heq).symm
    · obtain ⟨⟨k, b⟩, hq⟩ := hmeet s x hx _ heq.symm
      have hb : arcEnd γ (k, b) 0 = γ k (if b then 1 else 0) := by cases b <;> simp [arcEnd]
      exact h.ne_curve k i t (if b then 1 else 0) (by cases b <;> simp) (hb ▸ hq).symm
  set U : Fin (n + n') → ℝ → IdealRealization P.side :=
    Fin.append (fun i t => P.incl (c i t)) V
  have hUl : ∀ i, U (Fin.castAdd n' i) = fun t => P.incl (c i t) := fun i => Fin.append_left _ _ i
  have hUr : ∀ j, U (Fin.natAdd n j) = V j := fun j => Fin.append_right _ _ j
  have hU : IsCurveSystem U := by
    refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i j => ?_,
      fun i t => BoundarylessManifold.isInteriorPoint⟩
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hUl]
        exact P.contMDiff_incl.comp (hc.contMDiff i)
      · rw [hUr]
        exact hV.contMDiff j
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hUl]
        exact fun t => congrArg P.incl (hc.periodic i t)
      · rw [hUr]
        exact hV.periodic j
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hUl]
        intro h0
        have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (P.incl ∘ c i) t =
            (mfderiv (𝓡∂ 2) (𝓡∂ 2) P.incl (c i t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i) t) :=
          mfderiv_comp t (P.contMDiff_incl.mdifferentiableAt (by simp))
            ((hc.contMDiff i).mdifferentiableAt (by simp))
        exact hc.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v =>
          P.mfderiv_incl_injective (c i t)
            ((DFunLike.congr_fun (h1.symm.trans h0) v).trans (map_zero _).symm))
      · rw [hUr]
        exact hV.mfderiv_ne_zero j t
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        intro t t' heq <;> simp only [hUl, hUr] at heq
      · obtain ⟨rfl, h1⟩ := hc.eq_imp i j t t' (P.incl_injective heq)
        exact ⟨rfl, h1⟩
      · exact absurd heq (hne i j t t')
      · exact absurd heq.symm (hne j i t' t)
      · obtain ⟨rfl, h1⟩ := hV.eq_imp i j t t' heq
        exact ⟨rfl, h1⟩
  have hUset : ⋃ i, range (U i) =
      P.incl '' ((⋃ i, range (c i)) ∪ ⋃ k, γ k '' Icc 0 1) ∪ P.fanArcSet A := by
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hUl]
        rintro _ ⟨t, rfl⟩
        exact Or.inl ⟨c i t, Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩), rfl⟩
      · rw [hUr]
        rintro _ ⟨t, rfl⟩
        have h1 : V j t ∈ ⋃ i, range (V i) := mem_iUnion.2 ⟨j, t, rfl⟩
        rw [hVset] at h1
        obtain ⟨k | s, x, hx, hxp⟩ := mem_iUnion.1 h1
        · rw [← hxp, hαl k x hx]
          exact Or.inl ⟨_, Or.inr (mem_iUnion.2 ⟨k, x, hx, rfl⟩), rfl⟩
        · obtain ⟨hmem, hmk⟩ := hαr s x hx
          exact Or.inr ⟨s, x, hx, hmem, hmk.trans hxp⟩
    · have hV' : ⋃ p, α p '' Icc 0 1 ⊆ ⋃ i, range (U i) := by
        rw [← hVset]
        refine iUnion_subset fun j => ?_
        rw [← hUr]
        exact subset_iUnion (fun i => range (U i)) (Fin.natAdd n j)
      rintro _ (⟨z, hz | hz, rfl⟩ | ⟨s, x, hx, hmem, rfl⟩)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨Fin.castAdd n' i, t, by rw [hUl]⟩
      · obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hz
        exact hV' (mem_iUnion.2 ⟨Sum.inl k, x, hx, hαl k x hx⟩)
      · obtain ⟨_, hmk⟩ := hαr s x hx
        exact hV' (mem_iUnion.2 ⟨Sum.inr s, x, hx, hmk.symm⟩)
  refine ⟨A, n + n', U, hA, hAσ, hU, hUset, ?_, fun i => ?_, fun hct hγt i => ?_⟩
  · rw [hUset]
    refine Subset.antisymm ?_ fun z hz => Or.inl (mem_image_of_mem _ hz)
    rintro z (⟨z', hz', hzz⟩ | ⟨s, x, hx, hmem, hmk⟩)
    · rwa [P.incl_injective hzz] at hz'
    · obtain ⟨_, hmk'⟩ := hαr s x hx
      obtain ⟨⟨k, b⟩, hq⟩ := hmeet s x hx z (hmk'.symm.trans hmk)
      have hb : arcEnd γ (k, b) 0 = γ k (if b then 1 else 0) := by cases b <;> simp [arcEnd]
      rw [hq, hb]
      exact Or.inr (mem_iUnion.2 ⟨k, _, by cases b <;> simp, rfl⟩)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [hUl]
      intro t e' _ htw
      exact absurd (P.mem_boundary_of_incl_mem_wall htw)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hc.isInteriorPoint i t))
    · rw [hUr]
      intro t e' hte htw
      obtain ⟨p, x, w, hx, hw, h1, h2⟩ := hVloc j t
      have hpx : V j t = α p x := by
        have h3 := h1 x ⟨by linarith [hx.1, hα.rho_pos], by linarith [hx.2, hα.rho_pos]⟩
        simpa using h3
      have hαt : Skein.IsTransverseAtB (𝓡∂ 2) (lam.edgeSet e') (α p) x := by
        rcases p with k | s
        · refine hγα k x e' (hpx ▸ hte) fun hs => absurd ?_ (fun hb => ?_ :
            γ k x ∉ (𝓡∂ 2).boundary (IdealRealization side₀))
          · exact P.mem_boundary_of_incl_mem_wall (by rw [← hαl k x hx, ← hpx]; exact htw)
          · rcases (h.mem_boundary_iff k x hx).1 hb with h' | h' <;> linarith [hs.1, hs.2]
        · exact hsα s x e' (hpx ▸ hte)
      exact hαt.of_eventuallyEq_comp_affine (inv_ne_zero hw) h2
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [hUl]
      intro t e' hte
      have hnb : c i t ∉ (𝓡∂ 2).boundary (IdealRealization side₀) :=
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hc.isInteriorPoint i t)
      obtain ⟨f, l, X, hfl, hXl, hX⟩ := hte
      rcases f with g | y
      · have hX' : IdealRealization.mk side₀ g X = c i t := P.incl_injective hX
        have hmem₀ : c i t ∈ (IdealTriangulation.ofSide side₀ hsurj hs₀.out).edgeSet (side₀ g l) :=
          ⟨g, l, X, rfl, hXl, hX'⟩
        obtain rfl : Label.old (side₀ g l) = e' := hfl
        exact P.isTransverseAtB_incl hsurj hnb hmem₀ (hct i t _ hmem₀)
      · exact absurd (P.mem_boundary_of_incl_mem_wall ⟨y, X, l + 2, hXl, hX⟩) hnb
    · rw [hUr]
      intro t e' hte
      obtain ⟨p, x, w, hx, hw, h1, h2⟩ := hVloc j t
      have hpx : V j t = α p x := by
        have h3 := h1 x ⟨by linarith [hx.1, hα.rho_pos], by linarith [hx.2, hα.rho_pos]⟩
        simpa using h3
      have hαt : lam.IsEdgeTransverse (α p) := by
        rcases p with k | s
        · exact fun x e' h' => hγα k x e' h' (hγt k x)
        · exact hsα s
      exact (hαt x e' (hpx ▸ hte)).of_eventuallyEq_comp_affine (inv_ne_zero hw) h2

end Surface.ClosurePattern
