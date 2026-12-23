/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.DisjointFaces
import Canon.Lemmas.Skein.SplittingChain
import Canon.Lemmas.SLnSkein.Stacking
import Canon.Lemmas.Surface.FlatComparison.PuncturedBordered

/-!
# Cut traces

Cutting a triangulated surface along all interior edges gives the triangles, so a homogeneous
value of the webs of one triangle and the splitting homomorphisms give a homomorphism into the
torus of the faces, and it lands in the torus of the surface.

## Main statements

* `SLnTriangle.exists_isCutTrace`: the cut trace exists and is homogeneous.
* `SLnTriangle.exists_algHom_isCutTrace`: it lands in the torus of the surface.
-/

open scoped Manifold ContDiff
open Set Function Surface

universe u v w

noncomputable section

namespace SLnTriangle

variable {n : ℕ} {R : Type*} [CommRing R] {q : Rˣ} {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}
  {φ₀ : Skein.StatedSLnSkein n o' R (q ^ n) →ₐ[R] Skein.FockGoncharovTorus R q τ n}

section Gluing

variable {S S₀ : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {F : Type v} [Fintype F] {E : Type w} {E₀ : Type*}
  {lam : IdealTriangulation S F E} {lam₀ : IdealTriangulation S₀ F E₀} {a b : Set S₀}
  {pr : S₀ → S} {χ : F → D → S} {χ₀ : F → D → S₀}
  {θ : Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.StatedSLnSkein n o₀ R (q ^ n)}
  {Φ₀ : Skein.StatedSLnSkein n o₀ R (q ^ n) →ₐ[R] Skein.QuantumTorus R q (faceForm n F)}

omit [IsManifold (𝓡∂ 2) ∞ D] [IsManifold (𝓡∂ 2) ∞ S] [Fintype F] in
/-- Only points of the sides of the triangle go to boundary points. -/
theorem mem_boundary_of_faceMapFamily (hχ : lam.IsFaceMapFamily τ χ) {f : F} {d : D}
    (h : χ f d ∈ (𝓡∂ 2).boundary S) : d ∈ (𝓡∂ 2).boundary D := by
  obtain ⟨x, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective d
  rw [hχ, lam.boundary_eq_iUnion_edgeSet] at h
  obtain ⟨e, -, he⟩ := mem_iUnion₂.1 h
  obtain ⟨k, hk⟩ := lam.exists_faceMap_mem_edgeSet_iff.1 ⟨e, he⟩
  exact (IdealTriangulation.mem_boundary_unit_iff τ).2 ⟨k, x, hk, rfl⟩

/-- **Cutting preserves cut traces.**  The splitting homomorphism followed by a cut trace of the
cut surface is a cut trace. -/
theorem isCutTrace_comp (hn : 0 < n) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hlam₀ : lam₀.IsSmooth (𝓡∂ 2) o₀) (hθ : Skein.StatedSLnSkein.IsSplittingHom a b pr θ)
    (hpr : ∀ f x, pr (lam₀.faceMap f x) = lam.faceMap f x) (hχ : lam.IsFaceMapFamily τ χ)
    (hχ₀ : lam₀.IsFaceMapFamily τ χ₀) (hΦ₀ : IsCutTrace φ₀ lam₀ χ₀ Φ₀) :
    IsCutTrace φ₀ lam χ (Φ₀.comp θ) := by
  intro W hW
  have hg := hθ.1
  have hj := hg.isCutMap
  have hne := IdealTriangulation.lifts_nonempty_of_isEdgeGluing hg hpr hn hW
  have hfin := hj.finite_lifts W
  rw [AlgHom.comp_apply, hθ.2 W hne, Skein.FramedWeb.finsum_faceLifts (χ₁ := χ₀) (fun f d => ?_)
    (fun y => hj.contMDiff.mdifferentiableAt (by simp))
    (fun f d => (hχ₀.contMDiff hτ hlam₀ f).mdifferentiableAt (by simp)) (fun f p => ?_)
    (fun y hy => hj.mem_boundary y hy) (fun f d => mem_boundary_of_faceMapFamily hχ₀)
    (fun x y hxy => ?_) (fun y _ => ?_) hne hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
  · refine Finset.sum_congr rfl fun U hU => hΦ₀ U ?_
    exact IdealTriangulation.isTransverse_of_mem_lifts_of_isEdgeGluing hg hpr hW
      (hfin.mem_toFinset.1 hU)
  · obtain ⟨x, rfl⟩ := (IdealTriangulation.isHomeomorph_faceMap_unit τ).surjective d
    rw [hχ₀, hpr, hχ]
  · have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (χ₀ f) p.1 :=
      (hχ₀.contMDiff hτ hlam₀ f).mdifferentiableAt (by simp)
    let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (χ₀ f) (id : ℝ → ℝ)) p
    have hinj : Function.Injective L := by
      intro u u' huu
      have e := huu
      simp only [L] at e
      rw [mfderiv_prodMap hd mdifferentiableAt_id, mfderiv_id] at e
      exact Prod.ext ((hχ₀.preserves hτ hlam₀ f).injective_mfderiv _ (congrArg Prod.fst e :))
        (congrArg Prod.snd e :)
    exact (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj
  · rcases hj.eq_of_eq x y hxy with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(hj.mem_boundary_iff x).2 (Or.inr h),
        (hj.mem_boundary_iff y).2 (Or.inr (hxy ▸ h))⟩
  · obtain ⟨f, x, rfl⟩ := lam₀.exists_faceMap_eq y
    exact ⟨f, τ.faceMap () x, hχ₀ f x⟩

end Gluing

/-- **The cut trace of a triangulated surface.**  It exists and is homogeneous. -/
theorem exists_isCutTrace (hn : 0 < n) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hφ₀ : IsTriangleHomogeneous φ₀)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (a b : Set S₀) (pr : S₀ → S),
      IsEdgeGluing o₀ o a b pr →
      ∃ θ : Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.StatedSLnSkein n o₀ R (q ^ n),
        Skein.StatedSLnSkein.IsSplittingHom a b pr θ)
    {F : Type v} [Fintype F] (S : Type u) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type w) (lam : IdealTriangulation S F E)
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ χ, lam.IsFaceMapFamily τ χ ∧
      ∃ Φ : Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.QuantumTorus R q (faceForm n F),
        IsCutTrace φ₀ lam χ Φ ∧ IsHomogeneous lam q Φ := by
  refine IdealTriangulation.induction_selfGluing_faceMap_eq_id (F := F)
    (P := fun S _ _ _ o E lam _ => ∃ χ, lam.IsFaceMapFamily τ χ ∧
      ∃ Φ : Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.QuantumTorus R q (faceForm n F),
        IsCutTrace φ₀ lam χ Φ ∧ IsHomogeneous lam q Φ)
    (fun S _ _ _ o E lam h hinj => ?_)
    (fun S₁ S _ _ _ _ _ _ o₁ o E₁ E lam₁ lam h₁ h G hG hG' hid ih => ?_) S o E lam h
  · obtain ⟨χ, hχ⟩ := lam.exists_isFaceMapFamily τ
    exact ⟨χ, hχ, exists_isCutTrace_of_injective hτ h hinj hχ hφ₀⟩
  obtain ⟨χ₁, hχ₁, Φ₁, hΦ₁, hH₁⟩ := ih
  obtain ⟨χ, hχ⟩ := lam.exists_isFaceMapFamily τ
  obtain ⟨f, -, -⟩ := lam₁.side_surjective G.edge₁
  have : Nonempty F := ⟨f⟩
  have hpr : ∀ f x, G.map (lam₁.faceMap f x) = lam.faceMap f x := fun f x => by
    simpa [hid] using G.map_faceMap f x
  obtain ⟨θ, hθ⟩ := hsplit S S₁ o o₁ _ _ G.map (G.isEdgeGluing hG hG' h₁.isPuncturedBordered)
  refine ⟨χ, hχ, Φ₁.comp θ, isCutTrace_comp hn hτ h₁ hθ hpr hχ hχ₁ hΦ₁, ?_⟩
  intro W hW nC nE c e s hp hf hv hs
  have hj := G.isCutMap hG hG'.injective_mfderiv
  have hne := IdealTriangulation.lifts_nonempty_of_isEdgeGluing hθ.1 hpr hn hW
  have hfin := hθ.1.isCutMap.finite_lifts W
  have hWe : W.IsTransverse (lam.edgeSet (G.edgeMap G.edge₁)) := by
    obtain ⟨nC', nE', c', e', s', hp', hf', hv', hs', hT⟩ := hW
    refine ⟨nC', nE', c', e', s', hp', hf', hv', hs', ?_⟩
    rw [← G.image_edgeSet]
    exact hT.mono (IdealTriangulation.image_subset_interiorEdgeSet hθ.1 hpr)
      (IdealTriangulation.isClosed_interiorEdgeSet_sdiff hθ.1 hpr)
  rw [AlgHom.comp_apply, hθ.2 W hne, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum]
  refine sum_mem fun U hU => ?_
  rw [hfin.mem_toFinset] at hU
  obtain ⟨nC₁, nE₁, c₁, e₁, s₁, hp₁, hf₁, hv₁, hs₁⟩ := U.exists_param
  refine Submodule.span_mono (image_mono fun x hx =>
    isEndExponent_of_mem_lifts G hid hj hWe hU hp hf hs hp₁ hf₁ hs₁ hx) ?_
  exact hH₁ U (IdealTriangulation.isTransverse_of_mem_lifts_of_isEdgeGluing hθ.1 hpr hW hU)
    nC₁ nE₁ c₁ e₁ s₁ hp₁ hf₁ hv₁ hs₁

/-- **Cut traces descend to the tori of the surfaces.**  On every triangulated surface some
algebra map to its torus is, read in the torus of the faces, a cut trace. -/
theorem exists_algHom_isCutTrace (hn : 0 < n) (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (hφ₀ : IsTriangleHomogeneous φ₀)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (a b : Set S₀) (pr : S₀ → S),
      IsEdgeGluing o₀ o a b pr →
      ∃ θ : Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.StatedSLnSkein n o₀ R (q ^ n),
        Skein.StatedSLnSkein.IsSplittingHom a b pr θ)
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type w)
    [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ T : Skein.StatedSLnSkein n o R (q ^ n) →ₐ[R] Skein.FockGoncharovTorus R q lam n,
      ∃ χ, lam.IsFaceMapFamily τ χ ∧ IsCutTrace φ₀ lam χ ((toFaceTorus n lam q).comp T) := by
  obtain ⟨χ, hχ, Φ, hΦ, hH⟩ := exists_isCutTrace hn hτ hφ₀ hsplit S o E lam h
  obtain ⟨T, hT, -⟩ := exists_algHom_toFaceTorus lam q Φ
    (G := Skein.StatedSLnSkein.mk o R (q ^ n) '' {W | W.IsTransverse lam.interiorEdgeSet})
    (by
      refine eq_top_iff.2 ?_
      rw [← Skein.StatedSLnSkein.span_range_mk (o := o) (q ^ n)]
      refine Submodule.span_mono ?_
      rintro _ ⟨W, rfl⟩
      obtain ⟨W', hi, hW'⟩ := h.exists_isotopic_isTransverse W
      exact ⟨W', hW', (Skein.StatedSLnSkein.mk_eq_of_isotopic hi).symm⟩)
    (by
      rintro _ ⟨W, hW, rfl⟩
      obtain ⟨nC, nE, c, e, s, hp, hf, hv, hs, hT⟩ := hW
      exact Submodule.span_mono (image_mono fun x hx => hx.1)
        (hH W ⟨nC, nE, c, e, s, hp, hf, hv, hs, hT⟩ nC nE c e s hp hf hv hs))
  exact ⟨T, χ, hχ, by rw [hT]; exact hΦ⟩

end SLnTriangle
