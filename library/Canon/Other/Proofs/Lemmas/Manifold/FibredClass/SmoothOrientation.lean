import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# A topologically orientable smooth manifold is smoothly orientable

The tangent space at a point gets the standard orientation or its opposite as the inverse of the
preferred chart there is positively read or not in the oriented topological atlas.

## Main results

* `Canon.IsOrientableManifold.isSmoothlyOrientable`
-/

noncomputable section

open Metric Filter Topology Set
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- A smooth manifold with an oriented topological atlas is smoothly orientable. -/
theorem IsOrientableManifold.isSmoothlyOrientable (h : IsOrientableManifold n M) :
    IsSmoothlyOrientable (𝓡 n) M := by
  classical
  obtain ⟨-, A, hcov, hA⟩ := h
  let φ := fun x : M ↦ chartAt (EuclideanSpace ℝ (Fin n)) x
  let P := fun x : M ↦ IsPositivelyRead A (φ x).symm (φ x x)
  let o := euclideanOrientation n
  -- the sign is read off any class
  have hP : ∀ (x : M), ∀ e ∈ A, x ∈ e.source → ∀ {F : SphereToPuncturedMap n},
      HasLocalClass (e ∘ (φ x).symm) (φ x x) F → (P x ↔ IsChosenClass ⟦F⟧) := by
    intro x e he hxe F hF
    have hx := (φ x).left_inv (mem_chart_source _ x)
    refine ⟨fun ⟨e', he', hxe', F', hF', hc⟩ ↦ ?_,
      fun h ↦ ⟨e, he, hx.symm ▸ hxe, F, hF, h⟩⟩
    have := hasLocalClass_chart_change hA
      ((φ x).continuousAt_symm ((φ x).map_source (mem_chart_source _ x))) he' he hxe'
      (hx.symm ▸ hxe) hF'
    rwa [Quotient.sound (this.homotopic hF : F'.Homotopic F)] at hc
  refine ⟨⟨fun x ↦ if P x then o else -o, fun x ↦ ?_⟩⟩
  obtain ⟨e, he, hxe⟩ := hcov x (manifoldInterior_eq_univ_of_chartedSpace.ge (mem_univ x))
  set g := (φ x).symm.trans e
  have hu : φ x x ∈ g.source :=
    ⟨(φ x).map_source (mem_chart_source _ x), by simpa [φ, (φ x).left_inv (mem_chart_source _ x)]⟩
  obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_ball.mem_iff.1 (g.open_source.mem_nhds hu)
  obtain ⟨F, hF⟩ := exists_hasLocalClass g.continuousOn g.injOn (g.open_source.mem_nhds hu)
  filter_upwards [((φ x).isOpen_inter_preimage isOpen_ball).mem_nhds
    (⟨mem_chart_source _ x, show φ x x ∈ ball (φ x x) R from mem_ball_self hR⟩ :
      x ∈ (φ x).source ∩ φ x ⁻¹' ball (φ x x) R)] with y hy
  have hxs : y ∈ (φ x).source := hy.1
  have hyy : y ∈ (φ y).source := mem_chart_source _ y
  have hye : y ∈ e.source := by simpa [g, (φ x).left_inv hxs] using (hsub hy.2).2
  have hFy : HasLocalClass g (φ x y) F :=
    (hasLocalClass_iff_of_isPreconnected isOpen_ball (convex_ball (φ x x) R).isPreconnected
      (g.continuousOn.mono hsub) (g.injOn.mono hsub) (mem_ball_self hR) hy.2).1 hF
  have hbij : Function.Bijective (tangentCoordChange (𝓡 n) y x y).toLinearMap :=
    Function.bijective_iff_has_inverse.2 ⟨tangentCoordChange (𝓡 n) x y y,
      tangentCoordChange_symm hxs hyy, tangentCoordChange_symm hyy hxs⟩
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
  set t := (φ y).symm.trans (φ x)
  have ht : φ y y ∈ t.source :=
    ⟨(φ y).map_source hyy, by simpa [t, (φ y).left_inv hyy] using hxs⟩
  have hL : HasFDerivAt t
      (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (φ y y) := by
    have := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) (x := y) (y := x) (z := y)
      ⟨mem_extChartAt_source y, by simpa [φ] using hy.1⟩
    rw [show range (𝓡 n) = univ from range_id, hasFDerivWithinAt_univ] at this
    exact this
  have hty : t (φ y y) = φ x y := by simp [t, (φ y).left_inv hyy]
  -- the class at `y` is that at `x` moved by the derivative of the change of charts
  have hcomp : HasLocalClass (e ∘ (φ y).symm) (φ y y)
    (sphereClassComp F (linearSphereClass L)) := by
    have hev := OpenPartialHomeomorph.eventually_continuousAt t ht
    refine HasLocalClass.congr (HasLocalClass.comp (g := g) (f := t) (hty.symm ▸ hFy)
      (hasLocalClass_of_hasFDerivAt hL hev) (t.continuousAt ht) ?_ ?_) ?_
    · rw [hty]
      exact OpenPartialHomeomorph.eventually_continuousAt g (hsub hy.2)
    · rw [hty]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (g.open_source.mem_nhds (hsub hy.2)),
        self_mem_nhdsWithin] with z hz hne h' using hne (g.injOn hz (hsub hy.2) h')
    · filter_upwards [t.open_source.mem_nhds ht] with z hz
      exact congrArg e ((φ x).left_inv hz.2)
  have hPx := hP x e he hxe hF
  have hPy := hP y e he hye hcomp
  have hne := reflectClass_ne g.open_source g.continuousOn g.injOn hu hF
  have hdet0 : (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det ≠ 0 :=
    (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  rcases hdet0.lt_or_gt with hd | hd
  · have hc : (⟦sphereClassComp F (linearSphereClass L)⟧ : Quotient (sphereClassSetoid n)) =
        reflectClass ⟦F⟧ := Quotient.sound (sphereClassComp_homotopic (.refl F)
          (linearSphereClass_homotopic_of_det_mul_pos
            (mul_pos_of_neg_of_neg hd det_coordReflection)))
    rw [hc, isChosenClass_reflectClass hne, ← hPx] at hPy
    have hrev : PreservesOrientation (tangentCoordChange (𝓡 n) y x y).toLinearMap o (-o) :=
      (preservesOrientation_or_neg hbij o o).resolve_left fun h' ↦
        hd.not_gt ((preservesOrientation_self_iff_det_pos _ o).1 h')
    by_cases hx : P x
    · rw [if_neg (hPy.not.2 (not_not.2 hx)), if_pos hx]
      have h2 := preservesOrientation_neg_iff.2 hrev
      have ho : -(-o) = o := neg_neg o
      exact cast (congrArg (PreservesOrientation _ (-o)) ho) h2
    · rw [if_pos (hPy.2 hx), if_neg hx]
      exact hrev
  · have hc : (⟦sphereClassComp F (linearSphereClass L)⟧ : Quotient (sphereClassSetoid n)) = ⟦F⟧ :=
      Quotient.sound ((sphereClassComp_homotopic (.refl F)
        ((linearSphereClass_homotopic_iff L).2 hd)).trans
          (by rw [sphereClassComp_sphereToPunctured]))
    rw [hc, ← hPx] at hPy
    have hkeep : PreservesOrientation (tangentCoordChange (𝓡 n) y x y).toLinearMap o o :=
      (preservesOrientation_self_iff_det_pos _ o).2 hd
    simp only [hPy]
    split_ifs
    exacts [hkeep, preservesOrientation_neg_iff.2 hkeep]

end Canon

end
