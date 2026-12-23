/-
Two systems of curves are made transverse without new points on a third curve.
-/
import Canon.Lemmas.QuantumTrace.Reindex.SkeinTrivial
import Canon.Lemmas.FurtherProofs.ClosedPositivity.CrossingMap
import Canon.Lemmas.Skein.RogerYang.Independence.AmbientIsotopy
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Lemmas.Surface.NormalCurve.Transverse
import Canon.Lemmas.Surface.NormalCurveDisc
import Canon.Lemmas.Surface.SmoothCurveTopology

/-!
# General position of two systems of curves along a third curve

Two systems of disjoint simple closed curves of a closed surface, each of which meets a smooth
simple closed curve `C` in finitely many points, are made transverse by an isotopy of the second
one.  First its points on `C` slide along `C` off the points of the first system.  Then a
neighbourhood of the first system without points of the second one on `C` contains the rest of the
isotopy, and no new points on `C` arise.

## Main results

* `Surface.IsSmoothSimpleClosedCurve.exists_diffeomorph_slide`: finitely many points of a curve
  slide off finitely many points.
* `Skein.isWallCurve_of_isArcAt`: a closed set of smooth arcs is a wall curve.
* `Skein.exists_diffeomorph_isTransversePair`: general position.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface FurtherProofs.ClosedPositivity

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **Sliding along a curve.**  A diffeomorphism of the closed surface which is isotopic to the
identity and keeps the smooth simple closed curve `C` moves finitely many points of `C` off
finitely many points. -/
theorem IsSmoothSimpleClosedCurve.exists_diffeomorph_slide [CompactSpace F]
    [BoundarylessManifold (𝓡∂ 2) F] {C P Q : Set F} (hC : IsSmoothSimpleClosedCurve C)
    (hP : P.Finite) (hQ : Q.Finite) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, Manifold.IsSmoothlyIsotopicRefl φ ∧ φ '' C = C ∧
      ∀ p ∈ C ∩ P, φ p ∉ Q := by
  obtain ⟨γ, hsm, hper, himm, hinj, -, rfl⟩ := hC
  -- the bad angles
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ ∉ ⋃ p ∈ P, ⋃ q ∈ Q, range fun k : ℤ =>
      invFun γ q - invFun γ p + k :=
    (ne_univ_iff_exists_notMem _).1 fun h => not_countable_univ (α := ℝ) <| h ▸
      hP.countable.biUnion fun p _ => hQ.countable.biUnion fun q _ => countable_range _
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hshift : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + u * θ := fun u =>
    (contDiff_id.add contDiff_const).contMDiff
  let L : ℝ → Knot.Link (𝓡∂ 2) F 1 := fun u =>
    { toFun := fun _ t => γ (t / (2 * Real.pi) + u * θ)
      contMDiff' := fun _ => (hsm.comp (hshift u)).comp
        (contDiff_id.div_const (2 * Real.pi)).contMDiff
      periodic' := fun _ => periodic_comp_div_two_pi (γ := fun t => γ (t + u * θ)) fun t => by
        rw [add_right_comm, hper]
      mfderiv_ne_zero' := fun _ t => mfderiv_comp_div_two_pi_ne_zero
        (γ := fun t => γ (t + u * θ)) (hsm.comp (hshift u)) (fun t => by
          rw [show (fun t => γ (t + u * θ)) = γ ∘ fun t => t + u * θ from rfl,
            mfderiv_comp t (hsm.mdifferentiableAt (by simp))
              ((hshift u).mdifferentiableAt (by simp))]
          refine (himm _).comp ?_
          rw [mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id]
          exact injective_id) t
      injective' := fun i j s t h => ⟨Subsingleton.elim i j,
        exists_sub_eq_of_comp_div_two_pi (γ := fun t => γ (t + u * θ)) (fun t t' h => by
          obtain ⟨k, hk⟩ := hinj _ _ h
          exact ⟨k, by linarith⟩) h⟩ }
  have hL : Knot.Link.IsSmoothFamily L := fun i => hsm.comp <|
    ((contDiff_id.div_const (2 * Real.pi)).contMDiff.comp contMDiff_snd).add
      ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)
  obtain ⟨h, hh, h0, -, h1⟩ := Skein.RogerYang.ArcDetermined.exists_diffeomorph_family_of_links L
    hL isOpen_univ fun _ _ _ _ => mem_univ _
  have key : ∀ t, h 1 (γ t) = γ (t + θ) := fun t => by
    have := h1 0 (t * (2 * Real.pi))
    simpa [L, mul_div_cancel_right₀ _ h2π] using this
  refine ⟨h 1, .of_family hh h0 fun _ => rfl, ?_, ?_⟩
  · rw [← range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨t + θ, (key t).symm⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨t - θ, (key _).trans (by rw [sub_add_cancel])⟩
  · rintro p ⟨hpC, hpP⟩ hq
    rw [← invFun_eq hpC, key] at hq
    obtain ⟨k, hk⟩ := hinj _ _ (invFun_eq (f := γ) (b := γ (invFun γ p + θ)) ⟨_, rfl⟩)
    refine hθ (mem_iUnion₂.2 ⟨p, hpP, mem_iUnion₂.2 ⟨_, hq, k, ?_⟩⟩)
    dsimp only
    linarith

end Surface

namespace Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

open SurfaceDiagram in
omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A closed subset of a surface without boundary which is a smooth arc near each of its points is
a wall curve. -/
theorem isWallCurve_of_isArcAt [BoundarylessManifold (𝓡∂ 2) F] {W : Set F} (hW : IsClosed W)
    (h : ∀ p ∈ W, IsArcAt W p) : IsWallCurve (𝓡∂ 2) W := by
  refine ⟨hW, ?_, fun p hp => ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact disjoint_empty W
  obtain ⟨e, ⟨hes, hesymm⟩, hpe, -, heW⟩ := h p hp
  have hs : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ) ∞ (fun z => e z 1) e.source :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.comp_contMDiffOn hes
  refine ⟨e.source, e.open_source.mem_nhds hpe, fun z => e z 1, hs, ?_, fun z hz h0 => ?_⟩
  · ext z
    constructor
    · exact fun hz => ⟨hz.2, (heW.subset (mem_image_of_mem e hz)).1⟩
    · rintro ⟨hz, hz1⟩
      obtain ⟨w, hw, hwz⟩ := heW.superset ⟨hz1, e.map_source hz⟩
      rwa [← e.injOn hw.2 hz hwz]
  · have ht := e.open_target.mem_nhds (e.map_source hz.2)
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ) (fun z => e z 1) (e.symm (e z)) 0 := by
      rw [e.left_inv hz.2]
      exact h0 ▸ (((hs z hz.2).mdifferentiableWithinAt (by simp)).mdifferentiableAt
        (e.open_source.mem_nhds hz.2)).hasMFDerivAt
    have h2 := (h1.comp (e z) (((hesymm _ (e.map_source hz.2)).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt ht).hasMFDerivAt).mfderiv
    have h3 : (fun z => e z 1) ∘ e.symm =ᶠ[𝓝 (e z)] EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      filter_upwards [ht] with x hx
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (e.right_inv hx)
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at h2
    have h4 : EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) (EuclideanSpace.single 1 (1 : ℝ)) = 0 :=
      DFunLike.congr_fun h2 (EuclideanSpace.single 1 1)
    simp at h4

omit [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A curve which crosses a set transversally in a point of a curve of this set is not tangent to
the latter. -/
theorem IsTransverseAtB.linearIndependent_pathVelocity {W : Set F} {x γ : ℝ → F} {s t : ℝ}
    (h : IsTransverseAtB (𝓡∂ 2) W γ t) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t)
    (hx : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) x s) (hx0 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) x s ≠ 0)
    (hxW : ∀ r, x r ∈ W) (hst : x s = γ t) :
    LinearIndependent ℝ ![Goldman.pathVelocity (𝓡∂ 2) x s, Goldman.pathVelocity (𝓡∂ 2) γ t] := by
  obtain ⟨U, hU, f, hf, hWU, d, hd, hdf⟩ := h
  have hfd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ t) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ t)) :=
    (((hf _ (mem_of_mem_nhds hU)).mdifferentiableWithinAt (by simp)).mdifferentiableAt
      hU).hasMFDerivAt
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ t) with hD
  have h1 : D (Goldman.pathVelocity (𝓡∂ 2) γ t) = d := by
    have e1 : HasFDerivAt (f ∘ γ) (D.comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t : ℝ →L[ℝ] _)) t :=
      (hfd.comp t hγ.hasMFDerivAt).hasFDerivAt
    exact e1.hasDerivAt.unique hdf
  have h2 : D (Goldman.pathVelocity (𝓡∂ 2) x s) = 0 := by
    have e0 : f ∘ x =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [hx.continuousAt (hst ▸ hU)] with r hr
      exact (hWU.subset ⟨hxW r, hr⟩).2
    have e1 : HasFDerivAt (f ∘ x) (D.comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) x s : ℝ →L[ℝ] _)) s :=
      ((hst ▸ hfd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f (x s) D).comp s hx.hasMFDerivAt).hasFDerivAt
    exact e1.hasDerivAt.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq e0)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hb : b = 0 := by
    have := congrArg D hab
    rw [map_add, map_smul, map_smul, h1, h2, smul_zero, zero_add, map_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hd
  refine ⟨?_, hb⟩
  rw [hb, zero_smul, add_zero] at hab
  refine (smul_eq_zero.1 hab).resolve_right fun h0 => hx0 ?_
  ext
  exact h0

/-- **General position along a curve.**  Two systems of curves of a closed surface with finitely
many points on the smooth simple closed curve `C` are made transverse, without a common point on
`C`, by a diffeomorphism which is isotopic to the identity and moves the second system.  It does
not raise the number of points of the second system on `C`. -/
theorem exists_diffeomorph_isTransversePair [CompactSpace F] [BoundarylessManifold (𝓡∂ 2) F]
    {m n : ℕ} {x : Fin m → ℝ → F} {y : Fin n → ℝ → F} (hx : IsCurveSystem x)
    (hy : IsCurveSystem y) {C : Set F} (hC : IsSmoothSimpleClosedCurve C)
    (hxC : ((⋃ i, range (x i)) ∩ C).Finite) (hyC : ((⋃ j, range (y j)) ∩ C).Finite) :
    ∃ φ : F ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ F, Manifold.IsSmoothlyIsotopicRefl φ ∧
      IsTransversePair x (fun j => φ ∘ y j) ∧ (∀ i s j t, x i s = φ (y j t) → x i s ∉ C) ∧
      (φ '' (⋃ j, range (y j)) ∩ C).encard ≤ ((⋃ j, range (y j)) ∩ C).encard := by
  obtain ⟨φ₁, hφ₁, hφC, hφP⟩ := hC.exists_diffeomorph_slide hyC hxC
  set W := ⋃ i, range (x i) with hWdef
  have hc : ∀ i, IsCompact (range (x i)) := fun i =>
    (hx.periodic i).compact_of_continuous one_ne_zero (hx.contMDiff i).continuous
  have hW : IsWallCurve (𝓡∂ 2) W := IsWallCurve.iUnion (fun i => isWallCurve_of_isArcAt
    (hc i).isClosed fun p hp => (hx.isSmoothSimpleClosedCurve i).isArcAt hp)
    hx.pairwise_disjoint_range
  have hy₁ : IsCurveSystem fun j => φ₁ ∘ y j := hy.comp_diffeomorph φ₁
  -- the points of the second system on the curve
  set P := φ₁ '' (⋃ j, range (y j)) ∩ C with hP
  have hPeq : P = φ₁ '' ((⋃ j, range (y j)) ∩ C) := by
    rw [image_inter (f := φ₁) φ₁.injective, hφC]
  have hPfin : P.Finite := hPeq ▸ hyC.image _
  have hPW : W ⊆ Pᶜ := fun p hpW hpP => by
    obtain ⟨q, hq, rfl⟩ := hPeq.subset hpP
    exact hφP q ⟨hq.2, hq⟩ ⟨hpW, hpP.2⟩
  obtain ⟨O, hO, hWO, hOP⟩ := (isCompact_iUnion hc).exists_isOpen_closure_subset
    (hPfin.isClosed.isOpen_compl.mem_nhdsSet.2 hPW)
  have hCc : IsClosed C := hC.isSimpleClosedCurve.isCompact.isClosed
  obtain ⟨φ₂, Ψ, -, -, hΨ, hΨO, hΨO', -, hφ₂, hV, htr⟩ :=
    hW.exists_diffeomorph_isTransverseAtB_of_subset hO hWO hy₁.contMDiff hy₁.periodic
    (V := fun _ => (C ∩ closure O)ᶜ) (fun _ => (hCc.inter isClosed_closure).isOpen_compl)
    fun j t h => hOP h.2 ⟨mem_image_of_mem _ (mem_iUnion.2 ⟨j, t, rfl⟩), h.1⟩
  have hy₂ : IsCurveSystem fun j => (φ₁.trans φ₂) ∘ y j := hy.comp_diffeomorph _
  refine ⟨φ₁.trans φ₂, hφ₁.trans hφ₂, ⟨hx, hy₂, fun i s j t hst => ?_⟩, fun i s j t hst hsC => ?_,
    ?_⟩
  · exact (htr j t (mem_iUnion.2 ⟨i, s, hst⟩)).linearIndependent_pathVelocity
      ((hy₂.contMDiff j).mdifferentiable (by simp) t) ((hx.contMDiff i).mdifferentiable (by simp) s)
      (hx.mfderiv_ne_zero i s) (fun r => mem_iUnion.2 ⟨i, r, rfl⟩) hst
  · exact hV j t ((show x i s = φ₂ (φ₁ (y j t)) from hst) ▸
      ⟨hsC, subset_closure (hWO (mem_iUnion.2 ⟨i, s, rfl⟩))⟩)
  · refine le_trans (encard_le_encard ?_) (hPeq ▸ encard_image_le φ₁ _ : P.encard ≤ _)
    rintro _ ⟨⟨q, hq, rfl⟩, hqC⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
    have hqO : φ₁ (y j t) ∉ O := fun h => hV j t ⟨hqC, subset_closure (hΨ _ ▸ hΨO' 1 _ h)⟩
    have hfix : φ₂ (φ₁ (y j t)) = φ₁ (y j t) := (hΨ _).symm.trans (hΨO 1 _ hqO)
    rw [Diffeomorph.coe_trans, comp_apply, hfix] at hqC ⊢
    exact ⟨mem_image_of_mem _ hq, hqC⟩

end Skein
