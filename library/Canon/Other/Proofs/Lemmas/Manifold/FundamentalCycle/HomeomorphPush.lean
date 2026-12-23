import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.ClassTransport
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.InteriorNonzero
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanDegree

/-!
# Local orientation classes under topologically orientation-preserving maps

An injective continuous map that preserves orientations in the sense of local degree carries
local orientation classes to local orientation classes, with no differentiability assumed. Hence
on closed connected oriented manifolds a diffeomorphism preserves orientation as soon as, after
composition with a map that is alone in a fibre and regular there, it is homotopic to an
orientation-preserving homeomorphism.

## Main results

* `HasLocalOrientationClass.pushChain_of_injective`.
* `isOrientationPreserving_of_homotopic_comp`.
-/

noncomputable section

open Module Set Filter
open scoped Manifold Topology ContDiff

namespace Canon

variable {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M]
  {M' : Type} [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M']

/-- An injective map of an open set that preserves orientation at a point carries a cycle away
from the point to a chain agreeing, away from the image, with the translate of the cycle. -/
theorem isNullAway_pushChain_sub_translate {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U) {a : EuclideanSpace ℝ (Fin (m + 1))} (ha : a ∈ U)
    (F : C(U, EuclideanSpace ℝ (Fin (m + 1)))) (hinj : Function.Injective F)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hf : ∀ p : U, F p = f p) (hor : IsOrientationPreservingAt f a)
    (T : C(U, EuclideanSpace ℝ (Fin (m + 1))))
    (hT : ∀ p : U, T p = (p : EuclideanSpace ℝ (Fin (m + 1))) + (f a - a))
    {z : singularChains U (m + 1)} (hz : IsCycleAway (Subtype.val ⁻¹' {a}) z) :
    IsNullAway {f a} (pushChain F (m + 1) z - pushChain T (m + 1) z) := by
  have hFm : MapsTo F (Subtype.val ⁻¹' {a})ᶜ {f a}ᶜ := fun q hq e ↦
    hq (congrArg Subtype.val (hinj (show F q = F ⟨a, ha⟩ from
      (show F q = f a from e).trans (hf ⟨a, ha⟩).symm)))
  have hTinj : Function.Injective T := fun q q' e ↦ Subtype.ext (by
    rwa [hT, hT, add_left_inj] at e)
  have hTa : T ⟨a, ha⟩ = f a := (hT _).trans (add_sub_cancel _ _)
  have hTm : MapsTo T (Subtype.val ⁻¹' {a})ᶜ {f a}ᶜ := fun q hq e ↦
    hq (congrArg Subtype.val (hTinj (show T q = T ⟨a, ha⟩ from
      (show T q = f a from e).trans hTa.symm)))
  have hD := (hz.pushChain F hFm).sub (hz.pushChain T hTm)
  refine isNullAway_of_degreeAt_eq_zero (m := m) hD ?_
  have h := degreeAt_add hD (hz.pushChain T hTm)
  have hTd := degreeAt_map_eq hU ha T hTinj (f := (· + (f a - a))) hT
    ((isOrientationPreservingAt_iff).2 (hasLocalClass_add_const _ a)) hz
  rw [add_sub_cancel] at hTd
  rw [sub_add_cancel, degreeAt_map_eq hU ha F hinj hf hor hz, hTd] at h
  linarith

omit [T2Space M] [T2Space M'] in
/-- An injective map preserving orientation in the sense of local degree carries the local class
at a point to the local class at its image. -/
theorem HasLocalOrientationClass.pushChain_of_injective [IsManifold (𝓡 (m + 1)) 1 M]
    [IsManifold (𝓡 (m + 1)) 1 M'] {o : ManifoldOrientation (𝓡 (m + 1)) M}
    {o' : ManifoldOrientation (𝓡 (m + 1)) M'} {f : C(M, M')} (hf : Function.Injective f)
    (ho : IsTopologicallyOrientationPreserving o o' f) {x : M}
    {c : singularChains M (m + 1)} (h : HasLocalOrientationClass o x c) :
    HasLocalOrientationClass o' (f x) (Canon.pushChain f (m + 1) c) := by
  obtain ⟨σ, s, ⟨hE, v, hv, ⟨t₀, ht₀, hp⟩, hσ, hs⟩, hc⟩ := h
  obtain ⟨L, hL, hdeg⟩ := ho.2 x BoundarylessManifold.isInteriorPoint
  set φ := extChartAt (𝓡 (m + 1)) x
  set ψ := extChartAt (𝓡 (m + 1)) (f x)
  set a := φ x with ha_def
  let F₀ := fun v ↦ L.symm (ψ (f (φ.symm v)))
  have hFa : L (F₀ a) = ψ (f x) := by
    simp [F₀, a, φ, ψ, L.apply_symm_apply]
  have hU₀ : φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) ∈ 𝓝 a :=
    Filter.inter_mem (extChartAt_target_mem_nhds x)
      (continuousAt_extChartAt_symm x |>.preimage_mem_nhds <| by
        rw [show φ.symm a = x from φ.left_inv (mem_extChartAt_source x)]
        exact f.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _))
  obtain ⟨ρ₀, hρ₀, hρU⟩ := Metric.mem_nhds_iff.1 hU₀
  obtain ⟨r₁, hr₁, hr₁t⟩ := Metric.mem_nhds_iff.1 (extChartAt_target_mem_nhds (I := 𝓡 (m + 1))
    (f x))
  let Lc : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := L
  set ρ := min ρ₀ (r₁ / (‖Lc‖ + 1)) with hρ_def
  have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
  set B := Metric.ball a ρ
  have hBU : B ⊆ φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hρU
  have hBt : B ⊆ φ.target := hBU.trans inter_subset_left
  have hLball : ∀ z ∈ B, ψ (f x) + L (z - a) ∈ Metric.ball (ψ (f x)) r₁ := fun z hz ↦ by
    have hz' : ‖z - a‖ < r₁ / (‖Lc‖ + 1) :=
      (mem_ball_iff_norm.1 hz).trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hz'
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact (Lc.le_opNorm _).trans_lt (by nlinarith [norm_nonneg (z - a)])
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE
    refine linearIndependent_of_det_ne_zero b fun h0 ↦ ?_
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [h0] using (hsign (simplexEdges v)).1.1 h1
    · simpa [h0] using (hsign (simplexEdges v)).2.1 h1
  obtain ⟨r₀, hr₀, w, hw, hew, hpw, hσw⟩ := exists_isNullAway_shrink hv hσ hind ht₀ hp hρ hBt
  have hwind : LinearIndependent ℝ (simplexEdges w) := by
    rw [hew]
    exact hind.units_smul fun _ ↦ Units.mk0 r₀ hr₀.ne'
  set σw := straightSimplexIn (convex_ball a ρ) w hw
  set z := σw.toChain
  have haB : a ∈ B := Metric.mem_ball_self hρ
  have hzc : IsCycleAway (Subtype.val ⁻¹' {a} : Set B) z := by
    rw [show z = σw.toChain from rfl, isCycleAway_succ, ← ContinuousMap.comp_id σw,
      ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin σw ?_ (singularBoundary_id_mem_simplexFrontier m)
    exact fun t ht he ↦ straightSimplex_ne_of_interior hwind ht₀ ht
      ((show straightSimplex w t = a from he).trans hpw.symm)
  -- The two images in the model space have the same degree.
  have hψs : ∀ q : B, f (φ.symm q) ∈ ψ.source := fun q ↦ (hBU q.2).2
  let F : C(B, EuclideanSpace ℝ (Fin (m + 1))) := ⟨fun q ↦ F₀ q,
    L.symm.continuous.comp ((continuousOn_extChartAt (f x)).comp_continuous
      (f.continuous.comp (chartInverse x hBt).continuous) hψs)⟩
  have hFinj : Function.Injective F := fun q q' e ↦ Subtype.ext
    (φ.symm.injOn (by simpa using hBt q.2) (by simpa using hBt q'.2)
      (hf (ψ.injOn (hψs q) (hψs q') (L.symm.injective e))))
  let T : C(B, EuclideanSpace ℝ (Fin (m + 1))) := ⟨fun q ↦ (q : _) + (F₀ a - a), by fun_prop⟩
  have hD := isNullAway_pushChain_sub_translate Metric.isOpen_ball haB F hFinj (f := F₀)
    (fun _ ↦ rfl) hdeg T (fun _ ↦ rfl) hzc
  -- Back in the target of the chart at the image.
  have hP : ∀ q : B, ψ (f (φ.symm q)) ∈ ψ.target := fun q ↦ ψ.map_source (hψs q)
  let P : C(B, ψ.target) := ⟨fun q ↦ ⟨_, hP q⟩, (((L : C(EuclideanSpace ℝ (Fin (m + 1)),
      EuclideanSpace ℝ (Fin (m + 1)))).comp F).continuous.congr fun q ↦
        L.apply_symm_apply _).subtype_mk _⟩
  let Q : C(B, ψ.target) := ⟨fun q ↦ ⟨ψ (f x) + L ((q : _) - a), hr₁t (hLball q q.2)⟩,
    (by fun_prop : Continuous fun q : B ↦
      ψ (f x) + L ((q : EuclideanSpace ℝ (Fin (m + 1))) - a)).subtype_mk _⟩
  have hLF : (L : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1)))).comp F =
      (subtypeInclusion ψ.target).comp P :=
    ContinuousMap.ext fun q ↦ L.apply_symm_apply _
  have hLT : (L : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1)))).comp T =
      (subtypeInclusion ψ.target).comp Q :=
    ContinuousMap.ext fun q ↦ by
      show L ((q : _) + (F₀ a - a)) = ψ (f x) + L ((q : _) - a)
      rw [← hFa, ← map_add]
      congr 1
      abel
  have hPm : MapsTo P (Subtype.val ⁻¹' {a})ᶜ (Subtype.val ⁻¹' {ψ (f x)})ᶜ := fun q hq e ↦
    hq (congrArg Subtype.val (hFinj (show F q = F ⟨a, haB⟩ from L.injective
      ((L.apply_symm_apply _).trans ((show ψ (f (φ.symm q)) = ψ (f x) from e).trans hFa.symm)))))
  have hQm : MapsTo Q (Subtype.val ⁻¹' {a})ᶜ (Subtype.val ⁻¹' {ψ (f x)})ᶜ := fun q hq e ↦
    hq (sub_eq_zero.1 (L.map_eq_zero_iff.1 (add_eq_left.1 (show ψ (f x) + _ = ψ (f x) from e))))
  have hLD := hD.pushChain (L : C(EuclideanSpace ℝ (Fin (m + 1)), EuclideanSpace ℝ (Fin (m + 1))))
    (B := {ψ (f x)}) fun y hy e ↦ hy (L.injective ((show L y = ψ (f x) from e).trans hFa.symm))
  rw [map_sub, ← pushChain_comp, ← pushChain_comp, hLF, hLT, pushChain_comp, pushChain_comp,
    ← map_sub] at hLD
  have hV : {ψ (f x)} ⊆ interior ψ.target := singleton_subset_iff.2
    (mem_interior_iff_mem_nhds.2 (extChartAt_target_mem_nhds (f x)))
  have hback := (IsNullAway.of_pushChain isClosed_singleton hV
    ((hzc.pushChain P hPm).sub (hzc.pushChain Q hQm)) hLD).pushChain
      (chartInverse (f x) (subset_refl ψ.target)) (B := {f x}) fun y hy e ↦ hy (by
        have := congrArg ψ (show ψ.symm y = f x from e)
        rwa [ψ.right_inv y.2] at this)
  rw [map_sub, ← pushChain_comp, ← pushChain_comp,
    show (chartInverse (f x) (subset_refl ψ.target)).comp P = f.comp (chartInverse x hBt) from
      ContinuousMap.ext fun q ↦ ψ.left_inv (hψs q), pushChain_comp] at hback
  let u : Fin (m + 2) → EuclideanSpace ℝ (Fin (m + 1)) := fun k ↦ ψ (f x) + L (w k - a)
  have hu : ∀ k, u k ∈ Metric.ball (ψ (f x)) r₁ := fun k ↦ hLball _ (hw k)
  have hQw : ∀ t, (Q (σw t) : EuclideanSpace ℝ (Fin (m + 1))) = straightSimplex u t := fun t ↦ by
    show ψ (f x) + L (straightSimplex w t - a) = straightSimplex u t
    simp only [u, straightSimplex_apply, map_sub, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_smul, stdSimplex.sum_eq_one, one_smul, map_sum, map_smul]
  refine ⟨((chartInverse (f x) (subset_refl ψ.target)).comp Q).comp σw, s, ⟨hE, u,
    (convexHull_min (range_subset_iff.2 hu) (convex_ball _ _)).trans hr₁t, ⟨t₀, ht₀, ?_⟩,
    fun t ↦ congrArg ψ.symm (hQw t), ?_⟩, ?_⟩
  · show straightSimplex u t₀ = ψ (f x)
    rw [← hQw]
    show ψ (f x) + L (straightSimplex w t₀ - a) = ψ (f x)
    rw [hpw, sub_self, map_zero, add_zero]
  · have hedge : ∀ k, Lc (r₀ • simplexEdges v k) = u k.succ - u 0 := fun k ↦ by
      rw [← show simplexEdges w k = r₀ • simplexEdges v k from congrFun hew k]
      show L (w _ - w _) = u _ - u _
      simp only [u, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    rcases hs with ⟨rfl, hp₁⟩ | ⟨rfl, hp₁⟩
    · refine Or.inl ⟨rfl, ?_⟩
      convert isPositiveFrame_image hE (A := Lc) hL hr₀ (e := simplexEdges v) hp₁ using 2 with k
      exact (hedge _).symm
    · refine Or.inr ⟨rfl, ?_⟩
      convert isPositiveFrame_image hE (A := Lc) (preservesOrientation_neg_iff.2 hL) hr₀
        (e := simplexEdges v) hp₁ using 2 with k
      exact (hedge _).symm
  · have hfm : MapsTo f {x}ᶜ {f x}ᶜ := fun y hy e ↦ hy (hf e)
    have h' := (hc.pushChain f hfm).add
      (((hσw.pushChain f hfm).add hback).zsmul s)
    simp only [map_sub, map_zsmul, zsmul_add, zsmul_sub] at h'
    rw [pushChain_toChain (chartInverse (f x) (subset_refl ψ.target) |>.comp Q)] at h'
    convert h' using 1
    abel

/-- On closed connected oriented manifolds a diffeomorphism preserves orientation if its
composite with a map alone and regular in one fibre is homotopic to that of an
orientation-preserving homeomorphism. -/
theorem isOrientationPreserving_of_homotopic_comp [CompactSpace M] [CompactSpace M']
    [PreconnectedSpace M'] [IsManifold (𝓡 (m + 1)) ∞ M] [IsManifold (𝓡 (m + 1)) ∞ M']
    {o : ManifoldOrientation (𝓡 (m + 1)) M} {o' : ManifoldOrientation (𝓡 (m + 1)) M'}
    {h : M ≃ₜ M'} (hh : IsTopologicallyOrientationPreserving o o' h)
    (Φ : M ≃ₘ⟮𝓡 (m + 1), 𝓡 (m + 1)⟯ M') {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N] [IsManifold (𝓡 (m + 1)) 1 N]
    (oN : ManifoldOrientation (𝓡 (m + 1)) N) (G : C(M', N)) {p : M'}
    (hp : ∀ y, G y = G p → y = p) (hd : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) G p)
    (hb : Function.Bijective (differential (𝓡 (m + 1)) (𝓡 (m + 1)) G p))
    (hhom : (G.comp (h : C(M, M'))).Homotopic (G.comp ⟨Φ, Φ.continuous⟩)) :
    IsOrientationPreserving o o' Φ := by
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := m) o
  have hcyc : singularBoundary M m c = 0 := hc.isSingularCycle
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := finrank_euclideanSpace_fin
  have hΦd : MDifferentiable (𝓡 (m + 1)) (𝓡 (m + 1)) Φ := Φ.mdifferentiable (by simp)
  have hΦb : ∀ x, Function.Bijective (differential (𝓡 (m + 1)) (𝓡 (m + 1)) Φ x) := fun x ↦
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).bijective
  intro x₀
  refine (preservesOrientation_or_neg (hΦb x₀) (o.orient x₀) (o'.orient (Φ x₀))).resolve_right ?_
  intro hrev
  set Φc : C(M, M') := ⟨Φ, Φ.continuous⟩
  -- The two pushed cycles have opposite classes at `p`.
  have hloc₁ : HasLocalOrientationClass o' p (Canon.pushChain (h : C(M, M')) (m + 1) c) := by
    have := (hc.hasLocalOrientationClass (h.symm p)).pushChain_of_injective
      (f := (h : C(M, M'))) h.injective hh
    rwa [show (h : C(M, M')) (h.symm p) = p from h.apply_symm_apply p] at this
  have hcyc' : IsSingularCycle (Canon.pushChain Φc (m + 1) c) :=
    show singularBoundary M' m _ = 0 by rw [← pushChain_singularBoundary, hcyc, map_zero]
  have hloc₂ : HasLocalOrientationClass (-o') p (Canon.pushChain Φc (m + 1) c) :=
    (isFundamentalCycle_of_hasLocalOrientationClass hcyc'
      ((hc.hasLocalOrientationClass x₀).pushChain (f := Φc) (o' := -o') hE
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint (hΦd x₀) hrev
        fun y hy ↦ Φ.injective hy)).hasLocalOrientationClass p
  -- At `G p` they have opposite classes and differ by a boundary.
  obtain ⟨oq, hoq⟩ : ∃ oq : ManifoldOrientation (𝓡 (m + 1)) N, PreservesOrientation
      (differential (𝓡 (m + 1)) (𝓡 (m + 1)) G p).toLinearMap (o'.orient p) (oq.orient (G p)) :=
    (preservesOrientation_or_neg hb (o'.orient p) (oN.orient (G p))).elim (fun h' ↦ ⟨oN, h'⟩)
      fun h' ↦ ⟨-oN, h'⟩
  have hG₁ := hloc₁.pushChain hE BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint hd hoq hp
  have hG₂ := (hloc₂.pushChain hE BoundarylessManifold.isInteriorPoint
    BoundarylessManifold.isInteriorPoint hd (o' := -oq) (preservesOrientation_neg_iff.2 hoq) hp).neg
  rw [neg_neg] at hG₂
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic hhom hcyc
  have hw' : IsNullAway {G p} (Canon.pushChain G (m + 1) (Canon.pushChain Φc (m + 1) c) -
      Canon.pushChain G (m + 1) (Canon.pushChain (h : C(M, M')) (m + 1) c)) := by
    refine ⟨-w, ?_⟩
    rw [map_neg, hw, ← pushChain_comp, ← pushChain_comp]
    convert zero_mem (chainsWithin ({G p} : Set N)ᶜ (m + 1)) using 1
    abel
  have hdiff := (hG₁.congr hw').isNullAway_sub BoundarylessManifold.isInteriorPoint hG₂
  rw [sub_neg_eq_add, ← two_zsmul] at hdiff
  obtain ⟨σ, s, hσ, hnull⟩ := hG₁.congr hw'
  have h2 := hdiff.sub (hnull.zsmul 2)
  rw [zsmul_sub, sub_sub_cancel, smul_smul] at h2
  have h0 := hσ.eq_zero_of_isNullAway_zsmul hE BoundarylessManifold.isInteriorPoint h2
  obtain ⟨-, -, -, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := hσ <;> simp at h0

end Canon

end
