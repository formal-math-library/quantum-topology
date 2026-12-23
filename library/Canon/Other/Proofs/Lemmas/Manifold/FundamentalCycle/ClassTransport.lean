import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains

/-!
# Local orientation classes under maps

Local orientation classes on manifolds with boundary are carried to each other by maps that are
orientation preserving local diffeomorphisms at the point.
-/

noncomputable section

open Module Set
open scoped Manifold Topology

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F H'} {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

variable {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}

/-- A fundamental cycle is a chain with boundary in the boundary and with the local orientation
class at every interior point. -/
theorem isFundamentalCycle_iff {n : ℕ} {c : singularChains M n} :
    IsFundamentalCycle o c ↔
      (singularChainComplex M).d n (n - 1) c ∈ chainsWithin (I.boundary M) (n - 1) ∧
        ∀ x, I.IsInteriorPoint x → HasLocalOrientationClass o x c :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    ⟨fun ⟨σ, s, b, h, hb⟩ ↦ ⟨σ, s, h, b, hb⟩, fun ⟨σ, s, h, b, hb⟩ ↦ ⟨σ, s, b, h, hb⟩⟩

/-- The negative of a chain has the class of the opposite orientation. -/
theorem HasLocalOrientationClass.neg {x : M} {n : ℕ} {c : singularChains M n}
    (h : HasLocalOrientationClass o x c) : HasLocalOrientationClass (-o) x (-c) := by
  obtain ⟨σ, s, ⟨hn, v, hv, ht, hσ, hs⟩, hc⟩ := h
  refine ⟨σ, -s, ⟨hn, v, hv, ht, hσ, ?_⟩, ?_⟩
  · rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
    · exact Or.inr ⟨rfl, (neg_neg (o.orient x)).symm ▸ hp⟩
    · exact Or.inl ⟨neg_neg 1, hp⟩
  · convert hc.neg using 1
    rw [neg_zsmul]
    abel

omit [FiniteDimensional ℝ F] in
/-- A linear map preserving an orientation carries a scaled positive frame to a positive frame. -/
theorem isPositiveFrame_image {m : ℕ} (hE : finrank ℝ E = m + 1)
    {a : Orientation ℝ E (Fin (finrank ℝ E))} {b : Orientation ℝ F (Fin (finrank ℝ F))}
    {A : E →L[ℝ] F}
    (hA : PreservesOrientation A.toLinearMap a b) {e : Fin (m + 1) → E} {r : ℝ} (hr : 0 < r)
    (he : IsPositiveFrame a fun k ↦ e (Fin.cast hE k)) :
    IsPositiveFrame b fun k ↦ A (r • e (Fin.cast (hA.finrank_eq.trans hE) k)) := by
  obtain ⟨β, ε, -, hsign⟩ := exists_basis_isPositiveFrame a hE
  rw [(hsign _).1] at he
  refine (hA.2 _).1 ((hsign fun k ↦ r • e k).1.2 ?_)
  rw [show β.det (fun k ↦ r • e k) = r ^ (m + 1) * β.det e by
    simpa using β.det.toMultilinearMap.map_smul_univ (fun _ ↦ r) e, mul_left_comm]
  exact mul_pos (by positivity) he

/-- A straight simplex of the chart at `x`, positive or negative for the orientation there, is
carried by a map to the local class at the image of each inner point `y` where the map is a
differentiable local bijection, alone in its fibre, and the orientations correspond. -/
theorem hasLocalOrientationClass_pushChain_chartSimplex {x y : M} {m : ℕ}
    (hE : finrank ℝ E = m + 1) {f : C(M, N)} (hy : y ∈ (extChartAt I x).source)
    (hyi : I.IsInteriorPoint y) (hfy : J.IsInteriorPoint (f y))
    (hd : MDifferentiableAt I J f y)
    (ho : PreservesOrientation
      ((differential I J f y).comp (tangentCoordChange I x y y)).toLinearMap (o.orient x)
      (o'.orient (f y)))
    (hinj : ∀ z, f z = f y → z = y) {σ : SingularSimplex M (m + 1)} {v : Fin (m + 2) → E}
    (hv : convexHull ℝ (range v) ⊆ (extChartAt I x).target)
    (hσ : ∀ t, σ t = (extChartAt I x).symm (straightSimplex v t)) {s : ℤ}
    (hs : (s = 1 ∧ IsPositiveFrame (o.orient x) fun k ↦ simplexEdges v (Fin.cast hE k)) ∨
      (s = -1 ∧ IsPositiveFrame (-o.orient x) fun k ↦ simplexEdges v (Fin.cast hE k)))
    {t₀ : stdSimplex ℝ (Fin (m + 2))} (ht₀ : ∀ k, 0 < t₀ k)
    (hp : straightSimplex v t₀ = extChartAt I x y) :
    HasLocalOrientationClass o' (f y) (Canon.pushChain f (m + 1) (s • σ.toChain)) := by
  have hmaps : MapsTo f ({y} : Set M)ᶜ ({f y} : Set N)ᶜ := fun z hz h ↦ hz (hinj z h)
  set φ := extChartAt I x
  set χ := extChartAt I y
  set ψ := extChartAt J (f y)
  let A := (differential I J f y).comp (tangentCoordChange I x y y)
  let L := (LinearEquiv.ofBijective A.toLinearMap ho.bijective).toContinuousLinearEquiv
  have hF : finrank ℝ F = m + 1 := ho.finrank_eq.trans hE
  have hL : (L : E →L[ℝ] F) = A := ContinuousLinearMap.ext fun _ ↦ rfl
  have hyn : φ.target ∈ 𝓝 (φ y) := by
    have hy' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
    have hr : range I ∈ 𝓝 (φ y) := mem_interior_iff_mem_nhds.1
      (interior_mono (extChartAt_target_subset_range x)
        ((I.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas H x) hy').1 hyi))
    rw [← nhdsWithin_eq_nhds.2 hr]
    exact extChartAt_target_mem_nhdsWithin' hy
  have hχn : χ.target ∈ 𝓝 (χ y) :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hyi)
  have hr : range I ∈ 𝓝 (χ y) := Filter.mem_of_superset hχn (extChartAt_target_subset_range y)
  have hr' : range I ∈ 𝓝 (φ y) := Filter.mem_of_superset hyn (extChartAt_target_subset_range x)
  have hc : HasFDerivAt (χ ∘ φ.symm) (tangentCoordChange I x y y) (φ y) :=
    (hasFDerivWithinAt_tangentCoordChange (I := I) (x := x) (y := y) (z := y)
      ⟨hy, mem_extChartAt_source y⟩).hasFDerivAt hr'
  have hq : (χ ∘ φ.symm) (φ y) = χ y := by rw [Function.comp_apply, φ.left_inv hy]
  have hU₀ : φ.target ∩ φ.symm ⁻¹' χ.source ∈ 𝓝 (φ y) := by
    refine Filter.inter_mem hyn ((continuousAt_extChartAt_symm' hy).preimage_mem_nhds ?_)
    rw [φ.left_inv hy]
    exact extChartAt_source_mem_nhds y
  have hf : HasFDerivAt (ψ ∘ f ∘ φ.symm) (L : E →L[ℝ] F) (φ y) := by
    rw [hL]
    have h₁ : HasFDerivAt (ψ ∘ f ∘ χ.symm) (differential I J f y) ((χ ∘ φ.symm) (φ y)) := by
      rw [hq]
      exact hd.hasMFDerivAt.2.hasFDerivAt hr
    refine (h₁.comp (φ y) hc).congr_of_eventuallyEq ?_
    filter_upwards [hU₀] with z hz
    simp only [Function.comp_apply, χ.left_inv hz.2]
  let U := interior φ.target ∩ φ.symm ⁻¹' (f ⁻¹' ψ.source)
  have hUo : IsOpen U :=
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      ((isOpen_extChartAt_source (f y)).preimage f.continuous)
  have hqU : φ y ∈ U := ⟨mem_interior_iff_mem_nhds.2 hyn, by
    rw [mem_preimage, φ.left_inv hy, mem_preimage]; exact mem_extChartAt_source (f y)⟩
  have hfq : (ψ ∘ f ∘ φ.symm) (φ y) = ψ (f y) := by
    rw [Function.comp_apply, Function.comp_apply, φ.left_inv hy]
  obtain ⟨r, hr₁, hrt⟩ := Metric.mem_nhds_iff.1 (show ψ.target ∈ 𝓝 ((ψ ∘ f ∘ φ.symm) (φ y)) from
    hfq.symm ▸ mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hfy))
  obtain ⟨ρ, hρ, hρU, hlin⟩ := exists_isNullAway_linearisation (m := m) hf
    (hUo.mem_nhds hqU) ((continuousOn_extChartAt (f y)).comp (f.continuous.comp_continuousOn
      ((continuousOn_extChartAt_symm x).mono (inter_subset_left.trans interior_subset)))
      fun _ hz ↦ hz.2) hr₁
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    obtain ⟨b, ε, -, hsign⟩ := exists_basis_isPositiveFrame (o.orient x) hE
    refine linearIndependent_of_det_ne_zero b fun h0 ↦ ?_
    rcases hs with ⟨-, h1⟩ | ⟨-, h1⟩
    · simpa [h0] using (hsign (simplexEdges v)).1.1 h1
    · simpa [h0] using (hsign (simplexEdges v)).2.1 h1
  have hρt : Metric.ball (φ y) ρ ⊆ φ.target :=
    hρU.trans (inter_subset_left.trans interior_subset)
  obtain ⟨r₀, hr₀, w, hw, hew, hpw, hσw⟩ :=
    exists_isNullAway_shrink hv hσ hind ht₀ hp hρ hρt
  obtain ⟨hu, τ, hτ, hτnull⟩ := hlin w hw (by
    rw [hew]
    exact hind.units_smul fun _ ↦ Units.mk0 r₀ hr₀.ne') t₀ ht₀ hpw
  let u : Fin (m + 2) → F := fun k ↦ (ψ ∘ f ∘ φ.symm) (φ y) + L (w k - φ y)
  refine ⟨(chartInverse (f y) hrt).comp (straightSimplexIn (convex_ball _ r) u hu), s,
    ⟨hF, u, (convexHull_min (range_subset_iff.2 hu) (convex_ball _ r)).trans hrt, ⟨t₀, ht₀, ?_⟩,
      fun t ↦ rfl, ?_⟩, ?_⟩
  · show straightSimplex u t₀ = ψ (f y)
    rw [← hfq]
    simp only [u, straightSimplex_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      stdSimplex.sum_eq_one, one_smul, add_eq_left, ← map_smul, ← map_sum, smul_sub,
      Finset.sum_sub_distrib]
    rw [← straightSimplex_apply, hpw, sub_self, map_zero]
  · have hedge : ∀ k, A (r₀ • simplexEdges v k) = u k.succ - u 0 := fun k ↦ by
      rw [← show simplexEdges w k = r₀ • simplexEdges v k from congrFun hew k]
      show A (w _ - w _) = u _ - u _
      simp only [u, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
      rfl
    rcases hs with ⟨rfl, hp₁⟩ | ⟨rfl, hp₁⟩
    · refine Or.inl ⟨rfl, ?_⟩
      convert isPositiveFrame_image hE ho hr₀ (e := simplexEdges v) hp₁ using 2 with k
      exact (hedge _).symm
    · refine Or.inr ⟨rfl, ?_⟩
      convert isPositiveFrame_image hE (preservesOrientation_neg_iff.2 ho) hr₀
        (e := simplexEdges v) hp₁ using 2 with k
      exact (hedge _).symm
  · have hback : (chartInverse (f y) hrt).comp τ =
        f.comp ((chartInverse x hρt).comp (straightSimplexIn (convex_ball (φ y) ρ) w hw)) := by
      refine ContinuousMap.ext fun t ↦ ?_
      show ψ.symm (τ t) = f (φ.symm (straightSimplex w t))
      rw [hτ]
      exact ψ.left_inv (hρU (straightSimplex_mem (convex_ball _ _) hw t)).2
    have hτ' := hτnull.pushChain (chartInverse (f y) hrt) (mapsTo_chartInverse hrt hfq)
    rw [map_sub, pushChain_toChain, pushChain_toChain, hback] at hτ'
    have h₂ := hσw.pushChain f hmaps
    rw [map_sub, pushChain_toChain, pushChain_toChain, pushChain_toChain] at h₂
    have h₃ := h₂.sub hτ'
    rw [map_zsmul, pushChain_toChain]
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · convert h₃ using 1
      simp only [one_smul, u]
      abel
    · convert h₃.neg using 1
      simp only [neg_one_zsmul, u]
      abel

/-- A positive straight simplex of the chart at `x` has the local class at each of its inner points
where the orientations agree with those of the chart. -/
theorem hasLocalOrientationClass_chartSimplex {x y : M} {m : ℕ} (hE : finrank ℝ E = m + 1)
    (hy : y ∈ (extChartAt I x).source) (hyi : I.IsInteriorPoint y)
    (ho : PreservesOrientation (tangentCoordChange I x y y).toLinearMap (o.orient x) (o.orient y))
    {σ : SingularSimplex M (m + 1)} {v : Fin (m + 2) → E}
    (hv : convexHull ℝ (range v) ⊆ (extChartAt I x).target)
    (hσ : ∀ t, σ t = (extChartAt I x).symm (straightSimplex v t))
    (hpos : IsPositiveFrame (o.orient x) fun k ↦ simplexEdges v (Fin.cast hE k))
    {t₀ : stdSimplex ℝ (Fin (m + 2))} (ht₀ : ∀ k, 0 < t₀ k)
    (hp : straightSimplex v t₀ = extChartAt I x y) :
    HasLocalOrientationClass o y σ.toChain := by
  have h := hasLocalOrientationClass_pushChain_chartSimplex (o := o) (o' := o) hE
    (f := ContinuousMap.id M) hy hyi hyi mdifferentiableAt_id (by
      rw [show differential I I (ContinuousMap.id M) y = ContinuousLinearMap.id ℝ E from mfderiv_id,
        ContinuousLinearMap.id_comp]
      exact ho) (fun _ h ↦ h) hv hσ (Or.inl ⟨rfl, hpos⟩) ht₀ hp
  rwa [pushChain_id, one_smul] at h

/-- An orientation preserving map carries the local class at a point that is alone in its fibre
to the local class at the image. -/
theorem HasLocalOrientationClass.pushChain {x : M} {m : ℕ} (hE : finrank ℝ E = m + 1)
    {f : C(M, N)} (hx : I.IsInteriorPoint x) (hfx : J.IsInteriorPoint (f x))
    (hd : MDifferentiableAt I J f x)
    (ho : PreservesOrientation (differential I J f x).toLinearMap (o.orient x)
      (o'.orient (f x)))
    (hinj : ∀ y, f y = f x → y = x) {c : singularChains M (m + 1)}
    (h : HasLocalOrientationClass o x c) :
    HasLocalOrientationClass o' (f x) (Canon.pushChain f (m + 1) c) := by
  obtain ⟨σ, s, ⟨_, v, hv, ⟨t₀, ht₀, hp⟩, hσ, hs⟩, hc⟩ := h
  have hA : (differential I J f x).comp (tangentCoordChange I x x x) = differential I J f x :=
    ContinuousLinearMap.ext fun e ↦ by
      rw [ContinuousLinearMap.comp_apply, tangentCoordChange_self (mem_extChartAt_source x)]
  refine (hasLocalOrientationClass_pushChain_chartSimplex (o := o) hE
    (mem_extChartAt_source x) hx hfx
    hd (hA.symm ▸ ho) hinj hv hσ hs ht₀ hp).congr ?_
  rw [← map_sub]
  exact hc.pushChain f fun y hy h ↦ hy (hinj y h)

end Canon

end
