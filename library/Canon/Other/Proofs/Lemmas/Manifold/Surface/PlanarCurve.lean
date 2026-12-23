import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Complex.Circle

/-!
# Null-homotopic curves in planar regions and Jordan curves in discs

A simple closed curve that is null-homotopic in a planar region bounds a disc in the region, and a
simple closed curve inside a disc bounds a disc inside it.

## Main results

* `Canon.IsPlanarRegion.exists_isDiscMap_of_injOn_sphere`
* `Canon.IsDiscMap.exists_isDiscMap_of_mapsTo_ball`
-/

noncomputable section

open Set Metric Function Bornology Complex
open scoped Topology

namespace Canon

/-- An injective image of the circle is not the whole 2-sphere. -/
theorem image_sphere_ne_univ {γ : ℂ → TwoSphere} (hγ : ContinuousOn γ (sphere 0 1))
    (hi : InjOn γ (sphere 0 1)) : γ '' sphere 0 1 ≠ univ := by
  intro h
  have : Nonempty TwoSphere := ⟨γ 1⟩
  have : CompactSpace (sphere (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hc : Continuous fun z : sphere (0 : ℂ) 1 ↦ γ z :=
    hγ.comp_continuous continuous_subtype_val fun z ↦ z.2
  have hb : Bijective fun z : sphere (0 : ℂ) 1 ↦ γ z := by
    refine ⟨fun z w e ↦ Subtype.ext (hi z.2 w.2 e), fun y ↦ ?_⟩
    obtain ⟨z, hz, rfl⟩ := h.ge (mem_univ y)
    exact ⟨⟨z, hz⟩, rfl⟩
  let φ := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
  let g : TwoSphere → ℂ := fun y ↦ (φ.symm y : ℂ)
  have hgc : Continuous g := continuous_subtype_val.comp φ.symm.continuous
  have hgi : Injective g := Subtype.val_injective.comp φ.symm.injective
  have hopen : IsOpen (range g) := image_univ ▸ isOpen_image_of_planeCharts hasPlaneCharts_sphere
    hasPlaneCharts_plane isOpen_univ hgc.continuousOn hgi.injOn
  have hclosed : IsClosed (range g) := (isCompact_range hgc).isClosed
  have huniv : range g = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ (range_nonempty g)
  exact NormedSpace.unbounded_univ ℝ ℂ (huniv ▸ (isCompact_range hgc).isBounded)

/-- A point enclosed by a Jordan curve lies on every disc spanned by the curve in the plane. -/
theorem mem_image_closedBall_of_jordan {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (hi : InjOn F (sphere 0 1)) {Ω : Set ℂ} (hΩo : IsOpen Ω) (hΩb : IsBounded Ω)
    (hfr : frontier Ω = F '' sphere 0 1) {a : ℂ} (ha : a ∈ Ω) : a ∈ F '' closedBall 0 1 := by
  by_contra hout
  set C := F '' sphere 0 1
  have hC : IsCompact C := (isCompact_sphere _ _).image_of_continuousOn
    (hF.mono sphere_subset_closedBall)
  obtain ⟨b, hb⟩ : (closure Ω ∪ F '' closedBall 0 1)ᶜ.Nonempty := by
    rw [nonempty_compl]
    exact fun h ↦ NormedSpace.unbounded_univ ℝ ℂ
      (h ▸ hΩb.closure.union ((isCompact_closedBall _ _).image_of_continuousOn hF).isBounded)
  rw [compl_union] at hb
  have haC : a ∈ Cᶜ := fun h ↦ hout (image_mono sphere_subset_closedBall h)
  have hbC : b ∈ Cᶜ := fun h ↦ hb.2 (image_mono sphere_subset_closedBall h)
  have hlog : HasLogOn (fun z ↦ (F z - a) / (F z - b)) (closedBall 0 1) := by
    refine hasLogOn_of_convex (convex_closedBall _ _) ?_ fun z hz ↦ ?_
    · exact (hF.sub continuousOn_const).div (hF.sub continuousOn_const) fun z hz ↦
        sub_ne_zero.2 fun e ↦ hb.2 ⟨z, hz, e⟩
    · exact div_ne_zero (sub_ne_zero.2 fun e ↦ hout ⟨z, hz, e⟩)
        (sub_ne_zero.2 fun e ↦ hb.2 ⟨z, hz, e⟩)
  have hback : ContinuousOn (invFunOn F (sphere 0 1)) C :=
    continuousOn_invFunOn (isCompact_sphere _ _) (hF.mono sphere_subset_closedBall) hi
  have hlogC : HasLogOn (fun z ↦ (z - a) / (z - b)) C :=
    (hlog.comp hback fun z hz ↦ sphere_subset_closedBall (invFunOn_mem hz)).congr
      fun z hz ↦ by simp [comp_apply, invFunOn_eq hz]
  have heq := connectedComponentIn_eq_of_hasLogOn hC haC hbC hlogC
  have hsub : connectedComponentIn Cᶜ a ⊆ Ω :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hΩo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
      (fun y hy ↦ or_iff_not_imp_left.2 fun hyΩ h ↦ connectedComponentIn_subset _ _ hy
        (hfr ▸ hΩo.frontier_eq ▸ ⟨h, hyΩ⟩))
      ⟨a, mem_connectedComponentIn haC, ha⟩
  exact hb.1 (subset_closure (hsub (heq ▸ mem_connectedComponentIn hbC)))

variable {S : Type*} [TopologicalSpace S]

/-- A simple closed curve that spans a singular disc in a planar region bounds an embedded disc in
the region. -/
theorem IsPlanarRegion.exists_isDiscMap_of_injOn_sphere [Nonempty S] {K : Set S}
    {f : S → TwoSphere} {ι : Type} {g : ι → ℂ → TwoSphere} (hK : IsPlanarRegion K f g)
    {F : ℂ → S} (hF : ContinuousOn F (closedBall 0 1)) (hFK : MapsTo F (closedBall 0 1) K)
    (hi : InjOn F (sphere 0 1)) :
    ∃ G : ℂ → S, IsDiscMap G ∧ G '' sphere 0 1 = F '' sphere 0 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set c := fun z ↦ f (F z)
  have hc : ContinuousOn c (closedBall 0 1) := hK.continuousOn.comp hF hFK
  have hci : InjOn c (sphere 0 1) := fun z hz w hw e ↦
    hi hz hw (hK.injOn (hFK (sphere_subset_closedBall hz)) (hFK (sphere_subset_closedBall hw)) e)
  obtain ⟨q, hqC, hq⟩ : ∃ q, q ∉ c '' sphere 0 1 ∧ (f '' K ≠ univ → q ∉ f '' K) := by
    by_cases h : f '' K = univ
    · obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1
        (image_sphere_ne_univ (hc.mono sphere_subset_closedBall) hci)
      exact ⟨q, hq, fun h' ↦ absurd h h'⟩
    · obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem _).1 h
      refine ⟨q, ?_, fun _ ↦ hq⟩
      rintro ⟨z, hz, rfl⟩
      exact hq ⟨_, hFK (sphere_subset_closedBall hz), rfl⟩
  set σ : OpenPartialHomeomorph TwoSphere ℂ := (stereographic' 2 q).trans
    orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
  have hsrc : σ.source = {q}ᶜ := by simp [σ]
  have htgt : σ.target = univ := by simp [σ]
  have hmem : ∀ {y}, y ≠ q → y ∈ σ.source := fun h ↦ by simpa [hsrc]
  have hσt : ∀ z, z ∈ σ.target := fun z ↦ htgt ▸ mem_univ z
  -- the curve in the plane
  set γ : Circle → ℂ := fun z ↦ σ (c z)
  have hsph : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z ↦
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  have hne : ∀ {z}, z ∈ sphere (0 : ℂ) 1 → c z ≠ q := fun hz e ↦ hqC ⟨_, hz, e⟩
  have hσc : ContinuousOn (fun z ↦ σ (c z)) (sphere 0 1) :=
    σ.continuousOn.comp (hc.mono sphere_subset_closedBall) fun z hz ↦ hmem (hne hz)
  have hγ : Continuous γ := hσc.comp_continuous continuous_subtype_val hsph
  have hγi : Injective γ := fun z w e ↦ Subtype.ext (hci (hsph z) (hsph w)
    (σ.injOn (hmem (hne (hsph z))) (hmem (hne (hsph w))) e))
  obtain ⟨J, hJc, hJi, hJs, hJo, hJb, -, hJfr⟩ := exists_jordan_disc hγ hγi
  have hrange : range γ = (fun z ↦ σ (c z)) '' sphere 0 1 :=
    Subset.antisymm (range_subset_iff.2 fun z ↦ mem_image_of_mem _ (hsph z))
      (image_subset_iff.2 fun z hz ↦
        ⟨⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩, rfl⟩)
  -- the disc lies in the region
  have hJK : ∀ z ∈ closedBall (0 : ℂ) 1, σ.symm (J z) ∈ f '' K := by
    intro z hz
    by_cases hzs : z ∈ sphere (0 : ℂ) 1
    · obtain ⟨w, hw, e⟩ := hrange.le (hJs.le ⟨z, hzs, rfl⟩)
      rw [← e, σ.left_inv (hmem (hne hw))]
      exact ⟨_, hFK (sphere_subset_closedBall hw), rfl⟩
    · by_contra hout
      have hfK : f '' K ≠ univ := fun h ↦ hout (h ▸ mem_univ _)
      have hqc : ∀ w ∈ closedBall (0 : ℂ) 1, c w ≠ q := fun w hw e ↦
        hq hfK ⟨_, hFK hw, e⟩
      obtain ⟨w, hw, e⟩ := mem_image_closedBall_of_jordan
        (σ.continuousOn.comp hc fun w hw ↦ hmem (hqc w hw))
        (fun x hx y hy e ↦ hci hx hy (σ.injOn (hmem (hne hx)) (hmem (hne hy)) e))
        hJo hJb (hJfr.trans hrange) (mem_image_of_mem J (mem_ball.2
          (lt_of_le_of_ne (mem_closedBall.1 hz) hzs)))
      refine hout ?_
      rw [← e]
      show σ.symm (σ (c w)) ∈ f '' K
      rw [σ.left_inv (hmem (hqc w hw))]
      exact ⟨_, hFK hw, rfl⟩
  refine ⟨fun z ↦ invFunOn f K (σ.symm (J z)), ⟨?_, fun z hz w hw e ↦ ?_⟩, ?_⟩
  · exact (hK.continuousOn_inv.comp (σ.continuousOn_symm.comp hJc fun z _ ↦ hσt _)
      fun z hz ↦ hJK z hz)
  · have e' := congrArg f e
    rw [invFunOn_eq (hJK z hz), invFunOn_eq (hJK w hw)] at e'
    exact hJi hz hw (σ.symm.injOn (hσt _) (hσt _) e')
  · show (fun z ↦ invFunOn f K (σ.symm (J z))) '' sphere 0 1 = _
    rw [show (fun z ↦ invFunOn f K (σ.symm (J z))) = (invFunOn f K ∘ σ.symm) ∘ J from rfl,
      image_comp, hJs, hrange, image_image]
    refine image_congr fun z hz ↦ ?_
    show invFunOn f K (σ.symm (σ (c z))) = F z
    rw [σ.left_inv (hmem (hne hz))]
    exact hK.injOn.leftInvOn_invFunOn (hFK (sphere_subset_closedBall hz))

/-- A simple closed curve inside an embedded disc bounds a disc inside it. -/
theorem IsDiscMap.exists_isDiscMap_of_mapsTo_ball [T2Space S] [Nonempty S] {D γ : ℂ → S}
    (hD : IsDiscMap D) (hγ : ContinuousOn γ (sphere 0 1)) (hi : InjOn γ (sphere 0 1))
    (hmem : MapsTo γ (sphere 0 1) (D '' ball 0 1)) :
    ∃ G : ℂ → S, IsDiscMap G ∧ G '' sphere 0 1 = γ '' sphere 0 1 ∧
      G '' closedBall 0 1 ⊆ D '' ball 0 1 := by
  have hsph : ∀ z : Circle, (z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z ↦
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe z)
  set R := invFunOn D (closedBall 0 1)
  have hR : ContinuousOn R (D '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuousOn hD.injOn
  set δ : Circle → ℂ := fun z ↦ R (γ z)
  have hsub := image_mono (f := D) (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
  have hball : ∀ z ∈ sphere (0 : ℂ) 1, R (γ z) ∈ ball (0 : ℂ) 1 ∧ D (R (γ z)) = γ z := by
    intro z hz
    obtain ⟨w, hw, e⟩ := hmem hz
    rw [← e]
    have : R (D w) = w := hD.injOn.leftInvOn_invFunOn (ball_subset_closedBall hw)
    rw [this]
    exact ⟨hw, rfl⟩
  have hδ : Continuous δ := (hR.comp hγ fun z hz ↦ hsub (hmem hz)).comp_continuous
    continuous_subtype_val hsph
  have hδi : Injective δ := fun z w e ↦ Subtype.ext (hi (hsph z) (hsph w) (by
    rw [← (hball _ (hsph z)).2, ← (hball _ (hsph w)).2]
    exact congrArg D e))
  obtain ⟨J, hJc, hJi, hJs, hJo, hJb, -, hJfr⟩ := exists_jordan_disc hδ hδi
  have hrange : range δ = (fun z ↦ R (γ z)) '' sphere 0 1 :=
    Subset.antisymm (range_subset_iff.2 fun z ↦ mem_image_of_mem _ (hsph z))
      (image_subset_iff.2 fun z hz ↦
        ⟨⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩, rfl⟩)
  have hin : MapsTo J (closedBall 0 1) (ball 0 1) := fun z hz ↦ by
    refine closure_subset_of_frontier_subset (Ω := ball 0 1) isBounded_ball ?_ hJo hJb ?_
      (ContinuousWithinAt.mem_closure_image ((hJc z hz).mono ball_subset_closedBall)
        (by rwa [closure_ball _ one_ne_zero]))
    · have h : IsPreconnected ((ball (0 : ℂ) 1)ᶜ) := by
        rw [show (ball (0 : ℂ) 1)ᶜ = closure (closedBall 0 1)ᶜ by
          rw [closure_compl, interior_closedBall _ one_ne_zero]]
        exact (isPreconnected_compl_closedBall 0 1).closure
      exact h
    · rw [hJfr, hrange]
      rintro _ ⟨w, hw, rfl⟩
      exact (hball w hw).1
  refine ⟨D ∘ J, ⟨hD.continuousOn.comp hJc fun z hz ↦ ball_subset_closedBall (hin hz),
    fun z hz w hw e ↦ hJi hz hw (hD.injOn (ball_subset_closedBall (hin hz))
      (ball_subset_closedBall (hin hw)) e)⟩, ?_, ?_⟩
  · rw [image_comp, hJs, hrange, image_image]
    exact image_congr fun z hz ↦ (hball z hz).2
  · rw [image_comp]
    exact image_mono hin.image_subset

end Canon

end
