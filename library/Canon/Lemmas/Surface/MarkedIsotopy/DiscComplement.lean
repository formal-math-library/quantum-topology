/-
A surface with boundary without the insides of disjoint discs.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Lemmas.Manifold.RegularCut

/-!
# Taking discs out of a surface with boundary

Let `e i : ℂ → S` parametrise finitely many disjoint open sets of a surface `S` with boundary. When
the insides of the unit discs are taken out, a surface with boundary is left. Its boundary consists
of the boundary of `S` and of the unit circles, and away from the centres of the discs `S` retracts
to it.

## Main definitions and results

* `Surface.discComplement e`: what is left.
* `Surface.exists_manifold_discComplement`: it is a surface.
* `Surface.exists_retraction_discComplement`: the retraction.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S ι : Type*} {e : ι → ℂ → S}

/-- What is left when the insides of the unit discs of a family of discs are taken out. -/
def discComplement (e : ι → ℂ → S) : Set S := (⋃ i, e i '' ball 0 1)ᶜ

/-- The points of the discs that are left. -/
theorem apply_mem_discComplement (hinj : ∀ i, Injective (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) {i : ι} {z : ℂ} :
    e i z ∈ discComplement e ↔ 1 ≤ ‖z‖ := by
  simp only [discComplement, mem_compl_iff, mem_iUnion, mem_image, mem_ball_zero_iff, not_exists,
    not_and]
  refine ⟨fun h => not_lt.1 fun hz => h i z hz rfl, fun h j w hw he => ?_⟩
  obtain rfl : j = i := by
    by_contra hji
    exact (hd hji).le_bot ⟨mem_range_self w, z, he.symm⟩
  exact absurd (hinj j he ▸ hw) (not_lt.2 h)

variable [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- What is left is closed. -/
theorem isClosed_discComplement (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e i)) :
    IsClosed (discComplement e) :=
  (isOpen_iUnion fun i => (he i).isLocalHomeomorph.isOpenMap _ isOpen_ball).isClosed_compl

/-- What is left is a neighbourhood of its points off the unit circles. -/
theorem discComplement_mem_nhds [T2Space S] [Finite ι]
    (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e i)) {x : S} (hx : x ∈ discComplement e)
    (hx' : x ∉ ⋃ i, e i '' sphere 0 1) : discComplement e ∈ 𝓝 x := by
  have hc : IsClosed (⋃ i, e i '' closedBall 0 1) := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall 0 1).image (he i).contMDiff.continuous).isClosed
  refine mem_of_superset (hc.isOpen_compl.mem_nhds fun h => ?_)
    (compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall))
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 h
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hz | hz
  · exact hx (mem_iUnion.2 ⟨i, z, mem_ball_zero_iff.2 hz, rfl⟩)
  · exact hx' (mem_iUnion.2 ⟨i, z, mem_sphere_zero_iff_norm.2 hz, rfl⟩)

/-- **The surface without the insides of disjoint discs.** -/
theorem exists_manifold_discComplement [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [Finite ι]
    (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e i)) (hinj : ∀ i, Injective (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) (discComplement e))
      (_ : IsManifold (𝓡∂ 2) ∞ (discComplement e)),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : discComplement e → S) ∧
      (∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : discComplement e → S) x)) ∧
      (∀ x : discComplement e, (𝓡∂ 2).IsBoundaryPoint x ↔
        (𝓡∂ 2).IsBoundaryPoint (x : S) ∨ (x : S) ∈ ⋃ i, e i '' sphere 0 1) ∧
      ∀ {E' H' X : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
        {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
        {f : X → discComplement e} {s : Set X} {y : X},
        ContMDiffWithinAt J (𝓡∂ 2) ∞ ((Subtype.val : discComplement e → S) ∘ f) s y →
          ContMDiffWithinAt J (𝓡∂ 2) ∞ f s y := by
  have hrim : ∀ {x : S}, x ∈ ⋃ i, e i '' sphere 0 1 → (𝓡∂ 2).IsInteriorPoint x ∧
      ∃ (h : S → ℝ) (O : Set S), O ∈ 𝓝 x ∧ ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h O ∧ h x = 0 ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) h x ≠ 0 ∧ ∀ y ∈ O, y ∈ discComplement e ↔ 0 ≤ h y := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx
    replace hz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    let h : S → ℝ := fun y => ‖invFunOn (e i) univ y‖ ^ 2 - 1
    have hh : ∀ w, h (e i w) = ‖w‖ ^ 2 - 1 := fun w => by
      show ‖invFunOn (e i) univ (e i w)‖ ^ 2 - 1 = ‖w‖ ^ 2 - 1
      rw [(hinj i).injOn.leftInvOn_invFunOn (mem_univ w)]
    have hsm : ∀ w, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h (e i w) := fun w =>
      ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff.contMDiffAt.comp (e i w)
        (isLocalDiffeomorphAt_invFunOn isOpen_univ (hinj i).injOn (mem_univ w)
          (he i w)).contMDiffAt
    refine ⟨((he i z).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint,
      h, range (e i), (he i).isOpen_range.mem_nhds ⟨z, rfl⟩, ?_, by rw [hh, hz]; norm_num,
      fun h0 => ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact (hsm w).contMDiffWithinAt
    · have h1 := mfderiv_comp_apply z ((hsm z).mdifferentiableAt (by simp))
        ((he i z).contMDiffAt.mdifferentiableAt (by simp)) z
      rw [h0, mfderiv_eq_fderiv, show h ∘ e i = fun w => ‖w‖ ^ 2 - 1 from funext hh,
        fderiv_sub_const, fderiv_norm_sq_apply] at h1
      have h2 : (2 • innerSL ℝ z) z = 0 := h1
      norm_num [hz] at h2
    · rintro _ ⟨w, rfl⟩
      rw [apply_mem_discComplement hinj hd, hh, sub_nonneg, one_le_sq_iff₀ (norm_nonneg w)]
  obtain ⟨c, hm, hval, hbij, hbd, hlift⟩ := exists_manifold_cut (K := discComplement e) fun x hx =>
    (em (x ∈ ⋃ i, e i '' sphere 0 1)).symm.imp (discComplement_mem_nhds he hx) hrim
  refine ⟨c, hm, hval, hbij, fun x => (hbd x).trans (or_congr_right
    ⟨fun h => by_contra fun h' => h (discComplement_mem_nhds he x.2 h'), fun h hx => ?_⟩), hlift⟩
  obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 h
  have h1 : e i ⁻¹' discComplement e = (ball 0 1)ᶜ := by
    ext w
    rw [mem_preimage, apply_mem_discComplement hinj hd, mem_compl_iff, mem_ball_zero_iff, not_lt]
  have h2 := (he i).contMDiff.continuous.continuousAt.preimage_mem_nhds (hzx.symm ▸ hx)
  rw [h1, ← mem_interior_iff_mem_nhds, interior_compl, closure_ball _ one_ne_zero] at h2
  exact h2 (sphere_subset_closedBall hz)

/-- **The retraction.** Away from the centres of the discs the surface retracts to what is left. -/
theorem exists_retraction_discComplement [T2Space S] [Finite ι]
    (he : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (e i)) (hinj : ∀ i, Injective (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∃ r : S → S, ContinuousOn r (range fun i => e i 0)ᶜ ∧
      (∀ x ∉ range fun i => e i 0, r x ∈ discComplement e) ∧ ∀ x ∈ discComplement e, r x = x := by
  -- in the discs the points are pushed outwards to the unit circle
  let k : ℂ → ℂ := fun z => max 1 ‖z‖⁻¹ • z
  have hk1 : ∀ {z}, 1 ≤ ‖z‖ → k z = z := fun {z} hz => by
    show max 1 ‖z‖⁻¹ • z = z
    rw [max_eq_left (inv_le_one_of_one_le₀ hz), one_smul]
  have hk : ∀ {z}, z ≠ 0 → 1 ≤ ‖k z‖ := fun {z} hz => by
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      ← inv_mul_cancel₀ hz'.ne']
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hz'.le
  have hd' : Pairwise fun i j => Disjoint (e i '' univ) (e j '' univ) := by
    simpa only [image_univ] using hd
  have hr : ∀ i z, implantFamily e univ k (e i z) = e i (k z) := fun i z =>
    implantFamily_apply (fun i => (hinj i).injOn) hd' k i (mem_univ z)
  have hout : ∀ x ∉ ⋃ i, e i '' ball 0 1, implantFamily e univ k x = x := fun x hx =>
    implantFamily_of_notMem_image (fun i => (hinj i).injOn) hd' (C := ball 0 1)
      (fun z hz => hk1 (not_lt.1 fun h => hz (mem_ball_zero_iff.2 h)))
      fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
  refine ⟨implantFamily e univ k, fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ?_,
    hout⟩
  · by_cases h : ∃ i, x ∈ range (e i)
    · obtain ⟨i, z, rfl⟩ := h
      have hz : z ≠ 0 := by
        rintro rfl
        exact hx ⟨i, rfl⟩
      have hkz : ContinuousAt k z := ((continuousAt_const (y := (1 : ℝ))).max
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hz))).smul continuousAt_id
      have hleft : ∀ w, invFunOn (e i) univ (e i w) = w := fun w =>
        (hinj i).injOn.leftInvOn_invFunOn (mem_univ w)
      have h1 : ContinuousAt (k ∘ invFunOn (e i) univ) (e i z) :=
        ContinuousAt.comp (by rwa [hleft]) (isLocalDiffeomorphAt_invFunOn isOpen_univ
          (hinj i).injOn (mem_univ z) (he i z)).contMDiffAt.continuousAt
      refine ((he i).contMDiff.continuous.continuousAt.comp h1).congr ?_
      filter_upwards [(he i).isOpen_range.mem_nhds ⟨z, rfl⟩]
      rintro _ ⟨w, rfl⟩
      rw [comp_apply, comp_apply, hr, hleft]
    · have hc : IsClosed (⋃ i, e i '' closedBall 0 1) := isClosed_iUnion_of_finite fun i =>
        ((isCompact_closedBall 0 1).image (he i).contMDiff.continuous).isClosed
      refine continuousAt_id.congr ?_
      filter_upwards [hc.isOpen_compl.mem_nhds fun h' => h
        ((mem_iUnion.1 h').imp fun i hi => image_subset_range _ _ hi)] with y hy
      exact (hout y fun h' => hy (iUnion_mono (fun i => image_mono ball_subset_closedBall) h')).symm
  · by_cases h : ∃ i, x ∈ range (e i)
    · obtain ⟨i, z, rfl⟩ := h
      rw [hr, apply_mem_discComplement hinj hd]
      refine hk ?_
      rintro rfl
      exact hx ⟨i, rfl⟩
    · have h' : x ∉ ⋃ i, e i '' ball 0 1 := fun h' => h
        ((mem_iUnion.1 h').imp fun i hi => image_subset_range _ _ hi)
      rw [hout x h']
      exact h'

end Surface
