import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Nudge
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Small ambient functions that make a height Morse on a submanifold

A height restricted to an immersed manifold, without critical points off a compact part, becomes
Morse with distinct critical values, avoiding finitely many given ones, when a suitable function of
the ambient manifold is added. The function is as small as wanted, also its derivative along a
given field, and is supported in a given neighbourhood of the compact part: in each chart a linear
form in ambient coordinates is added, as in `Canon.Lemmas.Manifold.Morse.Existence`.

## Main results

* `Canon.exists_small_morse_nudge`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  {e : Y → M}

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- The derivative of a vector valued function along a smooth field is continuous. -/
theorem continuous_mfderiv_field {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : M → F}
    (hu : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, F) ∞ u) {v : (x : M) → TangentSpace 𝓘(ℝ, E') x}
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E') M))) :
    Continuous fun x => (show F from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, F) u x (v x)) :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous).comp
    ((hu.continuous_tangentMap (by simp)).comp hv.continuous)

omit [T2Space M] in
/-- About a point of an immersed manifold some ambient vector valued function is a coordinate
system, supported in a given neighbourhood of the image. -/
theorem exists_ambient_coordinates (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e) [T2Space M] {x : Y}
    (hi : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e x)) {W : Set M} (hW : W ∈ 𝓝 (e x)) :
    ∃ u : M → E, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ W ∧
      ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y, x ∈ c.source ∧ ∀ y ∈ c.source, c y = u (e y) := by
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport
    (I := 𝓘(ℝ, E')) (e x)).mem_iff.1 hW
  let ψ := extChartAt 𝓘(ℝ, E') (e x)
  let D : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e x
  obtain ⟨p, hp⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let P : E' →L[ℝ] E := LinearMap.toContinuousLinearMap p
  let u : M → E := fun z => P (b z • ψ z)
  have hu : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ u :=
    P.contMDiff.comp (b.contMDiff_smul (contMDiffOn_extChartAt (n := ∞)))
  have hsupp : tsupport u ⊆ tsupport b := closure_mono fun z hz hbz => hz (by simp [u, hbz])
  have hux : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E) u (e x) P := by
    have h1 : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') ψ (e x) (ContinuousLinearMap.id ℝ E') := by
      have h2 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E'))
        (mem_chart_source E' (e x))).hasMFDerivAt
      rwa [mfderiv_extChartAt_self] at h2
    refine (P.hasMFDerivAt.comp (e x) h1).congr_of_eventuallyEq ?_
    filter_upwards [b.eventuallyEq_one] with z hz
    simp [u, hz]
  have hbij : Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (u ∘ e) x) := by
    rw [(hux.comp x (he.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv]
    have h1 : ∀ w, P (D w) = w := fun w => LinearMap.congr_fun hp w
    exact ⟨LeftInverse.injective (g := id) fun w => h1 w, fun w => ⟨w, h1 w⟩⟩
  obtain ⟨Φ, hx, hΦ⟩ :=
    isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ (hu.comp he).contMDiffOn trivial hbij
  refine ⟨u, hu, b.hasCompactSupport.mono' ((subset_tsupport u).trans hsupp), hsupp.trans hb,
    Φ.toOpenPartialHomeomorph,
    Φ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Φ.contMDiffOn_toFun
      Φ.contMDiffOn_invFun, hx, fun y hy => (hΦ hy).symm⟩

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M] in
/-- A linear form in coordinates makes a function Morse in them. -/
theorem frequently_morse_coordinates {f : Y → ℝ}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) {c : OpenPartialHomeomorph Y E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y) {u : Y → E}
    (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ u) (hcu : ∀ y ∈ c.source, c y = u y) :
    ∃ᶠ ℓ : E →L[ℝ] ℝ in 𝓝 0, ∀ y ∈ c.source,
      IsCriticalPoint 𝓘(ℝ, E) (fun z => f z + ℓ (u z)) y →
        IsNondegenerateCriticalPoint 𝓘(ℝ, E) (fun z => f z + ℓ (u z)) y := by
  have hg : ContDiffOn ℝ 2 (f ∘ c.symm) c.target :=
    ((hf.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hc)).contDiffOn).of_le
      (WithTop.coe_le_coe.2 le_top)
  refine (frequently_injective_hessian_of_fderiv_add_eq_zero c.open_target hg).mono
    fun ℓ hℓ y hy hcrit => ?_
  have hint : (𝓘(ℝ, E)).IsInteriorPoint y := BoundarylessManifold.isInteriorPoint
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun z => f z + ℓ (u z)) y :=
    (hf.add (ℓ.contMDiff.comp hu)).contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hyU : c y ∈ c.target := c.map_source hy
  have hce : c.extend 𝓘(ℝ, E) y = c y := by simp
  have hev : (fun z => f z + ℓ (u z)) ∘ (c.extend 𝓘(ℝ, E)).symm =ᶠ[𝓝 (c y)]
      fun w => (f ∘ c.symm) w + ℓ w := by
    filter_upwards [c.open_target.mem_nhds hyU] with w hw
    simp [← hcu _ (c.map_target hw), c.right_inv hw]
  have hd1 : ∀ w ∈ c.target,
      fderiv ℝ (fun w => (f ∘ c.symm) w + ℓ w) w = fderiv ℝ (f ∘ c.symm) w + ℓ :=
    fun w hw ↦ (((hg.contDiffAt (c.open_target.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt.add ℓ.hasFDerivAt).fderiv
  have h0 := (isCriticalPoint_iff_fderiv_extend_eq_zero hc hy hint h2).1 hcrit
  rw [hce] at h0
  have hd2 : fderiv ℝ (fderiv ℝ ((fun z => f z + ℓ (u z)) ∘ (c.extend 𝓘(ℝ, E)).symm)) (c y) =
      fderiv ℝ (fderiv ℝ (f ∘ c.symm)) (c y) := by
    rw [hev.fderiv.fderiv_eq, Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (c.open_target.mem_nhds hyU) hd1 : _ =ᶠ[_] _)]
    exact fderiv_add_const ℓ
  have h1 : fderiv ℝ (f ∘ c.symm) (c y) + ℓ = 0 := by
    rw [← hd1 _ hyU, ← hev.fderiv_eq]
    exact h0
  refine (isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas hc hy hint h2).2
    ⟨by rwa [hce], fun w hw ↦ hℓ _ hyU h1 ?_⟩
  rw [map_zero, ← hd2]
  rw [hce] at hw
  exact ContinuousLinearMap.ext hw

variable [CompactSpace M]

omit [FiniteDimensional ℝ E'] [T2Space M] in
/-- Small multiples of a function keep a small nudge small and Morse on a compact set. -/
theorem eventually_keep_morse_nudge {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e) {h δ : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ h) (hδ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ δ)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E') x}
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E') M))) {η : ℝ}
    (hδη : ∀ x, |δ x| < η ∧ |fieldDeriv δ v x| < η) {D : Set Y} (hD : IsCompact D)
    (hδD : ∀ y ∈ D, IsCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) y →
      IsNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) y)
    {u : M → F} (hu : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, F) ∞ u) :
    ∀ᶠ ℓ : F →L[ℝ] ℝ in 𝓝 0, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ (fun x => δ x + ℓ (u x)) ∧
      (∀ x, |δ x + ℓ (u x)| < η ∧ |fieldDeriv (fun x => δ x + ℓ (u x)) v x| < η) ∧
      ∀ y ∈ D, IsCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + (δ (e y) + ℓ (u (e y)))) y →
        IsNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + (δ (e y) + ℓ (u (e y)))) y := by
  have hc : Continuous fun x => fieldDeriv δ v x := continuous_mfderiv_field hδ hv
  have hcu := continuous_mfderiv_field hu hv
  have hderiv : ∀ (ℓ : F →L[ℝ] ℝ) x, fieldDeriv (fun x => δ x + ℓ (u x)) v x =
      fieldDeriv δ v x + ℓ (show F from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, F) u x (v x)) := fun ℓ x =>
    DFunLike.congr_fun (((hδ.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.add
      (ℓ.hasMFDerivAt.comp x
        (hu.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt)).mfderiv) (v x)
  have hev1 : ∀ᶠ ℓ : F →L[ℝ] ℝ in 𝓝 0, ∀ x ∈ (univ : Set M),
      |δ x + ℓ (u x)| < η ∧
        |fieldDeriv δ v x + ℓ (show F from mfderiv 𝓘(ℝ, E') 𝓘(ℝ, F) u x (v x))| < η := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    refine (((hδ.continuous.comp continuous_snd).add (continuous_fst.clm_apply
      (hu.continuous.comp continuous_snd))).abs.continuousAt.eventually_lt continuousAt_const
        (by simpa using (hδη x).1)).and
      (((hc.comp continuous_snd).add (continuous_fst.clm_apply
        (hcu.comp continuous_snd))).abs.continuousAt.eventually_lt continuousAt_const
          (by simpa using (hδη x).2))
  let G : (F →L[ℝ] ℝ) → Y → ℝ := fun ℓ y => h (e y) + (δ (e y) + ℓ (u (e y)))
  have hG : ContMDiff (𝓘(ℝ, F →L[ℝ] ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (uncurry G) :=
    ((hh.comp he).comp contMDiff_snd).add (((hδ.comp he).comp contMDiff_snd).add
      (contMDiff_fst.clm_apply ((hu.comp he).comp contMDiff_snd)))
  have hev2 : ∀ᶠ ℓ : F →L[ℝ] ℝ in 𝓝 0, ∀ y ∈ D, IsCriticalPoint 𝓘(ℝ, E) (G ℓ) y →
      IsNondegenerateCriticalPoint 𝓘(ℝ, E) (G ℓ) y :=
    hD.eventually_forall_of_forall_eventually fun y hy =>
      eventually_isNondegenerateOrRegular hG BoundarylessManifold.isInteriorPoint fun hc => by
        simpa [G] using hδD y hy (by simpa [G] using hc)
  filter_upwards [hev1, hev2] with ℓ h1 h2
  exact ⟨hδ.add (ℓ.contMDiff.comp hu),
    fun x => ⟨(h1 x trivial).1, hderiv ℓ x ▸ (h1 x trivial).2⟩, h2⟩

/-- Adding a linear image keeps the supports in a set. -/
private theorem tsupport_add_clm_subset {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {W : Set X} {δ : X → ℝ} {u : X → F} (hδW : tsupport δ ⊆ W)
    (huW : tsupport u ⊆ W) (ℓ : F →L[ℝ] ℝ) : tsupport (fun x => δ x + ℓ (u x)) ⊆ W := by
  refine (closure_mono fun x hx => ?_).trans (closure_union.subset.trans (union_subset hδW huW))
  by_contra hxu
  simp only [mem_union, mem_support, not_or, not_not] at hxu
  exact hx (show δ x + ℓ (u x) = 0 by rw [hxu.1, hxu.2, map_zero, add_zero])

/-- A height restricted to an immersed manifold becomes Morse, with distinct critical values
avoiding finitely many given ones, on adding a small ambient function with small derivative along
a field, supported near the compact part off which there is no critical point. -/
theorem exists_small_morse_nudge (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e) (hinj : Injective e)
    (hi : ∀ y, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e y)) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ h) {v : (x : M) → TangentSpace 𝓘(ℝ, E') x}
    (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E') M))) {W : Set M} (hW : IsOpen W)
    {L L' : Set Y} (hLW : e '' L ⊆ W) (hWL : e ⁻¹' W ⊆ L') (hL' : IsCompact L')
    (hL : IsCompact L) (hreg : ∀ y ∉ L, ¬ IsCriticalPoint 𝓘(ℝ, E) (h ∘ e) y) {A : Set ℝ}
    (hA : A.Finite) {η : ℝ} (hη : 0 < η) :
    ∃ δ : M → ℝ, ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ δ ∧ tsupport δ ⊆ W ∧
      (∀ x, |δ x| < η ∧ |fieldDeriv δ v x| < η) ∧
      IsMorseFunction 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) ∧
      {y | IsCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) y}.Finite ∧
      InjOn (fun y => h (e y) + δ (e y))
        {y | IsCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) y} ∧
      (∀ y, IsCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) y →
        y ∈ L' ∧ h (e y) + δ (e y) ∉ A) := by
  classical
  have hLL' : L ⊆ L' := fun y hy => hWL (hLW (mem_image_of_mem e hy))
  have hint : ∀ y : Y, (𝓘(ℝ, E)).IsInteriorPoint y := fun y =>
    BoundarylessManifold.isInteriorPoint
  -- what is kept along the induction
  let Keep : (M → ℝ) → Set Y → Prop := fun δ D =>
    ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ δ ∧ tsupport δ ⊆ W ∧
      (∀ x, |δ x| < η ∧ |fieldDeriv δ v x| < η) ∧
      ∀ y ∈ D, IsCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) y →
        IsNondegenerateCriticalPoint 𝓘(ℝ, E) (fun y => h (e y) + δ (e y)) y
  have hfar : ∀ δ : M → ℝ, tsupport δ ⊆ W → ∀ y ∉ L', ¬ IsCriticalPoint 𝓘(ℝ, E)
      (fun y => h (e y) + δ (e y)) y := fun δ hδW y hy hcrit => by
    have hev : (fun y => h (e y) + δ (e y)) =ᶠ[𝓝 y] h ∘ e := by
      filter_upwards [((isClosed_tsupport δ).preimage he.continuous).isOpen_compl.mem_nhds
        (fun hm => hy (hWL (hδW hm)) : y ∈ (e ⁻¹' tsupport δ)ᶜ)] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    exact hreg y (fun h => hy (hLL' h)) ⟨(hh.comp he).mdifferentiableAt (by simp),
      by rw [← hev.mfderiv_eq]; exact hcrit.2⟩
  choose u hu hus huW c hc hxc hcu using fun x : L =>
    exists_ambient_coordinates he (hi x) (hW.mem_nhds (hLW (mem_image_of_mem e x.2)))
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace E Y
  choose Kn hKn hKnx hKnc using fun x : L => exists_compact_subset (c x).open_source (hxc x)
  obtain ⟨t, htL⟩ := hL.elim_finite_subcover (fun x : L => interior (Kn x))
    (fun _ => isOpen_interior) fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hKnx ⟨y, hy⟩⟩
  set Z : Set Y := L' \ ⋃ x ∈ t, interior (Kn x)
  have hZ : IsCompact Z := hL'.diff (isOpen_biUnion fun _ _ => isOpen_interior)
  have main : ∀ s ⊆ t, ∃ δ, Keep δ (Z ∪ ⋃ x ∈ s, Kn x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine fun _ => ⟨0, contMDiff_const, by simp [tsupport], fun x => ⟨by simpa, ?_⟩, ?_⟩
      · have h0 : fieldDeriv (I := 𝓘(ℝ, E')) (fun _ : M => (0 : ℝ)) v x = 0 := by
          rw [fieldDeriv, mfderiv_const]
          rfl
        show |fieldDeriv (fun _ : M => (0 : ℝ)) v x| < η
        rwa [h0, abs_zero]
      · intro y hy hcrit
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at hy
        exact absurd (by simpa [Function.comp_def] using hcrit) (hreg y fun h => hy.2 (htL h))
    | insert a s ha ih =>
      intro hst
      obtain ⟨δ, hδ⟩ := ih ((Finset.subset_insert a s).trans hst)
      have hDc : IsCompact (Z ∪ ⋃ x ∈ s, Kn x) := hZ.union (s.finite_toSet.isCompact_biUnion
        fun x _ => hKn x)
      obtain ⟨ℓ, hℓa, hℓk⟩ := ((frequently_morse_coordinates
        ((hh.comp he).add (hδ.1.comp he)) (hc a) ((hu a).comp he)
          (hcu a)).and_eventually
            (eventually_keep_morse_nudge he hh hδ.1 hv hδ.2.2.1 hDc hδ.2.2.2 (hu a))).exists
      refine ⟨_, hℓk.1, tsupport_add_clm_subset hδ.2.1 (huW a) ℓ, hℓk.2.1, fun y hy hcrit => ?_⟩
      simp only [Finset.set_biUnion_insert] at hy
      rcases hy with hy | hy | hy
      · exact hℓk.2.2 y (Or.inl hy) hcrit
      · have := hℓa y (hKnc a hy)
        simp only [comp_apply, Pi.add_apply, add_assoc] at this
        exact this hcrit
      · exact hℓk.2.2 y (Or.inr hy) hcrit
  obtain ⟨δ, hδ, hδW, hδη, hδD⟩ := main t subset_rfl
  set f : Y → ℝ := fun y => h (e y) + δ (e y)
  have hf : IsMorseFunction 𝓘(ℝ, E) f := ⟨(hh.comp he).add (hδ.comp he), fun y hcrit => by
    refine hδD y ?_ hcrit
    have hy : y ∈ L' := by_contra fun hy => hfar δ hδW y hy hcrit
    by_cases hy' : y ∈ ⋃ x ∈ t, interior (Kn x)
    exacts [Or.inr (iUnion₂_mono (fun x _ => interior_subset) hy'), Or.inl ⟨hy, hy'⟩]⟩
  set C : Set Y := {y | IsCriticalPoint 𝓘(ℝ, E) f y}
  have hCL : C ⊆ L' := fun y hy => by_contra fun h => hfar δ hδW y h hy
  have hloc : ∀ y ∈ L', ∀ᶠ z in 𝓝 y, z ∈ C → z = y := fun y _ => by
    by_cases hy : y ∈ C
    · exact (eventually_nhdsWithin_iff.1 ((hf.2 y hy).eventually_not_isCriticalPoint hf.1)).mono
        fun z hz hzC => by_contra fun hne => hz hne hzC
    · have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (uncurry fun _ : ℝ => f) :=
        hf.1.comp contMDiff_snd
      exact ((Continuous.prodMk_right (0 : ℝ)).tendsto y).eventually
        (eventually_not_isCriticalPoint hF (hint y) hy) |>.mono fun z hz hzC => absurd hzC hz
  have hC : C.Finite := by
    obtain ⟨t', -, ht'⟩ := hL'.elim_nhds_subcover (fun y => {z | z ∈ C → z = y}) hloc
    refine t'.finite_toSet.subset fun z hz => ?_
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (ht' (hCL hz))
    exact (hzy hz) ▸ hy
  -- a locally constant function separates the critical values
  have heC : (e '' C).Finite := hC.image e
  obtain ⟨-, w₀, -, -, hw₀, -, hw₀i, hw₀c⟩ := exists_locallyConst_injOn
    (I := 𝓘(ℝ, E')) heC fun x _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw₀.continuous.continuousOn
  have hCW : e '' C ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    by_contra hyW
    refine hreg y (fun hyL => hyW (hLW (mem_image_of_mem e hyL))) ⟨(hh.comp he).mdifferentiableAt
      (by simp), ?_⟩
    have hev : f =ᶠ[𝓝 y] h ∘ e := by
      filter_upwards [((isClosed_tsupport δ).preimage he.continuous).isOpen_compl.mem_nhds
        (fun hm => hyW (hδW hm) : y ∈ (e ⁻¹' tsupport δ)ᶜ)] with z hz
      simp [f, image_eq_zero_of_notMem_tsupport hz]
    rw [← hev.mfderiv_eq]
    exact hy.2
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, E')
    hW.isClosed_compl (heC.isClosed : IsClosed (e '' C)) (disjoint_compl_left.mono_right hCW)
  let w : M → ℝ := fun x => χ x * (w₀ x + (|B| + 1))
  have hw : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, ℝ) ∞ w := χ.contMDiff.mul (hw₀.add contMDiff_const)
  have hwW : tsupport w ⊆ W := fun x hx => by_contra fun hxW => by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    exact (hχ0.filter_mono (nhds_le_nhdsSet hxW)).mono fun z hz => by simp [w, hz]
  have hwC : ∀ p ∈ C, w =ᶠ[𝓝 (e p)] fun _ => w₀ (e p) + (|B| + 1) := fun p hp => by
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem e hp)),
      hw₀c _ (mem_image_of_mem e hp)] with z hz hz'
    simp [w, hz, hz']
  let F : ℝ → Y → ℝ := fun r y => h (e y) + (δ (e y) + r * w (e y))
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (uncurry F) :=
    ((hh.comp he).comp contMDiff_snd).add (((hδ.comp he).comp contMDiff_snd).add
      (contMDiff_fst.mul ((hw.comp he).comp contMDiff_snd)))
  have hF0 : F 0 = f := funext fun y => by simp [F, f]
  have hkeep : ∀ᶠ r : ℝ in 𝓝 0, (∀ x, |δ x + r * w x| < η ∧
      |fieldDeriv (fun x => δ x + r * w x) v x| < η) ∧
      ∀ y ∈ L', IsCriticalPoint 𝓘(ℝ, E) (F r) y →
        IsNondegenerateCriticalPoint 𝓘(ℝ, E) (F r) y := by
    have ht : Tendsto (fun r : ℝ => r • ContinuousLinearMap.id ℝ ℝ) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun r : ℝ => r • ContinuousLinearMap.id ℝ ℝ := by fun_prop
      simpa using hcont.tendsto (0 : ℝ)
    refine (ht.eventually (eventually_keep_morse_nudge he hh hδ hv hδη hL' (fun y _ => hf.2 y)
      hw)).mono fun r hr => ?_
    simpa [F] using hr.2
  set V : Set Y := interior {y | ∀ᶠ z in 𝓝 y, w (e z) = w (e y)}
  have hCV : C ⊆ V := fun p hp => mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [eventually_eventually_nhds.2
      ((he.continuous.tendsto p).eventually (hwC p hp))] with y hy
    exact hy.mono fun z hz => hz.trans hy.self_of_nhds.symm
  have hsame : ∀ r, ∀ y ∈ V, IsCriticalPoint 𝓘(ℝ, E) (F r) y ↔ y ∈ C := fun r y hy => by
    have hev : F r =ᶠ[𝓝 y] fun z => f z + r * w (e y) :=
      Eventually.mono
        (interior_subset (s := {y | ∀ᶠ z in 𝓝 y, w (e z) = w (e y)}) hy) fun z hz => by
        simp only [F, f, hz, add_assoc]
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (F r) y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f y := by
      rw [hev.mfderiv_eq]
      exact (((hf.1.mdifferentiableAt (x := y) (by simp)).hasMFDerivAt.add
        (hasMFDerivAt_const (r * w (e y)) y)).mfderiv).trans (add_zero _)
    exact ⟨fun hc => ⟨hf.1.mdifferentiableAt (by simp), hd ▸ hc.2⟩,
      fun hc => ⟨(contMDiff_member hF r).mdifferentiableAt (by simp), hd.symm ▸ hc.2⟩⟩
  have hregV : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ y ∈ L' \ V, ¬ IsCriticalPoint 𝓘(ℝ, E) (F r) y :=
    (hL'.diff isOpen_interior).eventually_forall_of_forall_eventually fun y hy =>
      eventually_not_isCriticalPoint hF (hint y) fun hc =>
        hy.2 (hCV (show IsCriticalPoint 𝓘(ℝ, E) f y by rwa [hF0] at hc))
  have hval : ∀ r, ∀ p ∈ C, F r p = f p + r * (w₀ (e p) + (|B| + 1)) := fun r p hp => by
    simp [F, f, (hwC p hp).eq_of_nhds, add_assoc]
  have hpos : ∀ p : Y, w₀ (e p) + (|B| + 1) ≠ 0 := fun p => by
    have := (abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hB (e p) trivial))).1
    linarith [le_abs_self B]
  have hne : ∀ (a c k : ℝ), k ≠ 0 → ∀ᶠ r in 𝓝[≠] (0 : ℝ), a + r * k ≠ c := fun a c k hk => by
    have h1 : {r : ℝ | a + r * k = c}.Subsingleton := fun r hr s hs =>
      mul_right_cancel₀ hk (add_left_cancel ((hr : _ = c).trans (hs : _ = c).symm))
    exact nhdsNE_le_cofinite (0 : ℝ) h1.finite.compl_mem_cofinite
  have hsep : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ p ∈ C, F r p ∉ A ∧ ∀ q ∈ C, F r p = F r q → p = q := by
    refine hC.eventually_all.2 fun p hp => ?_
    refine ((hA.eventually_all.2 fun a _ => hne (f p) a _ (hpos p)).mono
      fun r hr ha => hr _ ha (hval r p hp).symm).and (hC.eventually_all.2 fun q hq => ?_)
    by_cases hpq : p = q
    · exact Eventually.of_forall fun _ _ => hpq
    · refine (hne (f p - f q) 0 (w₀ (e p) - w₀ (e q)) (sub_ne_zero.2 fun h =>
        hpq (hinj (hw₀i (mem_image_of_mem e hp) (mem_image_of_mem e hq) h)))).mono
          fun r hr heq => absurd ?_ hr
      rw [hval r p hp, hval r q hq] at heq
      linarith
  obtain ⟨r, ⟨hrη, hrD⟩, hrV, hrsep⟩ := ((hkeep.filter_mono nhdsWithin_le_nhds).and
    ((hregV.filter_mono nhdsWithin_le_nhds).and hsep)).exists
  have hW' : tsupport (fun x => δ x + r * w x) ⊆ W := by
    simpa using tsupport_add_clm_subset hδW hwW (r • ContinuousLinearMap.id ℝ ℝ)
  have hcritL : ∀ y, IsCriticalPoint 𝓘(ℝ, E) (F r) y → y ∈ L' := fun y hy =>
    by_contra fun h => hfar _ hW' y h hy
  have hcritC : ∀ y, IsCriticalPoint 𝓘(ℝ, E) (F r) y → y ∈ C := fun y hy => by
    by_cases hyV : y ∈ V
    · exact (hsame r y hyV).1 hy
    · exact absurd hy (hrV y ⟨hcritL y hy, hyV⟩)
  exact ⟨fun x => δ x + r * w x, hδ.add (contMDiff_const.mul hw), hW', hrη,
    ⟨contMDiff_member hF r, fun y hy => hrD y (hcritL y hy) hy⟩, hC.subset hcritC,
    fun p hp q hq heq => (hrsep p (hcritC p hp)).2 q (hcritC q hq) heq,
    fun y hy => ⟨hcritL y hy, (hrsep y (hcritC y hy)).1⟩⟩

end Canon
