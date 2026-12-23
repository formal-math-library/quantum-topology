/-
What a diffeomorphism between two balanced diagrams carries along.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Sutured.Diffeomorphism.SurfaceMap
import Canon.Lemmas.Virtual.ThickenedBoundary
import Canon.Sutured.DiagramMove

/-!
# What a diffeomorphism of diagrams carries along

Two balanced diagrams that are diffeomorphic compatibly up to isotopy have surfaces with an
orientation preserving diffeomorphism between them, which carries circles to circles and the
regions at the boundary to such regions.  So one is admissible exactly when the other is, and
they have the same generators.

## Main results

* `Sutured.BalancedDiagram.IsSurfaceIso`: the properties of the diffeomorphism.
* `Sutured.BalancedDiagram.AreDiffeomorphic.exists_surfaceIso`: it exists.
* `Sutured.BalancedDiagram.IsSurfaceIso.isAdmissible_iff`,
  `Sutured.BalancedDiagram.IsSurfaceIso.exists_generatorEquiv`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Linear maps near a bijective one differ from it by an automorphism that preserves
orientations. -/
private theorem eventually_eq_comp_of_bijective [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {L : E →L[ℝ] E'} (hL : Function.Bijective L) :
    ∀ᶠ D : E →L[ℝ] E' in 𝓝 L, ∃ A : E' ≃ₗ[ℝ] E', (∀ v, D v = A (L v)) ∧
      ∀ b : _root_.Orientation ℝ E' (Fin (Module.finrank ℝ E')),
        _root_.Orientation.map (Fin (Module.finrank ℝ E')) A b = b := by
  let K : E ≃L[ℝ] E' := (LinearEquiv.ofBijective L.toLinearMap hL).toContinuousLinearEquiv
  have hK : ∀ v, K.symm (L v) = v := fun v => K.symm_apply_apply v
  have hc : Continuous fun D : E →L[ℝ] E' => D.comp (K.symm : E' →L[ℝ] E) :=
    continuous_id.clm_comp continuous_const
  have hopen : IsOpen {D : E →L[ℝ] E' | 0 < (D.comp (K.symm : E' →L[ℝ] E)).det} :=
    isOpen_lt continuous_const (ContinuousLinearMap.continuous_det.comp hc)
  have h1 : L.comp (K.symm : E' →L[ℝ] E) = ContinuousLinearMap.id ℝ E' :=
    ContinuousLinearMap.ext fun w => K.apply_symm_apply w
  have h2 : (ContinuousLinearMap.id ℝ E').det = 1 := LinearMap.det_id
  have h0 : 0 < (L.comp (K.symm : E' →L[ℝ] E)).det := by
    rw [h1, h2]
    exact one_pos
  filter_upwards [hopen.mem_nhds h0] with D hD
  have hT : 0 < LinearMap.det (D.comp (K.symm : E' →L[ℝ] E)).toLinearMap := hD
  refine ⟨LinearMap.equivOfDetNeZero _ hT.ne', fun v => ?_, fun b => ?_⟩
  · exact congrArg D (hK v).symm
  · exact (_root_.Orientation.map_eq_iff_det_pos b _ (Fintype.card_fin _)).2 hT

/-- Carrying orientations is unchanged by an automorphism of the target that does so. -/
private theorem carriesOrientation_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {a : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))}
    {b b' : _root_.Orientation ℝ E' (Fin (Module.finrank ℝ E'))} {D L : E →L[ℝ] E'}
    (B : E' ≃ₗ[ℝ] E') (hB : _root_.Orientation.map (Fin (Module.finrank ℝ E')) B b = b')
    (h : ∀ v, D v = B (L v)) :
    CarriesOrientation (E := E) (E' := E') a b' D ↔
      CarriesOrientation (E := E) (E' := E') a b L :=
  ⟨fun hD => CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B
      (by rw [_root_.Orientation.map_refl, Equiv.refl_apply]) hB hD h,
    fun hL => CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B.symm
      (by rw [_root_.Orientation.map_refl, Equiv.refl_apply])
      (by rw [← _root_.Orientation.map_symm, ← hB, Equiv.symm_apply_apply]) hL
      (fun v => by rw [LinearEquiv.refl_apply, h, LinearEquiv.symm_apply_apply])⟩

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
with bijective differential is locally constant in the parameter `t`. -/
private theorem Orientation.PreservesAt.eventually_iff_param [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (hbij : Function.Bijective (mfderiv I I' (f t₀) x₀)) :
    ∀ᶠ t in 𝓝 t₀, (o.PreservesAt o' (f t) x₀ ↔ o.PreservesAt o' (f t₀) x₀) := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have hT : Filter.Tendsto (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) (𝓝 t₀)
      (𝓝 (mfderiv I I' (f t₀) x₀ : E →L[ℝ] E')) := by
    have h := hD.tendsto
    rw [hD₀] at h
    exact h
  have h3 := hT.eventually (eventually_eq_comp_of_bijective (E := E) (E' := E')
    (L := mfderiv I I' (f t₀) x₀) hbij)
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨A, hA, hAo⟩ := ht3
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  have e1 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀))
      (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) ↔
      CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t x₀))
        (mfderiv I I' (f t) x₀) :=
    carriesOrientation_iff (E := E) (E' := E') B' hB'o hDx
  have e2 : CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀))
      (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) ↔
      CarriesOrientation (E := E) (E' := E') (o.toFun x₀) (o'.toFun (f t₀ x₀))
        (mfderiv I I' (f t₀) x₀) :=
    carriesOrientation_iff (E := E) (E' := E') A (hAo _) hA
  exact e1.symm.trans e2

/-- A jointly `C¹` family of maps whose differentials at a fixed point `x₀` are all bijective
preserves orientation at `x₀` for every value of the parameter as soon as it does so for one
value. -/
private theorem Orientation.PreservesAt.of_family [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ E'] {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {x₀ : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t, x₀))
    (hbij : ∀ t, Function.Bijective (mfderiv I I' (f t) x₀)) {t₀ : ℝ}
    (h₀ : o.PreservesAt o' (f t₀) x₀) (t : ℝ) : o.PreservesAt o' (f t) x₀ := by
  have hev : ∀ t, ∀ᶠ s in 𝓝 t, (o.PreservesAt o' (f s) x₀ ↔ o.PreservesAt o' (f t) x₀) :=
    fun t => Orientation.PreservesAt.eventually_iff_param (hf t) (hbij t)
  have hopen : IsOpen {t | o.PreservesAt o' (f t) x₀} := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    filter_upwards [hev t] with s hs using hs.2 ht
  have hclosed : IsClosed {t | o.PreservesAt o' (f t) x₀} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_)
    filter_upwards [hev t] with s hs using fun h => ht (hs.1 h)
  have huniv : {t | o.PreservesAt o' (f t) x₀} = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀⟩
  exact huniv.symm.subset (Set.mem_univ t)

end Manifold

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The diffeomorphism `e` of the surfaces carries the diagram `D` onto the diagram `D'`: it
preserves orientation and maps the circles of each family onto those of the other in the orders
`σ`, `τ` and the outer regions onto the outer regions. -/
structure IsSurfaceIso (D D' : BalancedDiagram γ)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (σ τ : Fin D.size ≃ Fin D'.size) : Prop where
  /-- It preserves orientation. -/
  det_pos : ∀ z, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z : ℂ →L[ℝ] ℂ).det
  /-- It carries the lower circles to the lower circles. -/
  image_lower : ∀ i, e '' range (D.lower i) = range (D'.lower (σ i))
  /-- It carries the upper circles to the upper circles. -/
  image_upper : ∀ i, e '' range (D.upper i) = range (D'.upper (τ i))
  /-- It carries the outer regions to the outer regions. -/
  image_outer : e '' D.outerRegions = D'.outerRegions

omit [CompactSpace M] [T2Space M] in
/-- Every map of an isotopy starting at the identity preserves orientation. -/
theorem preserves_of_diagram_isotopy (H : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ (fun a : ℝ × M => H a.1 a.2))
    (h0 : ∀ q, H 0 q = q) (t : ℝ) : o.Preserves o (H t) := by
  intro x
  refine Manifold.Orientation.PreservesAt.of_family (f := fun s => H s) (t₀ := 0)
    (fun s => (hH.of_le (by simp)).contMDiffAt)
    (fun s => (((H s).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective) ?_ t
  rw [show H 0 = Diffeomorph.refl (𝓡∂ 3) M ∞ from Diffeomorph.ext h0]
  exact Manifold.Orientation.preserves_diffeomorph_refl o x

/-- **The diffeomorphism of the surfaces** of two diffeomorphic diagrams, with the map of the
manifold that it comes from. -/
theorem AreDiffeomorphic.exists_surfaceIso {D D' : BalancedDiagram γ}
    (h : AreDiffeomorphic D D') :
    ∃ (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
      (σ τ : Fin D.size ≃ Fin D'.size),
      (∀ z, D'.inclusion (e z) = φ (D.inclusion z)) ∧ IsSurfaceIso D D' e σ τ := by
  obtain ⟨H, hH, hH0, hpres, hrange, hsize, σ, τ, hcirc⟩ := h
  obtain ⟨e, he⟩ := exists_surfaceDiffeomorph D D' (H 1) hrange
  have hcomp : H 1 ∘ D.inclusion = D'.inclusion ∘ e := funext fun z => (he z).symm
  have himage : ∀ {s : Set D.Surface} {s' : Set D'.Surface},
      H 1 '' (D.inclusion '' s) = D'.inclusion '' s' → e '' s = s' := fun hs =>
    D'.isEmbedding.injective.image_injective
      ((by rw [← image_comp, ← image_comp, hcomp] : D'.inclusion '' (e '' _) = H 1 '' _).trans hs)
  have hlow : ∀ i, e '' range (D.lower i) = range (D'.lower (Fin.cast hsize.symm (σ i))) :=
    fun i => himage (by simpa only [lowerInM, range_comp] using (hcirc i).1)
  have hupp : ∀ i, e '' range (D.upper i) = range (D'.upper (Fin.cast hsize.symm (τ i))) :=
    fun i => himage (by simpa only [upperInM, range_comp] using (hcirc i).2)
  refine ⟨H 1, e, σ.trans (finCongr hsize.symm), τ.trans (finCongr hsize.symm), he,
    det_mfderiv_pos_of_maps_diagram (H 1) (preserves_of_diagram_isotopy H hH hH0 1) (hpres 1).2.1
      (hpres 1).2.2 e he,
    hlow, hupp, ?_⟩
  have hA : e '' Manifold3.circleSet D.lower = Manifold3.circleSet D'.lower := by
    rw [Manifold3.circleSet, image_iUnion, Manifold3.circleSet,
      ← (σ.trans (finCongr hsize.symm)).surjective.iUnion_comp fun i => range (D'.lower i)]
    exact iUnion_congr hlow
  have hB : e '' Manifold3.circleSet D.upper = Manifold3.circleSet D'.upper := by
    rw [Manifold3.circleSet, image_iUnion, Manifold3.circleSet,
      ← (τ.trans (finCongr hsize.symm)).surjective.iUnion_comp fun i => range (D'.upper i)]
    exact iUnion_congr hupp
  set Ω := Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper
  set Ω' := Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper
  have hΩ : e '' Ω = Ω' := by rw [image_union, hA, hB]
  have hiff : ∀ z, e z ∈ D'.outerRegions ↔ z ∈ D.outerRegions := fun z => by
    have hz : e z ∈ Ω' ↔ z ∈ Ω := hΩ ▸ e.injective.mem_set_image
    show (e z ∉ Ω' ∧ _) ↔ (z ∉ Ω ∧ _)
    refine and_congr (not_congr hz) ?_
    by_cases hzΩ : z ∈ Ω
    · rw [connectedComponentIn_eq_empty (F := Ωᶜ) (not_not_intro hzΩ),
        connectedComponentIn_eq_empty (F := Ω'ᶜ) (not_not_intro (hz.2 hzΩ))]
      simp
    have hcc : connectedComponentIn Ω'ᶜ (e z) = e '' connectedComponentIn Ωᶜ z := by
      have := e.toHomeomorph.image_connectedComponentIn (s := Ωᶜ) hzΩ
      rw [image_compl_eq e.toHomeomorph.bijective] at this
      rw [show (e.toHomeomorph : D.Surface → D'.Surface) = e from rfl, hΩ] at this
      exact this.symm
    rw [hcc, ← image_comp, ← hcomp, image_comp,
      show (H 1 : M → M) = (H 1).toHomeomorph from rfl, ← (H 1).toHomeomorph.image_closure,
      ← image_preimage_eq ((𝓡∂ 3).boundary M) (H 1).toHomeomorph.surjective,
      ← image_inter (H 1).toHomeomorph.injective, image_nonempty]
    refine iff_of_eq (congrArg (fun s => (closure (D.inclusion '' connectedComponentIn Ωᶜ z) ∩
      s).Nonempty) (Set.ext fun q => ?_))
    rw [image_preimage_eq _ (H 1).toHomeomorph.surjective]
    show H 1 q ∈ (𝓡∂ 3).boundary M ↔ q ∈ (𝓡∂ 3).boundary M
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, mem_compl_iff]
    exact not_congr (((H 1).isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).symm
  refine Set.ext fun z' => ?_
  obtain ⟨z, rfl⟩ := e.toHomeomorph.surjective z'
  show e z ∈ e '' D.outerRegions ↔ e z ∈ D'.outerRegions
  rw [hiff]
  exact e.injective.mem_set_image

namespace IsSurfaceIso

variable {D D' : BalancedDiagram γ} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
  {σ τ : Fin D.size ≃ Fin D'.size}

/-- The inverse diffeomorphism carries the second diagram to the first. -/
theorem symm (h : IsSurfaceIso D D' e σ τ) : IsSurfaceIso D' D e.symm σ.symm τ.symm where
  det_pos z := by
    have hc : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm z) : ℂ →L[ℝ] ℂ).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
      have h' := mfderiv_comp z ((e.contMDiff _).mdifferentiableAt (by simp))
        ((e.symm.contMDiff z).mdifferentiableAt (by simp))
      rw [show (e : D.Surface → D'.Surface) ∘ e.symm = id from funext e.apply_symm_apply,
        mfderiv_id] at h'
      exact h'.symm
    have hd : LinearMap.det
        ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (e.symm z)).toLinearMap.comp
          (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm z).toLinearMap) =
        LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det L.toLinearMap) hc
    rw [LinearMap.det_comp, LinearMap.det_id] at hd
    exact pos_of_mul_pos_right (lt_of_lt_of_eq one_pos hd.symm) (h.det_pos _).le
  image_lower i := by
    have := h.image_lower (σ.symm i)
    rw [σ.apply_symm_apply] at this
    rw [← this, ← image_comp]
    simp
  image_upper i := by
    have := h.image_upper (τ.symm i)
    rw [τ.apply_symm_apply] at this
    rw [← this, ← image_comp]
    simp
  image_outer := by
    rw [← h.image_outer, ← image_comp]
    simp

/-- The image of the set of the lower circles. -/
theorem image_circleSet_lower (h : IsSurfaceIso D D' e σ τ) :
    e '' Manifold3.circleSet D.lower = Manifold3.circleSet D'.lower := by
  rw [Manifold3.circleSet, image_iUnion, Manifold3.circleSet,
    ← σ.surjective.iUnion_comp fun i => range (D'.lower i)]
  exact iUnion_congr h.image_lower

/-- The image of the set of the upper circles. -/
theorem image_circleSet_upper (h : IsSurfaceIso D D' e σ τ) :
    e '' Manifold3.circleSet D.upper = Manifold3.circleSet D'.upper := by
  rw [Manifold3.circleSet, image_iUnion, Manifold3.circleSet,
    ← τ.surjective.iUnion_comp fun i => range (D'.upper i)]
  exact iUnion_congr h.image_upper

/-- The diagram carried by a diffeomorphism is admissible exactly when the first is. -/
theorem isAdmissible_iff (h : IsSurfaceIso D D' e σ τ) : D'.IsAdmissible ↔ D.IsAdmissible := by
  have hA : Manifold3.circleSet (fun i => e ∘ D.lower i) = Manifold3.circleSet D'.lower := by
    rw [← h.image_circleSet_lower, Manifold3.circleSet, Manifold3.circleSet, image_iUnion]
    simp only [range_comp]
  have hB : Manifold3.circleSet (fun i => e ∘ D.upper i) = Manifold3.circleSet D'.upper := by
    rw [← h.image_circleSet_upper, Manifold3.circleSet, Manifold3.circleSet, image_iUnion]
    simp only [range_comp]
  rw [IsAdmissible, IsAdmissible,
    ← Manifold3.isAdmissibleDiagram_image_iff e.toHomeomorph.isEmbedding (α := D.lower)
      (β := D.upper)]
  show Manifold3.IsAdmissibleDiagram _ _ _ _ ↔ _
  rw [show (e.toHomeomorph : D.Surface → D'.Surface) = e from rfl, h.image_outer,
    image_univ_of_surjective (f := ⇑e) e.toHomeomorph.surjective, Manifold3.IsAdmissibleDiagram,
    Manifold3.IsAdmissibleDiagram, hA, hB]

/-- The numbers of circles agree. -/
theorem size_eq (_h : IsSurfaceIso D D' e σ τ) : D'.size = D.size := by
  simpa using (Fintype.card_congr σ).symm

/-- An unordered tuple of points of the first surface, carried to the second. -/
def tupleMap (_h : IsSurfaceIso D D' e σ τ) (p : Fin D.size → D.Surface) : D'.SymProduct :=
  SymmetricProductSpace.mk fun k => e (p (σ.symm k))

/-- The unordered tuple carried along does not depend on the order. -/
theorem tupleMap_congr (h : IsSurfaceIso D D' e σ τ) {p q : Fin D.size → D.Surface}
    (hpq : SymmetricProductSpace.mk p = SymmetricProductSpace.mk q) :
    h.tupleMap p = h.tupleMap q := by
  obtain ⟨π, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 hpq
  refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨(σ.symm.trans π).trans σ, ?_⟩
  funext k
  simp [Function.comp_def]

/-- **The generators of the two diagrams correspond.** -/
theorem exists_generatorEquiv (h : IsSurfaceIso D D' e σ τ) :
    ∃ G : D.Generator ≃ D'.Generator, ∀ (x : D.Generator) (p : Fin D.size → D.Surface),
      SymmetricProductSpace.mk p = (x : D.SymProduct) → (G x : D'.SymProduct) = h.tupleMap p := by
  have key : ∀ {D D' : BalancedDiagram γ} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
      {σ τ : Fin D.size ≃ Fin D'.size} (h : IsSurfaceIso D D' e σ τ) (x : D.Generator),
      ∃ y : D'.Generator, ∀ p, SymmetricProductSpace.mk p = (x : D.SymProduct) →
        (y : D'.SymProduct) = h.tupleMap p := by
    intro D D' e σ τ h x
    obtain ⟨p, hp, hpx⟩ := x.2.1
    obtain ⟨q, hq, hqx⟩ := x.2.2
    refine ⟨⟨h.tupleMap p, ⟨fun k => e (p (σ.symm k)), fun k => ?_, rfl⟩, ?_⟩,
      fun p' hp' => h.tupleMap_congr (hpx.trans hp'.symm)⟩
    · have := h.image_lower (σ.symm k)
      rw [σ.apply_symm_apply] at this
      exact this.subset (mem_image_of_mem e (hp (σ.symm k)))
    · refine ⟨fun k => e (q (τ.symm k)), fun k => ?_, ?_⟩
      · have := h.image_upper (τ.symm k)
        rw [τ.apply_symm_apply] at this
        exact this.subset (mem_image_of_mem e (hq (τ.symm k)))
      · rw [h.tupleMap_congr (hpx.trans hqx.symm)]
        refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ.symm.trans τ, ?_⟩
        funext k
        simp [Function.comp_def]
  choose G hG using key h
  choose G' hG' using key h.symm
  refine ⟨⟨G, G', fun x => Subtype.ext ?_, fun y => Subtype.ext ?_⟩, hG⟩
  · obtain ⟨p, -, hpx⟩ := x.2.1
    rw [hG' (G x) _ (hG x p hpx).symm, ← hpx]
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.refl _, ?_⟩
    funext k
    simp
  · obtain ⟨p, -, hpy⟩ := y.2.1
    rw [hG (G' y) _ (hG' y p hpy).symm, ← hpy]
    refine (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨Equiv.refl _, ?_⟩
    funext k
    simp

end IsSurfaceIso

end Sutured.BalancedDiagram
