/-
Preservation of orientation at a point, in the tangent spaces and in local homology.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Export.LocalDegreePreserves
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.NormalSurfaces.Orientation.AffineClass
import Canon.Lemmas.NormalSurfaces.Surface.SimplexClassChange
import Canon.Manifold.Orientation

/-!
# Tangent orientations and local homology at a point

An orientation of the tangent spaces of a `C¹` manifold of dimension `n ≠ 0` without boundary gives
a generator of every group `H_n(M | x)`: the class of the small affine simplices of the preferred
chart at `x` whose frames of edge vectors are positive.  A map that is continuously differentiable
at `x` preserves orientation there in the sense of tangent spaces exactly when its differential is
bijective and it preserves the generators of local homology.

## Main results

* `SharedLemmasB.existsUnique_isHomologicalForm`: the generators of an orientation.
* `SharedLemmasB.preservesAt_iff_preservesOrientationAt`: the two kinds of preservation.
-/

open AlgebraicTopology Module Set Topology
open scoped Manifold Topology

noncomputable section

namespace SharedLemmasB

section Push

variable {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {D : Set F} {g : F → X} {hg : ContinuousOn g D} {n : ℕ}

/-- A map `f` which takes its value at `x` nowhere else carries the class of the simplices of the
chart `g` around `x` to the class of the simplices of the chart `f ∘ g`. -/
theorem hasSimplexClass_map (hinj : InjOn g D) (f : C(X, Y)) {x : X}
    (hne : MapsTo f ({x}ᶜ : Set X) ({f x}ᶜ : Set Y)) {ω : Orientation ℝ F (Fin n)}
    {κ : homologyAlong ℤ ({x} : Set X) n} (h : HasSimplexClass hg x ω κ) :
    HasSimplexClass (g := f ∘ g) (f.continuous.comp_continuousOn hg) (f x) ω
      ((Export.pointMap f x hne n).hom κ) := by
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, rfl⟩ := h
  refine ⟨a, ha, t₀, w, ht₀, congrArg f h₀, hw, hω, ?_⟩
  have hz := singularChainBoundary_single_affineSimplexOn_mem_compl (hg := hg) hinj a ha w hw 1
    (singleton_subset_iff.2 ⟨_, affine_mem_openSimplex a ht₀, h₀⟩)
  have e : singularChainPush n f (Finsupp.single (affineSimplexOn hg a ha) 1) =
      Finsupp.single (affineSimplexOn (g := f ∘ g) (f.continuous.comp_continuousOn hg) a ha) 1 :=
    singularChainPush_single_ofMap f _ 1
  rw [← e]
  exact (map_relChainClass f hne hz).symm

end Push

variable {M N : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E H'} [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
  [ChartedSpace H' N] [IsManifold I' 1 N] [BoundarylessManifold I' N]

/-- The generators `μ` of local homology are those of the orientation `o` of the tangent spaces: at
every point, `μ` is the class of the affine simplices of the preferred chart around this point whose
frames of edge vectors are positive for `o`. -/
def IsHomologicalForm (o : Manifold.Orientation I M)
    (μ : TopManifold.ROrientation ℤ (finrank ℝ E) M) : Prop :=
  ∀ x, HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := I) x) x (o.toFun x)
    (μ.toFun x).val

/-- An orientation of the tangent spaces has exactly one family of generators. -/
theorem existsUnique_isHomologicalForm (hn : finrank ℝ E ≠ 0) (o : Manifold.Orientation I M) :
    ∃! μ : TopManifold.ROrientation ℤ (finrank ℝ E) M, IsHomologicalForm o μ := by
  obtain ⟨μ, hgen, hμ, hcl⟩ := o.exists_isLocallyConsistent hn
  have hval : ∀ (ν : TopManifold.ROrientation ℤ (finrank ℝ E) M), IsHomologicalForm o ν →
      ν.toFun = fun x => ⟨μ x, hgen x⟩ := fun ν hν => funext fun x => by
    have h := (hν x).unique (hcl x) isOpen_interior (Manifold.injOn_extChartAt_symm_interior x)
    revert h
    cases ν.toFun x
    rintro rfl
    rfl
  refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩, hcl, fun ν hν => ?_⟩
  · obtain ⟨U, hU, hxU, z, hz⟩ := hμ x
    exact ⟨U, hU, hxU, z, fun y hy => by rw [hz y hy]; exact hgen y, hz⟩
  · have h := hval ν hν
    cases ν
    subst h
    rfl

omit [IsManifold I 1 M] in
/-- The generator at a point determines the orientation of the tangent space. -/
theorem orientation_eq_of_hasSimplexClass {x z : M} {ω ω' : Orientation ℝ E (Fin (finrank ℝ E))}
    (hn : finrank ℝ E ≠ 0) {κ : homologyAlong ℤ ({z} : Set M) (finrank ℝ E)}
    (hκ : Submodule.span ℤ {κ} = ⊤)
    (h : HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := I) x) z ω κ)
    (h' : HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := I) x) z ω' κ) :
    ω = ω' := by
  rcases ω.eq_or_eq_neg ω' (by simp) with e | rfl
  · exact e
  · have h₁ := h'.neg rfl hn isOpen_interior (Manifold.injOn_extChartAt_symm_interior x)
    exact absurd (h.unique h₁ isOpen_interior (Manifold.injOn_extChartAt_symm_interior x)).symm
      (Manifold.neg_ne_self_of_span_eq_top (I := I) BoundarylessManifold.isInteriorPoint hκ)

omit [T2Space M] [T2Space N] in
/-- Near a point where a map is continuously differentiable with a bijective differential, the map
is a change of coordinates between the preferred charts. -/
theorem exists_chartDomain {f : M → N} {x : M} (hf : ContMDiffAt I I' 1 f x)
    (hd : Function.Bijective (mfderiv I I' f x)) :
    ∃ D : Set E, IsOpen D ∧ extChartAt I x x ∈ D ∧ D ⊆ interior (extChartAt I x).target ∧
      ContinuousOn f ((extChartAt I x).symm '' D) ∧ InjOn f ((extChartAt I x).symm '' D) ∧
      ContinuousOn (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) D ∧
      (∀ q ∈ D, extChartAt I' (f x) (f ((extChartAt I x).symm q)) ∈
          interior (extChartAt I' (f x)).target ∧
        (extChartAt I' (f x)).symm (extChartAt I' (f x) (f ((extChartAt I x).symm q))) =
          f ((extChartAt I x).symm q)) ∧
      ∃ L : E ≃L[ℝ] E, (∀ v, L v = mfderiv I I' f x v) ∧
        HasFDerivAt (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (L : E →L[ℝ] E)
          (extChartAt I x x) := by
  set φ := extChartAt I x
  set ψ := extChartAt I' (f x)
  have hrange : range I ∈ 𝓝 (φ x) :=
    mem_interior_iff_mem_nhds.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  have hF : ContDiffAt ℝ 1 (ψ ∘ f ∘ φ.symm) (φ x) := (contMDiffAt_iff.1 hf).2.contDiffAt hrange
  have hmf : mfderiv I I' f x = fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ x) :=
    (hf.mdifferentiableAt one_ne_zero).mfderiv.trans (fderivWithin_of_mem_nhds hrange)
  have hbij : Function.Bijective (fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ x)) := hmf ▸ hd
  obtain ⟨L, hL⟩ : ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ (ψ ∘ f ∘ φ.symm) (φ x) :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1)
      (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  have hstrict : HasStrictFDerivAt (ψ ∘ f ∘ φ.symm) (L : E →L[ℝ] E) (φ x) :=
    hL ▸ hF.hasStrictFDerivAt one_ne_zero
  set T := hstrict.toOpenPartialHomeomorph (ψ ∘ f ∘ φ.symm)
  obtain ⟨U, hUf, hU, hxU⟩ := eventually_nhds_iff.1
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf)
  have hfU : ContinuousOn f U := fun y hy => (hUf y hy).continuousAt.continuousWithinAt
  have hO : IsOpen (U ∩ f ⁻¹' (ψ.symm '' interior ψ.target)) :=
    hfU.isOpen_inter_preimage hU
      (Manifold.isOpen_extChartAt_symm_image _ subset_rfl isOpen_interior)
  have hx : φ.symm (φ x) = x := extChartAt_to_inv x
  have hsub : φ.symm '' ((interior φ.target ∩ φ.symm ⁻¹' (U ∩ f ⁻¹' (ψ.symm '' interior ψ.target)))
      ∩ T.source) ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.1.2.1
  have hq' : ∀ q ∈ (interior φ.target ∩ φ.symm ⁻¹' (U ∩ f ⁻¹' (ψ.symm '' interior ψ.target)))
      ∩ T.source, ψ (f (φ.symm q)) ∈ interior ψ.target ∧ ψ.symm (ψ (f (φ.symm q))) =
        f (φ.symm q) := by
    rintro q ⟨⟨-, -, r, hr, hrq⟩, -⟩
    have h := ψ.right_inv (interior_subset hr)
    rw [← hrq, h]
    exact ⟨hr, rfl⟩
  refine ⟨(interior φ.target ∩ φ.symm ⁻¹' (U ∩ f ⁻¹' (ψ.symm '' interior ψ.target))) ∩ T.source,
    ((Manifold.continuousOn_extChartAt_symm_interior x).isOpen_inter_preimage isOpen_interior
      hO).inter T.open_source, ⟨⟨?_, ?_⟩, hstrict.mem_toOpenPartialHomeomorph_source⟩,
    fun q hq => hq.1.1, hfU.mono hsub, ?_, ?_, hq', L,
    fun v => by rw [hmf, ← hL]; rfl, hstrict.hasFDerivAt⟩
  · exact Manifold.extChartAt_mem_interior_target (mem_extChartAt_source x)
      BoundarylessManifold.isInteriorPoint
  · rw [mem_preimage, hx]
    exact ⟨hxU, ψ (f x), Manifold.extChartAt_mem_interior_target (mem_extChartAt_source (f x))
      BoundarylessManifold.isInteriorPoint, extChartAt_to_inv (f x)⟩
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨r, hr, rfl⟩ h
    exact congrArg φ.symm (T.injOn hq.2 hr.2 (congrArg ψ h))
  · exact T.continuousOn.mono fun q hq => hq.2

/-- The form of the change of the simplex class under a differentiable change of coordinates in
which the point over `p` has a name. -/
theorem hasSimplexClass_change {X : Type} [TopologicalSpace X] [T2Space X]
    {D D' : Set E} {g g' : E → X} (hn : finrank ℝ E ≠ 0) {hg : ContinuousOn g D}
    {hg' : ContinuousOn g' D'} (hD : IsOpen D) (hinj : InjOn g D) (hD' : IsOpen D')
    (hinj' : InjOn g' D') {F : E → E} (hF : ContinuousOn F D') (hmaps : MapsTo F D' D)
    (hcomp : ∀ q ∈ D', g' q = g (F q)) {p : E} (hp : p ∈ D') (L : E ≃L[ℝ] E)
    (hL : HasFDerivAt F (L : E →L[ℝ] E) p) {y : X} (hy : g' p = y)
    {ω : Orientation ℝ E (Fin (finrank ℝ E))} {κ : homologyAlong ℤ ({y} : Set X) (finrank ℝ E)}
    (h : HasSimplexClass hg' y ω κ) :
    HasSimplexClass hg y (Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv ω) κ := by
  subst hy
  exact NormalSurfaces.hasSimplexClass_comp_of_hasFDerivAt rfl hn hD hinj hD' hinj' hF hmaps hcomp
    hp L hL h

include I in
omit [T2Space M] [IsManifold I 1 M] in
/-- Every point of a manifold without boundary has a chart with values in Euclidean space. -/
theorem exists_euclideanChart (x : M) :
    ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ E))), x ∈ e.source := by
  obtain ⟨e, he⟩ := (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph I x).1
    BoundarylessManifold.isInteriorPoint
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph, ⟨he, mem_univ _⟩⟩

/-- **Preservation of orientation at a point.**  Let `M` and `N` be oriented manifolds of dimension
`n ≠ 0` without boundary.  A map that is continuously differentiable at `x` preserves the
orientations of the tangent spaces at `x` exactly when its differential there is bijective and it
preserves the generators of local homology which belong to the orientations. -/
theorem preservesAt_iff_preservesOrientationAt (hn : finrank ℝ E ≠ 0)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N}
    {μ : TopManifold.ROrientation ℤ (finrank ℝ E) M}
    {μ' : TopManifold.ROrientation ℤ (finrank ℝ E) N} (hμ : IsHomologicalForm o μ)
    (hμ' : IsHomologicalForm o' μ') {f : M → N} {x : M} (hf : ContMDiffAt I I' 1 f x) :
    o.PreservesAt o' f x ↔ Function.Bijective (mfderiv I I' f x) ∧
      Export.Manifold.PreservesOrientationAt μ μ' f x := by
  by_cases hd : Function.Bijective (mfderiv I I' f x)
  swap
  · refine ⟨fun ⟨A, hA, _⟩ => absurd ?_ hd, fun h => absurd h.1 hd⟩
    exact (funext hA : ⇑A = mfderiv I I' f x) ▸ A.bijective
  rw [and_iff_right hd]
  obtain ⟨D, hDo, hxD, hDφ, hfc, hfi, hFc, hFψ, L, hL, hLd⟩ := exists_chartDomain hf hd
  have hpres : o.PreservesAt o' f x ↔
      Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv (o.toFun x) = o'.toFun (f x) := by
    have hr : ∀ (h : finrank ℝ E = finrank ℝ E) (v : Orientation ℝ E (Fin (finrank ℝ E))),
        Orientation.reindex ℝ E (finCongr h) v = v := fun h v => by
      rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply]
    constructor
    · rintro ⟨A, hA, h⟩
      obtain rfl : A = L.toLinearEquiv := LinearEquiv.ext fun v => (hA v).trans (hL v).symm
      exact (hr _ _).symm.trans h
    · exact fun h => ⟨L.toLinearEquiv, hL, (hr _ _).trans h⟩
  have hU : IsOpen ((extChartAt I x).symm '' D) :=
    Manifold.isOpen_extChartAt_symm_image x hDφ hDo
  have hxs : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have hxU : x ∈ (extChartAt I x).symm '' D := ⟨_, hxD, hxs⟩
  have he : IsOpenEmbedding (((extChartAt I x).symm '' D).domRestrict f) :=
    Export.isOpenEmbedding_restrict_of_injOn (n := finrank ℝ E) (exists_euclideanChart (I := I))
      (exists_euclideanChart (I := I')) hU hfc hfi
  rw [Export.preservesOrientationAt_iff_matches hU he μ μ' hxU, hpres]
  -- the chart of the window
  obtain ⟨g, hg⟩ : ∃ g : E → ↥((extChartAt I x).symm '' D),
      ∀ q ∈ D, (g q : M) = (extChartAt I x).symm q := by
    classical
    exact ⟨fun q => if h : q ∈ D then ⟨_, mem_image_of_mem _ h⟩ else ⟨x, hxU⟩,
      fun q hq => congrArg Subtype.val (dif_pos hq)⟩
  have hgc : ContinuousOn g D := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact ((Manifold.continuousOn_extChartAt_symm_interior x).mono hDφ).congr hg
  have hgi : InjOn g D := fun q hq r hr h =>
    Manifold.injOn_extChartAt_symm_interior x (hDφ hq) (hDφ hr)
      ((hg q hq).symm.trans ((congrArg Subtype.val h).trans (hg r hr)))
  have hgx : g (extChartAt I x x) = ⟨x, hxU⟩ := Subtype.ext ((hg _ hxD).trans hxs)
  have hgo : ∀ V ⊆ D, IsOpen V → IsOpen (g '' V) := fun V hV hVo => by
    have h := (Manifold.isOpen_extChartAt_symm_image x (hV.trans hDφ) hVo).preimage
      (continuous_subtype_val (p := fun y => y ∈ (extChartAt I x).symm '' D))
    convert h using 1
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, (hg q (hV hq)).symm⟩
    · rintro ⟨q, hq, hqy⟩
      exact ⟨q, hq, Subtype.ext ((hg q (hV hq)).trans hqy)⟩
  obtain ⟨α, hα⟩ : ∃ α : homologyAlong ℤ
      ({(⟨x, hxU⟩ : ↥((extChartAt I x).symm '' D))} : Set _) (finrank ℝ E),
      HasSimplexClass hgc ⟨x, hxU⟩ (o.toFun x) α := by
    have h := exists_hasSimplexClass (hg := hgc) rfl hn hDo hgi hgo hxD (o.toFun x)
    rw [hgx] at h
    obtain ⟨α, -, hα⟩ := h
    exact ⟨α, hα⟩
  -- its image in `M` is the generator of `M`
  have hα₁ : (homologyAlong.map ℤ Subtype.val continuous_subtype_val Subtype.val_injective
      (⟨x, hxU⟩ : ↥((extChartAt I x).symm '' D)) (finrank ℝ E)).hom α = (μ.toFun x).val := by
    have h := hasSimplexClass_map hgi ⟨Subtype.val, continuous_subtype_val⟩
      (fun _ hp h => hp (Subtype.ext h)) hα
    have h' := NormalSurfaces.hasSimplexClass_comp
      (hg := Manifold.continuousOn_extChartAt_symm_interior (I := I) x) (LinearEquiv.refl ℝ E) 0
      (fun v hv => (add_zero v).symm ▸ hDφ hv)
      (fun v hv => (hg v hv).trans (congrArg _ (add_zero v).symm)) h
    rw [Orientation.map_refl] at h'
    exact HasSimplexClass.unique h' (hμ x) isOpen_interior
      (Manifold.injOn_extChartAt_symm_interior x)
  -- its image in `N` belongs to the image of the orientation
  have hα₂ : HasSimplexClass (Manifold.continuousOn_extChartAt_symm_interior (I := I') (f x)) (f x)
      (Orientation.map (Fin (finrank ℝ E)) L.toLinearEquiv (o.toFun x))
      ((homologyAlong.map ℤ _ he.continuous he.injective
        (⟨x, hxU⟩ : ↥((extChartAt I x).symm '' D)) (finrank ℝ E)).hom α) := by
    have h := hasSimplexClass_map hgi ⟨_, he.continuous⟩
      (fun _ hp h => hp (he.injective h)) hα
    exact hasSimplexClass_change hn isOpen_interior
      (Manifold.injOn_extChartAt_symm_interior (f x)) hDo (fun q hq r hr e => hgi hq hr
        (he.injective e)) hFc (fun q hq => (hFψ q hq).1)
      (fun q hq => (congrArg f (hg q hq)).trans (hFψ q hq).2.symm) hxD L hLd
      (congrArg _ hgx) h
  constructor
  · intro h
    refine ⟨α, hα₁, ?_⟩
    rw [h] at hα₂
    exact hα₂.unique (hμ' (f x)) isOpen_interior (Manifold.injOn_extChartAt_symm_interior (f x))
  · rintro ⟨β, hβ₁, hβ₂⟩
    obtain rfl : β = α := (homologyAlong.bijective_map ℤ _ hU.isOpenEmbedding_subtypeVal _ _).1
      (hβ₁.trans hα₁.symm)
    rw [show _ = (μ'.toFun (f x)).val from hβ₂] at hα₂
    exact orientation_eq_of_hasSimplexClass hn (μ'.toFun (f x)).span_eq_top hα₂ (hμ' (f x))

end SharedLemmasB
