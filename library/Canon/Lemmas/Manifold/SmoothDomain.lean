/-
Manifolds with boundary realised as smooth domains of a vector space.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth domains of a vector space

Many concrete manifolds with boundary are closed domains with smooth boundary in a vector space
`V`, for instance a closed disc with round holes in the plane.  For such manifolds, smoothness of
maps, local diffeomorphisms and orientations can be handled in the ambient space, where plain
calculus is available.

## Main definitions and results

* `Manifold.IsSmoothDomain I ι`: the map `ι : W → V` is injective and smooth, and smoothness of
  maps into `W` is detected after composing with `ι`.
* `Manifold.IsSmoothDomain.isLocalDiffeomorphAt`: a map into a smooth domain with a smooth local
  inverse is a local diffeomorphism as soon as its composite with `ι` is smooth.
* `Manifold.IsSmoothDomain.isLocalDiffeomorphAt_of_ambient`: a map between smooth domains that is
  covered by a diffeomorphism of `V` is a local diffeomorphism at every point near which it is
  open.
* `Manifold.Orientation.PreservesAt.of_comp_left`: cancellation of an orientation-preserving map
  on the left.
* `Manifold.Orientation.preservesAt_ofModel_of_det_pos`: a map of a vector space with positive
  Jacobian determinant preserves the constant orientations.
* `Manifold.IsSmoothDomain.preservesAt_of_ambient`: a map between oriented smooth domains that is
  covered by a map of `V` with positive Jacobian determinant preserves orientation.
* `Manifold.IsSmoothDomain.comp_homeomorph`, `Manifold.IsSmoothDomain.sumElim`: a smooth domain
  moved by a diffeomorphism of `V`, and the disjoint union of two smooth domains with disjoint
  closed images, are smooth domains.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Cancel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']

/-- Cancellation on the left: if `g` preserves orientation at `f x` and `g ∘ f` preserves
orientation at `x`, both `f` and `g` being differentiable at the relevant points, then `f`
preserves orientation at `x`. -/
theorem Orientation.PreservesAt.of_comp_left {o : Orientation I M} {o' : Orientation I' M'}
    {o'' : Orientation I'' M''} {f : M → M'} {g : M' → M''} {x : M}
    (hg : o'.PreservesAt o'' g (f x)) (hgf : o.PreservesAt o'' (g ∘ f) x)
    (hgd : MDifferentiableAt I' I'' g (f x)) (hfd : MDifferentiableAt I I' f x) :
    o.PreservesAt o' f x := by
  obtain ⟨B, hB, hBo⟩ := hg
  obtain ⟨C, hC, hCo⟩ := hgf
  refine ⟨C.trans B.symm, fun v => ?_, ?_⟩
  · change B.symm (C v) = _
    rw [hC, mfderiv_comp x hgd hfd]
    change B.symm (mfderiv I' I'' g (f x) (mfderiv I I' f x v)) = _
    rw [← hB, LinearEquiv.symm_apply_apply]
  · have h := Orientation.PreservesAt.reindex_map_trans (C.trans B.symm) B
      (C.trans B.symm).finrank_eq B.finrank_eq C.finrank_eq (o.toFun x)
    have hCB : (C.trans B.symm).trans B = C := by
      ext v
      simp
    rw [hCB] at h
    have h2 := h.symm.trans (hCo.trans hBo.symm)
    exact (_root_.Orientation.map _ B).injective
      ((_root_.Orientation.reindex ℝ _ (finCongr B.finrank_eq)).injective h2)

end Cancel

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A map of a finite-dimensional real vector space with positive Jacobian determinant at `z`
preserves, at `z`, every constant orientation of the space. -/
theorem Orientation.preservesAt_ofModel_of_det_pos
    (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V))) {F : V → V} {z : V}
    (hdet : 0 < (fderiv ℝ F z).det) :
    (Orientation.ofModel 𝓘(ℝ, V) oV).PreservesAt (Orientation.ofModel 𝓘(ℝ, V) oV) F z := by
  let A : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero (fderiv ℝ F z : V →ₗ[ℝ] V) hdet.ne'
  have hA : (A : V →ₗ[ℝ] V) = (fderiv ℝ F z : V →ₗ[ℝ] V) := LinearEquiv.coe_ofIsUnitDet _
  refine ⟨A, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv]
    exact congrArg (fun L : V →ₗ[ℝ] V => L v) hA
  · have h1 : _root_.Orientation.map (Fin (finrank ℝ V)) A oV = oV :=
      (_root_.Orientation.map_eq_iff_det_pos oV A (by simp)).mpr (by rw [hA]; exact hdet)
    exact (Orientation.reindex_finCongr_self _ _).trans h1

end VectorSpace

section Domain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `ι : W → V` realises the manifold `W` (boundary allowed) as a smooth domain of the
normed space `V`: it is injective and smooth, and a map into `W` from any manifold is smooth at
a point as soon as its composite with `ι` is. -/
structure IsSmoothDomain (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] (ι : W → V) : Prop where
  /-- The map is injective. -/
  injective : Function.Injective ι
  /-- The map is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, V) ∞ ι
  /-- Smoothness of maps into the domain is detected in the ambient space. -/
  lift : ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
    [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {X : Type} [TopologicalSpace X]
    [ChartedSpace H' X] (f : X → W) (x : X),
    ContMDiffAt J 𝓘(ℝ, V) ∞ (ι ∘ f) x → ContMDiffAt J I ∞ f x

end Domain

namespace IsSmoothDomain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace H' Z]

/-- A map into a smooth domain is smooth as soon as its composite with the inclusion is. -/
theorem contMDiff_of_comp {ι : X → V} (hX : IsSmoothDomain I ι) {f : Z → X}
    (hf : ContMDiff J 𝓘(ℝ, V) ∞ (ι ∘ f)) : ContMDiff J I ∞ f :=
  fun z => hX.lift J f z (hf z)

/-- A map into a smooth domain is smooth on an open set as soon as its composite with the
inclusion is. -/
theorem contMDiffOn_of_comp {ι : X → V} (hX : IsSmoothDomain I ι) {f : Z → X} {S : Set Z}
    (hS : IsOpen S) (hf : ContMDiffOn J 𝓘(ℝ, V) ∞ (ι ∘ f) S) : ContMDiffOn J I ∞ f S :=
  fun z hz => (hX.lift J f z ((hf z hz).contMDiffAt (hS.mem_nhds hz))).contMDiffWithinAt

/-- A map `β` from a manifold to a smooth domain is a local diffeomorphism at `z` when it has an
inverse `γ` between open sets `S ∋ z` and `U`, the composite of `β` with the inclusion is smooth
on `S`, and `γ` is smooth on `U`. -/
theorem isLocalDiffeomorphAt {ι : X → V} (hX : IsSmoothDomain I ι) {β : Z → X} {γ : X → Z}
    {S : Set Z} {U : Set X} (hS : IsOpen S) (hU : IsOpen U) (hβ : MapsTo β S U)
    (hγ : MapsTo γ U S) (hl : LeftInvOn γ β S) (hr : RightInvOn γ β U)
    (hβs : ContMDiffOn J 𝓘(ℝ, V) ∞ (ι ∘ β) S) (hγs : ContMDiffOn I J ∞ γ U) {z : Z}
    (hz : z ∈ S) : IsLocalDiffeomorphAt J I ∞ β z :=
  ⟨{ toFun := β
     invFun := γ
     source := S
     target := U
     map_source' := fun _ h => hβ h
     map_target' := fun _ h => hγ h
     left_inv' := fun _ h => hl h
     right_inv' := fun _ h => hr h
     open_source := hS
     open_target := hU
     contMDiffOn_toFun := hX.contMDiffOn_of_comp hS hβs
     contMDiffOn_invFun := hγs }, hz, fun _ _ => rfl⟩

omit [TopologicalSpace X] [ChartedSpace H X] in
/-- A map between smooth domains that is covered by a map of the ambient space is injective when
the covering map is. -/
theorem injective_of_ambient {ιA : A → V} {ιX : X → V} (hA : IsSmoothDomain I ιA) {F : V → V}
    (hF : Injective F) {j : A → X} (hj : ∀ a, ιX (j a) = F (ιA a)) : Injective j :=
  fun a b h => hA.injective (hF (by rw [← hj, ← hj, h]))

/-- A map between smooth domains that is covered by a smooth map of the ambient space is
smooth. -/
theorem contMDiff_of_ambient {ιA : A → V} {ιX : X → V} (hA : IsSmoothDomain I ιA)
    (hX : IsSmoothDomain I ιX) {F : V → V} (hF : ContDiff ℝ ∞ F) {j : A → X}
    (hj : ∀ a, ιX (j a) = F (ιA a)) : ContMDiff I I ∞ j := by
  refine hX.contMDiff_of_comp ?_
  have h : ιX ∘ j = F ∘ ιA := funext hj
  rw [h]
  exact (contMDiff_iff_contDiff.mpr hF).comp hA.contMDiff

/-- A map `j` between smooth domains that is covered by a diffeomorphism `F` of the ambient
space is a local diffeomorphism at every point `a` such that the image of `j` is a neighbourhood
of `j a`. -/
theorem isLocalDiffeomorphAt_of_ambient {ιA : A → V} {ιX : X → V} (hA : IsSmoothDomain I ιA)
    (hX : IsSmoothDomain I ιX) {F : V ≃ₜ V} (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F.symm)
    {j : A → X} (hj : ∀ a, ιX (j a) = F (ιA a)) {a : A} (h : range j ∈ 𝓝 (j a)) :
    IsLocalDiffeomorphAt I I ∞ j a := by
  have hinj : Injective j := hA.injective_of_ambient F.injective hj
  have hne : Nonempty A := ⟨a⟩
  have hsub : interior (range j) ⊆ range j := interior_subset
  have hg : ∀ y ∈ interior (range j), ιA (invFun j y) = F.symm (ιX y) := by
    intro y hy
    obtain ⟨b, rfl⟩ := hsub hy
    rw [leftInverse_invFun hinj b, hj, F.symm_apply_apply]
  have hjs : ContMDiff I I ∞ j := hA.contMDiff_of_ambient hX hF hj
  refine hX.isLocalDiffeomorphAt (γ := invFun j) (S := j ⁻¹' interior (range j))
    (U := interior (range j)) (isOpen_interior.preimage hjs.continuous) isOpen_interior
    (fun _ hx => hx) (fun y hy => ?_) (fun x _ => leftInverse_invFun hinj x)
    (fun y hy => invFun_eq (hsub hy)) ?_ ?_ (mem_interior_iff_mem_nhds.mpr h)
  · change j (invFun j y) ∈ interior (range j)
    rw [invFun_eq (hsub hy)]
    exact hy
  · exact (hX.contMDiff.comp hjs).contMDiffOn
  · refine hA.contMDiffOn_of_comp isOpen_interior ?_
    have h1 : ContMDiffOn I 𝓘(ℝ, V) ∞ (F.symm ∘ ιX) (interior (range j)) :=
      ((contMDiff_iff_contDiff.mpr hF').comp hX.contMDiff).contMDiffOn
    exact h1.congr fun y hy => hg y hy

/-- A smooth domain followed by a diffeomorphism of the ambient space is a smooth domain. -/
theorem comp_homeomorph {ι : A → V} (hA : IsSmoothDomain I ι) (F : V ≃ₜ V)
    (hF : ContDiff ℝ ∞ F) (hF' : ContDiff ℝ ∞ F.symm) : IsSmoothDomain I (F ∘ ι) where
  injective := F.injective.comp hA.injective
  contMDiff := (contMDiff_iff_contDiff.mpr hF).comp hA.contMDiff
  lift := by
    intro E' _ _ H' _ J X _ _ f x hf
    refine hA.lift J f x ?_
    have h : ι ∘ f = F.symm ∘ ((F ∘ ι) ∘ f) := by
      funext z
      simp
    rw [h]
    exact (contMDiff_iff_contDiff.mpr hF').contMDiffAt.comp x hf

/-- A smooth domain read through a diffeomorphism of its manifold is a smooth domain. -/
theorem comp_diffeomorph {ι : A → V} (hA : IsSmoothDomain I ι) (e : Z ≃ₘ^∞⟮J, I⟯ A) :
    IsSmoothDomain J (ι ∘ e) where
  injective := hA.injective.comp e.injective
  contMDiff := hA.contMDiff.comp e.contMDiff
  lift := by
    intro E'' _ _ H'' _ K Y _ _ f x hf
    have h1 : ContMDiffAt K I ∞ (e ∘ f) x := hA.lift K (e ∘ f) x hf
    have h2 : f = e.symm ∘ (e ∘ f) := by
      funext y
      simp
    rw [h2]
    exact e.symm.contMDiff.contMDiffAt.comp x h1

/-- Two smooth domains with disjoint closed images make up a smooth domain, the disjoint
union. -/
theorem sumElim [Nonempty H] {ι : A → V} {ι' : X → V} (hA : IsSmoothDomain I ι)
    (hX : IsSmoothDomain I ι') (hd : Disjoint (range ι) (range ι')) (hc : IsClosed (range ι))
    (hc' : IsClosed (range ι')) : IsSmoothDomain I (Sum.elim ι ι') where
  injective := Sum.elim_injective.2 ⟨hA.injective, hX.injective, fun a b hab =>
    Set.disjoint_left.1 hd (mem_range_self a) (hab ▸ mem_range_self b)⟩
  contMDiff := ContMDiff.sumElim hA.contMDiff hX.contMDiff
  lift := by
    intro E' _ _ H' _ J Y _ _ f x hf
    have hcont : ContinuousAt (Sum.elim ι ι' ∘ f) x := hf.continuousAt
    rcases hfx : f x with a | b
    · have hO : (range ι')ᶜ ∈ 𝓝 ((Sum.elim ι ι' ∘ f) x) := by
        refine hc'.isOpen_compl.mem_nhds ?_
        change Sum.elim ι ι' (f x) ∉ range ι'
        rw [hfx]
        exact fun h => Set.disjoint_left.1 hd (mem_range_self a) h
      have hev : ∀ᶠ z in 𝓝 x, ∃ a', f z = Sum.inl a' := by
        filter_upwards [hcont hO] with z hz
        rcases hfz : f z with a' | b'
        · exact ⟨a', rfl⟩
        · exfalso
          apply hz
          change Sum.elim ι ι' (f z) ∈ range ι'
          rw [hfz]
          exact mem_range_self b'
      classical
      let g : Y → A := fun z => if h : ∃ a', f z = Sum.inl a' then h.choose else a
      have hg : ∀ᶠ z in 𝓝 x, f z = Sum.inl (g z) := by
        filter_upwards [hev] with z hz
        simp only [g, dif_pos hz]
        exact hz.choose_spec
      have hgs : ContMDiffAt J I ∞ g x := by
        refine hA.lift J g x (hf.congr_of_eventuallyEq ?_)
        filter_upwards [hg] with z hz
        change ι (g z) = Sum.elim ι ι' (f z)
        rw [hz]
        rfl
      have h1 : ContMDiffAt J I ∞ (Sum.inl ∘ g : Y → A ⊕ X) x :=
        (ContMDiff.inl (I := I) (M := A) (M' := X) (n := ∞)).contMDiffAt.comp x hgs
      exact h1.congr_of_eventuallyEq hg
    · have hO : (range ι)ᶜ ∈ 𝓝 ((Sum.elim ι ι' ∘ f) x) := by
        refine hc.isOpen_compl.mem_nhds ?_
        change Sum.elim ι ι' (f x) ∉ range ι
        rw [hfx]
        exact fun h => Set.disjoint_left.1 hd h (mem_range_self b)
      have hev : ∀ᶠ z in 𝓝 x, ∃ b', f z = Sum.inr b' := by
        filter_upwards [hcont hO] with z hz
        rcases hfz : f z with a' | b'
        · exfalso
          apply hz
          change Sum.elim ι ι' (f z) ∈ range ι
          rw [hfz]
          exact mem_range_self a'
        · exact ⟨b', rfl⟩
      classical
      let g : Y → X := fun z => if h : ∃ b', f z = Sum.inr b' then h.choose else b
      have hg : ∀ᶠ z in 𝓝 x, f z = Sum.inr (g z) := by
        filter_upwards [hev] with z hz
        simp only [g, dif_pos hz]
        exact hz.choose_spec
      have hgs : ContMDiffAt J I ∞ g x := by
        refine hX.lift J g x (hf.congr_of_eventuallyEq ?_)
        filter_upwards [hg] with z hz
        change ι' (g z) = Sum.elim ι ι' (f z)
        rw [hz]
        rfl
      have h1 : ContMDiffAt J I ∞ (Sum.inr ∘ g : Y → A ⊕ X) x :=
        (ContMDiff.inr (I := I) (M := A) (M' := X) (n := ∞)).contMDiffAt.comp x hgs
      exact h1.congr_of_eventuallyEq hg

end IsSmoothDomain

section Preserves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

/-- A map `j` between oriented manifolds whose inclusions `ιA`, `ιX` into an oriented vector
space preserve orientation, and which is covered by a map `F` of the vector space with positive
Jacobian determinant, preserves orientation at every point where the maps are differentiable. -/
theorem IsSmoothDomain.preservesAt_of_ambient (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    {oA : Orientation I A} {oX : Orientation I X} {ιA : A → V} {ιX : X → V}
    {F : V → V} {j : A → X} (hj : ∀ a, ιX (j a) = F (ιA a)) {a : A}
    (hoA : oA.PreservesAt (Orientation.ofModel 𝓘(ℝ, V) oV) ιA a)
    (hoX : oX.PreservesAt (Orientation.ofModel 𝓘(ℝ, V) oV) ιX (j a))
    (hdet : 0 < (fderiv ℝ F (ιA a)).det) (hFd : DifferentiableAt ℝ F (ιA a))
    (hιA : MDifferentiableAt I 𝓘(ℝ, V) ιA a) (hιX : MDifferentiableAt I 𝓘(ℝ, V) ιX (j a))
    (hjd : MDifferentiableAt I I j a) : oA.PreservesAt oX j a := by
  have h1 : oA.PreservesAt (Orientation.ofModel 𝓘(ℝ, V) oV) (ιX ∘ j) a := by
    have h : ιX ∘ j = F ∘ ιA := funext hj
    rw [h]
    exact Orientation.PreservesAt.comp (Orientation.preservesAt_ofModel_of_det_pos oV hdet) hoA
      hFd.mdifferentiableAt hιA
  exact Orientation.PreservesAt.of_comp_left hoX h1 hιX hjd

/-- An orientation-preserving map into an oriented vector space, followed by a map of the vector
space with positive Jacobian determinant, preserves orientation. -/
theorem Orientation.PreservesAt.ofModel_comp (oV : _root_.Orientation ℝ V (Fin (finrank ℝ V)))
    {oA : Orientation I A} {ιA : A → V} {F : V → V} {a : A}
    (hoA : oA.PreservesAt (Orientation.ofModel 𝓘(ℝ, V) oV) ιA a)
    (hdet : 0 < (fderiv ℝ F (ιA a)).det) (hFd : DifferentiableAt ℝ F (ιA a))
    (hιA : MDifferentiableAt I 𝓘(ℝ, V) ιA a) :
    oA.PreservesAt (Orientation.ofModel 𝓘(ℝ, V) oV) (F ∘ ιA) a :=
  Orientation.PreservesAt.comp (Orientation.preservesAt_ofModel_of_det_pos oV hdet) hoA
    hFd.mdifferentiableAt hιA

end Preserves

end Manifold
