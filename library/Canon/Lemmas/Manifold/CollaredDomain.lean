/-
Subsets of the plane which are the union of their interior and of a collar, as surfaces with
boundary.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Manifold.ModelChangeEuclidean
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Collared domains of the plane

Let `S` be a subset of the complex plane, `X` a smooth surface with boundary (modelled on the
half-plane) and `c : X → S` an injective local homeomorphism, the *collar*, such that every point
of `S` is an interior point of `S` or a point of the collar.  If `c` is smooth as a map into the
plane and has, at every point, a local inverse defined on the plane which is smooth on `S`, then
`S` is a smooth surface with boundary:

* `Manifold.CollaredDomain.chartedSpace`, `Manifold.CollaredDomain.isManifold`: the charts and the
  smooth structure, pushed forward along the map `Manifold.CollaredDomain.pieceMap` from the
  disjoint union of the interior of `S` and of `X`;
* `Manifold.CollaredDomain.isLocalDiffeomorph_collar`: the collar is a local diffeomorphism;
* `Manifold.CollaredDomain.contMDiff_subtypeVal`: the inclusion of `S` into the plane is smooth;
* `Manifold.CollaredDomain.contMDiffAt_of_coe`: a map into `S` is smooth as soon as it is smooth
  as a map into the plane;
* `Manifold.CollaredDomain.boundary_eq`: the boundary of `S` is the image of the boundary of `X`;
* `Manifold.CollaredDomain.bijective_mfderiv_subtypeVal`: the differential of the inclusion of
  `S` into the plane is bijective, when that of the collar is.

The interior of `S` enters as an open subset of the Euclidean plane, charted over the half-plane
by `Manifold.OverHalfSpace`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- If `g ∘ f` has bijective differential at `x` and `f` is a local diffeomorphism at `x`, then
`g` has bijective differential at `f x`. -/
theorem bijective_mfderiv_of_comp_isLocalDiffeomorphAt {f : M → M'} {g : M' → M''} {x : M}
    {n : WithTop ℕ∞} (hf : IsLocalDiffeomorphAt I I' n f x) (hn : n ≠ 0)
    (hg : MDifferentiableAt I' I'' g (f x))
    (h : Bijective (mfderiv I I'' (g ∘ f) x)) : Bijective (mfderiv I' I'' g (f x)) := by
  have h1 : mfderiv I I'' (g ∘ f) x = (mfderiv I' I'' g (f x)).comp (mfderiv I I' f x) :=
    mfderiv_comp x hg (hf.mdifferentiableAt hn)
  have h2 : (mfderiv I I'' (g ∘ f) x : TangentSpace I x → TangentSpace I'' (g (f x))) =
      (mfderiv I' I'' g (f x)) ∘ (hf.mfderivToContinuousLinearEquiv hn) := by
    rw [h1]
    rfl
  rw [h2] at h
  exact (Function.Bijective.of_comp_iff _ (hf.mfderivToContinuousLinearEquiv hn).bijective).1 h

/-- A map which has, near `x`, a two-sided inverse that is differentiable at `f x` has bijective
differential at `x`. -/
theorem bijective_mfderiv_of_inverse {f : M → M'} {g : M' → M} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I g (f x))
    (hgf : ∀ᶠ y in 𝓝 x, g (f y) = y) (hfg : ∀ᶠ z in 𝓝 (f x), f (g z) = z) :
    Bijective (mfderiv I I' f x) := by
  have hx : g (f x) = x := hgf.self_of_nhds
  have h1 : (mfderiv I' I g (f x)).comp (mfderiv I I' f x) = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp x hg hf]
    have : (g ∘ f) =ᶠ[𝓝 x] id := hgf
    rw [this.mfderiv_eq, mfderiv_id]
    rfl
  have hf' : MDifferentiableAt I I' f (g (f x)) := by rw [hx]; exact hf
  have h2 : (mfderiv I I' f (g (f x))).comp (mfderiv I' I g (f x)) =
      ContinuousLinearMap.id ℝ E' := by
    rw [← mfderiv_comp (f x) hf' hg]
    have : (f ∘ g) =ᶠ[𝓝 (f x)] id := hfg
    rw [this.mfderiv_eq, mfderiv_id]
    rfl
  have h3 : ∀ v : E, mfderiv I' I g (f x) (mfderiv I I' f x v) = v := fun v =>
    congrArg (fun L : E →L[ℝ] E => L v) h1
  have h4 : ∀ w : E', mfderiv I I' f x (mfderiv I' I g (f x) w) = w := by
    intro w
    have h5 : mfderiv I I' f (g (f x)) (mfderiv I' I g (f x) w) = w :=
      congrArg (fun L : E' →L[ℝ] E' => L w) h2
    have key : ∀ (y : M) (_ : y = x) (u : E), mfderiv I I' f y u = mfderiv I I' f x u := by
      rintro y rfl u
      rfl
    exact (key (g (f x)) hx _).symm.trans h5
  exact ⟨Function.LeftInverse.injective h3, Function.RightInverse.surjective h4⟩

end Manifold

namespace Manifold.CollaredDomain

/-- The complex plane as the Euclidean plane: `z ↦ (re z, im z)`. -/
def plane : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

variable (S : Set ℂ)

/-- The interior of `S`, as an open subset of the Euclidean plane. -/
def interiorOpens : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨plane.symm ⁻¹' interior S, isOpen_interior.preimage plane.symm.continuous⟩

/-- The interior of `S`, as a surface charted over the half-plane. -/
abbrev InteriorPiece : Type :=
  OverHalfSpace 2 (interiorOpens S)

/-- The inclusion of the interior of `S` into `S`. -/
def interiorMap (v : InteriorPiece S) : S :=
  ⟨plane.symm ((OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm v).1,
    interior_subset ((OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm v).2⟩

variable {S}

theorem coe_interiorMap (v : InteriorPiece S) :
    (interiorMap S v : ℂ) =
      plane.symm ((OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm v).1 :=
  rfl

theorem coe_interiorMap_mem (v : InteriorPiece S) : (interiorMap S v : ℂ) ∈ interior S :=
  ((OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm v).2

theorem interiorMap_apply (u : interiorOpens S) :
    (interiorMap S (OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞ u) : ℂ) = plane.symm u.1 := by
  rw [coe_interiorMap, Diffeomorph.symm_apply_apply]

/-- The inclusion of the interior of `S` is smooth as a map into the plane. -/
theorem contMDiff_coe_interiorMap :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun v : InteriorPiece S => (interiorMap S v : ℂ) := by
  have h1 : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm :=
    (OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm.contMDiff
  have h2 : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : interiorOpens S → EuclideanSpace ℝ (Fin 2)) :=
    contMDiff_subtype_val
  have h3 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (plane.symm : EuclideanSpace ℝ (Fin 2) → ℂ) :=
    plane.symm.contDiff.contMDiff
  exact h3.comp (h2.comp h1)

theorem injective_interiorMap : Injective (interiorMap S) := by
  intro v w h
  have h1 : (interiorMap S v : ℂ) = interiorMap S w := congrArg Subtype.val h
  rw [coe_interiorMap, coe_interiorMap] at h1
  have h2 := Subtype.ext (plane.symm.injective h1)
  exact (OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm.injective h2

/-- The inclusion of the interior of `S` into `S` is an open embedding. -/
theorem isOpenEmbedding_interiorMap : IsOpenEmbedding (interiorMap S) := by
  have h1 : IsOpenEmbedding fun v : InteriorPiece S => (interiorMap S v : ℂ) :=
    plane.symm.toHomeomorph.isOpenEmbedding.comp
      ((interiorOpens S).isOpen.isOpenEmbedding_subtypeVal.comp
        (OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).symm.toHomeomorph.isOpenEmbedding)
  have hcont : Continuous (interiorMap S) := h1.continuous.subtype_mk _
  refine (isOpenEmbedding_iff _).2
    ⟨IsEmbedding.of_comp hcont continuous_subtype_val h1.isEmbedding, ?_⟩
  have hr : range (interiorMap S) =
      Subtype.val ⁻¹' range fun v : InteriorPiece S => (interiorMap S v : ℂ) := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, rfl⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, Subtype.ext hv⟩
  rw [hr]
  exact h1.isOpen_range.preimage continuous_subtype_val

/-- Every point of `S` in the interior of `S` is in the image of the interior piece. -/
theorem exists_interiorMap_eq {z : S} (hz : (z : ℂ) ∈ interior S) :
    ∃ v : InteriorPiece S, interiorMap S v = z := by
  have hu : plane (z : ℂ) ∈ interiorOpens S := by
    change plane.symm (plane (z : ℂ)) ∈ interior S
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞ ⟨plane (z : ℂ), hu⟩, Subtype.ext ?_⟩
  rw [interiorMap_apply, ContinuousLinearEquiv.symm_apply_apply]

variable {X : Type}

/-- The map from the disjoint union of the interior of `S` and of the collar onto `S`. -/
def pieceMap (c : X → S) : InteriorPiece S ⊕ X → S :=
  Sum.elim (interiorMap S) c

variable {c : X → S}

theorem surjective_pieceMap (hcover : ∀ z : S, (z : ℂ) ∈ interior S ∨ z ∈ range c) :
    Surjective (pieceMap c) := by
  intro z
  rcases hcover z with hz | ⟨x, rfl⟩
  · obtain ⟨v, rfl⟩ := exists_interiorMap_eq hz
    exact ⟨Sum.inl v, rfl⟩
  · exact ⟨Sum.inr x, rfl⟩

variable [TopologicalSpace X]

theorem isLocalHomeomorph_pieceMap (hc : IsLocalHomeomorph c) :
    IsLocalHomeomorph (pieceMap c) :=
  isLocalHomeomorph_sumElim isOpenEmbedding_interiorMap.isLocalHomeomorph hc

section Lift

variable {EZ HZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {J : ModelWithCorners ℝ EZ HZ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- A map into `S` which is smooth at a point as a map into the plane, and sends this point into
the interior of `S`, lifts near the point to a smooth map into the interior piece. -/
theorem exists_lift_interiorMap {f : Z → S} {z₀ : Z}
    (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun z => (f z : ℂ)) z₀) (h₀ : (f z₀ : ℂ) ∈ interior S) :
    ∃ g : Z → InteriorPiece S, ContMDiffAt J (𝓡∂ 2) ∞ g z₀ ∧
      ∀ᶠ z in 𝓝 z₀, interiorMap S (g z) = f z := by
  classical
  have hev : ∀ᶠ z in 𝓝 z₀, (f z : ℂ) ∈ interior S :=
    hf.continuousAt.eventually (isOpen_interior.mem_nhds h₀)
  have hmem : ∀ z : Z, (f z : ℂ) ∈ interior S → plane (f z : ℂ) ∈ interiorOpens S := by
    intro z hz
    change plane.symm (plane (f z : ℂ)) ∈ interior S
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  let g : Z → interiorOpens S := fun z =>
    if h : (f z : ℂ) ∈ interior S then ⟨plane (f z : ℂ), hmem z h⟩
    else ⟨plane (f z₀ : ℂ), hmem z₀ h₀⟩
  have hg : ∀ z : Z, (f z : ℂ) ∈ interior S →
      (g z : EuclideanSpace ℝ (Fin 2)) = plane (f z : ℂ) := by
    intro z hz
    simp only [g, dif_pos hz]
  refine ⟨fun z => OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞ (g z), ?_, ?_⟩
  · have h1 : ContMDiffAt J (𝓡 2) ∞ (fun z : Z => plane (f z : ℂ)) z₀ :=
      (plane.contDiff.contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ plane).contMDiffAt.comp z₀ hf
    have h2 : ContMDiffAt J (𝓡 2) ∞ g z₀ := by
      rw [← ContMDiffAt.subtypeVal_comp_iff]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hev] with z hz
      exact hg z hz
    exact (OverHalfSpace.diffeomorph 2 (interiorOpens S) ∞).contMDiff.contMDiffAt.comp z₀ h2
  · filter_upwards [hev] with z hz
    apply Subtype.ext
    rw [interiorMap_apply, hg z hz, ContinuousLinearEquiv.symm_apply_apply]

end Lift

variable [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The identifications made by the piece map are smooth, when the collar is smooth as a map
into the plane and has smooth local inverses over the interior of `S`. -/
theorem hasContMDiffTransitions_pieceMap (hinj : Injective c)
    (hsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun x => (c x : ℂ))
    (hinv : ∀ x : X, (c x : ℂ) ∈ interior S → ∃ φ : ℂ → X,
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ (c x) ∧ φ (c x) = x ∧
        ∀ᶠ z in 𝓝 (c x : ℂ), (c (φ z) : ℂ) = z) :
    HasContMDiffTransitions (𝓡∂ 2) ∞ (pieceMap c) := by
  refine hasContMDiffTransitions_sumElim
    (hasContMDiffTransitions_of_injective injective_interiorMap)
    (hasContMDiffTransitions_of_injective hinj) ?_ ?_
  · intro a b hab
    have hab' : (interiorMap S a : ℂ) = c b := congrArg Subtype.val hab
    have hb : (c b : ℂ) ∈ interior S := hab' ▸ coe_interiorMap_mem a
    obtain ⟨φ, hφ, hφb, hφc⟩ := hinv b hb
    refine ⟨fun v => φ (interiorMap S v), ?_, ?_, ?_⟩
    · have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
          (fun v : InteriorPiece S => (interiorMap S v : ℂ)) a := contMDiff_coe_interiorMap a
      have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ (interiorMap S a : ℂ) := hab' ▸ hφ
      exact h2.comp a h1
    · change φ (interiorMap S a : ℂ) = b
      rw [hab']
      exact hφb
    · have hcont : ContinuousAt (fun v : InteriorPiece S => (interiorMap S v : ℂ)) a :=
        (contMDiff_coe_interiorMap a).continuousAt
      have h3 : ∀ᶠ z in 𝓝 (interiorMap S a : ℂ), (c (φ z) : ℂ) = z := hab' ▸ hφc
      filter_upwards [hcont.eventually h3] with v hv
      exact Subtype.ext hv
  · intro b a hba
    have hba' : (c b : ℂ) = interiorMap S a := congrArg Subtype.val hba
    have hb : (c b : ℂ) ∈ interior S := hba' ▸ coe_interiorMap_mem a
    obtain ⟨g, hg, hgc⟩ := exists_lift_interiorMap (hsm b) hb
    exact ⟨g, hg, injective_interiorMap (hgc.self_of_nhds.trans hba), hgc⟩

/-- The charts of a collared domain `S` of the plane: those of the interior of `S` and those of
the collar, pushed forward along `pieceMap c`. -/
@[reducible]
def chartedSpace (hc : IsLocalHomeomorph c)
    (hcover : ∀ z : S, (z : ℂ) ∈ interior S ∨ z ∈ range c) :
    ChartedSpace (EuclideanHalfSpace 2) S :=
  (isLocalHomeomorph_pieceMap hc).chartedSpace (surjective_pieceMap hcover)

variable [IsManifold (𝓡∂ 2) ∞ X] (hc : IsLocalHomeomorph c)
  (hcover : ∀ z : S, (z : ℂ) ∈ interior S ∨ z ∈ range c) (hinj : Injective c)
  (hsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun x => (c x : ℂ))
  (hinv : ∀ x : X, ∃ φ : ℂ → X,
    ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ S (c x) ∧ φ (c x) = x ∧
      ∀ᶠ z in 𝓝[S] (c x : ℂ), (c (φ z) : ℂ) = z)

omit [IsManifold (𝓡∂ 2) ∞ X] in
include hinv in
/-- Over the interior of `S`, the local inverses of the collar are smooth on a neighbourhood. -/
theorem exists_contMDiffAt_inverse (x : X) (hx : (c x : ℂ) ∈ interior S) :
    ∃ φ : ℂ → X, ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ (c x) ∧ φ (c x) = x ∧
      ∀ᶠ z in 𝓝 (c x : ℂ), (c (φ z) : ℂ) = z := by
  obtain ⟨φ, hφ, hφx, hφc⟩ := hinv x
  have hS : S ∈ 𝓝 (c x : ℂ) := mem_interior_iff_mem_nhds.1 hx
  refine ⟨φ, hφ.contMDiffAt hS, hφx, ?_⟩
  rwa [nhdsWithin_eq_nhds.2 hS] at hφc

include hinj hsm hinv

/-- A collared domain of the plane is a smooth surface with boundary. -/
theorem isManifold :
    letI := chartedSpace hc hcover
    IsManifold (𝓡∂ 2) ∞ S :=
  isManifold_chartedSpace _ _ (hasContMDiffTransitions_pieceMap hinj hsm
    (exists_contMDiffAt_inverse hinv))

/-- The map from the disjoint union of the interior and of the collar onto a collared domain
is a local diffeomorphism. -/
theorem isLocalDiffeomorph_pieceMap :
    letI := chartedSpace hc hcover
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (pieceMap c) :=
  isLocalDiffeomorph_chartedSpace _ _ (hasContMDiffTransitions_pieceMap hinj hsm
    (exists_contMDiffAt_inverse hinv))

/-- The collar of a collared domain is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    letI := chartedSpace hc hcover
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ c := by
  let _ := chartedSpace hc hcover
  intro x
  have h := isLocalDiffeomorph_pieceMap hc hcover hinj hsm hinv (Sum.inr x)
  exact (isLocalDiffeomorphAt_comp_inr_iff (f := pieceMap c) (x := x)).2 h

/-- The inclusion of the interior of a collared domain is a local diffeomorphism. -/
theorem isLocalDiffeomorph_interiorMap :
    letI := chartedSpace hc hcover
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (interiorMap S) := by
  let _ := chartedSpace hc hcover
  intro v
  have h := isLocalDiffeomorph_pieceMap hc hcover hinj hsm hinv (Sum.inl v)
  exact (isLocalDiffeomorphAt_comp_inl_iff (f := pieceMap c) (x := v)).2 h

/-- The inclusion of a collared domain into the plane is smooth. -/
theorem contMDiff_subtypeVal :
    letI := chartedSpace hc hcover
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : S → ℂ) := by
  let _ := chartedSpace hc hcover
  refine ((isLocalDiffeomorph_pieceMap hc hcover hinj hsm hinv).contMDiff_comp_iff
    (surjective_pieceMap hcover)).1 ?_
  have h : (Subtype.val : S → ℂ) ∘ pieceMap c =
      Sum.elim (fun v : InteriorPiece S => (interiorMap S v : ℂ)) fun x => (c x : ℂ) := by
    funext p
    cases p <;> rfl
  rw [h]
  exact ContMDiff.sumElim contMDiff_coe_interiorMap hsm

/-- A map into a collared domain is smooth at a point as soon as it is smooth there as a map
into the plane. -/
theorem contMDiffAt_of_coe {EZ HZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
    [TopologicalSpace HZ] {J : ModelWithCorners ℝ EZ HZ} {Z : Type*} [TopologicalSpace Z]
    [ChartedSpace HZ Z] {f : Z → S} {z₀ : Z}
    (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun z => (f z : ℂ)) z₀) :
    letI := chartedSpace hc hcover
    ContMDiffAt J (𝓡∂ 2) ∞ f z₀ := by
  let _ := chartedSpace hc hcover
  rcases hcover (f z₀) with h₀ | ⟨x₀, hx₀⟩
  · obtain ⟨g, hg, hgf⟩ := exists_lift_interiorMap hf h₀
    have h1 : ContMDiffAt J (𝓡∂ 2) ∞ (interiorMap S ∘ g) z₀ :=
      ((isLocalDiffeomorph_interiorMap hc hcover hinj hsm hinv).contMDiff (g z₀)).comp z₀ hg
    exact h1.congr_of_eventuallyEq (hgf.mono fun z hz => hz.symm)
  · obtain ⟨φ, hφ, hφx, hφc⟩ := hinv x₀
    have hx₀' : (f z₀ : ℂ) = c x₀ := congrArg Subtype.val hx₀.symm
    have hg : ContMDiffAt J (𝓡∂ 2) ∞ (fun z => φ (f z : ℂ)) z₀ := by
      have h2 : ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ φ S (f z₀ : ℂ) := hx₀' ▸ hφ
      exact (h2.comp z₀ (contMDiffWithinAt_univ.2 hf) fun z _ => (f z).2).contMDiffAt univ_mem
    have htend : Tendsto (fun z => (f z : ℂ)) (𝓝 z₀) (𝓝[S] (c x₀ : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hx₀' ▸ hf.continuousAt, Eventually.of_forall fun z => (f z).2⟩
    have hev : ∀ᶠ z in 𝓝 z₀, c (φ (f z : ℂ)) = f z :=
      (htend.eventually hφc).mono fun z hz => Subtype.ext hz
    have hgz : φ (f z₀ : ℂ) = x₀ := hx₀' ▸ hφx
    have h1 : ContMDiffAt J (𝓡∂ 2) ∞ (c ∘ fun z => φ (f z : ℂ)) z₀ :=
      ContMDiffAt.comp z₀
        ((isLocalDiffeomorph_collar hc hcover hinj hsm hinv).contMDiff (φ (f z₀ : ℂ))) hg
    exact h1.congr_of_eventuallyEq (hev.mono fun z hz => hz.symm)

/-- The differential of the inclusion of a collared domain into the plane is bijective at every
point, as soon as the differential of the collar, as a map into the plane, is. -/
theorem bijective_mfderiv_subtypeVal
    (himm : ∀ x : X, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun x => (c x : ℂ)) x)) (z : S) :
    letI := chartedSpace hc hcover
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : S → ℂ) z) := by
  let _ := chartedSpace hc hcover
  have hval := contMDiff_subtypeVal hc hcover hinj hsm hinv
  rcases hcover z with hz | ⟨x, rfl⟩
  · classical
    let g : ℂ → S := fun w => if hw : w ∈ S then ⟨w, hw⟩ else z
    have hSz : S ∈ 𝓝 (z : ℂ) := mem_interior_iff_mem_nhds.1 hz
    have hgS : ∀ w ∈ S, (g w : ℂ) = w := fun w hw => by simp only [g, dif_pos hw]
    have hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ g (z : ℂ) := by
      apply contMDiffAt_of_coe hc hcover hinj hsm hinv
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hSz] with w hw
      exact hgS w hw
    refine bijective_mfderiv_of_inverse ((hval z).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp)) ?_ ?_
    · exact Eventually.of_forall fun y => Subtype.ext (hgS y y.2)
    · filter_upwards [hSz] with w hw
      exact hgS w hw
  · exact bijective_mfderiv_of_comp_isLocalDiffeomorphAt
      (isLocalDiffeomorph_collar hc hcover hinj hsm hinv x) (by simp)
      ((hval (c x)).mdifferentiableAt (by simp)) (himm x)

/-- The boundary of a collared domain is the image of the boundary of the collar. -/
theorem boundary_eq :
    letI := chartedSpace hc hcover
    (𝓡∂ 2).boundary S = c '' (𝓡∂ 2).boundary X := by
  let _ := chartedSpace hc hcover
  have := isManifold hc hcover hinj hsm hinv
  have h1 : pieceMap c ⁻¹' (𝓡∂ 2).boundary S = (𝓡∂ 2).boundary (InteriorPiece S ⊕ X) :=
    (isLocalDiffeomorph_pieceMap hc hcover hinj hsm hinv).preimage_boundary (by simp)
  rw [ModelWithCorners.boundary_disjointUnion,
    ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 2) (M := InteriorPiece S),
    image_empty, empty_union] at h1
  ext z
  constructor
  · intro hz
    obtain ⟨p, rfl⟩ := surjective_pieceMap hcover z
    have hp : p ∈ Sum.inr '' (𝓡∂ 2).boundary X := h1 ▸ hz
    obtain ⟨x, hx, rfl⟩ := hp
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hp : (Sum.inr x : InteriorPiece S ⊕ X) ∈ pieceMap c ⁻¹' (𝓡∂ 2).boundary S := by
      rw [h1]
      exact ⟨x, hx, rfl⟩
    exact hp

end Manifold.CollaredDomain
