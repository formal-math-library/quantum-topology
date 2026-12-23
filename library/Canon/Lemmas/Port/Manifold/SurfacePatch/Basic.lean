import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

/-!
# Patches of a surface in a vector space

A patch of a set `S` in a finite-dimensional space is an injective immersion of the whole plane
into `S` that sends open sets to relatively open sets. A set covered by patches is a smooth
surface. Patches are restricted by plane embeddings and moved by plane diffeomorphisms supported
in other patches.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Port

section Immersion

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An immersion has a smooth left inverse near each point. -/
lemma exists_contDiffAt_leftInverse {g : E → F} {a : E} (hg : ContDiffAt ℝ ∞ g a)
    (hinj : Injective (fderiv ℝ g a)) :
    ∃ G : F → E, ContDiffAt ℝ ∞ G (g a) ∧ ∀ᶠ x in 𝓝 a, G (g x) = x := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  have h1 : ContDiffAt ℝ ∞ (L ∘ g) a := L.contDiff.contDiffAt.comp a hg
  have h2 : HasFDerivAt (L ∘ g) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) a := by
    refine (L.hasFDerivAt.comp a (hg.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    ext v
    exact hL v
  refine ⟨h1.localInverse h2 (by simp) ∘ L, ContDiffAt.comp (g a)
    (h1.to_localInverse h2 (by simp)) L.contDiff.contDiffAt, ?_⟩
  exact (h1.hasStrictFDerivAt' h2 (by simp)).eventually_left_inverse

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A map with a differentiable left inverse near a point has injective derivative there. -/
lemma injective_fderiv_of_leftInverse {g : E → F} {G : F → E} {a : E}
    (hg : DifferentiableAt ℝ g a) (hG : DifferentiableAt ℝ G (g a))
    (h : ∀ᶠ x in 𝓝 a, G (g x) = x) : Injective (fderiv ℝ g a) := by
  have h1 : fderiv ℝ (G ∘ g) a = ContinuousLinearMap.id ℝ E := by
    have h' : (G ∘ g) =ᶠ[𝓝 a] id := h
    rw [h'.fderiv_eq, fderiv_id]
  rw [fderiv_comp a hG hg] at h1
  intro u v huv
  have := congrArg (fderiv ℝ G (g a)) huv
  simpa [← ContinuousLinearMap.comp_apply, h1] using this

/-- An immersion of a space into itself maps neighbourhoods onto neighbourhoods. -/
lemma map_nhds_of_injective_fderiv {g : E → E} {a : E} (hg : ContDiffAt ℝ ∞ g a)
    (hinj : Injective (fderiv ℝ g a)) : map g (𝓝 a) = 𝓝 (g a) := by
  refine (hg.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj ?_
  exact LinearMap.range_eq_top.2
    ((LinearMap.injective_iff_surjective (f := (fderiv ℝ g a : E →ₗ[ℝ] E))).1 hinj)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- If a composition has injective derivative, so has the map applied first. -/
lemma injective_fderiv_of_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {h : E → G} {a : E} (hf : DifferentiableAt ℝ f a)
    (hg : DifferentiableAt ℝ g (f a)) (heq : h =ᶠ[𝓝 a] g ∘ f)
    (hinj : Injective (fderiv ℝ h a)) : Injective (fderiv ℝ f a) := by
  rw [heq.fderiv_eq, fderiv_comp a hg hf] at hinj
  exact Injective.of_comp (f := fderiv ℝ g (f a)) hinj

end Immersion

/-- A smooth embedding of the plane into itself: injective, with injective derivative. -/
structure IsPlaneEmbedding (χ : ℂ → ℂ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- The map is injective. -/
  injective : Injective χ
  /-- The derivative is injective at every point. -/
  injective_fderiv : ∀ z, Injective (fderiv ℝ χ z)

namespace IsPlaneEmbedding

variable {χ χ' : ℂ → ℂ}

/-- A smooth map of the plane with a smooth left inverse on its range is a plane embedding. -/
lemma of_leftInverse {g : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hg : ∀ z, DifferentiableAt ℝ g (χ z)) (h : LeftInverse g χ) : IsPlaneEmbedding χ :=
  ⟨hχ, h.injective, fun z => injective_fderiv_of_leftInverse (hχ.differentiable (by simp) z)
    (hg z) (Eventually.of_forall h)⟩

lemma comp (h : IsPlaneEmbedding χ) (h' : IsPlaneEmbedding χ') : IsPlaneEmbedding (χ ∘ χ') :=
  ⟨h.contDiff.comp h'.contDiff, h.injective.comp h'.injective, fun z => by
    rw [fderiv_comp z (h.contDiff.differentiable (by simp) _)
      (h'.contDiff.differentiable (by simp) _)]
    exact (h.injective_fderiv _).comp (h'.injective_fderiv z)⟩

lemma isOpenMap (h : IsPlaneEmbedding χ) : IsOpenMap χ :=
  isOpenMap_iff_nhds_le.2 fun z =>
    (map_nhds_of_injective_fderiv h.contDiff.contDiffAt (h.injective_fderiv z)).ge

/-- The shrinking of the plane onto a disc. -/
lemma univBall (c : ℂ) (r : ℝ) : IsPlaneEmbedding (OpenPartialHomeomorph.univBall c r) := by
  rcases le_or_gt r 0 with hr | hr
  · refine of_leftInverse OpenPartialHomeomorph.contDiff_univBall (g := fun z => z - c)
      (fun z => differentiableAt_id.sub_const c) fun z => ?_
    simp [OpenPartialHomeomorph.univBall, dif_neg hr.not_gt]
  · refine of_leftInverse OpenPartialHomeomorph.contDiff_univBall
      (g := (OpenPartialHomeomorph.univBall c r).symm) (fun z => ?_) fun z =>
        (OpenPartialHomeomorph.univBall c r).left_inv (by simp)
    have hz : OpenPartialHomeomorph.univBall c r z ∈ Metric.ball c r := by
      rw [← OpenPartialHomeomorph.univBall_target c hr]
      exact (OpenPartialHomeomorph.univBall c r).map_source (by simp)
    exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)

end IsPlaneEmbedding

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A patch of a set `S`: an injective immersion of the plane into `S` under which the images of
open sets are open in `S`. -/
structure SurfacePatch (S : Set V) where
  /-- The parametrisation. -/
  toFun : ℂ → V
  contDiff : ContDiff ℝ ∞ toFun
  injective : Injective toFun
  injective_fderiv : ∀ z, Injective (fderiv ℝ toFun z)
  mem : ∀ z, toFun z ∈ S
  exists_open_image : ∀ U : Set ℂ, IsOpen U → ∃ W, IsOpen W ∧ toFun '' U = S ∩ W

namespace SurfacePatch

variable {S : Set V}

instance : CoeFun (SurfacePatch S) fun _ => ℂ → V := ⟨SurfacePatch.toFun⟩

variable (φ : SurfacePatch S)

/-- The coordinates of a patch. -/
def inv : V → ℂ := invFun φ

lemma inv_apply (z : ℂ) : φ.inv (φ z) = z := leftInverse_invFun φ.injective z

lemma apply_inv {x : V} (hx : x ∈ range φ) : φ (φ.inv x) = x := invFun_eq hx

lemma range_subset : range φ ⊆ S := range_subset_iff.2 φ.mem

lemma continuous : Continuous φ := φ.contDiff.continuous

/-- A patch composed with a plane embedding. -/
def comp {χ : ℂ → ℂ} (hχ : IsPlaneEmbedding χ) : SurfacePatch S where
  toFun := φ ∘ χ
  contDiff := φ.contDiff.comp hχ.contDiff
  injective := φ.injective.comp hχ.injective
  injective_fderiv z := by
    rw [fderiv_comp z (φ.contDiff.differentiable (by simp) _)
      (hχ.contDiff.differentiable (by simp) _)]
    exact (φ.injective_fderiv _).comp (hχ.injective_fderiv z)
  mem z := φ.mem _
  exists_open_image U hU := by
    obtain ⟨W, hW, h⟩ := φ.exists_open_image _ (hχ.isOpenMap U hU)
    exact ⟨W, hW, by rw [image_comp, h]⟩

@[simp] lemma comp_apply {χ : ℂ → ℂ} (hχ : IsPlaneEmbedding χ) (z : ℂ) :
    φ.comp hχ z = φ (χ z) := rfl

/-- A map of the plane carried to space by a patch, and the identity off the patch. -/
def moveMap (T : ℂ → ℂ) (x : V) : V :=
  haveI := Classical.propDecidable (x ∈ range φ)
  if x ∈ range φ then φ (T (φ.inv x)) else x

end SurfacePatch

end Port
