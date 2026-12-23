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

namespace Canon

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

/-- A set is a smooth surface when each of its points lies in a patch. -/
def IsSmoothSurface (S : Set V) : Prop :=
  ∀ x ∈ S, ∃ φ : SurfacePatch S, x ∈ range φ.toFun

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

lemma exists_open_range : ∃ W, IsOpen W ∧ range φ = S ∩ W := by
  simpa [image_univ] using φ.exists_open_image univ isOpen_univ

lemma range_mem_nhdsWithin {x : V} (hx : x ∈ range φ) : range φ ∈ 𝓝[S] x := by
  obtain ⟨W, hW, h⟩ := φ.exists_open_range
  exact h ▸ inter_mem_nhdsWithin S (hW.mem_nhds (h ▸ hx).2)

lemma continuousOn_inv : ContinuousOn φ.inv (range φ) := by
  refine continuousOn_iff'.2 fun U hU => ?_
  obtain ⟨W, hW, h⟩ := φ.exists_open_image U hU
  refine ⟨W, hW, Set.ext fun x => ?_⟩
  constructor
  · rintro ⟨hx, hr⟩
    exact ⟨(h.subset ⟨_, hx, φ.apply_inv hr⟩).2, hr⟩
  · rintro ⟨hx, hr⟩
    obtain ⟨z, hz, rfl⟩ := h.symm.subset ⟨φ.range_subset hr, hx⟩
    exact ⟨by rwa [mem_preimage, φ.inv_apply], hr⟩

lemma continuousAt_inv_comp {E : Type*} [TopologicalSpace E] {g : E → V} {a : E}
    (hg : ContinuousAt g a) (hev : ∀ᶠ y in 𝓝 a, g y ∈ range φ) :
    ContinuousAt (φ.inv ∘ g) a :=
  ((φ.continuousOn_inv _ hev.self_of_nhds).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hg, hev⟩)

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

lemma moveMap_apply (T : ℂ → ℂ) (z : ℂ) : φ.moveMap T (φ z) = φ (T z) := by
  rw [moveMap, if_pos (mem_range_self z), φ.inv_apply]

lemma moveMap_of_notMem (T : ℂ → ℂ) {x : V} (hx : x ∉ range φ) : φ.moveMap T x = x :=
  if_neg hx

lemma moveMap_moveMap {T U : ℂ → ℂ} (h : LeftInverse U T) (x : V) :
    φ.moveMap U (φ.moveMap T x) = x := by
  by_cases hx : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hx
    rw [moveMap_apply, moveMap_apply, h]
  · rw [moveMap_of_notMem φ T hx, moveMap_of_notMem φ U hx]

lemma moveMap_mem {T : ℂ → ℂ} {x : V} (hx : x ∈ S) : φ.moveMap T x ∈ S := by
  unfold moveMap
  split_ifs
  exacts [φ.mem _, hx]

lemma moveMap_eq_self {T : ℂ → ℂ} {K : Set ℂ} (hfix : ∀ z ∉ K, T z = z) {x : V}
    (hx : x ∉ φ '' K) : φ.moveMap T x = x := by
  by_cases hr : x ∈ range φ
  · obtain ⟨z, rfl⟩ := hr
    rw [moveMap_apply, hfix z fun hz => hx (mem_image_of_mem _ hz)]
  · exact φ.moveMap_of_notMem T hr

lemma isOpen_preimage_range (ψ : SurfacePatch S) : IsOpen (φ ⁻¹' range ψ) := by
  obtain ⟨O, hO, h⟩ := ψ.exists_open_range
  rw [h, preimage_inter, eq_univ_of_forall (s := φ ⁻¹' S) φ.mem, univ_inter]
  exact hO.preimage φ.continuous

variable [FiniteDimensional ℝ V] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinates of a smooth map into a patch are smooth. -/
lemma contDiffAt_inv_comp {g : E → V} {a : E} (hg : ContDiffAt ℝ ∞ g a)
    (hev : ∀ᶠ y in 𝓝 a, g y ∈ range φ) : ContDiffAt ℝ ∞ (φ.inv ∘ g) a := by
  have ha : φ (φ.inv (g a)) = g a := φ.apply_inv hev.self_of_nhds
  obtain ⟨G, hG, hGφ⟩ := exists_contDiffAt_leftInverse φ.contDiff.contDiffAt
    (φ.injective_fderiv (φ.inv (g a)))
  rw [ha] at hG
  refine (hG.comp a hg).congr_of_eventuallyEq ?_
  filter_upwards [(φ.continuousAt_inv_comp hg.continuousAt hev).eventually hGφ, hev]
    with y hy hr
  simp only [Function.comp_apply] at hy ⊢
  rw [φ.apply_inv hr] at hy
  exact hy.symm

/-- The coordinates of an immersion into a patch form an immersion. -/
lemma injective_fderiv_inv_comp [FiniteDimensional ℝ E] {g : E → V} {a : E}
    (hg : ContDiffAt ℝ ∞ g a) (hev : ∀ᶠ y in 𝓝 a, g y ∈ range φ)
    (hinj : Injective (fderiv ℝ g a)) : Injective (fderiv ℝ (φ.inv ∘ g) a) :=
  injective_fderiv_of_comp ((φ.contDiffAt_inv_comp hg hev).differentiableAt (by simp))
    (φ.contDiff.differentiable (by simp) _)
    (hev.mono fun _ hy => (φ.apply_inv hy).symm) hinj

/-- A set in a smooth surface that is the image of an open set of the plane under an immersion is
open in the surface. -/
lemma exists_open_image_of_immersion (hS : IsSmoothSurface S) {g : ℂ → V} {U : Set ℂ}
    (hU : IsOpen U) (hg : ∀ z ∈ U, ContDiffAt ℝ ∞ g z)
    (hinj : ∀ z ∈ U, Injective (fderiv ℝ g z)) (hmem : ∀ z ∈ U, g z ∈ S) :
    ∃ W, IsOpen W ∧ g '' U = S ∩ W := by
  have key : ∀ z ∈ U, ∃ W, IsOpen W ∧ g z ∈ W ∧ S ∩ W ⊆ g '' U := fun z hz => by
    obtain ⟨φ, hφ⟩ := hS (g z) (hmem z hz)
    have hev : ∀ᶠ y in 𝓝 z, g y ∈ range φ :=
      (tendsto_nhdsWithin_iff.2 ⟨(hg z hz).continuousAt,
        eventually_of_mem (hU.mem_nhds hz) hmem⟩).eventually (φ.range_mem_nhdsWithin hφ)
    have hmap := map_nhds_of_injective_fderiv (φ.contDiffAt_inv_comp (hg z hz) hev)
      (φ.injective_fderiv_inv_comp (hg z hz) hev (hinj z hz))
    have hA : {y | g y ∈ range φ} ∩ U ∈ 𝓝 z := inter_mem hev (hU.mem_nhds hz)
    have hB : (φ.inv ∘ g) '' ({y | g y ∈ range φ} ∩ U) ∈ 𝓝 (φ.inv (g z)) := by
      rw [show φ.inv (g z) = (φ.inv ∘ g) z from rfl, ← hmap]
      exact image_mem_map hA
    obtain ⟨B, hBsub, hBo, hzB⟩ := mem_nhds_iff.1 hB
    obtain ⟨W, hW, hWim⟩ := φ.exists_open_image B hBo
    refine ⟨W, hW, (hWim.subset ⟨_, hzB, φ.apply_inv hφ⟩).2, fun x hx => ?_⟩
    obtain ⟨b, hb, rfl⟩ := hWim.symm.subset hx
    obtain ⟨y, ⟨hy, hyU⟩, rfl⟩ := hBsub hb
    exact ⟨y, hyU, (φ.apply_inv hy).symm⟩
  choose! W hW hzW hWsub using key
  refine ⟨⋃ z ∈ U, W z, isOpen_biUnion hW, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hmem z hz, mem_biUnion hz (hzW z hz)⟩
  · rintro x ⟨hxS, hx⟩
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hx
    exact hWsub z hz ⟨hxS, hxz⟩

/-- An injective immersion of the plane into a smooth surface is a patch. -/
def ofImmersion (hS : IsSmoothSurface S) (g : ℂ → V) (hg : ContDiff ℝ ∞ g) (hinj : Injective g)
    (himm : ∀ z, Injective (fderiv ℝ g z)) (hmem : ∀ z, g z ∈ S) : SurfacePatch S where
  toFun := g
  contDiff := hg
  injective := hinj
  injective_fderiv := himm
  mem := hmem
  exists_open_image _ hU := exists_open_image_of_immersion hS hU (fun _ _ => hg.contDiffAt)
    (fun z _ => himm z) (fun z _ => hmem z)

/-- A patch moved by a diffeomorphism with compact support inside another patch. -/
theorem exists_move (hS : IsSmoothSurface S) (ψ : SurfacePatch S) {T U : ℂ → ℂ} {K : Set ℂ}
    (hU : ContDiff ℝ ∞ U) (hT : Differentiable ℝ T) (hUT : LeftInverse U T)
    (hTU : LeftInverse T U) (hK : IsCompact K) (hfix : ∀ z ∉ K, T z = z) :
    ∃ θ : SurfacePatch S, range θ = {x ∈ S | φ.moveMap T x ∈ range ψ} := by
  have hfixU : ∀ z ∉ K, U z = z := fun z hz => by
    simpa [hfix z hz] using hUT z
  have hclosed : IsClosed (φ '' K) := (hK.image φ.continuous).isClosed
  set g : ℂ → V := φ.moveMap U ∘ ψ with hg
  have hsm : ∀ z, ContDiffAt ℝ ∞ g z ∧ Injective (fderiv ℝ g z) := fun z => by
    by_cases hz : ψ z ∈ range φ
    · have hev : ∀ᶠ y in 𝓝 z, ψ y ∈ range φ :=
        (tendsto_nhdsWithin_iff.2 ⟨ψ.continuous.continuousAt,
          Eventually.of_forall ψ.mem⟩).eventually
          (φ.range_mem_nhdsWithin hz)
      have heq : g =ᶠ[𝓝 z] φ ∘ U ∘ (φ.inv ∘ ψ) := hev.mono fun y hy => if_pos hy
      have h1 := φ.contDiffAt_inv_comp ψ.contDiff.contDiffAt hev
      have h2 := φ.injective_fderiv_inv_comp ψ.contDiff.contDiffAt hev (ψ.injective_fderiv z)
      refine ⟨((φ.contDiff.comp hU).contDiffAt.comp z h1).congr_of_eventuallyEq heq, ?_⟩
      rw [heq.fderiv_eq, fderiv_comp z (φ.contDiff.differentiable (by simp) _)
        ((hU.contDiffAt.comp z h1).differentiableAt (by simp)),
        fderiv_comp z (hU.differentiable (by simp) _) (h1.differentiableAt (by simp))]
      exact (φ.injective_fderiv _).comp ((injective_fderiv_of_leftInverse
        (hU.differentiable (by simp) _) (hT _) (Eventually.of_forall hTU)).comp h2)
    · have hev : ∀ᶠ y in 𝓝 z, ψ y ∉ φ '' K :=
        ψ.continuous.continuousAt.eventually
          (hclosed.isOpen_compl.eventually_mem fun h => hz (image_subset_range _ _ h))
      have heq : g =ᶠ[𝓝 z] ψ := hev.mono fun y hy => φ.moveMap_eq_self hfixU hy
      exact ⟨ψ.contDiff.contDiffAt.congr_of_eventuallyEq heq,
        by rw [heq.fderiv_eq]; exact ψ.injective_fderiv z⟩
  refine ⟨ofImmersion hS g (contDiff_iff_contDiffAt.2 fun z => (hsm z).1)
    (fun a b hab => ψ.injective ?_) (fun z => (hsm z).2) (fun z => φ.moveMap_mem (ψ.mem z)), ?_⟩
  · simpa [hg, φ.moveMap_moveMap hTU] using congrArg (φ.moveMap T) hab
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨φ.moveMap_mem (ψ.mem z), z, (φ.moveMap_moveMap hTU (ψ z)).symm⟩
    · rintro x ⟨-, z, hz⟩
      exact ⟨z, by simpa [hg, ofImmersion, hz] using φ.moveMap_moveMap hUT x⟩

end SurfacePatch

end Canon
