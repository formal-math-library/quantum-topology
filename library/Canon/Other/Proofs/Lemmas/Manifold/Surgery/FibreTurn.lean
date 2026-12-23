import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Turning the fibres of a tube

A circle-valued function of the disc turns each longitudinal circle of a solid torus in a manifold.
If the function is trivial outside a set whose part of the tube is closed, the turn extends by the
identity to a diffeomorphism, away from the circles over the points where the function is not
smooth, and it preserves orientations.

## Main results

* `Canon.isLocalDiffeomorphAt_fibreTurn`
* `Canon.preservesOrientationAt_fibreTurn`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} {e : Circle × ℂ → M} {f g : ℂ → Circle}

/-- The circle over `x` in a tube turned by `f x`; outside the tube nothing moves. -/
def fibreTurn (e : Circle × ℂ → M) (f : ℂ → Circle) : M → M :=
  extend e (fun p => e (p.1 * f p.2, p.2)) id

/-- A turn in the coordinates of the tube. -/
theorem fibreTurn_apply (he : Injective e) (p : Circle × ℂ) :
    fibreTurn e f (e p) = e (p.1 * f p.2, p.2) :=
  he.extend_apply _ _ p

/-- A turn fixes the points outside the tube. -/
theorem fibreTurn_of_notMem {m : M} (hm : m ∉ range e) : fibreTurn e f m = m :=
  extend_apply' _ _ _ (by rwa [mem_range] at hm)

/-- Turns compose by multiplying their functions. -/
theorem fibreTurn_fibreTurn (he : Injective e) (m : M) :
    fibreTurn e f (fibreTurn e g m) = fibreTurn e (g * f) m := by
  by_cases hm : m ∈ range e
  · obtain ⟨p, rfl⟩ := hm
    simp only [fibreTurn_apply he, Pi.mul_apply, mul_assoc]
  · simp only [fibreTurn_of_notMem hm]

/-- The trivial turn is the identity. -/
theorem fibreTurn_one (he : Injective e) (m : M) : fibreTurn e 1 m = m := by
  by_cases hm : m ∈ range e
  · obtain ⟨p, rfl⟩ := hm
    simp [fibreTurn_apply he]
  · exact fibreTurn_of_notMem hm

/-- A turn fixes the points off the part of the tube where its function is not trivial. -/
theorem fibreTurn_eq_self (he : Injective e) {S : Set ℂ} (h : ∀ x ∉ S, f x = 1) {m : M}
    (hm : m ∉ e '' (univ ×ˢ S)) : fibreTurn e f m = m := by
  by_cases hr : m ∈ range e
  · obtain ⟨p, rfl⟩ := hr
    rw [fibreTurn_apply he, h p.2 fun hp => hm ⟨p, ⟨mem_univ _, hp⟩, rfl⟩, mul_one]
  · exact fibreTurn_of_notMem hr

/-- Turning the circles of the solid torus by a smooth function is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_turn {U : Set ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ f U) {q : Circle × ℂ} (hq : q.2 ∈ U) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun p : Circle × ℂ => (p.1 * f p.2, p.2)) q :=
  ⟨{ toFun := fun p => (p.1 * f p.2, p.2)
     invFun := fun p => (p.1 * (f p.2)⁻¹, p.2)
     source := univ ×ˢ U
     target := univ ×ˢ U
     map_source' := fun _ h => h
     map_target' := fun _ h => h
     left_inv' := fun _ _ => by simp
     right_inv' := fun _ _ => by simp
     open_source := isOpen_univ.prod hU
     open_target := isOpen_univ.prod hU
     contMDiffOn_toFun := (contMDiff_fst.contMDiffOn.mul
       (hf.comp contMDiff_snd.contMDiffOn fun _ h => h.2)).prodMk contMDiff_snd.contMDiffOn
     contMDiffOn_invFun := (contMDiff_fst.contMDiffOn.mul
       (hf.comp contMDiff_snd.contMDiffOn fun _ h => h.2).inv).prodMk contMDiff_snd.contMDiffOn },
    ⟨mem_univ _, hq⟩, fun _ _ => rfl⟩

section Smooth

variable [TopologicalSpace M] [ChartedSpace H M] (he : IsOpenEmbedding e)
  (hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) J ∞ e)
  {S : Set ℂ} (hS : IsClosed (e '' (univ ×ˢ S))) (h1 : ∀ x ∉ S, f x = 1)
  {U : Set ℂ} (hU : IsOpen U) (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ f U)

include he hl hS h1 hU hf

/-- A turn is a local diffeomorphism away from the circles where its function is not smooth. -/
theorem isLocalDiffeomorphAt_fibreTurn [IsManifold J ∞ M] {m : M}
    (hm : ∀ q, e q = m → q.2 ∈ U) : IsLocalDiffeomorphAt J J ∞ (fibreTurn e f) m := by
  by_cases hr : m ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    refine (hl q).of_comp_right ?_
    rw [show fibreTurn e f ∘ e = e ∘ fun p : Circle × ℂ => (p.1 * f p.2, p.2) from
      funext (fibreTurn_apply he.injective)]
    exact (isLocalDiffeomorphAt_turn hU hf (hm q rfl)).comp _ _ (hl _)
  · refine ((Diffeomorph.refl J M ∞).isLocalDiffeomorph m).congr_of_eventuallyEq ?_
    filter_upwards [hS.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h)] with x hx
    exact fibreTurn_eq_self he.injective h1 hx

/-- A turn preserves orientations, provided its function is trivial at a point of the connected
set where it is smooth. -/
theorem preservesOrientationAt_fibreTurn [FiniteDimensional ℝ E] [IsManifold J ∞ M]
    (o : ManifoldOrientation J M) (hUc : IsPreconnected U) (h0 : ∃ x₀ ∈ U, x₀ ∉ S) {m : M}
    (hm : ∀ q, e q = m → q.2 ∈ U) : PreservesOrientationAt o o (fibreTurn e f) m := by
  have hid : ∀ x ∉ e '' (univ ×ˢ S), PreservesOrientationAt o o (fibreTurn e f) x := fun x hx =>
    (preservesOrientationAt_id x).congr (by
      filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
      exact fibreTurn_eq_self he.injective h1 hy)
  by_cases hr : m ∈ range e
  · obtain ⟨q, rfl⟩ := hr
    obtain ⟨x₀, hx₀, hx₀S⟩ := h0
    have hd : ∀ y ∈ e '' (univ ×ˢ U), IsLocalDiffeomorphAt J J ∞ (fibreTurn e f) y := by
      rintro _ ⟨p, hp, rfl⟩
      exact isLocalDiffeomorphAt_fibreTurn he hl hS h1 hU hf fun p' h' =>
        he.injective h' ▸ hp.2
    refine PreservesOrientationAt.of_isPreconnected
      (x := e (1, x₀)) ((isPreconnected_univ.prod hUc).image e he.continuous.continuousOn)
      (fun y hy => (hd y hy).contMDiffAt.of_le (by simp))
      (fun y hy => bijective_differential (hd y hy) (by simp))
      (mem_image_of_mem e ⟨mem_univ _, hx₀⟩) (hid _ ?_)
      (mem_image_of_mem e ⟨mem_univ _, hm q rfl⟩)
    rintro ⟨p, hp, hpe⟩
    obtain rfl := he.injective hpe
    exact hx₀S hp.2
  · exact hid m fun h => hr (image_subset_range _ _ h)

end Smooth

end Canon
