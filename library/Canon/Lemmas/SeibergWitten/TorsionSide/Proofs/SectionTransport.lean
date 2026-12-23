/-
Vector fields carried by a local diffeomorphism.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Vector fields related by a local diffeomorphism

If the differential of a local diffeomorphism `h` takes the field `b` to `s` near a point, then
either of the two fields is smooth there as soon as the other one is.

## Main results

* `SeibergWitten.TorsionSide.contMDiffAt_section_of_differential`: forwards.
* `SeibergWitten.TorsionSide.contMDiffAt_section_pullback`: backwards.
* `SeibergWitten.TorsionSide.contMDiffAt_section_modelSpace_iff`: fields of a normed space.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A field of a normed space is smooth as a section exactly when it is smooth as a function. -/
theorem contMDiffAt_section_modelSpace_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : V → V} {a : V} :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞ (fun x => (⟨x, b x⟩ : TangentBundle 𝓘(ℝ, V) V)) a ↔
      ContDiffAt ℝ ∞ b a := by
  rw [Bundle.contMDiffAt_totalSpace, ← contMDiffAt_iff_contDiffAt]
  simp only [trivializationAt_model_space_apply]
  exact ⟨fun h => h.2, fun h => ⟨contMDiffAt_id, h⟩⟩

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E H} {I : ModelWithCorners ℝ E' H'}
  {P N : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold J ∞ P]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I ∞ N]
  {h : P → N} {a : P} {s : (y : N) → TangentSpace I y} {b : (x : P) → TangentSpace J x}

/-- A field onto which a local diffeomorphism takes a smooth field is smooth. -/
theorem contMDiffAt_section_of_differential (hh : IsLocalDiffeomorphAt J I ∞ h a)
    (hb : ContMDiffAt J J.tangent ∞ (fun x => (⟨x, b x⟩ : TangentBundle J P)) a)
    (heq : ∀ᶠ x in 𝓝 a, mfderiv J I h x (b x) = s (h x)) :
    ContMDiffAt I I.tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle I N)) (h a) := by
  have hinv : hh.localInverse (h a) = a :=
    hh.localInverse_left_inv hh.localInverse_mem_target
  have hsrc : hh.localInverse.source ∈ 𝓝 (h a) :=
    hh.localInverse_open_source.mem_nhds hh.localInverse_mem_source
  have hs : ContMDiffAt I J ∞ hh.localInverse (h a) :=
    hh.contmdiffOn_localInverse.contMDiffAt hsrc
  obtain ⟨Φ, haΦ, hΦeq⟩ := id hh
  have hon : ContMDiffOn J I ∞ h Φ.source := Φ.contMDiffOn_toFun.congr hΦeq
  have ht : ContMDiffAt J.tangent I.tangent ∞ (tangentMapWithin J I h Φ.source)
      (⟨a, b a⟩ : TangentBundle J P) :=
    (hon.contMDiffOn_tangentMapWithin le_rfl Φ.open_source.uniqueMDiffOn).contMDiffAt
      ((Φ.open_source.preimage (FiberBundle.continuous_proj E (TangentSpace J))).mem_nhds haΦ)
  have hbi : ContMDiffAt I J.tangent ∞
      (fun y => (⟨hh.localInverse y, b (hh.localInverse y)⟩ : TangentBundle J P)) (h a) :=
    ContMDiffAt.comp (h a) (g := fun x => (⟨x, b x⟩ : TangentBundle J P)) (by rwa [hinv]) hs
  refine (ht.comp_of_eq hbi (by rw [hinv])).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x in 𝓝 (hh.localInverse (h a)),
      mfderiv J I h x (b x) = s (h x) ∧ x ∈ Φ.source := by
    rw [hinv]
    exact heq.and (Φ.open_source.mem_nhds haΦ)
  filter_upwards [hs.continuousAt.eventually hev, hsrc] with y hy hy'
  have hr := hh.localInverse_right_inv hy'
  simp only [Function.comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_isOpen Φ.open_source hy.2, hy.1, hr]

/-- A field which a local diffeomorphism takes onto a smooth field is smooth. -/
theorem contMDiffAt_section_pullback (hh : IsLocalDiffeomorphAt J I ∞ h a)
    (hs : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle I N)) (h a))
    (heq : ∀ᶠ x in 𝓝 a, mfderiv J I h x (b x) = s (h x)) :
    ContMDiffAt J J.tangent ∞ (fun x => (⟨x, b x⟩ : TangentBundle J P)) a := by
  have hi := hh.localInverse_isLocalDiffeomorphAt
  have hinv : hh.localInverse (h a) = a :=
    hh.localInverse_left_inv hh.localInverse_mem_target
  have key := contMDiffAt_section_of_differential (b := s) (s := b) hi hs ?_
  · rwa [hinv] at key
  have hev : ∀ᶠ x in 𝓝 (hh.localInverse (h a)), mfderiv J I h x (b x) = s (h x) ∧
      MDifferentiableAt J I h x ∧ hh.localInverse ∘ h =ᶠ[𝓝 x] id := by
    rw [hinv]
    obtain ⟨Φ, haΦ, hΦeq⟩ := id hh
    refine heq.and (Filter.Eventually.and ?_ hh.localInverse_eventuallyEq_left.eventually_nhds)
    filter_upwards [Φ.open_source.mem_nhds haΦ] with x hx
    exact ((Φ.contMDiffOn_toFun.congr hΦeq).contMDiffAt
      (Φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hsrc : hh.localInverse.source ∈ 𝓝 (h a) :=
    hh.localInverse_open_source.mem_nhds hh.localInverse_mem_source
  filter_upwards [(hh.contmdiffOn_localInverse.contMDiffAt hsrc).continuousAt.eventually hev,
    hh.localInverse_open_source.mem_nhds hh.localInverse_mem_source] with y hy hy'
  obtain ⟨h1, h2, h3⟩ := hy
  have hr := hh.localInverse_right_inv hy'
  have hl : MDifferentiableAt I J hh.localInverse y :=
    (hh.contmdiffOn_localInverse.contMDiffAt
      (hh.localInverse_open_source.mem_nhds hy')).mdifferentiableAt (by simp)
  have hc : (mfderiv I J hh.localInverse (h (hh.localInverse y))).comp
      (mfderiv J I h (hh.localInverse y)) = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp _ (by rw [hr]; exact hl) h2, h3.mfderiv_eq, mfderiv_id]
    rfl
  have h4 : (b (hh.localInverse y) : E) =
      mfderiv I J hh.localInverse (h (hh.localInverse y)) (s (h (hh.localInverse y))) := by
    rw [← h1]
    exact (DFunLike.congr_fun hc (b (hh.localInverse y))).symm
  rw [hr] at h4
  exact h4.symm

end SeibergWitten.TorsionSide
