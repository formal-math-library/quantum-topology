/-
Gradient-like fields of unions of two open handlebodies.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.Manifold3.HandlebodyField
import Canon.Lemmas.Manifold3.HandlebodyUnion
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Gradient-like fields of unions of two open handlebodies

The field of the one handlebody and the opposite of that of the other one are a gradient-like field
of their union, which is compatible with its Heegaard diagram.

## Main results

* `Manifold3.IsHandlebodyUnion.exists_isCompatibleField`: the field of the union.
-/

open Set Function Filter Topology
open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

-- Tried first, this instance makes the search for smooth structures fast.
attribute [local instance 2000] IsManifold.instOfSomeENatTopOfLEInfty

/-- A function that is the time near the surface is negative below it. -/
private theorem lt_zero_of_notMem {S V : Type} {k : S × ℝ → V} {g : V → ℝ}
    (h₁ : ∀ p t, -1 ≤ t → g (k (p, t)) = t) (h₂ : ∀ y ∉ k '' (univ ×ˢ Ici (-1)), g y < -1) {y : V}
    (hy : y ∉ k '' (univ ×ˢ Ici 0)) : g y < 0 := by
  by_cases hy' : y ∈ k '' (univ ×ˢ Ici (-1))
  · obtain ⟨⟨p, t⟩, ht, rfl⟩ := hy'
    rw [h₁ p t ht.2]
    exact not_le.1 fun ht' => hy ⟨(p, t), ⟨trivial, ht'⟩, rfl⟩
  · exact (h₂ y hy').trans neg_one_lt_zero

section

variable {V M : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {u : V → M}
  {w : ∀ y : V, TangentSpace (𝓡 3) y} {w' : ∀ q : M, TangentSpace (𝓡 3) q}

/-! ### Fields and functions carried along a local diffeomorphism -/

/-- The image of a smooth field is smooth. -/
private theorem contMDiffAt_of_mfderiv_eq [IsManifold (𝓡 3) ∞ V] [IsManifold (𝓡 3) ∞ M]
    (hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u)
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, w y⟩ : TangentBundle (𝓡 3) V))
    (hw' : ∀ y, w' (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w y)) (y : V) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, w' q⟩ : TangentBundle (𝓡 3) M)) (u y) := by
  rw [← (hu y).contMDiffAt_comp_iff]
  convert ((hu.contMDiff.contMDiff_tangentMap (by simp)).comp hw).contMDiffAt (x := y) using 1
  exact funext fun y => congrArg (Bundle.TotalSpace.mk (u y)) (hw' y)

/-- The image of a standard zero is a standard zero. -/
private theorem hasStandardZero_of_mfderiv_eq [IsManifold (𝓡 3) ∞ M]
    (hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u)
    (hw' : ∀ y, w' (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w y)) {c : V} {n : ℕ}
    (h : HasStandardZero w c n) : HasStandardZero w' (u c) n := by
  obtain ⟨e, he, hc, h₀, hs⟩ := h
  obtain ⟨Φ, hΦ, huΦ⟩ := hu c
  let E := Φ.symm.toOpenPartialHomeomorph ≫ₕ e
  have hΦu : ∀ y ∈ Φ.source, Φ.symm (u y) = y := fun y hy =>
    (congrArg Φ.symm (huΦ hy)).trans (Φ.left_inv hy)
  have hE : ∀ y ∈ Φ.source, E (u y) = e y := fun y hy => congrArg e (hΦu y hy)
  have hEm : E ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := E.mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas he).comp (Φ.contMDiffOn_invFun.mono fun q hq => hq.1)
      fun q hq => hq.2)
    (Φ.contMDiffOn_toFun.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun x hx => hx.1)
      fun x hx => hx.2)
  refine ⟨E, hEm, ⟨huΦ hΦ ▸ Φ.map_source hΦ, show Φ.symm (u c) ∈ e.source by rwa [hΦu c hΦ]⟩,
    (hE c hΦ).trans h₀, fun q hq => ?_⟩
  obtain ⟨y, hy, hye, rfl⟩ : ∃ y ∈ Φ.source, y ∈ e.source ∧ u y = q :=
    ⟨Φ.symm q, Φ.map_target hq.1, hq.2, (huΦ (Φ.map_target hq.1)).trans (Φ.right_inv hq.1)⟩
  have h₁ : mfderiv (𝓡 3) (𝓡 3) (E ∘ u) y = mfderiv (𝓡 3) (𝓡 3) e y :=
    EventuallyEq.mfderiv_eq ((Φ.open_source.eventually_mem hy).mono hE)
  rw [mfderiv_comp y ((contMDiffAt_of_mem_maximalAtlas hEm hq).mdifferentiableAt (by simp))
    ((hu y).mdifferentiableAt (by simp))] at h₁
  rw [hw', hE y hy]
  exact (DFunLike.congr_fun h₁ (w y)).trans (hs y hye)

/-- A function that is locally the image of a smooth one is smooth, with the same derivative. -/
private theorem contMDiffAt_and_mfderiv_eq (hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u) {f : M → ℝ}
    {g : V → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {y : V} (hfg : ∀ᶠ x in 𝓝 y, f (u x) = g x) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (u y) ∧ ∀ ξ : TangentSpace (𝓡 3) y,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (u y) (mfderiv (𝓡 3) (𝓡 3) u y ξ)) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ξ) := by
  have h₁ : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (u y) :=
    (hu y).contMDiffAt_comp_iff.1 (hg.contMDiffAt.congr_of_eventuallyEq hfg)
  refine ⟨h₁, fun ξ => ?_⟩
  have h₂ : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ u) y = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y :=
    EventuallyEq.mfderiv_eq hfg
  rw [mfderiv_comp y (h₁.mdifferentiableAt (by simp)) ((hu y).mdifferentiableAt (by simp))] at h₂
  exact DFunLike.congr_fun h₂ ξ

/-! ### The field of one handlebody -/

variable {S : Type} {d : ℕ} {k : S × ℝ → V}

namespace IsRayChart

variable {K : Set S} {c : V} {n : ℕ} {e : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))}
  (h : IsRayChart k w K c n e)
include h

/-- The centre of a chart is a standard zero. -/
theorem hasStandardZero : HasStandardZero w c n :=
  ⟨e, h.mem_maximalAtlas, h.mem_source, h.apply_center, h.apply_field⟩

/-- The centre of a chart is a zero. -/
theorem apply_eq_zero : w c = 0 := by
  have h₁ : e.MDifferentiable (𝓡 3) (𝓡 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas h.mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  exact h₁.mfderiv_injective h.mem_source ((h.apply_field c h.mem_source).trans
    (((congrArg (saddle n) h.apply_center).trans (map_zero _)).trans (map_zero _).symm))

/-- The trajectories in a chart start at its centre. -/
theorem tendsto_end {p : S} (hp : p ∈ K) : Tendsto (fun t => k (p, t)) atBot (𝓝 c) := by
  have h₁ : Tendsto (fun t => Real.exp t • e (k (p, 0))) atBot (𝓝 (e c)) := by
    rw [h.apply_center]
    simpa using Real.tendsto_exp_atBot.smul_const (e (k (p, 0)))
  have h₂ := (e.continuousAt_symm (e.map_source h.mem_source)).tendsto.comp h₁
  rw [e.left_inv h.mem_source] at h₂
  refine h₂.congr' ((eventually_le_atBot 1).mono fun t ht => ?_)
  rw [comp_apply, ← h.apply_end p hp t ht, e.left_inv (h.end_mem_source p hp t ht)]

end IsRayChart

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold (𝓡 3) ∞ V] {a : Fin d → Circle → S}
  {oV : Manifold.Orientation (𝓡 3) V}

/-- The points of the end at the times from one on form a closed set. -/
private theorem isClosed_image_Ici_one [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (h : IsOpenHandlebody oS oV a k) :
    IsClosed (k '' (univ ×ˢ Ici 1)) := by
  have hk := h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod (isOpen_Iio (a := (1 : ℝ))))
  convert h.isClosed.sdiff hk using 1
  rw [← image_sdiff h.injective]
  refine congrArg _ (ext fun q => ?_)
  simpa using fun hq => zero_le_one.trans hq

namespace IsHandlebodyField

variable {z : S} {c : Option (Fin d) → V}
  {e : Option (Fin d) → OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin 3))}
  (hw : IsHandlebodyField a z k w c e)
include hw

/-- The zeros of the field. -/
theorem eq_zero_iff {y : V} : w y = 0 ↔ y ∈ range c := by
  refine ⟨fun h => hw.exists_eq_of_eq_zero y h, ?_⟩
  rintro ⟨i, rfl⟩
  exact (hw.isRayChart i).apply_eq_zero

/-- The zeros are different. -/
theorem injective_zero : Injective c := fun i j hij => by
  by_contra hne
  exact (hw.disjoint hne).ne_of_mem (hw.isRayChart i).mem_source (hw.isRayChart j).mem_source hij

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  (h : IsOpenHandlebody oS oV a k)
include h

/-- There is no zero on the end. -/
theorem zero_notMem_range (i : Option (Fin d)) : c i ∉ range k := by
  rintro ⟨q, hq⟩
  have h₁ := hw.eq_zero_iff.2 ⟨i, rfl⟩
  rw [← hq, hw.apply_end] at h₁
  exact one_ne_zero (congrArg Prod.snd
    (((h.isLocalDiffeomorph q).bijective_mfderiv (by simp)).1 (h₁.trans (map_zero _).symm)))

/-- The velocity of the trajectories through the surface. -/
theorem hasMFDerivAt_end [IsManifold (𝓡 3) ∞ M] (hu : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ u) (p : S)
    (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => u (k (p, t))) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv (𝓡 3) (𝓡 3) u (k (p, t)) (w (k (p, t))))) := by
  have hk := ((h.isLocalDiffeomorph (p, t)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hu' := ((hu (k (p, t))).mdifferentiableAt (by simp)).hasMFDerivAt
  have ht : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (p, t)) t _ :=
    (hasMFDerivAt_const p t).prodMk (hasMFDerivAt_id t)
  refine (hu'.comp t (hk.comp t ht)).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  rw [hw.apply_end]
  exact (one_smul ℝ _).symm

end IsHandlebodyField

end

/-! ### The field of the union -/

namespace IsHandlebodyUnion

variable {S : Type} {d : ℕ} {V₁ V₂ : Type} [TopologicalSpace V₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₁] [IsManifold (𝓡 3) ∞ V₁] [TopologicalSpace V₂]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V₂] [IsManifold (𝓡 3) ∞ V₂] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {oV₁ : Manifold.Orientation (𝓡 3) V₁} {oV₂ : Manifold.Orientation (𝓡 3) V₂}
  {o : Manifold.Orientation (𝓡 3) M} {k₁ : S × ℝ → V₁} {k₂ : S × ℝ → V₂} {u : V₁ → M} {v : V₂ → M}
  (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v)
include h

/-- The part of the first handlebody below the surface. -/
theorem sdiff_eq (h₁ : Injective k₁) (h₂ : Injective k₂) :
    u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ \ v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ =
      u '' (k₁ '' (univ ×ˢ Ici 0))ᶜ := by
  rw [← Ioi_union_left, prod_union, image_union, compl_union]
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
    exact ⟨x, ⟨hx, (h.mem_image_iff h₁ h₂ hx).not.1 hx'⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (h.mem_image_iff h₁ h₂ hx).not.2 hx'⟩

/-- The handlebodies meet in the surface. -/
theorem inter_eq (h₁ : Injective k₁) (h₂ : Injective k₂) :
    u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ ∩ v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ =
      range fun p => u (k₁ (p, 0)) := by
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hx'⟩
    obtain ⟨⟨p, t⟩, ⟨-, rfl⟩, rfl⟩ := (h.mem_image_iff h₁ h₂ hx).1 hx'
    exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    have hx := (mem_compl_image_Ioi_iff h₁ p 0).2 le_rfl
    exact ⟨⟨_, hx, rfl⟩, (h.mem_image_iff h₁ h₂ hx).2 ⟨(p, 0), ⟨trivial, rfl⟩, rfl⟩⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {a b : Fin d → Circle → S} {z : S}
  {w₁ : ∀ y : V₁, TangentSpace (𝓡 3) y} {w₂ : ∀ y : V₂, TangentSpace (𝓡 3) y}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {c₁ : Option (Fin d) → V₁} {c₂ : Option (Fin d) → V₂}
  {e₁ : Option (Fin d) → OpenPartialHomeomorph V₁ (EuclideanSpace ℝ (Fin 3))}
  {e₂ : Option (Fin d) → OpenPartialHomeomorph V₂ (EuclideanSpace ℝ (Fin 3))}
  (h₁ : IsOpenHandlebody oS oV₁ a k₁) (hw₁ : IsHandlebodyField a z k₁ w₁ c₁ e₁)
include h₁ hw₁

/-- The trajectories through the surface are those of the first handlebody. -/
theorem setOf_isMIntegralCurve_eq [T2Space M] (h₂ : Injective k₂)
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hw : ∀ y, w (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w₁ y)) (l : Filter ℝ) (q₀ : M) :
    {q ∈ u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ ∩ v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ | ∃ γ : ℝ → M,
        IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ l (𝓝 q₀)} =
      (fun p => u (k₁ (p, 0))) '' {p | Tendsto (fun t => u (k₁ (p, t))) l (𝓝 q₀)} := by
  have hγ : ∀ p, IsMIntegralCurve (fun t => u (k₁ (p, t))) w := fun p t => by
    have h3 := hw₁.hasMFDerivAt_end h₁ h.isLocalDiffeomorph_fst p t
    rwa [← hw] at h3
  rw [h.inter_eq h₁.injective h₂]
  ext q
  constructor
  · rintro ⟨⟨p, rfl⟩, γ, h3, h4, h5⟩
    obtain rfl := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (hs.of_le (by simp)) h3 (hγ p)
      h4
    exact ⟨p, h5, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, rfl⟩, _, hγ p, rfl, hp⟩

variable (h₂ : IsOpenHandlebody oS oV₂ b k₂) (hw₂ : IsHandlebodyField b z k₂ w₂ c₂ e₂)
include h₂ hw₂

/-- The fields of the handlebodies fit together. -/
theorem exists_field : ∃ w : ∀ q : M, TangentSpace (𝓡 3) q,
    (∀ y, w (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w₁ y)) ∧
      ∀ y, w (v y) = -mfderiv (𝓡 3) (𝓡 3) v y (w₂ y) := by
  refine h.exists_desc (X := EuclideanSpace ℝ (Fin 3)) fun p t => ?_
  have h₃ := hw₁.hasMFDerivAt_end h₁ h.isLocalDiffeomorph_fst p t
  have h₄ := (hw₂.hasMFDerivAt_end h₂ h.isLocalDiffeomorph_snd p (-t)).comp t
    (hasDerivAt_neg t).hasFDerivAt.hasMFDerivAt
  let A : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) u (k₁ (p, t)) (w₁ (k₁ (p, t)))
  let B : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) v (k₂ (p, -t)) (w₂ (k₂ (p, -t)))
  have h₅ : (1 : ℝ) • A = ((1 : ℝ) • (-1 : ℝ)) • B :=
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hasMFDerivAt_unique h₃ (h₄.congr_of_eventuallyEq (.of_forall (h.apply_end p))))
  rwa [one_smul, one_smul, neg_one_smul] at h₅

/-- The heights of the handlebodies fit together near the surface. -/
theorem exists_height (hw : ∀ y, w (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w₁ y))
    (hw' : ∀ y, w (v y) = -mfderiv (𝓡 3) (𝓡 3) v y (w₂ y)) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q))) ∧
      (∀ p, f (u (k₁ (p, 0))) = 0) ∧ (∀ y ∉ k₁ '' (univ ×ˢ Ici 0), f (u y) < 0) ∧
      ∀ y ∉ k₂ '' (univ ×ˢ Ici 0), 0 < f (v y) := by
  classical
  obtain ⟨g₁, hg₁, hpos₁, hend₁, hlow₁⟩ := hw₁.exists_height
  obtain ⟨g₂, hg₂, hpos₂, hend₂, hlow₂⟩ := hw₂.exists_height
  have : Nonempty V₁ := ⟨c₁ none⟩
  have : Nonempty V₂ := ⟨c₂ none⟩
  let f : M → ℝ := fun q =>
    if q ∈ u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ then g₁ (invFun u q) else -g₂ (invFun v q)
  have hiu := leftInverse_invFun h.injective_fst
  have hiv := leftInverse_invFun h.injective_snd
  have hf₁ : ∀ y ∉ k₁ '' (univ ×ˢ Ici 1), f (u y) = g₁ y := by
    intro y hy
    by_cases hy' : y ∈ (k₁ '' (univ ×ˢ Ioi 0))ᶜ
    · exact (if_pos (mem_image_of_mem u hy')).trans (congrArg g₁ (hiu y))
    · refine (if_neg (h.injective_fst.mem_set_image.not.2 hy')).trans ?_
      obtain ⟨⟨p, t⟩, ht, rfl⟩ := not_not.1 hy'
      have ht' : t < 1 := not_le.1 fun ht' => hy ⟨(p, t), ⟨trivial, ht'⟩, rfl⟩
      have ht : 0 < t := ht.2
      rw [h.apply_end, hiv, hend₁ p t (by linarith), hend₂ p _ (by linarith), neg_neg]
  have hf₂ : ∀ y ∉ k₂ '' (univ ×ˢ Ici 1), f (v y) = -g₂ y := by
    intro y hy
    by_cases hy' : v y ∈ u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ
    · refine (if_pos hy').trans ?_
      obtain ⟨x, hx, hxy⟩ := hy'
      obtain ⟨p, t, rfl, rfl⟩ := h.exists_end x y hxy
      have ht := (mem_compl_image_Ioi_iff h₁.injective p t).1 hx
      have ht' : -t < 1 := not_le.1 fun ht' => hy ⟨(p, -t), ⟨trivial, ht'⟩, rfl⟩
      rw [← hxy, hiu, hend₁ p t (by linarith), hend₂ p _ (by linarith), neg_neg]
    · exact (if_neg hy').trans (congrArg (fun y => -g₂ y) (hiv y))
  have hc₁ := isClosed_image_Ici_one h₁
  have hc₂ := isClosed_image_Ici_one h₂
  have hcov : ∀ q, (∃ y ∉ k₁ '' (univ ×ˢ Ici 1), u y = q) ∨
      ∃ y ∉ k₂ '' (univ ×ˢ Ici 1), v y = q := fun q => by
    have h1 : univ ×ˢ Ici 1 ⊆ (univ ×ˢ Ioi 0 : Set (S × ℝ)) :=
      prod_mono_right (Ici_subset_Ioi.2 one_pos)
    exact (h.union_eq_univ h₁.injective h₂.injective).ge (mem_univ q) |>.imp
      (fun ⟨y, hy, hq⟩ => ⟨y, fun hy' => hy (image_mono h1 hy'), hq⟩)
      fun ⟨y, hy, hq⟩ => ⟨y, fun hy' => hy (image_mono h1 hy'), hq⟩
  have hd₁ : ∀ y ∉ k₁ '' (univ ×ˢ Ici 1), _ := fun y hy => contMDiffAt_and_mfderiv_eq
    h.isLocalDiffeomorph_fst hg₁ ((hc₁.isOpen_compl.eventually_mem hy).mono hf₁)
  have hd₂ : ∀ y ∉ k₂ '' (univ ×ˢ Ici 1), _ := fun y hy => contMDiffAt_and_mfderiv_eq
    h.isLocalDiffeomorph_snd hg₂.neg ((hc₂.isOpen_compl.eventually_mem hy).mono hf₂)
  have h0 : univ ×ˢ Ici 1 ⊆ (univ ×ˢ Ici 0 : Set (S × ℝ)) :=
    prod_mono_right (Ici_subset_Ici.2 zero_le_one)
  refine ⟨f, fun q => ?_, fun q hq => ?_, fun p => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hcov q
    · exact (hd₁ y hy).1
    · exact (hd₂ y hy).1
  · obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hcov q
    · rw [hw, (hd₁ y hy).2]
      exact hpos₁ y fun h₀ => hq (by rw [hw, h₀, map_zero])
    · have h3 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -g₂ y) y = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g₂ y :=
        mfderiv_neg
      rw [hw', ← map_neg, (hd₂ y hy).2, h3]
      refine (hpos₂ y fun h₀ => hq ?_).trans_eq
        ((congrArg Neg.neg (map_neg _ _)).trans (neg_neg _)).symm
      rw [hw', h₀, map_zero, neg_zero]
  · rw [hf₁ _ (by rw [h₁.injective.mem_set_image]; simp), hend₁ p 0 (by norm_num)]
  · rw [hf₁ y fun hy' => hy (image_mono h0 hy')]
    exact lt_zero_of_notMem hend₁ hlow₁ hy
  · rw [hf₂ y fun hy' => hy (image_mono h0 hy'), neg_pos]
    exact lt_zero_of_notMem hend₂ hlow₂ hy

omit h h₁ hw₁ h₂ hw₂ in
/-- **The field of a union.**  The field of the first handlebody and the opposite of the field of
the second are a field compatible with the diagram of the union. -/
theorem exists_isCompatibleField [T2Space M] (h : IsHandlebodyUnion k₁ k₂ oV₁ oV₂ o u v)
    (h₁ : IsOpenHandlebody oS oV₁ a k₁) (h₂ : IsOpenHandlebody oS oV₂ b k₂)
    (hw₁ : IsHandlebodyField a z k₁ w₁ c₁ e₁) (hw₂ : IsHandlebodyField b z k₂ w₂ c₂ e₂) :
    ∃ w : ∀ q : M, TangentSpace (𝓡 3) q,
      IsCompatibleField (u '' (k₁ '' (univ ×ˢ Ioi 0))ᶜ) (v '' (k₂ '' (univ ×ˢ Ioi 0))ᶜ)
        (fun i => (fun p => u (k₁ (p, 0))) ∘ a i) (fun i => (fun p => u (k₁ (p, 0))) ∘ b i) w ∧
        (∀ y, w (u y) = mfderiv (𝓡 3) (𝓡 3) u y (w₁ y)) ∧
        ∀ y, w (v y) = -mfderiv (𝓡 3) (𝓡 3) v y (w₂ y) := by
  obtain ⟨w, hw, hw'⟩ := h.exists_field h₁ hw₁ h₂ hw₂
  obtain ⟨f, hf, hpos, hf₀, hf₁, hf₂⟩ := h.exists_height h₁ hw₁ h₂ hw₂ hw hw'
  have hn : ∀ y, w (v y) = mfderiv (𝓡 3) (𝓡 3) v y (-w₂ y) := fun y =>
    (hw' y).trans (map_neg _ _).symm
  have hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M) := by
    intro q
    obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := h.exists_eq q
    · exact contMDiffAt_of_mfderiv_eq h.isLocalDiffeomorph_fst hw₁.contMDiff hw y
    · exact contMDiffAt_of_mfderiv_eq h.isLocalDiffeomorph_snd
        (ContMDiff.neg_section hw₂.contMDiff) hn y
  have hz₁ : ∀ y, w (u y) = 0 ↔ y ∈ range c₁ := fun y => by
    rw [hw, map_eq_zero_iff _ ((h.isLocalDiffeomorph_fst y).bijective_mfderiv (by simp)).1,
      hw₁.eq_zero_iff]
  have hz₂ : ∀ y, w (v y) = 0 ↔ y ∈ range c₂ := fun y => by
    rw [hw', neg_eq_zero, map_eq_zero_iff _ ((h.isLocalDiffeomorph_snd y).bijective_mfderiv
      (by simp)).1, hw₂.eq_zero_iff]
  have hr₁ : insert (u (c₁ none)) (range fun i => u (c₁ (some i))) = range (u ∘ c₁) :=
    (Option.range_eq (u ∘ c₁)).symm
  have hr₂ : insert (v (c₂ none)) (range fun i => v (c₂ (some i))) = range (v ∘ c₂) :=
    (Option.range_eq (v ∘ c₂)).symm
  have hc₁ : ∀ i, HasStandardZero w (u (c₁ i)) (i.elim 0 fun _ => 1) := fun i =>
    hasStandardZero_of_mfderiv_eq h.isLocalDiffeomorph_fst hw (hw₁.isRayChart i).hasStandardZero
  have hc₂ : ∀ i, HasStandardZero w (v (c₂ i)) (3 - i.elim 0 fun _ => 1) := fun i =>
    hasStandardZero_of_mfderiv_eq h.isLocalDiffeomorph_snd hn
      (HasStandardZero.neg (by cases i <;> simp) (hw₂.isRayChart i).hasStandardZero)
  refine ⟨w, ⟨hs, u (c₁ none), v (c₂ none), fun i => u (c₁ (some i)), fun i => v (c₂ (some i)), f,
    0, ?_, ?_, ?_, ?_, ?_, ?_, fun q => ?_, ⟨hc₁ none, fun i => hc₁ (some i), fun i => hc₂ (some i),
      hc₂ none⟩, hf, hpos, ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun i => ?_,
    fun i => ?_⟩, hw, hw'⟩
  · rw [hr₁, h.sdiff_eq h₁.injective h₂.injective]
    rintro _ ⟨i, rfl⟩
    exact ⟨c₁ i, fun hi => hw₁.zero_notMem_range h₁ i (image_subset_range _ _ hi), rfl⟩
  · rw [hr₂, h.symm.sdiff_eq h₂.injective h₁.injective]
    rintro _ ⟨i, rfl⟩
    exact ⟨c₂ i, fun hi => hw₂.zero_notMem_range h₂ i (image_subset_range _ _ hi), rfl⟩
  · exact h.injective_fst.comp (hw₁.injective_zero.comp (Option.some_injective _))
  · exact h.injective_snd.comp (hw₂.injective_zero.comp (Option.some_injective _))
  · rintro ⟨i, hi⟩
    exact Option.some_ne_none i (hw₁.injective_zero (h.injective_fst hi))
  · rintro ⟨i, hi⟩
    exact Option.some_ne_none i (hw₂.injective_zero (h.injective_snd hi))
  · rw [hr₁, hr₂]
    refine ⟨fun hq => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := h.exists_eq q
      · exact .inl (range_comp u c₁ ▸ mem_image_of_mem u ((hz₁ y).1 hq))
      · exact .inr (range_comp v c₂ ▸ mem_image_of_mem v ((hz₂ y).1 hq))
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (hz₁ _).2 ⟨i, rfl⟩
      · exact (hz₂ _).2 ⟨i, rfl⟩
  · rw [h.inter_eq h₁.injective h₂.injective] at hq
    obtain ⟨p, rfl⟩ := hq
    exact hf₀ p
  · rw [h.sdiff_eq h₁.injective h₂.injective] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    exact hf₁ y hy
  · rw [h.symm.sdiff_eq h₂.injective h₁.injective] at hq
    obtain ⟨y, hy, rfl⟩ := hq
    exact hf₂ y hy
  · rw [h.setOf_isMIntegralCurve_eq h₁ hw₁ h₂.injective hs hw, range_comp]
    refine congrArg _ (ext fun p => ?_)
    change _ ↔ Tendsto (u ∘ fun t => k₁ (p, t)) atBot (𝓝 (u (c₁ (some i))))
    rw [← h.isEmbedding.tendsto_nhds_iff]
    exact ⟨(hw₁.isRayChart (some i)).tendsto_end, hw₁.mem_range_of_tendsto i p⟩
  · rw [h.setOf_isMIntegralCurve_eq h₁ hw₁ h₂.injective hs hw, range_comp]
    refine congrArg _ (ext fun p => ?_)
    simp only [h.apply_end]
    change _ ↔ Tendsto (fun t => (v ∘ fun t => k₂ (p, t)) (-t)) atTop (𝓝 (v (c₂ (some i))))
    rw [tendsto_comp_neg_atTop_iff, ← h.symm.isEmbedding.tendsto_nhds_iff]
    exact ⟨(hw₂.isRayChart (some i)).tendsto_end, hw₂.mem_range_of_tendsto i p⟩

end IsHandlebodyUnion

end Manifold3
