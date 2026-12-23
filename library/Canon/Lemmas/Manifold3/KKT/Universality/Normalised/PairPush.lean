/-
Two-forms on pairs carried to the result of a surgery.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.NewTorus

/-!
# Pairs of points off the cores

A two-form on the pairs of points off the cores is carried to the pairs of points in their image.
It is there smooth and closed where the form is, and antisymmetric where the form is.

## Main definitions and results

* `Manifold.pullback_swap_apply_pair`: the exchange of the points on pairs of vectors.
* `Manifold3.ParallelGluing.pushPairs`, `pushPairs_pair`, `isSmoothFormOn_pushPairs`,
  `extDeriv_pushPairs`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The exchange of the points on pairs of vectors. -/
theorem pullback_swap_apply_pair (η : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ)
    (x y : M) (a b a' b' : E) :
    pullback (I.prod I) (I.prod I) Prod.swap η (x, y) ![(a, b), (a', b')] =
      η (y, x) ![(b, a), (b', a')] := by
  have h : mfderiv (I.prod I) (I.prod I) (Prod.swap : M × M → M × M) (x, y) =
      (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E) :=
    ((hasMFDerivAt_snd (I := I) (I' := I) (x, y)).prodMk
      (hasMFDerivAt_fst (I := I) (I' := I) (x, y))).mfderiv
  rw [pullback_apply, h]
  exact congrArg (η (y, x)) (funext fun i => by fin_cases i <;> rfl)

/-- Two-forms on pairs agree at a point if they agree on pairs of vectors. -/
theorem ext_pairs {x y : M} {η η' : TangentSpace (I.prod I) (x, y) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ a b a' b' : E, η ![(a, b), (a', b')] = η' ![(a, b), (a', b')]) : η = η' :=
  ContinuousAlternatingMap.ext fun v => by
    rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl]
    exact h (show E × E from v 0).1 (show E × E from v 0).2 (show E × E from v 1).1
      (show E × E from v 1).2

end Manifold

namespace Manifold3.ParallelGluing

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)
/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace E₃ N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)
  {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {W : Set (M × M)}

/-- The forms on the pairs carried to the result of the surgery. -/
def pushPairs (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) :
    (p : N × N) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ :=
  descendForm I₂ I₂ (Prod.map G.map G.map) ((coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ) α

/-- The derivative of the map of pairs. -/
theorem mfderiv_prodMap_map {p : M × M} (hp : p ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ)
    (a b : E₃) :
    mfderiv I₂ I₂ (Prod.map G.map G.map) p (a, b) =
      ((mfderiv (𝓡 3) (𝓡 3) G.map p.1 a, mfderiv (𝓡 3) (𝓡 3) G.map p.2 b) : E₃ × E₃) := by
  have h : HasMFDerivAt I₂ I₂ (Prod.map G.map G.map) p _ :=
    (((G.contMDiffAt_map hp.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) p)).prodMk
    (((G.contMDiffAt_map hp.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) p))
  rw [h.mfderiv]
  rfl

/-- The map of pairs is smooth off the cores. -/
theorem contMDiffAt_prodMap_map {p : M × M} (hp : p ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ) :
    ContMDiffAt I₂ I₂ ∞ (Prod.map G.map G.map) p :=
  (G.contMDiffAt_map hp.1).prodMap' (G.contMDiffAt_map hp.2)

/-- Off the cores the map of pairs is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_map {p : M × M}
    (hp : p ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ) :
    IsLocalDiffeomorphAt I₂ I₂ ∞ (Prod.map G.map G.map) p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem ((G.isClosed_cores.isOpen_compl.prod
      G.isClosed_cores.isOpen_compl).mem_nhds hp) fun q hq => G.contMDiffAt_prodMap_map hq) ?_
  set D : E₃ × E₃ →L[ℝ] E₃ × E₃ := mfderiv I₂ I₂ (Prod.map G.map G.map) p
  have hD : ∀ v, D v = (mfderiv (𝓡 3) (𝓡 3) G.map p.1 v.1, mfderiv (𝓡 3) (𝓡 3) G.map p.2 v.2) :=
    fun v => G.mfderiv_prodMap_map hp v.1 v.2
  show Bijective D
  rw [funext hD]
  exact (G.bijective_mfderiv_map hp.1).prodMap (G.bijective_mfderiv_map hp.2)

/-- Every form on the pairs descends. -/
theorem isDescending_prodMap_map (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ)
    {D : Set (M × M)} (hD : D ⊆ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ) :
    IsDescending I₂ I₂ (Prod.map G.map G.map) D α := by
  intro x hx x' hx' e v w hvw
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain rfl : x = x' :=
    Prod.ext (G.injOn_map (hD hx).1 (hD hx').1 e1) (G.injOn_map (hD hx).2 (hD hx').2 e2)
  rw [show v = w from funext fun j =>
    (bijective_mfderiv_of_isLocalDiffeomorphAt (G.isLocalDiffeomorphAt_prodMap_map (hD hx))).1
      (hvw j)]

/-- The pull-back of the form carried over is the form. -/
theorem pullback_pushPairs {p : M × M} (hp : p ∈ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ) :
    pullback I₂ I₂ (Prod.map G.map G.map) (G.pushPairs α) p = α p :=
  pullback_descendForm (fun _ hq => G.isLocalDiffeomorphAt_prodMap_map hq)
    (G.isDescending_prodMap_map α subset_rfl) hp

/-- The values of the form carried over on pairs of vectors. -/
theorem pushPairs_pair {x y : M} (hx : x ∉ coresOn κ I) (hy : y ∉ coresOn κ I)
    (a b a' b' : E₃) :
    G.pushPairs α (G.map x, G.map y)
      ![(mfderiv (𝓡 3) (𝓡 3) G.map x a, mfderiv (𝓡 3) (𝓡 3) G.map y b),
        (mfderiv (𝓡 3) (𝓡 3) G.map x a', mfderiv (𝓡 3) (𝓡 3) G.map y b')] =
      α (x, y) ![(a, b), (a', b')] := by
  rw [← G.pullback_pushPairs (α := α) (p := (x, y)) ⟨hx, hy⟩, pullback_apply]
  refine congrArg (G.pushPairs α (G.map x, G.map y)) (funext fun i => ?_)
  fin_cases i <;> exact (G.mfderiv_prodMap_map (p := (x, y)) ⟨hx, hy⟩ _ _).symm

/-- The image of an open set of pairs is open. -/
theorem isOpen_image_prodMap_map (hW : IsOpen W)
    (hWc : W ⊆ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ) : IsOpen (Prod.map G.map G.map '' W) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have hl := G.isLocalDiffeomorphAt_prodMap_map (hWc hx)
  let g := hl.localInverse
  refine mem_of_superset ((hl.localInverse_contMDiffOn.continuousOn.isOpen_inter_preimage
    g.open_source hW).mem_nhds ⟨hl.localInverse_mem_source, ?_⟩) fun z hz =>
      ⟨g z, hz.2, hl.localInverse_right_inv hz.1⟩
  rw [mem_preimage, hl.localInverse_left_inv hl.localInverse_mem_target]
  exact hx

/-- The form carried over is smooth on the image of a set on which the form is. -/
theorem isSmoothFormOn_pushPairs (hW : IsOpen W) (hWc : W ⊆ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ)
    (hα : IsSmoothFormOn I₂ W α) :
    IsSmoothFormOn I₂ (Prod.map G.map G.map '' W) (G.pushPairs α) := by
  refine (hα.descendForm hW (fun z hz => G.isLocalDiffeomorphAt_prodMap_map (hWc hz))
    (G.isDescending_prodMap_map α hWc)).congr (G.isOpen_image_prodMap_map hW hWc) fun y hy => ?_
  refine eqOn_image_of_pullback_eqOn (fun z hz => G.isLocalDiffeomorphAt_prodMap_map (hWc hz))
    (fun z hz => ?_) hy
  rw [G.pullback_pushPairs (hWc hz), pullback_descendForm
    (fun z hz => G.isLocalDiffeomorphAt_prodMap_map (hWc hz))
    (G.isDescending_prodMap_map α hWc) hz]

/-- The form carried over is closed where the form is. -/
theorem extDeriv_pushPairs (hW : IsOpen W) (hWc : W ⊆ (coresOn κ I)ᶜ ×ˢ (coresOn κ I)ᶜ)
    (hα : IsSmoothFormOn I₂ W α) {p : M × M} (hp : p ∈ W) (hd : extDeriv I₂ α p = 0) :
    extDeriv I₂ (G.pushPairs α) (Prod.map G.map G.map p) = 0 := by
  refine eqOn_image_of_pullback_eqOn (η' := 0) (D := {p}) (fun z hz =>
    G.isLocalDiffeomorphAt_prodMap_map (hWc ((show z = p from hz) ▸ hp))) (fun z hz => ?_)
    ⟨p, rfl, rfl⟩
  obtain rfl : z = p := hz
  rw [← (G.isSmoothFormOn_pushPairs hW hWc hα).extDeriv_pullback hW
    (fun z hz => G.contMDiffAt_prodMap_map (hWc hz)) (mapsTo_image _ _) hp,
    extDeriv_congr_of_eqOn hW (fun z hz => G.pullback_pushPairs (hWc hz)) hp, hd]
  exact ContinuousAlternatingMap.ext fun v => rfl

/-- The form carried over changes sign with the exchange where the form does. -/
theorem pushPairs_swap {x y : M} (hx : x ∉ coresOn κ I) (hy : y ∉ coresOn κ I)
    (h : pullback I₂ I₂ Prod.swap α (x, y) = -α (x, y)) :
    pullback I₂ I₂ Prod.swap (G.pushPairs α) (G.map x, G.map y) =
      -G.pushPairs α (G.map x, G.map y) := by
  refine ext_pairs fun a b a' b' => ?_
  obtain ⟨a, rfl⟩ := (G.bijective_mfderiv_map hx).2 a
  obtain ⟨b, rfl⟩ := (G.bijective_mfderiv_map hy).2 b
  obtain ⟨a', rfl⟩ := (G.bijective_mfderiv_map hx).2 a'
  obtain ⟨b', rfl⟩ := (G.bijective_mfderiv_map hy).2 b'
  have h' := congrArg (fun A : TangentSpace I₂ (x, y) [⋀^Fin 2]→L[ℝ] ℝ =>
    A ![(a, b), (a', b')]) h
  refine (pullback_swap_apply_pair _ _ _ _ _ _ _).trans ?_
  refine (G.pushPairs_pair hy hx b a b' a').trans ?_
  refine ((pullback_swap_apply_pair α x y a b a' b').symm.trans h').trans ?_
  exact congrArg Neg.neg (G.pushPairs_pair hx hy a b a' b').symm

end Manifold3.ParallelGluing

end
