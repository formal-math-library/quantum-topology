/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Ambient
import Canon.Lemmas.Skein.Wall.HeightOrder
import Canon.Skein.TangleLift

/-!
# Parametrisations of boundary tangles under changes of heights

A change of heights over the surface (`Skein.KRel.IsFibreHeightChange`) is the end of an interior
diffeotopy of the thickened surface: the straight line from the heights themselves to the new
heights.  So the map `Skein.KRel.heightMap φ` carries a parametrisation of a boundary tangle with
ends over the boundary of the surface to a parametrisation of a boundary tangle, with the same
ends, and a band which crosses a wall vertically and transversally still does so afterwards.

## Main results

* `Skein.KRel.IsFibreHeightChange.isInteriorDiffeotopy`: the straight line from the identity to a
  change of heights is an interior diffeotopy.
* `Skein.IsTangleParam.heightMap`, `Skein.IsTangleParam.bandEnds_heightMap`,
  `Skein.KRel.bandSystemSet_heightMap`: parametrisations of boundary tangles, their ends and
  their points under a change of heights.
* `Skein.IsVerticalCrossing.heightMap`: vertical transversal crossings of a wall.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-- The straight line from the heights themselves to a change of heights is an interior
diffeotopy of the thickened surface: at the time `u` the point `(x, z)` goes to
`(x, (1 - u) z + u φ x z)`. -/
theorem IsFibreHeightChange.isInteriorDiffeotopy {φ : S → ℝ → ℝ}
    (hφ : IsFibreHeightChange I φ) :
    IsInteriorDiffeotopy (I.prod 𝓘(ℝ, ℝ))
      fun (u : ℝ) => heightMap fun x z => (1 - u) * z + u * φ x z := by
  have hconv : ∀ u ∈ Icc (0 : ℝ) 1,
      IsFibreHeightChange I fun (x : S) (z : ℝ) => (1 - u) * z + u * φ x z :=
    fun u hu => isFibreHeightChange_id.convexCombination hφ hu.1 hu.2
  refine ⟨?_, ?_, fun u hu => ?_, fun u hu p => ?_, fun u hu p hne => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × S × ℝ => q.1 := contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × S × ℝ => q.2.2 := contMDiff_snd.comp contMDiff_snd
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × S × ℝ => φ q.2.1 q.2.2 := hφ.contMDiff.comp contMDiff_snd
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (((contMDiff_const.sub h1).mul h2).add (h1.mul h3))
  · funext p
    simp [heightMap]
  · exact injective_heightChange fun x => (hconv u hu).strictMono x
  · exact injective_mfderiv_heightChange (φ := fun x z => (1 - u) * z + u * φ x z)
      ((hconv u hu).contMDiff.mdifferentiableAt (by simp)) ((hconv u hu).deriv_pos p.1 p.2).ne'
  · have hp : p.1 ∉ I.boundary S := fun hb => hne (Prod.ext rfl (by
      show (1 - u) * p.2 + u * φ p.1 p.2 = p.2
      rw [hφ.apply_of_mem_boundary p.1 hb]
      ring))
    have key : ∀ q : S × ℝ, q.1 = p.1 → (I.prod 𝓘(ℝ, ℝ)).IsInteriorPoint q := by
      intro q hq
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact fun hb => hp (hq ▸ mem_boundary_prod_line_iff.1 hb)
    exact ⟨key p rfl, key _ rfl⟩

omit [TopologicalSpace S] in
/-- The points of the image of a system of bands under a change of heights. -/
theorem bandSystemSet_heightMap (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
    (φ : S → ℝ → ℝ) :
    bandSystemSet (fun i q => heightMap φ (c i q)) (fun j q => heightMap φ (a j q)) =
      heightMap φ '' bandSystemSet c a :=
  TangleStack.bandSystemSet_comp (heightMap φ) c a

end Skein.KRel

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n m : ℕ}

/-- A change of heights carries a parametrisation of a boundary tangle to a
parametrisation of a boundary tangle: it is the end of the interior diffeotopy
`Skein.KRel.IsFibreHeightChange.isInteriorDiffeotopy`. -/
theorem IsTangleParam.heightMap {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I (I.boundary S) c a) {φ : S → ℝ → ℝ}
    (hφ : KRel.IsFibreHeightChange I φ) :
    IsTangleParam I (I.boundary S) (fun i q => KRel.heightMap φ (c i q))
      (fun j q => KRel.heightMap φ (a j q)) := by
  have h1 := h.comp_diffeotopy hφ.isInteriorDiffeotopy (u := 1) ⟨zero_le_one, le_rfl⟩
  have e : (KRel.heightMap fun (x : S) (z : ℝ) => (1 - (1 : ℝ)) * z + 1 * φ x z) =
      KRel.heightMap φ := by
    funext p
    simp [KRel.heightMap]
  simp only [e] at h1
  exact h1

/-- A change of heights does not move the ends of a boundary tangle. -/
theorem IsTangleParam.bandEnds_heightMap {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I (I.boundary S) c a) {φ : S → ℝ → ℝ}
    (hφ : KRel.IsFibreHeightChange I φ) {Λ : Type*} (σ : Fin m → Bool → Λ) :
    bandEnds (fun j q => KRel.heightMap φ (a j q)) σ = bandEnds a σ := by
  have hfix : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      KRel.heightMap φ (a j (t, s)) = a j (t, s) := fun j t ht s hs =>
    Prod.ext rfl (hφ.apply_of_mem_boundary _ (h.2.1 j t ht s hs).1 _)
  funext l
  ext p
  simp only [bandEnds, mem_ofPred_eq]
  refine exists_congr fun j => exists_congr fun s => and_congr_right fun hs => ?_
  rw [hfix j 0 (Or.inl rfl) s hs, hfix j 1 (Or.inr rfl) s hs]

/-- A band which crosses the wall vertically and transversally does so after a
change of heights. -/
theorem IsVerticalCrossing.heightMap {W : Set S} {b : ℝ × ℝ → S × ℝ} {p : ℝ × ℝ}
    (h : IsVerticalCrossing I W b p) {φ : S → ℝ → ℝ} (hφ : KRel.IsFibreHeightChange I φ) :
    IsVerticalCrossing I W (fun q => KRel.heightMap φ (b q)) p := by
  refine ⟨fun s hs => h.1 s hs, fun s hs s' hs' hlt => ?_, h.2.2⟩
  show φ (b (p.1, s)).1 (b (p.1, s)).2 < φ (b (p.1, s')).1 (b (p.1, s')).2
  rw [h.1 s hs, h.1 s' hs']
  exact hφ.strictMono _ (h.2.1 hs hs' hlt)

end Skein
