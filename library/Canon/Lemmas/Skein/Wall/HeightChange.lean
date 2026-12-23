/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.EndHeight
import Canon.Lemmas.Skein.Wall.WallHeights

/-!
# Changes of heights which fix the heights over the boundary

A *change of heights over the surface* (`Skein.KRel.IsFibreHeightChange`) is a smooth function
`φ x z` of a point `x` of the surface `S` and a height `z`, increasing in `z` with positive
derivative, with `φ x z = z` for the points `x` of the boundary.  The map
`Skein.KRel.heightMap φ : (x, z) ↦ (x, φ x z)` of the thickened surface moves the points along
the vertical lines, keeps the order of the heights over every point, and does not move the ends
of a tangle.  It carries germs of tangles to germs of tangles and does not change the shadows
of the cores: transversality to a wall is kept, and only the order of the heights of the wall
points can change.

## Main definitions and results

* `Skein.KRel.IsFibreHeightChange I φ`, `Skein.KRel.heightMap φ`.
* `Skein.KRel.isFibreHeightChange_id`, `Skein.KRel.IsFibreHeightChange.comp`: the identity and
  compositions.
* `Skein.KRel.IsFibreHeightChange.isTangleGerm`,
  `Skein.KRel.IsTangleGermFamily.heightMap`: germs and families of germs under changes of
  heights.
* `Skein.KRel.IsCoreTransverse.comp_of_fst_eq`, `Skein.KRel.IsCoreTransverse.heightMap`: cores
  transverse to a wall stay transverse.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

variable (I) in
/-- The function `φ` is a *change of heights over the surface* `S`: `φ x z` is smooth in the
point `x` of the surface and the height `z` together, increasing in `z` with positive
derivative, and `φ x z = z` for the points `x` of the boundary of the surface. -/
structure IsFibreHeightChange (φ : S → ℝ → ℝ) : Prop where
  /-- The new height is a smooth function of the point and the height. -/
  contMDiff : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : S × ℝ => φ q.1 q.2
  /-- The new height increases with the height. -/
  deriv_pos : ∀ x z, 0 < deriv (φ x) z
  /-- The heights over the boundary do not change. -/
  apply_of_mem_boundary : ∀ x ∈ I.boundary S, ∀ z, φ x z = z

/-- The map `(x, z) ↦ (x, φ x z)` of the thickened surface. -/
def heightMap (φ : S → ℝ → ℝ) (p : S × ℝ) : S × ℝ :=
  (p.1, φ p.1 p.2)

omit [TopologicalSpace S] in
@[simp]
theorem heightMap_fst (φ : S → ℝ → ℝ) (p : S × ℝ) : (heightMap φ p).1 = p.1 :=
  rfl

omit [TopologicalSpace S] in
@[simp]
theorem heightMap_snd (φ : S → ℝ → ℝ) (p : S × ℝ) : (heightMap φ p).2 = φ p.1 p.2 :=
  rfl

omit [TopologicalSpace S] in
/-- The cores of the image of a germ under a change of heights are the images of the cores. -/
theorem core_heightMap (φ : S → ℝ → ℝ) {n m : ℕ} (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) (s : ℝ) :
    core (fun i q => heightMap φ (c i q)) (fun j q => heightMap φ (a j q)) k s =
      heightMap φ (core c a k s) :=
  core_comp (heightMap φ) c a k s

/-- The heights themselves are a change of heights. -/
theorem isFibreHeightChange_id : IsFibreHeightChange I fun (_ : S) (z : ℝ) => z :=
  ⟨contMDiff_snd, fun _ z => by simp, fun _ _ _ => rfl⟩

namespace IsFibreHeightChange

variable {φ φ' : S → ℝ → ℝ}

omit [TopologicalSpace S] [ChartedSpace H S] in
/-- A function of the height with positive derivative is differentiable. -/
private theorem differentiableAt_of_pos {g : ℝ → ℝ} {z : ℝ} (h : 0 < deriv g z) :
    DifferentiableAt ℝ g z :=
  differentiableAt_of_deriv_ne_zero h.ne'

/-- A change of heights is strictly increasing over every point. -/
theorem strictMono (h : IsFibreHeightChange I φ) (x : S) : StrictMono (φ x) :=
  strictMono_of_deriv_pos (h.deriv_pos x)

/-- The composition of two changes of heights is a change of heights. -/
theorem comp (h' : IsFibreHeightChange I φ') (h : IsFibreHeightChange I φ) :
    IsFibreHeightChange I fun x z => φ' x (φ x z) := by
  refine ⟨?_, fun x z => ?_, fun x hx z => ?_⟩
  · exact h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  · have h1 : (fun z => φ' x (φ x z)) = φ' x ∘ φ x := rfl
    rw [h1, deriv_comp z (differentiableAt_of_pos (h'.deriv_pos x _))
      (differentiableAt_of_pos (h.deriv_pos x z))]
    exact mul_pos (h'.deriv_pos x _) (h.deriv_pos x z)
  · rw [h.apply_of_mem_boundary x hx, h'.apply_of_mem_boundary x hx]

/-- A change of heights carries a germ of a tangle with ends over the boundary to a germ of a
tangle. -/
theorem isTangleGerm (h : IsFibreHeightChange I φ) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I (I.boundary S) c a) :
    IsTangleGerm I (I.boundary S) (fun i q => heightMap φ (c i q))
      fun j q => heightMap φ (a j q) := by
  refine hg.comp_heightChange h.contMDiff h.deriv_pos fun j j' t ht t' ht' hcomp hh => ?_
  rw [h.apply_of_mem_boundary _ (hg.end_vertical j t ht 0).2,
    h.apply_of_mem_boundary _ (hg.end_vertical j' t' ht' 0).2] at hh
  exact hg.end_height j j' t ht t' ht' hcomp hh

end IsFibreHeightChange

/-- A smooth family of changes of heights carries a family of germs of tangles with ends over
the boundary to a family of germs of tangles. -/
theorem IsTangleGermFamily.heightMap {n m : ℕ} {C : ℝ → Fin n → ℝ × ℝ → S × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleGermFamily I (I.boundary S) C A)
    {f : ℝ → S → ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => f q.1 q.2.1 q.2.2)
    (hu : ∀ u ∈ Icc (0 : ℝ) 1, IsFibreHeightChange I (f u)) :
    IsTangleGermFamily I (I.boundary S) (fun u i q => heightMap (f u) (C u i q))
      fun u j q => heightMap (f u) (A u j q) := by
  refine ⟨fun i => ?_, fun j => ?_, fun u hu' => (hu u hu').isTangleGerm (h.isTangleGerm hu')⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
        fun q : ℝ × ℝ × ℝ => (q.1, C q.1 i q.2) :=
      contDiff_fst.contMDiff.prodMk (h.contMDiff i)
    exact (contMDiff_fst.comp (h.contMDiff i)).prodMk (hf.comp h1)
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, A q.1 j q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk (h.contMDiffOn j)
    exact (contMDiff_fst.comp_contMDiffOn (h.contMDiffOn j)).prodMk (hf.comp_contMDiffOn h1)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- Cores which cross the wall transversally still do after a map of the thickened surface
which moves the points along the vertical lines only: the shadows of the cores do not change. -/
theorem IsCoreTransverse.comp_of_fst_eq {o : Manifold.Orientation I S} {W : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsCoreTransverse o W c a)
    {Ψ : S × ℝ → S × ℝ} (hΨ : ∀ x, (Ψ x).1 = x.1) :
    IsCoreTransverse o W (fun i q => Ψ (c i q)) fun j q => Ψ (a j q) := by
  intro e ψ hψ k s hs hsrc h0
  have hcore : ∀ s', (core (fun i q => Ψ (c i q)) (fun j q => Ψ (a j q)) k s').1 =
      (core c a k s').1 := by
    intro s'
    rcases k with i | j <;> exact hΨ _
  simp only [hcore] at hsrc h0 ⊢
  exact h e ψ hψ k s hs hsrc h0

/-- Cores which cross the wall transversally still do after a change of heights. -/
theorem IsCoreTransverse.heightMap {o : Manifold.Orientation I S} {W : Set S} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsCoreTransverse o W c a)
    (φ : S → ℝ → ℝ) :
    IsCoreTransverse o W (fun i q => heightMap φ (c i q)) fun j q => heightMap φ (a j q) :=
  h.comp_of_fst_eq fun _ => rfl

end Skein.KRel
