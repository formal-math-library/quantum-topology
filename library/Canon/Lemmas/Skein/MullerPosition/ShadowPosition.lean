/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.EndFrame
import Canon.Lemmas.Skein.Wall.WallHeights

/-!
# Generic shadows of a germ of a tangle

The shadows of the cores of a germ of a tangle of a surface charted over the half-plane are
generic when they are immersed, when two of them meet at inner parameters only with independent
velocities, and when no three inner parameters have one shadow.  Where the shadow of a core
stands still its height moves, since the cores are immersed.

## Main definitions and results

* `Skein.KRel.innerDom k`: the inner parameters of the core `k`.
* `Skein.KRel.coreShadow c a k`, `Skein.KRel.shadowDeriv c a k`: the shadow of the core `k` and
  its velocity within the parameters of the core.
* `Skein.KRel.IsGenericShadows c a`: the condition.
* `Skein.KRel.IsTangleGerm.deriv_coreHeight_ne_zero`: the height moves where the shadow stands
  still.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} {n m : ℕ}

/-- The inner parameters of the core `k`: the line for a closed core, `(0, 1)` for an arc. -/
def innerDom : Fin n ⊕ Fin m → Set ℝ :=
  Sum.elim (fun _ => univ) (fun _ => Ioo 0 1)

/-- The shadow of the core `k` on the surface. -/
def coreShadow (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m)
    (s : ℝ) : S :=
  (core c a k s).1

/-- The inner parameters are parameters. -/
theorem innerDom_subset (k : Fin n ⊕ Fin m) : innerDom k ⊆ coreDom (n := n) (m := m) k := by
  cases k with
  | inl i => exact subset_rfl
  | inr j => exact Ioo_subset_Icc_self

/-- The inner parameters form an open set. -/
theorem isOpen_innerDom (k : Fin n ⊕ Fin m) : IsOpen (innerDom (n := n) (m := m) k) := by
  cases k with
  | inl i => exact isOpen_univ
  | inr j => exact isOpen_Ioo

/-- A parameter is inner or an end of an arc. -/
theorem mem_innerDom_or_exists {k : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) :
    s ∈ innerDom k ∨ ∃ j b, k = Sum.inr j ∧ s = fromEnd b 0 := by
  cases k with
  | inl i => exact Or.inl (mem_univ s)
  | inr j =>
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | h
    · exact Or.inr ⟨j, false, rfl, by simp⟩
    · exact Or.inr ⟨j, true, rfl, by simp⟩
    · exact Or.inl h

variable [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The velocity of the shadow of the core `k`, within the parameters of the core. -/
def shadowDeriv (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m)
    (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (coreShadow c a k) (coreDom (n := n) (m := m) k) s (1 : ℝ)

/-- The shadows of the cores are immersed, meet at inner parameters only transversally, and
have no triple point at inner parameters. -/
structure IsGenericShadows (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) : Prop where
  /-- The shadows are immersed. -/
  immersed : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, shadowDeriv c a k s ≠ 0
  /-- The velocities at a double point are independent. -/
  transverse : ∀ k k', ∀ s ∈ innerDom k, ∀ s' ∈ innerDom k',
    coreShadow c a k s = coreShadow c a k' s' → ¬SameParam k k' s s' →
      LinearIndependent ℝ ![shadowDeriv c a k s, shadowDeriv c a k' s']
  /-- There is no triple point. -/
  noTriple : ∀ k k' k'', ∀ s ∈ innerDom k, ∀ s' ∈ innerDom k', ∀ s'' ∈ innerDom k'',
    coreShadow c a k s = coreShadow c a k' s' → coreShadow c a k' s' = coreShadow c a k'' s'' →
      SameParam k k' s s' ∨ SameParam k' k'' s' s'' ∨ SameParam k k'' s s''

variable [IsManifold (𝓡∂ 2) ∞ S] {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A core of a germ of a tangle is smooth on its parameters. -/
theorem IsTangleGerm.contMDiffOn_coreCurve (hg : IsTangleGerm (𝓡∂ 2) X c a)
    (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (core c a k)
      (coreDom (n := n) (m := m) k) := by
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => (s, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  cases k with
  | inl i => exact ((hg.closed.1 i).comp hι).contMDiffOn
  | inr j => exact (hg.contMDiffOn j).comp hι.contMDiffOn fun s hs => ⟨hs, mem_univ _⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The shadow of a core is smooth on its parameters. -/
theorem IsTangleGerm.contMDiffOn_coreShadow (hg : IsTangleGerm (𝓡∂ 2) X c a)
    (k : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (coreShadow c a k) (coreDom (n := n) (m := m) k) :=
  contMDiff_fst.comp_contMDiffOn (hg.contMDiffOn_coreCurve k)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The height of a core is smooth on its parameters. -/
theorem IsTangleGerm.contDiffOn_coreHeight (hg : IsTangleGerm (𝓡∂ 2) X c a)
    (k : Fin n ⊕ Fin m) :
    ContDiffOn ℝ ∞ (fun s => (core c a k s).2) (coreDom (n := n) (m := m) k) :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (hg.contMDiffOn_coreCurve k))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Inner parameters lie over the interior. -/
theorem IsTangleGerm.notMem_boundary_of_mem_innerDom (hg : IsTangleGerm (𝓡∂ 2) X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ innerDom k) :
    coreShadow c a k s ∉ (𝓡∂ 2).boundary S := fun hb => by
  cases k with
  | inl i =>
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hg.closed.2.2.2.2 i s)) (TangleStack.mem_boundary_prod_real_iff.2 hb)
  | inr j =>
    rcases (hg.mem_boundary_iff j s (Ioo_subset_Icc_self hs) 0).1
      (TangleStack.mem_boundary_prod_real_iff.2 hb) with rfl | rfl
    · exact lt_irrefl _ hs.1
    · exact lt_irrefl _ hs.2

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A core is immersed: at a parameter where the velocity of its shadow vanishes its height
moves. -/
theorem IsTangleGerm.deriv_coreHeight_ne_zero (hg : IsTangleGerm (𝓡∂ 2) X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (h0 : shadowDeriv c a k s = 0) :
    derivWithin (fun s => (core c a k s).2) (coreDom (n := n) (m := m) k) s ≠ 0 := by
  intro h1
  set D : Set ℝ := coreDom (n := n) (m := m) k with hD
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) D s :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_coreDom k s hs)
  have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => (core c a k s).1) D s :=
    ((hg.contMDiffOn_coreShadow k) s hs).mdifferentiableWithinAt (by simp)
  have hd2 : DifferentiableWithinAt ℝ (fun s => (core c a k s).2) D s :=
    (hg.contDiffOn_coreHeight k).differentiableOn (by simp) s hs
  -- the velocity of the core vanishes
  have hvel : mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (core c a k) D s (1 : ℝ) = 0 := by
    show mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun s => ((core c a k s).1, (core c a k s).2)) D s (1 : ℝ) = 0
    rw [(hd1.hasMFDerivWithinAt.prodMk hd2.mdifferentiableWithinAt.hasMFDerivWithinAt
      ).mfderivWithin hu]
    refine Prod.ext h0 ?_
    show mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (core c a k s).2) D s (1 : ℝ) = (0 : ℝ)
    rw [mfderivWithin_eq_fderivWithin]
    exact h1
  -- but the germ is immersed along the core
  set g : ℝ × ℝ → S × ℝ := Sum.elim c a k with hgk
  have hg' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g (D ×ˢ univ) := by
    cases k with
    | inl i => exact (hg.closed.1 i).contMDiffOn
    | inr j => exact hg.contMDiffOn j
  have hinj : Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) g (D ×ˢ univ) (s, 0)) := by
    cases k with
    | inl i =>
      simp only [hD, coreDom_inl, univ_prod_univ, mfderivWithin_univ]
      exact hg.closed.2.2.1 i s
    | inr j => exact hg.injective_mfderivWithin j s hs
  have hcore : core c a k = g ∘ fun s => (s, (0 : ℝ)) := by cases k <;> rfl
  have hι : HasFDerivWithinAt (fun s : ℝ => (s, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) D s :=
    ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)).hasFDerivWithinAt
  have hc := HasMFDerivWithinAt.comp (f := fun s : ℝ => (s, (0 : ℝ))) s
    ((hg' (s, 0) ⟨hs, mem_univ _⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    hι.hasMFDerivWithinAt fun t ht => ⟨ht, mem_univ _⟩
  rw [hcore, hc.mfderivWithin hu] at hvel
  have h10 : ((1 : ℝ), (0 : ℝ)) = 0 := hinj (hvel.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h10)

end Skein.KRel
