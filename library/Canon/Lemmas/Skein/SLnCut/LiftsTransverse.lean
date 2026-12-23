/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.LiftsPieces

/-!
# Transverse webs have lifts, and their sums over lifts do not move

A web with a drawing transverse to `A` has a lift along a map that cuts along `A`.  Along a family
of drawings transverse to `A` the crossings move smoothly and their number does not change, so
near each time the pieces form a family of cut drawings; hence the sum over lifts of a function
constant on deformations is the same at both ends of the family.

## Main statements

* `Skein.IsCutMap.lifts_nonempty_of_isTransverseDrawing`.
* `Skein.IsCutMap.finsum_lifts_eq_of_crossingTimes`,
  `Skein.IsCutMap.finsum_lifts_eq_of_isTransverseDrawing`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

universe u

noncomputable section

namespace Skein

/-- The velocities of a smooth family of curves form a continuous family of tangent vectors. -/
theorem continuousOn_curveVelocity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
    {F : ℝ × ℝ → TangentBundle J M} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun p => (F p).proj) (univ ×ˢ s)) :
    ContinuousOn (fun p : ℝ × ℝ => (⟨(F p).proj, curveVelocity (fun t => F (p.1, t)) s p.2⟩ :
      TangentBundle J M)) (univ ×ˢ s) := by
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) ((univ : Set ℝ) ×ˢ s) :=
    (uniqueDiffOn_univ.prod hs).uniqueMDiffOn
  have hv : Continuous fun p : ℝ × ℝ =>
      (⟨p, ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  refine ((h.continuousOn_tangentMapWithin (by simp) hu).comp hv.continuousOn
    fun p hp => hp).congr fun p hp => tangentBundle_ext rfl ?_
  have hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (p.1, t)) s p.2
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const p.1 p.2).prodMk
      (hasFDerivAt_id p.2)).hasFDerivWithinAt.hasMFDerivWithinAt
  have hc := ((h (p.1, p.2) hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp p.2 hd
    fun t ht => ⟨mem_univ _, ht⟩
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1)
    (hc.mfderivWithin (hs p.2 hp.2).uniqueMDiffWithinAt)

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {A : Set S} {n nC nE : ℕ}

/-- A coefficient `a` with `w = a • z + (0, r)` is continuous where the horizontal part of `z`
does not vanish, for continuous families `w` and `z` of tangent vectors over one map. -/
theorem continuous_coeff {p : ℝ → S × ℝ}
    {w z : ∀ u, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p u)} {a r : ℝ → ℝ}
    (hw : Continuous fun u => (⟨p u, w u⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)))
    (hz : Continuous fun u => (⟨p u, z u⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)))
    (heq : ∀ u, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (w u)
      (a u • (show EuclideanSpace ℝ (Fin 2) × ℝ from z u) + (0, r u)))
    (hne : ∀ u, (show EuclideanSpace ℝ (Fin 2) × ℝ from z u).1 ≠ 0) : Continuous a := by
  have hfst : Continuous (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2)
      (Prod.fst : S × ℝ → S)) :=
    ((contMDiff_fst : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
      (Prod.fst : S × ℝ → S))).continuous_tangentMap (by simp)
  rw [continuous_iff_continuousAt]
  intro u₁
  set e := trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2) : S → Type _) (p u₁).1
    with he
  have hb₀ : (p u₁).1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  -- the horizontal parts in the trivialisation
  have key : ∀ (v : ∀ u, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p u)),
      Continuous (fun u => (⟨p u, v u⟩ : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))) →
      ContinuousAt (fun u => (e ⟨(p u).1, (show EuclideanSpace ℝ (Fin 2) × ℝ from v u).1⟩).2)
        u₁ := by
    intro v hv
    have h1 : Continuous fun u => (⟨(p u).1, (show EuclideanSpace ℝ (Fin 2) × ℝ from v u).1⟩ :
        TangentBundle (𝓡∂ 2) S) := by
      refine (hfst.comp hv).congr fun u => tangentBundle_ext rfl ?_
      show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) Prod.fst (p u) (v u) = _
      rw [mfderiv_fst]
      rfl
    exact ((FiberBundle.continuousAt_totalSpace _ _).1 h1.continuousAt).2
  set W : ℝ → EuclideanSpace ℝ (Fin 2) := fun u =>
    (e ⟨(p u).1, (show EuclideanSpace ℝ (Fin 2) × ℝ from w u).1⟩).2 with hW
  set Z : ℝ → EuclideanSpace ℝ (Fin 2) := fun u =>
    (e ⟨(p u).1, (show EuclideanSpace ℝ (Fin 2) × ℝ from z u).1⟩).2 with hZ
  have hev : ∀ᶠ u in 𝓝 u₁, (p u).1 ∈ e.baseSet := by
    have hp : Continuous fun u => (p u).1 := continuous_fst.comp
      (((FiberBundle.continuous_proj _ _).comp hw).congr fun u => rfl)
    exact hp.continuousAt.eventually_mem (e.open_baseSet.mem_nhds hb₀)
  have hWZ : ∀ u, (p u).1 ∈ e.baseSet → W u = a u • Z u := by
    intro u hu
    have h1 : (show EuclideanSpace ℝ (Fin 2) × ℝ from w u).1 =
        a u • (show EuclideanSpace ℝ (Fin 2) × ℝ from z u).1 := by
      have hfst' : ∀ (q q' : EuclideanSpace ℝ (Fin 2) × ℝ) (α β : ℝ),
          q = α • q' + (0, β) → q.1 = α • q'.1 := by
        rintro _ q' α β rfl
        simp
      exact hfst' _ _ _ _ (heq u)
    simp only [hW, hZ, h1]
    exact map_smul _ _ _
  have hZ₀ : Z u₁ ≠ 0 := by
    intro h0
    refine hne u₁ ?_
    let v : TangentSpace (𝓡∂ 2) (p u₁).1 := (show EuclideanSpace ℝ (Fin 2) × ℝ from z u₁).1
    have h0' : e.continuousLinearMapAt ℝ (p u₁).1 v = 0 :=
      (Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hb₀ v).trans h0
    exact (Bundle.Trivialization.symmL_continuousLinearMapAt e hb₀ v).symm.trans
      ((congrArg (e.symmL ℝ (p u₁).1) h0').trans (map_zero _))
  obtain ⟨i, hi⟩ : ∃ i, Z u₁ i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hZ₀ (PiLp.ext hc)
  have hproj : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hWc : ContinuousAt (fun u => W u i) u₁ := hproj.continuousAt.comp (key w hw)
  have hZc : ContinuousAt (fun u => Z u i) u₁ := hproj.continuousAt.comp (key z hz)
  refine (hWc.div hZc hi).congr ?_
  filter_upwards [hev, hZc.eventually_ne hi] with u hu hu'
  show W u i / Z u i = a u
  rw [hWZ u hu, PiLp.smul_apply, smul_eq_mul, mul_div_assoc, div_self hu', mul_one]

/-- A vector that with an upward vertical vector plus a multiple of itself forms an independent
pair is not vertical. -/
theorem fst_ne_zero_of_linearIndependent {F : Type*} [AddCommGroup F] [Module ℝ F]
    {v f : F × ℝ} (h : LinearIndependent ℝ ![v, f]) {a r : ℝ}
    (hf : f = a • v + ((0 : F), r)) : v.1 ≠ 0 := by
  intro h0
  obtain ⟨v₁, v₂⟩ := v
  obtain rfl : v₁ = 0 := h0
  subst hf
  rw [LinearIndependent.pair_iff] at h
  obtain ⟨-, h2⟩ := h (a * v₂ + r) (-v₂) (Prod.ext (by simp) (by simp; ring))
  have h3 : v₂ = 0 := neg_eq_zero.1 h2
  obtain ⟨h4, -⟩ := h 1 0 (by simp [h3])
  exact one_ne_zero h4

/-- In a family of parametrised `n`-webs with `2 ≤ n` an end stays over the boundary, or off
it. -/
theorem endFrame_mem_boundary_of_family [T2Space S] (hn : 2 ≤ n)
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (he : ∀ j, ContinuousOn (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1))
    (hp : ∀ u, IsWebParam n (c u) (e u)) (x : Fin nE × Bool) {u₀ : ℝ}
    (h : (endFrame (e u₀) x).proj.1 ∈ (𝓡∂ 2).boundary S) (u : ℝ) :
    (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary S := by
  have hcont : ∀ z, Continuous fun u => (endFrame (e u) z).proj := fun z =>
    (he z.1).comp_continuous (continuous_id.prodMk continuous_const)
      fun u => ⟨mem_univ u, endTime_mem_Icc z.2⟩
  by_contra hne
  set C := {u | (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary S}
  set D := ⋃ z ∈ {z | z ≠ x}, {u | (endFrame (e u) x).proj = (endFrame (e u) z).proj}
  have hC : IsClosed C :=
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)).preimage
      (continuous_fst.comp (hcont x))
  have hD : IsClosed D :=
    (Set.toFinite _).isClosed_biUnion fun z _ => isClosed_eq (hcont x) (hcont z)
  have hCD : ∀ u, u ∈ C ∨ u ∈ D := by
    intro u
    rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (endFrame (e u) x).proj.1 with hi | hb
    · obtain ⟨z, hz, hzx⟩ := Set.exists_ne_of_one_lt_ncard
        (by rw [((hp u).2.2.2.2.2.2.2 x hi).1]; omega) x
      exact Or.inr (mem_biUnion hzx (Eq.symm hz))
    · exact Or.inl hb
  obtain ⟨u₁, -, h1, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ C D hC hD
    (fun u _ => hCD u) ⟨u₀, trivial, h⟩ ⟨u, trivial, (hCD u).resolve_left hne⟩
  obtain ⟨z, hzx, h3⟩ := mem_iUnion₂.1 h2
  have h1' : (endFrame (e u₁) x).proj.1 ∈ (𝓡∂ 2).boundary S := h1
  have h3' : (endFrame (e u₁) x).proj = (endFrame (e u₁) z).proj := h3
  exact hzx ((hp u₁).2.2.2.2.2.2.1 z x (h3' ▸ h1') h1' (by rw [h3']) (by rw [h3']))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The crossing times of a family of drawings, near a time at which it is transverse to the
closed set `A`. -/
theorem exists_crossingTimes_edge (hA : IsClosed A)
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1))
    {u₀ : ℝ} (hT : IsTransverseDrawing A c (e u₀)) (j : Fin nE) :
    ∃ ε > 0, ∃ (r : ℕ) (τ : Fin r → ℝ → ℝ), (∀ k, ContDiff ℝ ∞ (τ k)) ∧
      ∀ u, |u - u₀| < ε → StrictMono (fun k => τ k u) ∧ (∀ k, τ k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((e u j t).proj.1 ∈ A ↔ ∃ k, t = τ k u) :=
  exists_crossingParams (I := 𝓡∂ 2) (γ := fun u t => (e u j t).proj.1) hA
    (contMDiff_fst.comp_contMDiffOn (he j)) (hT.end_notMem (j, false))
    (hT.end_notMem (j, true)) fun t ht htA =>
    (hT.edge j t ⟨lt_of_le_of_ne ht.1 fun h => hT.end_notMem (j, false)
        (by subst h; exact htA),
      lt_of_le_of_ne ht.2 fun h => hT.end_notMem (j, true) (by subst h; exact htA)⟩ htA).1

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The crossing times of a circle in a family of drawings, near a time at which the family is
transverse to the closed set `A`. -/
theorem exists_crossingTimes_circle (hA : IsClosed A)
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj))
    {u₀ : ℝ} (hT : IsTransverseDrawing A (c u₀) e)
    (hper : ∀ i t, c u₀ i (t + 1) = c u₀ i t) (i : Fin nC) :
    ∃ s₀ : ℝ, ∃ ε > 0, ∃ (r : ℕ) (τ : Fin r → ℝ → ℝ), (∀ k, ContDiff ℝ ∞ (τ k)) ∧
      ∀ u, |u - u₀| < ε → StrictMono (fun k => τ k u) ∧ (∀ k, τ k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((c u i (s₀ + t)).proj.1 ∈ A ↔ ∃ k, t = τ k u) := by
  have hcont : Continuous fun t => (c u₀ i t).proj.1 :=
    (continuous_fst.comp (hc i).continuous).comp (Continuous.prodMk_right u₀)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, (c u₀ i s₀).proj.1 ∉ A := by
    by_cases h0 : (c u₀ i 0).proj.1 ∈ A
    · exact ((hT.circle i 0 h0).1.eventually_notMem_nhdsNE hcont.continuousAt).exists
    · exact ⟨0, h0⟩
  refine ⟨s₀, exists_crossingParams (I := 𝓡∂ 2) (γ := fun u t => (c u i (s₀ + t)).proj.1) hA
    ((contMDiff_fst.comp ((hc i).comp (contDiff_fst.prodMk
      (contDiff_const.add contDiff_snd)).contMDiff)).contMDiffOn)
    (by simpa using hs₀) (by rw [hper]; exact hs₀) fun t _ ht => ?_⟩
  exact (hT.circle i (s₀ + t) ht).1.comp_const_add

namespace IsCutMap

variable {pr : S₀ → S}

omit [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- **The pieces of a family.**  A smooth family of webs transverse to `A`, with crossing times
that are smooth functions of the parameter, is divided into a smooth family of cut drawings with
the same oriented framed points and vertices; every end of a piece is at all times one end of an
edge, or at all times over `A`. -/
theorem exists_cutFamily (hj : IsCutMap pr A)
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u, IsWebParam n (c u) (e u)) (hT : ∀ u, IsCrossingDrawing A (c u) (e u))
    {rE : Fin nE → ℕ} {τE : ∀ j, Fin (rE j) → ℝ → ℝ} (hτE : ∀ j k, ContDiff ℝ ∞ (τE j k))
    (hE : ∀ u j, StrictMono (fun k => τE j k u) ∧ (∀ k, τE j k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((e u j t).proj.1 ∈ A ↔ ∃ k, t = τE j k u))
    (s₀ : Fin nC → ℝ) {rC : Fin nC → ℕ} {τC : ∀ i, Fin (rC i) → ℝ → ℝ}
    (hτC : ∀ i k, ContDiff ℝ ∞ (τC i k))
    (hC : ∀ u i, StrictMono (fun k => τC i k u) ∧ (∀ k, τC i k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((c u i (s₀ i + t)).proj.1 ∈ A ↔ ∃ k, t = τC i k u)) :
    ∃ (nC' nE' : ℕ) (c' : ℝ → Fin nC' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e' : ℝ → Fin nE' → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (c' p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c' p.1 i p.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => (e' p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => e' p.1 j p.2) (univ ×ˢ Icc 0 1)) ∧
      (∀ u, IsCutDrawing A n (c' u) (e' u)) ∧
      (∀ u, webFrames (c' u) (e' u) = webFrames (c u) (e u) ∧
        {q ∈ webVertices (e' u) | q.1 ∉ A} = webVertices (e u)) ∧
      ∀ y, (∃ x, ∀ u, (endFrame (e' u) y).proj = (endFrame (e u) x).proj) ∨
        ∀ u, (endFrame (e' u) y).proj.1 ∈ A := by
  classical
  have hAi : A ⊆ (𝓡∂ 2).interior S := fun z hz =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint z).resolve_right
      (Set.disjoint_left.1 hj.disjoint_wall_boundary hz)
  have hinu : ∀ u : ℝ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((u, t) : ℝ × ℝ) := fun u =>
    (contDiff_const.prodMk contDiff_id).contMDiff
  -- the coefficients at the crossings
  have haE : ∀ j k, ∃ a : ℝ → ℝ, Continuous a ∧ ∀ u, ∃ r : ℝ, 0 < r ∧
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (e u j (τE j k u)).2
        (a u • (show EuclideanSpace ℝ (Fin 2) × ℝ from
          curveVelocity (e u j) (Icc 0 1) (τE j k u)) + (0, r)) := by
    intro j k
    have hmem : ∀ u, τE j k u ∈ Ioo (0 : ℝ) 1 := fun u => (hE u j).2.1 k
    have hA' : ∀ u, (e u j (τE j k u)).proj.1 ∈ A := fun u =>
      ((hE u j).2.2 _ (Ioo_subset_Icc_self (hmem u))).2 ⟨k, rfl⟩
    choose a r hr hr' using fun u => ((hT u).edge j _ (hmem u) (hA' u)).2
    refine ⟨a, ?_, fun u => ⟨r u, hr u, hr' u⟩⟩
    have hin : Continuous fun u => ((u, τE j k u) : ℝ × ℝ) :=
      continuous_id.prodMk (hτE j k).continuous
    refine continuous_coeff (p := fun u => (e u j (τE j k u)).proj)
      ((he j).2.comp_continuous hin fun u => ⟨mem_univ u, Ioo_subset_Icc_self (hmem u)⟩)
      ((continuousOn_curveVelocity (F := fun p : ℝ × ℝ => e p.1 j p.2) uniqueDiffOn_Icc_zero_one
        (he j).1).comp_continuous hin fun u => ⟨mem_univ u, Ioo_subset_Icc_self (hmem u)⟩)
      hr' fun u => fst_ne_zero_of_linearIndependent
        (((hp u).2.1 j).1.2.2 _ (Ioo_subset_Icc_self (hmem u))) (hr' u)
  have haC : ∀ i k, ∃ a : ℝ → ℝ, Continuous a ∧ ∀ u, ∃ r : ℝ, 0 < r ∧
      @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (c u i (s₀ i + τC i k u)).2
        (a u • (show EuclideanSpace ℝ (Fin 2) × ℝ from
          curveVelocity (c u i) univ (s₀ i + τC i k u)) + (0, r)) := by
    intro i k
    have hA' : ∀ u, (c u i (s₀ i + τC i k u)).proj.1 ∈ A := fun u =>
      ((hC u i).2.2 _ (Ioo_subset_Icc_self ((hC u i).2.1 k))).2 ⟨k, rfl⟩
    choose a r hr hr' using fun u => ((hT u).circle i _ (hA' u)).2
    refine ⟨a, ?_, fun u => ⟨r u, hr u, hr' u⟩⟩
    have hin : Continuous fun u => ((u, s₀ i + τC i k u) : ℝ × ℝ) :=
      continuous_id.prodMk (continuous_const.add (hτC i k).continuous)
    refine continuous_coeff (p := fun u => (c u i (s₀ i + τC i k u)).proj)
      ((hc i).2.comp hin)
      ((continuousOn_curveVelocity (F := fun p : ℝ × ℝ => c p.1 i p.2) uniqueDiffOn_univ
        (hc i).1.contMDiffOn).comp_continuous hin fun u => ⟨mem_univ u, mem_univ _⟩)
      hr' fun u => fst_ne_zero_of_linearIndependent
        (((hp u).1 i).1.2.2 _ (mem_univ _)) (hr' u)
  choose aE haEc haE using haE
  choose aC haCc haC using haC
  have hD : ∀ u, IsCrossingData A (c u) (e u) rC rE s₀ (fun i k => τC i k u)
      (fun i k => aC i k u) (fun j k => τE j k u) (fun j k => aE j k u) := fun u =>
    ⟨fun j => (hE u j).1, fun j => (hE u j).2.1, fun j => (hE u j).2.2, fun j k => haE j k u,
      fun i => (hC u i).1, fun i => (hC u i).2.1, fun i => (hC u i).2.2, fun i k => haC i k u⟩
  -- the times and the coefficients depend smoothly, respectively continuously, on the parameter
  have hT1 : ∀ (β : CutCurve rC nE) d, ContDiff ℝ ∞ fun u =>
      CutCurve.times s₀ (fun i k => τC i k u) (fun j k => τE j k u) β d := by
    rintro (j | i) d
    · exact contDiff_arcDivision (hτE j) d
    · induction d using Fin.lastCases with
      | last =>
        convert ((contDiff_const (c := s₀ i.1)).add
          (hτC i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩)).add (contDiff_const (c := (1 : ℝ))) using 1
        exact funext fun u => IsCrossingData.times_inr_last i
      | cast k =>
        convert (contDiff_const (c := s₀ i.1)).add (hτC i.1 k) using 1
        exact funext fun u => IsCrossingData.times_inr_castSucc i k
  have hA1 : ∀ (β : CutCurve rC nE) d, Continuous fun u =>
      CutCurve.coeff (rE := rE) (fun i k => aC i k u) (fun j k => aE j k u) β d := by
    rintro (j | i) d
    · induction d using Fin.cases with
      | zero => exact continuous_const
      | succ d =>
        induction d using Fin.lastCases with
        | last => simpa [CutCurve.coeff] using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
        | cast k => simpa [CutCurve.coeff] using haEc j k
    · induction d using Fin.lastCases with
      | last =>
        exact (haCc i.1 ⟨0, Nat.pos_of_ne_zero i.2⟩).congr fun u =>
          (IsCrossingData.coeff_inr_last (αC := fun i k => aC i k u)
            (αE := fun j k => aE j k u) i).symm
      | cast k =>
        exact (haCc i.1 k).congr fun u => (IsCrossingData.coeff_inr_castSucc
          (αC := fun i k => aC i k u) (αE := fun j k => aE j k u) i k).symm
  have hcur : ∀ β : CutCurve rC nE, UniqueDiffOn ℝ (CutCurve.domain β) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (CutCurve.curve (c p.1) (e p.1) β p.2).proj)
        (univ ×ˢ CutCurve.domain β) ∧
      ContinuousOn (fun p : ℝ × ℝ => CutCurve.curve (c p.1) (e p.1) β p.2)
        (univ ×ˢ CutCurve.domain β) := by
    rintro (j | i)
    · exact ⟨uniqueDiffOn_Icc_zero_one, (he j).1, (he j).2⟩
    · exact ⟨uniqueDiffOn_univ, (hc i.1).1.contMDiffOn, (hc i.1).2.continuousOn⟩
  set e' : ℝ → Fin (CutCurve.pieceNumber rC rE) → ℝ →
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u =>
    CutCurve.pieces (c u) (e u) s₀ (fun i k => τC i k u) (fun i k => aC i k u)
      (fun j k => τE j k u) (fun j k => aE j k u) with he'def
  have he' : ∀ q, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e' p.1 q p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e' p.1 q p.2) (univ ×ˢ Icc 0 1) := by
    intro q
    set β := (CutCurve.pieceIndex rC rE q).1
    set k := (CutCurve.pieceIndex rC rE q).2
    obtain ⟨hu, hF1, hF2⟩ := hcur β
    set g : ℝ × ℝ → ℝ × ℝ := fun p =>
      (p.1, affineTime (CutCurve.times s₀ (fun i k => τC i k p.1) (fun j k => τE j k p.1) β
          k.castSucc)
        (CutCurve.times s₀ (fun i k => τC i k p.1) (fun j k => τE j k p.1) β k.succ) p.2) with hg
    have hgs : ContDiff ℝ ∞ g := by
      have hlo := (hT1 β k.castSucc).comp (contDiff_fst : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1)
      have hhi := (hT1 β k.succ).comp (contDiff_fst : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1)
      exact contDiff_fst.prodMk (hlo.add (contDiff_snd.mul (hhi.sub hlo)))
    have hgm : MapsTo g (univ ×ˢ Icc 0 1) (univ ×ˢ CutCurve.domain β) := fun p hp =>
      ⟨mem_univ _, ((hD p.1).piece_subset β k).trans (IsCrossingData.times_subset β)
        (image_affineTime ((hD p.1).times_lt β k) ▸ mem_image_of_mem _ hp.2)⟩
    refine ⟨hF1.comp hgs.contMDiff.contMDiffOn hgm, ?_⟩
    have hL : Continuous fun p : ℝ × ℝ => -((1 - p.2) *
        CutCurve.coeff (fun i k => aC i k p.1) (fun j k => aE j k p.1) β k.castSucc +
          p.2 * CutCurve.coeff (fun i k => aC i k p.1) (fun j k => aE j k p.1) β k.succ) :=
      (((continuous_const.sub continuous_snd).mul ((hA1 β k.castSucc).comp continuous_fst)).add
        (continuous_snd.mul ((hA1 β k.succ).comp continuous_fst))).neg
    intro p hp
    refine ((Manifold.continuousWithinAt_smul_add_smul
      (p := fun p => (CutCurve.curve (c p.1) (e p.1) β (g p).2).proj)
      ((hF2.comp hgs.continuous.continuousOn hgm) p hp)
      (((continuousOn_curveVelocity (F := fun p : ℝ × ℝ => CutCurve.curve (c p.1) (e p.1) β p.2)
        hu hF1).comp hgs.continuous.continuousOn hgm) p hp)
      (continuousWithinAt_const (b := (1 : ℝ))) hL.continuousWithinAt)).congr
        (fun p' _ => ?_) ?_ <;>
    · refine tangentBundle_ext rfl ?_
      have hkey : ∀ (w v : EuclideanSpace ℝ (Fin 2) × ℝ) (L : ℝ),
          (1 : ℝ) • w + -L • v = w - L • v := fun w v L => by module
      exact (hkey _ _ _).symm
  have hfr : ∀ u q, IsFramedCurve (e' u q) (Icc 0 1) := by
    intro u q
    refine ⟨(he' q).1.comp (hinu u).contMDiffOn fun t ht => ⟨mem_univ _, ht⟩,
      (he' q).2.comp (hinu u).continuous.continuousOn fun t ht => ⟨mem_univ _, ht⟩, fun t ht => ?_⟩
    set β := (CutCurve.pieceIndex rC rE q).1
    set k := (CutCurve.pieceIndex rC rE q).2
    have hlt := (hD u).times_lt β k
    set T := affineTime (CutCurve.times s₀ (fun i k => τC i k u) (fun j k => τE j k u) β
        k.castSucc) (CutCurve.times s₀ (fun i k => τC i k u) (fun j k => τE j k u) β k.succ) t
      with hTdef
    have hsub := ((hD u).piece_subset β k).trans (IsCrossingData.times_subset β)
    have hTm : T ∈ CutCurve.domain β := hsub (image_affineTime hlt ▸ mem_image_of_mem _ ht)
    have hreg : ∀ β' : CutCurve rC nE,
        IsFramedCurve (CutCurve.curve (c u) (e u) β') (CutCurve.domain β') := by
      rintro (j | i)
      · exact ((hp u).2.1 j).1
      · exact ((hp u).1 i.1).1
    have hv := curveVelocity_cutPiece (F := CutCurve.curve (c u) (e u) β)
      (α := CutCurve.coeff (fun i k => aC i k u) (fun j k => aE j k u) β k.castSucc)
      (β := CutCurve.coeff (fun i k => aC i k u) (fun j k => aE j k u) β k.succ)
      hlt ht hsub (((hreg β).1 T hTm).mdifferentiableWithinAt (by simp))
    have key : ∀ (L h' : ℝ) (v w x y : EuclideanSpace ℝ (Fin 2) × ℝ), 0 < h' → x = h' • v →
        y = w - L • v → LinearIndependent ℝ ![v, w] → LinearIndependent ℝ ![x, y] := by
      rintro L h' v w x y hh rfl rfl hli
      rw [LinearIndependent.pair_iff] at hli ⊢
      intro a b hab
      obtain ⟨h1, h2⟩ := hli (a * h' - b * L) b (by rw [← hab]; module)
      subst h2
      rw [zero_mul, sub_zero, mul_eq_zero] at h1
      exact ⟨h1.resolve_right hh.ne', rfl⟩
    exact key _ _ _ _ _ _ (sub_pos.2 hlt) hv rfl ((hreg β).2.2 T hTm)
  refine ⟨_, _, fun u => CutCurve.freeCircles rC (c u), e', fun i => hc _, he',
    fun u => (hD u).isCutDrawing (hp u) (hT u) hAi (hfr u),
    fun u => ⟨(hD u).webFrames_pieces (hp u), (hD u).webVertices_pieces (hp u) (hT u)⟩, fun y => ?_⟩
  by_cases hy : ∀ u, (endFrame (e' u) y).proj.1 ∈ A
  · exact Or.inr hy
  · push Not at hy
    obtain ⟨u₁, hu₁⟩ := hy
    obtain ⟨j, hj', hb⟩ := ((hD u₁).outer_or_mem (hp u₁) y).resolve_right hu₁
    refine Or.inl ⟨(j, y.2), fun u => ?_⟩
    obtain ⟨f, -, hf, hfout⟩ := (hD u).exists_outer (hp u)
    rw [← (hf (j, y.2)).2.1, hfout y.1 y.2 j hj' hb]

/-- **A transverse web has a lift.**  A web with a drawing transverse to `A` has lifts. -/
theorem lifts_nonempty_of_isTransverseDrawing [T2Space S₀] (hj : IsCutMap pr A) (hn : 0 < n)
    {W : FramedWeb (𝓡∂ 2) S n}
    {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hp : IsWebParam n c e) (hT : IsTransverseDrawing A c e) (hf : W.frames = webFrames c e)
    (hv : W.vertices = webVertices e) : (W.lifts pr).Nonempty := by
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ => p.2) := contDiff_snd.contMDiff
  have hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (c i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c i p.2 := fun i =>
    ⟨(contMDiffOn_univ.1 (hp.1 i).1.1).comp hsnd,
      (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd⟩
  have he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e j p.2) (univ ×ˢ Icc 0 1) := fun j =>
    ⟨(hp.2.1 j).1.1.comp hsnd.contMDiffOn fun q hq => hq.2,
      (hp.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩
  choose εE hεE rE τE _ hE using exists_crossingTimes_edge (A := A) (u₀ := 0) hj.isClosed_wall
    (e := fun _ => e) (fun j => (he j).1) hT
  choose s₀ εC hεC rC τC _ hC using exists_crossingTimes_circle (A := A) (u₀ := 0) hj.isClosed_wall
    (c := fun _ => c) (fun i => (hc i).1) hT fun i t => (hp.1 i).2.1 t
  obtain ⟨nC', nE', c', e', hc', -, hD, hfv, -⟩ := hj.exists_cutFamily (c := fun _ => c)
    (e := fun _ => e) hc he (fun _ => hp) (fun _ => hT.isCrossingDrawing)
    (τE := fun j k _ => τE j k 0)
    (fun _ _ => contDiff_const) (fun _ j => hE j 0 (by simpa using hεE j)) s₀
    (τC := fun i k _ => τC i k 0) (fun _ _ => contDiff_const)
    (fun _ i => hC i 0 (by simpa using hεC i))
  refine hj.lifts_nonempty_of_isCutDrawing hn (fun i => ⟨?_, ?_⟩) (hD 0) (hf.trans (hfv 0).1.symm)
    (hv.trans (hfv 0).2.symm)
  · exact (hc' i).1.comp ((contDiff_const.prodMk contDiff_id).contMDiff :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => ((0, t) : ℝ × ℝ))
  · exact (hc' i).2.comp (Continuous.prodMk_right 0)

/-- **The sums over lifts do not move along crossing webs.**  Let a family of drawings with
crossings begin with `W` and end with `W'`, let the crossing times be smooth functions of the
parameter, and let an end stay over the boundary, or off it.  Then every function constant on
deformations has equal sums over the lifts of `W` and of `W'`. -/
theorem finsum_lifts_eq_of_crossingTimes [T2Space S₀] [T2Space S] (hj : IsCutMap pr A)
    (hn : 0 < n) {W W' : FramedWeb (𝓡∂ 2) S n}
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u, IsWebParam n (c u) (e u)) (hT : ∀ u, IsCrossingDrawing A (c u) (e u))
    {rE : Fin nE → ℕ} {τE : ∀ j, Fin (rE j) → ℝ → ℝ} (hτE : ∀ j k, ContDiff ℝ ∞ (τE j k))
    (hE : ∀ u j, StrictMono (fun k => τE j k u) ∧ (∀ k, τE j k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((e u j t).proj.1 ∈ A ↔ ∃ k, t = τE j k u))
    (s₀ : Fin nC → ℝ) {rC : Fin nC → ℕ} {τC : ∀ i, Fin (rC i) → ℝ → ℝ}
    (hτC : ∀ i k, ContDiff ℝ ∞ (τC i k))
    (hC : ∀ u i, StrictMono (fun k => τC i k u) ∧ (∀ k, τC i k u ∈ Ioo (0 : ℝ) 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ((c u i (s₀ i + t)).proj.1 ∈ A ↔ ∃ k, t = τC i k u))
    (hb : ∀ x, (endFrame (e 1) x).proj.1 ∈ (𝓡∂ 2).boundary S ↔
      (endFrame (e 0) x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hf : W.frames = webFrames (c 0) (e 0)) (hv : W.vertices = webVertices (e 0))
    (hs : W.states = webStates (e 0) s)
    (hf' : W'.frames = webFrames (c 1) (e 1)) (hv' : W'.vertices = webVertices (e 1))
    (hs' : W'.states = webStates (e 1) s)
    {M : Type*} [AddCommMonoid M] (f : FramedWeb (𝓡∂ 2) S₀ n → M)
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V') :
    ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  obtain ⟨nC', nE', c', e', hc', he', hD, hfv, hends⟩ :=
    hj.exists_cutFamily hc he hp hT hτE hE s₀ hτC hC
  refine hj.finsum_lifts_eq_of_isCutDrawing hn hc' he' hD (hf.trans (hfv 0).1.symm)
    (hf'.trans (hfv 1).1.symm) (hv.trans (hfv 0).2.symm) (hv'.trans (hfv 1).2.symm) (fun y u => ?_)
    (fun y => ?_) (fun y k hy => ?_) f hfun
  · rcases hends y with ⟨x, hx⟩ | hA'
    · rw [hx, hx]
      exact iff_of_false ((hT u).end_notMem x) ((hT 0).end_notMem x)
    · exact iff_of_true (hA' u) (hA' 0)
  · rcases hends y with ⟨x, hx⟩ | hA'
    · rw [hx, hx]
      exact hb x
    · exact iff_of_false (Set.disjoint_left.1 hj.disjoint_wall_boundary (hA' 1))
        (Set.disjoint_left.1 hj.disjoint_wall_boundary (hA' 0))
  · rcases hends y with ⟨x, hx⟩ | hA'
    · rw [hx] at hy ⊢
      rw [hx, hs, hs']
      have key : ∀ u, (endFrame (e u) x).proj.1 ∈ (𝓡∂ 2).boundary S →
          ((endFrame (e u) x).proj ∈ webStates (e u) s k ↔ s x.1 x.2 = k) := by
        refine fun u hbu => ⟨fun ⟨_, z, hz, hk⟩ => ?_, fun hk => ⟨hbu, x, rfl, hk⟩⟩
        have := (hp u).2.2.2.2.2.2.1 z x (by rw [hz]; exact hbu) hbu (by rw [hz]) (by rw [hz])
        rwa [← this]
      exact (key 0 hy).trans (key 1 ((hb x).2 hy)).symm
    · exact absurd hy (Set.disjoint_left.1 hj.disjoint_wall_boundary (hA' 0))

/-- **The sums over lifts do not move along transverse webs.**  Let the data of a deformation from
`W` to `W'` be transverse to `A` at all times of `[0, 1]`.  Then every function constant on
deformations has equal sums over the lifts of `W` and of `W'`. -/
theorem finsum_lifts_eq_of_isTransverseDrawing [T2Space S₀] [T2Space S] (hj : IsCutMap pr A)
    (hn : 2 ≤ n) {W W' : FramedWeb (𝓡∂ 2) S n}
    {c : ℝ → Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Fin nE → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧ Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (e p.1 j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u))
    (hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTransverseDrawing A (c u) (e u))
    (hf : W.frames = webFrames (c 0) (e 0)) (hv : W.vertices = webVertices (e 0))
    (hs : W.states = webStates (e 0) s)
    (hf' : W'.frames = webFrames (c 1) (e 1)) (hv' : W'.vertices = webVertices (e 1))
    (hs' : W'.states = webStates (e 1) s)
    {M : Type*} [AddCommMonoid M] (f : FramedWeb (𝓡∂ 2) S₀ n → M)
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V') :
    ∑ᶠ V ∈ W.lifts pr, f V = ∑ᶠ V ∈ W'.lifts pr, f V := by
  -- the web at a time of the family
  let Wt : Icc (0 : ℝ) 1 → FramedWeb (𝓡∂ 2) S n := fun u =>
    ⟨webFrames (c u.1) (e u.1), webVertices (e u.1), webStates (e u.1) s, nC, nE, c u.1, e u.1, s,
      hp u.1 u.2, rfl, rfl, rfl⟩
  suffices hloc : IsLocallyConstant fun u => ∑ᶠ V ∈ (Wt u).lifts pr, f V by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have h := hloc.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
      ⟨1, right_mem_Icc.2 zero_le_one⟩
    rwa [show Wt ⟨0, left_mem_Icc.2 zero_le_one⟩ = W from FramedWeb.ext hf.symm hv.symm hs.symm,
      show Wt ⟨1, right_mem_Icc.2 zero_le_one⟩ = W' from
        FramedWeb.ext hf'.symm hv'.symm hs'.symm] at h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun ⟨u₀, hu₀⟩ => ?_
  choose εE hεE rE τE hτE hE using exists_crossingTimes_edge (A := A) hj.isClosed_wall
    (fun j => (he j).1) (hT u₀ hu₀)
  choose s₀ εC hεC rC τC hτC hC using exists_crossingTimes_circle (A := A) hj.isClosed_wall
    (fun i => (hc i).1) (hT u₀ hu₀) fun i t => ((hp u₀ hu₀).1 i).2.1 t
  obtain ⟨ε₁, hε₁, hε₁le⟩ := Finite.exists_pos_forall_le hεE
  obtain ⟨ε₂, hε₂, hε₂le⟩ := Finite.exists_pos_forall_le hεC
  have hev : ∀ᶠ u : Icc (0 : ℝ) 1 in 𝓝 ⟨u₀, hu₀⟩, |u.1 - u₀| < min ε₁ ε₂ :=
    (continuous_subtype_val.tendsto (⟨u₀, hu₀⟩ : Icc (0 : ℝ) 1)).eventually
      (Metric.eventually_nhds_iff.2 ⟨_, lt_min hε₁ hε₂, fun y hy => by rwa [Real.dist_eq] at hy⟩)
  filter_upwards [hev] with v hv₀
  -- the subfamily from the time `u₀` to the time `v`, at rest before and after
  set φ : ℝ → ℝ := fun u => u₀ + Real.smoothTransition u * (v.1 - u₀) with hφdef
  have hφ : ContDiff ℝ ∞ φ :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hφ0 : φ 0 = u₀ := by simp [hφdef, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hφ1 : φ 1 = v.1 := by simp [hφdef, Real.smoothTransition.one_of_one_le le_rfl]
  have hr : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hφI : ∀ u, φ u ∈ Icc (0 : ℝ) 1 := fun u => by
    obtain ⟨h0, h1⟩ := hr u
    constructor <;> simp only [hφdef] <;> nlinarith [v.2.1, v.2.2, hu₀.1, hu₀.2]
  have hφε : ∀ u, |φ u - u₀| < min ε₁ ε₂ := fun u => by
    obtain ⟨h0, h1⟩ := hr u
    simp only [hφdef, add_sub_cancel_left, abs_mul, abs_of_nonneg h0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) h1) hv₀
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (φ p.1, p.2) :=
    (hφ.comp contDiff_fst).prodMk contDiff_snd
  have hc₁ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (c (φ p.1) i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => c (φ p.1) i p.2 := fun i =>
    ⟨(hc i).1.comp hg.contMDiff, (hc i).2.comp hg.continuous⟩
  have he₁ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => (e (φ p.1) j p.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e (φ p.1) j p.2) (univ ×ˢ Icc 0 1) := fun j =>
    ⟨(he j).1.comp hg.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩,
      (he j).2.comp hg.continuous.continuousOn fun p hp => ⟨mem_univ _, hp.2⟩⟩
  have hW₀ : Wt ⟨u₀, hu₀⟩ = Wt ⟨φ 0, hφI 0⟩ := congrArg Wt (Subtype.ext hφ0.symm)
  have hW₁ : Wt v = Wt ⟨φ 1, hφI 1⟩ := congrArg Wt (Subtype.ext hφ1.symm)
  rw [hW₀, hW₁]
  have hbd : ∀ x, ∀ u v, (endFrame (e (φ u)) x).proj.1 ∈ (𝓡∂ 2).boundary S →
      (endFrame (e (φ v)) x).proj.1 ∈ (𝓡∂ 2).boundary S := fun x u v h =>
    endFrame_mem_boundary_of_family hn (fun j => (he₁ j).1.continuousOn)
      (fun u => hp _ (hφI u)) x h v
  exact (hj.finsum_lifts_eq_of_crossingTimes (c := fun u => c (φ u)) (e := fun u => e (φ u))
    (by omega) hc₁ he₁ (fun u => hp _ (hφI u)) (fun u => (hT _ (hφI u)).isCrossingDrawing)
    (τE := fun j k u => τE j k (φ u)) (fun j k => (hτE j k).comp hφ)
    (fun u j => hE j _ (((hφε u).trans_le (min_le_left _ _)).trans_le (hε₁le j)))
    s₀ (τC := fun i k u => τC i k (φ u)) (fun i k => (hτC i k).comp hφ)
    (fun u i => hC i _ (((hφε u).trans_le (min_le_right _ _)).trans_le (hε₂le i)))
    (fun x => ⟨hbd x 1 0, hbd x 0 1⟩) rfl rfl rfl rfl rfl rfl f hfun).symm

end IsCutMap

end Skein
