/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CollarPartner
import Canon.Lemmas.Skein.Cut.DiffeotopyLift
import Canon.Lemmas.Skein.Cut.Segments
import Canon.Lemmas.Skein.Wall.ArcTransition

/-!
# The two sides of the wall, and the part of a rectangle at an end

Two facts about a cut of a surface along a wall which are used to fit the two half bands at a
segment over the wall to one band.

## Main results

* `Skein.IsWallCut.exists_sides_of_ne`: the two points of the cut surface over a point of the
  wall see the two sides of the wall.
* `Skein.endPart e c`: the reparametrisation `(t, s) ↦ (fromEnd e (c t), s)` of the rectangle
  onto its part at distance at most `c` from the end `e`; the part of a rectangle of a tangle of
  the cut surface at an end over the wall, and its image in the glued surface, are embedded
  rectangles which meet the boundary, respectively the wall, exactly in the end `t = 0`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

namespace Skein

universe u

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {o₁ : Manifold.Orientation (𝓡∂ 2) S₁} {o : Manifold.Orientation (𝓡∂ 2) S}
  {j : S₁ → S} {W : Set S}

/-- **The two points over a wall point see the two sides of the wall.**  Let `x ≠ x'` be points
of the cut surface over the same point of the wall.  Near this point the wall is the zero set of
a continuous function `φ` such that `φ ∘ j` is positive at the points off the boundary near `x`
and negative at the points off the boundary near `x'`. -/
theorem IsWallCut.exists_sides_of_ne (h : IsWallCut o₁ o j W) {x x' : S₁} (hx : j x ∈ W)
    (hne : x' ≠ x) (hx' : j x' = j x) :
    ∃ U ∈ 𝓝 (j x), ∃ φ : S → ℝ, ContinuousOn φ U ∧ W ∩ U = {z ∈ U | φ z = 0} ∧
      ∃ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x',
        (∀ z ∈ V, z ∉ (𝓡∂ 2).boundary S₁ → j z ∈ U ∧ 0 < φ (j z)) ∧
          ∀ z ∈ V', z ∉ (𝓡∂ 2).boundary S₁ → j z ∈ U ∧ φ (j z) < 0 := by
  have hj := h.isCutMap
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  obtain ⟨ec, ψ, hψ, hsrc⟩ := h.isWallCurve.exists_isWallChart hE o (j x) hx
  obtain ⟨g, -, hg, hjg, hgb⟩ := hj.exists_section
  have hb : ec (j x) 0 = 0 := (hψ.mem_wall_iff (j x) hsrc).1 hx
  obtain ⟨y₁, y₂, hy, hy₁, hy₂, ht₁, ht₂⟩ :=
    hj.exists_tendsto_of_wall hψ.isOrientedWallDisc hg hb
  rw [ec.left_inv hsrc] at hy₁ hy₂
  -- the local equation of the wall
  have hκ : ContinuousOn (fun z => ec z 0) ec.source :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn ec.continuousOn
  have hκ0 : ∀ z ∈ ec.source, ec z 0 = 0 → z ∈ W := fun z hz h0 =>
    (hψ.mem_wall_iff z hz).2 h0
  have hWU : W ∩ ec.source = {z ∈ ec.source | ec z 0 = 0} := by
    ext z
    exact ⟨fun hz => ⟨hz.2, (hψ.mem_wall_iff z hz.2).1 hz.1⟩, fun hz => ⟨hκ0 z hz.1 hz.2, hz.1⟩⟩
  -- the sign of the equation near the limit of the lift of a half plane
  have hwall : ∀ b' : EuclideanSpace ℝ (Fin 2), b' 0 ≠ 0 → ec.symm b' ∉ W := fun b' hb' hw =>
    hb' ((hψ.isOrientedWallDisc.2.2.2 b').1 hw)
  have hlift : ∀ b' : EuclideanSpace ℝ (Fin 2), b' 0 ≠ 0 →
      g (ec.symm b') ∉ (𝓡∂ 2).boundary S₁ ∧ ec (j (g (ec.symm b'))) 0 = b' 0 := by
    intro b' hb'
    refine ⟨fun hbd => ?_, by rw [hjg _ (hwall b' hb'), hψ.apply_symm]⟩
    have h1 : ec.symm b' ∈ (𝓡∂ 2).boundary S := (hgb _ (hwall b' hb')).1 hbd
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hψ.isOrientedWallDisc.isInteriorPoint b') h1
  have hpos : ∀ B : Set S₁, B ∈ 𝓝 y₁ → ∃ z ∈ B, z ∉ (𝓡∂ 2).boundary S₁ ∧ 0 < ec (j z) 0 := by
    intro B hB
    have hcl : ec (j x) ∈ closure {b' : EuclideanSpace ℝ (Fin 2) | 0 < b' 0} := by
      have h1 := mem_closure_setOf_pos_mul (σ := 1) one_ne_zero (b := ec (j x)) (by simp [hb])
      simpa using h1
    have hne : (𝓝[{b' : EuclideanSpace ℝ (Fin 2) | 0 < b' 0}] (ec (j x))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨b', hb'B, hb'⟩ := ((ht₁.eventually hB).and self_mem_nhdsWithin).exists
    have hb'0 : 0 < b' 0 := hb'
    obtain ⟨h1, h2⟩ := hlift b' hb'0.ne'
    exact ⟨_, hb'B, h1, by rw [h2]; exact hb'0⟩
  have hneg : ∀ B : Set S₁, B ∈ 𝓝 y₂ → ∃ z ∈ B, z ∉ (𝓡∂ 2).boundary S₁ ∧ ec (j z) 0 < 0 := by
    intro B hB
    have hcl : ec (j x) ∈ closure {b' : EuclideanSpace ℝ (Fin 2) | b' 0 < 0} := by
      have h1 := mem_closure_setOf_pos_mul (σ := -1) (by norm_num) (b := ec (j x))
        (by simp [hb])
      simpa using h1
    have hne : (𝓝[{b' : EuclideanSpace ℝ (Fin 2) | b' 0 < 0}] (ec (j x))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨b', hb'B, hb'⟩ := ((ht₂.eventually hB).and self_mem_nhdsWithin).exists
    have hb'0 : b' 0 < 0 := hb'
    obtain ⟨h1, h2⟩ := hlift b' hb'0.ne
    exact ⟨_, hb'B, h1, by rw [h2]; exact hb'0⟩
  -- neighbourhoods of the two limits on which the equation has one sign
  have hside₁ : ∃ V ∈ 𝓝 y₁, ∀ z ∈ V, z ∉ (𝓡∂ 2).boundary S₁ →
      j z ∈ ec.source ∧ 0 < ec (j z) 0 := by
    obtain ⟨B, hBo, hyB, hBN, hs⟩ := hj.exists_isOpen_sign ec.open_source hκ hκ0
      (y := y₁) (by rw [hy₁]; exact hsrc)
    refine ⟨B, hBo.mem_nhds hyB, fun z hz hzb => ⟨hBN hz, ?_⟩⟩
    rcases hs with hs | hs
    · exact hs z hz hzb
    · obtain ⟨z', hz', hz'b, hpos'⟩ := hpos B (hBo.mem_nhds hyB)
      exact absurd (hs z' hz' hz'b) (not_lt.2 hpos'.le)
  have hside₂ : ∃ V ∈ 𝓝 y₂, ∀ z ∈ V, z ∉ (𝓡∂ 2).boundary S₁ →
      j z ∈ ec.source ∧ ec (j z) 0 < 0 := by
    obtain ⟨B, hBo, hyB, hBN, hs⟩ := hj.exists_isOpen_sign ec.open_source hκ hκ0
      (y := y₂) (by rw [hy₂]; exact hsrc)
    refine ⟨B, hBo.mem_nhds hyB, fun z hz hzb => ⟨hBN hz, ?_⟩⟩
    rcases hs with hs | hs
    · obtain ⟨z', hz', hz'b, hneg'⟩ := hneg B (hBo.mem_nhds hyB)
      exact absurd (hs z' hz' hz'b) (not_lt.2 hneg'.le)
    · exact hs z hz hzb
  obtain ⟨V₁, hV₁, hV₁s⟩ := hside₁
  obtain ⟨V₂, hV₂, hV₂s⟩ := hside₂
  -- the two points are the two limits
  have hxy : x = y₁ ∨ x = y₂ := by
    rcases hj.fibre_le_two x y₁ y₂ hy₁.symm (hy₁.trans hy₂.symm) with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1 hy
    · exact Or.inr h1
  have hx'y : x' = y₁ ∨ x' = y₂ := by
    rcases hj.fibre_le_two x' y₁ y₂ (hx'.trans hy₁.symm) (hy₁.trans hy₂.symm) with h1 | h1 | h1
    · exact Or.inl h1
    · exact absurd h1 hy
    · exact Or.inr h1
  rcases hxy with rfl | rfl
  · have hx'2 : x' = y₂ := hx'y.resolve_left hne
    subst hx'2
    exact ⟨ec.source, ec.open_source.mem_nhds hsrc, fun z => ec z 0, hκ, hWU, V₁, hV₁, V₂, hV₂,
      hV₁s, hV₂s⟩
  · have hx'1 : x' = y₁ := hx'y.resolve_right hne
    subst hx'1
    refine ⟨ec.source, ec.open_source.mem_nhds hsrc, fun z => -(ec z 0), hκ.neg, ?_, V₂, hV₂,
      V₁, hV₁, fun z hz hzb => ⟨(hV₂s z hz hzb).1, neg_pos.2 (hV₂s z hz hzb).2⟩,
      fun z hz hzb => ⟨(hV₁s z hz hzb).1, neg_neg_of_pos (hV₁s z hz hzb).2⟩⟩
    rw [hWU]
    ext z
    simp

/-! ### The part of a rectangle at an end -/

/-- The parameter at a distance from an end determines the distance. -/
theorem KRel.fromEnd_injective (e : Bool) : Injective (KRel.fromEnd e) :=
  (Function.LeftInverse.injective (KRel.fromEnd_fromEnd e))

/-- The parameter at a positive distance `τ` from an end is the parameter of an end exactly when
`τ = 1`. -/
theorem KRel.fromEnd_eq_zero_or_one_iff (e : Bool) {τ : ℝ} (h0 : 0 < τ) :
    KRel.fromEnd e τ = 0 ∨ KRel.fromEnd e τ = 1 ↔ τ = 1 := by
  cases e
  · simp only [KRel.fromEnd_false]
    exact ⟨fun h => h.resolve_left h0.ne', Or.inr⟩
  · simp only [KRel.fromEnd_true]
    constructor
    · rintro (h | h)
      · linarith
      · linarith
    · intro h
      exact Or.inl (by linarith)

/-- The reparametrisation `(t, s) ↦ (fromEnd e (c t), s)` of the plane: it carries the rectangle
`[0, 1] × [-1, 1]` onto the part of the rectangle at distance at most `c` from the end `e`, the
end `t = 0` going to the end `e`. -/
def endPart (e : Bool) (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (KRel.fromEnd e (c * p.1), p.2)

/-- The reparametrisation onto the part at an end is the reparametrisation onto the piece
between the parameter of the end and the parameter at the distance `c` from it. -/
theorem endPart_eq_pieceMap (e : Bool) (c : ℝ) (p : ℝ × ℝ) :
    endPart e c p = pieceMap (KRel.fromEnd e 0) (KRel.fromEnd e c) p := by
  cases e
  · simp [endPart, pieceMap, mul_comm]
  · simp only [endPart, pieceMap, KRel.fromEnd_true, Prod.mk.injEq, and_true]
    ring

/-- The part of the rectangle at an end lies in the rectangle. -/
theorem endPart_mem_bandRect (e : Bool) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : endPart e c p ∈ bandRect :=
  ⟨KRel.fromEnd_mem_Icc e ⟨mul_nonneg hc0 hp.1.1,
    (mul_le_mul hc1 hp.1.2 hp.1.1 zero_le_one).trans (by norm_num)⟩, hp.2⟩

/-- The reparametrisation onto the part at an end is injective. -/
theorem endPart_injective (e : Bool) {c : ℝ} (hc : c ≠ 0) : Injective (endPart e c) := by
  intro p q h
  simp only [endPart, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hc (KRel.fromEnd_injective e h.1)) h.2

/-- The reparametrisation onto the part at an end is smooth. -/
theorem contDiff_endPart (e : Bool) (c : ℝ) : ContDiff ℝ ∞ (endPart e c) := by
  have h : endPart e c = pieceMap (KRel.fromEnd e 0) (KRel.fromEnd e c) :=
    funext (endPart_eq_pieceMap e c)
  rw [h]
  exact contDiff_pieceMap _ _

/-- The differential of the reparametrisation onto the part at an end is injective. -/
theorem injective_fderiv_endPart (e : Bool) {c : ℝ} (hc : c ≠ 0) (p : ℝ × ℝ) :
    Injective (fderiv ℝ (endPart e c) p) := by
  have h : endPart e c = pieceMap (KRel.fromEnd e 0) (KRel.fromEnd e c) :=
    funext (endPart_eq_pieceMap e c)
  rw [h, (hasFDerivAt_pieceMap _ _ p).fderiv]
  refine signMap_injective (sub_ne_zero.2 fun h0 => hc ?_)
  simpa using KRel.fromEnd_injective e h0

/-- A point of a part at an end, shorter than the rectangle, lies on an end of the rectangle
exactly when it lies on the end `t = 0` of the part. -/
theorem fst_endPart_eq_zero_or_one_iff (e : Bool) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (endPart e c p).1 = 0 ∨ (endPart e c p).1 = 1 ↔ p.1 = 0 := by
  constructor
  · intro h
    by_contra h0
    have hp1 : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm h0)
    have h1 : c * p.1 = 1 := (KRel.fromEnd_eq_zero_or_one_iff e (mul_pos hc0 hp1)).1 h
    nlinarith [hp.1.2]
  · intro h
    have h1 : (endPart e c p).1 = endParam e := by
      simp [endPart, h, KRel.fromEnd_zero]
    rw [h1]
    cases e
    · exact Or.inl rfl
    · exact Or.inr rfl

section Tangle

variable {n₁ m₁ : ℕ} {c₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S₁] in
/-- The part of a rectangle of a tangle at an end is smooth on the rectangle. -/
theorem IsTangleParam.contMDiffOn_endPart
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun p => a₁ k (endPart e c p)) bandRect :=
  (h₁.1.2.1 k).comp (contDiff_endPart e c).contMDiff.contMDiffOn
    fun _ hp => endPart_mem_bandRect e hc0 hc1 hp

omit [IsManifold (𝓡∂ 2) ∞ S₁] in
/-- The part of a rectangle of a tangle at an end has injective differential. -/
theorem IsTangleParam.injective_mfderivWithin_endPart
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun p => a₁ k (endPart e c p)) bandRect p) := by
  have hq := endPart_mem_bandRect e hc0.le hc1 hp
  have hu := TangleStack.uniqueMDiffOn_bandRect p hp
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (endPart e c) p :=
    (contDiff_endPart e c).contMDiff.mdifferentiableAt (by simp)
  have hcomp : (fun p => a₁ k (endPart e c p)) = a₁ k ∘ endPart e c := rfl
  rw [hcomp, mfderivWithin_comp p ((h₁.1.2.1 k _ hq).mdifferentiableWithinAt (by simp))
    hm.mdifferentiableWithinAt (fun _ hp' => endPart_mem_bandRect e hc0.le hc1 hp') hu,
    mfderivWithin_eq_mfderiv hu hm, mfderiv_eq_fderiv]
  exact (h₁.1.2.2.1 k _ hq).comp (injective_fderiv_endPart e hc0.ne' p)

omit [IsManifold (𝓡∂ 2) ∞ S₁] in
/-- A point of the part of a rectangle of a tangle at an end, shorter than the rectangle, is a
boundary point exactly when it lies on the end. -/
theorem IsTangleParam.endPart_mem_boundary_iff
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    a₁ k (endPart e c p) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) ↔ p.1 = 0 := by
  rw [h₁.1.2.2.2.2.1 k _ (endPart_mem_bandRect e hc0.le hc1.le hp)]
  exact fst_endPart_eq_zero_or_one_iff e hc0 hc1 hp

variable (hj : IsCutMap j W)
include hj

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The image in the glued surface of the part of a rectangle at an end is smooth on the
rectangle. -/
theorem IsCutMap.contMDiffOn_prodMap_endPart
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p => Prod.map j id (a₁ k (endPart e c p))) bandRect :=
  hj.contMDiff_prodMap.comp_contMDiffOn (h₁.contMDiffOn_endPart k e hc0 hc1)

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The image in the glued surface of the part of a rectangle at an end has injective
differential. -/
theorem IsCutMap.injective_mfderivWithin_prodMap_endPart
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun p => Prod.map j id (a₁ k (endPart e c p))) bandRect p) := by
  have hu := TangleStack.uniqueMDiffOn_bandRect p hp
  have hcomp : (fun p => Prod.map j id (a₁ k (endPart e c p))) =
      Prod.map j (id : ℝ → ℝ) ∘ fun p => a₁ k (endPart e c p) := rfl
  rw [hcomp, mfderiv_comp_mfderivWithin p (hj.contMDiff_prodMap.mdifferentiableAt (by simp))
    ((h₁.contMDiffOn_endPart k e hc0.le hc1 p hp).mdifferentiableWithinAt (by simp)) hu]
  exact (hj.injective_mfderiv_prodMap _).comp
    (h₁.injective_mfderivWithin_endPart k e hc0 hc1 hp)

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of the image of the part of a rectangle at an end over the wall lies over the wall
exactly when it lies on the end. -/
theorem IsCutMap.prodMap_endPart_mem_wall_iff
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool)
    (hk : j (a₁ k (KRel.fromEnd e 0, 0)).1 ∈ W) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (Prod.map j id (a₁ k (endPart e c p))).1 ∈ W ↔ p.1 = 0 := by
  constructor
  · intro hw
    have hb : a₁ k (endPart e c p) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) :=
      (hj.mem_boundary_prod_iff _).2 (Or.inr hw)
    exact (h₁.endPart_mem_boundary_iff k e hc0 hc1 hp).1 hb
  · intro h0
    have h1 : endPart e c p = (KRel.fromEnd e 0, p.2) := by simp [endPart, h0]
    have h2 : (a₁ k (KRel.fromEnd e 0, p.2)).1 = (a₁ k (KRel.fromEnd e 0, 0)).1 := by
      rw [KRel.fromEnd_zero]
      exact (h₁.2.1 k _ (endParam_mem e) p.2 hp.2).2
    change j (a₁ k (endPart e c p)).1 ∈ W
    rw [h1, h2]
    exact hk

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The image in the glued surface of the part of a rectangle at an end, shorter than the
rectangle, is injective. -/
theorem IsCutMap.injOn_prodMap_endPart
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) (k : Fin m₁) (e : Bool) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    InjOn (fun p => Prod.map j id (a₁ k (endPart e c p))) bandRect := by
  intro p hp q hq hpq
  have hpq' : Prod.map j (id : ℝ → ℝ) (a₁ k (endPart e c p)) =
      Prod.map j id (a₁ k (endPart e c q)) := hpq
  have hmem : ∀ {r : ℝ × ℝ}, r ∈ bandRect → endPart e c r ∈ bandRect := fun hr =>
    endPart_mem_bandRect e hc0.le hc1.le hr
  by_cases hb : a₁ k (endPart e c p) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ)
  · -- both points lie on the end, at the same height
    have hbq : a₁ k (endPart e c q) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
      by_contra hbq
      exact hbq (hj.prodMap_eq_of_notMem_boundary hpq'.symm hbq ▸ hb)
    have hp0 := (h₁.endPart_mem_boundary_iff k e hc0 hc1 hp).1 hb
    have hq0 := (h₁.endPart_mem_boundary_iff k e hc0 hc1 hq).1 hbq
    have h1 : ∀ {r : ℝ × ℝ}, r.1 = 0 → endPart e c r = (endParam e, r.2) := fun hr => by
      simp [endPart, hr, KRel.fromEnd_zero]
    have h2 : (a₁ k (endParam e, p.2)).2 = (a₁ k (endParam e, q.2)).2 := by
      have := congrArg Prod.snd hpq'
      simpa [h1 hp0, h1 hq0] using this
    exact Prod.ext (hp0.trans hq0.symm)
      ((h₁.2.2.1 k _ (endParam_mem e)).injOn hp.2 hq.2 h2)
  · have h1 := hj.prodMap_eq_of_notMem_boundary hpq' hb
    exact endPart_injective e hc0.ne' ((h₁.1.2.2.2.1 k k _ (hmem hp) _ (hmem hq) h1).2)

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The images of the parts of two rectangles at two different ends, of lengths
with sum less than one, meet only in points of these ends. -/
theorem IsCutMap.prodMap_endPart_eq
    (h₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) c₁ a₁) {k k' : Fin m₁} {e e' : Bool}
    (hne : (k', e') ≠ (k, e)) {c c' : ℝ} (hc0 : 0 < c) (hc0' : 0 < c') (hcc : c + c' < 1)
    {p p' : ℝ × ℝ} (hp : p ∈ bandRect) (hp' : p' ∈ bandRect)
    (h : Prod.map j id (a₁ k (endPart e c p)) = Prod.map j id (a₁ k' (endPart e' c' p'))) :
    p.1 = 0 ∧ p'.1 = 0 := by
  have hc1 : c < 1 := by linarith
  have hc1' : c' < 1 := by linarith
  have hb : a₁ k (endPart e c p) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
    by_contra hb
    have h1 := hj.prodMap_eq_of_notMem_boundary h hb
    obtain ⟨rfl, h2⟩ := h₁.1.2.2.2.1 k k' _ (endPart_mem_bandRect e hc0.le hc1.le hp) _
      (endPart_mem_bandRect e' hc0'.le hc1'.le hp') h1
    have he : e' = !e := by
      cases e <;> cases e' <;> simp_all
    subst he
    have h3 : KRel.fromEnd e (c * p.1) = KRel.fromEnd e (1 - c' * p'.1) := by
      have := congrArg Prod.fst h2
      simpa [endPart, KRel.fromEnd_not] using this
    have h4 := KRel.fromEnd_injective e h3
    nlinarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2, mul_le_of_le_one_right hc0.le hp.1.2,
      mul_le_of_le_one_right hc0'.le hp'.1.2]
  have hb' : a₁ k' (endPart e' c' p') ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S₁ × ℝ) := by
    by_contra hb'
    exact hb' (hj.prodMap_eq_of_notMem_boundary h.symm hb' ▸ hb)
  exact ⟨(h₁.endPart_mem_boundary_iff k e hc0 hc1 hp).1 hb,
    (h₁.endPart_mem_boundary_iff k' e' hc0' hc1' hp').1 hb'⟩

end Tangle

end Skein
