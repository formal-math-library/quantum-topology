/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.FanPreimage
import Canon.Lemmas.QuantumTrace.BadArc.FanStates
import Canon.Lemmas.QuantumTrace.BadArc.FanTransverse
import Canon.Lemmas.QuantumTrace.Lead.StatedStack
import Canon.Lemmas.QuantumTrace.Lead.CutArcTrans
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.QuantumTrace.CornerArcExists
import Canon.Lemmas.Skein.FaceLiftPieces
import Canon.Lemmas.Manifold.HalfSpaceCurve

/-!
# The state sum of the band over a half-circle around a cusp on the boundary

Let `ρ₀` be the triangular decomposition of the stated skein algebra of a glued space of ideal
triangles.  Around a cusp on the boundary the corners of the triangles form a fan of `n`
corners (`Surface.IdealRealization.IsBoundaryFan`), and the half-circle of radius `ρ` around
the cusp, run at constant speed in the chart around the cusps, crosses these corners one after
the other: on the `j`-th of `n` equal parts of `[0, 1]` it is the arc of the circle around the
vertex of the corner `j`.  The vertical band of half-width `w`, `2 w n < 1`, over the
half-circle, with the height `t`, is vertically transverse to the inner edges
(`Surface.IdealRealization.isJointlyVerticallyTransverse_arcTangle_fan`); its lifts to the
triangles are made of the bands over these arcs
(`Surface.IdealRealization.IsBoundaryFan.preimage_band_eq`), with a state at each crossing.
When the band has the state `-` at its first end and the state `+` at its second end, every
lift has a piece which goes from the state `-` to the state `+`
(`Surface.IdealRealization.IsBoundaryFan.exists_mem_ends_of_isFaceLift`): a vertical arc around
a vertex of a triangle with these states.  The class of the part of a lift in one triangle is
the word of the corner generators of its pieces, so this arc is a factor of it, and every
family of linear maps on the stated skein algebra of the triangle which kill the products with
such a factor kills the image of the band under `ρ₀`.

## Main statements

* `Skein.isTangleParam_fanArc_modelTriangle`: the bands over the arcs of the corners of a fan
  in one triangle form a boundary tangle.
* `Skein.exists_mk_eq_wordProd_of_fanArc`: the class of a stated tangle with these bands is
  the word of the corner generators of the arcs, the one of the greatest position first.
* `Skein.IsTriangularDecomposition.map_apply_mk_eq_zero_of_fan`: the image under the triangular
  decomposition of the band with the states `-` and `+` is killed.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v

noncomputable section

namespace Surface

/-- Two different levels `N / n` and `N' / n` are more than `2 w` apart when `2 w n < 1`. -/
theorem add_lt_abs_div_sub_div {n : ℕ} {w : ℝ} (hn : 0 < n) (hw' : 2 * w * n < 1) {N N' : ℕ}
    (h : N ≠ N') : w + w < |(N : ℝ) / n - (N' : ℝ) / n| := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : (1 : ℝ) ≤ |(N : ℝ) - N'| := by
    have h1 := Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne h) : (N : ℤ) - N' ≠ 0)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|(N : ℤ) - N'| : ℤ) : ℝ) := Int.cast_le.2 h1
    simpa using h2
  rw [← sub_div, abs_div, abs_of_pos hnpos, lt_div_iff₀ hnpos]
  linarith

namespace IdealRealization

open Skein

/-- The arc of the circle around the vertex `i` of the model triangle starts on the side `i`. -/
theorem fanArc_zero_mem_edgeSet {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) :
    fanArc modelTriangleSide.{u} PUnit.unit ρ i 0 ∈ ModelTriangle.triangulation.{u}.edgeSet i := by
  rw [fanArc_apply PUnit.unit hρ hρ' i (left_mem_Icc.2 zero_le_one)]
  exact ModelTriangle.triangulation.{u}.faceMap_mem_edgeSet (f := ()) (k := i)
    (fanPoint_zero_add_two ρ i)

/-- The arc of the circle around the vertex `i` of the model triangle ends on the side
`i + 2`. -/
theorem fanArc_one_mem_edgeSet {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) :
    fanArc modelTriangleSide.{u} PUnit.unit ρ i 1 ∈
      ModelTriangle.triangulation.{u}.edgeSet (i + 2) := by
  rw [fanArc_apply PUnit.unit hρ hρ' i (right_mem_Icc.2 zero_le_one)]
  refine ModelTriangle.triangulation.{u}.faceMap_mem_edgeSet (f := ()) (k := i + 2) ?_
  have e : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
  rw [e]
  exact fanPoint_one_add_one ρ i

/-- The arc of a circle around a vertex of the model triangle meets the boundary of the triangle
at its two ends only. -/
theorem fanArc_modelTriangle_mem_boundary_iff {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    fanArc modelTriangleSide.{u} PUnit.unit ρ i s ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ↔
      s = 0 ∨ s = 1 := by
  rw [fanArc_apply PUnit.unit hρ hρ' i hs, mk_mem_boundary_iff]
  have hbd : ∀ j, IsBoundarySide modelTriangleSide.{u} PUnit.unit j :=
    fun j q hq => Prod.ext (Subsingleton.elim _ _) hq
  constructor
  · rintro ⟨j, hj, -⟩
    by_contra hne
    push Not at hne
    have hs' : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs.1 (Ne.symm hne.1), lt_of_le_of_ne hs.2 hne.2⟩
    exact (fanPoint_pos hρ hρ' i hs' (j + 2)).ne' hj
  · rintro (rfl | rfl)
    · exact ⟨i, fanPoint_zero_add_two ρ i, hbd i⟩
    · refine ⟨i + 2, ?_, hbd _⟩
      have e : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
      change fanPoint ρ i 1 (i + 2 + 2) = 0
      rw [e]
      exact fanPoint_one_add_one ρ i

/-- Two arcs of circles of the same radius around vertices of the model triangle meet only if
they are arcs around the same vertex, at the same parameter. -/
theorem eq_of_fanArc_modelTriangle_eq {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {i i' : Fin 3}
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : fanArc modelTriangleSide.{u} PUnit.unit ρ i s =
      fanArc modelTriangleSide.{u} PUnit.unit ρ i' s') : i = i' ∧ s = s' := by
  rw [fanArc_apply PUnit.unit hρ hρ' i hs, fanArc_apply PUnit.unit hρ hρ' i' hs'] at h
  have hx : fanPoint ρ i s = fanPoint ρ i' s' := by
    rcases (mk_eq_mk_iff sideLeTwo_modelTriangleSide.{u}).1 h with ⟨-, e⟩ | ⟨l, l', hne, hl, -⟩
    · exact congrArg Subtype.val e
    · exact absurd (Prod.ext (Subsingleton.elim _ _) hl) hne
  obtain rfl := eq_of_fanPoint_eq hρ hρ' hs hs' hx
  exact ⟨rfl, injOn_fanPoint hρ i hs hs' hx⟩

/-- **The arc of a circle around a vertex of the model triangle is regular**: its velocity
within `[0, 1]` does not vanish, at the two ends on the sides either. -/
theorem mfderivWithin_fanArc_modelTriangle_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    (i : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fanArc modelTriangleSide.{u} PUnit.unit ρ i) (Icc 0 1) s ≠
      0 := by
  obtain ⟨β, hβ, hβx⟩ := ModelTriangle.exists_contMDiff_barycentric.{u}
  have hcomp : ∀ s' ∈ Icc (0 : ℝ) 1,
      ((fun z => β z (i + 2)) ∘ fanArc modelTriangleSide.{u} PUnit.unit ρ i) s' =
        fanPoint ρ i s' (i + 2) := by
    intro s' hs'
    change β (fanArc _ _ ρ i s') (i + 2) = _
    rw [fanArc_apply PUnit.unit hρ hρ' i hs', ← ModelTriangle.triangulation_faceMap, hβx]
  refine Manifold.mfderivWithin_ne_zero_of_comp (π := fun z => β z (i + 2))
    ((hβ (i + 2)).mdifferentiableAt (by simp))
    ((contMDiffOn_fanArc PUnit.unit hρ hρ' i s hs).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_Icc zero_lt_one s hs)
    (((hasDerivAt_fanPoint_add_two ρ i s).hasDerivWithinAt).congr hcomp (hcomp s hs)) ?_
  have hc : 0 < Real.cos (Real.pi / 3 * s) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have := mul_nonneg (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 3)).le hs.1
      linarith [Real.pi_pos]
    · have : Real.pi / 3 * s ≤ Real.pi / 3 * 1 :=
        mul_le_mul_of_nonneg_left hs.2 (div_pos Real.pi_pos (by norm_num)).le
      linarith [Real.pi_pos]
  positivity

variable {ι : Type u} [Finite ι] {E : Type v} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {c₀ : (ι ⊕ ι) × Fin 3} {n : ℕ} {a : ℕ → ι} {k : ℕ → Fin 3}

/-- The arriving end of the arc of a corner of a fan and the leaving end of the arc of the next
corner, when both corners lie in one triangle, lie on different sides of the model triangle. -/
theorem IsBoundaryFan.connectedComponentIn_fanArc_ne
    (hF : IsBoundaryFan hs.out c₀ n a k) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) {j : ℕ}
    (hj : j + 1 < n) (ha : a (j + 1) = a j) :
    connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u})
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 1) ≠
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u})
        (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (j + 1)) 0) := by
  have hne : k j + 2 ≠ k (j + 1) := fun e => (hF.side_eq hj).1 (Prod.ext ha e.symm)
  exact IdealTriangulation.connectedComponentIn_boundary_ne ModelTriangle.triangulation.{u} ()
    (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u}) hne
    (fanArc_one_mem_edgeSet hρ hρ' _) (fanArc_zero_mem_edgeSet hρ hρ' _)

end IdealRealization

end Surface

namespace Skein

open Surface Surface.IdealRealization

variable {ι : Type u} [Finite ι] {E : Type v} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {c₀ : (ι ⊕ ι) × Fin 3} {n : ℕ} {a : ℕ → ι} {k : ℕ → Fin 3}

/-- **The arcs of a fan in one triangle form a boundary tangle.**  Let the corners
`(a (idx q), k (idx q))` of the fan of a cusp on the boundary, for the strictly increasing
positions `idx q`, lie in one triangle.  The vertical bands of half-width `w`, `2 w n < 1`,
over the arcs of the circles of radius `ρ` around the vertices of these corners in the model
triangle, the band at the position `j` rising from the height `j / n` to the height
`(j + 1) / n`, form a boundary tangle of the thickened model triangle. -/
theorem isTangleParam_fanArc_modelTriangle (hF : IsBoundaryFan hs.out c₀ n a k) {ρ w : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w) (hw' : 2 * w * n < 1) {f : ι} {m : ℕ}
    {idx : Fin m → ℕ} (hidx : StrictMono idx) (hn : ∀ q, idx q < n) (ha : ∀ q, a (idx q) = f) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u}) (fun i : Fin 0 => i.elim0)
      (fun q : Fin m => verticalBand (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (idx q)))
        (fun s => (idx q + s) / n) w) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- two different levels are more than the width of two bands apart
  have hlev : ∀ N N' : ℕ, N ≠ N' → w + w < |(N : ℝ) / n - (N' : ℝ) / n| :=
    fun N N' hNN => add_lt_abs_div_sub_div hF.pos hw' hNN
  -- the two ends of consecutive corners in one triangle lie on different sides
  have hside : ∀ q q' : Fin m, idx q' = idx q + 1 →
      connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u})
          (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (idx q)) 1) ≠
        connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u})
          (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (idx q')) 0) := by
    intro q q' hqq
    rw [hqq]
    refine hF.connectedComponentIn_fanArc_ne hρ hρ' (hqq ▸ hn q') ?_
    rw [← hqq, ha, ha]
  refine isTangleParam_verticalArcs (r := fun _ => w) (isBandFamily_fin_zero _ _) ?_
    (fun q => contMDiffOn_fanArc PUnit.unit hρ hρ' _)
    (fun q s hs' => mfderivWithin_fanArc_modelTriangle_ne_zero hρ hρ' _ hs')
    (fun q => ?_) (fun _ => hw) ?_
    (fun q s hs' => fanArc_modelTriangle_mem_boundary_iff hρ hρ' _ hs')
    (fun q => ⟨(fanArc_modelTriangle_mem_boundary_iff hρ hρ' _ h0).2 (Or.inl rfl),
      (fanArc_modelTriangle_mem_boundary_iff hρ hρ' _ h1).2 (Or.inr rfl)⟩) ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · exact ((contDiff_const.add contDiff_id).div_const _).contDiffOn
  · intro q q' s hs' s' hs'' e
    obtain ⟨e1, e2⟩ := eq_of_fanArc_modelTriangle_eq hρ hρ' hs' hs'' e
    exact Or.inl ⟨hidx.injective (hF.eq_of_eq (hn q) (hn q') ((ha q).trans (ha q').symm) e1), e2⟩
  · intro q q' t ht t' ht' hcomp
    by_cases hqq : q = q' ∧ t = t'
    · exact Or.inl hqq
    right
    have hq : t = t' → idx q ≠ idx q' := fun e e' => hqq ⟨hidx.injective e', e⟩
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · simpa using hlev _ _ (hq rfl)
    · have hne : idx q ≠ idx q' + 1 := fun e => hside q' q e hcomp.symm
      have := hlev _ _ hne
      push_cast at this
      simpa using this
    · have hne : idx q + 1 ≠ idx q' := fun e => hside q q' e.symm hcomp
      have := hlev _ _ hne
      push_cast at this
      simpa using this
    · have hne : idx q + 1 ≠ idx q' + 1 := fun e => hq rfl (Nat.succ_injective e)
      have := hlev _ _ hne
      push_cast at this
      simpa using this

section Word

variable {R : Type*} [CommRing R] {r₀ : Rˣ}
  {ψ : TriangleAlgebra R r₀ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r₀}

/-- **The class of the arcs of a fan in one triangle.**  A stated tangle of the model triangle
whose bands are the vertical bands over the arcs of the corners `(a (idx q), k (idx q))` of a
fan which lie in one triangle has the ends of these bands, with some states `σ`, and its class
is the word of the corner generators `(k (idx q) + 2, σ q false, σ q true)`, the one of the
greatest position first. -/
theorem exists_mk_eq_wordProd_of_fanArc (hψ : IsCornerArcPresentation r₀ ψ)
    (hF : IsBoundaryFan hs.out c₀ n a k) {ρ w : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w) (hw' : 2 * w * n < 1) {f : ι} {m : ℕ}
    {idx : Fin m → ℕ} (hidx : StrictMono idx) (hn : ∀ q, idx q < n) (ha : ∀ q, a (idx q) = f)
    {T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hB : T.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun q : Fin m => verticalBand (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (idx q)))
        (fun s => (idx q + s) / n) w)) :
    ∃ σ : Fin m → Bool → ℤˣ,
      T.1.2 = bandEnds (fun q : Fin m =>
        verticalBand (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (idx q)))
          (fun s => (idx q + s) / n) w) σ ∧
      StatedSkein.mk ModelTriangle.orientation.{u} R r₀ T =
        ψ (TriangleAlgebra.wordProd R r₀
          (List.ofFn fun q => ((k (idx q) + 2, σ q false, σ q true) : TriangleGen)).reverse) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hF.pos
  have hp := isTangleParam_fanArc_modelTriangle hF hρ hρ' hw hw' hidx hn ha
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bandSystemSet_eq hp hB
  have hT : IsStatedArcFamily T
      (fun q : Fin m => fanArc modelTriangleSide.{u} PUnit.unit ρ (k (idx q)))
      (fun (q : Fin m) (s : ℝ) => (idx q + s) / n) w σ := by
    refine ⟨hw, fun q => contMDiffOn_fanArc PUnit.unit hρ hρ' _,
      fun q s hs' => mfderivWithin_fanArc_modelTriangle_ne_zero hρ hρ' _ hs',
      fun q => ((contDiff_const.add contDiff_id).div_const _).contDiffOn, ?_, hp,
      Subtype.ext (Prod.ext hB hσ)⟩
    intro q q' s hs' s' hs'' e
    obtain ⟨e1, e2⟩ := eq_of_fanArc_modelTriangle_eq hρ hρ' hs' hs'' e
    exact ⟨hidx.injective (hF.eq_of_eq (hn q) (hn q') ((ha q).trans (ha q').symm) e1), e2⟩
  refine ⟨σ, hσ, ?_⟩
  have hgen : ∀ (i : Fin 3) (ε ε' : ℤˣ), arcGen i (i + 2) ε ε' = (i + 2, ε, ε') := by
    intro i ε ε'
    have h := arcGen_add_one (i + 2) ε ε'
    have e : i + 2 + 1 = i := by fin_cases i <;> rfl
    rwa [e] at h
  have hne2 : ∀ i : Fin 3, i ≠ i + 2 := by decide
  have key := hT.mk_eq_wordProd r₀ hψ (a := fun q => k (idx q)) (b := fun q => k (idx q) + 2)
    (fun q => hne2 _) (fun q => fanArc_zero_mem_edgeSet hρ hρ' _)
    (fun q => fanArc_one_mem_edgeSet hρ hρ' _) ?_
  · simpa only [hgen] using key
  · rintro ⟨q, e⟩ ⟨q', e'⟩ hcomp hqq
    have hlt : idx q < idx q' := hidx hqq
    change (idx q + endParam e) / (n : ℝ) < (idx q' + endParam e') / (n : ℝ)
    rw [div_lt_div_iff_of_pos_right hnpos]
    have hlt' : (idx q : ℝ) + 1 ≤ idx q' := by exact_mod_cast hlt
    cases e <;> cases e' <;> simp only [endParam, cond_true, cond_false]
    · linarith
    · linarith
    · have hne : idx q + 1 ≠ idx q' := by
        intro e
        have hj : idx q + 1 < n := e ▸ hn q'
        refine hF.connectedComponentIn_fanArc_ne hρ hρ' hj ?_ ?_
        · rw [e, ha, ha]
        · rw [e]
          exact hcomp
      have hlt'' : idx q + 1 < idx q' := lt_of_le_of_ne hlt hne
      have : (idx q : ℝ) + 1 + 1 ≤ idx q' := by exact_mod_cast hlt''
      linarith
    · linarith

end Word

variable [Nonempty ι]

open scoped TensorProduct in
/-- **The triangular decomposition kills the band over a half-circle around a cusp on the
boundary with the states `-` and `+`.**  Let `ρ₀` be the triangular decomposition of the stated
skein algebra of a glued space of ideal triangles, and let the linear maps `φ i` on the stated
skein algebra of the triangle vanish on every product which has as a factor a vertical arc
around a vertex with the state `-` on its first side and the state `+` on its second side.  Let
`γ` run, in the chart around the cusps, through the half-circle of radius `ρ` around the centre
of a cusp on the boundary, from the boundary side which leaves the cusp to the one which arrives
at it.  Then the tensor product of the `φ i` vanishes on the image under `ρ₀` of the class of
the vertical band of half-width `w` over `γ` with the height `t`, the states being `-` at the
first end and `+` at the second end: the band crosses the corners at the cusp one after the
other, and in every lift to the triangles one of its pieces goes from the state `-` to the state
`+`. -/
theorem IsTriangularDecomposition.map_apply_mk_eq_zero_of_fan
    {hsurj : ∀ e, ∃ i k, side i k = e} {R : Type*} [CommRing R] {r : Rˣ}
    {ρ₀ : StatedSkein (IdealRealization.orientation (side := side)) R r →ₐ[R]
      ⨂[R] _ : ι, StatedSkein ModelTriangle.orientation.{u} R r}
    (hρ₀ : IsTriangularDecomposition (IdealTriangulation.ofSide side hsurj hs.out)
      ModelTriangle.triangulation.{u} ρ₀)
    {A : Type*} [AddCommGroup A] [Module R A]
    (φ : ι → StatedSkein ModelTriangle.orientation.{u} R r →ₗ[R] A)
    (hφ : ∀ (i : ι) (x y : StatedSkein ModelTriangle.orientation.{u} R r)
      (K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}) (p₁ p₂ : ModelTriangle.{u} × ℝ)
      (k : Fin 3), K.IsVerticalArc p₁ p₂ (-1) 1 →
      p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (k + 1) →
      p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet k →
      φ i (x * StatedSkein.mk ModelTriangle.orientation.{u} R r K * y) = 0)
    {f : ι} {i : Fin 3}
    (hm : CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι) (Sum.inl f, i))
    {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w)
    (hw' : w * CuspCycle.per (doublePerm hs.out) (Sum.inl f, i) < 1)
    {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
      bCuspCentre hs.out (Sum.inl f, i) +
        ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I))
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ (fun t => t) w)) :
    PiTensorProduct.map φ
      (ρ₀ (StatedSkein.mk IdealRealization.orientation R r (arcTangle h (-1) 1))) = 0 := by
  classical
  obtain ⟨n, a, k, hF⟩ := exists_isBoundaryFan hs.out hm
  have hw2 : 2 * w * n < 1 := by
    rw [hF.per_eq] at hw'
    push_cast at hw'
    linarith
  have hm1 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, χ, hχ, -, hsum⟩ := hρ₀
  rw [hsum _ (isJointlyVerticallyTransverse_arcTangle_fan hsurj hm hρ hρ' hw hw' hγ h _ _ hχ)]
  refine finsum_mem_induction (fun x => PiTensorProduct.map φ x = 0) (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) fun L hL => ?_
  rw [PiTensorProduct.map_tprod]
  -- a piece of the lift which goes from the state `-` to the state `+`
  obtain ⟨j, hj, hj0, hj1⟩ := hF.exists_mem_ends_of_isFaceLift hχ hρ hρ' hw hγ h hL
  -- the pieces in the triangle of this piece, in the order of their positions
  obtain ⟨m, idx, hidx, hrange⟩ : ∃ (m : ℕ) (idx : Fin m → ℕ), StrictMono idx ∧
      ∀ j', (j' < n ∧ a j' = a j) ↔ ∃ q, idx q = j' := by
    refine ⟨_, fun q => ((Finset.range n).filter fun j' => a j' = a j).orderEmbOfFin rfl q,
      (OrderEmbedding.strictMono _), fun j' => ?_⟩
    have hr : (∃ q, ((Finset.range n).filter fun j' => a j' = a j).orderEmbOfFin rfl q = j') ↔
        j' ∈ (Finset.range n).filter fun j' => a j' = a j := by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin _ rfl]
      rfl
    rw [hr, Finset.mem_filter, Finset.mem_range]
  have hn : ∀ q, idx q < n := fun q => ((hrange (idx q)).2 ⟨q, rfl⟩).1
  have ha : ∀ q, a (idx q) = a j := fun q => ((hrange (idx q)).2 ⟨q, rfl⟩).2
  have hB : (L (a j)).1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun q : Fin m =>
        verticalBand (fanArc modelTriangleSide.{u} PUnit.unit ρ (k (idx q)))
          (fun s => (idx q + s) / n) w) := by
    rw [hL.1, arcTangle_bands]
    exact hF.preimage_band_eq hρ hρ' hγ w hχ hn ha fun j' hj' haj' => (hrange j').1 ⟨hj', haj'⟩
  obtain ⟨ψ, hψ⟩ := exists_isCornerArcPresentation.{u} R r
  obtain ⟨σ, hσ, hword⟩ :=
    exists_mk_eq_wordProd_of_fanArc hψ hF hρ hρ' hw hw2 hidx hn ha hB
  obtain ⟨q, hq⟩ := (hrange j).1 ⟨hj, rfl⟩
  -- the states of the piece
  have hσ0 : σ q false = -1 := by
    have h2 : (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 0, (j : ℝ) / n) ∈
        (L (a j)).1.2 (σ q false) := by
      rw [hσ]
      exact ⟨q, 0, hm1, Or.inl ⟨rfl, by simp [verticalBand, hq]⟩⟩
    exact (L (a j)).eq_of_mem_ends h2 hj0
  have hσ1 : σ q true = 1 := by
    have h2 : (fanArc modelTriangleSide.{u} PUnit.unit ρ (k j) 1, ((j : ℝ) + 1) / n) ∈
        (L (a j)).1.2 (σ q true) := by
      rw [hσ]
      exact ⟨q, 0, hm1, Or.inr ⟨rfl, by simp [verticalBand, hq]⟩⟩
    exact (L (a j)).eq_of_mem_ends h2 hj1
  -- the generator of the piece is a letter of the word of the triangle
  have hin : ((k j + 2, -1, 1) : TriangleGen) ∈
      (List.ofFn fun q => ((k (idx q) + 2, σ q false, σ q true) : TriangleGen)).reverse := by
    rw [List.mem_reverse, List.mem_ofFn]
    exact ⟨q, by rw [hq, hσ0, hσ1]⟩
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hin
  obtain ⟨K, p₁, p₂, hK, hp₁, hp₂⟩ :=
    exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation.{u} (k j + 2) (-1) 1
  refine MultilinearMap.map_coord_zero _ (a j) ?_
  rw [hword, hl, TriangleAlgebra.wordProd_append, TriangleAlgebra.wordProd_cons, map_mul ψ,
    map_mul ψ, hψ (k j + 2) (-1) 1 K p₁ p₂ hK hp₁ hp₂, ← mul_assoc]
  exact hφ (a j) _ _ K p₁ p₂ (k j + 2) hK hp₁ hp₂

end Skein
