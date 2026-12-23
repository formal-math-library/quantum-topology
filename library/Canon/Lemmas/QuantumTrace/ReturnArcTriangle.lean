/-
The value of a returning arc of a smooth triangle.
-/
import Canon.QuantumTrace.Trace
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.Skein.BigonCapProduct
import Canon.Lemmas.Skein.VerticalArcEmbedding
import Canon.Lemmas.QuantumTrace.CornerStrip
import Canon.Lemmas.QuantumTrace.ReturnArcClass
import Canon.Lemmas.QuantumTrace.Unique.ArcSingle

/-!
# The value of a returning arc of a triangle

Let a smooth ideal triangulation of an oriented surface have one face, whose three sides are
three different edges, so that the surface is a triangle.  A vertical arc whose two ends lie on
the same side of the triangle, the higher end coming first in the direction of the side, is a
scalar of the stated skein algebra: `0` when the two states are equal, `-q^(5/2)` when the higher
end has the state `+` and `q^(1/2)` when it has the state `-`.  When the lower end comes first
the arc is a trivial arc, and it is the scalar obtained from the former by inverting the
parameter, for the same states of the first and of the second end along the side.

## Main statements

* `Skein.Bigon.isVerticalArc_reflectedCapTangle`, `Skein.Bigon.isVerticalArc_returnCapTangle`:
  the reflected trivial arc and the trivial arc of the bigon are vertical arcs.
* `Skein.Bigon.mk_reflectedCapTangle_eq_returnValue`,
  `Skein.Bigon.mk_returnCapTangle_eq_returnValue`: their three values, in one formula.
* `Skein.StatedSkein.mk_returnArc`: the value of a returning arc of a smooth triangle whose
  higher end comes first along the side.
* `Skein.StatedSkein.mk_returnArc_of_lt`: the value of a returning arc of a smooth triangle
  whose lower end comes first along the side.

## Proof

The bigon embeds in the triangle with its left edge in the given side, the direction of the side
being the downward direction of the edge (`Skein.exists_isMarkedEmbedding_bigon_side`).  The
image of the reflected trivial arc of the bigon is a returning arc on that side with its higher
end first, and the image of the trivial arc is one with its lower end first.  So the image is
isotopic to the given arc (`Skein.StatedTangle.class_eq_of_returnArc`), and its class is the
image of the class of the arc of the bigon under the linear map induced by the embedding, which
sends the empty tangle to the empty tangle.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The reflected trivial arc at the left edge of the bigon is a vertical arc from its end over
the point `(0, 0)`, at the height `0`, to its end over the point `(0, 1)`, at the height `1`. -/
theorem isVerticalArc_reflectedCapTangle {L : Type*} (τ : Bool → L) :
    (reflectedCapTangle τ).IsVerticalArc (((0 : Icc (0 : ℝ) 1), (0 : ℝ)), 0)
      (((0 : Icc (0 : ℝ) 1), (1 : ℝ)), 1) (τ false) (τ true) := by
  have hfam := isRibbonFamily_leftArc (H := fun t => t) contDiffOn_id (by norm_num)
  refine ⟨ribbonBand (capX 0) (fun t => t) (fun t => t), hfam.isTangleParam _, ?_,
    fun t _ s _ => rfl, fun t _ s _ s' _ hss' => ?_, fun t _ t' _ e => ?_, ?_, ?_⟩
  · refine Prod.ext rfl (congrArg (bandEnds _) (funext fun _ => funext fun b => ?_))
    cases b <;> rfl
  · change t + 1 / 4 * s < t + 1 / 4 * s'
    linarith
  · exact congrArg (fun p : Icc (0 : ℝ) 1 × ℝ => p.2) e
  · refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
    · rw [ribbonBand, verticalBand_apply, stripCurve_fst_coe _ (by simp [capX_zero])]
      simp [capX_zero]
    · simp [ribbonBand, verticalBand_apply]
  · refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
    · rw [ribbonBand, verticalBand_apply, stripCurve_fst_coe _ (by simp [capX_zero])]
      simp [capX_zero]
    · simp [ribbonBand, verticalBand_apply]

/-- **The value of the reflected trivial arc of the bigon.**  In the stated skein algebra of the
bigon, over a commutative ring with a unit `r`, the class of the reflected trivial arc at the
left edge is the scalar `Skein.IsQuantumTrace.returnValue r⁻¹ μ ν`, where `μ` is the state of
its higher end and `ν` the state of its lower end: `0` for equal states, `-r⁵` for the states
`+`, `-` and `r` for the states `-`, `+`. -/
theorem mk_reflectedCapTangle_eq_returnValue (R : Type*) [CommRing R] (r : Rˣ) (τ : Bool → ℤˣ) :
    StatedSkein.mk orientation R r (reflectedCapTangle τ) =
      IsQuantumTrace.returnValue r⁻¹ (τ true) (τ false) •
        (1 : StatedSkein orientation R r) := by
  unfold IsQuantumTrace.returnValue
  rw [inv_inv]
  by_cases h : τ true = τ false
  · rw [if_pos h, zero_smul]
    exact mk_reflectedCapTangle_same R r τ h.symm
  · rw [if_neg h]
    rcases Int.units_eq_one_or (τ true) with h1 | h1
    · have h0 : τ false = -1 := by
        rcases Int.units_eq_one_or (τ false) with h0 | h0
        · exact absurd (h1.trans h0.symm) h
        · exact h0
      rw [if_pos h1, neg_smul]
      exact mk_reflectedCapTangle_pos_neg R r τ h0 h1
    · have h0 : τ false = 1 := by
        rcases Int.units_eq_one_or (τ false) with h0 | h0
        · exact h0
        · exact absurd (h1.trans h0.symm) h
      rw [if_neg (by rw [h1]; decide)]
      exact mk_reflectedCapTangle_neg_pos R r τ h0 h1

/-- The trivial arc at the left edge of the bigon is a vertical arc from its end over the point
`(0, 0)`, at the height `1`, to its end over the point `(0, 1)`, at the height `0`. -/
theorem isVerticalArc_returnCapTangle {L : Type*} (τ : Bool → L) :
    (returnCapTangle τ).IsVerticalArc (((0 : Icc (0 : ℝ) 1), (0 : ℝ)), 1)
      (((0 : Icc (0 : ℝ) 1), (1 : ℝ)), 0) (τ false) (τ true) := by
  have hfam := isRibbonFamily_leftArc (H := fun t => 1 - t)
    (ContDiff.contDiffOn (by fun_prop)) (by norm_num)
  refine ⟨ribbonBand (capX 0) (fun t => t) (fun t => 1 - t), hfam.isTangleParam _, ?_,
    fun t _ s _ => rfl, fun t _ s _ s' _ hss' => ?_, fun t _ t' _ e => ?_, ?_, ?_⟩
  · refine Prod.ext rfl (congrArg (bandEnds _) (funext fun _ => funext fun b => ?_))
    cases b <;> rfl
  · change 1 - t + 1 / 4 * s < 1 - t + 1 / 4 * s'
    linarith
  · exact congrArg (fun p : Icc (0 : ℝ) 1 × ℝ => p.2) e
  · refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
    · rw [ribbonBand, verticalBand_apply, stripCurve_fst_coe _ (by simp [capX_zero])]
      simp [capX_zero]
    · simp [ribbonBand, verticalBand_apply]
  · refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
    · rw [ribbonBand, verticalBand_apply, stripCurve_fst_coe _ (by simp [capX_zero])]
      simp [capX_zero]
    · simp [ribbonBand, verticalBand_apply]

/-- **The value of the trivial arc of the bigon.**  In the stated skein algebra of the bigon,
over a commutative ring with a unit `r`, the class of the trivial arc at the left edge is the
scalar `Skein.IsQuantumTrace.returnValue r μ ν`, where `μ` is the state of its lower end and `ν`
the state of its higher end: `0` for equal states, `-r⁻⁵` for the states `+`, `-` and `r⁻¹` for
the states `-`, `+`. -/
theorem mk_returnCapTangle_eq_returnValue (R : Type*) [CommRing R] (r : Rˣ) (τ : Bool → ℤˣ) :
    StatedSkein.mk orientation R r (returnCapTangle τ) =
      IsQuantumTrace.returnValue r (τ true) (τ false) •
        (1 : StatedSkein orientation R r) := by
  unfold IsQuantumTrace.returnValue
  by_cases h : τ true = τ false
  · rw [if_pos h, zero_smul]
    exact mk_returnCapTangle_same R r τ h.symm
  · rw [if_neg h]
    rcases Int.units_eq_one_or (τ true) with h1 | h1
    · have h0 : τ false = -1 := by
        rcases Int.units_eq_one_or (τ false) with h0 | h0
        · exact absurd (h1.trans h0.symm) h
        · exact h0
      rw [if_pos h1, neg_smul, inv_pow]
      exact mk_returnCapTangle_neg_pos R r τ h0 h1
    · have h0 : τ false = 1 := by
        rcases Int.units_eq_one_or (τ false) with h0 | h0
        · exact h0
        · exact absurd (h1.trans h0.symm) h
      rw [if_neg (by rw [h1]; decide)]
      exact mk_returnCapTangle_pos_neg R r τ h0 h1

end Bigon

universe u v t

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F : Type v} {E : Type t} [Subsingleton F]

/-- **The value of a returning arc of a triangle.**  Let a smooth ideal triangulation of an
oriented surface have one face, whose three sides lie on three different edges, and let `K` be a
vertical arc from `p₁`, with the state `ε₁`, to `p₂`, with the state `ε₂`, both over the side `k`
of the face, `p₁` being higher than `p₂` and coming first in the direction of the side.  Then in
the stated skein algebra at `w⁻¹` the class of `K` is the scalar
`Skein.IsQuantumTrace.returnValue w ε₁ ε₂`: `0` if `ε₁ = ε₂`, `-w⁻⁵` if `ε₁ = +` and `ε₂ = -`,
and `w⁻¹` if `ε₁ = -` and `ε₂ = +`. -/
theorem StatedSkein.mk_returnArc (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (lam.side f)) {R : Type*} [CommRing R] (w : Rˣ) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (hlt : p₂.2 < p₁.2)
    (hside : ∃ t₁ t₂ : ℝ, lam.IsSidePoint f k t₁ p₁.1 ∧ lam.IsSidePoint f k t₂ p₂.1 ∧ t₁ < t₂) :
    StatedSkein.mk o R w⁻¹ K =
      algebraMap R (StatedSkein o R w⁻¹) (IsQuantumTrace.returnValue w ε₁ ε₂) := by
  obtain ⟨β, hβ, τ, hτ, hβτ⟩ := exists_isMarkedEmbedding_bigon_side (o := o) h f hf k
  have hK₀ : StatedSurfaceTangle.IsVerticalArc
      ((Bigon.reflectedCapTangle fun b => bif b then ε₁ else ε₂).mapEmbedding hβ)
      (β ((0 : Icc (0 : ℝ) 1), (1 : ℝ)), 1) (β ((0 : Icc (0 : ℝ) 1), (0 : ℝ)), 0) ε₁ ε₂ :=
    (Bigon.isVerticalArc_reflectedCapTangle fun b => bif b then ε₁ else ε₂).symm.mapEmbedding hβ
  obtain ⟨t₁, t₂, hs₁, hs₂, ht⟩ := hside
  have hcl := StatedTangle.class_eq_of_returnArc h f hf k ε₁ ε₂ K _ p₁ p₂ _ _ hK hK₀ hlt
    (by norm_num) ⟨t₁, t₂, _, _, hs₁, hs₂, hβτ _ rfl, hβτ _ rfl,
      mul_pos (sub_pos.2 ht) (sub_pos.2 (hτ zero_lt_one))⟩
  obtain ⟨G, hG⟩ := StatedSkein.exists_linearMap_mapEmbedding R w⁻¹ hβ
  have e2 : StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ =
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ).mapEmbedding hβ :=
    Subtype.ext (Prod.ext (image_empty _).symm (funext fun _ => (image_empty _).symm))
  have e3 : StatedSkein.mk o R w⁻¹ K = StatedSkein.mk o R w⁻¹
      ((Bigon.reflectedCapTangle fun b => bif b then ε₁ else ε₂).mapEmbedding hβ) := by
    unfold StatedSkein.mk
    rw [hcl]
  rw [e3, ← hG, Bigon.mk_reflectedCapTangle_eq_returnValue, map_smul, StatedSkein.one_def, hG,
    ← e2, inv_inv, StatedSkein.algebraMap_apply]
  rfl

/-- **The value of a returning arc of a triangle whose lower end comes first.**  Let a smooth
ideal triangulation of an oriented surface have one face, whose three sides lie on three
different edges, and let `K` be a vertical arc from `p₁`, with the state `ε₁`, to `p₂`, with the
state `ε₂`, both over the side `k` of the face, `p₁` being lower than `p₂` and coming first in
the direction of the side.  Then in the stated skein algebra at `r` the class of `K` is the
scalar `Skein.IsQuantumTrace.returnValue r ε₁ ε₂`: `0` if `ε₁ = ε₂`, `-r⁻⁵` if `ε₁ = +` and
`ε₂ = -`, and `r⁻¹` if `ε₁ = -` and `ε₂ = +`.  Compare `Skein.StatedSkein.mk_returnArc`: there
the first end is the higher one and the scalar is `Skein.IsQuantumTrace.returnValue r⁻¹ ε₁ ε₂`. -/
theorem StatedSkein.mk_returnArc_of_lt (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (hf : Function.Injective (lam.side f)) {R : Type*} [CommRing R] (r : Rˣ) (k : Fin 3)
    (ε₁ ε₂ : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ)
    (hK : K.IsVerticalArc p₁ p₂ ε₁ ε₂) (hlt : p₁.2 < p₂.2)
    (hside : ∃ t₁ t₂ : ℝ, lam.IsSidePoint f k t₁ p₁.1 ∧ lam.IsSidePoint f k t₂ p₂.1 ∧ t₁ < t₂) :
    StatedSkein.mk o R r K =
      algebraMap R (StatedSkein o R r) (IsQuantumTrace.returnValue r ε₁ ε₂) := by
  obtain ⟨β, hβ, τ, hτ, hβτ⟩ := exists_isMarkedEmbedding_bigon_side (o := o) h f hf k
  have hK₀ : StatedSurfaceTangle.IsVerticalArc
      ((Bigon.returnCapTangle fun b => bif b then ε₁ else ε₂).mapEmbedding hβ)
      (β ((0 : Icc (0 : ℝ) 1), (0 : ℝ)), 1) (β ((0 : Icc (0 : ℝ) 1), (1 : ℝ)), 0) ε₂ ε₁ :=
    (Bigon.isVerticalArc_returnCapTangle fun b => bif b then ε₁ else ε₂).mapEmbedding hβ
  obtain ⟨t₁, t₂, hs₁, hs₂, ht⟩ := hside
  have hcl := StatedTangle.class_eq_of_returnArc h f hf k ε₂ ε₁ K _ p₂ p₁ _ _ hK.symm hK₀ hlt
    (by norm_num) ⟨t₂, t₁, _, _, hs₂, hs₁, hβτ _ rfl, hβτ _ rfl,
      mul_pos_of_neg_of_neg (sub_neg.2 ht) (sub_neg.2 (hτ zero_lt_one))⟩
  obtain ⟨G, hG⟩ := StatedSkein.exists_linearMap_mapEmbedding R r hβ
  have e2 : StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ =
      (StatedTangle.empty ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) ℤˣ).mapEmbedding hβ :=
    Subtype.ext (Prod.ext (image_empty _).symm (funext fun _ => (image_empty _).symm))
  have e3 : StatedSkein.mk o R r K = StatedSkein.mk o R r
      ((Bigon.returnCapTangle fun b => bif b then ε₁ else ε₂).mapEmbedding hβ) := by
    unfold StatedSkein.mk
    rw [hcl]
  rw [e3, ← hG, Bigon.mk_returnCapTangle_eq_returnValue, map_smul, StatedSkein.one_def, hG,
    ← e2, StatedSkein.algebraMap_apply]
  rfl

end Skein
