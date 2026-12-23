/-
The meridians of a block model at the far edges across a triangle differ.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelHolonomy

/-!
# Meridians across a triangle

When a truncated tetrahedron is matched along its truncation triangle `i` with a second one, the
rotation about the edge between the face `i` and another face `m` does not become the rotation
about the corresponding edge of the second, nor its inverse: the second would lie on the side of
the first.  So in a block model the meridians at these edges of two glued pieces differ.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.conj_faceReflection_mul_ne`.
* `FundamentalShadowLink.BlockModel.meridian_cross_ne`.
-/

noncomputable section

open Matrix Hyperbolic
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace

/-- **Matched tetrahedra do not share the rotation at a far edge.** -/
theorem conj_faceReflection_mul_ne {T T' : TruncatedTetrahedron}
    (hV' : IsNearRegular T'.vertexGram) {γ : Equiv.Perm (Fin 4)} {i m : Fin 4} (him : i ≠ m)
    (hang : ∀ j k, j ≠ i → k ≠ i →
      gramMatrix T'.angles (γ j) (γ k) = gramMatrix T.angles j k)
    (hcos : 0 ≤ minkowskiPairing (T'.unitNormal (γ i)) (T'.unitNormal (γ m)))
    {G : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hGc : ∀ X j, j ≠ i → T'.faceCoord (G X) (γ j) = T.faceCoord X j)
    (hGt : ∀ X, (T'.vertexGram *ᵥ T'.faceCoord (G X)) (γ i) / √(-T'.vertexGram (γ i) (γ i)) =
      -((T.vertexGram *ᵥ T.faceCoord X) i / √(-T.vertexGram i i)))
    {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ T.body) (hXi : T.faceCoord X i = 0) :
    G * (T.faceReflection i * T.faceReflection m) * G⁻¹ ≠
        T'.faceReflection (γ i) * T'.faceReflection (γ m) ∧
      G * (T.faceReflection i * T.faceReflection m) * G⁻¹ ≠
        T'.faceReflection (γ m) * T'.faceReflection (γ i) := by
  have hs : 0 < √(-T.vertexGram i i) :=
    Real.sqrt_pos.2 (neg_pos.2 (T.minkowskiPairing_dualVertex_self_neg i))
  have hs' : 0 < √(-T'.vertexGram (γ i) (γ i)) :=
    Real.sqrt_pos.2 (neg_pos.2 (T'.minkowskiPairing_dualVertex_self_neg (γ i)))
  have hN : ∀ k l, gramMatrix T'.angles k l =
      -minkowskiPairing (T'.unitNormal k) (T'.unitNormal l) := fun k l => by
    rw [T'.minkowskiPairing_unitNormal, neg_neg]
  -- the matching carries the reflection in the shared face `m` to itself
  have hm : ∀ Z, G (T.faceReflection m Z) = T'.faceReflection (γ m) (G Z) := fun Z => by
    refine T'.eq_of_matched_coords (i := γ i) (fun k hk => ?_) ?_
    · obtain ⟨j, rfl⟩ := γ.surjective k
      have hj : j ≠ i := fun e => hk (congrArg γ e)
      rw [hGc _ j hj, faceCoord_faceReflection, faceCoord_faceReflection, hGc _ j hj,
        hGc _ m him.symm, hang _ _ him.symm hj]
    · have h := hGt (T.faceReflection m Z)
      rw [T.mulVec_faceCoord_faceReflection him, ← hGt Z, div_left_inj' hs'.ne'] at h
      rw [h, T'.mulVec_faceCoord_faceReflection (γ.injective.ne him)]
  have hfix : T.faceReflection i X = X := sheetVector_injective (by
    rw [T.sheetVector_faceReflection, Turnover.reflect, minkowskiPairing_comm,
      show minkowskiPairing (sheetVector X) (T.unitNormal i) = 0 from hXi]
    simp)
  -- a fixed point of the pulled back reflection contradicts the sign at the triangle
  have key : ∀ t, t ≤ 0 → T'.faceCoord (G X) (γ i) ≠ t * T.faceCoord X m := fun t ht e => by
    have h := hGt X
    rw [mulVec, dotProduct, ← Equiv.sum_comp γ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      e, Finset.sum_congr rfl fun j hj => by rw [hGc X j (Finset.ne_of_mem_erase hj)]] at h
    have hd := hV'.diag (γ i)
    have h1 : 0 ≤ T'.vertexGram (γ i) (γ i) * (t * T.faceCoord X m) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hd.2])
        (mul_nonpos_of_nonpos_of_nonneg ht (hX m).1)
    have hsum := T.sum_faceCoord_pos hX
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hXi, zero_add] at hsum
    have h2 : 0 < ∑ j ∈ Finset.univ.erase i, T'.vertexGram (γ i) (γ j) * T.faceCoord X j := by
      refine lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 24 / 100) hsum) ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (hV'.off (γ.injective.ne (Finset.ne_of_mem_erase hj).symm)).1 (hX j).1
    have := div_pos (add_pos_of_nonneg_of_pos h1 h2) hs'
    linarith [div_nonneg (hX i).2 hs.le]
  have hzero : ∀ k P, T'.faceReflection k P = P → T'.faceCoord P k = 0 := fun k P hP => by
    have h := T'.faceCoord_faceReflection k k P
    rw [hP, hN, T'.minkowskiPairing_unitNormal_self] at h
    linarith
  constructor <;> intro e <;>
    have e' := congrArg
      (fun K : Hyperbolic.UpperHalfSpace ≃ᵢ _ => K (G (T.faceReflection m X))) e <;>
    simp only [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self,
      faceReflection_faceReflection, hfix] at e' <;>
    rw [hm] at e'
  · rw [faceReflection_faceReflection] at e'
    exact key 0 le_rfl (by rw [hzero _ _ e'.symm, zero_mul])
  · have e'' := congrArg (T'.faceReflection (γ m)) e'
    rw [faceReflection_faceReflection] at e''
    have h := hzero _ _ e''.symm
    rw [faceCoord_faceReflection, hGc X m him.symm, hN, minkowskiPairing_comm] at h
    exact key (-2 * minkowskiPairing (T'.unitNormal (γ i)) (T'.unitNormal (γ m))) (by linarith)
      (by linarith)

end UpperHalfSpace.TruncatedTetrahedron

namespace FundamentalShadowLink.BlockModel

open Topology

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  {Y : D.BlockModel a} {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  {p : E → D.Complement} (hp : IsCoveringMap p) {dev : E → Hyperbolic.UpperHalfSpace}
  (hdev : ∀ e, ∃ U ∈ 𝓝 e, ∀ q ∈ U, ∀ q' ∈ U,
    dist (dev q) (dev q') = Y.metric.dist (toPunctured (p q)) (toPunctured (p q')))

include hp hdev in
/-- A piece moved by one of its meridians develops by the rotation. -/
theorem develop_meridian_smul {L : D.PieceLift p}
    {h : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hh : ∀ q, dev (L.toMap q) = h (Y.chart L.vertex q)) (k l : Fin 4) (q : OpenPiece) :
    dev ((PieceLift.meridian hp L k l • L).toMap q) =
      (h * ((Y.tet L.vertex).faceReflection k * (Y.tet L.vertex).faceReflection l))
        (Y.chart L.vertex q) := by
  have h1 := develop_hexFlip hp hdev hh k
  have h2 := develop_hexFlip hp hdev (L := PieceLift.hexFlip hp L k)
    (h := h * (Y.tet L.vertex).faceReflection k) (by simpa using h1) l q
  rw [← PieceLift.meridian_smul hp, PieceLift.hexFlip_vertex, mul_assoc] at h2
  exact h2

include hdev in
/-- **The meridians at the far edges of two glued pieces differ.** -/
theorem meridian_cross_ne (L : D.PieceLift p) {i m : Fin 4} (him : i ≠ m) :
    PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
        (D.gluing (L.vertex, i) m) ≠ PieceLift.meridian hp L i m ∧
      PieceLift.meridian hp (PieceLift.cross hp L i) (D.gluing (L.vertex, i) i)
        (D.gluing (L.vertex, i) m) ≠ (PieceLift.meridian hp L i m)⁻¹ := by
  obtain ⟨h, hh⟩ := exists_develop hp hdev L
  set φ := PieceLift.meridian hp L i m
  set γ := D.gluing (L.vertex, i)
  set T := Y.tet L.vertex with hT
  set T' := Y.tet (D.partner (L.vertex, i)).1 with hT'
  set G := Y.across L.vertex i with hG
  have hh' := develop_cross hp hdev hh i
  have key : ∀ k l, PieceLift.meridian hp (PieceLift.cross hp L i) k l = φ →
      G * (T.faceReflection i * T.faceReflection m) * G⁻¹ =
        T'.faceReflection k * T'.faceReflection l := fun k l e => by
    have h1 := develop_cross hp hdev (L := φ • L) (develop_meridian_smul hp hdev hh i m) i
    have h2 := develop_meridian_smul hp hdev (L := PieceLift.cross hp L i)
      (h := h * G⁻¹) (by simpa [hG] using hh') k l
    rw [e, PieceLift.cross_vertex hp] at h2
    have h3 : h * (T.faceReflection i * T.faceReflection m) * G⁻¹ =
        h * G⁻¹ * (T'.faceReflection k * T'.faceReflection l) :=
      develop_unique (Y := Y) (v := (D.partner (L.vertex, i)).1) fun q => by
        rw [← h2 q, ← PieceLift.cross_smul hp]
        exact (h1 q).symm
    calc G * (T.faceReflection i * T.faceReflection m) * G⁻¹
        = G * h⁻¹ * (h * (T.faceReflection i * T.faceReflection m) * G⁻¹) := by group
      _ = _ := by rw [h3]; group
  have hne := conj_faceReflection_mul_ne (T := T) (T' := T') (Y.nearRegular _) him
    (fun j k hj hk => gramMatrix_edgeAngle_gluing Y.angles_eq L.vertex i j k hj hk) (by
      rw [hT', T'.minkowskiPairing_unitNormal, gramMatrix, of_apply,
        if_neg (γ.injective.ne him), neg_neg, Y.angles_eq]
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> rw [edgeAngle] <;>
        linarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (abs_nonneg (a (D.strand
          (D.partner (L.vertex, i)).1 (![3, 4, 2, 0, 1, 5] (edgeIndex (γ i) (γ m)))))),
          Y.small (D.partner (L.vertex, i)).1 (![3, 4, 2, 0, 1, 5] (edgeIndex (γ i) (γ m)))])
    (Y.across_coord L.vertex i) (Y.across_trunc L.vertex i) (X := Y.chart L.vertex (hexCentre i))
    (chart_mem) ((faceCoord_chart_eq_zero i).2 (by simp))
  exact ⟨fun e => hne.1 (key _ _ e), fun e => hne.2 (key _ _ (by
    rw [← PieceLift.meridian_inv, e, inv_inv]))⟩

end FundamentalShadowLink.BlockModel
