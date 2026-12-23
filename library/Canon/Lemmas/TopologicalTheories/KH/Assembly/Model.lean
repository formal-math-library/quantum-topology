/-
The cube model of the designed grid over the field with two elements.
-/
import Canon.Lemmas.Dowlin.EdgeKilled
import Canon.Lemmas.TopologicalTheories.KH.Assembly.SkewModel
import Canon.Lemmas.TopologicalTheories.KH.Endgame.CubeModel
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.EdgeHomotopy

/-!
# The cube model of the designed grid over the field with two elements

On the two states of an edge the slope of the crossing is null-homotopic, and on the arcs it is
the sum of the two slots `0` and `2` of the crossing.  So with a generator of the homology over
every state the resolution of the skein family is a `FarTopology.KH.CubeModel`
(`FarTopology.KH.IsSkewWeights.model`).

## Main declarations

* `FarTopology.KH.exists_blockHomotopy`: the null homotopy on the two states of an edge.
* `FarTopology.KH.IsSkewWeights.model`: the model.
-/

open Function Matrix Grid Grid.BraidGrid Dowlin
open MvPolynomial (X)

noncomputable section

namespace FarTopology.KH

/-- **The slope of a crossing is null-homotopic on the two states of each of its edges.** -/
theorem exists_blockHomotopy {R : Type*} [CommRing R] {m : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {γ : Type*} [Preorder γ] [Fintype γ] [DecidableEq γ] (F : Dowlin.Family R m ι)
    (κ : R) (crossing : Fin m → Bool) (e : γ ≃o Fin m) (s : γ → Bool) (c : γ) (hc : s c = false) :
    ∃ H, fromBlocks (F.stateBlock κ crossing e s s)
          (F.stateBlock κ crossing e s (update s c true)) 0
          (F.stateBlock κ crossing e (update s c true) (update s c true)) * H +
        H * fromBlocks (F.stateBlock κ crossing e s s)
          (F.stateBlock κ crossing e s (update s c true)) 0
          (F.stateBlock κ crossing e (update s c true) (update s c true)) =
      F.slope (e c) (crossing (e c)) • (1 : Matrix _ _ R) := by
  obtain ⟨H, hH⟩ := exists_nullHomotopy_every_edge F κ crossing (e c) (s ∘ e.symm)
  set φ := Family.edgeSlotsEquiv (ι := ι) crossing e s c hc
  set P := (F.total κ crossing).submatrix
    (Subtype.val : {x // Family.OnEdge crossing (e c) (s ∘ e.symm) le_rfl x} → _) Subtype.val
  have hblock : P.submatrix φ φ = fromBlocks (F.stateBlock κ crossing e s s)
      (F.stateBlock κ crossing e s (update s c true)) 0
      (F.stateBlock κ crossing e (update s c true) (update s c true)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases y with ⟨y, hy⟩ | ⟨y, hy⟩
    · rfl
    · rfl
    · refine F.total_eq_zero_of_not_le κ crossing x y fun h => ?_
      have h1 : Family.slotState crossing e x c ≤ Family.slotState crossing e y c := h (e c)
      rw [hx, hy, update_self, hc] at h1
      exact absurd h1 (by decide)
    · rfl
  refine ⟨H.submatrix φ φ, ?_⟩
  have h := congrArg (fun M : Matrix _ _ R => M.submatrix φ φ) hH
  simp only [submatrix_add, Pi.add_apply, submatrix_mul _ _ _ φ _ φ.bijective, submatrix_smul,
    Pi.smul_apply, submatrix_one_equiv] at h
  rwa [hblock] at h

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) (f : Fin (size w) → DesignedRing w)
  (a : Fin w.length → DesignedRing w) (hm : 0 < m) (S : SignAssignment (size w))

/-- **The slope of a crossing on the arcs** is the sum of its slots `0` and `2`. -/
theorem arcsTwo_skewSlope (c : (Braid.closureDiagram (flipWord w)).Crossing) :
    arcsTwo w (skewSlope (skewGrid w f hm) (c.cast (length_flipWord w))
        (sgn w (c.cast (length_flipWord w)))) =
      X ((Braid.closureDiagram (flipWord w)).edgeOf (c, 0)) +
        X ((Braid.closureDiagram (flipWord w)).edgeOf (c, 2)) := by
  obtain ⟨t, rfl⟩ := (finCongr (length_flipWord w).symm).surjective c
  simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  have hlo : colArc w (flipWord w) (colIdx w (.step t (lo w t))) =
      (Braid.closureDiagram (flipWord w)).edgeOf (t.cast (length_flipWord w).symm, 2) := by
    simpa [colArc, position, height, side] using
      (arcAt_side w (flipWord w) (length_flipWord w) (pos_flipWord w) t false).1
  have hex : colArc w (flipWord w) (colIdx w (.exit t (sgn w t))) =
      (Braid.closureDiagram (flipWord w)).edgeOf (t.cast (length_flipWord w).symm, 0) := by
    rw [colArc_exit w (flipWord w) (length_flipWord w) (pos_flipWord w), Bool.xor_self]
    simp
  cases hb : sgn w t <;> rw [hb] at hex <;>
    simp [skewSlope, lowerRow_skewGrid, leftCol_skewGrid, rightCol_skewGrid, arcsTwo_X, colW,
      colE, hlo, hex, add_comm] <;> rfl

variable {w f a}

/-- **The cube model of the designed grid**, from generators of the homology over the states. -/
def IsSkewWeights.model (h : IsSkewWeights w f a)
    (gen : ∀ s, {x : (Fin w.length → Fin 3) × Equiv.Perm (Fin (size w)) //
      designedVertex w x = s} → DesignedRing w)
    (hgen : ∀ s, LinearMap.IsCyclicHomology
      (Matrix.vecMulLinear ((skewMatrix w f a hm S).submatrix
        (Subtype.val : {x // designedVertex w x = s} → _) Subtype.val))
      ⊥ ((squareIdeal (ZMod 2) ((Braid.closureDiagram (flipWord w)).Circle s)).comap
        ((MvPolynomial.rename ((Braid.closureDiagram (flipWord w)).circleOf s)).comp (arcsTwo w)))
      (gen s)) :
    CubeModel (Braid.closureDiagram (flipWord w)) (Fin (size w))
      ((Fin w.length → Fin 3) × Equiv.Perm (Fin (size w))) where
  arcs := arcsTwo w
  arcs_surjective := arcsTwo_surjective w
  vertex := designedVertex w
  matrix := skewMatrix w f a hm S
  matrix_mul_self := skewMatrix_mul_self hm S h
  vertex_le := designedVertex_le_of_ne_zero w f a hm S
  gen := gen
  cyclic := hgen
  edge_null s c hc := by
    obtain ⟨H, hH⟩ := exists_blockHomotopy (skewFamily (skewGrid w f hm) (blockScalar w a) S) 1
      (sgn w) (Fin.castOrderIso (length_flipWord w)) s c hc
    refine ⟨skewSlope (skewGrid w f hm) (c.cast (length_flipWord w))
      (sgn w (c.cast (length_flipWord w))), H, ?_, ?_, hH⟩ <;>
      simp [arcsTwo_skewSlope]

end FarTopology.KH

end
