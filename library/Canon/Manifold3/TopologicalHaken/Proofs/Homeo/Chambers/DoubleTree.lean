/-
The tree of the doubled cut, with the flip and the copies.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubleLabels
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.DoubledCut
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BandLevel
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree

/-!
# The tree of a doubled cut

The first copy carries the regions and walls of a cut of a space to those of the doubled cut, and
the flip moves these, twisted on the group.  Every wall of the double is a translate of a copied
wall or of a flipped copied wall.

## Main definitions

* `LowDimensionalTopology.Doubling.copyPiece`: a region or wall put into the first copy.
* `LowDimensionalTopology.Doubling.flipPiece`: a flipped region or wall.

## Main results

* `LowDimensionalTopology.Doubling.side_copyPiece`, `LowDimensionalTopology.Doubling.side_flipPiece`: sides go along.
* `LowDimensionalTopology.Doubling.exists_copyPiece`: every piece is a translate of a copy or its flip.
* `LowDimensionalTopology.Doubling.flipPiece_copy_seam`: at the seam the flip is a crossing.
-/

noncomputable section

open Set Topology
open Canon (Piece TwoSidedCut)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Doubling

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] (D : Doubling X M) (a₀ : D.seam)

/-- A set of the space lies in the preimage of itself in the first copy. -/
theorem mapsTo_copy (A : Set X) : MapsTo (D.copy false) A (D.fold ⁻¹' A) := fun x hx => by
  show D.fold _ ∈ A
  rwa [D.fold_copy]

/-- A region or wall put into the first copy. -/
def copyPiece {A : Set X} : Piece (a₀ : X) A → Piece (D.base a₀) (D.fold ⁻¹' A) :=
  Piece.map (D.copy false) (D.mapsTo_copy A)

/-- The copy of the piece of a class. -/
theorem copyPiece_of {A : Set X} {x : X} (hx : x ∈ A) (p : Quotient (a₀ : X) x) :
    D.copyPiece a₀ (Piece.of hx p) = Piece.of (D.mapsTo_copy A hx) (p.map (D.copy false)) :=
  rfl

/-- The flip keeps a preimage. -/
theorem flip_mem_preimage {A : Set X} {y : M} (hy : y ∈ D.fold ⁻¹' A) :
    D.flip y ∈ D.fold ⁻¹' A := by
  rw [mem_preimage, D.fold_flip]
  exact hy

/-- A flipped region or wall. -/
def flipPiece {A : Set X} : Piece (D.base a₀) (D.fold ⁻¹' A) → Piece (D.base a₀) (D.fold ⁻¹' A) :=
  Piece.lift (act := fun g P => D.flipHom a₀ g • P)
    { toFun := fun _ hy p => Piece.of (D.flip_mem_preimage hy) (D.flipPath a₀ p)
      map_loop := fun y hy g p => by
        show _ = D.flipHom a₀ g⁻¹ • Piece.of _ _
        rw [map_inv, Piece.smul_of, inv_inv, D.toPath_flipHom]
        congr 1
        rw [flipPath, map_trans_quotient,
          trans_cast (D.flip_seam a₀).symm (D.flip_seam a₀).symm rfl]
        rfl
      map_path := fun x y hx hy p η hη => by
        show Piece.of _ _ = Piece.of _ _
        rw [show D.flipPath a₀ (p.trans (qmk η)) =
          (D.flipPath a₀ p).trans (qmk (η.map D.flip.continuous)) by
            rw [flipPath, map_trans_quotient, trans_cast (D.flip_seam a₀).symm rfl rfl,
              ← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.cast_rfl_rfl]
            rfl]
        exact Piece.of_trans _ _ _ _ fun t => D.flip_mem_preimage (hη t) }

/-- The flip of the piece of a class. -/
theorem flipPiece_of {A : Set X} {y : M} (hy : y ∈ D.fold ⁻¹' A) (p : Quotient (D.base a₀) y) :
    D.flipPiece a₀ (Piece.of hy p) = Piece.of (D.flip_mem_preimage hy) (D.flipPath a₀ p) :=
  rfl

/-- The flip twists the action. -/
theorem flipPiece_smul {A : Set X} (g : FundamentalGroup M (D.base a₀))
    (P : Piece (D.base a₀) (D.fold ⁻¹' A)) :
    D.flipPiece a₀ (g • P) = D.flipHom a₀ g • D.flipPiece a₀ P := by
  obtain ⟨y, hy, p, rfl⟩ := P.exists_of
  rw [Piece.smul_of, flipPiece_of, flipPiece_of, Piece.smul_of]
  congr 1
  rw [← map_inv, D.toPath_flipHom, flipPath, map_trans_quotient,
    trans_cast (D.flip_seam a₀).symm (D.flip_seam a₀).symm rfl]
  rfl

/-- Flipping twice changes nothing. -/
theorem flipPiece_flipPiece {A : Set X} (P : Piece (D.base a₀) (D.fold ⁻¹' A)) :
    D.flipPiece a₀ (D.flipPiece a₀ P) = P := by
  obtain ⟨y, hy, p, rfl⟩ := P.exists_of
  rw [flipPiece_of, flipPiece_of,
    show D.flipPath a₀ (D.flipPath a₀ p) = p.cast rfl (D.flip_flip y) by
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      simp only [flipPath, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext fun t => D.flip_flip (p t)))]
  exact Piece.of_cast _ _ _ _

/-- At the seam the flip of a piece is its translate by the crossing. -/
theorem flipPiece_seam {A : Set X} {x : D.seam} (hx : D.copy false x ∈ D.fold ⁻¹' A)
    (P : Quotient (D.base a₀) (D.copy false x)) :
    D.crossing a₀ (a := x) P • D.flipPiece a₀ (Piece.of hx P) = Piece.of hx P := by
  rw [flipPiece_of, Piece.smul_of]
  rw [show D.flipPath a₀ P = (D.flipTo a₀ (a := x) P).cast rfl (D.flip_seam x) by
      rw [flipTo, flipPath, Path.Homotopic.Quotient.cast_cast], ← Canon.quotient_trans_cast_right,
    Piece.of_cast _ _ hx]
  congr 1
  show (((D.flipTo a₀ (a := x) P).trans P.symm).symm).trans (D.flipTo a₀ (a := x) P) = P
  generalize D.flipTo a₀ (a := x) P = Q
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
  rw [show ((qmk Q).trans (qmk P).symm).symm = (qmk P).trans (qmk Q).symm by
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm, Path.symm_symm]]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- At the seam the flip of a copied piece is its translate by the crossing. -/
theorem flipPiece_copy_seam {A : Set X} (x : D.seam) (hx : (x : X) ∈ A)
    (p : Quotient (a₀ : X) (x : X)) :
    D.crossing a₀ (a := x) (p.map (D.copy false)) •
      D.flipPiece a₀ (D.copyPiece a₀ (Piece.of hx p)) = D.copyPiece a₀ (Piece.of hx p) := by
  rw [copyPiece_of]
  exact D.flipPiece_seam a₀ _ _

/-- Every piece is a translate of a copy or of the flip of a copy. -/
theorem exists_copyPiece [PathConnectedSpace X] {A : Set X}
    (P : Piece (D.base a₀) (D.fold ⁻¹' A)) :
    ∃ (g : FundamentalGroup M (D.base a₀)) (Q : Piece (a₀ : X) A),
      P = g • D.copyPiece a₀ Q ∨ P = g • D.flipPiece a₀ (D.copyPiece a₀ Q) := by
  have key : ∀ {y : M} (hy : y ∈ D.fold ⁻¹' A) (p : Quotient (D.base a₀) y),
      D.copy false (D.fold y) = y → ∃ (g : FundamentalGroup M (D.base a₀)) (Q : Piece (a₀ : X) A),
        Piece.of hy p = g • D.copyPiece a₀ Q := fun {y} hy p hyc => by
    let q : Quotient (a₀ : X) (D.fold y) := qmk (PathConnectedSpace.somePath _ _)
    obtain ⟨k, hk⟩ := Canon.exists_loop_trans_eq (q.map (D.copy false)) (p.cast rfl hyc)
    refine ⟨k⁻¹, Piece.of hy q, ?_⟩
    rw [copyPiece_of, Piece.smul_of, inv_inv,
      ← Piece.of_cast hyc (D.mapsTo_copy A hy) hy p]
    exact congrArg (Piece.of (D.mapsTo_copy A hy)) hk.symm
  obtain ⟨y, hy, p, rfl⟩ := P.exists_of
  obtain ⟨b, x, hxy⟩ := D.exists_copy y
  cases b
  · obtain ⟨g, Q, h⟩ := key hy p (by rw [← hxy, D.fold_copy])
    exact ⟨g, Q, .inl h⟩
  · obtain ⟨g, Q, h⟩ := key (D.flip_mem_preimage hy) (D.flipPath a₀ p) (by
      rw [D.fold_flip, ← hxy, D.fold_copy, D.flip_copy]
      rfl)
    refine ⟨D.flipHom a₀ g, Q, .inr ?_⟩
    rw [← flipPiece_smul, ← h, ← flipPiece_of, flipPiece_flipPiece]

variable [T2Space M] {C : TwoSidedCut X}
  (hC : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam)

/-- The copy of a side is the side of the copy. -/
theorem side_copyPiece {a : ℝ} (ha : a ≠ 0) (e : Piece (a₀ : X) C.surface) :
    (D.doubledCut hC).side ha (D.copyPiece a₀ e : Piece (D.base a₀) (D.doubledCut hC).surface) =
      (D.copyPiece a₀ (C.side ha e) : Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  rw [TwoSidedCut.side_of, copyPiece_of, copyPiece_of, map_trans_quotient]
  refine ((D.doubledCut hC).side_of ha _ _).trans ?_
  have hcol : ∀ t, D.copy false (C.collar (⟨x, hx⟩, t)) =
      (D.doubledCut hC).collar (⟨D.copy false x, D.mapsTo_copy _ hx⟩, t) := fun t => by
    show _ = D.toCopy (D.copy false x) (C.collar (⟨D.fold (D.copy false x), _⟩, t))
    have e : (⟨D.fold (D.copy false x), D.mapsTo_copy _ hx⟩ : C.surface) = ⟨x, hx⟩ :=
      Subtype.ext (D.fold_copy false x)
    rw [e, D.toCopy_copy]
    exact (hC ⟨x, hx⟩ t).2
  rw [show (D.doubledCut hC).out ⟨D.copy false x, D.mapsTo_copy _ hx⟩ a =
      ((C.out ⟨x, hx⟩ a).map (D.copy false)).cast rfl (hcol a).symm by
    rw [TwoSidedCut.out_eq, TwoSidedCut.out_eq, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => (hcol _).symm)),
    ← Canon.quotient_trans_cast_right]
  exact Piece.of_cast (hcol a).symm _ _ _

/-- The flip of a side is the side of the flip. -/
theorem side_flipPiece {a : ℝ} (ha : a ≠ 0)
    (e : Piece (D.base a₀) (D.doubledCut hC).surface) :
    (D.doubledCut hC).side ha (D.flipPiece a₀ e : Piece (D.base a₀) (D.doubledCut hC).surface) =
      (D.flipPiece a₀ ((D.doubledCut hC).side ha e :
        Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) :
          Piece (D.base a₀) (D.fold ⁻¹' C.surfaceᶜ)) := by
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  rw [TwoSidedCut.side_of]
  refine ((D.doubledCut hC).side_of ha _ _).trans ?_
  show _ = Piece.of _ (D.flipPath a₀ (p.trans ((D.doubledCut hC).out ⟨x, hx⟩ a)))
  have hcol : ∀ t, D.flip ((D.doubledCut hC).collar (⟨x, hx⟩, t)) =
      (D.doubledCut hC).collar (⟨D.flip x, D.flip_mem_preimage hx⟩, t) := fun t =>
    D.flip_doubledCollar hC ⟨x, hx⟩ t
  rw [show D.flipPath a₀ (p.trans ((D.doubledCut hC).out ⟨x, hx⟩ a)) =
      (D.flipPath a₀ p).trans (((D.doubledCut hC).out ⟨x, hx⟩ a).map D.flip) by
        rw [flipPath, map_trans_quotient, trans_cast (D.flip_seam a₀).symm rfl rfl,
          Path.Homotopic.Quotient.cast_rfl_rfl]
        rfl,
    show (D.doubledCut hC).out ⟨D.flip x, D.flip_mem_preimage hx⟩ a =
      (((D.doubledCut hC).out ⟨x, hx⟩ a).map D.flip).cast rfl (hcol a).symm by
    rw [TwoSidedCut.out_eq, TwoSidedCut.out_eq, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => (hcol _).symm)),
    ← Canon.quotient_trans_cast_right]
  exact Piece.of_cast (hcol a).symm _ _ _

end LowDimensionalTopology.Doubling

end
