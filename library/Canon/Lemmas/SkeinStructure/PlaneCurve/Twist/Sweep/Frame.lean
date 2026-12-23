/-
Frames of the chains on the two sides of a jump.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Positions
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Span

/-!
# Frames of coarse chains

At the even index `J` a coarse chain is spanned by a frame, one vector for every cell at its
residue, with the conditions of the good chains except the pattern.  Its graded pair, read in the
frame, is an operator of degree `J` with a covector.  The good chains at `J - σ` above it are
obtained by refining the frame along the flags of this pair by the levels `σ c`.

## Main definitions

* `SkeinStructure.PlaneCurve.coarseChains`, `SkeinStructure.PlaneCurve.IsFramePair`.
* `SkeinStructure.PlaneCurve.refineFlag`: the chain of a flag above a frame.
* `SkeinStructure.PlaneCurve.coarsen`: the coarse chain below a chain.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable (f : Polynomial (PowerSeries ℂ)) (μ : YoungDiagram) (D J l : ℕ) (σ : ℤ)

/-- The window of the chains of index `l`. -/
abbrev ChainWindow : Type :=
  Fin (chainBound f.natDegree l) × Fin f.natDegree

/-- The degree of a cell at the index `J`. -/
def frameDegree (p : μ.cells) : ZMod D :=
  -(content p.1 : ZMod D) * (J : ZMod D)

/-- The members of the chain of a frame, at the residues of the cells. -/
def frameSpan (b : μ.cells → ChainWindow f l → ℂ) (u : ℤ) :
    Submodule ℂ (ChainWindow f l → ℂ) :=
  chainSpan (chainBound f.natDegree l) f.natDegree D b (fun p => cellResidue D J p.1) u

/-- The chain of a frame below the period. -/
def frameChain (b : μ.cells → ChainWindow f l → ℂ) :
    Submodule ℂ (Fin D × ChainWindow f l → ℂ) :=
  tupleSubspace fun u : Fin D => frameSpan f μ D J l b (u : ℕ)

/-- The conditions of a good chain other than the pattern, on a frame. -/
structure IsFrame (b : μ.cells → ChainWindow f l → ℂ) : Prop where
  /-- The product `x y` raises the position by `J`. -/
  map_mem : ∀ p : μ.cells,
    mulX (chainBound f.natDegree l) f.natDegree
        (mulY f (chainBound f.natDegree l) f.natDegree (b p)) ∈
      frameSpan f μ D J l b ((cellResidue D J p.1 + J : ℕ) : ℤ)
  /-- The low top coefficients vanish. -/
  top_eq_zero : ∀ (p : μ.cells) (q : ChainWindow f l), (q.2 : ℕ) + 1 = f.natDegree →
    (q.1 : ℕ) + 1 < f.natDegree + (if cellResidue D J p.1 = 0 then 0 else 1) → b p q = 0
  /-- The index is `l`. -/
  index : (finrank ℂ (frameSpan f μ D J l b 0) : ℤ) + l + (f.natDegree.choose 2 : ℕ) +
    cellShift μ D J = chainBound f.natDegree l * f.natDegree

/-- The chains of index `l` at the index `J` with a frame. -/
def coarseChains : Set (Submodule ℂ (Fin D × ChainWindow f l → ℂ)) :=
  {P | ∃ b, IsFrame f μ D J l b ∧ P = frameChain f μ D J l b}

/-- The operator and the covector of the graded pair, read in a frame. -/
structure IsFramePair (b : μ.cells → ChainWindow f l → ℂ) (a : End ℂ (μ.cells → ℂ))
    (η : Dual ℂ (μ.cells → ℂ)) : Prop where
  /-- The operator has degree `J`. -/
  map_gradePiece : ∀ r, (gradePiece (frameDegree μ D J) r).map a ≤
    gradePiece (frameDegree μ D J) (r + J)
  /-- The operator is the leading part of `x y`. -/
  sub_mem : ∀ p : μ.cells,
    mulX (chainBound f.natDegree l) f.natDegree
        (mulY f (chainBound f.natDegree l) f.natDegree (b p)) -
      (mulX (chainBound f.natDegree l) f.natDegree ^ ((cellResidue D J p.1 + J) / D))
        (Fintype.linearCombination ℂ b (a (Pi.single p 1))) ∈
      frameSpan f μ D J l b ((cellResidue D J p.1 + J + 1 : ℕ) : ℤ)
  /-- The covector is the leading top coefficient in degree zero. -/
  covector_apply : ∀ (p : μ.cells) (q : ChainWindow f l), (q.1 : ℕ) + 1 = f.natDegree →
    (q.2 : ℕ) + 1 = f.natDegree →
      η (Pi.single p 1) = if cellResidue D J p.1 = 0 then b p q else 0

/-- The chain at the index `J - σ` of a flag by levels above a frame. -/
def refineFlag (b : μ.cells → ChainWindow f l → ℂ)
    (P : Submodule ℂ (μ.cells × μ.cells → ℂ)) : Submodule ℂ (Fin D × ChainWindow f l → ℂ) :=
  tupleSubspace fun u : Fin D =>
    ⨆ (q : ℕ) (p : μ.cells)
      (_ : ((u : ℕ) : ℤ) ≤ q * D + cellResidue D J p.1 + σ * content p.1),
      (P.map (LinearMap.funLeft ℂ ℂ (Prod.mk p)) ⊓
        gradePiece (frameDegree μ D J) (frameDegree μ D J p)).map
        ((mulX (chainBound f.natDegree l) f.natDegree ^ q) ∘ₗ Fintype.linearCombination ℂ b)

/-- The chain at the index `J` below a chain at the index `J - σ`. -/
def coarsen (P : Submodule ℂ (Fin D × ChainWindow f l → ℂ)) :
    Submodule ℂ (Fin D × ChainWindow f l → ℂ) :=
  tupleSubspace fun v : Fin D =>
    (⨆ (q : ℕ) (p : μ.cells) (_ : (v : ℕ) ≤ q * D + cellResidue D J p.1),
      periodic (chainBound f.natDegree l) f.natDegree D
        (fun u => P.map (LinearMap.funLeft ℂ ℂ (Prod.mk u)))
        ((D : ℤ) + q * D + cellResidue D J p.1 + σ * content p.1).toNat).comap
      (mulX (chainBound f.natDegree l) f.natDegree)

end SkeinStructure.PlaneCurve

end
