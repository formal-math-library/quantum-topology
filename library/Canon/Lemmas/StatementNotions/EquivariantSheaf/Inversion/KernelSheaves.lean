/-
The sheaves of Cautis and Kamnitzer for the opposite torus action.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Charts
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Subquotient

/-!
# The sheaves of the kernels for the opposite torus action

The sheaves from which the kernels of tangles are built are carried to those for the opposite
action of the torus.

## Main results

* `StatementNotions.EquivariantSheaf.capSheafIso`, `cupSheafIso`, `crossingSheafIso`,
  `twistedCrossingSheafIso`, `diagonalSheafIso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer Chain

open scoped TensorProduct

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {N a b n : ℕ} {d d' : ℤ} {w w' : Fin 2 → ℤ} (hd : d + d' = 0) (hw : w + w' = 0)

/-- The line bundles correspond. -/
theorem corresponds_lineData (hn : n ≤ N) (i : Fin n) :
    (chartInversion hn hd hw).Corresponds (lineData hn d' w' i) (lineData hn d w i) where
  exp_eq := torusWeight_eq_neg hd hw
  num_le U v hv := (hv : v ∈ (chartChain hn U).member (i + 1))
  den_le U v hv := (hv : v ∈ (chartChain hn U).member i)
  symm_num_le U v hv := (hv : v ∈ (chartChain hn U).member (i + 1))
  symm_den_le U v hv := (hv : v ∈ (chartChain hn U).member i)

/-- The dual line bundles correspond. -/
theorem corresponds_dualLineData (hn : n ≤ N) (i : Fin n) :
    (chartInversion hn hd hw).Corresponds (dualLineData hn d' w' i) (dualLineData hn d w i) where
  exp_eq p := congrArg Neg.neg (torusWeight_eq_neg hd hw p)
  num_le U v hv := (hv : v ∈ annihilatorVectors ((chartChain hn U).member i))
  den_le U v hv := (hv : v ∈ annihilatorVectors ((chartChain hn U).member (i + 1)))
  symm_num_le U v hv := (hv : v ∈ annihilatorVectors ((chartChain hn U).member i))
  symm_den_le U v hv := (hv : v ∈ annihilatorVectors ((chartChain hn U).member (i + 1)))

variable (ha : a ≤ N) (hb : b ≤ N)

/-- The opposite torus action on `Y_a × Y_b`. -/
abbrev chartPairInversion :
    Inversion ((chartDiagram ha d' w').prod (chartDiagram hb d' w'))
      ((chartDiagram ha d w).prod (chartDiagram hb d w)) :=
  (chartInversion ha hd hw).prod (chartInversion hb hd hw)

theorem chartPairInversion_app (U : ChartSet a × ChartSet b)
    (x : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2) :
    (chartPairInversion hd hw ha hb).app U x = x :=
  DFunLike.congr_fun (Algebra.TensorProduct.congr_refl (R := ℂ) (S := ℂ)
    (A := chartOverlap ha U.1) (B := chartOverlap hb U.2)) x

/-- The restrictions to the pairs of related chains correspond. -/
theorem corresponds_restrictToLocus {ι : Type} (Rel : ChainRelation N a N b)
    {S' : ((chartDiagram ha d' w').prod (chartDiagram hb d' w')).Subquotient ι}
    {S : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Subquotient ι}
    (h : (chartPairInversion hd hw ha hb).Corresponds S' S) :
    (chartPairInversion hd hw ha hb).Corresponds (restrictToLocus d' w' ha hb Rel S')
      (restrictToLocus d w ha hb Rel S) :=
  h.restrictTo _ _ fun U x => iff_of_eq <|
    congrArg (fun y : chartOverlap ha U.1 ⊗[ℂ] chartOverlap hb U.2 => y ∈ locusIdeal ha hb Rel U)
      (chartPairInversion_app hd hw ha hb U x)

/-- **The sheaf of a cap** for the opposite action. -/
def capSheafIso (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    capSheaf hn d' w' hn₂ i ≅
      (chartPairInversion hd hw hn hn₂).restriction.obj (capSheaf hn d w hn₂ i) :=
  (corresponds_restrictToLocus hd hw hn hn₂ _
    ((corresponds_lineData hd hw hn₂ i.castSucc).pullback_snd _)).toModuleIso

/-- **The sheaf of a cup** for the opposite action. -/
def cupSheafIso (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    cupSheaf hn d' w' hn₂ i ≅
      (chartPairInversion hd hw hn₂ hn).restriction.obj (cupSheaf hn d w hn₂ i) :=
  (corresponds_restrictToLocus hd hw hn₂ hn _
    ((corresponds_dualLineData hd hw hn₂ i.succ).pullback_fst _)).toModuleIso

/-- **The structure sheaf of the subscheme of a crossing** for the opposite action. -/
def crossingSheafIso (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    crossingSheaf d' w' hn₂ i ≅
      (chartPairInversion hd hw hn₂ hn₂).restriction.obj (crossingSheaf d w hn₂ i) :=
  (corresponds_restrictToLocus hd hw hn₂ hn₂ _ Inversion.Corresponds.unit).toModuleIso

/-- **The twisted sheaf of a crossing** for the opposite action. -/
def twistedCrossingSheafIso (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    twistedCrossingSheaf d' w' hn₂ i ≅
      (chartPairInversion hd hw hn₂ hn₂).restriction.obj (twistedCrossingSheaf d w hn₂ i) :=
  (corresponds_restrictToLocus hd hw hn₂ hn₂ _
    (((corresponds_dualLineData hd hw hn₂ i.succ).pullback_fst _).tensor
      ((corresponds_lineData hd hw hn₂ i.castSucc).pullback_snd _))).toModuleIso

/-- **The structure sheaf of the diagonal** for the opposite action. -/
def diagonalSheafIso (hn : n ≤ N) :
    diagonalSheaf hn d' w' ≅
      (chartPairInversion hd hw hn hn).restriction.obj (diagonalSheaf hn d w) :=
  (corresponds_restrictToLocus hd hw hn hn _ Inversion.Corresponds.unit).toModuleIso

end StatementNotions.EquivariantSheaf

end
