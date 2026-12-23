/-
The kernels of tangle diagrams for the opposite torus action.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Kernels
import Canon.Lemmas.StatementNotions.CautisKamnitzer.EvaluationRelation
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Convolution
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.KernelSheaves
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Twist

/-!
# The kernels of tangle diagrams for the opposite torus action

If the kernels of caps, cups and crossings for the opposite action of the torus are the transports
of those for the given action, then so are the kernels of all tangle diagrams.

## Main results

* `StatementNotions.CautisKamnitzer.isTransport_evaluate`
* `StatementNotions.CautisKamnitzer.nonempty_transport_shiftedSheaf`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer Limits ZeroObject
  StatementNotions.EquivariantSheaf

noncomputable section

namespace StatementNotions.CautisKamnitzer

variable {N : ℕ} {d d' : ℤ} {w w' : Fin 2 → ℤ} (hd : d + d' = 0) (hw : w + w' = 0)

/-- Families of complexes on the products `Y_a × Y_b`. -/
abbrev ModuleFamily (N : ℕ) (d : ℤ) (w : Fin 2 → ℤ) (a b : ℕ) : Type 1 :=
  ∀ (ha : a ≤ N) (hb : b ≤ N),
    DerivedCategory ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules

/-- The convolution of families. -/
abbrev composeFamily {a b c : ℕ} (Q : ModuleFamily N d w b c) (P : ModuleFamily N d w a b) :
    ModuleFamily N d w a c := fun ha hc =>
  if hb : b ≤ N then
    letI := wordOrder b
    ((convolution (chartDiagram ha d w) (chartDiagram hb d w) (chartDiagram hc d w)).obj
      (Q hb hc)).obj (P ha hb)
  else 0

/-- The second family is the transport of the first. -/
def IsTransport (a b : ℕ) (x : ModuleFamily N d w a b) (y : ModuleFamily N d' w' a b) : Prop :=
  ∀ (ha : a ≤ N) (hb : b ≤ N),
    Nonempty ((chartPairInversion hd hw ha hb).transport.obj (x ha hb) ≅ y ha hb)

theorem isTransport_composeFamily {a b c : ℕ} (Q : ModuleFamily N d w b c)
    (P : ModuleFamily N d w a b) (Q' : ModuleFamily N d' w' b c) (P' : ModuleFamily N d' w' a b)
    (hQ : IsTransport hd hw b c Q Q') (hP : IsTransport hd hw a b P P') :
    IsTransport hd hw a c (composeFamily Q P) (composeFamily Q' P') := by
  intro ha hc
  by_cases hb : b ≤ N
  · let := wordOrder b
    rw [composeFamily, composeFamily, dif_pos hb, dif_pos hb]
    obtain ⟨e⟩ := (chartInversion ha hd hw).nonempty_convolution_transport (chartInversion hc hd hw)
      (chartInversion hb hd hw) (Q hb hc) (P ha hb)
    exact ⟨e.symm ≪≫ ((convolution (chartDiagram ha d' w') (chartDiagram hb d' w')
        (chartDiagram hc d' w')).mapIso (hQ hb hc).some).app _ ≪≫
      ((convolution (chartDiagram ha d' w') (chartDiagram hb d' w')
        (chartDiagram hc d' w')).obj _).mapIso (hP ha hb).some⟩
  · rw [composeFamily, composeFamily, dif_neg hb, dif_neg hb]
    exact ⟨(chartPairInversion hd hw ha hc).transport.mapZeroObject⟩

variable (N d w) in
/-- The structure sheaves of the diagonals. -/
abbrev diagonalFamily (a : ℕ) : ModuleFamily N d w a a := fun ha _ =>
  (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha d w)

/-- The transport of a sheaf in one degree. -/
theorem nonempty_transport_single {P : Type} [Preorder P] {X X' : GradedRingDiagram P}
    (e : Inversion X' X) {M : X.Modules} {M' : X'.Modules} (f : M' ≅ e.restriction.obj M) (m : ℤ) :
    Nonempty (e.transport.obj ((DerivedCategory.singleFunctor X.Modules m).obj M) ≅
      (DerivedCategory.singleFunctor X'.Modules m).obj M') :=
  ⟨(e.restriction.mapDerivedCategorySingleFunctor m).app M ≪≫
    (DerivedCategory.singleFunctor _ m).mapIso f.symm⟩

theorem isTransport_diagonalFamily (a : ℕ) :
    IsTransport hd hw a a (diagonalFamily N d w a) (diagonalFamily N d' w' a) := by
  intro ha hb
  obtain rfl : ha = hb := rfl
  exact nonempty_transport_single (chartPairInversion hd hw ha ha) (diagonalSheafIso hd hw ha) 0

variable {cap : ∀ k, Fin (k + 1) → ModuleFamily N d w k (k + 2)}
  {cup : ∀ k, Fin (k + 1) → ModuleFamily N d w (k + 2) k}
  {cross : Fin 4 → ∀ k, Fin (k + 1) → ModuleFamily N d w (k + 2) (k + 2)}
  {cap' : ∀ k, Fin (k + 1) → ModuleFamily N d' w' k (k + 2)}
  {cup' : ∀ k, Fin (k + 1) → ModuleFamily N d' w' (k + 2) k}
  {cross' : Fin 4 → ∀ k, Fin (k + 1) → ModuleFamily N d' w' (k + 2) (k + 2)}

/-- **The kernels of diagrams for the opposite action** are the transports of those for the given
action if those of the pieces are. -/
theorem isTransport_evaluate (hcap : ∀ k i, IsTransport hd hw k (k + 2) (cap k i) (cap' k i))
    (hcup : ∀ k i, IsTransport hd hw (k + 2) k (cup k i) (cup' k i))
    (hcross : ∀ l k i, IsTransport hd hw (k + 2) (k + 2) (cross l k i) (cross' l k i))
    {u v : List Bool} (D : TangleDiagram u v) :
    IsTransport hd hw v.length u.length
      (D.evaluate (diagonalFamily N d w) composeFamily cap cup cross)
      (D.evaluate (diagonalFamily N d' w') composeFamily cap' cup' cross') :=
  evaluate_rel (IsTransport hd hw) (isTransport_diagonalFamily hd hw)
    (isTransport_composeFamily hd hw) hcap hcup hcross D

/-- **The transport of a shifted and twisted sheaf.** -/
theorem nonempty_transport_shiftedSheaf {P : Type} [Preorder P] {X X' : GradedRingDiagram P}
    (e : Inversion X' X) {M : X.Modules} {M' : X'.Modules} (f : M' ≅ e.restriction.obj M) (m : ℤ)
    {k k' : ℤ} (hk : k + k' = 0) :
    Nonempty (e.transport.obj (shiftedSheaf M m k) ≅ shiftedSheaf M' m k') :=
  ⟨e.transportTwistSingleIso hk m M ≪≫
    (X'.derivedTwist k').mapIso ((DerivedCategory.singleFunctor _ m).mapIso f.symm)⟩

end StatementNotions.CautisKamnitzer

end
