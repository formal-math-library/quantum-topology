/-
The dimensions of the homology of satellites.
-/
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.RefinedNotions.Satellite.CableHomology
import Canon.Lemmas.RefinedNotions.Satellite.FieldRanks
import Canon.Lemmas.RefinedNotions.Satellite.SpaceDiagram

/-!
# The dimensions of the homology of satellites

The homology of the satellites of a framed link has the dimensions of the Khovanov homology of the
diagrams of its cables, over every field of characteristic zero.

## Main results

* `RefinedNotions.finrank_satellite`: **the dimensions**.
-/

open CategoryTheory FoamCat Diagram Module

namespace RefinedNotions

/-!
### From the rationals to every field of characteristic zero

`nonempty_homology_satellite_bracket` is stated over `ℚ` only, while `finrank_satellite` needs it
over every field `k` of characteristic zero. The commands below restate it, and the declarations
over `ℚ` that its proof uses, with `k` in the place of `ℚ`. They rewrite the proofs in the same way,
and the kernel checks every one of them anew. The results are in the namespace `OverField`.
It would be simpler to state the imported lemmas over `k` in the first place.
-/

/-- Whether a declaration is one of this library. -/
private def isOurs (env : Lean.Environment) (n : Lean.Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => Lean.Name.isPrefixOf `Canon (env.header.moduleNames[i.toNat]!)
  | none => false

/-- Whether a declaration has to be restated when `ℚ` is replaced by another field. A theorem that
uses `ℚ` in its proof alone can stay as it is. -/
private partial def speaksOfRat (seen : IO.Ref (Std.HashMap Lean.Name Bool)) (n : Lean.Name) :
    Lean.MetaM Bool := do
  if n == ``Rat then return true
  if let some b := (← seen.get)[n]? then return b
  let env ← Lean.getEnv
  let some c := env.find? n | return false
  let mut b := c.type.getUsedConstants.contains ``Rat
  if !b && isOurs env n then
    let mut used := c.type.getUsedConstants
    if let Lean.ConstantInfo.defnInfo v := c then
      used := used ++ v.value.getUsedConstants
    b ← used.anyM (speaksOfRat seen)
  seen.modify fun s => s.insert n b
  return b

mutual

/-- Replaces `ℚ` in a term by the field `xs[0]`, whose instances are the rest of `xs`. -/
private partial def overField (seen : IO.Ref (Std.HashMap Lean.Name Bool))
    (xs : Array Lean.Expr) (e : Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Core.transform e (pre := fun e => do
    if e.isAppOfArity ``Rat.instOfNat 1 then
      let type ← overField seen xs (← Lean.Meta.inferType e)
      return Lean.TransformStep.done (← Lean.Meta.synthInstance type)
    let Lean.Expr.const n us := e | return Lean.TransformStep.continue
    unless ← speaksOfRat seen n do return Lean.TransformStep.continue
    let K := xs[0]!
    if n == ``Rat then return Lean.TransformStep.done K
    if n == ``instDecidableEqRat then
      let eq := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.levelOne]) K (Lean.mkBVar 1) (Lean.mkBVar 0)
      let dec := Lean.mkApp (Lean.mkConst ``Classical.propDecidable) eq
      return Lean.TransformStep.done
        (Lean.Expr.lam `a K (Lean.Expr.lam `b K dec .default) .default)
    if isOurs (← Lean.getEnv) n then
      let new ← restate seen xs n
      return Lean.TransformStep.done (Lean.mkAppN (Lean.mkConst new us) xs)
    let type ← overField seen xs (← Lean.Meta.inferType e)
    return Lean.TransformStep.done (← Lean.Meta.synthInstance type))

/-- Restates a declaration over the field `xs[0]`, and returns the name of the result. -/
private partial def restate (seen : IO.Ref (Std.HashMap Lean.Name Bool))
    (xs : Array Lean.Expr) (n : Lean.Name) : Lean.MetaM Lean.Name := do
  let new := `RefinedNotions.OverField ++ n
  if (← Lean.getEnv).contains new then return new
  let c ← Lean.getConstInfo n
  let type ← Lean.Meta.mkForallFVars xs (← overField seen xs c.type)
  match c with
  | Lean.ConstantInfo.thmInfo v =>
    let value ← Lean.Meta.mkLambdaFVars xs (← overField seen xs v.value)
    try
      Lean.addDecl (Lean.Declaration.thmDecl
        { name := new, levelParams := v.levelParams, type := type, value := value })
    catch ex => Lean.throwError m!"{n} over a field: {ex.toMessageData}"
  | Lean.ConstantInfo.defnInfo v =>
    let value ← Lean.Meta.mkLambdaFVars xs (← overField seen xs v.value)
    try
      Lean.addDecl (Lean.Declaration.defnDecl
        { name := new, levelParams := v.levelParams, type := type, value := value,
          hints := v.hints, safety := v.safety })
    catch ex => Lean.throwError m!"{n} over a field: {ex.toMessageData}"
  | _ => Lean.throwError m!"{n} is neither a theorem nor a definition"
  return new

end

-- The limits are raised since this one command checks the proofs of many lemmas.
set_option Elab.async false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
run_cmd Lean.Elab.Command.liftTermElabM do
  let fields ← Lean.Elab.Term.elabType (← `(∀ {k : Type} [Field k] [CharZero k], True))
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let fields ← Lean.instantiateMVars fields
  let seen ← IO.mkRef (∅ : Std.HashMap Lean.Name Bool)
  Lean.Meta.forallTelescope fields fun xs _ => do
    let _ ← restate seen xs ``nonempty_homology_satellite_bracket
    return ()

/-- **The dimensions of the homology of satellites.**  Let `Φ` be the satellite functor of the
framed link `T` in which the writhe comes off the quantum degree.  On the colours `q^(t i) c^(m i)`
its homology in the bidegree `(i, j)` has the dimension of the rational Khovanov homology of the
cable of `T` in the height `i` and the degree `-(j - ∑ t) + w`, where `w` is the writhe of the
cable. -/
theorem finrank_satellite {k : Type} [Field k] [CharZero k] {r : ℕ} {T : FramedTangle r [] []}
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0}
    (hΦ : IsSatelliteFunctor T Φ (some fun w => (0, w))) (t : Fin r → ℤ) (m : Fin r → ℕ)
    (p : ℤ × ℤ) (o : (cablePD T m).Orientation)
    (ho : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (Finset.univ.filter fun c => (cablePD T m).sign o c = ε).card =
        crossingCount ε (cabledDiagram T.layers m)) :
    FiniteDimensional k ((tautologicalHomology k).obj (Φ.obj (powerTuple k t m)) p) ∧
      finrank k ((tautologicalHomology k).obj (Φ.obj (powerTuple k t m)) p) =
        finrank ℚ (KhovanovB.homology ℚ (cablePD T m) o p.1 (-(p.2 - ∑ i, t i) +
          (crossingCount 1 (cabledDiagram T.layers m) -
            crossingCount (-1) (cabledDiagram T.layers m)))) := by
  let w : ℤ := crossingCount 1 (cabledDiagram T.layers m) -
    crossingCount (-1) (cabledDiagram T.layers m)
  obtain ⟨e⟩ := OverField.RefinedNotions.nonempty_homology_satellite_bracket hΦ t m p.1 p.2
  obtain ⟨f⟩ := KhovanovB.nonempty_bracketHomologyEquiv_of_iso k
    (iso_wordCode _ (fits_of_isPath (isPath_cabledDiagram m T.isPath)).1
      (fits_of_isPath (isPath_cabledDiagram m T.isPath)).2) (cableCode T m).isPlanar _ _
  obtain ⟨g⟩ := nonempty_equiv_homology (o := o) (i := p.1) (j := -(p.2 - ∑ i, t i) + w)
    ⟨e.trans f.symm⟩ (by rw [ho (-1) (Or.inr rfl)]; simp) (by
      rw [ho 1 (Or.inl rfl), ho (-1) (Or.inr rfl)]
      simp only [Option.elim_some, w]
      ring)
  obtain ⟨h, h'⟩ := finrank_homology_eq_rat k (cablePD T m) o p.1 (-(p.2 - ∑ i, t i) + w)
  exact ⟨Module.Finite.equiv g.symm, g.finrank_eq.trans h'⟩

end RefinedNotions
