/-
Codes of vertical vertices as Seifert invariants.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.CodePresentation
import Canon.Lemmas.Links3.Proofs.Seifert.BorderedGroup
import Canon.Lemmas.Links3.Proofs.Seifert.ListedPresentation
import Canon.Manifold3.SeifertInvariants

/-!
# Codes of vertical vertices

The proofs that decide isomorphism of the groups of graph manifolds write the invariants of a
Seifert fibred piece as a code, with the ends at the boundary circles of the base.  A code without
circles is a Seifert symbol with `b = 0` and an order of its pairs.  The relators that are listed
for the fibre and the base of a code present the official group of a Seifert fibre space with
boundary.

## Main results

* `Published3.Links.VerticalCode.exists_symbol_eq`, `Published3.Links.VerticalCode.symbol_eq_iff`:
  the codes without circles are the symbols with `b = 0`.
* `Published3.Links.VerticalCode.exists_baseRelators_equiv`: the listed relators.
-/

open LowDimensionalTopology LowDimensionalTopology.Fibred

namespace Published3.Links.VerticalCode

/-- The Seifert symbol of the base and the cones of a code. -/
def symbol (c : VerticalCode) : Manifold3.SeifertSymbol where
  b := 0
  orientableBase := c.1.1
  genus := c.1.2
  pairs := c.2.1

/-- Every symbol with `b = 0` is the one of a code without circles. -/
theorem exists_symbol_eq (I : Manifold3.SeifertSymbol) :
    I.b = 0 ↔ ∃ c : VerticalCode, c.2.2 = [] ∧ symbol c = I := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := Quotient.exists_rep I.pairs
    exact ⟨((I.orientableBase, I.genus), l, []), rfl,
      Manifold3.SeifertSymbol.ext h.symm rfl rfl hl⟩
  · rintro ⟨c, -, rfl⟩
    rfl

/-- Two codes without circles have the same symbol exactly when they agree up to the order of the
cones. -/
theorem symbol_eq_iff {c d : VerticalCode} :
    symbol c = symbol d ↔ c.1 = d.1 ∧ c.2.1.Perm d.2.1 := by
  rw [symbol, symbol, Manifold3.SeifertSymbol.mk.injEq, Multiset.coe_eq_coe, Prod.ext_iff]
  tauto

open ListedSeifert Published3.Seifert SeifertPresentation NormalSurfaces

/-- **The relators of the base of a code are the official ones**: the group with the letters of the
fibre and the base and the listed relators is the official group of the Seifert fibre space with
boundary, and the letters correspond to the generators in their order. -/
theorem exists_baseRelators_equiv (c : VerticalCode) :
    ∃ φ : PresentedGroup (borderedRelators c.1.1 c.1.2 c.numCircles fun i =>
          (c.orders i, c.invariants i)) ≃*
        listedGroup (c.genNum, VerticalCode.baseRelators c),
      ∀ x, φ (PresentedGroup.of x) = PresentedGroup.of (number _ _ _ x) := by
  let P : Presentation := (c.genNum, c.baseRelators)
  let L : Option (SeifertClass.Gen c.1.1 c.1.2 (c.numCones + c.numCircles)) → ℕ :=
    ClosedFibred.letterIndex _ _ _
  have hinj : Function.Injective L := ClosedFibred.letterIndex_injective
  let A : SeifertBordered.BorderedGroup c.1.1 c.1.2 c.numCircles c.orders c.invariants →*
      listedGroup P :=
    PresentedGroup.toGroup ((VerticalCode.baseRelators_iff (Sol.gen P)).1 fun _ h =>
      Sol.eval_gen_relator h)
  have hA : ∀ a, A (PresentedGroup.of a) = Sol.gen P (L a) := fun a => PresentedGroup.toGroup.of _
  let v : Option (SeifertClass.Gen c.1.1 c.1.2 (c.numCones + c.numCircles)) →
    SeifertBordered.BorderedGroup c.1.1 c.1.2 c.numCircles c.orders c.invariants :=
      PresentedGroup.of
  have hv : Function.extend L v 1 ∘ L = v := funext fun a => hinj.extend_apply _ _ a
  obtain ⟨B, hB⟩ := Sol.exists_hom_of_eval (P := P) (Function.extend L v 1)
    (fun k hk => Function.extend_apply' _ _ _ fun ⟨a, ha⟩ =>
      (ClosedFibred.letterIndex_lt a).not_ge (hk.trans ha.ge))
    ((VerticalCode.baseRelators_iff _).2 fun W hW => by
      change FreeGroup.lift (Function.extend L v 1 ∘ L) W = 1
      rw [hv]
      exact (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift v) (PresentedGroup.mk _)
        fun _ => FreeGroup.lift_apply_of) W).trans (PresentedGroup.one_of_mem hW))
  let φ := A.toMulEquiv B
    (PresentedGroup.ext fun a => by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hA, hB, hinj.extend_apply])
    (Sol.hom_ext_gen fun k hk => by
      obtain ⟨a, rfl⟩ := ClosedFibred.exists_letterIndex_eq (ε := c.1.1) (g := c.1.2)
        (r := c.numCones + c.numCircles) hk
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hB]
      exact (congrArg A (hinj.extend_apply v 1 a)).trans (hA a))
  refine ⟨(SeifertBordered.borderedGroupEquiv c.orders c.invariants _ _ _).symm.trans φ,
    fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (Equiv.optionCongr
    (generatorEquiv c.1.2 (c.numCones + c.numCircles) c.1.1)).surjective x
  have hy := (SeifertBordered.borderedGroupEquiv c.orders c.invariants _ _ _).symm_apply_eq.2
    (SeifertBordered.borderedGroupEquiv_of c.orders c.invariants y).symm
  refine (congrArg φ hy).trans ((hA y).trans ?_)
  exact congrArg PresentedGroup.of (number_map y).symm

end Published3.Links.VerticalCode
