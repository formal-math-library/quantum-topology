/-
Class functions of loops are invariant under the quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassTraces
import Canon.Lemmas.StatementNotions.GenusOne.LoopConnection

/-!
# Invariance of the class functions

The invariant functions on the torus are combinations of characters of representations of the
quantum group, so a linear map on them is determined by its values on the characters.  The class
functions of a loop are therefore invariant under the action of the quantum group on the moduli
algebra, like the quantum traces of the loop.

## Main results

* `StatementNotions.GenusOne.torusInvariants_hom_ext`: linear maps with the same values on characters.
* `StatementNotions.GenusOne.act_classTrace`: the class functions of a loop are invariant.
-/

open ChainFactorization Coalgebra FurtherNotions.QuantumGroup.ReductiveDatum QuantumGroup
open StatementNotions.SmallHopf (quantumTrace)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- Linear maps on the invariant functions of the torus with the same values on the characters of
the representations of the quantum group are equal. -/
theorem torusInvariants_hom_ext {B : Type*} [AddCommGroup B] [Module ℂ B]
    {c c' : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₗ[ℂ] B}
    (h : ∀ V : FreeLusztigRep G ℂ q, c ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      c' ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩) : c = c' := by
  refine LinearMap.ext fun ⟨f, hf⟩ ↦ ?_
  suffices ∃ h : f ∈ torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)),
      c ⟨f, h⟩ = c' ⟨f, h⟩ from this.2
  replace hf := mem_span_repCharacter q (mem_torusInvariants_iff.1 hf)
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨V, rfl⟩ := hf
    exact ⟨_, h V⟩
  | zero => exact ⟨zero_mem _, (map_zero c).trans (map_zero c').symm⟩
  | add f g _ _ hf hg =>
    obtain ⟨hf, ef⟩ := hf
    obtain ⟨hg, eg⟩ := hg
    exact ⟨add_mem hf hg, (map_add c ⟨f, hf⟩ ⟨g, hg⟩).trans
      ((congrArg₂ (· + ·) ef eg).trans (map_add c' ⟨f, hf⟩ ⟨g, hg⟩).symm)⟩
  | smul r f _ hf =>
    obtain ⟨hf, ef⟩ := hf
    exact ⟨Subalgebra.smul_mem _ hf r, (map_smul c r ⟨f, hf⟩).trans
      ((congrArg (r • ·) ef).trans (map_smul c' r ⟨f, hf⟩).symm)⟩

/-- **The class functions of a loop are invariant.** -/
theorem act_classTrace {g : ℕ} (l : SurfaceLoop g)
    {c : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₗ[ℂ]
      moduliAlgebra D g}
    (hc : ∀ V : FreeLusztigRep G ℂ q, c ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (loopMatrix D g l V) (quantumTrace G.twoRhoCoweight V))
    (u : RestrictedUq G.latticeDatum ℂ q) (f) :
    (moduliAlgebra.action D g).act u (c f) = counit (R := ℂ) u • c f :=
  LinearMap.congr_fun (torusInvariants_hom_ext (c := (moduliAlgebra.action D g).act u ∘ₗ c)
    (c' := counit (R := ℂ) u • c) fun V ↦ by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, hc, act_entriesOf_quantumTrace]) f

end StatementNotions.GenusOne
