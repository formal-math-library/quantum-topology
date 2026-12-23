/-
The quantum algebra of a vertex of dimension zero.
-/
import Canon.Lemmas.ChainFactorization.QuiverLocalization
import Canon.QuantumGroup.QuantumQuiver.MomentMap

/-!
# A vertex of dimension zero

The quantum algebra of one vertex of dimension zero has a character and its moment ideal is zero,
so one is outside it, whatever the scalars.  There a character `θ` of the trivial group has
weight zero, although `θ` itself need not be zero.

## Main results

* `ShortProofs.QuiverReductionTests.one_notMem_momentIdeal_dimensionZero`: one is outside.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver

namespace ShortProofs.QuiverReductionTests

/-- **One is outside the moment ideal of a vertex of dimension zero.** -/
theorem one_notMem_momentIdeal_dimensionZero {k : Type*} [CommRing k] [Nontrivial k] (q : kˣ)
    (ξ : Fin 1 → k) :
    (1 : DetLocalizedQuantumQuiverAlgebra q
        (⟨Fin 1, Fin 0, Fin.elim0, Fin.elim0⟩ : SourceTargetQuiver) (fun _ => 0)) ∉
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q
        (⟨Fin 1, Fin 0, Fin.elim0, Fin.elim0⟩ : SourceTargetQuiver) (fun _ => 0) ξ := by
  let Q₀ : SourceTargetQuiver := ⟨Fin 1, Fin 0, Fin.elim0, Fin.elim0⟩
  let G : Q₀.MatrixFamily (fun _ => 0) k := fun _ i => Fin.elim0 i
  have hG : QuiverFrobenius.IsQuiverFamily q G :=
    ⟨fun e => Fin.elim0 e, fun e => Fin.elim0 e, fun x => x.elim Fin.elim0 Fin.elim0⟩
  let φ := DetLocalizedQuantumQuiverAlgebra.lift G hG fun x => x.elim Fin.elim0 Fin.elim0
  have hI : DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q₀ (fun _ => 0) ξ = ⊥ :=
    Submodule.span_eq_bot.2 fun z ⟨_, i, _⟩ => Fin.elim0 i
  intro h
  rw [hI] at h
  have h1 := congrArg φ ((Submodule.mem_bot _).1 h)
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

end ShortProofs.QuiverReductionTests

end
