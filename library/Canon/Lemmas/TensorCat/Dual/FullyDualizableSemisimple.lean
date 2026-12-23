/-
A fully dualizable finite tensor category over a perfect field is semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.ZigzagSemisimple
import Canon.TensorCat.TC.Dualizable

/-!
# Fully dualizable finite tensor categories are semisimple

Let `C` be a finite tensor category over a perfect field `k` with a full dualizability
structure: a dual `D`, an evaluation `ev`, a bimodule category from `C ⊠ D` to `Vect`, a
coevaluation `coev`, from `Vect` to `D ⊠ C`, the two zigzag equivalences, and infinite chains
of adjunctions through `ev` and `coev` whose units and counits have all their adjoints. Then
the category `C` is semisimple (`TensorCat.FinTensorCat.FullDualizability.isSemisimple`). So
a finite tensor category that is not semisimple is not fully dualizable.

The proof is `TensorCat.FinTensorCat.isSemisimple_of_zigzag`, which is stated on the
components of the structure: it uses the first zigzag equivalence and right adjoints of the
units of the adjunctions `evᴸ ⊣ ev` and `coev ⊣ coevᴿ` of the two chains.
-/

namespace TensorCat

open CategoryTheory

universe w

variable {k : Type w} [Field k]

namespace FinTensorCat

open FinBimodCat

variable {C : FinTensorCat.{w, w, w + 1} k}

/-- In a full dualizability structure the evaluation has a left adjoint 1-morphism, and the
unit of the adjunction is part of an infinite chain of adjunctions. -/
theorem FullDualizability.exists_leftAdjoint_ev (t : C.FullDualizability) :
    ∃ (L : FinBimodCat k (vect k) t.duality.prod) (adj : Adjunction L t.duality.ev),
      HasAdjointChain adj.unit := by
  obtain ⟨e, he⟩ := t.ev_chain
  exact e.exists_leftAdjoint (he (-1)).2.1

/-- In a full dualizability structure the coevaluation has a right adjoint 1-morphism, and
the unit of the adjunction is part of an infinite chain of adjunctions. -/
theorem FullDualizability.exists_rightAdjoint_coev (t : C.FullDualizability) :
    ∃ (R : FinBimodCat k t.duality.prod' (vect k)) (adj : Adjunction t.duality.coev R),
      HasAdjointChain adj.unit := by
  obtain ⟨c, hc⟩ := t.coev_chain
  exact c.exists_rightAdjoint (hc 0).1.1

/-- A finite tensor category over a perfect field that has a full dualizability structure is
semisimple. -/
theorem FullDualizability.isSemisimple [PerfectField k] (t : C.FullDualizability) :
    IsSemisimple C.carrier := by
  obtain ⟨L, adj, hadj⟩ := t.exists_leftAdjoint_ev
  obtain ⟨Rc, adjc, hadjc⟩ := t.exists_rightAdjoint_coev
  exact isSemisimple_of_zigzag adj hadj adjc hadjc t.duality.zigzag

end FinTensorCat

end TensorCat
