/-
Factorisable data and the representations of the small quantum group.
-/
import Canon.Lemmas.Hopf.FactorizableModules
import Canon.Lemmas.ShortProofs.CharacterVariety.FactorisablePair

/-!
# Factorisable data make the braiding of the small quantum group non-degenerate

The data `D` of the braiding give the small quantum group an R-matrix, and with it a braiding of its
finite-dimensional representations.  The data are factorisable exactly when this braiding is
non-degenerate.

* `ShortProofs.isFactorisableBraiding_iff_hasTrivialMugerCenter`
-/

open QuantumGroup ChainFactorization StatementNotions
open scoped TensorProduct

namespace ShortProofs

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- **The data are factorisable exactly when the braided category of the finite-dimensional
representations of the small quantum group has non-degenerate braiding**: only the sums of copies of
the trivial representation have trivial double braiding with all representations. -/
theorem isFactorisableBraiding_iff_hasTrivialMugerCenter (hq : G.IsFrobeniusOrder q) :
    IsFactorisableBraiding D ↔
      ∃ (R : SmallHopf G q ⊗[ℂ] SmallHopf G q) (hR : Hopf.IsUniversalRMatrix ℂ R),
        (∀ V W : FreeLusztigRep G ℂ q,
          (Module.endTensorEndAlgHom : _ →ₐ[ℂ] Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V))
            (Algebra.TensorProduct.map (SmallHopf.rep V) (SmallHopf.rep W) R) = rMatrix D V W) ∧
        @TensorCat.HasTrivialMugerCenter (Hopf.FDRep ℂ (SmallHopf G q)) _ _
          (Hopf.FDRep.braidedCategory hR) _ := by
  have : Fact (G.IsFrobeniusOrder q) := ⟨hq⟩
  constructor
  · rintro ⟨R, hR, hF⟩
    exact ⟨R, hF.toIsUniversalRMatrix, hR,
      (Hopf.isFactorizable_iff_hasTrivialMugerCenter_fdRep hF.toIsUniversalRMatrix).1 hF⟩
  · rintro ⟨R, hU, hR, hF⟩
    exact ⟨R, hR, (Hopf.isFactorizable_iff_hasTrivialMugerCenter_fdRep hU).2 hF⟩

end ShortProofs
