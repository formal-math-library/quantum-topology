import Canon.Lemmas.Links.Proofs.Subfactor.BasicConstruction
import Canon.Lemmas.Published5.Tunnel.Tower
import Canon.Subfactor.SmallIndex.Proofs.Foundations.PrincipalGraph.Tower

/-!
# The dual principal graph and the basic construction

The dual principal graph of a subfactor `N ⊆ M` of finite index is defined by bimodules over `N`
and `M`.  It is the principal graph of the inclusion `M ⊆ M₁` of `M` in its basic construction.

## Main result

* `VonNeumannAlgebra.isDualPrincipalGraph_iff_isPrincipalGraph`
-/

open Subfactor SmallIndexSubfactors

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M M₁ : VonNeumannAlgebra H} {e : H →L[ℂ] H}

/-- **The dual principal graph of `N ⊆ M` is the principal graph of `M ⊆ M₁`**, where `M₁` is the
basic construction of the subfactor `N ⊆ M` of finite index. -/
theorem isDualPrincipalGraph_iff_isPrincipalGraph
    (h : Published.Subfactor.IsBasicConstruction N M M₁ e) (hfin : jonesIndex N M ≠ ⊤)
    {V : Type*} (Γ : PointedGraph V) : N.IsDualPrincipalGraph M Γ ↔ M.IsPrincipalGraph M₁ Γ := by
  have hb := Published.Links.BasicConstruction.isBasicConstruction_of_published h hfin
  obtain ⟨L, f, tr, hL, h0, h1, -, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top h.2.1 hb.isIIOneFactor hb.le
      (by rwa [hb.jonesIndex_eq])
  have hT := Published5.isJonesTower_cons hL h0 h1 (h1 ▸ htr 1) h.1 h.2.2.1 hfin hb
  have key : ∀ (f' : ℕ → H →L[ℂ] H) (_ : f = f') (hf' : _),
      Γ.Isomorphic (projectionGraph
        (fun k => relativeCommutant (L 0).toStarSubalgebra (L k).toStarSubalgebra) f' hf') ↔
        Γ.Isomorphic (principalGraphOfTower hL) := by
    rintro _ rfl _
    rfl
  rw [isDualPrincipalGraph_iff_isomorphic_tower hT, isPrincipalGraph_iff_isomorphic_tower hL]
  refine key _ (funext fun k => ?_) _
  obtain _ | k := k
  · exact hL.isAlgebraic.e_zero
  · rfl

end VonNeumannAlgebra
