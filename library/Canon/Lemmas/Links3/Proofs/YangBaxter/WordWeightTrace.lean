import Canon.Lemmas.Links3.Proofs.YangBaxter.CloseStrands
import Canon.Lemmas.QuantumInvariant.TypeACabling.WordTrace

/-!
# The trace of the Hecke algebra weighted by the letters

`QuantumInvariant.wordWeightTrace` sums the diagonal entries of the operator of an element of the
Hecke algebra on the words, each entry times the weights of the letters of its word. It closes all
strands of the operator with the diagonal endomorphism of the weights
(`Published3.YangBaxter.closeStrands`).
-/

open Matrix

namespace Published3.Links.WordWeightTrace

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)
  (hybe : QuantumInvariant.IsLinkValue.siteOp (n := 3) 0 c *
      QuantumInvariant.IsLinkValue.siteOp (n := 3) 1 c *
        QuantumInvariant.IsLinkValue.siteOp (n := 3) 0 c =
    QuantumInvariant.IsLinkValue.siteOp (n := 3) 1 c *
      QuantumInvariant.IsLinkValue.siteOp (n := 3) 0 c *
        QuantumInvariant.IsLinkValue.siteOp (n := 3) 1 c)
  {x s : Kˣ} (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((s : K) - (s : K)⁻¹) • 1)
  {S : Type*} [CommRing S] [Algebra K S] (y : ι → S)

/-- **The weighted trace** of an element of the Hecke algebra is the only entry of the operator on
no strands that is left when all strands of its operator on the words are closed with the diagonal
endomorphism of the weights. -/
theorem closeStrands_wordWeightTrace (m : ℕ)
    (u : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) m) (a b : Fin 0 → ι) :
    YangBaxter.closeStrands (fun _ : Fin m => diagonal y)
      (((QuantumInvariant.heckeAct c hc hybe hquad m u).map (algebraMap K S)).submatrix
        (fun s i => s (Fin.natAdd 0 i)) fun s i => s (Fin.natAdd 0 i)) a b =
      QuantumInvariant.wordWeightTrace c hc hybe hquad y m u := by
  rw [closeStrands_diagonal, QuantumInvariant.wordWeightTrace_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [submatrix_apply, map_apply, Fin.append_right, Algebra.smul_def, mul_comm]

end Published3.Links.WordWeightTrace
