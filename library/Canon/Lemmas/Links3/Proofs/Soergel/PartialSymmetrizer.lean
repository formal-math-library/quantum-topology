import Canon.Lemmas.Links3.Soergel.ExternalTensor
import Canon.Lemmas.Soergel.Symmetrizer.HMComplex

/-!
# A symmetrizer on some of the strands of a braid

The complexes by which Hogancamp and Mellit compute the homology of torus links are tensor products
of the complex of a braid with the symmetrizer on the first strands. In the proofs the other strands
are added one by one, as polynomial variables. They can also be put next to the symmetrizer at once,
by the external tensor product.

## Main results

* `Published3.Links.htpyEquiv_block`: the symmetrizer on the first strands.
* `Published3.Links.homotopyEquivalent_hmComplex`: its product with the complex of a braid.
-/

namespace Published3.Links

open _root_.Soergel _root_.Soergel.BimoduleComplex _root_.Soergel.Symmetrizer

variable {k : Type} [CommRing k] (fam : KFamily k) (l p : ℕ)

/-- The symmetrizer on the first `l` of `l + p` strands is the external tensor product of the
symmetrizer on `l` strands with the polynomial ring in `p` variables. -/
theorem htpyEquiv_block :
    HtpyEquiv (fam.block l (l + p)) (externalTensor (fam.KE l) (regular k p)) := by
  induction p with
  | zero =>
    exact (fam.block_self l).symm ▸ (ExternalTensor.htpyEquiv_regular_zero (fam.KE l)).symm
  | succ p ih =>
    have h : fam.block l (l + p + 1) = (fam.block l (l + p)).extend :=
      fam.block_succ (Nat.le_add_right l p)
    exact (h ▸ ih.extend).trans (ExternalTensor.htpyEquiv_regular_succ p (fam.KE l)).symm

/-- **The complexes of the induction of Hogancamp and Mellit.** The complex of a braid word `u` with
the symmetrizer `K_l` on the first `l` of its `l + p` strands is `F(u) ⊗ (K_l ⊔ 1_p)` up to homotopy
equivalence. Here `F(u)` is the Rouquier complex of the word, `⊔` is the external tensor product and
`1_p` is the polynomial ring in `p` variables. -/
theorem homotopyEquivalent_hmComplex (u : List (ℕ × Bool)) :
    (fam.hmComplex l (l + p) u).HomotopyEquivalent
      ((rouquierHM k (l + p) (word (l + p) u)).tensor
        (externalTensor (fam.KE l) (regular k p))) :=
  ((HtpyEquiv.shift_tensor_shift _ _ _ _ 0 0 (zero_add _) (zero_add _)).symm.trans
    ((rouquierHM_htpyEquiv_shift_rouquierEH k (l + p) _).symm.tensor
      ((HtpyEquiv.shift_zero _).trans (htpyEquiv_block fam l p)))).homotopyEquivalent

end Published3.Links
