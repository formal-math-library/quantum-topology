import Canon.Lemmas.Soergel.Yified.NaturalHomotopy

/-!
# The middle variables of a tensor product on y-ified homology

On the homology for labelled strands of a tensor product of twisted actions, the middle variable
of the slot `σ i` acts as the left variable of the slot `i`.

## Main results

* `Soergel.TwistedAction.act_middle_eq_labelledX`.
-/



noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type} {M N : BimoduleComplex k n}
  {σ τ : Equiv.Perm (Fin n)}

theorem tensorLeftEnd_mem_biCentralizer (f : M.biCentralizer) :
    tensorLeftEnd M N ⟨f.1, f.2.2⟩ ∈ (M.tensor N).biCentralizer := by
  refine mem_biCentralizer_of_mem_biHom ⟨fun i t => ?_, fun i t => ?_⟩
  · refine LinearMap.congr_fun (f := tensorLeftEnd M N ⟨f.1, f.2.2⟩ ∘ₗ (M.tensor N).xl i)
      (g := (M.tensor N).xl i ∘ₗ tensorLeftEnd M N ⟨f.1, f.2.2⟩)
      (tensor_ext M N fun m m' => ?_) t
    exact congrArg (fun u => tmul M N u m') ((mem_biHom_of_mem_biCentralizer f.2).1 i m)
  · refine LinearMap.congr_fun (f := tensorLeftEnd M N ⟨f.1, f.2.2⟩ ∘ₗ (M.tensor N).xr i)
      (g := (M.tensor N).xr i ∘ₗ tensorLeftEnd M N ⟨f.1, f.2.2⟩)
      (tensor_ext M N fun m m' => rfl) t

/-- A middle variable, as an endomorphism of the tensor product. -/
def middle (M N : BimoduleComplex k n) (i : Fin n) : (M.tensor N).biCentralizer :=
  ⟨_, tensorLeftEnd_mem_biCentralizer (N := N) ⟨M.xr i, xr_mem_biCentralizer M i⟩⟩

theorem middle_apply_mkQ (i : Fin n) (m : M.carrier) (m' : N.carrier) :
    (middle M N i).1 (tmul M N m m') = tmul M N (M.xr i m) m' :=
  rfl

/-- The middle variable of the slot `σ i` acts as the left variable of the slot `i`. -/
theorem act_middle_eq_labelledX (S : TwistedAction M σ) (T : TwistedAction N τ) (lab : Fin n → ι)
    (i : Fin n)
    (h : Commute ((S.tensor T).labelledD lab)
      (scalarEnd ι ((M.tensor N).hochschildEnd Finset.univ (middle M N (σ i))))) :
    OperatorHomology.act _ h = (S.tensor T).labelledX lab i := by
  refine (act_hochschildEnd_eq_of_homotopy (S.tensor T) lab
    (h := ⟨_, tensorLeftEnd_mem_biCentralizer (N := N) ⟨S.ξ i, S.xi_mem_biCentralizer i⟩⟩)
    ?_ ?_ _ h).symm
  · refine tensor_ext M N fun m m' => ?_
    have hd : M.d (S.ξ i m) + S.ξ i (M.d m) = M.xl i m - M.xr (σ i) m :=
      LinearMap.congr_fun (S.isTwistedAction.d_ξ i) m
    have hs : M.sign (S.ξ i m) = -(S.ξ i (M.sign m)) :=
      LinearMap.congr_fun ((S.hasBidegree_ξ i).sign_anticomm (by decide)) m
    change tmul M N (M.xl i m) m' - tmul M N (M.xr (σ i) m) m' =
      (M.tensor N).d (tmul M N (S.ξ i m) m') +
        tensorLeftEnd M N ⟨S.ξ i, _⟩ ((M.tensor N).d (tmul M N m m'))
    rw [tensor_d_tmul, tensor_d_tmul, map_add, hs, ← sub_tmul, ← hd, add_tmul, neg_tmul]
    change _ = _ + (tmul M N (S.ξ i (M.d m)) m' + tmul M N (S.ξ i (M.sign m)) (N.d m'))
    abel
  · intro j
    refine tensor_ext M N fun m m' => ?_
    have hξ : S.ξ j (S.ξ i m) = -(S.ξ i (S.ξ j m)) :=
      LinearMap.congr_fun (S.isTwistedAction.ξ_ξ j i) m
    have hs : M.sign (S.ξ i m) = -(S.ξ i (M.sign m)) :=
      LinearMap.congr_fun ((S.hasBidegree_ξ i).sign_anticomm (by decide)) m
    change tmul M N (S.ξ j (S.ξ i m)) m' + tmul M N (M.sign (S.ξ i m)) (T.ξ (σ j) m') +
        (tensorLeftEnd M N ⟨S.ξ i, _⟩ (tmul M N (S.ξ j m) m' +
          tmul M N (M.sign m) (T.ξ (σ j) m'))) = 0
    rw [map_add, hξ, hs, neg_tmul, neg_tmul]
    change _ + (tmul M N (S.ξ i (S.ξ j m)) m' + tmul M N (S.ξ i (M.sign m)) (T.ξ (σ j) m')) = 0
    abel

end TwistedAction

end Soergel
