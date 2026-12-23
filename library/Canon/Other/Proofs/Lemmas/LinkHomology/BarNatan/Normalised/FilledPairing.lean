import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLoops
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.ColourPairing

/-!
# The value of a filled map

Colour the marked points of an arc diagram and all the labels of a filling. The value of a tensor
product of maps in the holes is then the product of their values times that of the pieces that
join the holes.

## Main results

* `Canon.ArcCode.colourHom_fillLocal_eq`.
-/

noncomputable section

namespace Canon.ArcCode

open CategoryTheory Sum BarNatan BarNatan.ComponentData Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T : ∀ i, Smoothing (k i)}
  {p : Point k l → Bool}

/-- The linear map of a filling, evaluated from a colouring of all the labels. -/
theorem colourHom_fillLocal_eq {u : (D.fillSmoothing S).Circle → Bool}
    {v : (D.fillSmoothing T).Circle → Bool}
    (h : ∀ g : ∀ i, Cobordism (S i) (T i), cobordismColour (D.fillCobordism g) u v
        (fun o => p (inr o)) =
      colourValue (Sum.elim (boundaryColour u v fun o => p (inr o)) fun z => p (inl z))
        (D.gluingPieces g))
    (f : ∀ i, LocalHom (localRelations ℤ) (S i) (T i)) :
    colourHom u v (fun o => p (inr o)) (D.fillLocal (localRelations ℤ) f) =
      (∏ i, colourHom (fun c => u (inl ⟨i, c⟩)) (fun c => v (inl ⟨i, c⟩))
          (fun j => p (inl ⟨i, j⟩)) (f i)) *
        colourValue (Sum.elim (boundaryColour u v fun o => p (inr o)) fun z => p (inl z))
          (D.joiningPieces S T) := by
  classical
  obtain ⟨f, rfl⟩ : ∃ f', (fun i => Submodule.Quotient.mk (f' i)) = f :=
    ⟨fun i => (f i).out, funext fun i => Submodule.Quotient.mk_out _⟩
  let L : ∀ i, (Cobordism (S i) (T i) →₀ ℤ) →ₗ[ℤ] GaussianInt := fun i =>
    colourHom (fun c => u (inl ⟨i, c⟩)) (fun c => v (inl ⟨i, c⟩))
      (fun j => p (inl ⟨i, j⟩)) ∘ₗ Submodule.mkQ _
  set J := colourValue (Sum.elim (boundaryColour u v fun o => p (inr o)) fun z => p (inl z))
    (D.joiningPieces S T) with hJ
  have key : ((colourHom u v fun o => p (inr o)) ∘ₗ
        Submodule.mkQ _).compMultilinearMap (D.fillLinear (S := S) (T := T) (K := ℤ)) =
      (LinearMap.mulRight ℤ J).compMultilinearMap
        ((MultilinearMap.mkPiAlgebra ℤ (Fin d) GaussianInt).compLinearMap L) := by
    refine Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun g => ?_
    simp only [LinearMap.compMultilinearMap_apply, Finsupp.coe_basisSingleOne,
      fillLinear_single, Finset.prod_const_one, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.mulRight_apply, L, LinearMap.comp_apply,
      Submodule.mkQ_apply]
    rw [← localClass, colourHom_localClass, h, colourValue_add, colourValue_holePieces, ← hJ]
    refine congrArg (· * J) (Finset.prod_congr rfl fun i _ => ?_)
    rw [D.colourValue_hole g i]
    exact (colourHom_localClass _ _ _ _).symm
  rw [fillLocal_mk]
  exact MultilinearMap.congr_fun key f

end Canon.ArcCode

end
