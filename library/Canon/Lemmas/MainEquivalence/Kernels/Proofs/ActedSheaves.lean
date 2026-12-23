import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.SymmetricSheaves
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelTensor
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows

/-!
# Sheaves with an action

A group acts on a prestack `W` and on a sheaf on it.  If a map `f : W ⟶ V` does not see the action,
the group acts on the arrows from the sheaf to inverse images along `f`, also on a product with
prestacks on which it does not act, and after the product with a kernel.

## Main definitions

* `SatakeTheory.MainEquivalence.ActedSheaf`: sheaves with an action, and their inverse images
  `ActedSheaf.pullback`.
* `ActedSheaf.onKernelArrows`: the action on arrows to products with a kernel.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Inverse images along maps that compose. -/
theorem colourPullback_of_comp {A B C : Prestack k} {σ : A ⟶ B} {s : B ⟶ C} {j : A ⟶ C}
    (h : σ ≫ s = j) : colourPullback s ⋙ colourPullback σ = colourPullback j :=
  (colourPullback_comp (rfl : σ ≫ s = _)).symm.trans (congrArg colourPullback h)

variable {W W' : Prestack k} {H : Type*} [Group H] {s : H → (W ⟶ W)} {s' : H → (W' ⟶ W')}

/-- **A sheaf with an action** of a group that acts on the prestack. -/
abbrev ActedSheaf (hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)) :=
  ActedObject (fun σ => colourPullback (s σ)) fun σ τ => colourPullback_of_comp (hs σ τ)

variable {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}

/-- The inverse image along an equivariant map. -/
def ActedSheaf.pullback (M : ActedSheaf hs) (hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)) (p : W' ⟶ W)
    (hp : ∀ σ, s' σ ≫ p = p ≫ s σ) : ActedSheaf hs' :=
  M.map (colourPullback p) fun σ =>
    (colourPullback_of_comp (hp σ).symm).trans (colourPullback_comp rfl)

variable (hs) {A L T V : Prestack k} (q : V ⟶ T) (K : sheafColours (prod L V)) {f : W ⟶ V}

/-- The action on arrows to products with a kernel. -/
def ActedSheaf.onKernelArrows (R : ActedSheaf fun σ τ => prodMap_of_comp A (hs σ τ))
    (hf : ∀ σ, s σ ≫ f = f) :
    ArrowAction (kernelTensorOver q K A ⋙ colourPullback (prod.map (𝟙 A) (prod.map (𝟙 L) f)))
      ((colourPullback (prod.map (𝟙 A) (prod.snd L W))).obj R.obj) H :=
  (R.pullback (fun σ τ => prodMap_of_comp A (prodMap_of_comp L (hs σ τ)))
    (prod.map (𝟙 A) (prod.snd L W)) fun _ => (prodMap_of_comp A (prod.map_snd _ _)).trans
      (prodMap_of_comp A rfl).symm).onArrows fun σ => congrArg (kernelTensorOver q K A ⋙ ·)
        (colourPullback_of_comp (prodMap_of_comp A (prodMap_of_comp L (hf σ))))

end SatakeTheory.MainEquivalence

end
