import Canon.Lemmas.TensorCat.VecG.CoendHopf
import Canon.Lemmas.TensorCat.VecG.CoendPairing

/-!
# The quotient Hopf algebra of the coend of graded vector spaces

For a finite abelian group `G` and an abelian 3-cocycle with trivial associator, the coend is the
group algebra of `G`.  It is its own quotient by the annihilator of the pairing when that pairing
is nondegenerate, and its quotient is the unit object when all values of the pairing are `1`.

* `TensorCat.VecG.isCoendHopfAlgebra_coendHopfObj`: the group algebra is the Hopf algebra of the
  coend.
* `TensorCat.VecG.isCoendPairingQuotient_id`, `TensorCat.VecG.isCoendPairingQuotient_coendSum`:
  the two quotients.
-/

universe u

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  (ζ : mulAbelianCocycles₃ G kˣ) (h1 : ∀ a b c, ζ.1.1 a b c = 1)

include h1 in
/-- The group algebra is the Hopf algebra structure of the coend. -/
theorem isCoendHopfAlgebra_coendHopfObj :
    letI := coendHopfObj ζ h1 1
    IsCoendHopfAlgebra (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι :=
  letI := coendHopfObj ζ h1 1
  ⟨tensorHom_coendι_comp_shiftMul ζ h1, coendι_comp_sumCounit ζ h1, coendι_comp_diagComul ζ h1⟩

include h1 in
/-- When the matrix of the pairing has trivial kernel, the coend with its Hopf algebra structure
is its own quotient by the annihilator. -/
theorem isCoendPairingQuotient_id
    (hnd : ∀ v : G → k, (∀ h, ∑ g : G, v g * (pairingScalar ζ g h : k) = 0) → v = 0) :
    letI := coendHopfObj ζ h1 1
    IsCoendPairingQuotient (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ)
      (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ))) :=
  letI := coendHopfObj ζ h1 1
  { isCoendHopfAlgebra := isCoendHopfAlgebra_coendHopfObj ζ h1
    isPairingCokernel := isPairingCokernel_id ζ hnd
    isMonHom := inferInstance
    isComonHom := inferInstance }

include h1 in
/-- When all the values of the pairing are `1`, the quotient Hopf algebra of the coend is the
unit object, by the sum of the coefficients. -/
theorem isCoendPairingQuotient_coendSum (hβ : ∀ g h, pairingScalar ζ g h = 1) :
    letI := coendHopfObj ζ h1 1
    letI := unitHopfObj ζ h1
    IsCoendPairingQuotient (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ) (coendSum k ζ) := by
  let _ := coendHopfObj ζ h1 1
  let _ := unitHopfObj ζ h1
  have hs : coendSum k ζ = sumCounit ζ := by
    apply hom_ext
    intro g u
    obtain ⟨⟩ := u
    rw [mat_coendSum, sumCounit, mat_smap, if_pos rfl]
  refine ⟨isCoendHopfAlgebra_coendHopfObj ζ h1, isPairingCokernel_coendSum ζ hβ,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hs]
    exact BimonObj.one_counit (coendObj k (mulAbelianCocycles₃.toCocycle ζ))
  · rw [hs]
    exact BimonObj.mul_counit (coendObj k (mulAbelianCocycles₃.toCocycle ζ))
  · rw [hs]
    exact Category.comp_id _
  · rw [hs]
    change sumCounit ζ ≫ (λ_ _).inv = diagComul ζ ≫ (sumCounit ζ ⊗ₘ sumCounit ζ)
    simp only [diagComul, sumCounit, leftUnitor_inv_eq, mono_eq_smap, smap_tensorHom, smap_comp]
    exact smap_congr (fun _ => by simp [cocycle_eq_one ζ h1]) (fun _ _ => rfl)

end VecG

end TensorCat
