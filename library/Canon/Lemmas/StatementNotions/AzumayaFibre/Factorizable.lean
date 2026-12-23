/-
The small quantum group is factorizable for factorisable data of the braiding.
-/
import Canon.ChainFactorization.CharacterVariety.BraidingData
import Canon.Lemmas.StatementNotions.SmallHopf.Factorizable

/-!
# The small quantum group is factorizable

For factorisable data of the braiding the map `f ↦ (id ⊗ f)(R₂₁ R)` from the linear forms on the
small quantum group to the small quantum group is bijective.

## Main result

* `StatementNotions.SmallHopf.isFactorizable`
-/

open TensorProduct QuantumGroup ChainFactorization ShortProofs

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}

/-- **The small quantum group is factorizable** for factorisable data of the braiding. -/
theorem isFactorizable (hD : IsFactorisableBraiding D)
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) : Hopf.IsFactorizable ℂ R :=
  let ⟨_, hR', hF⟩ := hD.exists_isFactorizable
  Supplements.SmallHopf.eq_of_forall_map_eq (fun V W => (hR' V W).trans (hR V W).symm) ▸ hF

end StatementNotions.SmallHopf
