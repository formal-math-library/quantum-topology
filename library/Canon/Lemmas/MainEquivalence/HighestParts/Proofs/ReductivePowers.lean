import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorRetract

/-!
# Powers of reductive groups

The powers of a connected reductive group are connected and reductive.  Homomorphisms to the factors
give a homomorphism to a power.

## Main results

* `MainEquivalence.exists_reductive_power`: the powers.
* `MainEquivalence.exists_comp_eq_of_power`: homomorphisms to them.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsStatement LanglandsTheory HopfAlgebra SatakeTheory
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K]

/-- **The powers of a connected reductive group** are connected and reductive. -/
theorem exists_reductive_power [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) (n : ℕ) :
    ∃ (K : Type u) (_ : CommRing K) (_ : HopfAlgebra k K) (q : Fin (n + 1) → (H →ₐc[k] K)),
      Algebra.FiniteType k K ∧ ConnectedSpace (PrimeSpectrum K) ∧ IsReductive k K ∧
        ∀ R : CommAlgCat.{u} k,
          Function.Bijective fun (g : Points k K R) i => pointsPrecomp (q i) R g := by
  induction n with
  | zero => exact ⟨H, inferInstance, inferInstance, fun _ => BialgHom.id k H, inferInstance,
      inferInstance, hH, fun R => (Equiv.funUnique (Fin 1) (Points k H R)).symm.bijective⟩
  | succ n ih =>
    obtain ⟨K, _, _, q, _, _, hK, hq⟩ := ih
    let π₁ := FDComod.includeLeftBialgHom k H K
    let π₂ := FDComod.includeRightBialgHom k H K
    obtain ⟨h, hc⟩ := isReductive_tensorProduct hH hK
    refine ⟨H ⊗[k] K, inferInstance, inferInstance, Fin.cons π₁ fun i => π₂.comp (q i),
      .trans ‹Algebra.FiniteType k H› inferInstance, hc, h, fun R => ?_⟩
    convert ((Fin.consEquiv fun _ => Points k H R).bijective.comp
      (Function.bijective_id.prodMap (hq R))).comp (bijective_pointsPair_tensor K R) using 1
    funext p i
    exact Fin.cases rfl (fun _ => rfl) i

/-- **Homomorphisms to a power** are given by those to the factors. -/
theorem exists_comp_eq_of_power {n : ℕ} {q : Fin n → (H →ₐc[k] K)} (hq : ∀ R : CommAlgCat.{u} k,
      Function.Bijective fun (g : Points k K R) i => pointsPrecomp (q i) R g) {Z : Type u}
    [CommRing Z] [HopfAlgebra k Z] (f : Fin n → (H →ₐc[k] Z)) :
    ∃ δ : K →ₐc[k] Z, ∀ i, δ.comp (q i) = f i := by
  obtain ⟨e, he⟩ := exists_powerIso hq
  let φ : affineGroupFunctor k Z ⟶ powerGroup k H n :=
    { app R := GrpCat.ofHom (MonoidHom.pi fun i => pointsPrecomp (f i) R)
      naturality _ _ _ := rfl }
  obtain ⟨δ, hδ⟩ := exists_pointsPrecomp_eq (φ ≫ e.inv)
  refine ⟨δ, fun i => bialgHom_ext_points fun R g => ?_⟩
  refine (congrArg (pointsPrecomp (q i) R) (hδ R g).symm).trans ((he R _ i).symm.trans ?_)
  exact congrFun (ConcreteCategory.congr_hom (e.inv_hom_id_app R) ((φ.app R).hom g)) i

end MainEquivalence

end
