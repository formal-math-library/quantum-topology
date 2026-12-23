import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorRetract

/-!
# Representations of a power as sums of exterior products

Let `G` be a connected reductive group over an algebraically closed field of characteristic zero.
Every representation of `Gⁿ⁺¹` is a finite sum of exterior products of irreducible representations
of `G`, one for each factor.

## Main definitions

* `MainEquivalence.exteriorProduct q U`: the exterior product.

## Main results

* `MainEquivalence.exists_sum_exterior`
-/

universe u

open CategoryTheory MonoidalCategory Limits DerivedGeometry LanglandsStatement LanglandsTheory
  HopfAlgebra SatakeTheory
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] {H K : Type u} [CommRing H] [HopfAlgebra k H] [CommRing K]
  [HopfAlgebra k K]

/-- The exterior product of representations of the factors of a power. -/
abbrev exteriorProduct {n : ℕ} (q : Fin n → (H →ₐc[k] K)) (U : Fin n → FDComod.{u, u} k H) :
    FDComod.{u, u} k K :=
  (List.ofFn fun i => FDComod.corestrictObj (q i).toCoalgHom (U i)).foldr (· ⊗ ·) (𝟙_ _)

/-- If the representations of `G` are semisimple, some group with the points of `Gⁿ⁺¹` has
semisimple representations, and the simple ones are exterior products of simple ones. -/
theorem exists_power_simple [IsAlgClosed k] [Algebra.FiniteType k H]
    (hH : ∀ M : FDComod.{u, u} k H, FDComod.IsActSemisimple M) (n : ℕ) :
    ∃ (K : Type u) (_ : CommRing K) (_ : HopfAlgebra k K) (q : Fin (n + 1) → (H →ₐc[k] K)),
      Algebra.FiniteType k K ∧ (∀ R : CommAlgCat.{u} k,
        Function.Bijective fun (g : Points k K R) i => pointsPrecomp (q i) R g) ∧
      (∀ M : FDComod.{u, u} k K, FDComod.IsActSemisimple M) ∧
      ∀ S : FDComod.{u, u} k K, Simple S → ∃ U : Fin (n + 1) → FDComod.{u, u} k H,
        (∀ i, Simple (U i)) ∧ Nonempty (S ≅ exteriorProduct q U) := by
  induction n with
  | zero =>
    refine ⟨H, inferInstance, inferInstance, fun _ => BialgHom.id k H, inferInstance, fun R =>
      (Equiv.funUnique (Fin 1) (Points k H R)).symm.bijective, hH,
        fun M hM => ⟨fun _ => M, fun _ => hM, ⟨?_ ≪≫ (ρ_ _).symm⟩⟩⟩
    exact FDComod.isoOfLinearEquiv (LinearEquiv.refl k M) <| LinearMap.ext fun v =>
      (LinearMap.congr_fun (LinearMap.lTensor_id M.carrier H) (M.coact v)).trans
        (LinearMap.congr_fun (LinearMap.rTensor_id H M.carrier) _).symm
  | succ n ih =>
    obtain ⟨K, _, _, q, hf, hq, hK, hU⟩ := ih
    let π₁ := FDComod.includeLeftBialgHom k H K
    let π₂ := FDComod.includeRightBialgHom k H K
    refine ⟨H ⊗[k] K, inferInstance, inferInstance, Fin.cons π₁ fun i => π₂.comp (q i),
      .trans ‹Algebra.FiniteType k H› inferInstance, fun R => ?_,
      FDComod.isActSemisimple_externalTensor hH hK, fun S hS => ?_⟩
    · convert ((Fin.consEquiv fun _ => Points k H R).bijective.comp
        (Function.bijective_id.prodMap (hq R))).comp (bijective_pointsPair_tensor K R) using 1
      funext p i
      exact Fin.cases rfl (fun _ => rfl) i
    · obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := FDComod.exists_iso_externalTensor hH hK S
      obtain ⟨U, hU, ⟨s⟩⟩ := hU B hB
      obtain ⟨t⟩ := nonempty_corestrict_foldr_iso π₂ (fun i => rfl) U (f := q)
      refine ⟨Fin.cons A U, Fin.cases hA hU, ⟨e ≪≫ ?_⟩⟩
      rw [exteriorProduct, List.ofFn_succ]
      exact (tensorLeft _).mapIso ((FDComod.corestrict π₂.toCoalgHom).mapIso s ≪≫ t)

/-- **Every representation of a power of a connected reductive group is a sum of exterior
products** of irreducible representations of the group. -/
theorem exists_sum_exterior [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {n : ℕ} (e : affineGroupFunctor k K ≅ powerGroup k H (n + 1))
    {p : Fin (n + 1) → (H →ₐc[k] K)} (hp : ∀ (R : CommAlgCat.{u} k) (g : Points k K R) i,
      (e.hom.app R).hom g i = pointsPrecomp (p i) R g) :
    Algebra.FiniteType k K ∧ ∀ M : FDComod.{u, u} k K, ∃ (m : ℕ) (S : Fin m → FDComod.{u, u} k K)
      (b : Bicone S) (U : Fin m → Fin (n + 1) → FDComod.{u, u} k H), Nonempty b.IsBilimit ∧
        Nonempty (b.pt ≅ M) ∧ (∀ j i, Simple (U j i)) ∧
          ∀ j, Nonempty (S j ≅ exteriorProduct p (U j)) := by
  have := hH.1
  obtain ⟨K', _, _, q, hf, hq, hK, hU⟩ := exists_power_simple (fun M => hH.isActSemisimple M) n
  obtain ⟨e', he'⟩ := exists_powerIso hq
  obtain ⟨β, hb, hβ⟩ := exists_bijective_pointsPrecomp_eq (e ≪≫ e'.symm)
  have hpq : ∀ i, β.comp (q i) = p i := fun i => bialgHom_ext_points fun R g =>
    (congrArg (pointsPrecomp (q i) R) (hβ R g).symm).trans ((he' R _ i).symm.trans
      ((congrFun (ConcreteCategory.congr_hom (e'.inv_hom_id_app R) ((e.hom.app R).hom g)) i).trans
        (hp R g i)))
  have := FDComod.isEquivalence_corestrict β.toCoalgHom hb
  let F := FDComod.corestrict β.toCoalgHom
  have : F.Additive := ⟨FDComod.hom_ext rfl⟩
  refine ⟨.of_surjective (β : K' →ₐ[k] K) hb.2, fun M => ?_⟩
  obtain ⟨m, S, b, hS, ⟨h⟩, ⟨i⟩⟩ := (hK (F.objPreimage M)).isSemisimpleObject
  choose U hU s using fun j => hU (S j) (hS j)
  refine ⟨m, F.obj ∘ S, F.mapBicone b, U, ⟨isBilimitOfPreserves F h⟩,
    ⟨F.mapIso i.symm ≪≫ F.objObjPreimageIso M⟩, hU, fun j => ?_⟩
  obtain ⟨t⟩ := nonempty_corestrict_foldr_iso β hpq (U j)
  exact ⟨F.mapIso (s j).some ≪≫ t⟩

end MainEquivalence

end
