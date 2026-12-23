/-
The Verlinde category of `SL_n` is the category of the quantum group of type A.
-/
import Canon.Lemmas.TensorCat.QuotientEquivalence
import Canon.Lemmas.TensorCat.SubcategoryLift
import Canon.Lemmas.Tilting.QuantumGroupFusion
import Canon.Lemmas.VerlindeSL.Braiding
import Canon.Lemmas.VerlindeSL.TiltingModules.Comparison
import Canon.Lemmas.VerlindeSL.TiltingModules.Pivot

/-!
# The Verlinde category and the category of the quantum group of type A

The Verlinde category `VerlindeSL.Ver q (n + 1)` is the quotient of the category of the tilting
comodules of `O_q(SL_(n+1))` by the negligible morphisms.  The category
`Tilting.quantumGroupCategory (CartanDatum.typeA n) q` is the quotient of the category of the
tilting modules of the restricted quantum group of type `A_n` by the negligible morphisms.

* `VerlindeSL.toRep_K_twoRho`: the element `K_{2ρ}` acts on comodules as the pivot.
* `VerlindeSL.isTensorEquivalent_quantumGroupCategory`: the two categories are equivalent as linear
  monoidal categories when the order of `q ^ 2` is infinite or larger than `n`.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The element `K_{2ρ}` acts on a comodule as the pivot. -/
theorem toRep_K_twoRho (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    ((toRep q n).obj X).ρ (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q
      (CartanDatum.typeA n).twoRho) = pivotMap X :=
  congrArg (FDComod.act · X) (LinearMap.ext (toFunctional_K_twoRho q) :
    TypeAVector.pairing q _ = (pivot q (n + 1)).toLinearMap)

/-- **The Verlinde category of `SL_(n+1)` is the category of the quantum group of type `A_n`**, as a
linear monoidal category, when the order of `q ^ 2` is infinite or larger than `n`. -/
theorem isTensorEquivalent_quantumGroupCategory
    (hq : orderOf (q ^ 2) = 0 ∨ n < orderOf (q ^ 2)) :
    TensorCat.IsTensorEquivalent ℂ (Ver q (n + 1)).1
      (quantumGroupCategory (CartanDatum.typeA n) q).1 := by
  have hC : (CartanDatum.typeA n).IsFiniteType := CartanDatum.isFiniteType_typeA n
  have hT := quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType (CartanDatum.typeA n) q hC
  let G : (tilting q (n + 1)).FullSubcategory ⥤
      (quantumGroupCategory.tilting (CartanDatum.typeA n) q).FullSubcategory :=
    ObjectProperty.lift _ ((tilting q (n + 1)).ι ⋙ toRep q n) fun X =>
      hT.ge _ ((tilting_iff_isTilting X.obj).1 X.property)
  have : G.Additive := ⟨rfl⟩
  have : G.Linear ℂ := ⟨fun _ _ => rfl⟩
  have : G.Full := inferInstanceAs (ObjectProperty.lift _ _ _).Full
  have : G.EssSurj := ⟨fun M => by
    obtain ⟨X, hX, ⟨e⟩⟩ := exists_tilting_iso hq (hT.le _ M.property)
    exact ⟨⟨X, hX⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩
  let : G.Monoidal := TensorCat.SubcategoryLift.monoidal _ _ _
  refine TensorIdeal.isTensorEquivalent_quotient (negligibleIdeal q (n + 1))
    (quantumGroupCategory.negligible (CartanDatum.typeA n) q) G fun f => ?_
  rw [quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero _ _ hC,
    mem_negligibleIdeal_iff_forall_comp, G.map_surjective.forall]
  refine forall_congr' fun g => ?_
  rw [← G.map_comp]
  exact Eq.congr (congrArg (fun K => LinearMap.trace ℂ _ (K ∘ₗ _)) (toRep_K_twoRho _)) rfl

end VerlindeSL
