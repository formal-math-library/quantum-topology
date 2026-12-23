/-
The category of quantum `sl₂` at a level in the proofs is the official Verlinde category.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.QuantumNumber
import Canon.Lemmas.Links3.Proofs.QuantumSl2.TiltingRibbon
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelExistence.RankOne.Tilting
import Canon.QuantumSl2.WeylObject

/-!
# The Verlinde category at a level

At level `k` the proofs use the category `Canon.Sl2Level k`: the tilting modules of Lusztig's
quantum `sl₂` at `q = exp (π i / (k + 2))`, with the braiding of the R-matrix for the root
`s = exp (π i / (2 (k + 2)))` of `q`, modulo negligible morphisms.  The official category is
`QuantumSl2.VerlindeCat s`.  The two are equivalent as linear ribbon categories, and the simple
objects of the weights `0, …, k` correspond.

## Main results

* `Published3.Links.VerlindeLevel.exists_ribbonEquivalence`
-/

open CategoryTheory QuantumSl2
open Canon.LusztigSpecialisation (tiltingPivotal)
open Canon.Sl2Level (simpleObj)

namespace Published3.Links.VerlindeLevel

/-- The root of the parameter at level `k`. -/
theorem levelRoot_eq (k : ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (k + 2)))) :
    s = (Canon.CartanDatum.typeA 1).levelRoot (k + 2) := by
  refine Units.ext (hs.trans ?_)
  rw [Canon.CartanDatum.levelRoot, Units.val_mk0, Canon.NaturalModule.weightDenominator_A1]
  congr 1
  push_cast
  ring

/-- **The category at a level** `k` in the proofs is the official Verlinde category at the root
`s = exp (π i / (2 (k + 2)))`: there is an equivalence of linear braided categories that carries the
twist to the twist and the object `V_a` to the simple object of weight `a`, for `a ≤ k`. -/
theorem exists_ribbonEquivalence (k : ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * (k + 2)))) :
    ∃ (G : VerlindeCat s ⥤ Canon.Sl2Level k) (_ : G.Braided),
      (G.IsEquivalence ∧ G.Additive ∧ G.Linear ℂ) ∧
      (∀ X, G.map ((VerlindeCat.twist s).hom.app X) =
        (Canon.RibbonCategory.twist (G.obj X)).hom) ∧
      ∀ a : Fin (k + 1), ∃ h, Nonempty (G.obj (VerlindeCat.weyl s a h) ≅ simpleObj k a) := by
  obtain rfl := levelRoot_eq k hs
  obtain ⟨F, _, ⟨_, _, _⟩, hθ, hneg, hweyl⟩ :=
    MatrixTilting.exists_ribbonEquivalence (Canon.Sl2Level.levelRoot_sq k)
  let P := Canon.Sl2Level.proj k
  let _ : P.Braided :=
    { (Canon.NegligibleQuotient.functorMonoidal : P.Monoidal) with
      braided := Canon.NegligibleQuotient.isRibbonFunctor_functor.map_braiding }
  have : P.Linear ℂ := Canon.NegligibleQuotient.functor_linear ℂ
  have h {X Y : TiltingCat ((Canon.CartanDatum.typeA 1).levelRoot (k + 2) ^ 2)} (f : X ⟶ Y) :
      (F ⋙ P).map f = 0 ↔ f ∈ (tiltingNegligibleIdeal _).hom X Y := by
    have key : ∀ Q : Canon.PivotalCategory (Canon.Sl2Level.Tilting k),
        Q = tiltingPivotal (Canon.Sl2Level.param k) → letI := Q
          (Canon.IsNegligible (F.map f) ↔ f ∈ (tiltingNegligibleIdeal _).hom X Y) := by
      rintro _ rfl
      exact hneg f
    rw [← key _ (Canon.Sl2Level.pivotalCategory_eq k), Functor.comp_map, ← P.map_zero,
      Canon.NegligibleQuotient.map_eq_map_iff, sub_zero]
  refine ⟨TensorIdeal.lift _ (F ⋙ P) fun f => (h f).2,
    TensorIdeal.liftBraided _ (F ⋙ P) fun f => (h f).2,
    ⟨TensorIdeal.lift_isEquivalence _ _ _ (fun f => (h f).1) (fun g => ?_) fun Y => ?_,
      TensorIdeal.lift_additive _ _ _, TensorIdeal.lift_linear _ _ _⟩, fun X => ?_, fun a => ?_⟩
  · obtain ⟨g, rfl⟩ := P.map_surjective g
    obtain ⟨f, rfl⟩ := F.map_surjective g
    exact ⟨f, rfl⟩
  · exact ⟨F.objPreimage Y.as, ⟨P.mapIso (F.objObjPreimageIso Y.as)⟩⟩
  · exact congrArg P.map (hθ X.as)
  · have ha (j : ℕ) (h1 : 1 ≤ j) (hj : j ≤ a) :
        QuantumGroup.qInt ((Canon.CartanDatum.typeA 1).levelRoot (k + 2) ^ 2) (j : ℤ) ≠ 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
      rw [Canon.Sl2Level.levelRoot_sq, ← SharedLemmasB.qNat_eq_qInt]
      exact Canon.Sl2Level.qNat_param_ne_zero m (by omega)
    exact ⟨ha, (hweyl Canon.Sl2Level.qNat_param_ne_zero (Nat.lt_succ_of_lt a.2)
      (isTilting_weyl_of_qInt_ne_zero ha)).map P.mapIso⟩

end Published3.Links.VerlindeLevel
