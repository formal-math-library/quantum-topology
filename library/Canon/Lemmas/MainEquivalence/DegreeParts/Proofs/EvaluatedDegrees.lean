import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.DescendedFunctions
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.EvaluatedTargets
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FamilyFunctions

/-!
# The functions on local systems by degrees

Let `W' ⟶ V × T` be an affine family whose functions near finite subsets of a curve have degrees.
The functions on `W'`-local systems over `V × T`-local systems are the sum of the invariants of the
homologies of these degrees.  The arrow from the functions of degree `m` near tuples of `m` points
to the functions on local systems is the evaluation at the tuples.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main results

* `MainEquivalence.FunctionDegrees.map_comp_pullFunctions`: functions of positive degree.
* `MainEquivalence.FunctionDegrees.map_comp_pullFunctions_zero`: the constants.
* `MainEquivalence.FunctionDegrees.exists_functions_localSystems`: the functions on local systems.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry FurtherNotions
open Limits (terminal)

attribute [local instance] hasFiniteProducts_prestack

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- Maps of the two factors commute. -/
theorem prodMap_comm {A A' B B' : Prestack k} (a : A ⟶ A') (b : B ⟶ B') :
    prod.map (𝟙 A) b ≫ prod.map a (𝟙 B') = prod.map a (𝟙 B) ≫ prod.map (𝟙 A') b := by
  rw [prodMap_comp_prodMap, prodMap_comp_prodMap]
  simp only [Category.id_comp, Category.comp_id]

variable [CharZero k]

/-- The image of a canonical isomorphism of structure sheaves in a square. -/
theorem pullFunctions_eqToHom {Y' Y Y₀' Y₀ : Prestack k} {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'}
    {f₀ : Y₀' ⟶ Y₀} {t : Y₀ ⟶ Y} (sq : t' ≫ f = f₀ ≫ t) {c : qcohHo.obj (op Y)}
    (h : (sheafPullback f).obj c = Tori.unitSheaf Y')
    (h' : (sheafPullback f₀).obj ((sheafPullback t).obj c) = Tori.unitSheaf Y₀') :
    pullFunctions sq (eqToHom h) = eqToHom h' := by
  simp [pullFunctions, eqToHom_map]

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [GeometricallyConnected X.hom] {W' V T : Prestack k} {f : W' ⟶ prod V T} {c : (SheafClasses T)ˣ}
  {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) {N : qcohHo.obj (op (localSystems X (prod V T)))}
  {α : (sheafPullback (localSystemsMap X f)).obj N ⟶ Tori.unitSheaf (localSystems X W')}
  {θ : (sheafPullback (ranEvaluation X (prod V T))).obj b ⟶
    (sheafPullback (prod.fst _ (ranSpace X))).obj N}
  (hθ : (sheafPullback (prod.map (localSystemsMap X f) (𝟙 (ranSpace X)))).map θ ≫
    pullFunctions (prod.map_fst _ _).symm α = pullFunctions (ranEvaluation_ranSpreadMap X f) β)

include hθ in
/-- **The functions of a degree on local systems** are those near tuples of points, evaluated. -/
theorem FunctionDegrees.map_comp_pullFunctions (m : ℕ) {t : (d.atTuples (m + 1)).obj ⟶
      (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin (m + 1)))))).obj N}
    (ht : d.toFunctions (m + 1) ≫
      pullArrow (prod.map (𝟙 _) (markedRan.subset X _)) (prodMap_fst _ _) θ =
        pullArrow (prod.map (𝟙 _) (markedRan.tuple X _)) (prodMap_fst _ _) t) :
    (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).map t ≫
      pullFunctions (prod.map_fst _ _).symm α =
        pullFunctions (restrictToTuple_spreadMap X f _) (d.function m) :=
  map_comp_pullFunctions_of_pullArrow_eq _ _ (d.map_arrow m)
    (familyEvaluation_restrictToMarks X _ _) (familyEvaluation_restrictToMarks X _ _)
    (familyEvaluation_marked_toRan X _) (familyEvaluation_marked_toRan X _)
    (familyEvaluation_spreadOverMap X f _) (prodMap_comm _ _) (restrictToTuple_spreadMap X f _)
    (prodMap_comm _ _) (ranEvaluation_ranSpreadMap X f) (prodMap_fst _ _) (prodMap_fst _ _)
    (prodMap_fst _ _) (prodMap_fst _ _) _ _ (full_and_faithful_prodMap_tuple _ _).2 hθ ht

include hθ in
/-- **The constants on local systems** are those near tuples of points. -/
theorem FunctionDegrees.map_comp_pullFunctions_zero {t : (d.atTuples 0).obj ⟶
      (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin 0))))).obj N}
    (ht : d.toFunctions 0 ≫
      pullArrow (prod.map (𝟙 _) (markedRan.subset X _)) (prodMap_fst _ _) θ =
        pullArrow (prod.map (𝟙 _) (markedRan.tuple X _)) (prodMap_fst _ _) t)
    (h : (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).obj (d.atTuples 0).obj =
      Tori.unitSheaf _) :
    (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).map t ≫
      pullFunctions (prod.map_fst _ _).symm α = eqToHom h := by
  refine Eq.trans ?_ (pullFunctions_eqToHom (terminal.hom_ext (terminal.from _ ≫ 𝟙 _) _)
    (sheafPullback_unitSheaf _) h)
  exact map_comp_pullFunctions_of_pullArrow_eq _ _ d.map_unit (terminal.hom_ext _ _)
    (terminal.hom_ext _ _)
    (familyEvaluation_marked_toRan X _) (familyEvaluation_marked_toRan X _)
    (familyEvaluation_spreadOverMap X f _) (prodMap_comm _ _) (terminal.hom_ext _ _)
    (prodMap_comm _ _) (ranEvaluation_ranSpreadMap X f) (prodMap_fst _ _) (prodMap_fst _ _)
    (prodMap_fst _ _) (prodMap_fst _ _) _ _ (full_and_faithful_prodMap_tuple _ _).2 hθ ht

variable [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]

/-- **The functions on local systems with values in an affine family** by degrees. -/
theorem FunctionDegrees.exists_functions_localSystems (d : FunctionDegrees c β)
    (hW' : IsDerivedStack W'.obj) (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T)
    (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
    (hc : HasWeights T fun n : ℤ => ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β)
    (hV : IsDerivedStack V.obj)
    (h₁ : ∀ n : ℤ, n < 0 → ∀ N : qcohHo.obj (op V), Subsingleton ((sheafPullback f).obj
      ((sheafPullback (prod.fst V T) ⋙ tensorClass (pullbackClass (prod.snd V T)
        ((c ^ n : (SheafClasses T)ˣ) : SheafClasses T))).obj N) ⟶ Tori.unitSheaf W'))
    {N : qcohHo.obj (op (localSystems X (prod V T)))}
    {α : (sheafPullback (localSystemsMap X f)).obj N ⟶ Tori.unitSheaf (localSystems X W')}
    (hα : ∀ M, Function.Bijective fun x : M ⟶ N =>
      (sheafPullback (localSystemsMap X f)).map x ≫ α) :
    ∃ t : ∀ i, (d.atTuples i).obj ⟶
        (sheafPullback (prod.fst _ (tuplesDeRham X (ULift.{u} (Fin i))))).obj N,
      IsUniversalInvariant (fun i => (d.atTuples i).onArrows) t ∧
      (∀ h, (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).map (t 0) ≫
        pullFunctions (prod.map_fst _ _).symm α = eqToHom h) ∧
      ∀ m, (sheafPullback (prod.map (localSystemsMap X f) (𝟙 _))).map (t (m + 1)) ≫
        pullFunctions (prod.map_fst _ _).symm α =
          pullFunctions (restrictToTuple_spreadMap X f _) (d.function m) := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_isUniversalArrowTo_ranEvaluation X hf ha hβ hα
  obtain ⟨t, ht, ht'⟩ := d.exists_isUniversalInvariant hW' hT hT' hf ha hc hβ hV h₁ hθ
  exact ⟨t, ht, d.map_comp_pullFunctions_zero hθ' (ht' 0),
    fun m => d.map_comp_pullFunctions hθ' m (ht' (m + 1))⟩

end MainEquivalence
