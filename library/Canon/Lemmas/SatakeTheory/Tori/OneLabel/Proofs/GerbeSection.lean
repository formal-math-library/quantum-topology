import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.DescentSlice
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ClopenSection

/-!
# Universal arrows on a gerbe at a point with clopen lifts

Let `W'` have the D-modules of a gerbe of square roots over `W`, and let `T` be a morphism out of
`W`.  An arrow universal to pullback from the target along `W' ⟶ W`, out of a D-module fixed by the
sign of the gerbe, comes from one on `W`.  So at a point whose image has clopen lifts it is a split
monomorphism.

## Main results

* `SatakeTheory.Tori.isSplitMono_map_of_gerbe`
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack LanglandsStatement
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo)

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {W' W V : ClassicalPrestack k}

/-- The morphisms out of a point give morphisms out of its image. -/
def elementsImage (Φ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) (a : W'.obj) :
    (sliceBase a).toBasedCategory ⥤ᵇ (sliceBase (Φ.obj a)).toBasedCategory :=
  (sliceSection Φ a).comp (sliceMap Φ (Φ.obj a))

/-- The value of a pulled back D-module at a point is pulled back from its value at the image. -/
theorem sheafPullback_elementsProj_comp (Φ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory) (a : W'.obj) :
    sheafPullback (deRhamMap Φ) ⋙
        sheafPullback (deRhamMap (elementsProj W' (coyoneda.obj (op a)))) =
      sheafPullback (deRhamMap (elementsProj W (coyoneda.obj (op (Φ.obj a))))) ⋙
        sheafPullback (deRhamMap (elementsImage Φ a)) := by
  rw [← sheafPullback_comp, ← sheafPullback_comp]
  exact congrArg sheafPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl))

variable {L : StackLine W} {Ψ : W'.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  (hΨ : IsEquivalence (dmodPullback Ψ))
  (hW : ∀ x : W.obj, IsReduced (W.p.obj x) → ∃ w : W.obj, Nonempty (w ⟶ x) ∧
    Algebra.FiniteType k (W.p.obj w) ∧ IsReduced (W.p.obj w))
  [Quasicategory (Prestack.QCoh W'.deRham : SSet.{u + 1})]
  {z : W'.baseCenter} (hz : ∀ P, Ψ.map (z.1.app P) = (gerbeCentre L).1.app (Ψ.obj P))
  {Φ : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
  (hΦ : deRhamMap Ψ ≫ deRhamMap (squareRootGerbeProj L) = deRhamMap Φ)
  {T : W.toBasedCategory ⥤ᵇ V.toBasedCategory}
  (hT : Prestack.IsUniversallyLeftAdjointable (deRhamMap T)) {π : W'.deRham ⟶ V.deRham}
  (hπ : π = deRhamMap Φ ≫ deRhamMap T)
  {M : qcohHo.obj (op (deRham W'))} (hM : (W'.hoCentre z).app M = 𝟙 M)
  {N : qcohHo.obj (op (deRham V))} {η : M ⟶ (sheafPullback π).obj N}
  (hη : (sheafPullback π).IsUniversalArrowTo η)
  {a : W'.obj} (hc : HasClopenLifts T (Φ.obj a))
  (hf : ∀ b, IsReduced (W.p.obj b) → Nontrivial (W.p.obj b) →
    Function.Injective (T.map : (Φ.obj a ⟶ b) → _))

omit [CharZero k] in
/-- Split monomorphisms pass along equal composites. -/
theorem isSplitMono_map_map {A B B' C : Type*} [Category* A] [Category* B] [Category* B']
    [Category* C] {F : A ⥤ B} {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C} (h : F ⋙ G = F' ⋙ G')
    {x y : A} (f : x ⟶ y) (hf : IsSplitMono (F'.map f)) : IsSplitMono (G.map (F.map f)) := by
  have : IsSplitMono ((F ⋙ G).map f) := by
    rw [h]
    exact inferInstanceAs (IsSplitMono (G'.map (F'.map f)))
  exact this

omit [CharZero k] in
/-- Split monomorphisms stay such between isomorphisms. -/
theorem isSplitMono_map_conj {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) {x x' y y' : A}
    (i : x ⟶ x') [IsIso i] (f : x' ⟶ y') (j : y' ⟶ y) [IsIso j] (hf : IsSplitMono (G.map f)) :
    IsSplitMono (G.map (i ≫ f ≫ j)) := by
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

include hΨ hW hz hΦ hT hπ hM hη hc hf in
/-- **A universal arrow on a gerbe at a point with clopen lifts is a split monomorphism.** -/
theorem isSplitMono_map_of_gerbe :
    IsSplitMono ((sheafPullback (deRhamMap (elementsProj W' (coyoneda.obj (op a))))).map η) := by
  have : (sheafPullback (deRhamMap Ψ)).IsEquivalence := isEquivalence_hoFunctor_map hΨ
  obtain ⟨M₀, j, η₀, hη₀, rfl⟩ := LanglandsTheory.exists_descended_of_gerbeEquivalence Ψ hW z hz hΦ hπ
    hM hη
  exact isSplitMono_map_conj _ j.hom _ _ (isSplitMono_map_map
    (sheafPullback_elementsProj_comp Φ a) η₀ (isSplitMono_map_of_hasClopenLifts hT hη₀ hc hf))

end SatakeTheory.Tori

end
