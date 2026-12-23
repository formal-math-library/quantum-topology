/-
Weak monoids in bicategories by their Segal maps.
-/
import Canon.Lemmas.Bicategory.InverseBiequivalence
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.StatementNotions.Tricategory.GrayNerve
import Canon.StatementNotions.MonoidalPseudofunctor

/-!
# The Segal maps of a weak monoid

* `StatementNotions.Trifunctor.isProduct_iff_isEquivalence`: pseudofunctors to several bicategories
  are together an equivalence with the product if and only if the pseudofunctor to the product is
  one.
* `StatementNotions.WeakMonoid.exists_toFunctor_eq_iff`: a simplicial diagram of bicategories is a
  weak monoid if and only if its Segal maps are equivalences.
-/

universe w v u

open CategoryTheory Bicategory Opposite Simplicial

namespace StatementNotions

attribute [local instance] GrayNerve.piBicategory

/-- Pseudofunctors to several bicategories are together an equivalence with the product if and only
if the pseudofunctor to the product is an equivalence of bicategories. -/
theorem Trifunctor.isProduct_iff_isEquivalence {ι : Type} {A : Bicat.{w, v, u}}
    {B : ι → Bicat.{w, v, u}} (F : ∀ i, A ⥤ᵖ B i) :
    Trifunctor.IsProduct F ↔ (GrayNerve.lift F).IsEquivalence := by
  refine ⟨fun h => Pseudofunctor.isEquivalence_of_essSurj_of_mapFunctor _ (fun b => ?_) h.1,
    fun h => ⟨h.isBiequivalence.2, fun b => ?_⟩⟩
  · obtain ⟨a, ha⟩ := h.2 b
    choose f g hu hc using ha
    exact ⟨a, f, g, ⟨Pi.isoMk fun i => (hu i).some⟩, ⟨Pi.isoMk fun i => (hc i).some⟩⟩
  · obtain ⟨a, ⟨e⟩⟩ := h.isBiequivalence.1 b
    exact ⟨a, fun i => ⟨e.hom i, e.inv i, ⟨Pi.isoApp e.unit i⟩, ⟨Pi.isoApp e.counit i⟩⟩⟩

/-- **Weak monoids in bicategories.** A simplicial diagram `X` of bicategories is a weak monoid if
and only if the Segal maps from `X m` to the `m`-fold power of `X 1` are equivalences of
bicategories. -/
theorem WeakMonoid.exists_toFunctor_eq_iff (X : SimplexCategoryᵒᵖ ⥤ Bicat.{w, v, u}) :
    (∃ P : WeakMonoid.{w, v, u}, P.toFunctor = X) ↔ ∀ m : ℕ, (GrayNerve.lift fun i : Fin m =>
      (X.map (SimplexCategory.mkOfSucc i).op : X.obj (op ⦋m⦌) ⥤ᵖ X.obj (op ⦋1⦌))).IsEquivalence :=
  ⟨fun ⟨P, h⟩ m => h ▸ (Trifunctor.isProduct_iff_isEquivalence _).1 (P.isProduct m),
    fun h => ⟨⟨X, fun m => (Trifunctor.isProduct_iff_isEquivalence _).2 (h m)⟩, rfl⟩⟩

end StatementNotions
