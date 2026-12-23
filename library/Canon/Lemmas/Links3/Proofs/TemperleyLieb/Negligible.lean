import Canon.Lemmas.SharedLemmasB.Proofs.TemperleyLiebCategory
import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Semisimplification
import Canon.TemperleyLieb.Fusion

/-!
# Negligible morphisms of the Temperley–Lieb category of the proofs

The proofs define negligible morphisms with their own trace on planar matchings, and divide them out
of an idempotent completion in which formal direct sums are allowed as well. Under the isomorphism
`homEquiv` of the two Temperley–Lieb categories the negligible morphisms are the official ones. The
official idempotent completion is the full subcategory of single summands, and there the two
relations agree; on direct sums, the relation of the proofs is the official one in each entry.

## Main results

* `Published3.Links.TemperleyLieb.isNegligible_homEquiv_iff`: the negligible morphisms agree.
* `Published3.Links.TemperleyLieb.karoubiFunctor`: the official idempotent completion inside that of
  the proofs, a fully faithful functor.
* `Published3.Links.TemperleyLieb.karoubiNegligibleRel_map_iff`: on it the relations agree.
* `Published3.Links.TemperleyLieb.karoubiNegligibleRel_iff`: the relation of the proofs on direct
  sums, entry by entry.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents TemperleyLiebB

namespace Published3.Links.TemperleyLieb

universe u

variable {k : Type u} [CommRing k] (δ : k)

/-- **The negligible morphisms agree**: a morphism of the official Temperley–Lieb category is
negligible exactly when its image in the category of the proofs is. -/
theorem isNegligible_homEquiv_iff {m n : ℕ} (f : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    Canon.TL.IsNegligible (homEquiv δ m n f) ↔ TemperleyLiebB.IsNegligible k δ f := by
  refine (homEquiv δ n m).surjective.forall.trans (forall_congr' fun g => ?_)
  rw [← homEquiv_comp, closureTrace_homEquiv]
  rfl

instance : (SharedLemmasB.tlFunctor k δ).Faithful where
  map_injective {m n} := (SharedLemmasB.tlFunctor_map_bijective k δ m n).injective

instance : (SharedLemmasB.tlFunctor k δ).Full where
  map_surjective {m n} := (SharedLemmasB.tlFunctor_map_bijective k δ m n).surjective

/-- The official idempotent completion of the Temperley–Lieb category inside the idempotent
completion of the proofs, which has formal direct sums too: an idempotent is read as a matrix with
one entry. -/
def karoubiFunctor : Karoubi (TLCat k δ) ⥤ Karoubi (Mat_ (Canon.TLCat δ)) :=
  (functorExtension₂ _ _).obj (SharedLemmasB.tlFunctor k δ ⋙ Mat_.embedding _)

instance : (karoubiFunctor δ).Faithful :=
  functorExtension₂_obj_faithful _

instance : (karoubiFunctor δ).Full :=
  functorExtension₂_obj_full _

/-- The entry of the image of a morphism is that morphism, with diagrams read as planar
matchings. -/
theorem karoubiFunctor_map_f {P Q : Karoubi (TLCat k δ)} (f : P ⟶ Q)
    (i : ((karoubiFunctor δ).obj P).X.ι) (j : ((karoubiFunctor δ).obj Q).X.ι) :
    ((karoubiFunctor δ).map f).f i j = homEquiv δ P.X Q.X f.f :=
  rfl

/-- **The relations that divide out the negligible morphisms agree** on the official idempotent
completion. -/
theorem karoubiNegligibleRel_map_iff {P Q : Karoubi (TLCat k δ)} (f g : P ⟶ Q) :
    Canon.TL.karoubiNegligibleRel δ ((karoubiFunctor δ).map f) ((karoubiFunctor δ).map g) ↔
      TemperleyLiebB.karoubiNegligibleRel k δ f g := by
  have h : Canon.TL.IsNegligible (homEquiv δ P.X Q.X f.f - homEquiv δ P.X Q.X g.f) ↔
      TemperleyLiebB.IsNegligible k δ (f.f - g.f) :=
    (iff_of_eq (congrArg Canon.TL.IsNegligible (map_sub (homEquiv δ P.X Q.X) f.f g.f).symm)).trans
      (isNegligible_homEquiv_iff δ _)
  exact ⟨fun H => h.1 (H PUnit.unit PUnit.unit), fun H _ _ => h.2 H⟩

/-- On formal direct sums, the relation of the proofs says that each entry of the difference is
negligible in the official sense. -/
theorem karoubiNegligibleRel_iff {P Q : Karoubi (Mat_ (Canon.TLCat δ))} (f g : P ⟶ Q) :
    Canon.TL.karoubiNegligibleRel δ f g ↔ ∀ i j, TemperleyLiebB.IsNegligible k δ
      ((homEquiv δ (P.X.X i).n (Q.X.X j).n).symm (f.f i j - g.f i j)) := by
  refine forall₂_congr fun i j => ?_
  rw [← isNegligible_homEquiv_iff, LinearEquiv.apply_symm_apply]

end Published3.Links.TemperleyLieb
