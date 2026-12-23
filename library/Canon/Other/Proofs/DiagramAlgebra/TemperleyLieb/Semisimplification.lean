import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.NegligibleQuotient
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Monoidal
import Canon.Other.Proofs.Lemmas.Category.Mat.Monoidal
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple

/-!
# The semisimplification of the Temperley–Lieb category

The idempotent completion of the Temperley–Lieb category has as objects pairs of a number of
points and an idempotent, with juxtaposition as tensor product. Its Karoubian envelope is the
idempotent completion of the category of formal direct sums: an object is an idempotent matrix.
Dividing the envelope by its negligible morphisms gives the semisimplification.
-/

noncomputable section

universe u

namespace Canon

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory

namespace TL

variable {R : Type u} [CommRing R] {δ : R}

/-- The object of the idempotent completion given by an idempotent element of the
Temperley–Lieb algebra on `n` strands, thought of as the image of that idempotent.


-/
def idempotentObj {n : ℕ} (e : TemperleyLieb δ n) (he : IsIdempotentElem e) :
    Karoubi (TLCat δ) :=
  ⟨TLCat.of δ n, e, he⟩

/-- The idempotent completion of the Temperley–Lieb category is monoidal: `(a, e) ⊗ (b, f)` is
`(a + b, e ⊗ f)`, the numbers of points added and the idempotents juxtaposed. -/
instance karoubiMonoidalCategory : MonoidalCategory (Karoubi (TLCat δ)) :=
  karoubiMonoidal (TLCat δ)

variable (δ)

instance : Linear R (Karoubi (TLCat δ)) :=
  karoubiLinear R (TLCat δ)

instance : Linear R (Karoubi (NegligibleQuotient δ)) :=
  karoubiLinear R (NegligibleQuotient δ)

instance : Linear R (Mat_ (TLCat δ)) :=
  Mat_.linear

/-- The category of formal direct sums is monoidal: summands are tensored pairwise. -/
instance matMonoidalCategory : MonoidalCategory (Mat_ (TLCat δ)) :=
  Mat_.monoidal

/-- The Karoubian envelope of the Temperley–Lieb category, the idempotent completion of its
additive completion, is monoidal: formal direct sums are tensored summand by summand and
idempotent matrices by their Kronecker product. -/
instance karoubiMatMonoidalCategory : MonoidalCategory (Karoubi (Mat_ (TLCat δ))) :=
  karoubiMonoidal (Mat_ (TLCat δ))

instance : Linear R (Karoubi (Mat_ (TLCat δ))) :=
  karoubiLinear R (Mat_ (TLCat δ))

/-- Two morphisms of the Karoubian envelope are identified when each entry of their difference is a
negligible morphism, that is when their difference pairs to zero under the trace. -/
def karoubiNegligibleRel : HomRel (Karoubi (Mat_ (TLCat δ))) := fun _ _ f g =>
  ∀ i j, TL.IsNegligible (f.f i j - g.f i j)

instance : Congruence (karoubiNegligibleRel δ) where
  equivalence :=
    { refl := fun f i j => (Congruence.equivalence (r := negligibleRel δ)).refl (f.f i j)
      symm := fun h i j => (Congruence.equivalence (r := negligibleRel δ)).symm (h i j)
      trans := fun h h' i j =>
        (Congruence.equivalence (r := negligibleRel δ)).trans (h i j) (h' i j) }
  comp_left := fun {_ _ _} a {f g} h i k => by
    change TL.IsNegligible ((a.f ≫ f.f) i k - (a.f ≫ g.f) i k)
    rw [Mat_.comp_apply, Mat_.comp_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_induction _ _ (fun _ _ => IsNegligible.add) IsNegligible.zero fun j _ =>
      HomRel.comp_left (r := negligibleRel δ) (a.f i j) (h j k)
  comp_right := fun {_ _ _} {f g} b h i k => by
    change TL.IsNegligible ((f.f ≫ b.f) i k - (g.f ≫ b.f) i k)
    rw [Mat_.comp_apply, Mat_.comp_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_induction _ _ (fun _ _ => IsNegligible.add) IsNegligible.zero fun j _ =>
      HomRel.comp_right (r := negligibleRel δ) (b.f j k) (h i j)

theorem karoubiNegligibleRel_add ⦃P Q : Karoubi (Mat_ (TLCat δ))⦄ (f₁ f₂ g₁ g₂ : P ⟶ Q)
    (hf : karoubiNegligibleRel δ f₁ f₂) (hg : karoubiNegligibleRel δ g₁ g₂) :
    karoubiNegligibleRel δ (f₁ + g₁) (f₂ + g₂) := fun i j =>
  negligibleRel_add δ _ _ _ _ (hf i j) (hg i j)

theorem karoubiNegligibleRel_smul (a : R) ⦃P Q : Karoubi (Mat_ (TLCat δ))⦄ (f₁ f₂ : P ⟶ Q)
    (hf : karoubiNegligibleRel δ f₁ f₂) : karoubiNegligibleRel δ (a • f₁) (a • f₂) := fun i j =>
  negligibleRel_smul δ a _ _ (hf i j)

theorem karoubiNegligibleRel_whiskerLeft (X : Karoubi (Mat_ (TLCat δ)))
    {P Q : Karoubi (Mat_ (TLCat δ))} (f g : P ⟶ Q) (h : karoubiNegligibleRel δ f g) :
    karoubiNegligibleRel δ (X ◁ f) (X ◁ g) := fun i j => by
  show TL.IsNegligible (tensorHom δ (X.p i.1 j.1) (f.f i.2 j.2) -
    tensorHom δ (X.p i.1 j.1) (g.f i.2 j.2))
  rw [← tensorHom_sub]
  exact isTensorIdeal_negligible.tensor_left _ (h i.2 j.2)

theorem karoubiNegligibleRel_whiskerRight {P Q : Karoubi (Mat_ (TLCat δ))} (f g : P ⟶ Q)
    (X : Karoubi (Mat_ (TLCat δ))) (h : karoubiNegligibleRel δ f g) :
    karoubiNegligibleRel δ (f ▷ X) (g ▷ X) := fun i j => by
  show TL.IsNegligible (tensorHom δ (f.f i.1 j.1) (X.p i.2 j.2) -
    tensorHom δ (g.f i.1 j.1) (X.p i.2 j.2))
  rw [← sub_tensorHom]
  exact isTensorIdeal_negligible.tensor_right _ (h i.1 j.1)

/-- The semisimplification of the Temperley–Lieb category: its Karoubian envelope, the idempotent
completion of its additive completion, divided by the ideal of negligible morphisms.


-/
def Semisimplification : Type (max u 1) :=
  CategoryTheory.Quotient (karoubiNegligibleRel δ)

instance : Category (Semisimplification δ) :=
  inferInstanceAs (Category (CategoryTheory.Quotient (karoubiNegligibleRel δ)))

instance : Preadditive (Semisimplification δ) :=
  CategoryTheory.Quotient.preadditive (karoubiNegligibleRel δ) (karoubiNegligibleRel_add δ)

/-- The tensor product of the semisimplification: formal direct sums are tensored summand by
summand, the numbers of points of two summands are added, and idempotents and classes of morphisms
are juxtaposed.


-/
instance Semisimplification.monoidal : MonoidalCategory (Semisimplification δ) :=
  quotientMonoidal (karoubiNegligibleRel δ) (karoubiNegligibleRel_whiskerLeft δ)
    (karoubiNegligibleRel_whiskerRight δ)

/-- The projection of the Karoubian envelope onto the semisimplification.


-/
def semisimplificationFunctor : Karoubi (Mat_ (TLCat δ)) ⥤ Semisimplification δ :=
  CategoryTheory.Quotient.functor (karoubiNegligibleRel δ)

/-- The semisimplification functor is monoidal, with identities as structure maps.

-/
instance semisimplificationFunctorMonoidal : (semisimplificationFunctor δ).Monoidal :=
  quotientFunctorMonoidal (karoubiNegligibleRel δ) (karoubiNegligibleRel_whiskerLeft δ)
    (karoubiNegligibleRel_whiskerRight δ)

instance : (semisimplificationFunctor δ).Additive :=
  CategoryTheory.Quotient.functor_additive (karoubiNegligibleRel δ) (karoubiNegligibleRel_add δ)

instance : (semisimplificationFunctor δ).Full :=
  inferInstanceAs (CategoryTheory.Quotient.functor (karoubiNegligibleRel δ)).Full

instance : Linear R (Semisimplification δ) :=
  letI := CategoryTheory.Quotient.preadditive _ (karoubiNegligibleRel_add δ)
  haveI := CategoryTheory.Quotient.functor_additive _ (karoubiNegligibleRel_add δ)
  CategoryTheory.Quotient.linear R (karoubiNegligibleRel δ) (karoubiNegligibleRel_smul δ)

instance : (semisimplificationFunctor δ).Linear R where
  map_smul _ _ := rfl

end TL

end Canon
