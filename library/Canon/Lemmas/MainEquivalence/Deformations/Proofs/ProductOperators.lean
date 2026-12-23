import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Canon.Lemmas.SatakeTheory.Tori.Characters.Entries
import Canon.Lemmas.SatakeTheory.Tori.Localisation.MarkedRan

/-!
# Operators on integrals of products

Local systems with a tuple of points carry two kinds of sheaves: crystals on the tuples, and the
values of representations at the labels.  Their tensor products are the *products*.  A map with
coefficients on the values at one point gives such a map on each product, by the Leibniz rule, and
so on the integral of the product over all tuples.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ColourProduct`: formal products, with their sheaves
  `SatakeTheory.MainEquivalence.ColourProduct.colour`.
* `SatakeTheory.MainEquivalence.ColourProduct.operator`: the Leibniz rule.
* `SatakeTheory.MainEquivalence.IsProductColour`: integrals of products.
* `SatakeTheory.MainEquivalence.IsProductOperator`: the maps with coefficients on them.
* `SatakeTheory.MainEquivalence.IsProductColour.exists_isProductOperator`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  AlgebraicGeometry SatakeTheory.Tori DerivedGeometry.Prestack Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Type*}
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {ι : Type u}

variable (A X ι) in
/-- **Formal products** of crystals on tuples of points and of representations at the labels. -/
inductive ColourProduct
  /-- A crystal on tuples of points. -/
  | crystal (P : sheafColours (tuplesDeRham X ι))
  /-- A representation at a label. -/
  | value (i : ι) (U : A)
  /-- The tensor product. -/
  | tensor (M N : ColourProduct)

attribute [local instance] additiveColours

namespace ColourProduct

variable [Category* A] (V : A ⥤ sheafColours W)

variable (X) in
/-- The sheaves of representations on local systems with one point: their values there. -/
abbrev pointValues : A ⥤ sheafColours (localSystemsWithTuples X W PUnit) :=
  V ⋙ colourPullback (restrictToTuple X W PUnit ≫ entryValue X W PUnit.unit)

/-- The sheaf of a product on local systems with tuples of points. -/
def colour : ColourProduct A X ι → sheafColours (localSystemsWithTuples X W ι)
  | crystal P => (colourPullback (withTuplesTuple X W ι)).obj P
  | value i U => (colourPullback (tupleChange X W fun _ => i)).obj ((pointValues X V).obj U)
  | tensor M N => colour M ⊗ colour N

variable {V} {T : sheafColours (localSystems X W)}
  (θ : ∀ U : A, (pointValues X V).obj U ⟶ (pointValues X V).obj U ⊗
    (colourPullback (forgetTuple X W PUnit)).obj T)

/-- **The Leibniz rule**: the map with coefficients on a product that comes from such maps on the
values at one point, and from zero on crystals. -/
def operator : ∀ M : ColourProduct A X ι, M.colour V ⟶
    M.colour V ⊗ (colourPullback (forgetTuple X W ι)).obj T
  | crystal _ => 0
  | value i U => withCoefficients (colourPullback (tupleChange X W fun _ => i)) (θ U)
      (eqToHom (colourPullback_obj_comp (tupleChange_forgetTuple X W _) T))
  | tensor M N => leibniz (𝟙 _) (operator M) (𝟙 _) (operator N)

/-- The operator on the integral of a product over all tuples of points. -/
theorem existsUnique_operator (M : ColourProduct A X ι) {N : sheafColours (localSystems X W)}
    {η : M.colour V ⟶ (colourPullback (forgetTuple X W ι)).obj N}
    (hη : Functor.IsUniversalArrowTo _ η) : ∃! f : N ⟶ N ⊗ T,
      η ≫ withCoefficients (colourPullback (forgetTuple X W ι)) f (𝟙 _) = M.operator θ ≫ η ▷ _ := by
  obtain ⟨f, hf, h⟩ := (hη (N ⊗ T)).existsUnique (M.operator θ ≫ η ▷ _ ≫ μ _ N T)
  have key (g : N ⟶ N ⊗ T) : η ≫ withCoefficients (colourPullback (forgetTuple X W ι)) g (𝟙 _) =
      M.operator θ ≫ η ▷ _ ↔ η ≫ (colourPullback (forgetTuple X W ι)).map g =
        M.operator θ ≫ η ▷ _ ≫ μ _ N T := by
    rw [← cancel_mono (μ (colourPullback (forgetTuple X W ι)) N T)]
    simp [withCoefficients]
  exact ⟨f, (key f).2 hf, fun g hg => h g ((key g).1 hg)⟩

end ColourProduct

/-- Sheaves, as objects of the monoidal category. -/
abbrev toColours (Y : Prestack k) : StableHomotopy (isStableCategory_qcoh Y) ⥤ sheafColours Y :=
  toSheafColours Y

variable [Category* A] (V : A ⥤ sheafColours W)

/-- **Integrals of products** over all tuples of points. -/
def IsProductColour (N : StableHomotopy (isStableCategory_qcoh (localSystems X W))) : Prop :=
  ∃ (m : ℕ) (M : ColourProduct A X (Labels.{u} m))
    (η : M.colour V ⟶ (colourPullback (forgetTuple X W _)).obj ((toColours _).obj N)),
    Functor.IsUniversalArrowTo _ η

variable {V} {T : sheafColours (localSystems X W)}
  (θ : ∀ U : A, (ColourProduct.pointValues X V).obj U ⟶ (ColourProduct.pointValues X V).obj U ⊗
    (colourPullback (forgetTuple X W PUnit)).obj T)
  {N N' : StableHomotopy (isStableCategory_qcoh (localSystems X W))}

/-- **The maps with coefficients on integrals of products** that the Leibniz rule gives. -/
def IsProductOperator (f : N ⟶ N') : Prop :=
  ∃ (m : ℕ) (M : ColourProduct A X (Labels.{u} m))
    (η : M.colour V ⟶ (colourPullback (forgetTuple X W _)).obj ((toColours _).obj N))
    (j : (toColours _).obj N' ≅ (toColours _).obj N ⊗ T), Functor.IsUniversalArrowTo _ η ∧
      η ≫ withCoefficients (colourPullback (forgetTuple X W _)) ((toColours _).map f ≫ j.hom)
        (𝟙 _) = M.operator θ ≫ η ▷ _

/-- Each integral of a product has such a map. -/
theorem IsProductColour.exists_isProductOperator (h : IsProductColour V N) :
    ∃ (N' : _) (f : N ⟶ N'), IsProductOperator θ f := by
  have : (toColours (localSystems X W)).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor _)
  obtain ⟨m, M, η, hη⟩ := h
  obtain ⟨f, hf, -⟩ := M.existsUnique_operator θ hη
  let j := (toColours _).objObjPreimageIso ((toColours _).obj N ⊗ T)
  refine ⟨_, (toColours _).preimage (f ≫ j.inv), m, M, η, j, hη, ?_⟩
  rw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id, Category.comp_id, hf]

end SatakeTheory.MainEquivalence
