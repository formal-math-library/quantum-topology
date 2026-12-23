import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Embeddings of `sVec` in a braided fusion category, tested on simple objects

Let `j : sVec ⥤ Z` be an additive braided functor from super vector spaces to a braided fusion
category over `ℂ`, such that every simple object of `Z` that centralizes the image `j f` of the
fermion is isomorphic to `j 𝟙` or to `j f`.

* `TensorCat.essImage_of_isBilimit`: the essential image of an additive functor from a category
  with finite direct sums is closed under finite direct sums.
* `TensorCat.SVec.centralizer_map_mugerCenter_eq_essImage`: the centralizer of the image of
  `sVec` in `Z` is the essential image of `j`.  An object centralizing `j f` is a direct sum of
  simple objects centralizing `j f`, which are in the image, and `j` is additive.
* `TensorCat.SVec.hasTrivialMugerCenter_of_not_centralize`: if moreover some object of `Z` does
  not centralize `j f`, then `Z` has trivial Müger centre: a transparent simple object is `j 𝟙`
  or `j f`, and `j f` is not transparent.

These are the two clauses of `TensorCat.IsMinimalExtension` that concern centralizers.
-/

universe w v u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section EssImage

variable {B : Type u₁} [Category.{v} B] [Preadditive B] [HasFiniteBiproducts B]
  {L : Type u₂} [Category.{w} L] [Preadditive L] (F : B ⥤ L) [F.Additive]

/-- The essential image of an additive functor from a category with finite direct sums is
closed under finite direct sums: the point of a biproduct bicone on objects of the essential
image is in the essential image. -/
theorem essImage_of_isBilimit {n : ℕ} {S : Fin n → L} {b : Bicone S} (hb : b.IsBilimit)
    (hS : ∀ i, F.essImage (S i)) : F.essImage b.pt := by
  choose s hs using hS
  let φ : ∀ i, S i ≅ F.obj (s i) := fun i => (Classical.choice (hs i)).symm
  let b' : Bicone fun i => F.obj (s i) :=
    ⟨b.pt, fun i => b.π i ≫ (φ i).hom, fun i => (φ i).inv ≫ b.ι i, fun i j => by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij, bicone_ι_π_ne_assoc b hij]⟩
  have hb' : b'.IsBilimit := isBilimitOfTotal _ (by simpa [b'] using IsBilimit.total hb)
  have hB : (F.mapBicone (biproduct.bicone s)).IsBilimit :=
    isBilimitOfPreserves F (biproduct.isBilimit s)
  exact ⟨⨁ s, ⟨hB.isLimit.conePointUniqueUpToIso hb'.isLimit⟩⟩

end EssImage

namespace SVec

variable {Z : Type u₁} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] [IsFusion ℂ Z] (j : SVec.1 ⥤ Z) [j.Braided] [j.Additive]

/-- **The centralizer of an embedding of `sVec`, tested on simple objects.**  Let `j` be an
additive braided functor from super vector spaces to a braided fusion category.  If every
simple object that centralizes the image `j f` of the fermion is isomorphic to `j 𝟙` or to
`j f`, then the objects that centralize the image of `j` are the objects isomorphic to a value
of `j`. -/
theorem centralizer_map_mugerCenter_eq_essImage
    (hC : ∀ N : Z, Simple N → Centralize (j.obj SVec.fermion) N →
      Nonempty (N ≅ j.obj (𝟙_ SVec.1)) ∨ Nonempty (N ≅ j.obj SVec.fermion)) :
    centralizer ((mugerCenter SVec.1).map j) = j.essImage := by
  have hall : ∀ X : SVec.1, mugerCenter SVec.1 X := fun X => by
    rw [SVec.mugerCenter_eq_top]
    trivial
  ext N
  constructor
  · intro hN
    have hNf : Centralize N (j.obj SVec.fermion) := hN _ ⟨SVec.fermion, hall _, ⟨Iso.refl _⟩⟩
    obtain ⟨n, S, bN, hS, ⟨hbN⟩, ⟨eN⟩⟩ := exists_bicone_simple ℂ N
    have hi : ∀ i, j.essImage (S i) := fun i => by
      have hr : Centralize (S i) (j.obj SVec.fermion) :=
        hNf.of_retract ⟨bN.ι i ≫ eN.inv, eN.hom ≫ bN.π i, by simp⟩
      rcases hC (S i) (hS i) hr.symm with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
      · exact ⟨_, ⟨u.symm⟩⟩
      · exact ⟨_, ⟨u.symm⟩⟩
    have := IsLocallyFinite.hasFiniteBiproducts ℂ SVec.1
    exact j.essImage.prop_of_iso eN.symm (essImage_of_isBilimit j hbN hi)
  · rintro ⟨X, ⟨i⟩⟩ W ⟨Y, -, ⟨u⟩⟩
    exact ((Centralize.map j ((mugerCenter_iff SVec.1).1 (hall X) Y)).of_iso_left i).of_iso_right u

omit [j.Additive] in
/-- **Trivial Müger centre for an embedding of `sVec`, tested on simple objects.**  Let `j` be
an additive braided functor from super vector spaces to a braided fusion category.  If every
simple object that centralizes the image `j f` of the fermion is isomorphic to `j 𝟙` or to
`j f`, and some object does not centralize `j f`, then the category has trivial Müger centre. -/
theorem hasTrivialMugerCenter_of_not_centralize
    (hC : ∀ N : Z, Simple N → Centralize (j.obj SVec.fermion) N →
      Nonempty (N ≅ j.obj (𝟙_ SVec.1)) ∨ Nonempty (N ≅ j.obj SVec.fermion))
    (L : Z) (hL : ¬ Centralize (j.obj SVec.fermion) L) : HasTrivialMugerCenter Z := by
  intro N hNT
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple ℂ N
  have hiso : ∀ i, Nonempty (S i ≅ 𝟙_ Z) := fun i => by
    have hall := (mugerCenter_iff Z).1
      (centralizer_of_retract ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩ hNT)
    rcases hC (S i) (hS i) (hall _).symm with ⟨⟨u⟩⟩ | ⟨⟨u⟩⟩
    · exact ⟨u ≪≫ (Functor.Monoidal.εIso j).symm⟩
    · exact absurd ((hall L).of_iso_left u) hL
  let φ : ∀ i, S i ≅ 𝟙_ Z := fun i => Classical.choice (hiso i)
  refine ⟨n, ⟨b.pt, fun i => b.π i ≫ (φ i).hom, fun i => (φ i).inv ≫ b.ι i, ?_⟩, ⟨?_⟩, ⟨e⟩⟩
  · intro i i'
    by_cases hii : i = i'
    · subst hii
      simp
    · simp [hii, bicone_ι_π_ne_assoc b hii]
  · refine isBilimitOfTotal _ ?_
    simpa using IsBilimit.total hb

end SVec

end TensorCat
