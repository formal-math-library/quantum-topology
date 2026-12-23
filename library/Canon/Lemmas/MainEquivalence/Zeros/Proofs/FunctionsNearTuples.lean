import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CoverInvariants
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorDegrees

/-!
# The functions of a degree near tuples of points

Let the functions of an affine family over `V × T` near finite subsets of a curve have degrees.  At
a point of `T`, the functions of degree `m + 1` are a symmetric sheaf near tuples of `m + 1` points,
over `V`.  Its values at the `V`-local systems are the functions of this degree there.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions and results

* `MainEquivalence.FunctionDegrees.nearPoint`: this symmetric sheaf.
* `MainEquivalence.FunctionDegrees.atPoint_eq`: its values.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y Y' Z Z' : Prestack k} {H : Type*} [Group H]
  {t : H → (Y ⟶ Y)}
  {hP : ∀ σ τ, sheafPullback (t τ) ⋙ sheafPullback (t σ) = sheafPullback (t (σ * τ))}
  (c : ActedObject (fun σ => sheafPullback (t σ)) hP)

/-- Inverse images along composites. -/
theorem ActedSheaf.pullback_ofSheaf {s : H → (Z ⟶ Z)} {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)}
    {p : Z ⟶ Y} (hp : ∀ σ, s σ ≫ p = p ≫ t σ) {s' : H → (Z' ⟶ Z')}
    (hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)) {v : Z' ⟶ Z} (hv : ∀ σ, s' σ ≫ v = v ≫ s σ)
    {p' : Z' ⟶ Y} (hp' : ∀ σ, s' σ ≫ p' = p' ≫ t σ) (h : v ≫ p = p') :
    (ofSheaf hs hp c).pullback hs' v hv = ofSheaf hs' hp' c :=
  ActedObject.map_map c _ _ _ (congrArg (toSheafColours Y ⋙ ·) (colourPullback_of_comp h))

/-- Inverse images of inverse images. -/
theorem ActedSheaf.ofSheaf_map {t' : H → (Y' ⟶ Y')}
    {hP' : ∀ σ τ, sheafPullback (t' τ) ⋙ sheafPullback (t' σ) = sheafPullback (t' (σ * τ))}
    {r : Y' ⟶ Y} (hr : ∀ σ, sheafPullback (t σ) ⋙ sheafPullback r =
      sheafPullback r ⋙ sheafPullback (t' σ)) {s : H → (Z ⟶ Z)}
    {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {p : Z ⟶ Y'} (hp : ∀ σ, s σ ≫ p = p ≫ t' σ) {p' : Z ⟶ Y}
    (hp' : ∀ σ, s σ ≫ p' = p' ≫ t σ) (h : p ≫ r = p') :
    ofSheaf hs hp (c.map (sheafPullback r) (hQ := hP') hr) = ofSheaf hs hp' c :=
  ActedObject.map_map c _ _ _ ((congrArg (· ⋙ colourPullback p)
    (sheafPullback_comp_toSheafColours r)).trans
      (congrArg (toSheafColours Y ⋙ ·) (colourPullback_of_comp h)))

/-- Inverse images in squares. -/
theorem ActedSheaf.ofSheaf_map_square {t' : H → (Y' ⟶ Y')}
    {hP' : ∀ σ τ, sheafPullback (t' τ) ⋙ sheafPullback (t' σ) = sheafPullback (t' (σ * τ))}
    {r : Y' ⟶ Y} (hr : ∀ σ, sheafPullback (t σ) ⋙ sheafPullback r =
      sheafPullback r ⋙ sheafPullback (t' σ)) {s : H → (Z ⟶ Z)}
    {hs : ∀ σ τ, s σ ≫ s τ = s (σ * τ)} {p : Z ⟶ Y} (hp : ∀ σ, s σ ≫ p = p ≫ t σ)
    {s' : H → (Z' ⟶ Z')} (hs' : ∀ σ τ, s' σ ≫ s' τ = s' (σ * τ)) {v : Z' ⟶ Z}
    (hv : ∀ σ, s' σ ≫ v = v ≫ s σ) {q : Z' ⟶ Y'} (hq : ∀ σ, s' σ ≫ q = q ≫ t' σ)
    (h : q ≫ r = v ≫ p) : ofSheaf hs' hq (c.map (sheafPullback r) (hQ := hP') hr) =
      (ofSheaf hs hp c).pullback hs' v hv := by
  have hp' (σ) : s' σ ≫ v ≫ p = (v ≫ p) ≫ t σ := by
    rw [← Category.assoc, hv, Category.assoc, hp, Category.assoc]
  exact (ofSheaf_map c hr hq hp' h).trans (pullback_ofSheaf c hp hs' hv hp' rfl).symm

end SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {W' V T : Prestack k} {f : W' ⟶ prod V T}
  {c : (SheafClasses T)ˣ} {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')}
  (d : FunctionDegrees c β) (π : point k ⟶ T) (m : ℕ)

/-- **The functions of a degree near tuples of points**, over `V`, at a point of `T`. -/
def FunctionDegrees.nearPoint :
    ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin (m + 1))) => spreadDiagonal X V σ)
      (spreadDiagonal_mul X V) :=
  ActedSheaf.ofSheaf (spreadDiagonal_mul X V)
    (p := spreadMap X (prod.lift (𝟙 V) (toPoint V ≫ π)) _)
    (fun σ => spreadDiagonal_spreadMap X _ σ) (d.sheaf m)

/-- **Their values** at local systems. -/
theorem FunctionDegrees.atPoint_eq : d.atPoint π (m + 1) = (d.nearPoint π m).pullback
    (fun σ τ => prodMap_of_comp (localSystems X V) (tuplesDiagonal_comp X τ σ).symm)
      (restrictToTuple X V _) (map_tuplesDiagonal_restrictToTuple X V ·) :=
  ActedSheaf.ofSheaf_map_square (d.sheaf m)
    (fun σ => sheafPullback_square (map_tuplesDiagonal_restrictToTuple X (prod V T) σ).symm) _ _ _
      (fun σ => prodMap_square _ (tuplesDiagonal X σ)) (restrictToTuple_spreadMap X _ _).symm

end MainEquivalence

end
