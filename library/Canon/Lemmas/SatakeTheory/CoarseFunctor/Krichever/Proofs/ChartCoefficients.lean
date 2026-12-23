import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ChartSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.SectionCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Comparing crystals by the coefficients of their sections over charts

Let `z` be a point in all members `W j` of an affine cover of a smooth scheme, and let the sections
of crystals over `W j` be the maps from the restriction of one crystal `P`, like the crystal of
differential operators.  A crystal `A` in degree zero is the cohomology of `B` in degree zero if the
coefficients at `z` of the sections of `A` and of `B`, with values in one vector space, determine
the sections and are the same.

## Main results

* `SatakeTheory.CoarseFunctor.exists_iso_of_chartCoefficients`
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack Triangulated InfinityCat

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- Pullback along a composite. -/
def hoPullComp {S T V : Prestack k} {f : S ⟶ T} {g : T ⟶ V} {h : S ⟶ V} (w : f ≫ g = h) :
    hoPull g ⋙ hoPull f ≅ hoPull h :=
  eqToIso (by
    subst w
    exact ((congrArg (StableHomotopy.map _ _) (underlyingPullback_comp f g)).trans
      (StableHomotopy.map_comp _ _)).symm)

variable {Z : Prestack k} {t : TStructure (StableHomotopy (isStableCategory_qcoh Z))} {J : Type*}
  {W U : J → Prestack k} {w : ∀ j, W j ⟶ Z} {d : ∀ j, U j ⟶ W j}

/-- **Crystals with the same coefficients of sections over charts**: one in degree zero is the
truncation of the other. -/
theorem exists_iso_of_chartCoefficients (ht : ReadsDegrees t fun j => chartSections (d j ≫ w j))
    (hw : ∀ j, ∃ (R : _ ⥤ _) (_ : hoPull (w j) ⊣ R), R.Full ∧ R.Faithful)
    {z : point k ⟶ Z} [(hoPull z).IsLeftAdjoint] {x : ∀ j, point k ⟶ W j}
    (hx : ∀ j, x j ≫ w j = z) {P : StableHomotopy (isStableCategory_qcoh Z)}
    (a : ∀ j, unitObject (U j) ⟶ (hoPull (d j)).obj ((hoPull (w j)).obj P))
    (ha : ∀ j K, Function.Bijective fun v : (hoPull (w j)).obj P ⟶ K => a j ≫ (hoPull (d j)).map v)
    {κ : Type*} {c : κ → (unitObject (point k) ⟶ (hoPull z).obj P)}
    (hc : ∀ Q (g g' : (hoPull z).obj P ⟶ Q), (∀ i, c i ≫ g = c i ≫ g') → g = g')
    {ν : Type} [Finite ν] {Q : StableHomotopy (isStableCategory_qcoh (point k))}
    (hQ : ∀ m < (0 : ℤ), ∀ f : unitObject (point k) ⟶ Q⟦m⟧, f = 0)
    {A B : StableHomotopy (isStableCategory_qcoh Z)} (hA : t.IsLE A 0) (hA' : t.IsGE A 0)
    (r : ν → ((hoPull z).obj A ⟶ Q)) (r' : ν → ((hoPull z).obj B ⟶ Q))
    (hr : ∀ j, Function.Injective fun (v : (hoPull (w j)).obj P ⟶ (hoPull (w j)).obj A)
      (p : κ × ν) => c p.1 ≫ fibreMapOn (hoPullComp (hx j)) v ≫ r p.2)
    (hr' : ∀ j, Function.Injective fun (v : (hoPull (w j)).obj P ⟶ (hoPull (w j)).obj B)
      (p : κ × ν) => c p.1 ≫ fibreMapOn (hoPullComp (hx j)) v ≫ r' p.2)
    (h : ∀ j, (Set.range fun (v : (hoPull (w j)).obj P ⟶ (hoPull (w j)).obj A) (p : κ × ν) =>
        c p.1 ≫ fibreMapOn (hoPullComp (hx j)) v ≫ r p.2) =
      Set.range fun (v : (hoPull (w j)).obj P ⟶ (hoPull (w j)).obj B) (p : κ × ν) =>
        c p.1 ≫ fibreMapOn (hoPullComp (hx j)) v ≫ r' p.2) :
    ∃ q : ν → ((hoPull z).obj ((t.truncGE 0).obj ((t.truncLE 0).obj B)) ⟶ Q),
      (∀ i, (hoPull z).map ((t.truncGEπ 0).app _) ≫ q i =
        (hoPull z).map ((t.truncLEι 0).app B) ≫ r' i) ∧
      ∃! f : A ≅ (t.truncGE 0).obj ((t.truncLE 0).obj B),
        ∀ i, (hoPull z).map f.hom ≫ q i = r i := by
  let E (j) : StableHomotopy (isStableCategory_qcoh (W j)) ⥤ AddCommGrpCat :=
    hoPull (d j) ⋙ preadditiveCoyoneda.obj (op (unitObject (U j)))
  have hE : (fun j => chartSections (d j ≫ w j)) = fun j => hoPull (w j) ⋙ E j := funext fun j =>
    congrArg (· ⋙ preadditiveCoyoneda.obj (op (unitObject (U j))))
      ((congrArg (StableHomotopy.map _ _) (underlyingPullback_comp (d j) (w j))).trans
        (StableHomotopy.map_comp _ _))
  rw [hE] at ht
  have hex : ∀ {S T : Prestack k} (f : S ⟶ T),
      ∃ _ : (hoPull f).CommShift ℤ, (hoPull f).IsTriangulated := fun f =>
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field f)
  choose _ _ using @hex
  have : ∀ j, (hoPull (w j) ⋙ E j).IsHomological := fun j =>
    inferInstanceAs ((hoPull (w j) ⋙ hoPull (d j)) ⋙ preadditiveCoyoneda.obj _).IsHomological
  exact exists_iso_of_sectionCoefficients (fun j => hoPullComp (hx j)) ht hw a ha hc hQ hA hA' r r'
    hr hr' h

end SatakeTheory.CoarseFunctor

end
