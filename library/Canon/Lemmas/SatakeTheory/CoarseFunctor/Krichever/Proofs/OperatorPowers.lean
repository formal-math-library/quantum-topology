import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Powers of the crystals of operators

The crystals of sections of a curve with poles at a point of order at most `n` have exterior
powers on the powers of the curve.  Products of the coefficients at the point are vectors in their
fibres at the constant tuples.

## Main definitions

* `SatakeTheory.CoarseFunctor.exteriorPower`, `SatakeTheory.CoarseFunctor.exteriorPowerVector`: exterior
  powers of one object and the products of vectors.
* `SatakeTheory.CoarseFunctor.operatorPower`: the powers of the crystals of operators.
* `SatakeTheory.CoarseFunctor.operatorVector`: the products of coefficients.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory MonoidalCategory SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral.RankOne AlgebraicGeometry
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section ExteriorPowers

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {T E Z : S} {I : Type*} (q : I → (Z ⟶ E)) (C : 𝒜 E) (l : List I)

/-- The exterior power of an object along a list of maps. -/
abbrev exteriorPower : 𝒜 Z := (exteriorProduct (fun j => F.map (q j)) l).obj fun _ => C

variable {q C l}

/-- Products of vectors at a point with the same entries. -/
def exteriorPowerVector {o : T ⟶ Z} {p : T ⟶ E} (ho : ∀ j, o ≫ q j = p)
    (u : I → (𝟙_ (𝒜 T) ⟶ (F.map p).obj C)) : 𝟙_ (𝒜 T) ⟶ (F.map o).obj (exteriorPower F q C l) :=
  exteriorVector (F.map o) (fun j => u j ≫ (F.comp (ho j)).inv.app C) l

variable {κ : Type*}

/-- Spanning vectors separate maps. -/
theorem IsSpanning.eq_of_comp {D : Type*} [Category* D] [MonoidalCategory D] {A Q : D}
    {c : κ → (𝟙_ D ⟶ A)} (hc : IsSpanning c) {g g' : A ⟶ Q} (h : ∀ i, c i ≫ g = c i ≫ g') :
    g = g' := by
  have e (g : A ⟶ Q) (i) : coordAt (c i) ((ρ_ A).hom ≫ g) = c i ≫ g := by
    simp [coordAt, ← unitors_equal]
  exact (cancel_epi (ρ_ A).hom).1 (hc _ _ _ _ fun i => (e g i).trans ((h i).trans (e g' i).symm))

/-- Products of spanning vectors with the same entries are spanning. -/
theorem isSpanning_exteriorPowerVector [Nonempty κ] {o : T ⟶ Z} {p : T ⟶ E} (ho : ∀ j, o ≫ q j = p)
    {u : κ → (𝟙_ (𝒜 T) ⟶ (F.map p).obj C)} (hu : IsSpanning u) (hl : l.Nodup) :
    IsSpanning fun v : I → κ => exteriorPowerVector F (l := l) ho fun j => u (v j) := by
  refine isSpanning_exteriorVector (F.map o) (u := fun j i => u i ≫ (F.comp (ho j)).inv.app C)
    (fun j Y Q g g' h => ?_) hl
  refine (cancel_epi (((F.comp (ho j)).inv.app C) ▷ Y)).1 (hu _ _ _ _ fun i => ?_)
  exact (coordAt_comp _ _ _).symm.trans ((h i).trans (coordAt_comp _ _ _))

end ExteriorPowers

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- A vector in the fibre of a sheaf at a point, from one of its colour. -/
def pointVector {Z : Prestack k} {z : point k ⟶ Z} {A : StableHomotopy (isStableCategory_qcoh Z)}
    {C : ColoursQCoh hm Z} (i : (toColours hm Z).obj A ≅ C)
    (u : 𝟙_ _ ⟶ (pullbackColourMap hm z).obj C) : unitObject (point k) ⟶ (hoPull z).obj A :=
  (toColours hm (point k)).preimage ((nonempty_toColours_unitObject_iso hm (point k)).some.hom ≫
    u ≫ (pullbackColourMap hm z).map i.inv ≫ (toColoursPull hm z).inv.app A)

/-- Maps from the fibre are determined by their values on spanning vectors. -/
theorem eq_of_pointVector_comp {Z : Prestack k} {z : point k ⟶ Z}
    {A : StableHomotopy (isStableCategory_qcoh Z)} {C : ColoursQCoh hm Z}
    (i : (toColours hm Z).obj A ≅ C) {κ : Type*}
    {u : κ → (𝟙_ _ ⟶ (pullbackColourMap hm z).obj C)} (hu : IsSpanning u)
    {Q : StableHomotopy (isStableCategory_qcoh (point k))} {g g' : (hoPull z).obj A ⟶ Q}
    (h : ∀ j, pointVector hm i (u j) ≫ g = pointVector hm i (u j) ≫ g') : g = g' := by
  let a := (nonempty_toColours_unitObject_iso hm (point k)).some
  let t := (pullbackColourMap hm z).map i.inv ≫ (toColoursPull hm z).inv.app A
  have e (j) (g : (hoPull z).obj A ⟶ Q) : (toColours hm _).map (pointVector hm i (u j) ≫ g) =
      a.hom ≫ u j ≫ t ≫ (toColours hm _).map g := by
    rw [Functor.map_comp, pointVector, Functor.map_preimage]
    simp only [a, t, Category.assoc]
  exact (toColours hm _).map_injective ((cancel_epi t).1 (hu.eq_of_comp fun j =>
    (cancel_epi a.hom).1 ((e j g).symm.trans ((congrArg _ (h j)).trans (e j g')))))

variable {hm} {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ (schemePrestack X).deRham}
  (D : PoleVectors (pullbackColourMap hm x)) (n b : ℕ)

/-- The exterior power of the crystal of the sections with poles of order at most `n`. -/
def operatorPower : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X (Labels.{u} b))) :=
  (toColours hm _).objPreimage (exteriorPower (colourPullbacks hm) (tupleEntry (X := X) (b := b))
    (D.obj n) (List.finRange (b + 1)))

variable {b}

/-- Products of the coefficients; the first ones are those of degree `-n`. -/
def operatorVector {z : point k ⟶ tuplesDeRham X (Labels.{u} b)}
    (hz : ∀ a, z ≫ tupleEntry a = x) (p : Fin (b + 1) → ℕ) :
    unitObject (point k) ⟶ (hoPull z).obj (operatorPower D n b) :=
  pointVector hm ((toColours hm _).objObjPreimageIso _)
    (exteriorPowerVector (colourPullbacks hm) hz fun a => D.coef n (p a - n))

/-- **Maps from the powers** are determined by their coefficients. -/
theorem eq_of_operatorVector_comp {z : point k ⟶ tuplesDeRham X (Labels.{u} b)}
    (hz : ∀ a, z ≫ tupleEntry a = x) (hD : IsSpanning fun j : ℕ => D.coef n (j - n))
    {Q : StableHomotopy (isStableCategory_qcoh (point k))}
    {g g' : (hoPull z).obj (operatorPower D n b) ⟶ Q}
    (h : ∀ p, operatorVector D n hz p ≫ g = operatorVector D n hz p ≫ g') : g = g' :=
  have hu := isSpanning_exteriorPowerVector (colourPullbacks hm) (q := tupleEntry) (C := D.obj n)
    (u := fun j : ℕ => D.coef n (j - n)) hz hD (List.nodup_finRange (b + 1))
  eq_of_pointVector_comp hm ((toColours hm _).objObjPreimageIso _) hu h

end SatakeTheory.CoarseFunctor

end
