import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Localisation.ReadTuples

/-!
# Symmetric sheaves on tuples of points

A symmetric sheaf is a sheaf on tuples of points of a curve, times a prestack, on which the
permutations of the labels act: on tuples with `n` entries it is a sheaf on the divisors of degree
`n`.  So is its pullback to the finite subsets of the curve with `n` marks.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main definitions

* `SatakeTheory.MainEquivalence.pullArrow`: the pullback of an arrow to a pullback.
* `SatakeTheory.MainEquivalence.relabelMarks`: the choice of marks among given ones.
* `SatakeTheory.MainEquivalence.SymmetricSheaf`: symmetric sheaves; `SymmetricSheaf.marked`: their
  pullbacks to finite subsets with marks.
* `SymmetricSheaf.onArrows`, `SymmetricSheaf.onMarkedArrows`: the action on arrows to sheaves from
  the base, and to sheaves from the Ran space.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp qcohHo algebraPoints prod.map
  prod.fst)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

section Marks

variable (X : Over (Spec (CommRingCat.of k))) {ι κ μ : Type u}

/-- The choice of marks of a finite subset among given ones. -/
def relabelMarks (f : ι → κ) : markedRan X κ ⟶ markedRan X ι :=
  (functorDeRham k).map
    { app _ := ↾fun p => ⟨(p.1.1, p.1.2 ∘ f), (Set.range_comp_subset_range f p.1.2).trans p.2⟩ }

/-- Choices of marks compose. -/
theorem relabelMarks_comp (f : ι → κ) (g : κ → μ) :
    relabelMarks X g ≫ relabelMarks X f = relabelMarks X (g ∘ f) :=
  ((functorDeRham k).map_comp _ _).symm

/-- The finite subset stays. -/
theorem relabelMarks_subset (f : ι → κ) :
    relabelMarks X f ≫ markedRan.subset X ι = markedRan.subset X κ :=
  ((functorDeRham k).map_comp _ _).symm

/-- The marks are chosen among the given ones. -/
theorem relabelMarks_tuple (f : ι → κ) :
    relabelMarks X f ≫ markedRan.tuple X ι = markedRan.tuple X κ ≫ tuplesDiagonal X f := by
  let δ : marks (algebraPoints X) κ ⟶ marks (algebraPoints X) ι := { app _ := ↾fun x => x ∘ f }
  have h : (tuplesMarks X κ).inv ≫ tuplesDiagonal X f =
      (functorDeRham k).map δ ≫ (tuplesMarks X ι).inv :=
    (Iso.inv_comp_eq _).2 (((Iso.comp_inv_eq _).2
      (tuplesDiagonal_tuplesMarks X f).symm).symm.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tuplesMarks X ι).inv) ?_).trans
    ((Category.assoc _ _ _).trans ((congrArg _ h).symm.trans (Category.assoc _ _ _).symm)))
  exact ((functorDeRham k).map_comp _ _).symm.trans ((functorDeRham k).map_comp
    ((subsetsWithMarks (algebraPoints X) κ).ι ≫ FunctorToTypes.prod.snd) δ)

/-- Marks chosen among entries are entries. -/
theorem tupleMarked_relabelMarks [Finite κ] [Nonempty κ] (v : μ → κ) (f : ι → μ) :
    tupleMarked X v ≫ relabelMarks X f = tupleMarked X (v ∘ f) :=
  (Category.assoc _ _ _).trans
    (congrArg ((tuplesMarks X κ).hom ≫ ·) ((functorDeRham k).map_comp _ _).symm)

end Marks

section Products

variable (S : Prestack k)

/-- Products with a prestack keep composites. -/
theorem prodMap_of_comp {A B C : Prestack k} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h) :
    prod.map (𝟙 S) f ≫ prod.map (𝟙 S) g = prod.map (𝟙 S) h := by
  rw [CoarseFunctor.prodMap_comp_prodMap, w, Category.comp_id]

/-- Products with a prestack keep the base. -/
theorem prodMap_fst {A B : Prestack k} (f : A ⟶ B) :
    prod.map (𝟙 S) f ≫ prod.fst S B = prod.fst S A :=
  (Prestack.prod.map_fst _ _).trans (Category.comp_id _)

/-- The product with an identity. -/
theorem prodMap_id (A : Prestack k) : prod.map (𝟙 S) (𝟙 A) = 𝟙 _ :=
  Prestack.prod.hom_ext ((prodMap_fst S _).trans (Category.id_comp _).symm)
    ((Prestack.prod.map_snd _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))

end Products

variable [CharZero k]

section Pull

variable {A B C : Prestack k}

theorem sheafPullback_of_comp {σ : A ⟶ B} {s : B ⟶ C} {j : A ⟶ C} (h : σ ≫ s = j) :
    sheafPullback s ⋙ sheafPullback σ = sheafPullback j :=
  (sheafPullback_comp σ s).symm.trans (congrArg sheafPullback h)

/-- The pullback of an arrow to a pullback. -/
def pullArrow (σ : A ⟶ B) {s : B ⟶ C} {j : A ⟶ C} (h : σ ≫ s = j) {M : qcohHo.obj (op B)}
    {N : qcohHo.obj (op C)} (x : M ⟶ (sheafPullback s).obj N) :
    (sheafPullback σ).obj M ⟶ (sheafPullback j).obj N :=
  restrictArrow (sheafPullback σ) (sheafPullback_of_comp h) x

end Pull

section Symmetric

variable (S : Prestack k) (X : Over (Spec (CommRingCat.of k)))

/-- **A symmetric sheaf** on the product of a prestack with the tuples of points of a curve: the
permutations of the labels act on it. -/
abbrev SymmetricSheaf (ι : Type u) :=
  ActedObject (fun σ : Equiv.Perm ι => sheafPullback (prod.map (𝟙 S) (tuplesDiagonal X σ)))
    fun σ τ => sheafPullback_of_comp (prodMap_of_comp S (tuplesDiagonal_comp X τ σ).symm)

variable {S X} {ι : Type u} (c : SymmetricSheaf S X ι)

/-- The pullback of a symmetric sheaf to the finite subsets with marks. -/
def SymmetricSheaf.marked :
    ActedObject (fun σ : Equiv.Perm ι => sheafPullback (prod.map (𝟙 S) (relabelMarks X σ)))
      fun σ τ => sheafPullback_of_comp (prodMap_of_comp S (relabelMarks_comp X τ σ)) :=
  c.map (sheafPullback (prod.map (𝟙 S) (markedRan.tuple X ι))) fun σ =>
    (sheafPullback_of_comp (prodMap_of_comp S (relabelMarks_tuple X σ).symm)).trans
      (sheafPullback_of_comp (prodMap_of_comp S rfl)).symm

/-- The action on arrows to sheaves from the base. -/
def SymmetricSheaf.onArrows :
    ArrowAction (sheafPullback (prod.fst S (tuplesDeRham X ι))) c.obj (Equiv.Perm ι) :=
  ActedObject.onArrows c fun _ => sheafPullback_of_comp (prodMap_fst S _)

/-- The action on arrows to sheaves from the Ran space. -/
def SymmetricSheaf.onMarkedArrows :
    ArrowAction (sheafPullback (prod.map (𝟙 S) (markedRan.subset X ι))) c.marked.obj
      (Equiv.Perm ι) :=
  c.marked.onArrows fun σ => sheafPullback_of_comp (prodMap_of_comp S (relabelMarks_subset X σ))

end Symmetric

end SatakeTheory.MainEquivalence
