import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SheafOperations
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActedSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.RestrictedColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LabelArrows

/-!
# Colours of symmetric sheaves

Let objects over colours with labels be read as tuples of sheaves.  A map from the pullback of a
sheaf along a map of labels to another sheaf is a map of their colours over this map of labels.  So
the permutations of the labels act on the colour of a symmetric sheaf near tuples of points.  Where
the points agree along a map of labels and a permutation that keeps this map acts trivially on the
sheaf, the restriction of the colour does not see the permutation.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions and results

* `SatakeTheory.MainEquivalence.overLabels`, `SatakeTheory.MainEquivalence.colourOver`: maps of colours
  over maps of labels.
* `SatakeTheory.MainEquivalence.colourMove`: the permutations of the labels of a symmetric sheaf.
* `SatakeTheory.MainEquivalence.colourMove_comp_colourOver`: coinciding labels.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel sheafRelabel_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

open NewLabels

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)

section Maps

variable {Q Q' Q'' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') (s' : Q' ⟶ Q'')
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q'.card))}
  {C : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q''.card))}

/-- **A map of sheaves over a map of labels** as a map of their colours. -/
def overLabels (α : (sheafRelabel (Hom.label s)).obj A ⟶ B) :
    (relabelObjects (Hom.label s)).obj ((R.point Q.card).obj A) ⟶ (R.point Q'.card).obj B :=
  R.restrictHom s A ≫ (R.point Q'.card).map α

/-- It lies over the map of labels. -/
theorem isHomLift_overLabels (α : (sheafRelabel (Hom.label s)).obj A ⟶ B) :
    P.IsHomLift (colour.map s) (overLabels R s α).total := by
  have h := (overLabels R s α).isHomLift
  have e : (overLabels R s α).base = CommonLabels.ofMap s :=
    (Category.comp_id _).trans (R.base_restrictHom s A)
  rwa [e] at h

/-- Its reading is the map of sheaves. -/
theorem ofHom_overLabels (α : (sheafRelabel (Hom.label s)).obj A ⟶ B) :
    SheafOp.ofHom R (overLabels R s α) =
      OpTo.map (SheafOp.ofPart R (Hom.label s) (𝟙 _)) α := by
  refine (SheafOp.ofHom_map R _ α).trans (congrArg (OpTo.map · α) ?_)
  refine (congrArg (· ≫ eqToHom _) (R.read_restrictHom s A)).trans ((eqToHom_trans _ _).trans ?_)
  exact ((congrArg (· ≫ eqToHom _) ((R.read _).map_id _)).trans (Category.id_comp _)).symm

/-- Maps over maps of labels compose. -/
theorem overLabels_comp (α : (sheafRelabel (Hom.label s)).obj A ⟶ B)
    (β : (sheafRelabel (Hom.label s')).obj B ⟶ C) :
    (overLabels R s α).total ≫ (overLabels R s' β).total =
      (overLabels R (s ≫ s') (eqToHom (sheafRelabel_comp s s' A).symm ≫
        (sheafRelabel (Hom.label s')).map α ≫ β)).total := by
  let r {Q Q' : NewLabels.{u + 1} 0} (s : Q ⟶ Q') (A) : (R.colour Q.card).obj A ⟶
    (R.colour Q'.card).obj ((sheafRelabel (Hom.label s)).obj A) := (R.restrictHom s A).total
  let F := R.colour Q''.card
  have h : (R.colour Q'.card).map α ≫ r s' B =
      r s' _ ≫ F.map ((sheafRelabel (Hom.label s')).map α) := R.restrictHom_naturality s' α
  have h' : r s A ≫ r s' _ ≫ F.map (eqToHom (sheafRelabel_comp s s' A)) = r (s ≫ s') A :=
    R.restrictHom_comp s s' A
  change (r s A ≫ (R.colour Q'.card).map α) ≫ r s' B ≫ F.map β = r (s ≫ s') A ≫ F.map _
  rw [← h', Category.assoc, reassoc_of% h]
  simp only [Category.assoc, ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- A map of sheaves over a map of labels as a map of objects over their colours. -/
def colourOver (α : (sheafRelabel (Hom.label s)).obj A ⟶ B) :
    (R.colour Q.card).obj A ⟶ (R.colour Q'.card).obj B :=
  (overLabels R s α).total

theorem colourOver_comp (α : (sheafRelabel (Hom.label s)).obj A ⟶ B)
    (β : (sheafRelabel (Hom.label s')).obj B ⟶ C) :
    colourOver R s α ≫ colourOver R s' β =
      colourOver R (s ≫ s') (eqToHom (sheafRelabel_comp s s' A).symm ≫
        (sheafRelabel (Hom.label s')).map α ≫ β) :=
  overLabels_comp R s s' α β

/-- Maps that are trivial where the labels coincide are not seen there. -/
theorem colourOver_comp_eq {t : Q ⟶ Q} {q : Q ⟶ Q'} (hq : t ≫ q = q)
    {i : (sheafRelabel (Hom.label t)).obj A ⟶ A}
    (hi : ∃ h, (sheafRelabel (Hom.label q)).map i = eqToHom h)
    (α : (sheafRelabel (Hom.label q)).obj A ⟶ B) :
    colourOver R t i ≫ colourOver R q α = colourOver R q α := by
  obtain ⟨h, hi⟩ := hi
  have key {q' : Q ⟶ Q'} (hq : q' = q)
      (e : (sheafRelabel (Hom.label q')).obj A = (sheafRelabel (Hom.label q)).obj A) :
      colourOver R q' (eqToHom e ≫ α) = colourOver R q α := by
    subst hq
    exact congrArg (colourOver R _) (Category.id_comp α)
  refine (colourOver_comp R t q i α).trans (Eq.trans ?_ (key hq
    ((sheafRelabel_comp t q A).symm.trans h)))
  rw [hi, eqToHom_trans_assoc]

end Maps

section Moves

/-- Inverses of an action compose. -/
theorem ActedObject.inv_move_mul {C H : Type*} [Category* C] [Group H] {F : H → C ⥤ C}
    {hF : ∀ σ τ, F τ ⋙ F σ = F (σ * τ)} (c : ActedObject F hF) (σ τ : H) :
    (c.move (σ * τ)).inv = eqToHom (Functor.congr_obj (hF σ τ) c.obj).symm ≫
      (F σ).map (c.move τ).inv ≫ (c.move σ).inv := by
  rw [← cancel_epi (c.move (σ * τ)).hom, Iso.hom_inv_id, c.move_mul]
  simp [restrictArrow, ← Functor.map_comp_assoc]

variable {n : ℕ} {M : ActedSheaf (s := fun σ : Equiv.Perm (Labels.{u} n) => spreadDiagonal X W σ)
  fun σ τ => (spreadDiagonal_comp X W τ σ).symm}

variable (M) in
/-- **The permutations of the labels** on the colour of a symmetric sheaf near tuples. -/
def colourMove (σ : Equiv.Perm (Labels.{u} n)) :
    (R.colour n).obj M.obj ⟶ (R.colour n).obj M.obj :=
  colourOver R (permutation σ) (M.move σ).inv

theorem isHomLift_colourMove (σ : Equiv.Perm (Labels.{u} n)) :
    P.IsHomLift (colour.map (permutation σ)) (colourMove R M σ) :=
  isHomLift_overLabels R (permutation σ) (M.move σ).inv

/-- They act. -/
theorem colourMove_comp (σ τ : Equiv.Perm (Labels.{u} n)) :
    colourMove R M σ ≫ colourMove R M τ = colourMove R M (τ * σ) :=
  (colourOver_comp R (permutation σ) (permutation τ) (M.move σ).inv (M.move τ).inv).trans
    (congrArg (colourOver R (permutation (τ * σ))) (M.inv_move_mul τ σ).symm)

variable {Q : NewLabels.{u + 1} 0} {q : (⟨n, Fin.elim0⟩ : NewLabels.{u + 1} 0) ⟶ Q}
  {B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} Q.card))}

/-- **Coinciding labels**: maps over a map of labels do not see the permutations that keep it, if
these are trivial on the sheaf where the labels coincide. -/
theorem colourMove_comp_colourOver {σ : Equiv.Perm (Labels.{u} n)} (hq : permutation σ ≫ q = q)
    (h : ∃ h, (colourPullback (spreadDiagonal X W fun i : Labels.{u} n =>
      (⟨Hom.label q i.down⟩ : Labels.{u} Q.card))).map (M.move σ).hom = eqToHom h)
    (α : (sheafRelabel (Hom.label q)).obj M.obj ⟶ B) :
    colourMove R M σ ≫ colourOver R q α = colourOver R q α := by
  obtain ⟨h, h'⟩ := h
  exact colourOver_comp_eq R hq ⟨h.symm, congrArg Iso.inv (Iso.ext h' :
    (colourPullback (spreadDiagonal X W _)).mapIso (M.move σ) = eqToIso h)⟩ α

end Moves

end SatakeTheory.MainEquivalence

end
