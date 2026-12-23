import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Relative.BaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CouniversalBaseChange
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows

/-!
# Base change of couniversal arrows along any map

Let pushforward along a left fibration `p : X ⟶ Y` of points be pointwise and let `g : Y' ⟶ Y` be
any map.  An arrow from a value of pullback along `p` through which all such factor uniquely is
pulled back to a colocal arrow on the base change, when pullback from `Y'` to this is fully
faithful.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.isColocal_map_of_couniversal`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open LanglandsSpectral (lift_toPathReplacement)
open LanglandsTheory (bijective_push_of_couniversal)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {X Y Y' D X' : Prestack k} {p : X ⟶ Y} (hp : leftFibrations (Hom.points p))
  (hP : HasPointwisePushforward p) {g : Y' ⟶ Y} {d : D ⟶ Y'} {m : D ⟶ X}
  (sq : IsPullback (Hom.points d) (Hom.points m) (Hom.points g) (Hom.points p)) {c : X' ⟶ D}
  (hc : IsPointwiseEquivalence c)

include hp hP sq hc in
/-- **Couniversal arrows are pulled back to colocal ones** on a base change with fully faithful
pullback. -/
theorem isColocal_map_of_couniversal {u : X' ⟶ Y'} (hu : c ≫ d = u) {h : X' ⟶ X} (hh : c ≫ m = h)
    (hfull : (sheafPullback u).Full) (hfaithful : (sheafPullback u).Faithful)
    {M : qcohHo.obj (op Y)} {W : qcohHo.obj (op X)} (θ : (sheafPullback p).obj M ⟶ W)
    (hθ : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback p).map φ ≫ θ) :
    IsColocal (sheafPullback u) ((sheafPullback h).map θ) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have w : m ≫ p = d ≫ g := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w.symm)
  let ι : X' ⟶ fibreProduct p g := c ≫ fibreProduct.lift m d w
  have hι : IsPointwiseEquivalence ι := hc.comp (isPointwiseEquivalence_lift_left hp sq.flip w)
  have := hι.isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_incl g
  have e : ι ≫ fibreProduct.toPathReplacement p g = u ≫ pathReplacement.incl g := by
    rw [Category.assoc, lift_toPathReplacement, ← Category.assoc, hu]
  have e' : ι ≫ fibreProduct.fst p g = h := by
    rw [Category.assoc, fibreProduct.lift_fst, hh]
  let T := sheafPullback (fibreProduct.toPathReplacement p g)
  let α : T ⋙ sheafPullback ι ≅ sheafPullback (pathReplacement.incl g) ⋙ sheafPullback u :=
    eqToIso (sheafPullback_square e)
  have : (T ⋙ sheafPullback ι).Full := .of_iso α.symm
  have : (T ⋙ sheafPullback ι).Faithful := .of_iso α.symm
  have : T.Full := .of_comp_faithful T (sheafPullback ι)
  have : T.Faithful := .of_comp T (sheafPullback ι)
  have h₁ := isColocal_of_universal (bijective_push_of_couniversal hP
    (pathReplacement.leftFibrations_dgPoints g) (isPullback_dgPoints_toPathReplacement p g).flip
    (fibreProduct.toPathReplacement_proj p g).symm θ hθ)
  have h₂ : IsColocal T ((sheafPullback (fibreProduct.fst p g)).map θ) :=
    h₁.of_iso (eqToIso (CategoryTheory.Functor.congr_obj (sheafPullback_square
      (fibreProduct.toPathReplacement_proj p g).symm) M)) (Iso.refl _) (by simp)
  obtain rfl := e'
  rw [sheafPullback_comp]
  exact (isColocal_map_iff α).2 h₂

end SatakeTheory

end
