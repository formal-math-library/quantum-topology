import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CentralPoint
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCover
import Canon.Lemmas.MainEquivalence.Truncation.OpenParts

/-!
# Compact crystals on finite covers by retracts of principal charts

Let finitely many functions on a prestack in groupoids have no common zero, and let one point `p`
have compatible maps to the points where one of them is invertible.  Then a crystal is compact if
its restrictions to the points smooth over `p` are.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_of_principalCover`
-/

universe u

open CategoryTheory SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **Compact crystals on a prestack covered by principal open parts**, each of which has
compatible maps from one point `p`. -/
theorem factorsFiniteSums_of_principalCover {ι : Type*} [Finite ι] {f : ι → ∀ x : X.obj, X.p.obj x}
    (hf : ∀ i {x y : X.obj} (g : x ⟶ y), (X.p.map g).hom (f i x) = f i y)
    (hcov : ∀ x : X.obj, IsField (X.p.obj x) → ∃ i, f i x ≠ 0) {p : X.obj}
    (s : ∀ i x, IsUnit (f i x) → (p ⟶ x))
    (hs : ∀ i {x y : X.obj} (hx : IsUnit (f i x)) (hy : IsUnit (f i y)) (g : x ⟶ y),
      s i x hx ≫ g = s i y hy) {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : ∀ {z : X.obj} (m : p ⟶ z), (X.p.map m).hom.toRingHom.Smooth →
      factorsFiniteSums.{u} _ ((chartRestriction z).obj M)) : factorsFiniteSums.{u} _ M := by
  let O (i : ι) : ObjectProperty X.obj := fun x => IsUnit (f i x)
  have hO (i : ι) {a b : X.obj} (g : a ⟶ b) (ha : O i a) : O i b := by
    change IsUnit (f i b)
    exact hf i g ▸ ha.map (X.p.map g).hom
  have hS (i : ι) : CutOut X {x | f i x = 0} {a | O i a} := fun a _ =>
    ⟨{f i a}, fun b g _ => by simp [O, hf, Ideal.span_singleton_eq_top]⟩
  refine factorsFiniteSums_of_openCover hO hS (fun a ha => ?_) fun i => ?_
  · let _ := ha.toField
    exact (hcov a ha).imp fun i hi => (isUnit_iff_ne_zero (a := f i a)).2 hi
  -- the part where the function is invertible is a retract of the localisation of `p`
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso p
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj p) (Localization.Away (f i p))))
  have := epi_of_isLocalization (f i p) e hm
  choose t ht using fun x hx => (exists_comp_eq_iff (f i p) e hm (s i x hx)).2 (by rwa [hf])
  have hb : O i b := by
    have h := (exists_comp_eq_iff (f i p) e hm m).1 ⟨𝟙 b, Category.comp_id m⟩
    rwa [hf] at h
  refine factorsFiniteSums_of_centralPoint (hO i) hb t
    (fun hx hy g => (cancel_epi m).1 (by rw [← Category.assoc, ht, ht, hs])) (hM m ?_)
  rw [hm]
  exact (RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away (f i p))).comp
    (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)

end SatakeTheory.MainEquivalence
