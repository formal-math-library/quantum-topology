import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.VectorBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductLifts
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Inverses

/-!
# Trivial vector bundles

The trivial vector bundles of rank `r` are the vector bundles with bases.  Elements of a functor of
sets on the points of a prestack in groupoids can be pulled back.

## Main definition

* `DerivedGeometry.ClassicalPrestack.trivialBundle k r`: the trivial vector bundles.

## Main results

* `SatakeTheory.Transforms.exists_isPointEquivalence_bundleFrames`: bases of vector bundles.
* `SatakeTheory.Transforms.exists_isCartesian_elementsProj`: base change of elements.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

/-- Maps of algebras take unit vectors to unit vectors. -/
private theorem hom_single {k : Type u} [CommRing k] {R S : CommAlgCat.{u} k} (f : R ⟶ S) {r : ℕ}
    (i : Fin r) : (fun j => f.hom ((Pi.single i 1 : Fin r → R) j)) = Pi.single i 1 :=
  funext fun j => by rw [Pi.apply_single (fun _ => f.hom) (fun _ => map_zero _), map_one]

/-- The trivial vector bundles. -/
def DerivedGeometry.ClassicalPrestack.trivialBundle (k : Type u) [CommRing k] (r : ℕ) :
    (base k).toBasedCategory ⥤ᵇ (vectorBundles k r).toBasedCategory where
  obj (R : CommAlgCat.{u} k) := show BundlePoint k r from
    { base := R
      module := ModuleCat.of R (Fin r → R)
      finite := inferInstanceAs (Module.Finite R (Fin r → R))
      projective := inferInstanceAs (Module.Projective R (Fin r → R))
      rankAtStalk_eq := fun p => by
        have := p.nontrivial
        exact (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := Fin r → R)) p).trans
          (congrArg Nat.cast (Module.finrank_fin_fun R)) }
  map {R S : CommAlgCat.{u} k} (f : R ⟶ S) := show BundlePoint.Hom _ _ from
    { base := f
      map := ((f.hom : R →+* S) : R →+ S).compLeft (Fin r)
      map_smul := fun s x => funext fun i => map_mul f.hom s (x i)
      span_range_map := by
        refine eq_top_iff.2 ((Pi.basisFun S (Fin r)).span_eq.ge.trans (Submodule.span_mono ?_))
        rintro _ ⟨i, rfl⟩
        exact ⟨Pi.single i 1, (hom_single f i).trans (Pi.basisFun_apply S (Fin r) i).symm⟩ }
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

namespace SatakeTheory.Transforms

variable (k : Type u) [CommRing k]

/-- **Vector bundles with bases** are the trivial ones. -/
theorem exists_isPointEquivalence_bundleFrames (r : ℕ) :
    ∃ c : (base k).toBasedCategory ⥤ᵇ
        (elementsPrestack (vectorBundles k r) (bundleFrames k r)).toBasedCategory,
      c.comp (elementsProj _ _) = trivialBundle k r ∧ IsPointEquivalence c := by
  let T := trivialBundle k r
  have h {R : CommAlgCat.{u} k} (s : Fin r → R) : ∑ i, s i • (Pi.single i 1 : Fin r → R) = s := by
    simp [← Pi.single_smul, Finset.univ_sum_single]
  let b (R : CommAlgCat.{u} k) : (bundleFrames k r).obj (T.obj R) := ⟨fun i => Pi.single i 1,
    (funext h : _ = id) ▸ Function.bijective_id⟩
  let c : (base k).toBasedCategory ⥤ᵇ
      (elementsPrestack (vectorBundles k r) (bundleFrames k r)).toBasedCategory :=
    { obj R := ⟨T.obj R, b R⟩
      map {R S} f := CategoryOfElements.homMk ⟨T.obj R, b R⟩ ⟨T.obj S, b S⟩ (T.map f)
        (Subtype.ext (funext fun i => hom_single f i))
      map_id _ := rfl
      map_comp _ _ := rfl
      w := rfl }
  refine ⟨c, rfl, fun (R S : CommAlgCat.{u} k) => ⟨fun f g e =>
    congrArg (fun m => (show BundlePoint.Hom _ _ from m.1).base) e, fun m => ?_⟩, fun y => ?_⟩
  · let f : BundlePoint.Hom (T.obj R) (T.obj S) := m.1
    refine ⟨f.base, CategoryOfElements.ext _ _ _ (BundlePoint.Hom.ext rfl
      (AddMonoidHom.ext fun (x : Fin r → R) => ?_))⟩
    have h1 (i : Fin r) : f.map (Pi.single i 1 : Fin r → R) = (Pi.single i 1 : Fin r → S) :=
      congrFun (congrArg Subtype.val m.2) i
    refine ((h (R := S) fun i => f.base.hom (x i)).symm.trans ?_).trans (congrArg f.map (h x))
    exact (Finset.sum_congr rfl fun i _ => ((f.map_smul (x i) (Pi.single i 1 : Fin r → R)).trans
      (congrArg (f.base.hom (x i) • ·) (h1 i))).symm).trans (map_sum f.map _ _).symm
  · let a : BundlePoint k r := y.1
    let v : Fin r → a.module := y.2.1
    let φ : BundlePoint.Hom (T.obj a.base) a :=
      { base := 𝟙 _
        map := (Fintype.linearCombination a.base v).toAddMonoidHom
        map_smul := (Fintype.linearCombination a.base v).map_smul
        span_range_map := eq_top_iff.2 fun x _ => Submodule.subset_span (y.2.2.2 x) }
    let ψ : c.obj a.base ⟶ y := CategoryOfElements.homMk (c.obj a.base) y φ (Subtype.ext
      (funext fun i => (Fintype.linearCombination_apply_single _ v i 1).trans (one_smul _ _)))
    exact ⟨a.base, ψ, IsHomLift.map (elementsPrestack _ _).p ψ⟩

variable {k} in
/-- **Base change** of prestacks of elements. -/
theorem exists_isCartesian_elementsProj {P X : ClassicalPrestack k}
    (s : P.toBasedCategory ⥤ᵇ X.toBasedCategory) (F : X.obj ⥤ Type u) :
    ∃ t : (elementsPrestack P (s.toFunctor ⋙ F)).toBasedCategory ⥤ᵇ
        (elementsPrestack X F).toBasedCategory,
      IsCartesian t (elementsProj P _) (elementsProj X F) s :=
  ⟨⟨InfinityCat.elementsBaseMap s.toFunctor F, congrArg (CategoryOfElements.π _ ⋙ ·) s.w⟩,
    (InfinityCat.isPullback_nerve_elementsBaseMap s.toFunctor F).flip⟩

end SatakeTheory.Transforms
