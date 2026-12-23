import Canon.Lemmas.MainEquivalence.Centre.FamiliesOfMaps
import Canon.Lemmas.MainEquivalence.Centre.Proofs.AffineUnions
import Canon.Lemmas.MainEquivalence.Centre.Proofs.CentreValues
import Canon.Lemmas.MainEquivalence.Centre.Proofs.ClosedPoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ChartImages

/-!
# Direct images from a chart that split at a point

Let a rational point of a prestack in groupoids have a coproduct with itself that is a finite
disjoint union of affine spaces, with a central automorphism of the point in each component.  Let a
smooth chart meet this point once.  Then the direct image of a crystal from the chart splits at the
point: maps into its value are families of maps into the value of the crystal, permuted by the
centre.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_crystalsAlong`: crystals on the coproduct.
* `SatakeTheory.MainEquivalence.exists_couniversal_split`: direct images.
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Inverse image along an isomorphism of algebras is an equivalence. -/
theorem isEquivalence_algHomPullback {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (e : A ≃ₐ[k] B) : (algHomPullback (deRhamSpec k) e.toAlgHom).IsEquivalence :=
  have h₁ : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k A := AlgHom.ext e.symm_apply_apply
  have h₂ : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k B := AlgHom.ext e.apply_symm_apply
  (CategoryTheory.Equivalence.mk _ _ (eqToIso (algHomPullback_retraction _ h₁).symm)
    (eqToIso (algHomPullback_retraction _ h₂))).isEquivalence_functor

/-- Crystals on the scheme of a point as crystals at the point. -/
abbrev schemeToPoint (x : X.obj) : AlgSheaves (deRhamSpec k) (X.p.obj x) ⥤ crystalsAt x :=
  Prestack.sheafPullback (deRhamMap (chartToScheme X x))

/-- Inverse image along a map of points, with coordinates of the two algebras. -/
theorem algHomPullback_comp_crystalsAlong {x c : X.obj} {A B : Type u} [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] {f : A →ₐ[k] X.p.obj x} {g : A →ₐ[k] B} {h : B →ₐ[k] X.p.obj c}
    {m : x ⟶ c} (w : (X.p.map m).hom.comp f = h.comp g) :
    (algHomPullback (deRhamSpec k) f ⋙ schemeToPoint x) ⋙ crystalsAlong m =
      algHomPullback (deRhamSpec k) g ⋙ algHomPullback (deRhamSpec k) h ⋙ schemeToPoint c := by
  have hm : schemeToPoint x ⋙ crystalsAlong m =
      algHomPullback (deRhamSpec k) (X.p.map m).hom ⋙ schemeToPoint c :=
    Prestack.sheafPullback_square (deRhamMap_pointChartMap_comp m)
  rw [Functor.assoc, hm, ← Functor.assoc, ← Functor.assoc]
  exact congrArg (· ⋙ schemeToPoint c) (algHomPullback_comm _ w)

/-- Inverse image along the identity is the identity. -/
theorem crystalsAlong_id (a : X.obj) : crystalsAlong (𝟙 a) = 𝟭 _ := by
  have h : deRhamMap (⟨CategoryOfElements.map (coyoneda.map (𝟙 a).op), rfl⟩ :
      (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory ⥤ᵇ
        (elementsPrestack X (coyoneda.obj (op a))).toBasedCategory) = 𝟙 _ :=
    (LanglandsTheory.deRhamMap_eq_of_toFunctor_eq (g := BasedFunctor.id _)
      (congrArg CategoryOfElements.map (coyoneda.map_id _))).trans
        (LanglandsTheory.deRhamMap_based_id _)
  rw [crystalsAlong, hoPull, h, Prestack.underlyingPullback_id]
  exact congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)

variable {x c : X.obj} (hx : Function.Bijective (algebraMap k (X.p.obj x))) {Γ : Type u} [Finite Γ]
  [DecidableEq Γ] {m m' : x ⟶ c} {r : ℕ} (φ : X.p.obj c ≃ₐ[k] (Γ → MvPolynomial (Fin r) k))

include hx in
/-- **Maps between crystals on a finite disjoint union of affine spaces** over a rational point
that come from the point are families of maps, read at one point of each component. -/
theorem bijective_map_crystalsAlong {i : Γ → (c ⟶ x)}
    (hi : ∀ γ, (X.p.map (i γ)).hom (φ.symm (Pi.single γ 1)) = 1) (N N' : crystalsAt x) :
    Function.Bijective fun (f : (crystalsAlong m).obj N ⟶ (crystalsAlong m').obj N') (γ : Γ) =>
      (crystalsAlong (i γ)).map f := by
  let e : k ≃ₐ[k] X.p.obj x := AlgEquiv.ofBijective (Algebra.ofId k _) hx
  have := isEquivalence_algHomPullback e
  have := isEquivalence_algHomPullback φ.symm
  have hS (x : X.obj) : (schemeToPoint x).IsEquivalence :=
    isEquivalence_sheafPullback_chartToScheme X x
  let F := algHomPullback (deRhamSpec k) e.toAlgHom ⋙ schemeToPoint x
  let G := algHomPullback (deRhamSpec k) φ.symm.toAlgHom ⋙ schemeToPoint c
  let j (γ : Γ) := (e.symm.toAlgHom.comp (X.p.map (i γ)).hom).comp φ.symm.toAlgHom
  have h₁ (m : x ⟶ c) : F ⋙ crystalsAlong m =
      algHomPullback (deRhamSpec k) (Algebra.ofId k (Γ → MvPolynomial (Fin r) k)) ⋙ G :=
    algHomPullback_comp_crystalsAlong (Subsingleton.elim _ _)
  have h₂ (γ : Γ) : G ⋙ crystalsAlong (i γ) = algHomPullback (deRhamSpec k) (j γ) ⋙ F :=
    algHomPullback_comp_crystalsAlong (AlgHom.ext fun _ => (e.apply_symm_apply _).symm)
  exact Functor.bijective_map_of_squares (eqToIso (h₁ m)) (eqToIso (h₁ m'))
    (fun γ => eqToIso (h₂ γ)) (bijective_map_affineSpaces fun γ =>
      (congrArg e.symm (hi γ)).trans (map_one e.symm)) N N'

variable [Group Γ] (ρ : Γ →* X.baseCenter)
  (hc : ∀ {z : X.obj} (f g : x ⟶ z), ∃! t : c ⟶ z, m ≫ t = f ∧ m' ≫ t = g)
  (hφ : ∀ (γ : Γ) (i : c ⟶ x), m ≫ i = 𝟙 x → m' ≫ i = (ρ γ).1.app x →
    (X.p.map i).hom (φ.symm (Pi.single γ 1)) = 1)
  {a : X.obj}
  (ha : ∀ y : X.obj, ∃ (d : X.obj) (m : y ⟶ d) (n : a ⟶ d), (X.p.map m).hom.toRingHom.Smooth ∧
    ∀ {z : X.obj} (f : y ⟶ z) (g : a ⟶ z), ∃! t : d ⟶ z, m ≫ t = f ∧ n ≫ t = g)
  {s : a ⟶ x} (hs : ∀ {z : X.obj} (_ : x ⟶ z) (g : a ⟶ z), ∃ h : x ⟶ z, s ≫ h = g)

include hx hc hφ ha hs

/-- **Direct images of crystals from a smooth chart split at a point** that the chart meets once:
maps into the value of the direct image are families of maps into the value of the crystal, read by
the counit and its translates under the centre. -/
theorem exists_couniversal_split (Z : crystalsAt a) :
    ∃ (M : StableHomotopy (isStableCategory_qcoh X.deRham)) (ε : (valuesAt a).obj M ⟶ Z),
      (∀ N, Function.Bijective fun f : N ⟶ M => (valuesAt a).map f ≫ ε) ∧
      ∀ V, Function.Bijective fun (g : V ⟶ (crystalsAlong s).obj ((valuesAt a).obj M)) (γ : Γ) =>
        g ≫ (crystalsAlong s).map ((valuesAt a).map ((crystalAction X (ρ γ)).app M) ≫ ε) := by
  have := quasicategory_dgAlgebra k
  have hs' : Function.Surjective (X.p.map s).hom := fun y => by
    obtain ⟨b, rfl⟩ := hx.2 y
    exact ⟨algebraMap k _ b, AlgHom.commutes _ b⟩
  have h {y : X.obj} (f : x ⟶ y) (g : a ⟶ y) : ∃! t : c ⟶ y, m ≫ t = f ∧ (s ≫ m') ≫ t = g := by
    obtain ⟨g, rfl⟩ := hs f g
    obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := hc f g
    exact ⟨t, ⟨h₁, by rw [Category.assoc, h₂]⟩, fun t' h' =>
      ht t' ⟨h'.1, hom_ext_of_surjective hs' ((Category.assoc _ _ _).symm.trans h'.2)⟩⟩
  have w : deRhamMap (pointChartMap (s ≫ m')) ≫ deRhamMap (elementsProj X (coyoneda.obj (op a))) =
      deRhamMap (pointChartMap m) ≫ deRhamMap (elementsProj X (coyoneda.obj (op x))) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl)
  obtain ⟨M, ε, h₁, h₂⟩ := exists_couniversal_of_leftFibration
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj X _))
    (hasPointwisePushforward_elementsProj X ha)
    (Prestack.isPullback_dgPointsMap_of_points
      (isPullback_points_deRhamMap (isPullback_pointChartMap h) w) w) w Z
  choose i hi using fun γ => (hc (𝟙 x) ((ρ γ).1.app x)).exists
  choose ν hν using fun γ => exists_iso_crystalsAlong_centre (ρ γ) a
  refine ⟨M, ε, h₁, fun V => ?_⟩
  refine bijective_family_of_baseChange (I := fun γ => crystalsAlong (i γ)) (J := crystalsAlong m)
    (J' := crystalsAlong m') (valuesAt_comp_crystalsAlong s) (crystalsAlong_comp s m')
    (fun γ => ?_) (fun γ => ?_) ν (t := fun γ => (crystalAction X (ρ γ)).app M) (fun γ => ?_)
    (fun γ => hν γ M) (bijective_map_crystalsAlong hx φ (fun γ => hφ γ (i γ) (hi γ).1 (hi γ).2) V
      ((crystalsAlong s).obj Z)) ε (h₂ V)
  · rw [crystalsAlong_comp, (hi γ).1, crystalsAlong_id]
  · rw [crystalsAlong_comp, crystalsAlong_comp, crystalsAlong_comp, (hi γ).2]
    exact congrArg crystalsAlong ((ρ γ).1.naturality s)
  · refine (CatCenter.mul_app (crystalAction X (ρ γ)) (crystalAction X (ρ γ⁻¹)) M).symm.trans ?_
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
    rfl

end SatakeTheory.MainEquivalence

end
