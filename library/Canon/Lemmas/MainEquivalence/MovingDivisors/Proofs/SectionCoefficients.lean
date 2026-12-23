import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ReachedSupport
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.SupportedCoefficient
import Canon.Lemmas.MainEquivalence.MovingDivisors.ClosedSubfamilies
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProduct
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.AffineImages
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.InverseColours
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.UniversalAtlas
import Canon.Lemmas.MainEquivalence.Punctured.FreePushouts

/-!
# Coefficients of sheaves on a section

Let `y` be an affine space over `S`, mapped to a prestack, and let a sheaf on the prestack vanish at
the points of `y` that are not isomorphic to those of a point `σ` over `S`.  If they are isomorphic
on an affine space that is closed in `y`, the coefficient of the sheaf along `y` is its value at
`σ`, twisted by the value of the function there, up to a shift.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_directImage_iso_of_closed`: direct images of sheaves on a
  closed affine space.
* `SatakeTheory.MainEquivalence.nonempty_colourCoefficient_iso_of_closed`: coefficients.
* `SatakeTheory.MainEquivalence.FamilyProduct.nonempty_colourCoefficient_iso`: coefficients of sheaves
  on pairs.
-/

noncomputable section

universe u

open CategoryTheory Limits Functor LanglandsSpectral SatakeTheory.OneLabel Opposite
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductSnd)
open SatakeTheory.CoarseFunctor.Joint
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {S : CommAlgCat.{u} k} {y w σ : X.obj}

/-- Integrals of two restrictions of objects, if they agree on a third one. -/
theorem nonempty_comp_iso_of_restriction {J 𝒳 𝒴 𝒲 ℬ 𝒞 𝒜 𝒜' 𝒯 𝒮 : Type*} [Category* J] [Category* 𝒳]
    [Category* 𝒴] [Category* 𝒲] [Category* ℬ] [Category* 𝒞] [Category* 𝒜] [Category* 𝒜']
    [Category* 𝒯] [Category* 𝒮] {ι : J ⥤ 𝒳} {a : 𝒳 ⥤ 𝒴} {b : 𝒳 ⥤ 𝒲} {P : 𝒳 ⥤ ℬ} {Q : 𝒳 ⥤ 𝒞}
    {R : 𝒳 ⥤ 𝒜} {P' : ℬ ⥤ 𝒜} {Q' : 𝒞 ⥤ 𝒜'} {i : 𝒜 ⥤ 𝒜'} {T : 𝒜 ⥤ 𝒯} {T' : 𝒜' ⥤ 𝒯} {c : 𝒯 ⥤ 𝒮}
    {d : ℬ ⥤ 𝒴} {d' : 𝒞 ⥤ 𝒲} {F : 𝒴 ⥤ 𝒮} {F' : 𝒲 ⥤ 𝒮} (e₁ : P ⋙ d ≅ a) (e₂ : Q ⋙ d' ≅ b)
    (e₃ : R ≅ P ⋙ P') (e₄ : R ⋙ i ≅ Q ⋙ Q') (e₅ : (P' ⋙ T) ⋙ c ≅ d ⋙ F)
    (e₆ : (Q' ⋙ T') ⋙ c ≅ d' ⋙ F') (e₇ : Nonempty ((ι ⋙ R) ⋙ T ≅ ((ι ⋙ R) ⋙ i) ⋙ T')) :
    Nonempty (ι ⋙ a ⋙ F ≅ ι ⋙ b ⋙ F') :=
  e₇.map fun e => isoWhiskerLeft ι (isoWhiskerRight e₁.symm F ≪≫ isoWhiskerLeft P e₅.symm ≪≫
    isoWhiskerRight e₃.symm (T ⋙ c)) ≪≫ isoWhiskerRight e c ≪≫
      isoWhiskerLeft ι (isoWhiskerRight e₄ (T' ⋙ c) ≪≫ isoWhiskerLeft Q e₆ ≪≫ isoWhiskerRight e₂ F')

/-- Maps after a map that makes an ideal the unit ideal do so, too. -/
theorem map_eq_top_of_comp {B R R' : CommAlgCat.{u} k} {I : Ideal B} {g : B ⟶ R}
    (h : I.map g.hom = ⊤) (e : R ⟶ R') {g' : B ⟶ R'} (hg : g' = g ≫ e) : I.map g'.hom = ⊤ := by
  subst hg
  exact (Ideal.map_map g.hom.toRingHom e.hom.toRingHom).symm.trans
    ((congrArg (Ideal.map e.hom.toRingHom) h).trans (Ideal.map_top _))

/-- The maps from a point to its values at a family of points of the affine scheme of its
algebra. -/
theorem map_pointLiftHom_obj {Y : ClassicalPrestack k}
    (G : Y.toBasedCategory ⥤ᵇ (affineBase (X.p.obj y)).toBasedCategory) (a : Y.obj) :
    X.p.map (pointLiftHom y (G.obj a)) =
      fromBase G a ≫ eqToHom ((G.comp (pointsTo y)).w_obj a).symm :=
  (map_pointLiftHom y (G.obj a)).trans ((congrArg ((G.obj a).2 ≫ ·)
    (eqToHom_trans (G.w_obj a) _).symm).trans (Category.assoc _ _ _).symm)

/-- A map of algebras as a map of affine schemes. -/
theorem exists_fromBase_affine {B : CommAlgCat.{u} k} (f : S ⟶ B) :
    ∃ q : (affineBase B).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory, affineMap q = f := by
  obtain ⟨q, hq⟩ := exists_fromBase_eq (X := affineBase B)
    (fun a => f ≫ fromBase (BasedFunctor.id _) a) fun m =>
      (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (fromBase_comp_map (BasedFunctor.id _) m))
  exact ⟨q, (hq _).trans (Category.comp_id _)⟩

/-- Pullbacks along the two ways of a square, after a map. -/
theorem colourPullback_comp_eq [CharZero k] {A B C D : ClassicalPrestack k}
    {i : A.toBasedCategory ⥤ᵇ B.toBasedCategory} {θ : B.toBasedCategory ⥤ᵇ C.toBasedCategory}
    {η : A.toBasedCategory ⥤ᵇ D.toBasedCategory} {β : D.toBasedCategory ⥤ᵇ C.toBasedCategory}
    (h : i.comp θ = η.comp β) (v : C.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    colourPullback (deRhamMap (θ.comp v)) ⋙ colourPullback (deRhamMap i) =
      colourPullback (deRhamMap (β.comp v)) ⋙ colourPullback (deRhamMap η) := by
  have h' : i.comp (θ.comp v) = η.comp (β.comp v) := congrArg (fun g => g.comp v) h
  rw [← colourPullback_deRhamMap_comp, ← colourPullback_deRhamMap_comp, h']

section Values

variable [Algebra.Smooth k S] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- A smooth free extension is a family of affine spaces, with its direct images. -/
theorem exists_familyImage {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {f : S ⟶ B} {n : ℕ}
    {x : Fin n → B} (hx : IsFreeExtension f x) :
    ∃ θ : (affineTower (affineBase S) n).toBasedCategory ⥤ᵇ (affineBase B).toBasedCategory,
      (∀ a, f ≫ fromBase θ a = fromBase (affineTowerProj (affineBase S) n) a) ∧
        (∀ a t, (fromBase θ a).hom (x t) = affineTowerCoord (affineBase S) n a t) ∧
          Nonempty ((colourPullback (deRhamMap θ) ⋙ towerImage (affineBase S) n) ⋙
            colourComplex (basePoint S) ≅
              colourComplex (basePoint B) ⋙ directImage f.hom ⋙ shiftFunctor _ (2 * n : ℤ)) := by
  obtain ⟨q, rfl⟩ := exists_fromBase_affine f
  obtain ⟨θ, hz, hθ⟩ := exists_affineFamily (ζ := BasedFunctor.id (affineBase B).toBasedCategory)
    (q := q) (x := x) hx
  exact ⟨θ, fun a => (fromBase_comp_affine θ q a).symm.trans (congrArg (fun g => fromBase g a) hz),
    hθ, (isDirectImageAt_affineFamily (ζ := BasedFunctor.id (affineBase B).toBasedCategory)
      (q := q) (x := x) hx hz hθ).nonempty_colourComplex_iso⟩

variable [Algebra.Smooth k (X.p.obj y)] [Algebra.Smooth k (X.p.obj w)]
  [Algebra.Smooth k (X.p.obj σ)]

omit [Algebra.Smooth k (X.p.obj y)] in
/-- The complex at a point is that on the affine scheme of its algebra. -/
theorem nonempty_pointsTo_colourComplex_iso (t : y ⟶ w)
    {β : (affineBase (X.p.obj w)).toBasedCategory ⥤ᵇ (affineBase (X.p.obj y)).toBasedCategory}
    (hβ : affineMap β = X.p.map t) :
    Nonempty (colourPullback (deRhamMap (β.comp (pointsTo y))) ⋙
      colourComplex (basePoint (X.p.obj w)) ≅ colourComplex w) := by
  let C := X.p.obj w
  obtain ⟨m, ⟨hm, -⟩, -⟩ := X.existsUnique_factor t (pointLiftHom y (β.obj (basePoint C)))
    (eqToHom ((β.comp (pointsTo y)).w_obj (basePoint C)).symm)
    ((congrArg (· ≫ _) hβ).symm.trans (map_pointLiftHom_obj β (basePoint C)).symm)
  obtain ⟨i⟩ := nonempty_colourPullback_colourComplex_iso (β.comp (pointsTo y)) (x := basePoint C)
    m (φ := 𝟙 C) (hφ := IsHomLift.of_fac' _ _ _ rfl ((β.comp (pointsTo y)).w_obj (basePoint C))
      (hm.trans ((Category.id_comp _).trans (Category.id_comp _)).symm))
  obtain ⟨j⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k C)).nonempty_id_iso
  exact ⟨i ≪≫ Functor.isoWhiskerLeft (colourComplex w) j⟩

/-- **Direct images of sheaves on a closed affine space.** -/
theorem nonempty_directImage_iso_of_closed {f : S ⟶ X.p.obj y} {n r : ℕ} {x : Fin n → X.p.obj y}
    (hx : IsFreeExtension f x) (t : y ⟶ w) (ht : Function.Surjective (X.p.map t).hom)
    {v : Fin r → X.p.obj w} (hv : IsFreeExtension (f ≫ X.p.map t) v) {O : Set X.obj}
    (hO : ∀ (a : X.obj) (g : y ⟶ a),
      (RingHom.ker (X.p.map t).hom).map (X.p.map g).hom = ⊤ → a ∈ O) :
    Nonempty ((zeroColours O).ι ⋙ colourComplex y ⋙ directImage f.hom ≅
      (zeroColours O).ι ⋙ colourComplex w ⋙ directImage (f ≫ X.p.map t).hom ⋙
        shiftFunctor _ (2 * r - 2 * n : ℤ)) := by
  let B := X.p.obj y
  let C := X.p.obj w
  obtain ⟨θ, hf, hθ, ⟨i₁⟩⟩ := exists_familyImage hx
  obtain ⟨η, hg, hη, ⟨i₂⟩⟩ := exists_familyImage hv
  obtain ⟨i, hi, hi'⟩ := exists_subfamily hf hθ hg (τ := X.p.map t) rfl hx
  obtain ⟨β, hβ⟩ := exists_fromBase_affine (X.p.map t)
  have hiθ : i.comp θ = η.comp β := ext_of_fromBase fun a =>
    (hi' a).trans ((fromBase_comp_affine η β a).trans (congrArg (· ≫ _) hβ)).symm
  have hM (F : (zeroColours O).FullSubcategory) : zeroColours
      {a | (RingHom.ker (X.p.map t).hom).map (fromBase θ a).hom = ⊤}
        (((zeroColours O).ι ⋙ colourPullback (deRhamMap (θ.comp (pointsTo y)))).obj F) :=
    zeroColours_pullback (θ.comp (pointsTo y)) (fun z hz => hO _ (pointLiftHom y (θ.obj z))
      (map_eq_top_of_comp hz _ (map_pointLiftHom_obj θ z))) F.property
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨i₃⟩ := nonempty_pointsTo_colourComplex_iso t hβ
  obtain ⟨i₄⟩ := nonempty_pointsTo_colourComplex_iso (𝟙 y)
    (β := BasedFunctor.id (affineBase B).toBasedCategory) (X.p.map_id y).symm
  have e := colourPullback_comp_eq hiθ (pointsTo y)
  obtain ⟨j⟩ := nonempty_comp_iso_of_restriction (ι := (zeroColours (T := X) O).ι) i₄ i₃
    (eqToIso (colourPullback_deRhamMap_comp θ (pointsTo y))) (eqToIso e) i₁ i₂
    (nonempty_towerImage_closed hi (fun a b _ => bijective_subfamily_map hg hη hi' ht a b)
      (cutOut_subfamily (τ := X.p.map t)) (coversLocus_subfamily hf hθ hg hη hi' ht hv) hM)
  let D (n : ℤ) := shiftFunctor (DerivedCategory (ModuleCat.{u} (differentialOperators k S))) n
  let ι := (zeroColours (T := X) O).ι
  exact ⟨Functor.isoWhiskerLeft (ι ⋙ colourComplex y ⋙ directImage f.hom)
    (shiftFunctorCompIsoId _ (2 * n : ℤ) (-(2 * n)) (by simp)).symm ≪≫
      Functor.isoWhiskerRight j (D (-(2 * n))) ≪≫
        Functor.isoWhiskerLeft (ι ⋙ colourComplex w ⋙ directImage (f ≫ X.p.map t).hom)
          (shiftFunctorAdd' _ (2 * r : ℤ) (-(2 * n)) _ (sub_eq_add_neg _ _).symm).symm⟩

/-- The complexes at a point of sheaves that vanish off the zeros of an ideal. -/
theorem supportedComplexes_colourComplex {I : Ideal (X.p.obj y)} {O : Set X.obj}
    (hO : ∀ (a : X.obj) (g : y ⟶ a), I.map (X.p.map g).hom = ⊤ → a ∈ O)
    {F : sheafColours X.deRham} (hF : zeroColours O F) :
    supportedComplexes (k := k) I ((colourComplex y).obj F) := by
  have := isEquivalence_toSheafColours X.deRham
  exact supportedComplexes_chartComplex hO ((zeroColours_iff
    ((toSheafColours X.deRham).asEquivalence.counitIso.app F)).1 hF)

/-- **Coefficients of sheaves on a section** of an affine space are those of their values there. -/
theorem nonempty_colourCoefficient_iso_of_closed {f : S ⟶ X.p.obj y} {n r : ℕ}
    {x : Fin n → X.p.obj y} (hx : IsFreeExtension f x) (t : y ⟶ w)
    (ht : Function.Surjective (X.p.map t).hom) (m : σ ⟶ w) {v : Fin r → X.p.obj w}
    (hm : IsFreeExtension (X.p.map m) v) {g : S ⟶ X.p.obj σ} [IsIso g]
    (hg : f ≫ X.p.map t = g ≫ X.p.map m) {O : Set X.obj} (hO : ∀ (a : X.obj) (g : y ⟶ a),
      (RingHom.ker (X.p.map t).hom).map (X.p.map g).hom = ⊤ → a ∈ O) {χ : X.p.obj y}
    {χ₀ : X.p.obj σ} (hχ : (X.p.map t).hom χ = (X.p.map m).hom χ₀) :
    Nonempty ((zeroColours O).ι ⋙ colourCoefficient y f χ ≅
      (zeroColours O).ι ⋙ colourCoefficient σ g χ₀ ⋙ shiftFunctor _ (2 * r - 2 * n : ℤ)) := by
  let χ₁ : S := (inv g).hom χ₀
  have hχ₁ : (X.p.map t).hom (f.hom χ₁) = (X.p.map t).hom χ :=
    (congrArg (fun h => h.hom χ₁) hg).trans ((congrArg (fun h => (X.p.map m).hom (h.hom χ₀))
      (IsIso.inv_hom_id g)).trans hχ.symm)
  obtain ⟨i⟩ := nonempty_directImage_iso_of_closed hx t ht (hg ▸ hm.of_iso (asIso g).symm (.refl _)
    ((IsIso.inv_hom_id_assoc g _).trans (Category.comp_id _).symm)) hO
  obtain ⟨i₁⟩ := nonempty_exponentialTwist_iso_of_support (k := k) ht (ψ := χ - f.hom χ₁)
    ((map_sub _ _ _).trans (sub_eq_zero.2 hχ₁.symm))
  obtain ⟨i₂⟩ := nonempty_exponentialTwist_directImage f.hom χ₁
  obtain ⟨i₃⟩ := nonempty_exponentialTwist_directImage (f ≫ X.p.map t).hom χ₁
  obtain ⟨i₄⟩ := nonempty_colourCoefficient_iso_of_isFreeExtension m hm g χ₀
  let P := (zeroColours (T := X) O).ι ⋙ colourComplex y
  let L := (supportedComplexes (k := k) (RingHom.ker (X.p.map t).hom)).lift P fun F =>
    supportedComplexes_colourComplex hO F.property
  let i₅ : P ⋙ exponentialTwist (χ - f.hom χ₁) ≅ P := Functor.isoWhiskerLeft L i₁
  let i₆ : P ⋙ exponentialTwist χ ≅ P ⋙ exponentialTwist (f.hom χ₁) := Functor.isoWhiskerLeft P
    (eqToIso (congrArg exponentialTwist (sub_add_cancel χ (f.hom χ₁)).symm) ≪≫
      (exponentialTwistAdd _ _).symm) ≪≫ Functor.isoWhiskerRight i₅ (exponentialTwist (f.hom χ₁))
  let Q := (zeroColours (T := X) O).ι ⋙ colourComplex w
  let D := shiftFunctor (DerivedCategory (ModuleCat.{u} (differentialOperators k S)))
    (2 * r - 2 * n : ℤ)
  have e : colourCoefficient w (f ≫ X.p.map t) ((f ≫ X.p.map t).hom χ₁) =
      colourCoefficient w (g ≫ X.p.map m) (X.p.map m χ₀) :=
    congrArg₂ (colourCoefficient w) hg (hχ₁.trans hχ)
  exact ⟨Functor.isoWhiskerRight i₆ (directImage f.hom) ≪≫ Functor.isoWhiskerLeft P i₂ ≪≫
    Functor.isoWhiskerRight i (exponentialTwist χ₁) ≪≫
    Functor.isoWhiskerLeft (Q ⋙ directImage (f ≫ X.p.map t).hom)
      ((exponentialTwist χ₁).commShiftIso (2 * r - 2 * n : ℤ)) ≪≫
    Functor.isoWhiskerLeft Q (Functor.isoWhiskerRight i₃.symm D) ≪≫
    Functor.isoWhiskerLeft (zeroColours (T := X) O).ι
      (Functor.isoWhiskerRight (eqToIso e ≪≫ i₄.symm) D)⟩

end Values

section Families

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {T₁ T₂ B : ClassicalPrestack k} {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory} {g : (fiberProduct τ₁ b).obj}
  {z : (fiberProduct τ₂ b).obj} {w σ : (fiberProduct τ₁ τ₂).obj} [Algebra.Smooth k (T₁.p.obj g.fst)]
  [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj w)]
  [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj σ)]

/-- **Coefficients of sheaves on pairs** that live at one second point `σ` over each first one. -/
theorem FamilyProduct.nonempty_colourCoefficient_iso (c : FamilyProduct g z)
    [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj c.pair)] {n r : ℕ} {x : Fin n → T₂.p.obj z.fst}
    (hx : IsFreeExtension (fromBase (fiberProductSnd τ₂ b) z) x) (t : c.pair ⟶ w)
    (ht : Function.Surjective ((fiberProduct τ₁ τ₂).p.map t).hom) (m : σ ⟶ w)
    {v : Fin r → (fiberProduct τ₁ τ₂).p.obj w}
    (hm : IsFreeExtension ((fiberProduct τ₁ τ₂).p.map m) v)
    {h : T₁.p.obj g.fst ⟶ (fiberProduct τ₁ τ₂).p.obj σ} [IsIso h]
    (hh : c.fromLeft ≫ (fiberProduct τ₁ τ₂).p.map t = h ≫ (fiberProduct τ₁ τ₂).p.map m)
    {O : Set (fiberProduct τ₁ τ₂).obj} (hO : ∀ (a : (fiberProduct τ₁ τ₂).obj) (g : c.pair ⟶ a),
      (RingHom.ker ((fiberProduct τ₁ τ₂).p.map t).hom).map ((fiberProduct τ₁ τ₂).p.map g).hom = ⊤ →
        a ∈ O) {ψ : T₂.p.obj z.fst} {ψ₀ : (fiberProduct τ₁ τ₂).p.obj σ}
    (hψ : ((fiberProduct τ₁ τ₂).p.map t).hom (c.fromRight.hom ψ) =
      ((fiberProduct τ₁ τ₂).p.map m).hom ψ₀) :
    Nonempty ((zeroColours O).ι ⋙ colourCoefficient c.pair c.fromLeft (c.fromRight ψ) ≅
      (zeroColours O).ι ⋙ colourCoefficient σ h ψ₀ ⋙ shiftFunctor _ (2 * r - 2 * n : ℤ)) :=
  nonempty_colourCoefficient_iso_of_closed (X := fiberProduct τ₁ τ₂) (S := T₁.p.obj g.fst)
    (f := c.fromLeft) (x := fun i => c.fromRight (x i)) (hx.of_isPushout c.isPushout) t ht m hm hh
    hO hψ

end Families

end SatakeTheory.MainEquivalence

end
