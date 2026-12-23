import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.CharacterSheaves
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LineFamilies
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.UniversalChart
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TensorTwist
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TwistedConstants

/-!
# The exponential is a character sheaf

Crystals on the spectrum of a smooth algebra are complexes of modules over its operators, and the
product with the exponential of a function is the twist by the function.  So the exponentials of
functions multiply when the functions are added, and the exponential of a coordinate has no maps to
constant crystals.

## Main definitions and results

* `SatakeTheory.MainEquivalence.spectrumComplex`: crystals on a spectrum as complexes.
* `SatakeTheory.MainEquivalence.isCharacterSheaf`: the exponential is a character sheaf.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite DerivedGeometry InfinityCat LanglandsSpectral
  Simplicial
open DerivedGeometry.ClassicalPrestack (affineLine base deRhamMap ofFunctor toFinal)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsStatement (IsExponentialCrystal lineValue lineValue_eq)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

/-- The universal point of a spectrum. -/
abbrev spectrumPoint (A : CommAlgCat.{u} k) : (ofFunctor (coyoneda.obj (op A))).obj := ⟨A, 𝟙 A⟩

/-- The universal point of a spectrum maps to each point in exactly one way. -/
theorem nonempty_unique_hom (A : CommAlgCat.{u} k) (x : (ofFunctor (coyoneda.obj (op A))).obj) :
    Nonempty (Unique (spectrumPoint A ⟶ x)) :=
  let f : A ⟶ x.1 := x.2
  ⟨⟨⟨⟨f, Category.id_comp f⟩⟩, fun g => Subtype.ext ((Category.id_comp g.1).symm.trans g.2)⟩⟩

instance (A : CommAlgCat.{u} k) [h : Algebra.Smooth k A] :
    Algebra.Smooth k ((ofFunctor (coyoneda.obj (op A))).p.obj (spectrumPoint A)) := h

/-- The value of a function at the universal point. -/
theorem lineValue_functionMap {A : CommAlgCat.{u} k} (a : A) :
    lineValue (functionMap a) (spectrumPoint A) = a :=
  lineValue_eq _ rfl

variable [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (A : CommAlgCat.{u} k) [Algebra.Smooth k A]

/-- Crystals on the spectrum of a smooth algebra as complexes of modules over the operators. -/
def spectrumComplex : sheafColours (ofFunctor (coyoneda.obj (op A))).deRham ⥤
    DerivedCategory (ModuleCat.{u} (differentialOperators k A)) :=
  let τ : StableHomotopy (isStableCategory_qcoh (ofFunctor (coyoneda.obj (op A))).deRham) ⥤
      sheafColours (ofFunctor (coyoneda.obj (op A))).deRham := toSheafColours _
  have : τ.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  τ.inv ⋙ chartComplex (spectrumPoint A)

instance : (spectrumComplex A).IsEquivalence := by
  let τ : StableHomotopy (isStableCategory_qcoh (ofFunctor (coyoneda.obj (op A))).deRham) ⥤
      sheafColours (ofFunctor (coyoneda.obj (op A))).deRham := toSheafColours _
  have : τ.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  have := isEquivalence_chartComplex (nonempty_unique_hom A)
  exact inferInstanceAs (τ.inv ⋙ chartComplex (spectrumPoint A)).IsEquivalence

variable {A} {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e)

include he in
/-- **Products with the exponential of a function** are twists. -/
theorem nonempty_spectrumComplex_iso (a : A)
    (F : sheafColours (ofFunctor (coyoneda.obj (op A))).deRham) :
    Nonempty ((spectrumComplex A).obj (lineColour (functionMap a) e ⊗ F) ≅
      (exponentialTwist a).obj ((spectrumComplex A).obj F)) := by
  let τ : StableHomotopy (isStableCategory_qcoh (ofFunctor (coyoneda.obj (op A))).deRham) ⥤
      sheafColours (ofFunctor (coyoneda.obj (op A))).deRham := toSheafColours _
  have : τ.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  let c := τ.asEquivalence.counitIso
  have h := nonempty_tensorTwist_obj_iso he (functionMap a) (spectrumPoint A)
    (F := τ.inv.obj F) (F' := τ.inv.obj (lineColour (functionMap a) e ⊗ F))
    (c.app _ ≪≫ whiskerLeftIso _ (c.app F).symm)
  rwa [lineValue_functionMap] at h

variable (A) in
/-- Constant crystals are inverse images of complexes over the ground field. -/
theorem exists_spectrumComplex_iso (N : sheafColours (base k).deRham) :
    ∃ V, Nonempty ((spectrumComplex A).obj ((colourPullback (deRhamMap (toFinal _))).obj N) ≅
      (derivedPullback (Algebra.ofId k A)).obj V) := by
  let X := ofFunctor (coyoneda.obj (op A))
  let τ : StableHomotopy (isStableCategory_qcoh X.deRham) ⥤ sheafColours X.deRham :=
    toSheafColours _
  let σ : StableHomotopy (isStableCategory_qcoh (base k).deRham) ⥤ sheafColours (base k).deRham :=
    toSheafColours _
  have : τ.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  have : σ.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  let y : (base k).obj := CommAlgCat.of k k
  have : Algebra.Smooth k ((base k).p.obj y) := inferInstanceAs (Algebra.Smooth k k)
  let φ : (base k).p.obj y ⟶ X.p.obj (spectrumPoint A) := CommAlgCat.ofHom (Algebra.ofId k A)
  let g : y ⟶ (toFinal X).obj (spectrumPoint A) := φ
  have : (base k).p.IsHomLift φ g := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) φ
  obtain ⟨i⟩ := nonempty_hoPull_chartComplex_iso (toFinal X) g (φ := φ)
  let j : hoPull (deRhamMap (toFinal X)) ⋙ τ ≅ σ ⋙ colourPullback (deRhamMap (toFinal X)) :=
    toSheafColoursIso _
  let N' := σ.objPreimage N
  exact ⟨(chartComplex y).obj N', ⟨(chartComplex (spectrumPoint A)).mapIso (τ.preimageIso
    (τ.asEquivalence.counitIso.app _ ≪≫ (colourPullback _).mapIso (σ.objObjPreimageIso N).symm ≪≫
      (j.app N').symm)) ≪≫ i.app N'⟩⟩

omit [Algebra.Smooth k A] in
variable (k A) in
/-- The twist by zero. -/
theorem nonempty_exponentialTwist_zero : Nonempty (exponentialTwist (k := k) (0 : A) ≅ 𝟭 _) := by
  let i := exponentialTwistAdd (k := k) (0 : A) 0
  rw [add_zero] at i
  exact ⟨Functor.fullyFaithfulCancelRight (exponentialTwist (k := k) (0 : A)) i⟩

include he

/-- The exponential of zero. -/
theorem nonempty_lineColour_zero : Nonempty (lineColour (functionMap (0 : A)) e ≅ 𝟙_ _) := by
  obtain ⟨i⟩ := nonempty_spectrumComplex_iso he (0 : A) (𝟙_ _)
  obtain ⟨j⟩ := nonempty_exponentialTwist_zero k A
  exact ⟨(ρ_ _).symm ≪≫ (spectrumComplex A).preimageIso (i ≪≫ j.app _)⟩

/-- The exponential of a sum. -/
theorem nonempty_lineColour_add (a a' : A) : Nonempty (lineColour (functionMap (a + a')) e ≅
    lineColour (functionMap a) e ⊗ lineColour (functionMap a') e) := by
  obtain ⟨i⟩ := nonempty_spectrumComplex_iso he (a' + a) (𝟙_ _)
  obtain ⟨i₁⟩ := nonempty_spectrumComplex_iso he a (lineColour (functionMap a') e ⊗ 𝟙_ _)
  obtain ⟨i₂⟩ := nonempty_spectrumComplex_iso he a' (𝟙_ _)
  rw [add_comm]
  exact ⟨(ρ_ _).symm ≪≫ (spectrumComplex A).preimageIso (i ≪≫
    (exponentialTwistAdd a' a).symm.app _ ≪≫ (exponentialTwist a).mapIso i₂.symm ≪≫ i₁.symm) ≪≫
      whiskerLeftIso _ (ρ_ _)⟩

/-- **The exponential of a coordinate** has no maps to constant crystals. -/
theorem subsingleton_lineColour_hom {D : Derivation k A A} (hD : ∀ a, ∃ n, D^[n] a = 0) {x : A}
    (hx : D x = 1) (N : sheafColours (base k).deRham) :
    Subsingleton (lineColour (functionMap x) e ⟶
      (colourPullback (deRhamMap (toFinal _))).obj N) := by
  let p : k →ₐ[k] A := Algebra.ofId k A
  obtain ⟨V, ⟨i⟩⟩ := exists_spectrumComplex_iso A (𝟙_ _)
  obtain ⟨W, ⟨j⟩⟩ := exists_spectrumComplex_iso A N
  obtain ⟨t⟩ := nonempty_spectrumComplex_iso he x (𝟙_ _)
  obtain ⟨z⟩ := nonempty_exponentialTwist_zero k A
  let s : exponentialTwist (k := k) x ⋙ exponentialTwist (-x) ≅ 𝟭 _ :=
    exponentialTwistAdd x (-x) ≪≫ eqToIso (congrArg exponentialTwist (add_neg_cancel x)) ≪≫ z
  have h0 : IsZero ((directImage p).obj ((exponentialTwist (-x)).obj
      ((derivedPullback p).obj W))) :=
    isZero_directImage_exponentialTwist_derivedPullback (D := D)
      ((RingHom.flat_algebraMap_iff).2 inferInstance) hD (fun r => D.map_algebraMap r) (c := -1)
      (neg_ne_zero.2 one_ne_zero) (by rw [map_neg, hx, map_neg, map_one]) W
  let E := spectrumComplex A ⋙ exponentialTwist (-x)
  let a : E.obj (lineColour (functionMap x) e) ≅ (derivedPullback p).obj V :=
    E.mapIso (ρ_ _).symm ≪≫ (exponentialTwist (-x)).mapIso t ≪≫ s.app _ ≪≫
      (spectrumComplex A).mapIso (Functor.Monoidal.εIso _) ≪≫ i
  let b := (exponentialTwist (-x)).mapIso j
  refine ⟨fun f g => E.map_injective ?_⟩
  have h : a.inv ≫ E.map f ≫ b.hom = a.inv ≫ E.map g ≫ b.hom :=
    ((directImageAdjunction p).homEquiv _ _).injective (h0.eq_of_tgt _ _)
  rwa [cancel_epi, cancel_mono] at h

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
open Polynomial in
/-- **The exponential is a character sheaf.** -/
theorem isCharacterSheaf : IsCharacterSheaf ((toSheafColours _).obj (SSet.hoObj e)) := by
  have : ∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    fun R _ _ => (DerivedCategory.nonempty_hasDerivedCategory _).some
  have key {B : Type u} [CommRing B] [Algebra k B] (A : CommAlgCat.{u} k) (f : B →ₐ[k] A) (b : B) :
      (colourPullback (deRhamMap (spectrumMap f))).obj
        (lineColour (functionMap (A := .of k B) b) e) = lineColour (functionMap (A := A) (f b)) e :=
    (colourPullback_deRhamMap_obj _ _ _).trans
      (congrArg (lineColour · e) (spectrumMap_comp_functionMap f b))
  refine ⟨fun A => ?_, fun {A} a a' => ?_, fun N => ?_⟩
  · have : Algebra.Smooth k (CommAlgCat.of k k) := inferInstanceAs (Algebra.Smooth k k)
    obtain ⟨i⟩ := nonempty_lineColour_zero (A := .of k k) he
    have h := key A (Algebra.ofId k A) 0
    rw [map_zero] at h
    exact ⟨eqToIso h.symm ≪≫ (colourPullback _).mapIso i ≪≫ (Functor.Monoidal.εIso _).symm⟩
  · let B : CommAlgCat.{u} k := .of k (MvPolynomial (Fin 2) k)
    have : Algebra.Smooth k B := ⟨inferInstance, inferInstance⟩
    let f : MvPolynomial (Fin 2) k →ₐ[k] A := MvPolynomial.aeval ![a, a']
    let x : MvPolynomial (Fin 2) k := .X 0
    let y : MvPolynomial (Fin 2) k := .X 1
    obtain ⟨i⟩ := nonempty_lineColour_add (A := B) he x y
    have h₁ := key A f x
    have h₂ := key A f y
    have h₃ := key A f (x + y)
    rw [map_add] at h₃
    have hx : f x = a := by simp [f, x]
    have hy : f y = a' := by simp [f, y]
    rw [hx] at h₁ h₃
    rw [hy] at h₂ h₃
    exact ⟨eqToIso h₃.symm ≪≫ (colourPullback _).mapIso i ≪≫ (Functor.Monoidal.μIso _ _ _).symm ≪≫
      (eqToIso h₁ ⊗ᵢ eqToIso h₂)⟩
  · have h : deRhamMap (ofLine k) ≫ deRhamMap (functionMap (A := .of k k[X]) X) = 𝟙 _ :=
      (LanglandsTheory.deRhamMap_comp_eq _ _).trans (congrArg deRhamMap ofLine_comp_functionMap)
    obtain ⟨i, -⟩ := exists_colourPullback_id h
    let u := colourPullback (deRhamMap (functionMap (A := .of k k[X]) X))
    have : u.Faithful := .of_comp_iso i
    have : Algebra.Smooth k (CommAlgCat.of k k[X]) := ⟨inferInstance, inferInstance⟩
    have := subsingleton_lineColour_hom (A := .of k k[X]) he (D := derivative')
      (fun q => ⟨_, iterate_derivative_eq_zero (Nat.lt_succ_self q.natDegree)⟩) derivative_X N
    have h' : u.obj ((colourPullback (deRhamMap (toFinal _))).obj N) =
        (colourPullback (deRhamMap (toFinal _))).obj N := colourPullback_deRhamMap_obj _ _ _
    refine ⟨fun f g => u.map_injective ?_⟩
    have h := Subsingleton.elim (u.map f ≫ eqToHom h') (u.map g ≫ eqToHom h')
    rwa [cancel_mono] at h

end SatakeTheory.MainEquivalence

end
