import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ExponentialCrystalExists
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ExponentialProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ImageComplexes
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.ValueImages

/-!
# Coefficients of images

Let `τ₁` and `τ₂` be prestacks over `B`, let `b` be a point of `B` over `S`, and let `z` be a point
of `τ₂` over a polynomial algebra over `S` whose image is `b`. The coefficient along `z` of the
image of a sheaf `N` on pairs of points with the same image is the image of a sheaf on the points of
`τ₁` over `b`. The complex of this sheaf at a smooth point `g` is the coefficient of `N` along the
pairs of `g` and a value of `z`.

## Main results

* `SatakeTheory.MainEquivalence.exists_partialCoefficient`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial LanglandsSpectral
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open BunUnipotent (IsFreeExtension)
open LanglandsStatement (IsExponentialCrystal lineValue lineValue_eq)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- Nine functors in a diagram of six squares. -/
theorem nonempty_chain_iso {C₁ C₂ C₃ C₄ C₅ C₆ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* C₄] [Category* C₅] [Category* C₆] [Category* D₁] [Category* D₂]
    {R : C₁ ⥤ C₂} {v : C₂ ⥤ C₃} {c : C₃ ⥤ D₁} {c' : C₂ ⥤ D₁} {t : D₁ ⥤ D₁} {d : D₁ ⥤ D₂}
    {j : C₁ ⥤ C₄} {L : C₄ ⥤ C₃} {K : C₃ ⥤ C₃} {K' : C₄ ⥤ C₄} {T : C₄ ⥤ C₅} {T' : C₃ ⥤ C₆}
    {R' : C₅ ⥤ C₆} {s : C₆ ⥤ D₂} (i₁ : R ⋙ v ≅ j ⋙ L) (i₂ : K' ⋙ L ≅ L ⋙ K)
    (i₃ : T' ⋙ s ≅ c ⋙ d) (i₄ : K ⋙ c ≅ c ⋙ t) (i₅ : v ⋙ c ≅ c') (i₆ : T ⋙ R' ≅ L ⋙ T') :
    Nonempty (R ⋙ c' ⋙ t ⋙ d ≅ (j ⋙ K' ⋙ T) ⋙ R' ⋙ s) :=
  ⟨Functor.isoWhiskerLeft R (Functor.isoWhiskerRight i₅.symm (t ⋙ d)) ≪≫
    Functor.isoWhiskerRight i₁ (c ⋙ t ⋙ d) ≪≫
    Functor.isoWhiskerLeft (j ⋙ L) (Functor.isoWhiskerRight i₄.symm d) ≪≫
    Functor.isoWhiskerLeft (j ⋙ L ⋙ K) i₃.symm ≪≫
    Functor.isoWhiskerLeft j (Functor.isoWhiskerRight i₂.symm (T' ⋙ s)) ≪≫
    Functor.isoWhiskerLeft (j ⋙ K') (Functor.isoWhiskerRight i₆.symm s)⟩

/-- Seven functors in a diagram of three squares. -/
theorem nonempty_short_chain_iso {C₁ C₂ C₃ D₁ D₂ : Type*} [Category* C₁] [Category* C₂]
    [Category* C₃] [Category* D₁] [Category* D₂] {j : C₁ ⥤ C₂} {K : C₂ ⥤ C₂} {T : C₂ ⥤ C₃}
    {c : C₃ ⥤ D₁} {c' : C₂ ⥤ D₂} {d : D₂ ⥤ D₁} {t p : D₂ ⥤ D₂} {c₁ : C₁ ⥤ D₂}
    (i₁ : T ⋙ c ≅ c' ⋙ d) (i₂ : K ⋙ c' ≅ c' ⋙ t) (i₃ : j ⋙ c' ≅ c₁ ⋙ p) (i₄ : p ≅ 𝟭 D₂) :
    Nonempty ((j ⋙ K ⋙ T) ⋙ c ≅ c₁ ⋙ t ⋙ d) :=
  ⟨Functor.isoWhiskerLeft (j ⋙ K) i₁ ≪≫ Functor.isoWhiskerLeft j (Functor.isoWhiskerRight i₂ d) ≪≫
    Functor.isoWhiskerRight (i₃ ≪≫ Functor.isoWhiskerLeft c₁ i₄) (t ⋙ d)⟩

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  {τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}

section Values

variable {z : (fiberProduct τ₂ b).obj}

/-- The complex at a point is that of the values of the point. -/
theorem nonempty_valuesOf_colourComplex_iso [Algebra.Smooth k (T₂.p.obj z.fst)] :
    Nonempty (colourPullback (deRhamMap ((valuesOf z).comp (fiberProductFst τ₂ b))) ⋙
      colourComplex (basePoint (T₂.p.obj z.fst)) ≅ colourComplex z.fst) := by
  let v : (coyoneda.obj (op ((fiberProduct τ₂ b).p.obj z))).Elements := ⟨_, 𝟙 _⟩
  let φ : T₂.p.obj z.fst ⟶ (affineBase (T₂.p.obj z.fst)).p.obj (basePoint (T₂.p.obj z.fst)) := 𝟙 _
  let m : z.fst ⟶ ((valuesOf z).comp (fiberProductFst τ₂ b)).obj (basePoint (T₂.p.obj z.fst)) :=
    (fiberProductFst τ₂ b).map (pointLiftHom z v)
  have : (fiberProduct τ₂ b).p.IsHomLift v.2 (pointLiftHom z v) :=
    ((fiberProduct τ₂ b).exists_lift z v.2).choose_spec.choose_spec
  have : T₂.p.IsHomLift φ m := (fiberProductFst τ₂ b).preserves_isHomLift v.2 (pointLiftHom z v)
  obtain ⟨i⟩ := nonempty_colourPullback_colourComplex_iso _ m (φ := φ)
  obtain ⟨j⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k (T₂.p.obj z.fst))).nonempty_id_iso
  exact ⟨i ≪≫ Functor.isoWhiskerLeft (colourComplex z.fst) j⟩

variable (τ₁) in
omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- The exponential of a function of the value, on pairs with a value of `z`. -/
abbrev valueExponential (ψ : T₂.p.obj z.fst)
    (e : (DerivedGeometry.Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :
    sheafColours (pairsWith τ₁ z).deRham :=
  (colourPullback (deRhamMap (fiberProductSnd τ₁ ((spectrumToBase z).comp b)))).obj
    (lineColour (functionMap ψ) e)

variable {n : ℕ} {x : Fin n → T₂.p.obj z.fst}
  (hx : IsFreeExtension (fromBase (fiberProductSnd τ₂ b) z) x)
  {e : (DerivedGeometry.Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsExponentialCrystal e) (ψ : T₂.p.obj z.fst)
  {T : sheafColours (pairsWith τ₁ z).deRham ⥤ sheafColours (fiberProduct τ₁ b).deRham}
  (hT : colourPullback (deRhamMap (fiberProductMap τ₁ b (spectrumToBase z))) ⊣ T)

include hx he hT

/-- The coefficient of an image. -/
theorem nonempty_image_coefficient_iso [Algebra.Smooth k S] [Algebra.Smooth k (T₂.p.obj z.fst)]
    (h₂ : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ₁ τ₂)))
    (hb : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ₁ b)))
    {R : sheafColours (fiberProduct τ₁ τ₂).deRham ⥤ sheafColours T₂.deRham}
    (hR : R ⊣ colourPullback (deRhamMap (fiberProductSnd τ₁ τ₂)))
    {R' : sheafColours (fiberProduct τ₁ b).deRham ⥤ sheafColours (affineBase S).deRham}
    (hR' : R' ⊣ colourPullback (deRhamMap (fiberProductSnd τ₁ b))) :
    Nonempty (R ⋙ colourCoefficient z.fst (fromBase (fiberProductSnd τ₂ b) z) ψ ≅
      (colourPullback (deRhamMap (pairsWithMap τ₁ z)) ⋙
        tensorLeft (valueExponential τ₁ ψ e) ⋙ T) ⋙ R' ⋙ colourComplex (basePoint S)) := by
  have := DerivedGeometry.quasicategory_dgAlgebra k
  let r := fiberProductSnd τ₁ ((spectrumToBase z).comp b)
  have hr : IsUniversallyLeftAdjointable (deRhamMap r) :=
    isUniversallyLeftAdjointable_fiberProductSnd hb (spectrumToBase z)
  have := isRightAdjoint_colourPullback (DerivedGeometry.isCoCartesianFamily_moduleFamilyProj k) hr
  let hL := Adjunction.ofIsRightAdjoint (colourPullback (deRhamMap r))
  obtain ⟨i₁⟩ := nonempty_leftAdjoint_comp_colourPullback_iso h₂
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_fiberProductSnd τ₁ τ₂))
      isPullback_pairsWithMap hR hL
  obtain ⟨i₂⟩ := nonempty_leftAdjoint_comp_tensorLeft_iso hr hL (lineColour (functionMap ψ) e)
  obtain ⟨m, hm⟩ := exists_basePoint_hom (spectrumToBase z) (basePoint (T₂.p.obj z.fst))
  rw [show fromBase (spectrumToBase z) (basePoint (T₂.p.obj z.fst)) = _ from
    fromBase_pointsTo (fiberProductSnd τ₂ b) z] at hm
  obtain ⟨T', ⟨hT'⟩, ⟨i₃⟩⟩ := exists_rightAdjoint_of_universal (e := spectrumToBase z)
    (nonempty_unique_hom _) (nonempty_unique_hom S) m (fromBase (fiberProductSnd τ₂ b) z)
      (hφ := hm)
  obtain ⟨i₄⟩ := nonempty_tensorLeft_functionMap_iso he ψ
  obtain ⟨i₅⟩ := nonempty_valuesOf_colourComplex_iso (z := z)
  obtain ⟨i₆⟩ := nonempty_directImage_comp_iso hx hb hT hT' hR' hL
  exact nonempty_chain_iso i₁ i₂.symm i₃ i₄ i₅ i₆

/-- The values of the coefficient. -/
theorem nonempty_partial_colourComplex_iso
    (y : (fiberProduct (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)).obj)
    {g : (fiberProduct τ₁ b).obj} (m : g ⟶ y.fst) (m' : z ⟶ y.snd)
    [Algebra.Smooth k ((fiberProduct τ₁ b).p.obj g)]
    [hy : Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj ((pairsOver τ₁ τ₂ b).obj y))]
    (h : IsPushout (fromBase (fiberProductSnd τ₁ b) g) (fromBase (fiberProductSnd τ₂ b) z)
      ((fiberProduct τ₁ b).p.map m) (valueAlgebra y m')) :
    Nonempty ((colourPullback (deRhamMap (pairsWithMap τ₁ z)) ⋙
        tensorLeft (valueExponential τ₁ ψ e) ⋙ T) ⋙ colourComplex g ≅
      colourCoefficient ((pairsOver τ₁ τ₂ b).obj y) ((fiberProduct τ₁ b).p.map m)
        (valueAlgebra y m' ψ)) := by
  have : Algebra.Smooth k ((pairsWith τ₁ z).p.obj (pairWith y m')) := hy
  have : Algebra.Smooth k (T₁.p.obj y.fst.fst) := hy
  obtain ⟨hl, hP, -⟩ := exists_directImage_pairsWith (τ₁ := τ₁) hx
  let r := fiberProductSnd τ₁ ((spectrumToBase z).comp b)
  let φ : (fiberProduct τ₁ b).p.obj g ⟶ (pairsWith τ₁ z).p.obj (pairWith y m') :=
    (fiberProduct τ₁ b).p.map m
  have hφ : (fiberProduct τ₁ b).p.IsHomLift φ (m ≫ toPairWith y m') := by
    have e : (fiberProduct τ₁ b).p.map (m ≫ toPairWith y m') = φ :=
      congrArg T₁.p.map (Category.comp_id m.fst)
    exact e ▸ .map _
  obtain ⟨i₁⟩ := nonempty_rightAdjoint_colourComplex_iso hl hP hT (m ≫ toPairWith y m') φ
    (existsUnique_pairsWith y m' m h)
  obtain ⟨i₂⟩ := nonempty_tensorLeft_colourComplex_iso he (r.comp (functionMap ψ)) (pairWith y m')
  have e₁ : lineValue (r.comp (functionMap ψ)) (pairWith y m') = valueAlgebra y m' ψ :=
    lineValue_eq _ rfl
  have e₂ : lineColour (r.comp (functionMap ψ)) e =
      (colourPullback (deRhamMap r)).obj (lineColour (functionMap ψ) e) :=
    Functor.congr_obj (colourPullback_comp (rfl : deRhamMap r ≫ deRhamMap (functionMap ψ) = _)) _
  rw [e₁, e₂] at i₂
  let φ' : (fiberProduct τ₁ τ₂).p.obj ((pairsOver τ₁ τ₂ b).obj y) ⟶
      (pairsWith τ₁ z).p.obj (pairWith y m') :=
    𝟙 (T₁.p.obj y.fst.fst)
  have hφ' : (fiberProduct τ₁ τ₂).p.IsHomLift φ' (pairsOverTo y m') := by
    have e : (fiberProduct τ₁ τ₂).p.map (pairsOverTo y m') = φ' := T₁.p.map_id y.fst.fst
    exact e ▸ .map _
  obtain ⟨i₃⟩ := nonempty_colourPullback_colourComplex_iso (pairsWithMap τ₁ z) (pairsOverTo y m')
    (φ := φ')
  obtain ⟨i₄⟩ := (isInverseImageAlong_derivedPullback
    (AlgHom.id k (T₁.p.obj y.fst.fst))).nonempty_id_iso
  exact nonempty_short_chain_iso i₁ i₂ i₃ i₄

end Values

/-- **Coefficients of images**: the coefficient of the image of a sheaf on pairs is the image of its
coefficient in the second variable. -/
theorem exists_partialCoefficient [Algebra.Smooth k S]
    (h₂ : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ₁ τ₂)))
    (hb : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ₁ b)))
    (z : (fiberProduct τ₂ b).obj) [Algebra.Smooth k (T₂.p.obj z.fst)] {n : ℕ}
    {x : Fin n → T₂.p.obj z.fst} (hx : IsFreeExtension (fromBase (fiberProductSnd τ₂ b) z) x)
    (ψ : T₂.p.obj z.fst) :
    ∃ M : sheafColours (fiberProduct τ₁ τ₂).deRham ⥤ sheafColours (fiberProduct τ₁ b).deRham,
      (∀ {R R'}, (R ⊣ colourPullback (deRhamMap (fiberProductSnd τ₁ τ₂))) →
        (R' ⊣ colourPullback (deRhamMap (fiberProductSnd τ₁ b))) →
          Nonempty (R ⋙ colourCoefficient z.fst (fromBase (fiberProductSnd τ₂ b) z) ψ ≅
            M ⋙ R' ⋙ colourComplex (basePoint S))) ∧
      ∀ (y : (fiberProduct (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)).obj)
        {g : (fiberProduct τ₁ b).obj} (m : g ⟶ y.fst) (m' : z ⟶ y.snd)
        [Algebra.Smooth k ((fiberProduct τ₁ b).p.obj g)]
        [Algebra.Smooth k ((fiberProduct τ₁ τ₂).p.obj ((pairsOver τ₁ τ₂ b).obj y))],
        IsPushout (fromBase (fiberProductSnd τ₁ b) g) (fromBase (fiberProductSnd τ₂ b) z)
          ((fiberProduct τ₁ b).p.map m) ((fiberProduct τ₂ b).p.map m' ≫ eqToHom y.base_eq) →
        Nonempty (M ⋙ colourComplex g ≅ colourCoefficient ((pairsOver τ₁ τ₂ b).obj y)
          ((fiberProduct τ₁ b).p.map m)
          (((fiberProduct τ₂ b).p.map m' ≫ eqToHom y.base_eq) ψ)) := by
  obtain ⟨e, he⟩ := LanglandsStatement.exists_isExponentialCrystal k
  obtain ⟨-, -, T, ⟨hT⟩⟩ := exists_directImage_pairsWith (τ₁ := τ₁) hx
  exact ⟨_, fun hR hR' => nonempty_image_coefficient_iso hx he ψ hT h₂ hb hR hR',
    fun y _ m m' _ _ h => nonempty_partial_colourComplex_iso hx he ψ hT y m m' h⟩

end SatakeTheory.MainEquivalence

end
