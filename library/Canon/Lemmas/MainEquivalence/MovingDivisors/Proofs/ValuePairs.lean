import Canon.Lemmas.LanglandsSpectral.HK.Proofs.FiniteSlice
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.TwistedProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.UniversalPairs

/-!
# Pairs with a value of a point

Let `τ₁` and `τ₂` be prestacks over `B`, let `b` be a point of `B` over `S`, and let `z` be a point
of `τ₂` over an algebra over `S` whose image is `b`. The pairs of a point of `τ₁` over `b` and a
value of `z` are a base change of the points of `τ₁` over `b`.

## Main results

* `SatakeTheory.MainEquivalence.isPullback_pairsWithMap`
* `SatakeTheory.MainEquivalence.existsUnique_pairsWith`
-/

noncomputable section

universe u

open CategoryTheory Opposite LanglandsSpectral SatakeTheory.CoarseFunctor
open LanglandsTheory.Hecke (pairTransformation)
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

/-- Composites with the inverse of a side of a square. -/
theorem comp_inv_eq_of_square {C : Type*} [Category* C] {a b c d e v : C} {i : a ⟶ b} {j : b ⟶ c}
    {l : c ⟶ v} {f : d ⟶ v} (hf : IsIso f) {w : e ≅ c} {t : e ⟶ d} (h : t ≫ f = w.hom ≫ l) :
    (i ≫ j ≫ l) ≫ inv f = (i ≫ j ≫ w.inv) ≫ t := by
  simp [← (Iso.inv_comp_eq w).2 h]

variable {k : Type u} [CommRing k]

/-- Points under a point are values of it. -/
theorem exists_pointsTo_iso {Q : ClassicalPrestack k} {z y : Q.obj} (m : z ⟶ y)
    {R : CommAlgCat.{u} k} (e : Q.p.obj y = R) :
    ∃ θ : (pointsTo z).obj ⟨R, Q.p.map m ≫ eqToHom e⟩ ≅ y, Q.p.IsHomLift (𝟙 R) θ.hom := by
  subst e
  let v : (coyoneda.obj (op (Q.p.obj z))).Elements := ⟨_, Q.p.map m ≫ 𝟙 _⟩
  have h : Q.p.IsHomLift (Q.p.map m ≫ 𝟙 _) (pointLiftHom z v) :=
    (Q.exists_lift z v.2).choose_spec.choose_spec
  have e := IsHomLift.codomain_eq Q.p (Q.p.map m ≫ 𝟙 _) (pointLiftHom z v)
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := Q.existsUnique_factor (pointLiftHom z v) m (eqToHom e) (by
    rw [IsHomLift.fac' Q.p (Q.p.map m ≫ 𝟙 _) (pointLiftHom z v)]
    simp)
  have h' : Q.p.IsHomLift (𝟙 (Q.p.obj y)) χ := IsHomLift.of_fac' _ _ _ e rfl (by simp [hχ])
  exact ⟨@asIso _ _ _ _ χ (LanglandsTheory.BunPicard.isIso_of_isHomLift_id Q χ (R := Q.p.obj y)), h'⟩

section Points

variable {X : ClassicalPrestack k} {S : CommAlgCat.{u} k}
  (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) (x : X.obj)

/-- The universal point of an affine scheme maps to the images of points over it. -/
theorem exists_basePoint_hom :
    ∃ m : basePoint S ⟶ q.obj x, (affineBase S).p.IsHomLift (fromBase q x) m := by
  let f : S ⟶ (q.obj x).1 := (q.obj x).2
  refine ⟨⟨f, Category.id_comp f⟩, IsHomLift.of_fac' _ _ _ rfl (q.w_obj x) ?_⟩
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans
    (Category.comp_id f))).symm

/-- The algebra of a point over the base, from the spectrum of this algebra. -/
theorem fromBase_pointsTo : fromBase ((pointsTo x).comp q) (basePoint (X.p.obj x)) = fromBase q x :=
  (congrArg (fun G : (affineBase (X.p.obj x)).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory =>
    fromBase G (basePoint (X.p.obj x))) (pointsTo_comp_eq x q)).trans
      ((Category.comp_id _).trans (Category.comp_id (fromBase q x)))

end Points

variable {S : CommAlgCat.{u} k} {T₁ T₂ B : ClassicalPrestack k}
  (τ₁ : T₁.toBasedCategory ⥤ᵇ B.toBasedCategory) {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory} (z : (fiberProduct τ₂ b).obj)

/-- The values of a point over the base. -/
def valuesOf : (affineBase (T₂.p.obj z.fst)).toBasedCategory ⥤ᵇ
    (fiberProduct τ₂ b).toBasedCategory :=
  pointsTo z

/-- The map of the spectrum of the algebra of a point to the base. -/
abbrev spectrumToBase : (affineBase (T₂.p.obj z.fst)).toBasedCategory ⥤ᵇ
    (affineBase S).toBasedCategory :=
  (valuesOf z).comp (fiberProductSnd τ₂ b)

/-- The pairs of a point of the first type and a value of `z` over the same point of the base. -/
abbrev pairsWith : ClassicalPrestack k :=
  fiberProduct τ₁ ((spectrumToBase z).comp b)

/-- These pairs as pairs of points with the same image. -/
def pairsWithMap : (pairsWith τ₁ z).toBasedCategory ⥤ᵇ (fiberProduct τ₁ τ₂).toBasedCategory :=
  twistedProductMap τ₁ (G := τ₂) (H := (valuesOf z).comp (fiberProductFst τ₂ b))
    (BasedCategory.whiskerLeft (valuesOf z) (invTransformation (pairTransformation τ₂ b)))

variable {τ₁ z}

/-- The square of pairs with a value of `z` and all pairs. -/
theorem isPullback_pairsWithMap :
    IsPullback (DerivedGeometry.Prestack.Hom.points (deRhamMap (pairsWithMap τ₁ z)))
      (DerivedGeometry.Prestack.Hom.points
        (deRhamMap (fiberProductSnd τ₁ ((spectrumToBase z).comp b))))
      (DerivedGeometry.Prestack.Hom.points (deRhamMap (fiberProductSnd τ₁ τ₂)))
      (DerivedGeometry.Prestack.Hom.points
        (deRhamMap ((valuesOf z).comp (fiberProductFst τ₂ b)))) :=
  isPullback_points_deRhamMap (isPullback_pointsMap_twistedProductMap τ₁ _) rfl

variable (y : (fiberProduct (fiberProductSnd τ₁ b) (fiberProductSnd τ₂ b)).obj) (m' : z ⟶ y.snd)

/-- The function of a pair on the spectrum of the algebra of `z`. -/
abbrev valueAlgebra : T₂.p.obj z.fst ⟶ T₁.p.obj y.fst.fst :=
  (fiberProduct τ₂ b).p.map m' ≫ eqToHom y.base_eq

/-- The second point of a pair under `z` is a value of `z`. -/
def valueIso : (valuesOf z).obj ⟨_, valueAlgebra y m'⟩ ≅ y.snd :=
  (exists_pointsTo_iso m' y.base_eq).choose

/-- The pair with this value. -/
def pairWith : (pairsWith τ₁ z).obj where
  fst := y.fst.fst
  snd := ⟨_, valueAlgebra y m'⟩
  iso := y.fst.iso ≪≫ b.mapIso y.iso ≪≫
    (b.mapIso ((fiberProductSnd τ₂ b).mapIso (valueIso y m'))).symm
  isHomLift := isHomLift_trans_symm _ _ _ y.fst.isHomLift (isHomLift_map b y.isHomLift)
    (isHomLift_map b (isHomLift_map (fiberProductSnd τ₂ b)
      (exists_pointsTo_iso m' y.base_eq).choose_spec)) rfl

/-- The point over the base under the pair. -/
def toPairWith : y.fst ⟶ (fiberProductMap τ₁ b (spectrumToBase z)).obj (pairWith y m') where
  fst := 𝟙 _
  snd := y.iso.hom ≫ ((fiberProductSnd τ₂ b).mapIso (valueIso y m')).inv
  w := (congrArg (· ≫ _) (τ₁.map_id _)).trans ((Category.id_comp _).trans
    (congrArg (y.fst.iso.hom ≫ ·) (b.map_comp _ _).symm))

/-- The pair is the given one. -/
def pairsOverTo : (pairsOver τ₁ τ₂ b).obj y ⟶ (pairsWithMap τ₁ z).obj (pairWith y m') where
  fst := 𝟙 _
  snd := (fiberProductFst τ₂ b).map (valueIso y m').inv
  w := (congrArg (· ≫ _) (τ₁.map_id _)).trans ((Category.id_comp _).trans
    (comp_inv_eq_of_square (isIso_transformation_app (pairTransformation τ₂ b) _)
      (valueIso y m').inv.w))

/-- **The pair with a value is universal** under a point over the base if the algebras form a
pushout. -/
theorem existsUnique_pairsWith {g : (fiberProduct τ₁ b).obj} (m : g ⟶ y.fst)
    (h : IsPushout (fromBase (fiberProductSnd τ₁ b) g) (fromBase (fiberProductSnd τ₂ b) z)
      ((fiberProduct τ₁ b).p.map m) (valueAlgebra y m')) (c : (pairsWith τ₁ z).obj)
    (u : g ⟶ (fiberProductMap τ₁ b (spectrumToBase z)).obj c) : ∃! χ : pairWith y m' ⟶ c,
      (m ≫ toPairWith y m') ≫ (fiberProductMap τ₁ b (spectrumToBase z)).map χ = u := by
  have hμ : (affineBase S).p.IsHomLift ((fiberProduct τ₁ b).p.map (m ≫ toPairWith y m'))
    (m ≫ toPairWith y m').snd := FiberProductPoint.isHomLift_snd (m ≫ toPairWith y m')
  have e : (fiberProduct τ₁ b).p.map (m ≫ toPairWith y m') = (fiberProduct τ₁ b).p.map m :=
    congrArg T₁.p.map (Category.comp_id m.fst)
  rw [e] at hμ
  have w := ((fiberProductSnd τ₁ b).w_obj g).symm
  exact existsUnique_fiberProductMap (m ≫ toPairWith y m')
    (existsUnique_map_affineBase (pointsTo_comp_eq z (fiberProductSnd τ₂ b)) _
      (h.of_iso (Iso.refl _) (eqToIso w) (Iso.refl _) (Iso.refl _)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans _ w)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (@IsHomLift.fac _ _ _ _ _ _ _ _ _ _ _ hμ))
        ((Category.comp_id _).trans (Category.id_comp _).symm))) c u

end SatakeTheory.MainEquivalence

end
