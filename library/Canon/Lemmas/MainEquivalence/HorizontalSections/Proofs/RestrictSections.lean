import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.LiftsAlongSquare
import Canon.Lemmas.LanglandsSpectral.SL.PathsComparison
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RestrictionBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.RelativeSections
import Canon.Lemmas.LanglandsSpectral.SL.SectionDescent

/-!
# Restriction of relative sections to another family

Let `z' : Γ' ⟶ K'` be a family over `s : K' ⟶ K` with a map `h` to the family `z : Γ ⟶ K`.
Sections over `z` of the pullback of `p` along `g` restrict to sections over `z'` of its pullback
along `h ≫ g`.  Read on lifts, restriction is composition with the map of families.

## Main definitions and results

* `LanglandsSpectral.relativeSections.restrict`: restriction.
* `LanglandsSpectral.relativeSections.liftsAlong_lifts`: restriction on lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

/-- A simplex of lifts goes to its base change, followed by `c`. -/
theorem liftsAlong_app_val {K K' P P' Z T T' : SSet.{u}} {f : K' ⟶ K} {q : P ⟶ K} {q' : P' ⟶ K'}
    {gP : P' ⟶ P} (sq : IsPullback gP q' q f) {r : Z ⟶ K'} (c : P' ⟶ Z) (hc : c ≫ r = q')
    {z : T ⟶ K} {z' : T' ⟶ K'} {g : T' ⟶ T} (w : z' ≫ f = g ≫ z) {n : SimplexCategoryᵒᵖ}
    (x : (mapOver z q).obj n) :
    ((liftsAlong sq c hc w).app n x).1 = sq.lift (g ▷ _ ≫ x.1) (fst _ _ ≫ z')
      (by rw [Category.assoc, x.2, whiskerRight_fst_assoc, Category.assoc, w]) ≫ c := by
  let y := (liftsAlong sq c hc w).app n x
  rw [← mapOver.whiskerLeft_yonedaEquiv_symm_ev z' r y, ← SSet.yonedaEquiv_symm_comp,
    MonoidalCategory.whiskerLeft_comp_assoc, liftsAlong, mapOver.whiskerLeft_curry_ev,
    ← Category.assoc]
  refine congrArg (· ≫ c) (sq.hom_ext ?_ ?_)
  · rw [Category.assoc, sq.lift_fst, sq.lift_fst, whisker_exchange_assoc,
      mapOver.whiskerLeft_yonedaEquiv_symm_ev]
  · rw [Category.assoc, sq.lift_snd, sq.lift_snd, whiskerLeft_fst_assoc]

namespace relativeSections

variable {K K' Γ Γ' Y P : SSet.{u}} {z : Γ ⟶ K} {z' : Γ' ⟶ K'} {g : Γ ⟶ Y} {g' : Γ' ⟶ Y}
  {p : P ⟶ Y} {s : K' ⟶ K} {h : Γ' ⟶ Γ} (hz : h ≫ z = z' ≫ s) (hg : h ≫ g = g')

/-- Triples over the new base as triples over the old one. -/
abbrev familyTriples {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ) :
    arrowTriples σ z' ⟶ arrowTriples τ z :=
  alongTriples s (N := Over.mk z) (N₁ := Over.mk z') (Over.homMk h hz) σ τ hτ

/-- The point of a triple over the old base. -/
theorem familyTriples_point {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ) :
    familyTriples hz σ τ hτ ≫ triplePoint τ z = triplePoint σ z' :=
  alongTriples_point s _ σ τ hτ

/-- The arrow of a triple over the old base. -/
theorem familyTriples_arrow {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ) :
    familyTriples hz σ τ hτ ≫ tripleArrow τ z = tripleArrow σ z' ≫ (ihom Δ[1]).map s :=
  alongTriples_arrow s _ σ τ hτ

/-- The end of a triple over the old base. -/
theorem familyTriples_end {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ) :
    familyTriples hz σ τ hτ ≫ tripleEnd τ z = tripleEnd σ z' ≫ h :=
  alongTriples_end s _ σ τ hτ

include hg in
/-- The values over the old base lie over the point of the new family. -/
theorem familyTriples_value {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ)
    (f : Over.mk τ ⟶ relativeSections z g p) :
    (familyTriples hz σ τ hτ ≫ value f) ≫ p = tripleEnd σ z' ≫ g' := by
  rw [Category.assoc, value_comp, ← hg, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) (familyTriples_end hz σ τ hτ)

/-- Restriction of a family of sections to the new base. -/
def restrict {T : SSet.{u}} {σ : T ⟶ K'} {τ : T ⟶ K} (hτ : σ ≫ s = τ)
    (f : Over.mk τ ⟶ relativeSections z g p) : Over.mk σ ⟶ relativeSections z' g' p :=
  lift _ (familyTriples hz σ τ hτ ≫ value f) (familyTriples_value hz hg σ τ hτ f)

/-- The triples over the two bases are natural in the family of points. -/
theorem arrowTriplesMap_familyTriples {T T' : SSet.{u}} {σ : T ⟶ K'} {τ : T ⟶ K}
    (hτ : σ ≫ s = τ) (k : T' ⟶ T) {σ' : T' ⟶ K'} {τ' : T' ⟶ K} (hσ : k ≫ σ = σ')
    (hτ' : k ≫ τ = τ') :
    arrowTriplesMap k hσ z' ≫ familyTriples hz σ τ hτ =
      familyTriples hz σ' τ' (by rw [← hσ, Category.assoc, hτ, hτ']) ≫
        arrowTriplesMap k hτ' z := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, arrowTriplesMap_point, familyTriples_point,
      arrowTriplesMap_point, ← Category.assoc, familyTriples_point]
  · rw [Category.assoc, Category.assoc, arrowTriplesMap_arrow, familyTriples_arrow,
      familyTriples_arrow, ← Category.assoc, arrowTriplesMap_arrow]
  · rw [Category.assoc, Category.assoc, arrowTriplesMap_end, familyTriples_end,
      familyTriples_end, ← Category.assoc, arrowTriplesMap_end]

/-- Restriction is natural in the family of points. -/
theorem comp_restrict {T T' : SSet.{u}} {σ : T ⟶ K'} {τ : T ⟶ K} (hτ : σ ≫ s = τ)
    (f : Over.mk τ ⟶ relativeSections z g p) (k : T' ⟶ T) {σ' : T' ⟶ K'} {τ' : T' ⟶ K}
    (hσ : k ≫ σ = σ') (hτ' : k ≫ τ = τ') :
    (Over.homMk k hσ : Over.mk σ' ⟶ Over.mk σ) ≫ restrict hz hg hτ f =
      restrict hz hg (by rw [← hσ, Category.assoc, hτ, hτ'])
        ((Over.homMk k hτ' : Over.mk τ' ⟶ Over.mk τ) ≫ f) := by
  refine hom_ext ?_
  rw [value_naturality, restrict, restrict, value_lift, value_lift, value_naturality]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ value f)
    (arrowTriplesMap_familyTriples hz hτ k hσ hτ')).trans (Category.assoc _ _ _))

/-- The map out of `T ×_K Γ` of a simplex of families of sections. -/
theorem lifts_app_val (T : Over K) {n : SimplexCategoryᵒᵖ}
    (x : (mapOver T.hom (relativeSections z g p).hom).obj n) :
    ((lifts z g p T).app n x).1 = (constTriple T.hom z ▷ _) ≫ cylinderTriple T.hom z _ ≫
      value (endsPushforward.cylinderHom x) := by
  rw [lifts, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  refine (congrArg (constTriple T.hom z ▷ _ ≫ ·)
    (mapOverIsoOfIsPullback_hom_app_val _ _ _)).trans ?_
  rw [curriedMap_app_val]
  exact congrArg (_ ≫ ·) (Category.assoc _ _ _)

/-- Constant triples over the two bases. -/
theorem constTriple_familyTriples {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ) :
    constTriple σ z' ≫ familyTriples hz σ τ hτ =
      pullback.map σ z' τ z (𝟙 T) h s (by rw [hτ, Category.id_comp]) hz.symm ≫
        constTriple τ z := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, familyTriples_point, constTriple_point, constTriple_point,
      pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, Category.assoc, familyTriples_arrow, constTriple_arrow, ← Category.assoc,
      constTriple_arrow, pullback.lift_fst_assoc, Category.comp_id, Category.assoc, Category.assoc,
      mappingFibration.constArrow_map, reassoc_of% hτ]
  · rw [Category.assoc, Category.assoc, familyTriples_end, constTriple_end, ← Category.assoc,
      constTriple_end, pullback.lift_snd]

/-- Cylinders of triples over the two bases. -/
theorem cylinderTriple_familyTriples {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ)
    (A : SSet.{u}) :
    cylinderTriple σ z' A ≫ familyTriples hz (fst T A ≫ σ) (fst T A ≫ τ)
        (by rw [Category.assoc, hτ]) =
      (familyTriples hz σ τ hτ ▷ A) ≫ cylinderTriple τ z A := by
  subst hτ
  exact cylinderTriple_alongTriples s (N := Over.mk z) (N₁ := Over.mk z') (Over.homMk h hz)
    (Over.mk σ) A

variable {M M' : SSet.{u}} {gM : M' ⟶ (relativeSections z g p).left} {q' : M' ⟶ K'}
  (sq : IsPullback gM q' (relativeSections z g p).hom s)

/-- The base change of the sections restricts to the sections over the new family. -/
abbrev restrictAll : M' ⟶ (relativeSections z' g' p).left :=
  (restrict hz hg sq.w.symm (Over.homMk gM rfl :
    Over.mk (gM ≫ (relativeSections z g p).hom) ⟶ relativeSections z g p)).left

/-- The product of a map over the bases with the map of families, through triples. -/
theorem constTriple_familyTriples_map {T T' : SSet.{u}} {τ : T ⟶ K} {τ' : T' ⟶ K'} {a : T' ⟶ T}
    (w : τ' ≫ s = a ≫ τ) :
    constTriple τ' z' ≫ familyTriples hz τ' (a ≫ τ) w ≫ arrowTriplesMap a rfl z =
      pullback.map τ' z' τ z a h s w hz.symm ≫ constTriple τ z := by
  rw [← Category.assoc, constTriple_familyTriples, Category.assoc, constTriple_naturality,
    ← Category.assoc]
  refine congrArg (· ≫ constTriple τ z) (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.id_comp]
  · simp only [Category.assoc, pullback.lift_snd]

/-- The values of a restricted family of sections. -/
theorem value_comp_restrictAll {V : SSet.{u}} (k : V ⟶ M') {σ : V ⟶ K'} {τ : V ⟶ K}
    (hσ : k ≫ q' = σ) (hτ : σ ≫ s = τ) (f : Over.mk τ ⟶ relativeSections z g p)
    (hf : k ≫ gM = f.left) (y : Over.mk σ ⟶ relativeSections z' g' p)
    (hy : y.left = k ≫ restrictAll hz hg sq) :
    value y = familyTriples hz σ τ hτ ≫ value f := by
  have hk : k ≫ gM ≫ (relativeSections z g p).hom = τ := by rw [sq.w, ← Category.assoc, hσ, hτ]
  have e := comp_restrict hz hg sq.w.symm (Over.homMk gM rfl :
    Over.mk (gM ≫ (relativeSections z g p).hom) ⟶ relativeSections z g p) k hσ hk
  have hy' : y = restrict hz hg hτ f := by
    refine (Over.OverMorphism.ext hy : y = Over.homMk k hσ ≫ restrict hz hg sq.w.symm _).trans ?_
    refine e.trans (congrArg (restrict hz hg hτ) (Over.OverMorphism.ext hf))
  rw [hy', restrict, value_lift]

/-- The values of a restricted cylinder of families of sections, at constant triples. -/
theorem constTriple_value_restrict {T T' : SSet.{u}} {τ : T ⟶ K} {τ' : T' ⟶ K'} {a : T' ⟶ T}
    (w : τ' ≫ s = a ≫ τ) {A : SSet.{u}} (f : cylinderOver (Over.mk τ) A ⟶ relativeSections z g p)
    (y : cylinderOver (Over.mk τ') A ⟶ relativeSections z' g' p)
    (hy : value (T := cylinderOver (Over.mk τ') A) y =
      familyTriples hz (fst T' A ≫ τ') (fst T' A ≫ a ≫ τ) (by rw [Category.assoc, w]) ≫
        arrowTriplesMap (a ▷ A) (q := fst T A ≫ τ) (q' := fst T' A ≫ a ≫ τ)
          (whiskerRight_fst_assoc a A τ) z ≫ value (T := cylinderOver (Over.mk τ) A) f) :
    (constTriple τ' z' ▷ A) ≫ cylinderTriple τ' z' A ≫
        value (T := cylinderOver (Over.mk τ') A) y =
      (pullback.map τ' z' τ z a h s w hz.symm ▷ A) ≫ (constTriple τ z ▷ A) ≫
        cylinderTriple τ z A ≫ value (T := cylinderOver (Over.mk τ) A) f := by
  have h₁ := cylinderTriple_familyTriples hz τ' (a ≫ τ) w A
  have h₂ := cylinderTriple_naturality a (rfl : a ≫ τ = _) z A
  have h₃ := congrArg (· ▷ A) (constTriple_familyTriples_map hz w)
  simp only [comp_whiskerRight] at h₃
  rw [hy, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃]

/-- **Restriction on lifts** is composition with the map of families. -/
theorem liftsAlong_lifts {T T' : SSet.{u}} {τ : T ⟶ K} {τ' : T' ⟶ K'} {a : T' ⟶ T}
    (w : τ' ≫ s = a ≫ τ) :
    liftsAlong sq (restrictAll hz hg sq) (Over.w (restrict hz hg sq.w.symm _)) w ≫
        lifts z' g' p (Over.mk τ') =
      lifts z g p (Over.mk τ) ≫ mapOver.precomp (pullback.map τ' z' τ z a h s w hz.symm)
        ((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) hg))) p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply]
  refine (lifts_app_val (Over.mk τ') _).trans (Eq.trans ?_ (congrArg
    (pullback.map τ' z' τ z a h s w hz.symm ▷ _ ≫ ·) (lifts_app_val (Over.mk τ) x)).symm)
  refine constTriple_value_restrict hz w _ _ ?_
  let A := SSet.stdSimplex.obj n.unop
  let k : Over.mk (fst T' A ≫ a ≫ τ) ⟶ cylinderOver (Over.mk τ) A :=
    Over.homMk (a ▷ A) (whiskerRight_fst_assoc a A τ)
  refine (value_comp_restrictAll hz hg sq
    (sq.lift (a ▷ A ≫ x.1) (fst _ _ ≫ τ') (by
      rw [Category.assoc, x.2, whiskerRight_fst_assoc, Category.assoc, w]))
    (sq.lift_snd _ _ _) (by rw [Category.assoc, w]) (k ≫ endsPushforward.cylinderHom x)
    (sq.lift_fst _ _ _) _ (liftsAlong_app_val sq (restrictAll hz hg sq)
      (Over.w (restrict hz hg sq.w.symm _)) w x)).trans ?_
  exact congrArg (_ ≫ ·) (value_naturality k _)

end relativeSections

end LanglandsSpectral

end
