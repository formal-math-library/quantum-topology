import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantCoefficient
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SpecFunctors
import Canon.Lemmas.MainEquivalence.Kunneth.PairsOfRoots

/-!
# Products of roots of lines on charts

Let a line on a prestack be the exterior product of lines on two others.  Roots of the three lines
on charts, such that the third chart maps to the first two, are given.  If the third chart is an
affine space, then the product of the first two roots is the third one, for crystals.

## Main results

* `MainEquivalence.VacuumUnique.areNaturallyEquivalent_chartRoots`
-/

noncomputable section

universe u

open CategoryTheory Opposite SSet AlgebraicGeometry InfinityCat LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (underlyingPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k]

/-- Composites of identifications of objects. -/
theorem exists_comp_eq_eqToHom {C : Type*} [Category* C] {a b c : C} {f : a ⟶ b} {g : b ⟶ c}
    (hf : ∃ h, f = eqToHom h) (hg : ∃ h, g = eqToHom h) : ∃ h, f ≫ g = eqToHom h := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, Category.comp_id _⟩

/-- A point of a prestack has a morphism to its inverse images. -/
theorem exists_hom_pointFunctor {X : ClassicalPrestack k} {a : X.obj}
    {z : (schemePointsPrestack (pointSpec a)).obj} {β : X.p.obj a ⟶ z.1}
    (hz : (algSpec (CommRingCat.of k)).map β.op = z.2) :
    ∃ m : a ⟶ (pointFunctor X (𝟙 (pointSpec a))).obj z,
      X.p.map m = β ≫ eqToHom ((pointFunctor X (𝟙 (pointSpec a))).w_obj z).symm := by
  have key (s : (X.mapsFrom a).Elements) (z : (schemePointsPrestack (pointSpec a)).obj)
      (h : (sliceToScheme X (𝟙 (pointSpec a))).obj s = z) (β : X.p.obj a ⟶ z.1)
      (hz : (algSpec (CommRingCat.of k)).map β.op = z.2) (h' : z.1 = X.p.obj s.1) :
      X.p.map s.2.down = β ≫ eqToHom h' := by
    subst h
    refine Eq.trans ?_ (Category.comp_id β).symm
    exact congrArg Quiver.Hom.unop ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
      ((Category.comp_id _).symm.trans hz.symm))
  exact ⟨((sliceSection X (𝟙 (pointSpec a))).obj z).2.down,
    key _ z (Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec a))) z) β hz _⟩

/-- A morphism of pairs of points, from morphisms over the identity. -/
theorem exists_prodHom {X Y : ClassicalPrestack k} {P Q : (X.prod Y).obj} (f : P.fst ⟶ Q.fst)
    (g : P.snd ⟶ Q.snd) {h₁ : X.p.obj P.fst = X.p.obj Q.fst} (hf : X.p.map f = eqToHom h₁)
    {h₂ : Y.p.obj P.snd = Y.p.obj Q.snd} (hg : Y.p.map g = eqToHom h₂) :
    ∃ m : P ⟶ Q, (X.prod Y).p.map m = eqToHom h₁ := by
  refine ⟨⟨f, g, ?_⟩, hf⟩
  have e : X.p.map f ≫ eqToHom (FiberProductPoint.base_eq (G := Y.toFinal) Q).symm =
      eqToHom (FiberProductPoint.base_eq (G := Y.toFinal) P).symm ≫ Y.p.map g := by
    rw [hf, hg, eqToHom_trans, eqToHom_trans]
  exact (congrArg (X.p.map f ≫ ·) (LanglandsTheory.prodPoint_iso_hom Q)).trans
    (e.trans (congrArg (· ≫ Y.p.map g) (LanglandsTheory.prodPoint_iso_hom P)).symm)

/-- Two morphisms out of a point over the same map of algebras have isomorphic targets. -/
theorem exists_hom_of_map_eq {X : ClassicalPrestack k} {a b c : X.obj} (u : a ⟶ b) (v : a ⟶ c)
    {h : X.p.obj b = X.p.obj c} (hv : X.p.map v = X.p.map u ≫ eqToHom h) :
    ∃ m : b ⟶ c, X.p.map m = eqToHom h :=
  (X.existsUnique_factor u v (eqToHom h) hv.symm).exists.imp fun _ h => h.1

variable [IsAlgClosed k] {X Y W : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y}
  {L₀ : StackLine W}
  {F : (X.prod Y).toBasedCategory ⥤ᵇ W.toBasedCategory}
  (φ : StackLine.Iso ((L.pullback (prodFst X Y)).tensor (M.pullback (prodSnd X Y))) (L₀.pullback F))
  {π₁ : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {π₂ : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (hF : BasedFunctor.id W.toBasedCategory ⟶ (prodLift π₁ π₂).comp F)
  {r₁ : SquareRootPoint L} {r₂ : SquareRootPoint M} {r : SquareRootPoint L₀}
  {β₁ : (squareRootGerbe L).p.obj r₁ ⟶ (squareRootGerbe L₀).p.obj r}
  {β₂ : (squareRootGerbe M).p.obj r₂ ⟶ (squareRootGerbe L₀).p.obj r}

variable (β₁ β₂) in
/-- The product of the roots on two charts, on a third chart. -/
abbrev chartRoots := (prodLift
  ((specMap β₁).comp (pointFunctor (squareRootGerbe L) (𝟙 (pointSpec (X := squareRootGerbe L) r₁))))
  ((specMap β₂).comp
    (pointFunctor (squareRootGerbe M) (𝟙 (pointSpec (X := squareRootGerbe M) r₂))))).comp
  (exteriorRoots φ)

include hF in
/-- The product of the roots of two lines at the universal point. -/
theorem exists_hom_chartRoots (u₁ : r₁.point ⟶ π₁.obj r.point) (u₂ : r₂.point ⟶ π₂.obj r.point)
    (h₁ : X.p.map u₁ = β₁ ≫ eqToHom (π₁.w_obj r.point).symm)
    (h₂ : Y.p.map u₂ = β₂ ≫ eqToHom (π₂.w_obj r.point).symm) {n : ℕ}
    (σ : W.p.obj r.point ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) :
    ∃ (m : r ⟶ (chartRoots φ β₁ β₂).obj (specPoint (𝟙 (pointSpec (X := squareRootGerbe L₀) r))))
      (h : _), (squareRootGerbe L₀).p.map m = eqToHom h := by
  let z : (schemePointsPrestack (pointSpec (X := squareRootGerbe L₀) r)).obj :=
    specPoint (𝟙 (pointSpec (X := squareRootGerbe L₀) r))
  let ρ₁ := pointFunctor (squareRootGerbe L) (𝟙 (pointSpec (X := squareRootGerbe L) r₁))
  let ρ₂ := pointFunctor (squareRootGerbe M) (𝟙 (pointSpec (X := squareRootGerbe M) r₂))
  obtain ⟨m₁, hm₁⟩ := exists_hom_pointFunctor (X := squareRootGerbe L) (a := r₁)
    (z := (specMap β₁).obj z) (β := β₁) (Category.id_comp _).symm
  obtain ⟨m₂, hm₂⟩ := exists_hom_pointFunctor (X := squareRootGerbe M) (a := r₂)
    (z := (specMap β₂).obj z) (β := β₂) (Category.id_comp _).symm
  let b₁ : SquareRootPoint L := ρ₁.obj ((specMap β₁).obj z)
  let b₂ : SquareRootPoint M := ρ₂.obj ((specMap β₂).obj z)
  let n₁ : r₁ ⟶ b₁ := m₁
  let n₂ : r₂ ⟶ b₂ := m₂
  have e₁ : X.p.obj (π₁.obj r.point) = X.p.obj b₁.point :=
    (π₁.w_obj r.point).trans (ρ₁.w_obj ((specMap β₁).obj z)).symm
  have e₂ : Y.p.obj (π₂.obj r.point) = Y.p.obj b₂.point :=
    (π₂.w_obj r.point).trans (ρ₂.w_obj ((specMap β₂).obj z)).symm
  have key {A B C D : CommAlgCat.{u} k} (β : A ⟶ B) (h : B = C) (h' : C = D) :
      β ≫ eqToHom (h.trans h') = (β ≫ eqToHom h) ≫ eqToHom h' := by
    rw [Category.assoc, eqToHom_trans]
  obtain ⟨f₁, hf₁⟩ := exists_hom_of_map_eq u₁ n₁.point (h := e₁)
    (hm₁.trans ((key β₁ _ e₁).trans (congrArg (· ≫ eqToHom e₁) h₁.symm)))
  obtain ⟨f₂, hf₂⟩ := exists_hom_of_map_eq u₂ n₂.point (h := e₂)
    (hm₂.trans ((key β₂ _ e₂).trans (congrArg (· ≫ eqToHom e₂) h₂.symm)))
  let P : ((squareRootGerbe L).prod (squareRootGerbe M)).obj :=
    (prodLift ((specMap β₁).comp ρ₁) ((specMap β₂).comp ρ₂)).obj z
  obtain ⟨g, hg⟩ := exists_prodHom (P := (prodLift π₁ π₂).obj r.point) (Q := rootPoints L M P)
    f₁ f₂ hf₁ hf₂
  let Q : SquareRootPoint L₀ := (chartRoots φ β₁ β₂).obj z
  let θ : r.point ⟶ Q.point := hF.app r.point ≫ F.map g
  have hl : W.p.IsHomLift (𝟙 _) (hF.app r.point) := hF.isHomLift' r.point
  have hθ : ∃ h, W.p.map θ = eqToHom h := by
    obtain ⟨h, h'⟩ := exists_comp_eq_eqToHom
      ⟨_, (@IsHomLift.fac' _ _ _ _ W.p _ _ _ _ _ (hF.app r.point) hl).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))⟩
      (exists_comp_eq_eqToHom ⟨_, rfl⟩ (exists_comp_eq_eqToHom ⟨_, hg⟩ ⟨_, rfl⟩))
    exact ⟨h, (W.p.map_comp _ _).trans
      ((congrArg (W.p.map (hF.app r.point) ≫ ·) (Functor.congr_hom F.w g)).trans h')⟩
  obtain ⟨h, hθ⟩ := hθ
  have : IsIso (W.p.map θ) := hθ ▸ inferInstance
  have := W.isStronglyCocartesian θ
  have : IsIso θ := Functor.IsStronglyCocartesian.isIso_of_base_isIso W.p (W.p.map θ) θ
  obtain ⟨m, hm⟩ := exists_rootIso (P := r) (Q := Q) σ (asIso θ)
  exact ⟨m, h, (congrArg W.p.map hm).trans hθ⟩

include hF in
/-- **The product of the roots on two charts** is any root on the third chart, for crystals. -/
theorem areNaturallyEquivalent_chartRoots [CharZero k] (u₁ : r₁.point ⟶ π₁.obj r.point)
    (u₂ : r₂.point ⟶ π₂.obj r.point) (h₁ : X.p.map u₁ = β₁ ≫ eqToHom (π₁.w_obj r.point).symm)
    (h₂ : Y.p.map u₂ = β₂ ≫ eqToHom (π₂.w_obj r.point).symm) {n : ℕ}
    (σ : W.p.obj r.point ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) :
    AreNaturallyEquivalent (underlyingPullback (deRhamMap (chartRoots φ β₁ β₂)))
      (pointRestriction (squareRootGerbe L₀) r) := by
  obtain ⟨m, h, hm⟩ := exists_hom_chartRoots φ hF u₁ u₂ h₁ h₂ σ
  exact areNaturallyEquivalent_deRhamMap_of_hom (X := squareRootGerbe L₀) (chartRoots φ β₁ β₂) m hm

end MainEquivalence.VacuumUnique

end
