import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsFiltered
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Points of a product of prestacks descend

A point of a prestack in groupoids over an algebra descends to subalgebras of finite type when it
comes from such a subalgebra, two such points map to a third and morphisms of them are determined by
their composites.  Then the point of a product given by two such points does too, and the points of
the product over an algebra are essentially small when those of the factors are.

## Main definitions and results

* `SatakeTheory.HasDescent`: the condition, with `SatakeTheory.HasDescent.isFiltered`.
* `SatakeTheory.HasDescent.prod`, `SatakeTheory.HasDescent.ofFunctor`: products and functors to sets.
* `SatakeTheory.essentiallySmall_fiber_prod`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack ReducedPoints

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- The point `y` descends to subalgebras of finite type: it comes from one, two such points map to
a third, and morphisms of such points are determined by their composites. -/
structure HasDescent (N : ClassicalPrestack k) (y : N.obj) : Prop where
  exists_point : ∃ (a : N.obj) (φ : a ⟶ y),
    Algebra.FiniteType k (N.p.obj a) ∧ Function.Injective (N.p.map φ)
  exists_pair {a c : N.obj} (φ : a ⟶ y) (ψ : c ⟶ y) : Algebra.FiniteType k (N.p.obj a) →
    Algebra.FiniteType k (N.p.obj c) → Function.Injective (N.p.map φ) →
    Function.Injective (N.p.map ψ) → ∃ (d : N.obj) (χ : d ⟶ y) (g : a ⟶ d) (h : c ⟶ d),
      Algebra.FiniteType k (N.p.obj d) ∧ Function.Injective (N.p.map χ) ∧ g ≫ χ = φ ∧ h ≫ χ = ψ
  eq_of_comp_eq {a d : N.obj} (χ : d ⟶ y) (g g' : a ⟶ d) : Function.Injective (N.p.map χ) →
    g ≫ χ = g' ≫ χ → g = g'

/-- The points with a morphism to a point that descends form a filtered category. -/
theorem HasDescent.isFiltered {N : ClassicalPrestack k} {y : N.obj} (h : HasDescent N y)
    [IsReduced (N.p.obj y)] : IsFiltered (IndexedOver N.p y) :=
  isFiltered_indexedOver N h.exists_point h.exists_pair h.eq_of_comp_eq

/-- Two maps from algebras of finite type factor through one subalgebra of finite type. -/
theorem exists_common_subalgebra {A B R : CommAlgCat.{u} k} (f : A ⟶ R) (g : B ⟶ R)
    (hA : Algebra.FiniteType k A) (hB : Algebra.FiniteType k B) :
    ∃ (S : FGSubalgebra R) (f' : A ⟶ (diagram R).obj S) (g' : B ⟶ (diagram R).obj S),
      f' ≫ CommAlgCat.ofHom S.1.val = f ∧ g' ≫ CommAlgCat.ofHom S.1.val = g := by
  refine ⟨⟨f.hom.range ⊔ g.hom.range, Subalgebra.FG.sup ?_ ?_⟩,
    CommAlgCat.ofHom (f.hom.codRestrict _ fun x => le_sup_left (b := g.hom.range) ⟨x, rfl⟩),
    CommAlgCat.ofHom (g.hom.codRestrict _ fun x => le_sup_right (a := f.hom.range) ⟨x, rfl⟩),
    rfl, rfl⟩
  · exact (Subalgebra.fg_iff_finiteType _).2
      (.of_surjective f.hom.rangeRestrict f.hom.rangeRestrict_surjective)
  · exact (Subalgebra.fg_iff_finiteType _).2
      (.of_surjective g.hom.rangeRestrict g.hom.rangeRestrict_surjective)

section Prod

variable {M N : ClassicalPrestack k}

/-- Points of the factors over algebras of finite type map to a point of the product over a
subalgebra of finite type. -/
theorem exists_descended_prod (y : (M.prod N).obj) {a : M.obj} (φ : a ⟶ y.fst)
    (ha : Algebra.FiniteType k (M.p.obj a)) {b : N.obj} (ψ : b ⟶ y.snd)
    (hb : Algebra.FiniteType k (N.p.obj b)) :
    ∃ (d : (M.prod N).obj) (χ : d ⟶ y) (g : a ⟶ d.fst) (h : b ⟶ d.snd),
      Algebra.FiniteType k (M.p.obj d.fst) ∧ Function.Injective (M.p.map χ.fst) ∧
        g ≫ χ.fst = φ ∧ h ≫ χ.snd = ψ := by
  let i : M.p.obj y.fst ≅ N.p.obj y.snd := y.iso
  obtain ⟨S, q, q', e, e'⟩ := exists_common_subalgebra (M.p.map φ) (N.p.map ψ ≫ i.inv) ha hb
  let v : (diagram _).obj S ⟶ M.p.obj y.fst := CommAlgCat.ofHom S.1.val
  obtain ⟨a', g, hg⟩ := M.exists_lift a q
  obtain ⟨b', h, hh⟩ := N.exists_lift b q'
  have := M.isStronglyCocartesian_of_isHomLift q g
  have := N.isStronglyCocartesian_of_isHomLift q' h
  have e'' : N.p.map ψ = q' ≫ v ≫ i.hom := ((Iso.comp_inv_eq i).1 e'.symm).trans
    (Category.assoc q' v i.hom)
  let χ := Functor.IsStronglyCocartesian.map M.p q g e.symm φ
  let χ' := Functor.IsStronglyCocartesian.map N.p q' h e'' ψ
  have hd := (IsHomLift.codomain_eq M.p q g).trans (IsHomLift.codomain_eq N.p q' h).symm
  refine ⟨⟨a', b', eqToIso hd, ?_⟩, ⟨χ, χ', ?_⟩, g, h, ?_, ?_, ?_, ?_⟩
  · exact IsHomLift.of_fac' (𝟭 _) _ _ rfl hd.symm
      ((Category.id_comp _).trans (Category.id_comp _)).symm
  · change M.p.map χ ≫ i.hom = eqToHom hd ≫ N.p.map χ'
    rw [IsHomLift.fac' M.p v χ, IsHomLift.fac' N.p (v ≫ i.hom) χ']
    simp
  · exact (IsHomLift.codomain_eq M.p q g).symm ▸ (Subalgebra.fg_iff_finiteType _).1 S.2
  · exact injective_map_of_isHomLift M v χ Subtype.val_injective
  · exact Functor.IsStronglyCocartesian.fac M.p q g e.symm φ
  · exact Functor.IsStronglyCocartesian.fac N.p q' h e'' ψ

/-- The second component of a morphism over an injective map of algebras is injective on them. -/
theorem injective_map_snd {a y : (M.prod N).obj} (φ : a ⟶ y)
    (h : Function.Injective (M.p.map φ.fst)) : Function.Injective (N.p.map φ.snd) :=
  have := FiberProductPoint.isHomLift_snd φ
  injective_map_of_isHomLift N (M.p.map φ.fst) φ.snd h

/-- Morphisms to the components of a descended point form one to the point. -/
theorem exists_hom_descended_prod {a d y : (M.prod N).obj} (φ : a ⟶ y) (χ : d ⟶ y)
    (h : Function.Injective (M.p.map χ.fst)) (g : a.fst ⟶ d.fst) (g' : a.snd ⟶ d.snd)
    (hg : g ≫ χ.fst = φ.fst) (hg' : g' ≫ χ.snd = φ.snd) : ∃ m : a ⟶ d, m ≫ χ = φ := by
  have : Mono (N.p.map χ.snd) := ConcreteCategory.mono_of_injective _ (injective_map_snd χ h)
  refine ⟨⟨g, g', ?_⟩, FiberProductPoint.Hom.ext hg hg'⟩
  let i (z : (M.prod N).obj) : M.p.obj z.fst ⟶ N.p.obj z.snd := z.iso.hom
  have hχ : M.p.map χ.fst ≫ i y = i d ≫ N.p.map χ.snd := χ.w
  have hφ : M.p.map φ.fst ≫ i y = i a ≫ N.p.map φ.snd := φ.w
  have key : M.p.map g ≫ i d = i a ≫ N.p.map g' := by
    rw [← cancel_mono (N.p.map χ.snd), Category.assoc, ← hχ, ← Functor.map_comp_assoc, hg, hφ,
      Category.assoc, ← Functor.map_comp, hg']
  exact key

/-- **A point of a product descends** when its components do. -/
theorem HasDescent.prod {y : (M.prod N).obj} (hM : HasDescent M y.fst) (hN : HasDescent N y.snd) :
    HasDescent (M.prod N) y where
  exists_point := by
    obtain ⟨a, φ, ha, -⟩ := hM.exists_point
    obtain ⟨b, ψ, hb, -⟩ := hN.exists_point
    obtain ⟨d, χ, -, -, hd, hχ, -⟩ := exists_descended_prod y φ ha ψ hb
    exact ⟨d, χ, hd, hχ⟩
  exists_pair {a c} φ ψ ha hc hφ hψ := by
    obtain ⟨d, χ, g, h, hd, -, hg, hh⟩ := hM.exists_pair φ.fst ψ.fst ha hc hφ hψ
    obtain ⟨d', χ', g', h', hd', -, hg', hh'⟩ := hN.exists_pair φ.snd ψ.snd (a.base_eq ▸ ha)
      (c.base_eq ▸ hc) (injective_map_snd φ hφ) (injective_map_snd ψ hψ)
    obtain ⟨e, ξ, s, s', he, hξ, hs, hs'⟩ := exists_descended_prod y χ hd χ' hd'
    obtain ⟨m, hm⟩ := exists_hom_descended_prod φ ξ hξ (g ≫ s) (g' ≫ s')
      (by rw [Category.assoc, hs, hg]) (by rw [Category.assoc, hs', hg'])
    obtain ⟨n, hn⟩ := exists_hom_descended_prod ψ ξ hξ (h ≫ s) (h' ≫ s')
      (by rw [Category.assoc, hs, hh]) (by rw [Category.assoc, hs', hh'])
    exact ⟨e, ξ, m, n, he, hξ, hm, hn⟩
  eq_of_comp_eq χ g g' hχ h := FiberProductPoint.Hom.ext
    (hM.eq_of_comp_eq χ.fst g.fst g'.fst hχ (congrArg FiberProductPoint.Hom.fst h))
    (hN.eq_of_comp_eq χ.snd g.snd g'.snd (injective_map_snd χ hχ)
      (congrArg FiberProductPoint.Hom.snd h))


/-- The isomorphism of a point of a product is the identity of its algebra. -/
theorem iso_hom_eq_eqToHom (y : FiberProductPoint M.toFinal N.toFinal) :
    (show M.p.obj y.fst ⟶ N.p.obj y.snd from y.iso.hom) = eqToHom y.base_eq.symm := by
  have := y.isHomLift
  have h := IsHomLift.fac' (ClassicalPrestack.base k).p (𝟙 (M.p.obj y.fst)) y.iso.hom
  exact h.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))

/-- **The points of a product over an algebra are essentially small** when those of the factors
are. -/
theorem essentiallySmall_fiber_prod (R : CommAlgCat.{u} k) [EssentiallySmall.{u} (M.p.Fiber R)]
    [EssentiallySmall.{u} (N.p.Fiber R)] : EssentiallySmall.{u} ((M.prod N).p.Fiber R) := by
  have h₁ {y z : (M.prod N).p.Fiber R} (φ : y ⟶ z) : M.p.IsHomLift (𝟙 R) φ.1.fst :=
    have := φ.2
    IsHomLift.of_fac' M.p _ _ y.2 z.2 (IsHomLift.fac' (M.prod N).p (𝟙 R) φ.1)
  have h₂ {y z : (M.prod N).p.Fiber R} (φ : y ⟶ z) : N.p.IsHomLift (𝟙 R) φ.1.snd := by
    have := FiberProductPoint.isHomLift_snd φ.1
    have := h₁ φ
    refine IsHomLift.of_fac' N.p _ _ (y.1.base_eq.trans y.2) (z.1.base_eq.trans z.2) ?_
    refine (IsHomLift.fac' N.p (M.p.map φ.1.fst) φ.1.snd).trans ?_
    refine (congrArg (fun f => _ ≫ f ≫ _) (IsHomLift.fac' M.p (𝟙 R) φ.1.fst)).trans ?_
    simp
  let F : (M.prod N).p.Fiber R ⥤ M.p.Fiber R × N.p.Fiber R :=
    { obj y := (⟨y.1.fst, y.2⟩, ⟨y.1.snd, y.1.base_eq.trans y.2⟩)
      map φ := (⟨φ.1.fst, h₁ φ⟩, ⟨φ.1.snd, h₂ φ⟩) }
  have : F.Faithful := ⟨fun h => Subtype.ext (FiberProductPoint.Hom.ext
    (congrArg (fun g => g.1.1) h) (congrArg (fun g => g.2.1) h))⟩
  have : F.Full := ⟨fun {y z} g => by
    have := g.1.2
    have := g.2.2
    have w : M.p.map g.1.1 ≫ eqToHom z.1.base_eq.symm =
        eqToHom y.1.base_eq.symm ≫ N.p.map g.2.1 := by
      refine (congrArg (· ≫ _) (IsHomLift.fac' M.p (𝟙 R) g.1.1)).trans
        (Eq.trans ?_ (congrArg (_ ≫ ·) (IsHomLift.fac' N.p (𝟙 R) g.2.1)).symm)
      simp
    exact ⟨⟨⟨g.1.1, g.2.1, (congrArg (_ ≫ ·) (iso_hom_eq_eqToHom z.1)).trans (w.trans
      (congrArg (· ≫ _) (iso_hom_eq_eqToHom y.1)).symm)⟩,
        IsHomLift.of_fac' (M.prod N).p _ _ y.2 z.2 (IsHomLift.fac' M.p (𝟙 R) g.1.1)⟩, rfl⟩⟩
  have : EssentiallySmall.{u} (M.p.Fiber R × N.p.Fiber R) :=
    .mk' ((equivSmallModel (M.p.Fiber R)).prod (equivSmallModel (N.p.Fiber R)))
  exact essentiallySmall_of_fully_faithful F

end Prod

/-- **A value of a functor to sets descends** when values come from subalgebras of finite type,
whose values inject. -/
theorem HasDescent.ofFunctor {F : CommAlgCat.{u} k ⥤ Type u} {A : CommAlgCat.{u} k} (t : F.obj A)
    (hsurj : ∃ (S : FGSubalgebra A) (s : F.obj ((diagram A).obj S)),
      F.map ((cocone A).ι.app S) s = t)
    (hinj : ∀ S : FGSubalgebra A, Function.Injective (F.map ((cocone A).ι.app S))) :
    HasDescent (ClassicalPrestack.ofFunctor F) ⟨A, t⟩ where
  exists_point := by
    obtain ⟨S, s, hs⟩ := hsurj
    exact ⟨⟨_, s⟩, ⟨(cocone A).ι.app S, hs⟩, (Subalgebra.fg_iff_finiteType _).1 S.2,
      Subtype.val_injective⟩
  exists_pair {a c} φ ψ ha hc _ _ := by
    obtain ⟨S, f, g, hf, hg⟩ := exists_common_subalgebra φ.val ψ.val ha hc
    have key {R R' : CommAlgCat.{u} k} {f : R ⟶ R'} {v : R' ⟶ A} {w : R ⟶ A} {x : F.obj R}
        (h : f ≫ v = w) (hx : F.map w x = t) : F.map v (F.map f x) = t := by
      rw [← Functor.map_comp_apply, h, hx]
    exact ⟨⟨_, F.map f a.2⟩, ⟨CommAlgCat.ofHom S.1.val, key hf φ.2⟩, ⟨f, rfl⟩,
      ⟨g, hinj S ((key hg ψ.2).trans (key hf φ.2).symm)⟩, (Subalgebra.fg_iff_finiteType _).1 S.2,
      Subtype.val_injective,
      CategoryOfElements.ext F _ _ hf, CategoryOfElements.ext F _ _ hg⟩
  eq_of_comp_eq χ g g' hχ h := by
    have : Mono χ.val := ConcreteCategory.mono_of_injective _ hχ
    exact CategoryOfElements.ext F _ _ ((cancel_mono χ.val).1 (congrArg Subtype.val h))

end SatakeTheory
