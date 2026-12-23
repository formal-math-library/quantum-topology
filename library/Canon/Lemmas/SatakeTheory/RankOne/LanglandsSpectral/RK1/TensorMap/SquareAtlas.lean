import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.DegreeAtlas

/-!
# An atlas of pairs of line bundles

For each pair of degrees the pairs of universal bundles trivial along a point are values on the
points of `W × W`.  Every pair of line bundles on a curve receives, Zariski locally, a morphism from
one of these values, and two values with a morphism between them have the same degrees and are
values at the point moved along the map of algebras.

## Main definitions and results

* `LanglandsSpectral.RK1.pairAtlas L de`, `LanglandsSpectral.RK1.atlasPoint L`.
* `LanglandsSpectral.RK1.exists_smooth_reach_atlasPoint`.
* `LanglandsSpectral.RK1.eq_of_pairAtlas_hom`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry ClassicalLanglands SatakeTheory.RankOne.LanglandsStatement.RankOne
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

section Trivial

variable {k : CommRingCat.{u}}

/-- A point stays trivial on the basic open where it is. -/
theorem exists_trivialised_of_isUnit (y : (classifyingGm k).obj)
    (p : PrimeSpectrum ((classifyingGm k).p.obj y)) :
    ∃ t : (classifyingGm k).p.obj y, t ∉ p.asIdeal ∧ ∀ (y' : (classifyingGm k).obj) (h : y ⟶ y'),
      IsUnit (((classifyingGm k).p.map h).hom t) → IsTrivialised y' := by
  obtain ⟨t, ht, ⟨e⟩⟩ := exists_away_trivial (gmBundle y) (show PrimeSpectrum y.base from p)
  refine ⟨t, ht, fun y' h hu => ?_⟩
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away t)
  let f : y.base ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k y.base (Localization.Away t))
  let b : (classifyingGm k).obj :=
    ⟨S, ((classifyingGmPoints k).map f.toLoc).toFunctor.obj y.fiber⟩
  let m : y ⟶ b := { base := f, fiber := 𝟙 _ }
  let g : Localization.Away t →+* ((classifyingGm k).p.obj y') :=
    IsLocalization.Away.lift t (g := ((classifyingGm k).p.map h).hom.toRingHom) hu
  have hg : ∀ a : y.base, g (algebraMap y.base (Localization.Away t) a) =
      ((classifyingGm k).p.map h).hom a := fun a => IsLocalization.Away.lift_eq t hu a
  let w : S ⟶ (classifyingGm k).p.obj y' := CommAlgCat.ofHom
    { g with
      commutes' := fun c => by
        change g (algebraMap k (Localization.Away t) c) = _
        rw [IsScalarTower.algebraMap_apply k y.base (Localization.Away t)]
        exact (hg _).trans (((classifyingGm k).p.map h).hom.commutes c) }
  obtain ⟨χ, -, -⟩ := ClassicalPrestack.existsUnique_factor _ m h w
    (CommAlgCat.hom_ext (AlgHom.ext hg))
  exact IsTrivialised.of_hom (x := b) ⟨e⟩ χ

end Trivial

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  {W : Over (Spec (CommRingCat.of k))} {r : ∀ d : ℤ, (picardDegreeFunctor x d).RepresentableBy W}
  {L : ℤ → (X ⊗ W).left.LineBundle}

variable (L) in
/-- The pairs of universal bundles of two degrees. -/
def pairAtlas (de : ℤ × ℤ) :
    (schemePrestack (W ⊗ W)).toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory :=
  ClassicalPrestack.prodLift
    ((ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map (fst W W))).comp (familyAtlas (L de.1)))
    ((ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map (snd W W))).comp (familyAtlas (L de.2)))

variable (L) in
/-- The points of the atlas. -/
abbrev atlasPoint (i : Σ _ : ℤ × ℤ, (schemePrestack (W ⊗ W)).obj) : (picardSquare X).obj :=
  (pairAtlas L i.1).obj i.2

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The maps of algebras of the components of a morphism of pairs agree. -/
theorem base_snd {P Q : (picardSquare X).obj} (m : P ⟶ Q) :
    ((picardSquareSnd X).map m).base =
      eqToHom ((picardSquareSnd X).w_obj P) ≫ ((picardSquareFst X).map m).base ≫
        eqToHom ((picardSquareSnd X).w_obj Q).symm :=
  Functor.congr_hom (picardSquareSnd X).w m

variable (hL : ∀ d, IsUniversal (r d) (L d))

include hL

/-- **Morphisms between values of the atlas keep the degrees and the point.** -/
theorem eq_of_pairAtlas_hom {de de' : ℤ × ℤ} {z z' : (schemePrestack (W ⊗ W)).obj}
    [Nontrivial z'.1] (m : (pairAtlas L de).obj z ⟶ (pairAtlas L de').obj z') :
    de = de' ∧ (algSpec (CommRingCat.of k)).map ((picardSquare X).p.map m).op ≫ z.2 = z'.2 := by
  obtain ⟨d, e⟩ := de
  obtain ⟨d', e'⟩ := de'
  let m₁ := (picardSquareFst X).map m
  let m₂ := (picardSquareSnd X).map m
  have : Nontrivial ((picardSquareFst X).obj ((pairAtlas L (d', e')).obj z')).base :=
    inferInstanceAs (Nontrivial z'.1)
  have : Nontrivial ((picardSquareSnd X).obj ((pairAtlas L (d', e')).obj z')).base :=
    inferInstanceAs (Nontrivial z'.1)
  obtain rfl : d = d' := eq_of_hasFibreDegree
    (hasFibreDegree_of_hom m₁ (hasDegree_familyAtlas (hL d).hasFibreDegree _))
    (hasDegree_familyAtlas (hL d').hasFibreDegree _)
  obtain rfl : e = e' := eq_of_hasFibreDegree
    (hasFibreDegree_of_hom m₂ (hasDegree_familyAtlas (hL e).hasFibreDegree _))
    (hasDegree_familyAtlas (hL e').hasFibreDegree _)
  refine ⟨rfl, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans ((hL d).eq_of_hom m₁)
  · have h := (hL e).eq_of_hom m₂
    have hb : m₂.base = ((picardSquare X).p.map m : z.1 ⟶ z'.1) := by
      refine (base_snd m).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [hb] at h
    exact (Category.assoc _ _ _).trans h

/-- **A pair of given degrees trivial along `x` receives a morphism from the atlas.** -/
theorem exists_pairAtlas_hom (q : (picardSquare X).obj) {de : ℤ × ℤ} (hd : HasBidegree X de q)
    (h₁ : IsTrivialised ((evaluationAt x).obj ((picardSquareFst X).obj q)))
    (h₂ : IsTrivialised ((evaluationAt x).obj ((picardSquareSnd X).obj q))) :
    ∃ (z : (schemePrestack (W ⊗ W)).obj) (m : (pairAtlas L de).obj z ⟶ q)
      (h : (picardSquare X).p.obj ((pairAtlas L de).obj z) = (picardSquare X).p.obj q),
      (picardSquare X).p.map m = eqToHom h := by
  obtain ⟨p₁, m₁, hm₁⟩ := (hL de.1).exists_hom _ hd.1 h₁
  obtain ⟨p₂, m₂, hm₂⟩ := (hL de.2).exists_hom _ hd.2 h₂
  let c := eqToHom ((picardSquareSnd X).w_obj q)
  let p₂' : (algSpec (CommRingCat.of k)).obj (op ((picardSquareFst X).obj q).base) ⟶ W :=
    (algSpec (CommRingCat.of k)).map c.op ≫ p₂
  let p : (algSpec (CommRingCat.of k)).obj (op ((picardSquareFst X).obj q).base) ⟶ W ⊗ W :=
    lift p₁ p₂'
  let z : (schemePrestack (W ⊗ W)).obj := ⟨_, p⟩
  let z₁ : (schemePrestack W).obj := ⟨_, p₁⟩
  let z₂ : (schemePrestack W).obj := ⟨_, p₂⟩
  let i₁ : ((ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map (fst W W))).obj z) ⟶ z₁ :=
    CategoryOfElements.homMk _ _ (𝟙 _) (by
      change (algSpec (CommRingCat.of k)).map (𝟙 _ : _ ⟶ _).op ≫ (p ≫ fst W W) = p₁
      rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp, lift_fst])
  let i₂ : ((ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map (snd W W))).obj z) ⟶ z₂ :=
    CategoryOfElements.homMk _ _ (eqToHom ((picardSquareSnd X).w_obj q).symm) (by
      change (algSpec (CommRingCat.of k)).map _ ≫ (p ≫ snd W W) = p₂
      rw [lift_snd]
      have hc : c ≫ eqToHom ((picardSquareSnd X).w_obj q).symm = 𝟙 _ := eqToHom_trans _ _
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p₂) ?_).trans (Category.id_comp p₂))
      exact ((algSpec (CommRingCat.of k)).map_comp _ c.op).symm.trans
        ((congrArg (fun t => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op t)) hc).trans
          ((algSpec (CommRingCat.of k)).map_id _)))
  let f₁ : (picardSquareFst X).obj ((pairAtlas L de).obj z) ⟶ (picardSquareFst X).obj q :=
    (familyAtlas (L de.1)).map i₁ ≫ m₁
  let f₂ : (picardSquareSnd X).obj ((pairAtlas L de).obj z) ⟶ (picardSquareSnd X).obj q :=
    (familyAtlas (L de.2)).map i₂ ≫ m₂
  have b₁ : (picardPrestack X).p.map f₁ = 𝟙 _ := by
    change 𝟙 _ ≫ m₁.base = _
    rw [hm₁]
    exact Category.id_comp _
  have b₂ : (picardPrestack X).p.map f₂ = eqToHom ((picardSquareSnd X).w_obj q).symm := by
    change eqToHom ((picardSquareSnd X).w_obj q).symm ≫ m₂.base = _
    rw [hm₂]
    exact Category.comp_id _
  have hq : q.iso.hom = eqToHom ((picardSquareSnd X).w_obj q).symm := by
    exact (@IsHomLift.fac' _ _ _ _ (ClassicalPrestack.base k).p _ _ _ _ (𝟙 _) q.iso.hom
        q.isHomLift).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
  refine ⟨z, ⟨f₁, f₂, ?_⟩, rfl, b₁⟩
  refine (congrArg (· ≫ q.iso.hom) b₁).trans ((Category.id_comp _).trans (hq.trans ?_))
  exact b₂.symm.trans (Category.id_comp ((picardPrestack X).p.map f₂)).symm

/-- **Every pair receives, Zariski locally, a morphism from the atlas.** -/
theorem exists_smooth_reach_atlasPoint (q : (picardSquare X).obj)
    (p : PrimeSpectrum ((picardSquare X).p.obj q)) :
    ∃ (i : Σ _ : ℤ × ℤ, (schemePrestack (W ⊗ W)).obj) (b : (picardSquare X).obj) (m : q ⟶ b),
      Nonempty (atlasPoint L i ⟶ b) ∧ ((picardSquare X).p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap ((picardSquare X).p.map m).hom.toRingHom) := by
  let q₁ := (picardSquareFst X).obj q
  let q₂ := (picardSquareSnd X).obj q
  let c := CommAlgCat.algEquivOfIso (eqToIso ((picardSquareSnd X).w_obj q))
  let P : PrimeSpectrum q₂.base := PrimeSpectrum.comap c.toAlgHom.toRingHom p
  obtain ⟨n, e, he, hd⟩ := exists_degree_cover q₁
  obtain ⟨n', e', he', hd'⟩ := exists_degree_cover q₂
  have hone : ∀ {A : Type u} [CommRing A] (Q : PrimeSpectrum A) {n : ℕ} {e : Fin n → A},
      CompleteOrthogonalIdempotents e → ∃ l, e l ∉ Q.asIdeal := fun Q _ e h => by
    by_contra hh
    simp only [not_exists, not_not] at hh
    refine Q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← h.complete]
    exact Ideal.sum_mem _ fun l _ => hh l
  obtain ⟨l, hl⟩ := hone p he
  obtain ⟨l', hl'⟩ := hone P he'
  obtain ⟨t₁, ht₁, hu₁⟩ := exists_trivialised_of_isUnit ((evaluationAt x).obj q₁) p
  obtain ⟨t₂, ht₂, hu₂⟩ := exists_trivialised_of_isUnit ((evaluationAt x).obj q₂) P
  let a₁ : (picardSquare X).p.obj q := t₁
  let a₀ : (picardSquare X).p.obj q := e l
  let a₂ : q₂.base := t₂
  let T : (picardSquare X).p.obj q := (a₀ * a₁) * c (e' l' * a₂)
  have hT : T ∉ p.asIdeal := fun h => (p.2.mem_or_mem h).elim
    (fun h => (p.2.mem_or_mem h).elim hl ht₁)
    fun h => (P.2.mem_or_mem h).elim hl' ht₂
  let S : CommAlgCat.{u} k := CommAlgCat.of k (Localization.Away T)
  let f : (picardSquare X).p.obj q ⟶ S :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k ((picardSquare X).p.obj q) (Localization.Away T))
  obtain ⟨b, m, hm⟩ := (picardSquare X).exists_lift q f
  have hbS : (picardSquare X).p.obj b = S := IsHomLift.codomain_eq _ f m
  have hmf : (picardSquare X).p.map m = f ≫ eqToHom hbS.symm :=
    (IsHomLift.fac' _ f m).trans (Category.id_comp _)
  let m₁ := (picardSquareFst X).map m
  let m₂ := (picardSquareSnd X).map m
  have hm₂ : ∀ a : q₂.base, m₂.base.hom a =
      (eqToHom ((picardSquareSnd X).w_obj b).symm).hom (((picardSquare X).p.map m).hom (c a)) :=
    fun a => ConcreteCategory.congr_hom (base_snd m) a
  have hU : IsUnit (((picardSquare X).p.map m).hom T) := by
    rw [hmf]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away T) T).map
      (eqToHom hbS.symm).hom
  rw [map_mul, map_mul] at hU
  have hul := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hU)
  have hut := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hU)
  have hU' : IsUnit (m₂.base.hom (e' l' * a₂)) :=
    (hm₂ _).symm ▸ (isUnit_of_mul_isUnit_right hU).map
      (eqToHom ((picardSquareSnd X).w_obj b).symm).hom
  rw [map_mul] at hU'
  obtain ⟨d₁, z₁, ⟨ψ₁⟩⟩ := hd l _ m₁ (IsIdempotentElem.iff_eq_one_of_isUnit hul
    |>.1 ((he.idem l).map m₁.base.hom))
  obtain ⟨d₂, z₂, ⟨ψ₂⟩⟩ := hd' l' _ m₂ (IsIdempotentElem.iff_eq_one_of_isUnit
    (isUnit_of_mul_isUnit_left hU') |>.1 ((he'.idem l').map m₂.base.hom))
  obtain ⟨z, ψ, -, -⟩ := exists_pairAtlas_hom hL b (de := (d₁, d₂))
    ⟨hasFibreDegree_of_hom ψ₁ z₁.fiber.property, hasFibreDegree_of_hom ψ₂ z₂.fiber.property⟩
    (hu₁ _ ((evaluationAt x).map m₁) hut)
    (hu₂ _ ((evaluationAt x).map m₂) (isUnit_of_mul_isUnit_right hU'))
  refine ⟨⟨(d₁, d₂), z⟩, b, m, ⟨ψ⟩, ?_, ?_⟩
  · rw [hmf]
    exact (show (algebraMap ((picardSquare X).p.obj q) (Localization.Away T)).Smooth from
      RingHom.Smooth.holdsForLocalizationAway (Localization.Away T) T).comp
        (RingHom.Smooth.of_bijective
          (f := (CommAlgCat.algEquivOfIso (eqToIso hbS.symm)).toAlgHom.toRingHom)
          (CommAlgCat.algEquivOfIso (eqToIso hbS.symm)).bijective)
  · rw [hmf]
    obtain ⟨P', hP'⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away T) T).ge hT
    exact ⟨PrimeSpectrum.comap
      (CommAlgCat.algEquivOfIso (eqToIso hbS)).toAlgHom.toRingHom P', by
        rw [← hP', ← PrimeSpectrum.comap_comp_apply]
        refine congrArg (PrimeSpectrum.comap · P') (RingHom.ext fun a => ?_)
        exact ConcreteCategory.congr_hom
          ((Category.assoc f _ _).trans ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans
            (Category.comp_id f))) a⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
