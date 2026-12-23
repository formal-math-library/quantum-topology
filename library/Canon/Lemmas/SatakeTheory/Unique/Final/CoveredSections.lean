import Canon.Lemmas.SatakeTheory.Unique.RegularObject.ValueSpaces
import Canon.Lemmas.SatakeTheory.Unique.RegularSections

/-!
# Sections with sums of values at one label are covered

Let the joins of the values of a monoidal functor to the objects over one label be rigid.  A section
with exterior products as values, a sum of values of the functor as value at one label and a split
convolution is covered by its values at tuples of steps.  So the maps between two such sections are
known at one label, and functors with isomorphic values have isomorphic regular objects.

## Main results

* `SatakeTheory.OneLabelFunctor.IsValueSection.isLocal`: the values belong to a class.
* `SatakeTheory.OneLabelFunctor.IsValueSection.isCovered`: sections are covered.
* `SatakeTheory.OneLabelFunctor.IsRegularCone.exists_iso_of_isValueSection`: regular objects of
  isomorphic functors.
* `SatakeTheory.OneLabelFunctor.IsRegularCone.natTrans_ext`: maps of regular objects.
-/

universe w v u v₁ u₁ v₂ u₂ v' u' t t'

open CategoryTheory Functor Limits Pretriangulated MonoidalCategory Opposite InfinityCat
  LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

section

variable {O : Type u} [Category.{v} O] {𝒯 : O → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {S : Stratification 𝒯} {𝒥 𝒥' 𝒩 : ∀ X, ObjectProperty (𝒯 X)}

/-- Two classes that are rigid with a third one are so together. -/
theorem Stratification.IsRigid.or (h : S.IsRigid 𝒥 𝒩) (h' : S.IsRigid 𝒥' 𝒩) :
    S.IsRigid (fun X J => 𝒥 X J ∨ 𝒥' X J) 𝒩 where
  source f hf J hJ := hJ.imp (h.source f hf J) (h'.source f hf J)
  target := h.target
  shift := h.shift
  eq_zero_of_isStratum hU _ _ hJ hN φ := hJ.elim (fun hJ => h.eq_zero_of_isStratum hU hJ hN φ)
    fun hJ => h'.eq_zero_of_isStratum hU hJ hN φ
  eq_zero_of_toOpen hJ hN φ hφ := hJ.elim (fun hJ => h.eq_zero_of_toOpen hJ hN φ hφ)
    fun hJ => h'.eq_zero_of_toOpen hJ hN φ hφ

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ O} {M : S.Realisation P} {H : O ⥤ 𝒳} {N : O → O}
  {c : ∀ X, N X ⟶ X} {𝒰 : ObjectProperty O}

/-- Sections are covered by larger classes. -/
theorem Stratification.Realisation.IsCovered.mono (hH : M.IsCovered H c 𝒥 𝒩 𝒰)
    (h : ∀ X J, 𝒥 X J → 𝒥' X J) : M.IsCovered H c 𝒥' 𝒩 𝒰 where
  toIsLocal := hH.toIsLocal
  source f := by
    obtain ⟨J, p, hp, hJ⟩ := hH.source f
    exact ⟨J, p, hp, h _ _ hJ⟩
  exists_split := hH.exists_split

end

namespace OneLabelFunctor

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {R : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata R}
  {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {M : h.stratification.Realisation P} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C P} (hP : HasTuples P) {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)}
  (hs : ∀ {Λ : Type t} {E : Λ → 𝒳} {K : 𝒳} (κ : ∀ l, E l ⟶ K),
    (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum P (steps 1) κ → KeepsSums P κ)
  (h𝒩 : ∀ {X : FactorisationOperad.{w}} {N : 𝒯 X}, (∀ {U : FactorisationOperad.{w}} {r : X ⟶ U},
    IsUnaryMap r → (∃ c, IsSeparateAt U c) → IsCoproductOfJoins.{t} F M ((R r).obj N)) → 𝒩 X N)
  {H H' : FactorisationOperad.{w} ⥤ 𝒳}
  (hH : IsValueSection.{w, v, u, v₁, u₁, t} F h.stratification.restriction H)

include hP hs h𝒩 hH

/-- **The values of sections** with sums of values at one label belong to a class, and restrictions
to separate labels are universal. -/
theorem IsValueSection.isLocal : M.IsLocal H 𝒩 IsSeparate where
  isHomLift := hH.isHomLift_map
  target X := by
    obtain ⟨A, i, hi, hA⟩ := hH.isIn hP (fun κ => hs κ) h𝒩 X
    exact ⟨A, i, hi, hA⟩
  isStronglyCocartesian := hH.isStronglyCocartesian

/-- **Sections with sums of values at one label are covered** by their values at steps. -/
theorem IsValueSection.isCovered (hm : IsSplitOver P convolvePair (H.map convolvePair)) :
    M.IsCovered H joinLabels (tupleImages M fun D => D = H.obj (steps 1)) 𝒩 IsSeparate :=
  hH.toIsExteriorSection.isCovered hP hm (hH.isLocal hP hs h𝒩)

omit h𝒩 in
/-- **Universal images of tuples of copies of the value at one label** are rigid. -/
theorem IsValueSection.isRigid (hR : h.stratification.IsRigid 𝒥 𝒩)
    (h𝒥 : ∀ {X : FactorisationOperad.{w}} {J : 𝒯 X}, IsCoproductOfJoins.{t} F M J → 𝒥 X J) :
    h.stratification.IsRigid (tupleImages M fun D => D = H.obj (steps 1)) 𝒩 := by
  obtain ⟨Λ, V, κ, hκ, hsum, o, -⟩ := hH.isValueSum
  have : Nonempty Λ := ⟨o⟩
  have := hH.isHomLift_map (𝟙 (steps 1))
  exact (isRigid_tupleImages hR h𝒥).of_keepsSums hP (IsHomLift.domain_eq P (𝟙 (steps 1))
    (H.map (𝟙 (steps 1)))) (fun l => ⟨V l, rfl⟩) hκ (hs κ hκ hsum)

variable (hR : h.stratification.IsRigid 𝒥 𝒩)
  (h𝒥 : ∀ {X : FactorisationOperad.{w}} {J : 𝒯 X}, IsCoproductOfJoins.{t} F M J → 𝒥 X J)
  (hm : IsSplitOver P convolvePair (H.map convolvePair))
  (hH' : IsValueSection.{w, v, u, v₁, u₁, t} F h.stratification.restriction H')
  {G G' : OneLabelFunctor C P} {D : Cᵒᵖ ⥤ Type t'}
  {m : ∀ {V W : C}, D.obj (op V) → D.obj (op W) → D.obj (op (V ⊗ W))}
  {κ : ∀ {V : C}, D.obj (op V) → (G.toFunctor.obj V ⟶ H.obj (steps 1))}
  {κ' : ∀ {V : C}, D.obj (op V) → (G'.toFunctor.obj V ⟶ H'.obj (steps 1))}
  (hκ : G.IsRegularCone m H κ)

include hR h𝒥 hm hH' hκ

/-- **Maps of regular objects** are known on the values of the functor. -/
theorem IsRegularCone.natTrans_ext {β β' : H ⟶ H'} (hβ : ∀ X, P.IsHomLift (𝟙 X) (β.app X))
    (hβ' : ∀ X, P.IsHomLift (𝟙 X) (β'.app X))
    (h : ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ β.app (steps 1) = κ ξ ≫ β'.app (steps 1)) : β = β' :=
  hH.toIsExteriorSection.natTrans_ext hP.hasMembers hH'.toIsExteriorSection
    (HasColourStrata.isSeparated _ (hH.isRigid hP hs hR h𝒥)) (hH.isCovered hP hs h𝒩 hm)
    (hH'.isLocal hP hs h𝒩) hβ hβ' (hκ.hom_ext (hβ _) (hβ' _) h)

/-- **Isomorphic functors have isomorphic regular objects**, over all tuples. -/
theorem IsRegularCone.exists_iso_of_isValueSection
    (hm' : IsSplitOver P convolvePair (H'.map convolvePair)) (hκ' : G'.IsRegularCone m H' κ')
    (e : G.toFunctor ≅ G'.toFunctor) (he : ∀ V, P.IsHomLift (𝟙 (steps 1)) (e.hom.app V))
    (hmul : ∀ (V W : C) (h : G.pair V W ⟶ G'.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
      h ≫ G'.fst V W = G.fst V W ≫ e.hom.app V → h ≫ G'.snd V W = G.snd V W ≫ e.hom.app W →
        h ≫ G'.mul V W = G.mul V W ≫ e.hom.app (V ⊗ W)) :
    ∃ β : H ≅ H', (∀ X, P.IsHomLift (𝟙 X) (β.hom.app X)) ∧
      ∀ {V : C} (ξ : D.obj (op V)), κ ξ ≫ β.hom.app (steps 1) = e.hom.app V ≫ κ' ξ :=
  hκ.exists_iso hP hH.toIsExteriorSection hH'.toIsExteriorSection
    (HasColourStrata.isSeparated _ ((hH.isRigid hP hs hR h𝒥).or (hH'.isRigid hP hs hR h𝒥)))
    ((hH.isCovered hP hs h𝒩 hm).mono fun _ _ => Or.inl) hκ'
    ((hH'.isCovered hP hs h𝒩 hm').mono fun _ _ => Or.inr) e he hmul

end OneLabelFunctor

end SatakeTheory
