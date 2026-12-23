import Canon.Lemmas.SatakeTheory.Existence.Duals.JoinsOfSums
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidCoproducts
import Canon.Lemmas.SatakeTheory.Existence.KeptSums
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.ValueSections

/-!
# Mapping spaces between sections with sums of values at one label

Let a family over the operators of the factorisation operad have triangulated fibres with strata,
and let the joins of the values of a monoidal functor to the objects over one label be rigid.  The
values of a section with exterior products as values, and a sum of values of the functor as value
at one label, are coproducts of joins of values over disjoint labels.  So the mapping spaces between
the values of two such sections are discrete.

## Main results

* `SatakeTheory.OneLabelFunctor.isCoproductOfJoins_of_keepsSums`: joins of sums of values.
* `SatakeTheory.OneLabelFunctor.IsValueSection.isIn`: the values of sections.
* `SatakeTheory.OneLabelFunctor.IsValueSection.exists_filler_mapSpace`: discrete mapping spaces.
-/

universe w v u v₁ u₁ v' u' t

open CategoryTheory Functor Limits Pretriangulated MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {R : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata R}
  {𝒳 : Type u} [Category.{v} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {M : h.stratification.Realisation P} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C P} (hP : HasTuples P)

include hP in
/-- **Joins of copies of a sum of values** to one colour are coproducts of joins of values. -/
theorem isCoproductOfJoins_of_keepsSums {K T : 𝒳} {p : ℕ} {Λ : Type t} {V : Λ → C}
    {κ : ∀ l, F.toFunctor.obj (V l) ⟶ K} (hκ : ∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l))
    (hs : KeepsSums P κ) {m : Fin p → (T ⟶ K)} (hK : P.obj K = steps 1) (hT : P.obj T = steps p)
    (hm : ∀ b, P.IsStronglyCocartesian (singleStep b) (m b)) {d : FactorisationColour.{w}}
    {f : steps p ⟶ single d} {J : 𝒯 (single d)} {a : T ⟶ (M.incl _).obj J}
    (ha : P.IsStronglyCocartesian f a) : IsCoproductOfJoins.{t} F M J := by
  obtain ⟨q, g, φ, hφ, o, rfl⟩ := exists_select_word f
  obtain ⟨T₁, s, hs₁⟩ := hP.hasImages (selectSteps g) T hT
  have hT₁ : P.obj T₁ = steps q := IsHomLift.codomain_eq P (selectSteps g) s
  choose m₁ hm₁ e₁ using fun i => exists_fac hs₁ (hm (g i)).toIsHomLift
    (selectSteps_singleStep g i).symm
  have hm₁' (i) : P.IsStronglyCocartesian (singleStep i) (m₁ i) :=
    isStronglyCocartesian_of_fac hs₁ (hm₁ i) ((e₁ i).symm ▸ hm (g i))
      (selectSteps_singleStep g i).symm
  obtain ⟨a₁, ha₁, rfl⟩ := exists_fac hs₁ ha.toIsHomLift rfl
  have ha₁' := isStronglyCocartesian_of_fac hs₁ ha₁ ha rfl
  choose T' e t hT' he ht hte using fun x : Fin q → Λ =>
    exists_valueTuple hP hT₁ hm₁' (fun i => κ (x i)) fun i => hκ (x i)
  have hsum := hs.isSumOver_tuple hP.hasStepTuples hK hκ hT₁ m₁ hm₁' e he t ht hte
  choose G b hb using fun x => hP.hasImages (word φ hφ o) (T' x) (hT' x)
  choose i hi hbi using fun x => exists_fac (g := 𝟙 (single d)) (hb x)
    (isHomLift_comp (ht x) ha₁ (Category.id_comp _).symm) (Category.comp_id _).symm
  have hj := hsum.of_isStronglyCocartesian (index_word_ne_none hφ o) hb ha₁' hi hbi
  exact ⟨_, G, i, hi, fun D hD ψ hψ => hj (𝟙 (single d)) (fun _ => Option.some_ne_none _) hD ψ hψ,
    fun x => ⟨q, V ∘ x, word φ hφ o, T' x, b x, isValueTuple_of_members (hT' _) (he _), hb x⟩⟩

/-- Joins of values are coproducts of one join. -/
theorem IsValueJoin.isCoproductOfJoins {p : ℕ} {V : Fin p → C} {X : FactorisationOperad.{w}}
    {f : steps p ⟶ X} {J : 𝒯 X} (hJ : F.IsValueJoin V f ((M.incl X).obj J)) :
    IsCoproductOfJoins.{t} F M J := by
  refine ⟨PUnit, fun _ => (M.incl X).obj J, fun _ => 𝟙 _, fun _ => IsHomLift.id (M.obj_incl J),
    fun D _ φ hφ => ⟨φ ⟨⟩, ⟨hφ _, fun _ => Category.id_comp _⟩, fun ψ hψ => ?_⟩,
    fun _ => ⟨p, V, f, hJ⟩⟩
  exact (Category.id_comp ψ).symm.trans (hψ.2 ⟨⟩)

/-- **Joins of values are rigid** if coproducts of them are. -/
theorem isRigid_tupleImages {𝒥 𝒩 : ∀ X, ObjectProperty (𝒯 X)} (hR : h.stratification.IsRigid 𝒥 𝒩)
    (h𝒥 : ∀ {X : FactorisationOperad.{w}} {J : 𝒯 X}, IsCoproductOfJoins.{t} F M J → 𝒥 X J) :
    h.stratification.IsRigid (tupleImages M fun D => ∃ V, D = F.toFunctor.obj V) 𝒩 := by
  have key : ∀ {X : FactorisationOperad.{w}} {J : 𝒯 X},
      tupleImages M (fun D => ∃ V, D = F.toFunctor.obj V) X J → 𝒥 X J := by
    rintro X J ⟨p, T, D, e, f, φ, he, hD, hφ⟩
    choose V hV using hD
    obtain rfl : D = fun a => F.toFunctor.obj (V a) := funext hV
    have hT : P.obj T = steps p := IsHomLift.domain_eq P f φ
    exact h𝒥 (IsValueJoin.isCoproductOfJoins ⟨T, φ, isValueTuple_of_members hT he, hφ⟩)
  exact
  { source f _ J := fun ⟨p, T, D, e, g, φ, he, hD, hφ⟩ =>
      ⟨p, T, D, e, g ≫ f, φ ≫ (M.push f).app J, he, hD,
        isStronglyCocartesian_comp hφ (M.isStronglyCocartesian f J) rfl⟩
    target := hR.target
    shift := hR.shift
    eq_zero_of_isStratum hU _ _ hJ hN φ := hR.eq_zero_of_isStratum hU (key hJ) hN φ
    eq_zero_of_toOpen hJ hN φ hφ := hR.eq_zero_of_toOpen (key hJ) hN φ hφ }

namespace IsValueSection

variable {H : FactorisationOperad.{w} ⥤ 𝒳} {𝒩 : ∀ X, ObjectProperty (𝒯 X)}

include hP in
/-- **The values of sections** with sums of values at one label belong to the classes that are given
by coproducts of joins of values over disjoint labels. -/
theorem isIn (hH : IsValueSection.{w, v, u, v₁, u₁, t} F h.stratification.restriction H)
    (hs : ∀ {Λ : Type t} {E : Λ → 𝒳} (κ : ∀ l, E l ⟶ H.obj (steps 1)),
      (∀ l, P.IsHomLift (𝟙 (steps 1)) (κ l)) → IsFiberSum P (steps 1) κ → KeepsSums P κ)
    (h𝒩 : ∀ {X : FactorisationOperad.{w}} {N : 𝒯 X}, (∀ {U : FactorisationOperad.{w}} {r : X ⟶ U},
      IsUnaryMap r → (∃ c, IsSeparateAt U c) → IsCoproductOfJoins.{t} F M ((R r).obj N)) → 𝒩 X N)
    (X : FactorisationOperad.{w}) : M.IsIn 𝒩 X (H.obj X) := by
  obtain ⟨Λ, V, κ, hκ, hsum, -⟩ := hH.isValueSum
  have hobj : ∀ Y, P.obj (H.obj Y) = Y := fun Y =>
    congrArg (fun G => G.obj Y) hH.toIsExteriorSection.comp_eq
  obtain ⟨A, i, hi⟩ := M.exists_iso (H.obj X) (hobj X)
  refine ⟨A, i, hi, h𝒩 fun {U r} hr ⟨c, hc⟩ => ?_⟩
  obtain ⟨d, rfl⟩ := exists_eq_single hc.1
  have hU : IsSeparate (single d) := fun b => by
    rw [hc.1 b]
    exact hc.2
  have hHr := hH.isStronglyCocartesian r hr hU
  have hHj := hH.isStronglyCocartesian_join hU
  have hA : P.IsStronglyCocartesian r (i.hom ≫ (M.push r).app A) :=
    Stratification.Realisation.isStronglyCocartesian_iso_comp i hi (M.isStronglyCocartesian r A)
  obtain ⟨χ, hχ, e⟩ := exists_fac (g := 𝟙 (single d)) hHr hA.toIsHomLift (Category.comp_id _).symm
  have hχ' := isStronglyCocartesian_of_fac hHr hχ (e.symm ▸ hA) (Category.comp_id _).symm
  exact isCoproductOfJoins_of_keepsSums hP hκ (hs κ hκ hsum) (hobj _) (hobj _)
    (fun b => hH.isStronglyCocartesian_step b)
    (isStronglyCocartesian_comp (hH.isStronglyCocartesian_join hU) hχ' (Category.comp_id _).symm)

end IsValueSection

section Spaces

open Simplicial SSet
open SSet.Truncated (HomotopyCategory)

variable {E : SSet.{w}} {q : E ⟶ nerve FactorisationOperad.{w}} [InnerFibration q]
  {hq : IsCoCartesianFibration q}
  {hst : ∀ X : FactorisationOperad.{w}, IsStableCategory (fibreQCat q X).obj}
  {h : HasColourStrata fun {X Y} => fibreTransport hq hst (X := X) (Y := Y)}
  {F : OneLabelFunctor C (indexFunctor q)} {𝒥 𝒩 : ∀ X, ObjectProperty (StableHomotopy (hst X))}
  {H H' : FactorisationOperad.{w} ⥤ ((truncation 2).obj E).HomotopyCategory}

/-- **Mapping spaces between the values of sections** with sums of values at one label are discrete
if joins of values are rigid. -/
theorem IsValueSection.exists_filler_mapSpace [HasZeroMorphisms C]
    (hP : HasTuples (indexFunctor q)) (hR : h.stratification.IsRigid 𝒥 𝒩)
    (h𝒥 : ∀ {X : FactorisationOperad.{w}} {J : StableHomotopy (hst X)},
      IsCoproductOfJoins.{t} F h.realisation J → 𝒥 X J)
    (h𝒩 : ∀ {X : FactorisationOperad.{w}} {N : StableHomotopy (hst X)},
      (∀ {U : FactorisationOperad.{w}} {r : X ⟶ U}, IsUnaryMap r → (∃ c, IsSeparateAt U c) →
        IsCoproductOfJoins.{t} F h.realisation ((fibreTransport hq hst r).obj N)) → 𝒩 X N)
    (hs : ∀ {Λ : Type t} {D : Λ → ((truncation 2).obj E).HomotopyCategory}
      {K : ((truncation 2).obj E).HomotopyCategory} (κ : ∀ l, D l ⟶ K),
        (∀ l, (indexFunctor q).IsHomLift (𝟙 (steps 1)) (κ l)) →
          IsFiberSum (indexFunctor q) (steps 1) κ → KeepsSums (indexFunctor q) κ)
    (hH : IsValueSection.{w, w, w, v₁, u₁, t} F h.stratification.restriction H)
    (hH' : IsValueSection.{w, w, w, v₁, u₁, t} F h.stratification.restriction H')
    {X Y : FactorisationOperad.{w}} {x y : E _⦋0⦌} (hx : HomotopyCategory.mk x = H.obj X)
    (hy : HomotopyCategory.mk y = H'.obj Y) (n : ℕ)
    (β : (∂Δ[n + 2] : SSet.{w}) ⟶ E.mapSpace x y) :
    ∃ σ : Δ[n + 2] ⟶ E.mapSpace x y, ∂Δ[n + 2].ι ≫ σ = β := by
  refine (hH.isSumSection hP fun κ => hs κ).exists_filler_mapSpace (h := h) (𝒩 := 𝒩) hP
    (isRigid_tupleImages hR h𝒥) hx (hy ▸ hH'.isIn hP (fun κ => hs κ) h𝒩 Y) n β

end Spaces

end SatakeTheory.OneLabelFunctor

end
