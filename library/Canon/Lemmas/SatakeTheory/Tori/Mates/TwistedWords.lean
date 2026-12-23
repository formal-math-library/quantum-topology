import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActionOnArrows

/-!
# Couniversal arrows and words that act by equivalences

An arrow `F U ⟶ M` is couniversal if every arrow from an image to `M` factors through it in one
way.  Words that act by equivalences keep couniversal arrows.  A word that commutes with enough of
these keeps couniversal arrows as soon as it does so for the arrows out of few objects.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main results

* `SatakeTheory.bijective_actHom_of_isEquivalence`
* `SatakeTheory.bijective_actHom_of_couniversal`
* `SatakeTheory.WordProduct.bijective_actHom`
* `SatakeTheory.bijective_actHom_of_twists`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category SegalAction

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (F : LinearHom q r r') (hr : IsTensored q r o T) (hr' : IsTensored q r' o T)

/-- **Words that act by equivalences keep couniversal arrows.** -/
theorem bijective_actHom_of_isEquivalence (W : Word q o T) [(act hr W).IsEquivalence]
    [(act hr' W).Full] [(act hr' W).Faithful] {U : (r ⋙ q).Fiber o} {M : (r' ⋙ q).Fiber o}
    {c : F.fibreFunctor.obj U ⟶ M}
    (hc : ∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c)
    (V : (r ⋙ q).Fiber o) : Function.Bijective fun d : V ⟶ hr.valueFiber W U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' W c := by
  let E := act hr W
  let i : E.obj (E.objPreimage V) ≅ V := E.objObjPreimageIso V
  have hE (V : (r ⋙ q).Fiber o) : Function.Bijective (E.map : (V ⟶ U) → _) :=
    ⟨E.map_injective, E.map_surjective⟩
  have hE' (X : (r' ⋙ q).Fiber o) : Function.Bijective ((act hr' W).map : (X ⟶ M) → _) :=
    ⟨(act hr' W).map_injective, (act hr' W).map_surjective⟩
  have := F.isIso_comp hr hr' W (E.objPreimage V)
  let k : (act hr' W).obj (F.fibreFunctor.obj (E.objPreimage V)) ≅ F.fibreFunctor.obj V :=
    (@asIso _ _ _ _ (F.comp hr hr' W (E.objPreimage V)) this).symm ≪≫ F.fibreFunctor.mapIso i
  refine (Function.Bijective.of_comp_iff _ (i.homFromEquiv.bijective.comp (hE _))).1
    ((congrArg Function.Bijective (funext fun d => ?_)).mp
      (k.homFromEquiv.bijective.comp ((hE' _).comp (hc (E.objPreimage V)))))
  refine (assoc _ _ _).trans ((congrArg (F.fibreFunctor.map i.inv ≫ ·)
    (map_valueMap_comp_actHom F hr hr' W d c).symm).trans ?_)
  exact (assoc _ _ _).symm.trans (congrArg (· ≫ actHom F hr hr' W c)
    (F.fibreFunctor.map_comp i.inv (E.map d)).symm)

/-- A word keeps a couniversal arrow as soon as it keeps another one to an isomorphic object. -/
theorem bijective_actHom_of_couniversal {U U' : (r ⋙ q).Fiber o} {M M' : (r' ⋙ q).Fiber o}
    {c : F.fibreFunctor.obj U ⟶ M} {c' : F.fibreFunctor.obj U' ⟶ M'}
    (hc : ∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c)
    (hc' : ∀ V, Function.Bijective fun d : V ⟶ U' => F.fibreFunctor.map d ≫ c') (i : M ≅ M')
    {W : Word q o T} {V : (r ⋙ q).Fiber o}
    (h : Function.Bijective fun d : V ⟶ hr.valueFiber W U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' W c) :
    Function.Bijective fun d : V ⟶ hr.valueFiber W U' =>
      F.fibreFunctor.map d ≫ actHom F hr hr' W c' := by
  obtain ⟨u, hu⟩ := (hc' U).2 (c ≫ i.hom)
  change F.fibreFunctor.map u ≫ c' = c ≫ i.hom at hu
  have : IsIso u := isIso_of_yoneda_map_bijective u fun V =>
    (Function.Bijective.of_comp_iff' (hc' V) _).1 ((congrArg Function.Bijective
      (funext fun d => by simp [hu])).mp (i.homToEquiv.bijective.comp (hc V)))
  let a : hr.valueFiber W U ≅ hr.valueFiber W U' := (act hr W).mapIso (asIso u)
  let b : hr'.valueFiber W M ≅ hr'.valueFiber W M' := (act hr' W).mapIso i
  refine (Function.Bijective.of_comp_iff _ a.homToEquiv.bijective).1
    ((congrArg Function.Bijective (funext fun d => ?_)).mp (b.homToEquiv.bijective.comp h))
  have key := (map_valueMap_comp_actHom F hr hr' W u c').trans
    ((congrArg (actHom F hr hr' W) hu).trans (actHom_comp F hr hr' W c i.hom))
  exact (assoc _ _ _).trans ((congrArg (F.fibreFunctor.map d ≫ ·) key.symm).trans
    ((assoc _ _ _).symm.trans (congrArg (· ≫ _) (F.fibreFunctor.map_comp d a.hom).symm)))

/-- A product of words keeps a couniversal arrow if its factors do so, one after the other. -/
theorem WordProduct.bijective_actHom {A O W : Word q o T} (P : WordProduct A O W)
    {U : (r ⋙ q).Fiber o} {M : (r' ⋙ q).Fiber o} {c : F.fibreFunctor.obj U ⟶ M}
    {V : (r ⋙ q).Fiber o} (h : Function.Bijective fun d : V ⟶ hr.valueFiber O (hr.valueFiber W U) =>
      F.fibreFunctor.map d ≫ actHom F hr hr' O (actHom F hr hr' W c)) :
    Function.Bijective fun d : V ⟶ hr.valueFiber A U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' A c := by
  refine (Function.Bijective.of_comp_iff' (P.iso hr' M).homToEquiv.bijective _).1
    ((congrArg Function.Bijective (funext fun d => ?_)).mp
      (h.comp (P.iso hr U).homToEquiv.bijective))
  exact (congrArg (· ≫ _) (F.fibreFunctor.map_comp d _)).trans ((assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (P.map_iso_comp F hr hr' c)).trans (assoc _ _ _).symm))

/-- **A word that commutes with enough words that keep couniversal arrows** keeps them if their
images are couniversal among the arrows out of some objects. -/
theorem bijective_actHom_of_twists {R : (r' ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o}
    (adj : F.fibreFunctor ⊣ R) {𝒢 : Type*} [Category* 𝒢] (t : 𝒢 ⥤ (r ⋙ q).Fiber o)
    {W : Word q o T} {L : Type*} {O A : L → Word q o T} (P : ∀ l, WordProduct (A l) (O l) W)
    (P' : ∀ l, WordProduct (A l) W (O l))
    (hk : ∀ l {U : (r ⋙ q).Fiber o} {M : (r' ⋙ q).Fiber o} {c : F.fibreFunctor.obj U ⟶ M},
      (∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c) → ∀ V,
        Function.Bijective fun d : V ⟶ hr.valueFiber (O l) U =>
          F.fibreFunctor.map d ≫ actHom F hr hr' (O l) c)
    (hO : ∀ {V V' : (r ⋙ q).Fiber o} (v : V ⟶ V'),
      (∀ l, IsColocal t (valueMap hr (𝟙 (O l)) v)) → IsIso v)
    (hW : ∀ {U : (r ⋙ q).Fiber o} {M : (r' ⋙ q).Fiber o} {c : F.fibreFunctor.obj U ⟶ M},
      (∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c) → ∀ G,
        Function.Bijective fun d : t.obj G ⟶ hr.valueFiber W U =>
          F.fibreFunctor.map d ≫ actHom F hr hr' W c)
    {U : (r ⋙ q).Fiber o} {M : (r' ⋙ q).Fiber o} {c : F.fibreFunctor.obj U ⟶ M}
    (hc : ∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c)
    (V : (r ⋙ q).Fiber o) : Function.Bijective fun d : V ⟶ hr.valueFiber W U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' W c := by
  let M' := hr'.valueFiber W M
  have hc' (V : (r ⋙ q).Fiber o) : Function.Bijective fun d : V ⟶ R.obj M' =>
      F.fibreFunctor.map d ≫ adj.counit.app M' :=
    (congrArg Function.Bijective (funext fun d => adj.homEquiv_counit V M' d)).mp
      (adj.homEquiv V M').symm.bijective
  obtain ⟨m, hm⟩ := (hc' _).2 (actHom F hr hr' W c)
  have : IsIso m := hO m fun l G => by
    let a := ((P l).iso hr U).symm ≪≫ (P' l).iso hr U
    let b := ((P' l).iso hr' M).symm ≪≫ (P l).iso hr' M
    have key : F.fibreFunctor.map a.hom ≫ actHom F hr hr' W (actHom F hr hr' (O l) c) ≫ b.hom =
        actHom F hr hr' (O l) (actHom F hr hr' W c) := by
      rw [← cancel_epi (F.fibreFunctor.map ((P l).iso hr U).hom), (P l).map_iso_comp,
        ← Functor.map_comp_assoc]
      have h : ((P l).iso hr U).hom ≫ a.hom = ((P' l).iso hr U).hom :=
        Iso.hom_inv_id_assoc _ _
      rw [h, reassoc_of% (P' l).map_iso_comp F hr hr' c]
      exact congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)
    refine (Function.Bijective.of_comp_iff'
      (hk l hc' _) _).1
        ((congrArg Function.Bijective (funext fun d => ?_)).mp (b.homToEquiv.bijective.comp
          ((hW (hk l hc) G).comp
            a.homToEquiv.bijective)))
    have h₁ := (map_valueMap_comp_actHom F hr hr' (O l) m (adj.counit.app M')).trans
      ((congrArg (actHom F hr hr' (O l)) hm).trans key.symm)
    refine Eq.trans ?_ ((congrArg (F.fibreFunctor.map d ≫ ·) h₁.symm).trans
      ((assoc _ _ _).symm.trans (congrArg (· ≫ _) (F.fibreFunctor.map_comp _ _).symm)))
    exact (congrArg (· ≫ b.hom) ((congrArg (· ≫ _) (F.fibreFunctor.map_comp _ _)).trans
      (assoc _ _ _))).trans ((assoc _ _ _).trans (congrArg (_ ≫ ·) (assoc _ _ _)))
  refine (congrArg Function.Bijective (funext fun d => ?_)).mp
    ((hc' V).comp (asIso m).homToEquiv.bijective)
  exact (congrArg (· ≫ _) (F.fibreFunctor.map_comp d m)).trans ((assoc _ _ _).trans
    (congrArg (_ ≫ ·) hm))

end SatakeTheory
