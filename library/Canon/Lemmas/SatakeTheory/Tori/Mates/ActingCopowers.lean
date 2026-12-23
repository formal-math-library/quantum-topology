import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ColocalArrows
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActionOnArrows
import Canon.Lemmas.SatakeTheory.Tori.Mates.Copowers

/-!
# Words that act on copowers

A family of words acts on objects `O` and `K` of a second category, and acts as a copower along
arrows `u b : O ⟶ K`: the arrows between the values at `K` are families of arrows between the values
at `O`.  Then couniversal arrows `F U ⟶ N · K` are known as soon as `O` is the image of an object
`x`: up to colocal arrows, `U` is a coproduct of copies of `N · x`.  A word that keeps colocal
arrows hence keeps these couniversal arrows.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions

* `SatakeTheory.wordAction`, `SatakeTheory.wordValues`: the values of a family of words
* `SatakeTheory.WordProducts`: natural products of a word with the words of a family

## Main results

* `SatakeTheory.exists_arrow_of_copower`
* `SatakeTheory.bijective_actHom_of_copower`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category SegalAction Limits

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  {𝒢 𝒦 : Type*} [Category* 𝒢] [Category* 𝒦]

/-- The values of a family of words on a family of objects. -/
@[reducible] def wordAction (hr : IsTensored q r o T) (w : 𝒢 ⥤ Word q o T) (J : 𝒦 ⥤ (r ⋙ q).Fiber o) :
    𝒢 × 𝒦 ⥤ (r ⋙ q).Fiber o where
  obj x := hr.valueFiber (w.obj x.1) (J.obj x.2)
  map f := valueMap hr (w.map f.1) (J.map f.2)
  map_id x := by
    rw [prod_id_fst, prod_id_snd, w.map_id, J.map_id]
    exact valueMap_id hr _ _
  map_comp f g := by rw [prod_comp_fst, prod_comp_snd, w.map_comp, J.map_comp, valueMap_comp]

/-- The values of a family of words on an object. -/
@[reducible] def wordValues (hr : IsTensored q r o T) (w : 𝒢 ⥤ Word q o T) (m : (r ⋙ q).Fiber o) :
    𝒢 ⥤ (r ⋙ q).Fiber o where
  obj G := hr.valueFiber (w.obj G) m
  map t := valueMap hr (w.map t) (𝟙 m)
  map_id G := by rw [w.map_id]; exact valueMap_id hr _ m
  map_comp t u := by rw [w.map_comp, valueMap_comp, comp_id]

/-- Products of a word with the words of a family, which are natural. -/
structure WordProducts (W : Word q o T) (w : 𝒢 ⥤ Word q o T) where
  /-- The product, as a word of the family. -/
  shift : 𝒢 ⥤ 𝒢
  /-- It is a product. -/
  product (G : 𝒢) : WordProduct (w.obj (shift.obj G)) W (w.obj G)
  /-- The maps of the words with two parts. -/
  pairMap {G G' : 𝒢} (t : G ⟶ G') : (product G).pair ⟶ (product G').pair
  toProduct_comp {G G' : 𝒢} (t : G ⟶ G') :
    (product G).toProduct ≫ w.map (shift.map t) = pairMap t ≫ (product G').toProduct
  left_comp {G G' : 𝒢} (t : G ⟶ G') :
    (product G).cut.left = (pairMap t).hom ≫ (product G').cut.left
  right_comp {G G' : 𝒢} (t : G ⟶ G') :
    (product G).cut.right ≫ (w.map t).hom = (pairMap t).hom ≫ (product G').cut.right

/-- The action of the products is natural. -/
@[reassoc]
theorem WordProducts.iso_naturality (hr : IsTensored q r o T) {W : Word q o T}
    {w : 𝒢 ⥤ Word q o T} (P : WordProducts W w) {G G' : 𝒢} (t : G ⟶ G') {m n : (r ⋙ q).Fiber o}
    (x : m ⟶ n) : valueMap hr (w.map (P.shift.map t)) x ≫ ((P.product G').iso hr n).hom =
      ((P.product G).iso hr m).hom ≫ valueMap hr (𝟙 W) (valueMap hr (w.map t) x) :=
  (P.product G).iso_naturality hr (P.product G') (P.pairMap t) _ _ (P.toProduct_comp t)
    (P.left_comp t) (P.right_comp t) x

section

variable (F : LinearHom q r r') (hr : IsTensored q r o T) (hr' : IsTensored q r' o T)
  {w : 𝒢 ⥤ Word q o T} {J : 𝒦 ⥤ (r' ⋙ q).Fiber o} {O K : 𝒦} {B : Type*} {u : B → (O ⟶ K)}
  {x : (r ⋙ q).Fiber o}

/-- **The arrow of a copower.**  If `O` is the image of `x`, then a coproduct `S` of copies of `N`
gives an arrow from the image of `S · x` to `N · K`, which is couniversal among the arrows out of
images of values at `x`, and stays so under the action of words. -/
theorem exists_arrow_of_copower (h : ActsAsCopower (wordAction hr' w J) u)
    (j : F.fibreFunctor.obj x ≅ J.obj O)
    [PreservesColimitsOfShape (Discrete B) (wordValues hr w x ⋙ F.fibreFunctor)]
    {N S : 𝒢} {i : B → (N ⟶ S)} (hi : IsColimit (Cofan.mk S i)) :
    ∃ e : F.fibreFunctor.obj (hr.valueFiber (w.obj S) x) ⟶ hr'.valueFiber (w.obj N) (J.obj K),
      (∀ G, Function.Bijective fun t : G ⟶ S =>
        F.fibreFunctor.map ((wordValues hr w x).map t) ≫ e) ∧
      ∀ {W : Word q o T} (P : WordProducts W w) [PreservesColimitsOfShape (Discrete B) P.shift]
        (G : 𝒢), Function.Bijective fun t : G ⟶ P.shift.obj S =>
          F.fibreFunctor.map ((wordValues hr w x).map t ≫ ((P.product S).iso hr x).hom) ≫
            actHom F hr hr' W e := by
  obtain ⟨⟨E, hE⟩, hE'⟩ := h ⟨hi⟩
  let a (G : 𝒢) : F.fibreFunctor.obj (hr.valueFiber (w.obj G) x) ≅
      hr'.valueFiber (w.obj G) (J.obj O) :=
    @asIso _ _ _ _ (F.comp hr hr' (w.obj G) x) (F.isIso_comp hr hr' _ _) ≪≫
      (act hr' (w.obj G)).mapIso j
  have key {S G : 𝒢} (t : G ⟶ S) : F.fibreFunctor.map ((wordValues hr w x).map t) ≫ (a S).hom =
      (a G).hom ≫ (wordAction hr' w J).map (Prod.mkHom t (𝟙 O)) := by
    exact (map_word_comp_actHom F hr hr' (w.map t) j.hom).trans
      (congrArg (_ ≫ valueMap hr' (w.map t) ·) (J.map_id O).symm)
  refine ⟨(a S).hom ≫ E, fun G => ?_, fun {W} P _ G => ?_⟩
  · refine (congrArg Function.Bijective (funext fun t => ?_)).mp
      ((a G).symm.homFromEquiv.bijective.comp (hE' E hE G))
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ E) (key t).symm).trans (assoc _ _ _))
  · let i' (b : B) := P.shift.map (i b)
    have hi' : IsColimit (Cofan.mk (P.shift.obj S) i') :=
      isColimitCofanMkObjOfIsColimit P.shift _ i hi
    obtain ⟨⟨E', hE₁⟩, hE₂⟩ := h ⟨hi'⟩
    have hEE : E' ≫ ((P.product N).iso hr' (J.obj K)).hom =
        ((P.product S).iso hr' (J.obj O)).hom ≫ valueMap hr' (𝟙 W) E := by
      refine (cancel_epi (a (P.shift.obj S)).hom).1 (Cofan.IsColimit.hom_ext
        (isColimitCofanMkObjOfIsColimit (wordValues hr w x ⋙ F.fibreFunctor) _ i' hi') _ _
          fun b => ?_)
      change F.fibreFunctor.map ((wordValues hr w x).map (i' b)) ≫ _ =
        F.fibreFunctor.map ((wordValues hr w x).map (i' b)) ≫ _
      rw [reassoc_of% key (i' b), reassoc_of% key (i' b), reassoc_of% hE₁ b]
      have h₁ := P.iso_naturality hr' (i b) (𝟙 (J.obj O))
      have h₂ := P.iso_naturality hr' (𝟙 N) (J.map (u b))
      have h₃ := hE b
      simp only [CategoryTheory.Functor.map_id] at h₁ h₂ h₃ ⊢
      rw [reassoc_of% h₁, ← valueMap_map_comp, h₃, h₂]
    refine (congrArg Function.Bijective (funext fun t => ?_)).mp
      (((a G).symm.homFromEquiv.trans
        ((P.product N).iso hr' (J.obj K)).homToEquiv).bijective.comp (hE₂ E' hE₁ G))
    change ((a G).hom ≫ valueMap hr' (w.map t) (J.map (𝟙 O)) ≫ E') ≫
      ((P.product N).iso hr' (J.obj K)).hom = _
    have h₁ : actHom F hr hr' W ((a S).hom ≫ E) =
        actHom F hr hr' W (a S).hom ≫ valueMap hr' (𝟙 W) E := actHom_comp F hr hr' W _ E
    have h₂ := (P.product S).map_iso_comp F hr hr' j.hom
    rw [assoc, assoc, hEE, h₁, Functor.map_comp, assoc]
    refine ((reassoc_of% key t) _).symm.trans (congrArg (_ ≫ ·) ?_)
    exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans (assoc _ _ _))

/-- **Couniversal arrows to values of words on copowers** stay couniversal, on arrows out of values
of words, under the action of a word that keeps colocal arrows. -/
theorem bijective_actHom_of_copower (h : ActsAsCopower (wordAction hr' w J) u)
    (j : F.fibreFunctor.obj x ≅ J.obj O)
    [PreservesColimitsOfShape (Discrete B) (wordValues hr w x ⋙ F.fibreFunctor)]
    [(wordValues hr w x).Full] [(wordValues hr w x).Faithful] {N S : 𝒢} {i : B → (N ⟶ S)}
    (hi : IsColimit (Cofan.mk S i)) {U : (r ⋙ q).Fiber o}
    {c : F.fibreFunctor.obj U ⟶ hr'.valueFiber (w.obj N) (J.obj K)}
    (hc : ∀ V, Function.Bijective fun d : V ⟶ U => F.fibreFunctor.map d ≫ c)
    {W : Word q o T} (P : WordProducts W w) [PreservesColimitsOfShape (Discrete B) P.shift]
    (hW : ∀ {V V' : (r ⋙ q).Fiber o} (v : V ⟶ V'), IsColocal (wordValues hr w x) v →
      IsColocal (wordValues hr w x) (valueMap hr (𝟙 W) v)) (G : 𝒢) :
    Function.Bijective fun d : (wordValues hr w x).obj G ⟶ hr.valueFiber W U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' W c := by
  obtain ⟨e, he, hPe⟩ := exists_arrow_of_copower F hr hr' h j hi
  obtain ⟨v, hv⟩ := (hc _).2 e
  have hff (G S : 𝒢) : Function.Bijective ((wordValues hr w x).map : (G ⟶ S) → _) :=
    ⟨(wordValues hr w x).map_injective, (wordValues hr w x).map_surjective⟩
  have hvc : IsColocal (wordValues hr w x) v := fun G => by
    refine (Function.Bijective.of_comp_iff' (hc _) _).1
      ((Function.Bijective.of_comp_iff _ (hff G S)).1 ((congrArg Function.Bijective
        (funext fun t => ?_)).mp (he G)))
    exact (congrArg (_ ≫ ·) hv.symm).trans ((assoc _ _ _).symm.trans
      (congrArg (· ≫ c) (F.fibreFunctor.map_comp _ _).symm))
  refine (Function.Bijective.of_comp_iff _ (hW v hvc G)).1 ((Function.Bijective.of_comp_iff _
    ((((P.product S).iso hr x).homToEquiv.bijective).comp (hff G (P.shift.obj S)))).1
      ((congrArg Function.Bijective (funext fun t => ?_)).mp (hPe P G)))
  have h₁ := (map_valueMap_comp_actHom F hr hr' W v c).trans (congrArg (actHom F hr hr' W) hv)
  exact (congrArg (_ ≫ ·) h₁.symm).trans ((assoc _ _ _).symm.trans
    (congrArg (· ≫ actHom F hr hr' W c) (F.fibreFunctor.map_comp _ _).symm))

end

end SatakeTheory
