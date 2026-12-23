import Canon.Lemmas.Bicategory.StrongTransEquivalence
import Canon.Lemmas.FurtherTheory.FoamCategories.SkewHoweUniqueness

/-!
# A 2-representation of skew Howe type is unique up to equivalence

The values of the foamation on words and generating diagrams determine the functors on 1-morphisms
up to isomorphisms, given on words by their ladders.  As the ladders of composites and identities
are prescribed as well, these isomorphisms respect composition and identities, hence form an
equivalence of 2-functors.

## Main results

* `Supplements.SkewHowe.nonempty_equivalence_of_iso`: isomorphisms of the functors on
  1-morphisms that respect composition and identities give an equivalence of 2-functors.
* `Supplements.SkewHowe.natTrans_ext_summand`, `Supplements.SkewHowe.exists_iso_of_summands`:
  single summands determine the transformations of additive functors on the idempotent completion
  of formal sums.
* `Supplements.SkewHowe.exists_iso_of_images`: two 2-functors with the same images of words and
  generating diagrams have isomorphic functors on 1-morphisms.
* `Supplements.SkewHowe.nonempty_equivalence_of_images`: they are equivalent.
* `Supplements.SkewHowe.nonempty_equivalence_of_values`: two 2-functors with the values of the
  foamation are equivalent.
-/

open CategoryTheory Bicategory FoamCat FoamCat.Sl2 PresentedBicategory Idempotents FurtherTheory
  FurtherTheory.SkewHowe

open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements.SkewHowe

section Equivalence

variable {B C : Type*} [Bicategory B] [Bicategory C]

section Transport

variable (F : B ⥤ᵖ C) {o : B → C} (h : ∀ a, F.obj a = o a)

/-- The image of an identity 1-morphism, read between given objects. -/
def mapIdTo (a : B) : (F.mapFunctor a a ⋙ homCongr (h a) (h a)).obj (𝟙 a) ≅ 𝟙 (o a) := by
  obtain rfl : F.obj = o := funext h
  exact F.mapId a

/-- The image of a composite, read between given objects. -/
def mapCompTo {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (F.mapFunctor a c ⋙ homCongr (h a) (h c)).obj (f ≫ g) ≅
      (F.mapFunctor a b ⋙ homCongr (h a) (h b)).obj f ≫
        (F.mapFunctor b c ⋙ homCongr (h b) (h c)).obj g := by
  obtain rfl : F.obj = o := funext h
  exact F.mapComp f g

end Transport

section Cells

variable {x y z : C}

/-- A natural comparison of images, read beside identities. -/
theorem unitors_naturality {p q p' q' : x ⟶ y} {α : p ⟶ q} {β : p' ⟶ q'} {t : p ⟶ p'}
    {t' : q ⟶ q'} (e : α ≫ t' = t ≫ β) :
    α ▷ 𝟙 y ≫ (ρ_ q).hom ≫ t' ≫ (λ_ q').inv =
      ((ρ_ p).hom ≫ t ≫ (λ_ p').inv) ≫ 𝟙 x ◁ β := by
  simp [reassoc_of% e]

/-- A comparison that respects the images of an identity, read beside identities. -/
theorem unitors_id {p p' : x ⟶ x} {t : p ⟶ p'} {u : p ⟶ 𝟙 x} {u' : p' ⟶ 𝟙 x} (e : t ≫ u' = u) :
    ((ρ_ p).hom ≫ t ≫ (λ_ p').inv) ≫ 𝟙 x ◁ u' =
      u ▷ 𝟙 x ≫ (λ_ (𝟙 x)).hom ≫ (ρ_ (𝟙 x)).inv := by
  subst e
  simp [unitors_equal]

/-- Comparisons that respect the images of a composite, read beside identities. -/
theorem unitors_comp {p p' : x ⟶ y} {q q' : y ⟶ z} {r r' : x ⟶ z} {s : p ⟶ p'} {t : q ⟶ q'}
    {w : r ⟶ r'} {u : r ⟶ p ≫ q} {u' : r' ⟶ p' ≫ q'} (e : w ≫ u' = u ≫ s ▷ q ≫ p' ◁ t) :
    ((ρ_ r).hom ≫ w ≫ (λ_ r').inv) ≫ 𝟙 x ◁ u' =
      u ▷ 𝟙 z ≫ (α_ _ _ _).hom ≫ p ◁ ((ρ_ q).hom ≫ t ≫ (λ_ q').inv) ≫ (α_ _ _ _).inv ≫
        ((ρ_ p).hom ≫ s ≫ (λ_ p').inv) ▷ q' ≫ (α_ _ _ _).hom := by
  calc _ = (ρ_ r).hom ≫ (w ≫ u') ≫ (λ_ _).inv := by simp
    _ = (ρ_ r).hom ≫ u ≫ (p ◁ t ≫ s ▷ q') ≫ (λ_ _).inv := by
      rw [e, whisker_exchange, Category.assoc]
    _ = _ := by simp

end Cells

/-- **Isomorphisms of the functors on 1-morphisms that respect composition and identities give an
equivalence of 2-functors.** -/
theorem nonempty_equivalence_of_iso {F G : B ⥤ᵖ C} {o : B → C} (hF : ∀ a, F.obj a = o a)
    (hG : ∀ a, G.obj a = o a)
    (θ : ∀ a b, F.mapFunctor a b ⋙ homCongr (hF a) (hF b) ≅
      G.mapFunctor a b ⋙ homCongr (hG a) (hG b))
    (hid : ∀ a, (θ a a).hom.app (𝟙 a) ≫ (mapIdTo G hG a).hom = (mapIdTo F hF a).hom)
    (hcomp : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c),
      (θ a c).hom.app (f ≫ g) ≫ (mapCompTo G hG f g).hom =
        (mapCompTo F hF f g).hom ≫ (θ a b).hom.app f ▷ _ ≫ _ ◁ (θ b c).hom.app g) :
    Nonempty (F ≌ G) := by
  obtain rfl : G.obj = o := funext hG
  obtain ⟨⟨⟨⟨obj, map⟩, map₂⟩, h₁, h₂⟩, mapId, mapComp, h₃, h₄, h₅, h₆, h₇⟩ := F
  obtain rfl : obj = G.obj := funext hF
  exact ⟨Pseudofunctor.equivalenceOfApp (fun a => Bicategory.Equivalence.id (G.obj a))
    (fun {a b} f => ρ_ _ ≪≫ (θ a b).app f ≪≫ (λ_ _).symm)
    (fun {a b f g} η => unitors_naturality ((θ a b).hom.naturality η))
    (fun a => unitors_id (hid a))
    fun {a b c} f g => unitors_comp (hcomp f g)⟩

end Equivalence

section Ext

variable {X D : Type*} [Category X] [Preadditive X] [Category D] {A A' : Karoubi (Mat_ X) ⥤ D}

/-- A natural transformation at the image of an idempotent. -/
theorem app_eq_idempotent (γ : A ⟶ A') (P : Karoubi (Mat_ X)) :
    γ.app P = A.map (Karoubi.decompId_i P) ≫ γ.app ((toKaroubi _).obj P.X) ≫
      A'.map (Karoubi.decompId_p P) := by
  erw [γ.naturality_assoc, ← A'.map_comp, ← Karoubi.decompId, A'.map_id, Category.comp_id]

variable [Preadditive D] [A'.Additive]

/-- A natural transformation at a formal sum. -/
theorem app_eq_sum (γ : A ⟶ A') (M : Mat_ X) :
    γ.app ((toKaroubi _).obj M) = ∑ i, A.map ((toKaroubi _).map (matProj M i)) ≫
      γ.app ((toKaroubi _).obj ((Mat_.embedding _).obj (M.X i))) ≫
        A'.map ((toKaroubi _).map (matIncl M i)) := by
  have e : ∀ i, A.map ((toKaroubi _).map (matProj M i)) ≫
      γ.app ((toKaroubi _).obj ((Mat_.embedding _).obj (M.X i))) ≫
        A'.map ((toKaroubi _).map (matIncl M i)) =
      γ.app ((toKaroubi _).obj M) ≫
        A'.map ((toKaroubi _).map (matProj M i ≫ matIncl M i)) := fun i => by
    rw [γ.naturality_assoc, Functor.map_comp, Functor.map_comp]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Preadditive.comp_sum, ← Functor.map_sum,
    ← Functor.map_sum, matProj_total, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- **Natural transformations that agree on single summands are equal.** -/
theorem natTrans_ext_summand {α β : A ⟶ A'} (h : ∀ x : X,
    α.app ((toKaroubi _).obj ((Mat_.embedding X).obj x)) =
      β.app ((toKaroubi _).obj ((Mat_.embedding X).obj x))) : α = β := by
  ext P
  rw [app_eq_idempotent α, app_eq_idempotent β, app_eq_sum α, app_eq_sum β]
  simp only [h]

/-- **An isomorphism on single summands extends.** -/
theorem exists_iso_of_summands [A.Additive]
    (β : Mat_.embedding X ⋙ toKaroubi _ ⋙ A ≅ Mat_.embedding X ⋙ toKaroubi _ ⋙ A') :
    ∃ θ : A ≅ A', ∀ x : X,
      θ.hom.app ((toKaroubi _).obj ((Mat_.embedding X).obj x)) = β.hom.app x := by
  let F := toKaroubi (Mat_ X) ⋙ A
  let F' := toKaroubi (Mat_ X) ⋙ A'
  refine ⟨karoubiExtIso (matExtIso (F := F) (F' := F') β), fun x => ?_⟩
  have key : matExtApp (F := F) (F' := F') β.hom ((Mat_.embedding X).obj x) = β.hom.app x := by
    have e : ∀ i, F.map (matProj ((Mat_.embedding X).obj x) i) ≫ β.hom.app x ≫
        F'.map (matIncl ((Mat_.embedding X).obj x) i) =
        β.hom.app x ≫ F'.map (matProj ((Mat_.embedding X).obj x) i ≫
          matIncl ((Mat_.embedding X).obj x) i) := fun i => by
      obtain ⟨p, hp⟩ := (Mat_.embedding X).map_surjective (X := x) (Y := x)
        (matProj ((Mat_.embedding X).obj x) i)
      rw [F'.map_comp, ← hp]
      exact β.hom.naturality_assoc p _
    refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
    rw [← Preadditive.comp_sum, ← Functor.map_sum, matProj_total, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  exact (congrArg₂ (fun a b => a ≫ matExtApp (F := F) (F' := F') β.hom _ ≫ b) (A.map_id _)
    (A'.map_id _)).trans ((Category.id_comp _).trans ((Category.comp_id _).trans key))

end Ext

section Words

variable {m : ℕ} {lam mu nu : Wt m}

/-- **Natural transformations that agree on words are equal.** -/
theorem natTrans_ext_word {D : Type*} [Category D] [Preadditive D]
    {A A' : (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ D} [A'.Additive] {α β : A ⟶ A'}
    (h : ∀ (w : Word m) (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
      α.app (UdotSl.word w lam mu hw t) = β.app (UdotSl.word w lam mu hw t)) : α = β :=
  @natTrans_ext_summand (SlDiagrams.weightObj m lam ⟶ SlDiagrams.weightObj m mu) D inferInstance
    inferInstance _ A A' _ ‹A'.Additive› α β fun z => h z.1.1 z.1.2 z.2

/-- A diagram from the empty word to the identity has an inverse. -/
theorem isIso_diagram_id (lam : Wt m) :
    IsIso (UdotSl.diagram 1 (UdotSl.word [] lam lam rfl 0) (𝟙 (UdotSl.obj m lam))) := by
  have e : UdotSl.diagram 1 (UdotSl.word [] lam lam rfl 0) (UdotSl.word [] lam lam rfl 0) = 𝟙 _ :=
    eq_of_rep (γ := 1) (rep_wordDiagram (one_mem_cells _ _)
      (mem_homogeneousPart_of_eq one_mem_homogeneousPart (sub_self _).symm)) rep_id_word
  have h : IsIso (UdotSl.diagram 1 (UdotSl.word [] lam lam rfl 0)
      (UdotSl.word [] lam lam rfl 0)) := by
    rw [e]
    infer_instance
  exact h

/-- A square of comparisons between composites, read through isomorphisms with one composite. -/
theorem comp_of_eq_ends {B : Type*} [Bicategory B] {a b c : B} {S S' L X X' : a ⟶ c}
    {Y Y' K : a ⟶ b} {Z Z' J : b ⟶ c} {x : S ≅ L} {x' : S' ≅ L} {y : Y ≅ K} {y' : Y' ≅ K}
    {z : Z ≅ J} {z' : Z' ≅ J} {p : S ⟶ X} [IsIso p] {p' : S' ⟶ X'} {q : X ⟶ Y ≫ Z}
    {q' : X' ⟶ Y' ≫ Z'} {t : X ⟶ X'} (sq : p ≫ t = (x.hom ≫ x'.inv) ≫ p')
    (h : x.inv ≫ p ≫ q ≫ y.hom ▷ Z ≫ K ◁ z.hom = x'.inv ≫ p' ≫ q' ≫ y'.hom ▷ Z' ≫ K ◁ z'.hom) :
    t ≫ q' = q ≫ (y.hom ≫ y'.inv) ▷ Z ≫ Y' ◁ (z.hom ≫ z'.inv) := by
  rw [← cancel_epi p, reassoc_of% sq, ← cancel_mono (y'.hom ▷ Z' ≫ K ◁ z'.hom)]
  have e : Y' ◁ (z.hom ≫ z'.inv) ≫ y'.hom ▷ Z' ≫ K ◁ z'.hom = y'.hom ▷ Z ≫ K ◁ z.hom := by
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← whiskerLeft_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  simp only [Category.assoc, e, ← h]
  simp

variable {ρ : KacMoody.Letter (Fin (m - 1)) → Rung m} {φ : SlGen m → Cell m}
  {o : Wt m → Foam m} {G H : ∀ lam mu, (UdotSl.obj m lam ⟶ UdotSl.obj m mu) ⥤ (o lam ⟶ o mu)}
  (W : WordValues ρ φ o G) (W' : WordValues ρ φ o H)

/-- **Two families with values on words are isomorphic**, on words through their ladders. -/
theorem exists_iso_word (hG : ∀ lam mu, (G lam mu).Additive)
    (hH : ∀ lam mu, (H lam mu).Additive) (lam mu : Wt m) : ∃ θ : G lam mu ≅ H lam mu, ∀ (w : Word m)
      (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
    θ.hom.app (UdotSl.word w lam mu hw t) =
      (W.ι w lam mu hw t).hom ≫ (W'.ι w lam mu hw t).inv := by
  obtain ⟨θ, hθ⟩ := @exists_iso_of_summands
    (SlDiagrams.weightObj m lam ⟶ SlDiagrams.weightObj m mu) (o lam ⟶ o mu) inferInstance
    inferInstance _ (G lam mu) (H lam mu) _ (hH lam mu) (hG lam mu) (NatIso.ofComponents
      (fun z => W.ι z.1.1 lam mu z.1.2 z.2 ≪≫ (W'.ι z.1.1 lam mu z.1.2 z.2).symm)
      fun {z z'} f => by
        have h := val_eq_val W W'
          (x := z.1.1) (y := z'.1.1) (hx := z.1.2) (hy := z'.1.2) (s := z.2) (t := z'.2)
          ((toKaroubi (Mat_ _)).map ((Mat_.embedding _).map f))
        simp only [WordValues.val] at h
        exact conj_natural _ _ _ _ h)
  exact ⟨θ, fun w hw t => hθ (Shifted.Hom.mk (homMk w hw) t)⟩

variable {W W'} {θ : ∀ lam mu, G lam mu ≅ H lam mu} (hθ : ∀ (lam mu : Wt m) (w : Word m)
    (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
    (θ lam mu).hom.app (UdotSl.word w lam mu hw t) =
      (W.ι w lam mu hw t).hom ≫ (W'.ι w lam mu hw t).inv)
include hθ

/-- The isomorphisms respect identities. -/
theorem iso_id {h₀ : wordAct (KacMoody.act (slRoot m)) [] lam = lam} {X : o lam ⟶ o lam}
    {q : (G lam lam).obj (𝟙 (UdotSl.obj m lam)) ⟶ X}
    {q' : (H lam lam).obj (𝟙 (UdotSl.obj m lam)) ⟶ X}
    (h : (W.ι [] lam lam h₀ 0).inv ≫ (G lam lam).map
        (UdotSl.diagram 1 (UdotSl.word [] lam lam h₀ 0) (𝟙 (UdotSl.obj m lam))) ≫ q =
      (W'.ι [] lam lam h₀ 0).inv ≫ (H lam lam).map
        (UdotSl.diagram 1 (UdotSl.word [] lam lam h₀ 0) (𝟙 (UdotSl.obj m lam))) ≫ q') :
    (θ lam lam).hom.app (𝟙 (UdotSl.obj m lam)) ≫ q' = q := by
  have := isIso_diagram_id lam
  rw [← cancel_epi ((G lam lam).map
    (UdotSl.diagram 1 (UdotSl.word [] lam lam h₀ 0) (𝟙 (UdotSl.obj m lam)))),
    (θ lam lam).hom.naturality_assoc, hθ, Category.assoc, ← h, Iso.hom_inv_id_assoc]

/-- The isomorphisms respect composites of words. -/
theorem iso_comp_word {w v : Word m} (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu)
    (hv : wordAct (KacMoody.act (slRoot m)) v mu = nu) (s t : ℤ) :
    (θ lam nu).hom.app (UdotSl.word w lam mu hw s ≫ UdotSl.word v mu nu hv t) ≫
        (W'.compIso (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)).hom =
      (W.compIso (UdotSl.word w lam mu hw s) (UdotSl.word v mu nu hv t)).hom ≫
        (θ lam mu).hom.app (UdotSl.word w lam mu hw s) ▷ (G mu nu).obj (UdotSl.word v mu nu hv t) ≫
          (H lam mu).obj (UdotSl.word w lam mu hw s) ◁
            (θ mu nu).hom.app (UdotSl.word v mu nu hv t) := by
  have : IsIso ((G lam nu).map (split hw hv s t)) := by
    have : IsIso (split hw hv s t) := (splitIso hw hv s t).isIso_hom
    infer_instance
  have e := (θ lam nu).hom.naturality (split hw hv s t)
  rw [hθ lam nu (v ++ w)] at e
  rw [hθ, hθ]
  exact comp_of_eq_ends e
    ((W.ι_comp w v lam mu nu hw hv s t).trans (W'.ι_comp w v lam mu nu hw hv s t).symm)

/-- **The isomorphisms respect composition.** -/
theorem iso_comp (hH : ∀ lam mu, (H lam mu).Additive) (f : UdotSl.obj m lam ⟶ UdotSl.obj m mu)
    (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu) :
    (θ lam nu).hom.app (f ≫ g) ≫ (W'.compIso f g).hom =
      (W.compIso f g).hom ≫ (θ lam mu).hom.app f ▷ (G mu nu).obj g ≫
        (H lam mu).obj f ◁ (θ mu nu).hom.app g := by
  have h₁ (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu) :
      (H lam mu ⋙ postcomp (o lam) ((H mu nu).obj g)).Additive := ⟨fun {_ _ _ _} =>
    (congrArg (· ▷ (H mu nu).obj g) (H lam mu).map_add).trans
      (LocallyPreadditive.add_whiskerRight _ _ _)⟩
  have h₂ (f : UdotSl.obj m lam ⟶ UdotSl.obj m mu) :
      (H mu nu ⋙ precomp (o nu) ((H lam mu).obj f)).Additive := ⟨fun {_ _ _ _} =>
    (congrArg ((H lam mu).obj f ◁ ·) (H mu nu).map_add).trans
      (LocallyPreadditive.whiskerLeft_add _ _ _)⟩
  have n₁ (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu) {f f' : UdotSl.obj m lam ⟶ UdotSl.obj m mu}
      (η : f ⟶ f') : (G lam nu).map (η ▷ g) ≫ (θ lam nu).hom.app (f' ≫ g) ≫ (W'.compIso f' g).hom =
      ((θ lam nu).hom.app (f ≫ g) ≫ (W'.compIso f g).hom) ≫ (H lam mu).map η ▷ (H mu nu).obj g := by
    rw [(θ lam nu).hom.naturality_assoc, W'.map_whiskerRight, Category.assoc]
  have n₂ (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu) {f f' : UdotSl.obj m lam ⟶ UdotSl.obj m mu}
      (η : f ⟶ f') : (G lam nu).map (η ▷ g) ≫ (W.compIso f' g).hom ≫
        (θ lam mu).hom.app f' ▷ (G mu nu).obj g ≫ (H lam mu).obj f' ◁ (θ mu nu).hom.app g =
      ((W.compIso f g).hom ≫ (θ lam mu).hom.app f ▷ (G mu nu).obj g ≫
        (H lam mu).obj f ◁ (θ mu nu).hom.app g) ≫ (H lam mu).map η ▷ (H mu nu).obj g := by
    rw [← Category.assoc, W.map_whiskerRight]
    simp only [Category.assoc, whisker_exchange]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, (θ lam mu).hom.naturality]
  have n₃ {g g' : UdotSl.obj m mu ⟶ UdotSl.obj m nu} (η : g ⟶ g') :
      (G lam nu).map (f ◁ η) ≫ (θ lam nu).hom.app (f ≫ g') ≫ (W'.compIso f g').hom =
      ((θ lam nu).hom.app (f ≫ g) ≫ (W'.compIso f g).hom) ≫ (H lam mu).obj f ◁ (H mu nu).map η := by
    rw [(θ lam nu).hom.naturality_assoc, W'.map_whiskerLeft, Category.assoc]
  have n₄ {g g' : UdotSl.obj m mu ⟶ UdotSl.obj m nu} (η : g ⟶ g') :
      (G lam nu).map (f ◁ η) ≫ (W.compIso f g').hom ≫
        (θ lam mu).hom.app f ▷ (G mu nu).obj g' ≫ (H lam mu).obj f ◁ (θ mu nu).hom.app g' =
      ((W.compIso f g).hom ≫ (θ lam mu).hom.app f ▷ (G mu nu).obj g ≫
        (H lam mu).obj f ◁ (θ mu nu).hom.app g) ≫ (H lam mu).obj f ◁ (H mu nu).map η := by
    rw [← Category.assoc, W.map_whiskerLeft]
    simp only [Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp]
    rw [(θ mu nu).hom.naturality]
  refine congrFun (congrArg NatTrans.app (natTrans_ext_word
    (A := precomp (UdotSl.obj m nu) f ⋙ G lam nu)
    (A' := H mu nu ⋙ precomp (o nu) ((H lam mu).obj f))
    (α := ⟨_, fun _ _ η => n₃ η⟩) (β := ⟨_, fun _ _ η => n₄ η⟩) fun v hv t => ?_)) g
  exact congrFun (congrArg NatTrans.app (natTrans_ext_word
    (A := postcomp (UdotSl.obj m lam) (UdotSl.word v mu nu hv t) ⋙ G lam nu)
    (A' := H lam mu ⋙ postcomp (o lam) ((H mu nu).obj (UdotSl.word v mu nu hv t)))
    (α := ⟨_, fun _ _ η => n₁ _ η⟩) (β := ⟨_, fun _ _ η => n₂ _ η⟩)
    fun w hw s => iso_comp_word hθ hw hv s t)) f

end Words

section Values

variable {m : ℕ} {ρ : KacMoody.Letter (Fin (m - 1)) → Rung m} {φ : SlGen m → Cell m}

/-- The values on words of a 2-functor with its own comparisons of composites and identities. -/
theorem exists_wordValues_comp {Φ : Pseudofunctor (UdotSl ℤ m) (Foam m)} {o : Wt m → Foam m}
    {ι : ∀ (w : Word m) (lam mu : Wt m) (hw : wordAct (KacMoody.act (slRoot m)) w lam = mu) (t : ℤ),
      Φ.map (UdotSl.word w lam mu hw t) ≅
        objLadder ρ (fun lam => Φ.obj (UdotSl.obj m lam)) w lam mu t}
    (hι : AreImages Φ (fun w => w.map ρ) φ ι) (h : ∀ a : UdotSl ℤ m, Φ.obj a = o (weightOf a)) :
    ∃ W : WordValues ρ φ o fun lam mu =>
        Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ⋙
          homCongr (h (UdotSl.obj m lam)) (h (UdotSl.obj m mu)),
      (∀ {lam mu nu : Wt m} (f : UdotSl.obj m lam ⟶ UdotSl.obj m mu)
        (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu), W.compIso f g = mapCompTo Φ h f g) ∧
      ∀ lam, (W.ι [] lam lam rfl 0).inv ≫
          (Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m lam) ⋙
            homCongr (h (UdotSl.obj m lam)) (h (UdotSl.obj m lam))).map
              (UdotSl.diagram 1 (UdotSl.word [] lam lam rfl 0) (𝟙 (UdotSl.obj m lam))) ≫
            (mapIdTo Φ h (UdotSl.obj m lam)).hom =
        Foam.matrix 1 (objLadder ρ o [] lam lam 0) (𝟙 (o lam)) := by
  obtain rfl : (fun lam => Φ.obj (UdotSl.obj m lam)) = o :=
    funext fun lam => h (UdotSl.obj m lam)
  exact ⟨{
    ι := ι
    compIso := fun f g => Φ.mapComp f g
    map_whiskerLeft := fun f _ _ η => map₂_whiskerLeft_mapComp Φ f η
    map_whiskerRight := fun η g => map₂_whiskerRight_mapComp Φ η g
    ι_comp := hι.comp
    ι_gen := hι.diagram }, fun _ _ => rfl, hι.id⟩

/-- **Two 2-functors with the same images of words and generating diagrams have isomorphic functors
on 1-morphisms**, and the isomorphisms respect composition and identities. -/
theorem exists_iso_of_images {Φ Ψ : Pseudofunctor (UdotSl ℤ m) (Foam m)} {o : Wt m → Foam m}
    (hΦ : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ)
    (hΨ : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Ψ.map₂ (η + θ) = Ψ.map₂ η + Ψ.map₂ θ)
    (hF : ∀ a : UdotSl ℤ m, Φ.obj a = o (weightOf a))
    (hG : ∀ a : UdotSl ℤ m, Ψ.obj a = o (weightOf a))
    (hι : HasImages Φ (fun w => w.map ρ) φ) (hκ : HasImages Ψ (fun w => w.map ρ) φ) :
    ∃ θ : ∀ a b, Φ.mapFunctor a b ⋙ homCongr (hF a) (hF b) ≅
        Ψ.mapFunctor a b ⋙ homCongr (hG a) (hG b),
      (∀ a, (θ a a).hom.app (𝟙 a) ≫ (mapIdTo Ψ hG a).hom = (mapIdTo Φ hF a).hom) ∧
      ∀ {a b c : UdotSl ℤ m} (f : a ⟶ b) (g : b ⟶ c),
        (θ a c).hom.app (f ≫ g) ≫ (mapCompTo Ψ hG f g).hom =
          (mapCompTo Φ hF f g).hom ≫ (θ a b).hom.app f ▷ _ ≫ _ ◁ (θ b c).hom.app g := by
  obtain ⟨ι, hι⟩ := hι
  obtain ⟨κ, hκ⟩ := hκ
  obtain ⟨W, hW, hW₁⟩ := exists_wordValues_comp hι hF
  obtain ⟨W', hW', hW'₁⟩ := exists_wordValues_comp hκ hG
  have h₁ lam mu : (Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ⋙
      homCongr (hF (UdotSl.obj m lam)) (hF (UdotSl.obj m mu))).Additive :=
    have : (Φ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)).Additive := ⟨hΦ _ _⟩
    have := homCongr_additive (hF (UdotSl.obj m lam)) (hF (UdotSl.obj m mu))
    inferInstance
  have h₂ lam mu : (Ψ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu) ⋙
      homCongr (hG (UdotSl.obj m lam)) (hG (UdotSl.obj m mu))).Additive :=
    have : (Ψ.mapFunctor (UdotSl.obj m lam) (UdotSl.obj m mu)).Additive := ⟨hΨ _ _⟩
    have := homCongr_additive (hG (UdotSl.obj m lam)) (hG (UdotSl.obj m mu))
    inferInstance
  choose θ hθ using exists_iso_word W W' h₁ h₂
  have key₁ (lam : Wt m) : (θ lam lam).hom.app (𝟙 (UdotSl.obj m lam)) ≫
      (mapIdTo Ψ hG (UdotSl.obj m lam)).hom = (mapIdTo Φ hF (UdotSl.obj m lam)).hom :=
    iso_id hθ ((hW₁ lam).trans (hW'₁ lam).symm)
  have key₂ {lam mu nu : Wt m} (f : UdotSl.obj m lam ⟶ UdotSl.obj m mu)
      (g : UdotSl.obj m mu ⟶ UdotSl.obj m nu) :
      (θ lam nu).hom.app (f ≫ g) ≫ (mapCompTo Ψ hG f g).hom =
        (mapCompTo Φ hF f g).hom ≫ (θ lam mu).hom.app f ▷ _ ≫ _ ◁ (θ mu nu).hom.app g := by
    rw [← hW, ← hW']
    exact iso_comp hθ h₂ f g
  exact ⟨fun a b => θ (weightOf a) (weightOf b), fun a => key₁ (weightOf a),
    fun {a b c} f g => key₂ f g⟩

/-- **Two 2-functors with the same images of words and generating diagrams are equivalent.** -/
theorem nonempty_equivalence_of_images {Φ Ψ : Pseudofunctor (UdotSl ℤ m) (Foam m)}
    {o : Wt m → Foam m}
    (hΦ : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Φ.map₂ (η + θ) = Φ.map₂ η + Φ.map₂ θ)
    (hΨ : ∀ {a b : UdotSl ℤ m} {f g : a ⟶ b} (η θ : f ⟶ g), Ψ.map₂ (η + θ) = Ψ.map₂ η + Ψ.map₂ θ)
    (h : ∀ lam, Φ.obj (UdotSl.obj m lam) = o lam) (h' : ∀ lam, Ψ.obj (UdotSl.obj m lam) = o lam)
    (hι : HasImages Φ (fun w => w.map ρ) φ) (hκ : HasImages Ψ (fun w => w.map ρ) φ) :
    Nonempty (Φ ≌ Ψ) := by
  obtain ⟨θ, h₁, h₂⟩ := exists_iso_of_images (o := o) hΦ hΨ (fun a => h (weightOf a))
    (fun a => h' (weightOf a)) hι hκ
  exact nonempty_equivalence_of_iso _ _ θ h₁ h₂

/-- **Two 2-functors with the values of the foamation for the same sum of labels are
equivalent.** -/
theorem nonempty_equivalence_of_values {front : Bool} {N : ℕ}
    {Φ Ψ : Pseudofunctor (UdotSl ℤ m) (Foam m)} (hΦ : HasFoamationValues front N Φ)
    (hΨ : HasFoamationValues front N Ψ) : Nonempty (Φ ≌ Ψ) := by
  obtain ⟨h₁, h₂, h₃⟩ := hasFoamationValues_iff.1 hΦ
  obtain ⟨h₁', h₂', h₃'⟩ := hasFoamationValues_iff.1 hΨ
  exact nonempty_equivalence_of_images h₂ h₂' h₁ h₁' h₃ h₃'

end Values

end Supplements.SkewHowe

