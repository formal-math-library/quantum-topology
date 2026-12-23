import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SupportedSheaves

/-!
# Base change of parts to cut-out loci

An arrow `O ⊗ p^* E ⟶ G` through which all arrows out of tensor products of the line bundle `O`
with pullbacks along `p` factor uniquely restricts to one with the same property over a cut-out
locus of the base, since every sheaf on the locus is the restriction of one supported there.

## Main results

* `SatakeTheory.Tori.exists_iso_couniversal_locus`
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite DerivedGeometry

noncomputable section

namespace SatakeTheory.Tori

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara

/-- Representing arrows restrict along functors that are fully faithful on suitable lifts. -/
theorem bijective_restrict_of_lifts {C C₀ D D₀ : Type*} [Category* C] [Category* C₀] [Category* D]
    [Category* D₀] {F : D ⥤ C} {F₀ : D₀ ⥤ C₀} {s : D ⥤ D₀} {t : C ⥤ C₀} (θ : F ⋙ t ≅ s ⋙ F₀)
    {E : D} {G : C} {b : F.obj E ⟶ G} (hb : ∀ N, Function.Bijective fun f : N ⟶ E => F.map f ≫ b)
    {N₀ : D₀} {N : D} (i : s.obj N ≅ N₀) (hs : Function.Bijective fun f : N ⟶ E => s.map f)
    (ht : Function.Bijective fun f : F.obj N ⟶ G => t.map f) :
    Function.Bijective fun f : N₀ ⟶ s.obj E => F₀.map f ≫ θ.inv.app E ≫ t.map b := by
  have h : (fun f : N₀ ⟶ s.obj E => F₀.map f ≫ θ.inv.app E ≫ t.map b) ∘
      (i.homFromEquiv ∘ fun f : N ⟶ E => s.map f) =
        (θ.app N ≪≫ F₀.mapIso i).homFromEquiv ∘ (fun f : F.obj N ⟶ G => t.map f) ∘
          fun f : N ⟶ E => F.map f ≫ b := by
    funext f
    have hθ := θ.inv.naturality f
    simp only [Function.comp_apply, Iso.homFromEquiv_apply, Iso.trans_inv, Functor.mapIso_inv,
      Iso.app_inv, Functor.map_comp, Category.assoc]
    exact congrArg (F₀.map i.inv ≫ ·) ((reassoc_of% hθ) (t.map b))
  refine (Function.Bijective.of_comp_iff _ (i.homFromEquiv.bijective.comp hs)).1 (h ▸ ?_)
  exact (Equiv.bijective _).comp (ht.comp (hb N))

/-- An equivalence does not change bijectivity on morphisms. -/
theorem bijective_map_of_comp {C D T : Type*} [Category* C] [Category* D] [Category* T]
    {R : C ⥤ D} {P : C ⥤ T} {Q : D ⥤ T} [Q.IsEquivalence] (hP : P = R ⋙ Q) {V G : C}
    (h : Function.Bijective fun f : V ⟶ G => R.map f) :
    Function.Bijective fun f : V ⟶ G => P.map f := by
  subst hP
  exact (Functor.FullyFaithful.ofFullyFaithful Q).homEquiv.bijective.comp h

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : Set W.obj}
  (h : CutOut W S O) {U P U₀ P₀ : Prestack k} {p : U ⟶ P} {t : P ⟶ deRham W} {s : P₀ ⟶ P}
  {r : U₀ ⟶ U} {p₀ : U₀ ⟶ P₀} (w : r ≫ p = p₀ ≫ s)
  (hs : ∃ Q : _ ⥤ qcohHo.obj (op P₀), Q.IsEquivalence ∧ sheafPullback s = restrictTo t h ⋙ Q)
  (hr : ∃ Q : _ ⥤ qcohHo.obj (op U₀), Q.IsEquivalence ∧
    sheafPullback r = restrictTo (p ≫ t) h ⋙ Q)

include h w hs hr in
/-- **Base change of parts to a cut-out locus.** -/
theorem exists_iso_couniversal_locus (c : (SheafClasses U)ˣ) :
    ∃ θ : (sheafPullback p ⋙ tensorClass (c : SheafClasses U)) ⋙ sheafPullback r ≅
        sheafPullback s ⋙ sheafPullback p₀ ⋙ tensorClass (pullbackClass r (c : SheafClasses U)),
      ∀ {E : qcohHo.obj (op P)} {G : qcohHo.obj (op U)}
        (b : (sheafPullback p ⋙ tensorClass (c : SheafClasses U)).obj E ⟶ G),
        (∀ N, Function.Bijective fun f : N ⟶ E =>
          (sheafPullback p ⋙ tensorClass (c : SheafClasses U)).map f ≫ b) →
        ∀ N₀, Function.Bijective fun f : N₀ ⟶ (sheafPullback s).obj E =>
          (sheafPullback p₀ ⋙ tensorClass (pullbackClass r (c : SheafClasses U))).map f ≫
            θ.inv.app E ≫ (sheafPullback r).map b := by
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso w (c : SheafClasses U)
  refine ⟨θ, fun {E G} b hb N₀ => ?_⟩
  obtain ⟨Q, hQ, hs⟩ := hs
  obtain ⟨Q', hQ', hr⟩ := hr
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_acyclicOver_restrictTo_iso t h (Q.objPreimage N₀)
  exact bijective_restrict_of_lifts θ hb
    (eqToIso (congrArg (fun F : _ ⥤ _ => F.obj N) hs) ≪≫ Q.mapIso i ≪≫ Q.objObjPreimageIso N₀)
    (bijective_map_of_comp hs (hN.bijective_map h E))
    (bijective_map_of_comp hr ((hN.line h c).bijective_map h G))

end SatakeTheory.Tori

end
