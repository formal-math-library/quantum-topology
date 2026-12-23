import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.MainEquivalence.FreeAtlas
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Base change of free atlases

Let `V ⟶ V'` be a base change of families of bundles for a group `M`, along a map of algebras
`S ⟶ S'`, and `b` a free atlas of the bundles for `P` of type `V`. Then the base change of `b` to
`S'` is a free atlas of the bundles of type `V'`.

## Main results

* `MainEquivalence.IsFreeAtlas.exists_baseChange`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard MonoidalCategory

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]

/-- **Free atlases have base changes.** The algebra of the new atlas is the base change of that of
the old one. -/
theorem IsFreeAtlas.exists_baseChange {V V' : BunPoint X M} (m : V ⟶ V')
    {b : BundlesOfType X π V} (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) :
    ∃ (b' : BundlesOfType X π V') (β : b ⟶ (StructuredArrow.map m).obj b'),
      IsPushout b.hom.map m.map β.right.map b'.hom.map ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X π V') b' := by
  have : HasPushouts (CommAlgCat.{u} k) := Adjunction.hasColimitsOfShape_of_equivalence
    (commAlgCatEquivUnder (CommRingCat.of k)).functor
  have hp := IsPushout.of_hasPushout b.hom.map m.map
  let F := inducedFunctor X π
  let c : BunPoint X P := ⟨pushout b.hom.map m.map,
    b.right.torsor.pullback (X ◁ (algSpec (.of k)).map (pushout.inl b.hom.map m.map).op)⟩
  let φ : b.right ⟶ c := { map := pushout.inl b.hom.map m.map, torsor := .ofPullback _ _ }
  obtain ⟨s, hs, hms⟩ : ∃ s : V' ⟶ F.obj c, s.map = pushout.inr b.hom.map m.map ∧
      m ≫ s = b.hom ≫ F.map φ := (bunStack X M).exists_factor m _ _ hp.w
  let b' : BundlesOfType X π V' := StructuredArrow.mk s
  let β : b ⟶ (StructuredArrow.map m).obj b' := StructuredArrow.homMk φ hms.symm
  rw [← hs] at hp
  refine ⟨b', β, hp, fun a => ?_⟩
  obtain ⟨t, ht, n, x, hx⟩ := hb ((StructuredArrow.map m).obj a)
  let y : BunPoint X P := t.pt.right
  let l : a.right ⟶ y := t.inl.right
  let q : b.right ⟶ y := t.inr.right
  have hl : m ≫ a.hom ≫ F.map l = t.pt.hom :=
    (Category.assoc _ _ _).symm.trans (StructuredArrow.w t.inl)
  have hq : b.hom ≫ F.map q = t.pt.hom := StructuredArrow.w t.inr
  have huniv {T : BundlesOfType X π V'} (f : a ⟶ T) (g : b' ⟶ T) :
      ∃! d : y ⟶ T.right, l ≫ d = f.right ∧ q ≫ d = φ ≫ g.right := by
    let f' := (StructuredArrow.map m).map f
    let g' := β ≫ (StructuredArrow.map m).map g
    have h₁ : t.inl ≫ ht.desc (BinaryCofan.mk f' g') = f' :=
      ht.fac (BinaryCofan.mk f' g') ⟨.left⟩
    have h₂ : t.inr ≫ ht.desc (BinaryCofan.mk f' g') = g' :=
      ht.fac (BinaryCofan.mk f' g') ⟨.right⟩
    refine ⟨(ht.desc (BinaryCofan.mk f' g')).right, ⟨congrArg CommaMorphism.right h₁,
      congrArg CommaMorphism.right h₂⟩, ?_⟩
    rintro d ⟨hd₁, hd₂⟩
    have hd : t.pt.hom ≫ F.map d = m ≫ T.hom := by
      rw [← hl, Category.assoc, Category.assoc, ← F.map_comp, hd₁]
      exact congrArg (m ≫ ·) (StructuredArrow.w f)
    let d' : t.pt ⟶ (StructuredArrow.map m).obj T := StructuredArrow.homMk d hd
    have hd' : d' = ht.desc (BinaryCofan.mk f' g') := BinaryCofan.IsColimit.hom_ext ht
      ((StructuredArrow.hom_ext _ _ hd₁).trans h₁.symm)
      ((StructuredArrow.hom_ext _ _ hd₂).trans h₂.symm)
    exact congrArg CommaMorphism.right hd'
  have hlq : b.hom.map ≫ q.map = m.map ≫ (a.hom ≫ F.map l).map :=
    congrArg BunPoint.Hom.map (hq.trans hl.symm)
  obtain ⟨r, hr, hφr⟩ : ∃ r : c ⟶ y, r.map = hp.desc _ _ hlq ∧ φ ≫ r = q :=
    (bunStack X P).exists_factor φ q _ (hp.inl_desc _ _ _).symm
  have hm : m ≫ s ≫ F.map r = m ≫ a.hom ≫ F.map l := by
    rw [hl, reassoc_of% hms, ← F.map_comp, hφr, hq]
  have hsr : s ≫ F.map r = a.hom ≫ F.map l := (bunStack X M).hom_ext_of_factor m
    ((congrArg (s.map ≫ ·) hr).trans (hp.inr_desc _ _ _)) hm
  let c' : BundlesOfType X π V' := StructuredArrow.mk (a.hom ≫ F.map l)
  let i : a ⟶ c' := StructuredArrow.homMk l rfl
  let i' : b' ⟶ c' := StructuredArrow.homMk r hsr
  have hc {T : BundlesOfType X π V'} (f : a ⟶ T) (g : b' ⟶ T) :
      ∃ d : c' ⟶ T, i ≫ d = f ∧ i' ≫ d = g ∧ ∀ e, i ≫ e = f → i' ≫ e = g → e = d := by
    obtain ⟨d, ⟨h₁, h₂⟩, hd⟩ := huniv f g
    have hw : (a.hom ≫ F.map l) ≫ F.map d = T.hom := by
      rw [Category.assoc, ← F.map_comp, h₁]
      exact StructuredArrow.w f
    have h₃ : φ ≫ r ≫ d = φ ≫ g.right := by rw [reassoc_of% hφr, h₂]
    have h₄ : s ≫ F.map (r ≫ d) = s ≫ F.map g.right := by
      rw [F.map_comp, reassoc_of% hsr, ← Category.assoc, hw]
      exact (StructuredArrow.w g).symm
    refine ⟨StructuredArrow.homMk d hw, StructuredArrow.hom_ext _ _ h₁,
      StructuredArrow.hom_ext _ _ ((bunStack X P).hom_ext_of_factor φ
        (hp.hom_ext (congrArg BunPoint.Hom.map h₃) (congrArg BunPoint.Hom.map h₄)) h₃),
      fun e h h' => ?_⟩
    refine StructuredArrow.hom_ext _ _ (hd e.right ⟨congrArg CommaMorphism.right h, ?_⟩)
    rw [← hφr, Category.assoc]
    exact congrArg (φ ≫ ·) (congrArg CommaMorphism.right h')
  exact ⟨BinaryCofan.mk i i', BinaryCofan.IsColimit.mk _ (fun f g => (hc f g).choose)
    (fun f g => (hc f g).choose_spec.1) (fun f g => (hc f g).choose_spec.2.1)
    fun f g => (hc f g).choose_spec.2.2, n, x, hx⟩

end MainEquivalence

end
