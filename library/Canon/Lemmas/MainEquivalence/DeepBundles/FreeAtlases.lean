import Canon.Lemmas.MainEquivalence.DeepBundles.AtlasCoproducts
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.MainEquivalence.FreeAtlas

/-!
# Free atlases of bundles from atlases of twisted points

Let `P → M` be a retraction of affine groups, for instance a parabolic subgroup and its Levi
subgroup, and `F` a family of bundles for `M` on a curve.  An atlas of twisted points of `F` on the
overlap of two charts gives a free atlas of the bundles for `P` of type `F`.

## Main results

* `MainEquivalence.IsAtlasPoint.exists_isFreeAtlas`
-/

noncomputable section

universe u

open CategoryTheory Limits

/-- Coproducts of objects under an object, from coproducts of the objects. -/
theorem CategoryTheory.StructuredArrow.nonempty_isColimit_binaryCofan {𝒞 𝒟 : Type*} [Category* 𝒞]
    [Category* 𝒟] {G : 𝒞 ⥤ 𝒟} {F : 𝒟} {a b : StructuredArrow F G} {c : 𝒞} (v : a.right ⟶ c)
    (f : b.right ⟶ c) (h : b.hom ≫ G.map f = a.hom ≫ G.map v)
    (hu : ∀ {d : 𝒞} (t : a.right ⟶ d) (f' : b.right ⟶ d), b.hom ≫ G.map f' = a.hom ≫ G.map t →
      ∃! w : c ⟶ d, v ≫ w = t ∧ f ≫ w = f') :
    Nonempty (IsColimit (BinaryCofan.mk (homMk v : a ⟶ mk (a.hom ≫ G.map v)) (homMk f h))) := by
  have key {d : StructuredArrow F G} (t : a ⟶ d) (f' : b ⟶ d) :
      ∃! x : mk (a.hom ≫ G.map v) ⟶ d, homMk v ≫ x = t ∧ homMk f h ≫ x = f' := by
    obtain ⟨x, ⟨h₁, h₂⟩, hx⟩ := hu t.right f'.right ((w f').trans (w t).symm)
    refine ⟨homMk x ?_, ⟨StructuredArrow.ext _ _ h₁, StructuredArrow.ext _ _ h₂⟩, fun y hy =>
      StructuredArrow.ext _ _ (hx _ ⟨congrArg (·.right) hy.1, congrArg (·.right) hy.2⟩)⟩
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (w t))
    rw [← G.map_comp, h₁]
  exact ⟨BinaryCofan.isColimitMk (fun s => (key s.inl s.inr).exists.choose)
    (fun s => (key s.inl s.inr).exists.choose_spec.1)
    (fun s => (key s.inl s.inr).exists.choose_spec.2) fun s m h₁ h₂ =>
      (key s.inl s.inr).unique ⟨h₁, h₂⟩ (key s.inl s.inr).exists.choose_spec⟩

namespace SatakeTheory.CoarseFunctor.Presentation

open AlgebraicGeometry ClassicalLanglands LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : Picard.TwoChartCover X.hom}
  {a b d : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- The restriction of a map of bundles as a map of families over varying algebras. -/
def Restriction.chartMap (A : Restriction C a) (B : Restriction C b) (g : a ⟶ b) :
    (⟨a.algebra, A.family⟩ : ChartFamily H C.toTwoChartCurve) ⟶ ⟨b.algebra, B.family⟩ :=
  ⟨g.map, A.hom B g⟩

/-- The restriction of a composite. -/
theorem Restriction.chartMap_comp (A : Restriction C a) (B : Restriction C b) (D : Restriction C d)
    (f : a ⟶ b) (g : b ⟶ d) : A.chartMap D (f ≫ g) = A.chartMap B f ≫ B.chartMap D g :=
  congrArg (fun y => (⟨(f ≫ g).map, y⟩ : (⟨a.algebra, A.family⟩ : ChartFamily H _) ⟶
    ⟨d.algebra, D.family⟩)) (A.hom_comp B D f g)

/-- Maps of bundles are maps of their restrictions. -/
theorem Restriction.bijective_chartMap (A : Restriction C a) (B : Restriction C b) :
    Function.Bijective (A.chartMap B) := by
  refine ⟨fun g g' h => ?_, fun f => ?_⟩
  · obtain ⟨f, t⟩ := g
    obtain ⟨f', t'⟩ := g'
    obtain rfl : f = f' := congrArg (·.base) h
    exact A.eq_of_hom_eq B (eq_of_heq (ChartFamily.Map.mk.inj h).2)
  · obtain ⟨t, ht⟩ := A.exists_hom_eq B f.map
    exact ⟨⟨f.base, t⟩, congrArg (ChartFamily.Map.mk f.base) ht⟩

end SatakeTheory.CoarseFunctor.Presentation

namespace MainEquivalence

open AlgebraicGeometry HopfAlgebra ClassicalLanglands ClassicalLanglands.BunG LanglandsSpectral
open LanglandsTheory.BunPicard
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {i : H →ₐc[k] L} {r : L →ₐc[k] H}
  [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {F : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))}

/-- **Free atlases of bundles** from atlases of twisted points. -/
theorem IsAtlasPoint.exists_isFreeAtlas (hir : ∀ x, i (r x) = x) (A : Restriction C F)
    {U : ChartFamily L C.toTwoChartCurve} {u : (⟨F.algebra, A.family⟩ : ChartFamily L _) ⟶ U}
    {s : twistedPoints i r U.family.P} {J : Type} [Finite J]
    {K : ∀ D : ChartFamily L C.toTwoChartCurve, (U ⟶ D) → twistedPoints i r D.family.P₀ →
      twistedPoints i r D.family.P₁ → J → D.base} (hs : IsAtlasPoint u s K)
    (hsec : ∀ {S : Type u} [CommRing S] [Algebra k S] {E : AffineTorsor k H S}
      {V : AffineTorsor k L S} (h : HomAlong r (AlgHom.id k S) V E),
      ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A) :
    ∃ (E : BundlesOfType X (groupMap r) F) (e : E.right.algebra ≅ U.base),
      E.hom.map ≫ e.hom = u.base ∧ IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) F) E := by
  obtain ⟨E, κ, σ₀, σ₁, hb, c₀, c₁, ht⟩ := ChartFamily.exists_sections hir u s
  obtain ⟨E', q₀, q₁, h⟩ := exists_isRealisation_torsor E
  let b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨U.base, E'⟩
  let B : Restriction C b := ⟨E, q₀, q₁, h⟩
  obtain ⟨m, hm⟩ := exists_isRestrictionAlong_of_mapAlong A B κ
  refine ⟨StructuredArrow.mk m, Iso.refl _,
    (Category.comp_id _).trans (hm.base.symm.trans hb), fun a => ?_⟩
  let A' := restriction C a.right
  obtain ⟨κ', hκ'⟩ := exists_isRestrictionAlong A A' a.hom
  obtain ⟨D₁, v, f, n, x, hx, hf, hu⟩ := hs.exists_coproduct ⟨hb, c₀, c₁, ht⟩ hsec κ'
  obtain ⟨T₁, q₀', q₁', h'⟩ := exists_isRealisation_torsor D₁.family
  let b₁ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨D₁.base, T₁⟩
  let B₁ : Restriction C b₁ := ⟨D₁.family, q₀', q₁', h'⟩
  obtain ⟨v, rfl⟩ := (A'.bijective_chartMap B₁).2 v
  obtain ⟨f, rfl⟩ := (B.bijective_chartMap B₁).2 f
  have h₁ : m ≫ (inducedFunctor X (groupMap r)).map f =
      a.hom ≫ (inducedFunctor X (groupMap r)).map v := by
    have h₂ : IsRestrictionAlong A B₁ _ (κ.comp (B.chartMap B₁ f)) := hm.comp f
    rw [hf] at h₂
    exact h₂.left_unique (hκ'.comp v)
  obtain ⟨hc⟩ := StructuredArrow.nonempty_isColimit_binaryCofan (b := StructuredArrow.mk m) v f h₁
    fun {d} t g hg => by
      let D := restriction C d
      have h₂ : IsRestrictionAlong A D _ (κ.comp (B.chartMap D g)) := hm.comp g
      have h₃ : IsRestrictionAlong A D _ (κ'.comp (A'.chartMap D t)) := hκ'.comp t
      rw [← hg] at h₃
      obtain ⟨w, ⟨hw, hw'⟩, hu'⟩ := hu (A'.chartMap D t) (B.chartMap D g) (h₂.right_unique h₃)
      obtain ⟨w, rfl⟩ := (B₁.bijective_chartMap D).2 w
      refine ⟨w, ⟨(A'.bijective_chartMap D).1 ((A'.chartMap_comp B₁ D v w).trans hw),
        (B.bijective_chartMap D).1 ((B.chartMap_comp B₁ D f w).trans hw')⟩, fun w' h =>
          (B₁.bijective_chartMap D).1 (hu' _ ⟨?_, ?_⟩)⟩
      · exact (A'.chartMap_comp B₁ D v w').symm.trans (congrArg _ h.1)
      · exact (B.chartMap_comp B₁ D f w').symm.trans (congrArg _ h.2)
  exact ⟨_, hc, n, x, hx⟩

end MainEquivalence
