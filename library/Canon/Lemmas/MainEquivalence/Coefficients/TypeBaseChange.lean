import Canon.Lemmas.MainEquivalence.DeepBundles.AffineMap
import Canon.MainEquivalence.FreeAtlas

/-!
# Base change of bundles of a given type

Let `V ⟶ V'` be a map of families of bundles for `M`. A bundle for `P` of type `V` has a universal
map to a bundle of type `V'`, whose algebra is the pushout. This bundle is a free atlas of the
bundles of type `V'` if the given one is a free atlas of those of type `V`.

## Main results

* `MainEquivalence.BundlesOfType.exists_baseChange`: the base change of a bundle.
* `MainEquivalence.IsFreeAtlas.of_baseChange`: the base change of a free atlas.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsTheory.BunPicard

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (.of k))} [GrpObj P] [GrpObj M] {π : P ⟶ M}
  [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {V V' : BunPoint X M} (f : V ⟶ V')

/-- **Base change of a bundle of a given type** along a map of types. -/
theorem BundlesOfType.exists_baseChange (b : BundlesOfType X π V) :
    ∃ (b' : BundlesOfType X π V') (β : b ⟶ (StructuredArrow.map f).obj b'),
      IsPushout b.hom.map f.map β.right.map b'.hom.map ∧
      ∀ (a' : BundlesOfType X π V') (φ : b ⟶ (StructuredArrow.map f).obj a'),
        ∃! ψ : b' ⟶ a', β ≫ (StructuredArrow.map f).map ψ = φ := by
  obtain ⟨c, μ, j, hP⟩ : ∃ (c : BunPoint X P) (μ : b.right ⟶ c) (j : V'.algebra ⟶ c.algebra),
      IsPushout b.hom.map f.map μ.map j :=
    ⟨⟨_, b.right.torsor.pullback (X ◁ (algSpec _).map (pushout.inl b.hom.map f.map).op)⟩,
      ⟨_, .ofPullback _ _⟩, _, IsPushout.of_hasPushout _ _⟩
  obtain ⟨χ, ⟨rfl, hχ⟩, -⟩ := BunPoint.existsUnique_factor f (b.hom ≫ (inducedFunctor X π).map μ) j
    hP.w
  refine ⟨.mk χ, StructuredArrow.homMk μ hχ.symm, hP, fun a' φ => ?_⟩
  have hw : b.hom ≫ (inducedFunctor X π).map φ.right = f ≫ a'.hom := StructuredArrow.w φ
  obtain ⟨ψ, ⟨hψ, hψ'⟩, hu⟩ := BunPoint.existsUnique_factor μ φ.right
    (hP.desc φ.right.map a'.hom.map (congrArg BunPoint.Hom.map hw)) (hP.inl_desc _ _ _).symm
  have h : f ≫ χ ≫ (inducedFunctor X π).map ψ = f ≫ a'.hom := by
    rw [reassoc_of% hχ, ← Functor.map_comp, hψ', hw]
  refine ⟨StructuredArrow.homMk ψ ((BunPoint.existsUnique_factor f (f ≫ a'.hom) a'.hom.map
    rfl).unique ⟨?_, h⟩ ⟨rfl, rfl⟩), StructuredArrow.hom_ext _ _ hψ', fun ψ' h => ?_⟩
  · exact (congrArg (χ.map ≫ ·) hψ).trans (hP.inr_desc _ _ _)
  · have h' : μ ≫ ψ'.right = φ.right := congrArg StructuredArrow.Hom.right h
    refine StructuredArrow.hom_ext _ _ (hu _ ⟨hP.hom_ext ?_ ?_, h'⟩)
    · exact (congrArg BunPoint.Hom.map h').trans (hP.inl_desc _ _ _).symm
    · exact (congrArg BunPoint.Hom.map (StructuredArrow.w ψ')).trans (hP.inr_desc _ _ _).symm

/-- The base change of a free atlas is a free atlas. -/
theorem IsFreeAtlas.of_baseChange {b : BundlesOfType X π V}
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X π V) b) {b' : BundlesOfType X π V'}
    {β : b ⟶ (StructuredArrow.map f).obj b'}
    (h : ∀ (a' : BundlesOfType X π V') (φ : b ⟶ (StructuredArrow.map f).obj a'),
        ∃! ψ : b' ⟶ a', β ≫ (StructuredArrow.map f).map ψ = φ) :
    IsFreeAtlas (BundlesOfType.toAlgebra X π V') b' := by
  intro a'
  obtain ⟨c, hc, n, x, hx⟩ := hb ((StructuredArrow.map f).obj a')
  let i : (StructuredArrow.map f).obj a' ⟶ c.pt := c.inl
  let j : b ⟶ c.pt := c.inr
  let c' : BundlesOfType X π V' := .mk (a'.hom ≫ (inducedFunctor X π).map i.right)
  let e : c.pt ⟶ (StructuredArrow.map f).obj c' := StructuredArrow.homMk (𝟙 _) (by
    simpa [c'] using (StructuredArrow.w i).symm)
  let l : a' ⟶ c' := StructuredArrow.homMk i.right rfl
  obtain ⟨r, hr, -⟩ := h c' (j ≫ e)
  have key {t : BundlesOfType X π V'} (p : a' ⟶ t) (q : b' ⟶ t) :
      ∃! s : c' ⟶ t, l ≫ s = p ∧ r ≫ s = q := by
    obtain ⟨s, h₁, h₂⟩ : ∃ s : c.pt ⟶ (StructuredArrow.map f).obj t,
        i ≫ s = (StructuredArrow.map f).map p ∧ j ≫ s = β ≫ (StructuredArrow.map f).map q :=
      ⟨_, (BinaryCofan.IsColimit.desc' hc _ _).2⟩
    replace h₁ : i.right ≫ s.right = p.right := congrArg StructuredArrow.Hom.right h₁
    let t' : c' ⟶ t := StructuredArrow.homMk s.right (by
      simpa [c', ← h₁] using StructuredArrow.w p)
    have ht : e ≫ (StructuredArrow.map f).map t' = s :=
      StructuredArrow.hom_ext _ _ (Category.id_comp _)
    refine ⟨t', ⟨StructuredArrow.hom_ext _ _ h₁, (h t _).unique ?_ rfl⟩, fun v hv => ?_⟩
    · rw [Functor.map_comp, reassoc_of% hr, ht, h₂]
    · have h₃ : i.right ≫ v.right = p.right := congrArg StructuredArrow.Hom.right hv.1
      have h₄ : j ≫ e ≫ (StructuredArrow.map f).map v = j ≫ s := by
        rw [← reassoc_of% hr, ← Functor.map_comp, hv.2, h₂]
      have hv' : e ≫ (StructuredArrow.map f).map v = s := BinaryCofan.IsColimit.hom_ext hc
        (StructuredArrow.hom_ext _ _ ((congrArg (i.right ≫ ·) (Category.id_comp v.right)).trans
          (h₃.trans h₁.symm))) h₄
      exact StructuredArrow.hom_ext _ _
        ((Category.id_comp _).symm.trans (congrArg StructuredArrow.Hom.right hv'))
  exact ⟨BinaryCofan.mk l r, BinaryCofan.IsColimit.mk _ (fun p q => (key p q).choose)
    (fun p q => (key p q).choose_spec.1.1) (fun p q => (key p q).choose_spec.1.2)
    fun p q s h₁ h₂ => (key p q).choose_spec.2 s ⟨h₁, h₂⟩, n, x, hx⟩

end MainEquivalence

end
