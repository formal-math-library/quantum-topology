import Canon.Lemmas.CategoryTheory.FiberedCategory.ExplicitLifts
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalAction

/-!
# Actions of a word that are given by arrows

Let words act on the objects over one object of the base.  If pairs of a word and objects are given,
with arrows to the values of the word, then these values are those of the action.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.MainEquivalence.exists_act_iso`: the comparison.
-/

open CategoryTheory SegalAction
open CategoryTheory.Functor (IsHomLift)
open CategoryTheory.Functor.Fiber (fiberInclusion)

namespace SatakeTheory.MainEquivalence

variable {𝒟 𝒜 𝒳 𝒞 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒞] {q : 𝒜 ⥤ 𝒟}
  {r : 𝒳 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} (hr : IsTensored q r o T) {W : Word q o T}
  {J : 𝒞 ⥤ (r ⋙ q).Fiber o} {A : 𝒞 ⥤ 𝒞} {p : 𝒞 → 𝒳} {π : ∀ k, p k ⟶ fiberInclusion.obj (J.obj k)}
  {γ : ∀ k, r.obj (p k) ≅ W.obj} {ω : ∀ k, p k ⟶ fiberInclusion.obj (J.obj (A.obj k))}

/-- **Given pairs and values** of a word are those of its action. -/
theorem exists_act_iso (hπ : ∀ k, (r ⋙ q).IsStronglyCocartesian W.t (π k))
    (hγ : ∀ k, q.IsHomLift (𝟙 (q.obj W.obj)) (γ k).hom)
    (hω : ∀ k, (r ⋙ q).IsStronglyCocartesian W.s (ω k))
    (h : ∀ {k k'} (f : k ⟶ k'), ∃ u : p k ⟶ p k', r.map u ≫ (γ k').hom = (γ k).hom ∧
      u ≫ π k' = π k ≫ fiberInclusion.map (J.map f) ∧
        ω k ≫ fiberInclusion.map (J.map (A.map f)) = u ≫ ω k') :
    ∃ (β : A ⋙ J ≅ J ⋙ act hr W) (e : ∀ k, p k ≅ hr.pair W (J.obj k)), ∀ k,
      r.map (e k).hom ≫ (hr.wordIso W (J.obj k)).hom = (γ k).hom ∧
      (e k).hom ≫ hr.proj W (J.obj k) = π k ∧
      (e k).hom ≫ hr.toValue W (J.obj k) = ω k ≫ fiberInclusion.map (β.hom.app k) := by
  have hπ' (k) : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj) ≫ W.t) (π k) := by
    rw [Category.id_comp]
    exact (hπ k).toIsHomLift
  let e (k) : p k ⟶ hr.pair W (J.obj k) :=
    have := hγ k
    have := hπ' k
    hr.toPair W (J.obj k) (𝟙 _) (γ k).hom (π k)
  have he (k) : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) (e k) :=
    have := hγ k
    have := hπ' k
    inferInstanceAs ((r ⋙ q).IsHomLift (𝟙 _) (hr.toPair W (J.obj k) (𝟙 _) (γ k).hom (π k)))
  have e₁ (k) : r.map (e k) ≫ (hr.wordIso W (J.obj k)).hom = (γ k).hom :=
    have := hγ k
    have := hπ' k
    hr.map_toPair ..
  have e₂ (k) : e k ≫ hr.proj W (J.obj k) = π k :=
    have := hγ k
    have := hπ' k
    hr.toPair_proj ..
  have hi (k) : IsIso (e k) := by
    have h₁ : r.map (e k) = (γ k).hom ≫ (hr.wordIso W (J.obj k)).inv :=
      (Iso.eq_comp_inv _).2 (e₁ k)
    have := hγ k
    have h₂ : q.IsHomLift (𝟙 (q.obj W.obj)) (r.map (e k)) := isHomLift_map _ _
    have : IsIso (r.map (e k)) := h₁ ▸ inferInstance
    have := hr.isStronglyCocartesian_toPair W (J.obj k) (𝟙 _) (e k) (.of_isIso _ _ _)
      (by rw [e₂, Category.id_comp]; exact hπ k)
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (r ⋙ q) (𝟙 (q.obj W.obj)) (e k)
  have hg (k) : (r ⋙ q).IsStronglyCocartesian W.s (inv (e k) ≫ ω k) :=
    (hω k).comp_left_id (.of_isIso (r ⋙ q) (𝟙 (q.obj W.obj)) (inv (e k)))
  let b (k) : hr.valueFiber W (J.obj k) ⟶ J.obj (A.obj k) :=
    have := (hg k).toIsHomLift
    hr.valueDesc W (J.obj k) (inv (e k) ≫ ω k)
  have hb (k) : IsIso (b k) := hr.isIso_valueDesc W (J.obj k) (inv (e k) ≫ ω k)
  have hb' (k) : hr.toValue W (J.obj k) ≫ fiberInclusion.map (b k) = inv (e k) ≫ ω k :=
    have := (hg k).toIsHomLift
    hr.toValue_valueDesc ..
  have hb₁ (k) : e k ≫ hr.toValue W (J.obj k) = ω k ≫ fiberInclusion.map (inv (b k)) := by
    rw [Functor.map_inv, IsIso.eq_comp_inv, Category.assoc, hb', IsIso.hom_inv_id_assoc]
  refine ⟨NatIso.ofComponents (fun k => (asIso (b k)).symm) fun {k k'} f => ?_,
    fun k => asIso (e k), fun k => ⟨e₁ k, e₂ k, hb₁ k⟩⟩
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := h f
  have hu : u ≫ e k' = e k ≫ pairMap hr (𝟙 W) (J.map f) := by
    refine hr.pair_hom_ext W _ ?_ ?_
    · rw [← cancel_mono (hr.wordIso W _).hom, r.map_comp, r.map_comp, Category.assoc,
        Category.assoc, e₁, map_pairMap, hu₁]
      exact ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (e₁ k)).symm
    · rw [Category.assoc, Category.assoc, e₂, pairMap_proj, reassoc_of% e₂ k, hu₂]
  have hu' : inv (e k) ≫ u = pairMap hr (𝟙 W) (J.map f) ≫ inv (e k') := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, hu]
  have key : b k ≫ J.map (A.map f) = valueMap hr (𝟙 W) (J.map f) ≫ b k' := by
    refine hr.value_hom_ext W _ ?_
    rw [fiberInclusion.map_comp, fiberInclusion.map_comp, reassoc_of% hb' k, hu₃,
      toValue_valueMap_assoc, hb', reassoc_of% hu']
  change J.map (A.map f) ≫ inv (b k') = inv (b k) ≫ valueMap hr (𝟙 W) (J.map f)
  rw [IsIso.comp_inv_eq, Category.assoc, ← key, IsIso.inv_hom_id_assoc]

end SatakeTheory.MainEquivalence
