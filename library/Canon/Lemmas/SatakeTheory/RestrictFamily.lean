import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.SatakeTheory.OperatorChange

/-!
# Restriction of families on correspondences

The restriction of a family on correspondences consists of the restrictions of its sections.  When
the points over the operations of the first category are all those over the operations of the second
under them, it loses nothing.

## Main results

* `SatakeTheory.restrictFamily_app`: the sections are restricted.
* `SatakeTheory.isIso_restrictFamily`: restriction is an isomorphism when no point is lost.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace SatakeTheory

variable {O K : Type w} [Category.{0} O] [Category.{0} K] {G : K ⥤ O} {π : O ⥤ FinPtd.{w}} {n : ℕ}
  {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation (G ⋙ π))} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w}) (g : W' ⟶ W)
  (hω : g ≫ ω = ω' ≫ nerveMap (operationImage G π)) (hβ : g ≫ β = β')
  (h : IsPullback ω' g (nerveMap (operationImage G π)) ω)

/-- The parts of the image of a chain are those of the chain. -/
def partPreimage (σ : ComposableArrows K n) :
    SubOperation π (σ ⋙ G) ⥤ SubOperation (G ⋙ π) σ where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, x.root⟩
  map f := ⟨f.first_le, f.level_le, f.last_le, f.map_root⟩

instance (σ : ComposableArrows K n) : IsIso (nerveMap (partImage (π := π) (G := G) σ)) :=
  ⟨nerveMap (partPreimage σ), rfl, rfl⟩

include h in
/-- The points over the parts of a chain are those over the parts of its image. -/
theorem isIso_partPointsImage (σ : ComposableArrows K n) : IsIso (partPointsImage g hω σ) := by
  have s := (IsPullback.of_hasPullback (nerveMap (SubOperation.toOperation σ)) ω').paste_vert h
  have t : IsPullback (pullback.fst _ _ ≫ nerveMap (partImage σ)) (pullback.snd _ _ ≫ g)
      (nerveMap (SubOperation.toOperation (σ ⋙ G))) ω :=
    s.of_iso (Iso.refl _) (asIso (nerveMap (partImage σ))) (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm (by simp) (by simp; rfl) (by simp)
  have e : t.isoPullback.hom = partPointsImage g hω σ :=
    pullback.hom_ext (t.isoPullback_hom_fst.trans (partPointsImage_fst g hω σ).symm)
      (t.isoPullback_hom_snd.trans (partPointsImage_snd g hω σ).symm)
  exact e ▸ inferInstance

include h hβ in
/-- A section over the points of a chain extends to those of its image. -/
theorem exists_section_image {σ : ComposableArrows K n} {s : partPoints ω' σ ⟶ E}
    (hs : IsCorrespondenceSection ω' β' p σ s) :
    ∃ t, IsCorrespondenceSection ω β p (σ ⋙ G) t ∧ partPointsImage g hω σ ≫ t = s := by
  have := isIso_partPointsImage g hω h σ
  refine ⟨inv (partPointsImage g hω σ) ≫ s, ⟨?_, fun e he => ?_⟩, IsIso.hom_inv_id_assoc _ _⟩
  · rw [Category.assoc, hs.1, IsIso.inv_comp_eq]
    exact (partPointsImage_base g hω hβ σ).symm
  · obtain ⟨e, rfl⟩ : ∃ e', (partPointsImage g hω σ).app _ e' = e :=
      ⟨(inv (partPointsImage g hω σ)).app _ e, by
        rw [← NatTrans.comp_app_apply, IsIso.inv_hom_id]
        rfl⟩
    rw [← NatTrans.comp_app_apply, IsIso.hom_inv_id_assoc]
    refine hs.2 e ?_
    have h₁ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (partPointsImage_fst g hω σ) (op ⦋1⦌)) e
    exact (congrArg SubOperation.IsLevelEdge h₁).mp he

/-- **Restriction of families restricts their sections** to the other points. -/
theorem restrictFamily_app {d : SimplexCategory}
    (x : (pullback (correspondenceFamily.proj ω β p) (nerveMap G)).obj (op d))
    {σ : ComposableArrows K d.len} {s : partPoints ω (σ ⋙ G) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (σ ⋙ G) s)
    (h₁ : (pullback.fst _ _ : _ ⟶ correspondenceFamily ω β p).app _ x = ⟨σ ⋙ G, s, hs⟩)
    (h₂ : (pullback.snd _ _ : _ ⟶ nerve K).app _ x = σ) :
    (restrictFamily p g hω hβ).app _ x =
      ⟨σ, partPointsImage g hω σ ≫ s, isCorrespondenceSection_image p g hω hβ hs⟩ := by
  have key : ∀ (σ' : ComposableArrows K d.len) (x : CorrespondenceSimplex ω β p (op d))
      (hx : x.1 = σ' ⋙ G), x = ⟨σ ⋙ G, s, hs⟩ → σ' = σ → restrictSimplex p g hω hβ σ' x hx =
        ⟨σ, partPointsImage g hω σ ≫ s, isCorrespondenceSection_image p g hω hβ hs⟩ := by
    rintro _ _ _ rfl rfl
    exact congrArg (Sigma.mk _) (Subtype.ext
      (congrArg (partPointsImage g hω _ ≫ ·) (Category.id_comp s)))
  exact key _ _ (pulledBack_condition p x) h₁ h₂

include h in
/-- **Restriction of families is an isomorphism** when no point is lost. -/
theorem isIso_restrictFamily : IsIso (restrictFamily p g hω hβ) := by
  have : ∀ d, IsIso ((restrictFamily p g hω hβ).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun y => ?_⟩
    · obtain ⟨d⟩ := d
      have key : ∀ (σ σ' : ComposableArrows K d.len) (x x' : CorrespondenceSimplex ω β p (op d))
          (hx : x.1 = σ ⋙ G) (hx' : x'.1 = σ' ⋙ G),
          restrictSimplex p g hω hβ σ x hx = restrictSimplex p g hω hβ σ' x' hx' →
            x = x' ∧ σ = σ' := by
        intro σ σ' ⟨τ, s⟩ ⟨τ', s'⟩ hx hx' e
        obtain rfl : τ = σ ⋙ G := hx
        obtain rfl : τ' = σ' ⋙ G := hx'
        obtain rfl : σ = σ' := congrArg Sigma.fst e
        have := isIso_partPointsImage g hω h σ
        have e' : partPointsImage g hω σ ≫ 𝟙 _ ≫ s.1 = partPointsImage g hω σ ≫ 𝟙 _ ≫ s'.1 :=
          congrArg Subtype.val (eq_of_heq (Sigma.mk.inj e).2)
        rw [Category.id_comp, Category.id_comp, cancel_epi] at e'
        exact ⟨congrArg (Sigma.mk _) (Subtype.ext e'), rfl⟩
      obtain ⟨h₁, h₂⟩ := key _ _ _ _ (pulledBack_condition p x) (pulledBack_condition p y) e
      exact pullback_app_ext h₁ h₂
    · obtain ⟨d⟩ := d
      obtain ⟨σ, s, hs⟩ := y
      obtain ⟨t, ht, rfl⟩ := exists_section_image p g hω hβ h hs
      obtain ⟨z, h₁, h₂⟩ := exists_pullback_app (r₁ := correspondenceFamily.proj ω β p)
        (r₂ := nerveMap G) (n := d.len) ⟨σ ⋙ G, t, ht⟩ σ rfl
      exact ⟨z, restrictFamily_app p g hω hβ z ht h₁ h₂⟩
  exact NatIso.isIso_of_isIso_app _

end SatakeTheory

end
