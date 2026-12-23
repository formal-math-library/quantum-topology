import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Criterion
import Canon.Lemmas.CobordismProgram.KanLifts
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.Proofs.MetComponents

/-!
# Weak equivalences from detected paths

A map `i : A ⟶ B` of Kan complexes detects paths when maps from boundaries of simplices to `A` that
it makes homotopic are homotopic.  Elementary subspaces of a large space have this property.  Such a
map is a weak equivalence as soon as some composite `f ≫ i` is one, for instance when `A` contains a
small space that is equivalent to `B`.  The same holds for equivalences onto unions of components.

## Main definition

* `Supplements.DetectsPaths i`

## Main results

* `Supplements.DetectsPaths.isWeakEquivalence`
* `Supplements.DetectsPaths.isWeakEquivalence_toMetComponents`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HigherCat InfinityCat

noncomputable section

namespace Supplements

/-- A homotopy gives a map to the space of paths. -/
theorem exists_paths_of_homotopy {K Z : SSet.{u}} (H : K ⊗ Δ[1] ⟶ Z) :
    ∃ p : K ⟶ pathSpace Z, p ≫ pathSpace.ev Z 0 = SSet.ι₀ ≫ H ∧
      p ≫ pathSpace.ev Z 1 = SSet.ι₁ ≫ H := by
  refine ⟨MonoidalClosed.curry ((β_ _ _).hom ≫ H), ?_, ?_⟩ <;>
    rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry] <;> rfl

variable {A B K : SSet.{u}}

/-- Maps from boundaries of simplices to `A` that `i` makes homotopic are homotopic. -/
def DetectsPaths (i : A ⟶ B) : Prop :=
  ∀ (l : ℕ) (a b : (∂Δ[l] : SSet.{u}) ⟶ A) (p : (∂Δ[l] : SSet.{u}) ⟶ pathSpace B),
    a ≫ i = p ≫ pathSpace.ev B 0 → b ≫ i = p ≫ pathSpace.ev B 1 →
      ∃ q : (∂Δ[l] : SSet.{u}) ⟶ pathSpace A, a = q ≫ pathSpace.ev A 0 ∧ b = q ≫ pathSpace.ev A 1

namespace DetectsPaths

variable {i : A ⟶ B}

/-- Isomorphisms detect paths. -/
theorem of_iso (i : A ≅ B) : DetectsPaths i.hom :=
  fun _ _ _ p ha hb ↦ ⟨p ≫ (ihom Δ[1]).map i.inv, by
    rw [Category.assoc, pathSpace.map_ev, ← reassoc_of% ha, i.hom_inv_id, Category.comp_id], by
    rw [Category.assoc, pathSpace.map_ev, ← reassoc_of% hb, i.hom_inv_id, Category.comp_id]⟩

/-- A map that detects paths still does on unions of path components. -/
theorem restrict (h : DetectsPaths i) {A' B' : SSet.{u}} {j : A' ⟶ A} (hj : IsComponentwiseMono j)
    {k : B' ⟶ B} {i' : A' ⟶ B'} (w : i' ≫ k = j ≫ i) : DetectsPaths i' := by
  intro l a b p ha hb
  obtain ⟨q, hq₀, hq₁⟩ := h l (a ≫ j) (b ≫ j) (p ≫ (ihom Δ[1]).map k)
    (by rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← w, reassoc_of% ha])
    (by rw [Category.assoc, Category.assoc, pathSpace.map_ev, ← w, reassoc_of% hb])
  rcases isEmpty_or_nonempty ((∂Δ[l] : SSet.{u}) _⦋0⦌) with hl | ⟨⟨x⟩⟩
  · have e (f g : (∂Δ[l] : SSet.{u}) ⟶ A') : f = g := SSet.hom_ext fun L ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ hl.elim (vertex (n := L.unop) x 0)
    exact ⟨MonoidalClosed.curry (snd _ _ ≫ a), e _ _, e _ _⟩
  · obtain ⟨r, hr, -⟩ := hj.exists_retraction (a.app _ x)
    refine ⟨q ≫ (ihom Δ[1]).map r, ?_, ?_⟩ <;> rw [Category.assoc, pathSpace.map_ev]
    · rw [← reassoc_of% hq₀, hr, Category.comp_id]
    · rw [← reassoc_of% hq₁, hr, Category.comp_id]

variable [SSet.KanComplex A] [SSet.KanComplex B]

/-- **A map of Kan complexes that detects paths** is a weak equivalence when it becomes one after
some map to its source. -/
theorem isWeakEquivalence (h : DetectsPaths i) (f : K ⟶ A) (hf : IsWeakEquivalence (f ≫ i)) :
    IsWeakEquivalence i := by
  -- make the source a Kan complex
  obtain ⟨K', j, p, -, hj, _⟩ := CobordismProgram.exists_anodyne_fibration
    (SSet.stdSimplex.isTerminalObj₀.from K)
  have := kanComplex_stdSimplex_zero.{u}
  have : SSet.KanComplex K' := CobordismProgram.kanComplex_of_fibration p
  obtain ⟨f, rfl⟩ := exists_extension_of_anodyneExtensions hj f
  rw [Category.assoc] at hf
  replace hf := (IsWeakEquivalence.of_anodyneExtensions hj).of_comp_left hf
  refine CobordismLurie.AnyUniverse.isWeakEquivalence_of_factors i fun l σ τ w ↦ ?_
  -- the boundary is homotopic to one from the source, in `B` and so in `A`
  obtain ⟨κ, T, -, hT₀, hT₁, -⟩ := CobordismProgram.KanLifts.exists_lift_homotopy_rel (f ≫ i) hf
    (initial.to (∂Δ[l] : SSet.{u})) (initial.to _) (σ ≫ i) (initialIsInitial.hom_ext _ _)
  obtain ⟨p, hp₀, hp₁⟩ := exists_paths_of_homotopy T
  obtain ⟨q, hq₀, hq₁⟩ := h l σ (κ ≫ f) p (by rw [hp₀, hT₀]) (by rw [hp₁, hT₁, Category.assoc])
  have := kanComplex_hoPullback (𝟙 A) f
  refine ⟨hoPullback (𝟙 A) f, B, ‹_›, ‹_›, hoPullback.fst _ _ ≫ i, hoPullback.fst _ _, 𝟙 B, ?_,
    (Category.comp_id _).symm, hoPullback.mk σ κ q ((Category.comp_id _).trans hq₀) hq₁, τ, ?_,
    Category.comp_id _, ?_⟩
  · refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id_left f) ?_
    rwa [← Category.assoc, hoPullback.lift_fst]
  · rw [hoPullback.mk_fst]
  · rw [← Category.assoc, hoPullback.mk_fst, w]

/-- **Equivalences onto unions of path components** pass to a source whose inclusion detects
paths. -/
theorem isWeakEquivalence_toMetComponents (h : DetectsPaths i) {f : K ⟶ A}
    (hf : IsWeakEquivalence (toMetComponents (f ≫ i))) : IsWeakEquivalence (toMetComponents f) := by
  have := kanComplex_componentsSubcomplex (Set.range (SSet.mapπ₀ f))
  have := kanComplex_componentsSubcomplex (Set.range (SSet.mapπ₀ (f ≫ i)))
  let i' := componentsMap i (Set.range (SSet.mapπ₀ f)) (Set.range (SSet.mapπ₀ (f ≫ i))) (by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, SSet.mapπ₀_comp_apply _ _ _⟩)
  have hi : DetectsPaths i' := h.restrict (isComponentwiseMono_componentsSubcomplex _)
    (k := (componentsSubcomplex B _).ι) rfl
  exact (hi.isWeakEquivalence (toMetComponents f) hf).of_comp_right hf

end DetectsPaths

end Supplements

end
