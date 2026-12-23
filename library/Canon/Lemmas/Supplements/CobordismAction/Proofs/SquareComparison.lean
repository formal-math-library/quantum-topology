import Canon.Bridge.Proofs.HigherCat.Completion.FullyFaithful
import Canon.CobordismSingularities.Proofs.Assembly.Squares
import Canon.Lemmas.HigherCat.HoPullbackOfIso

/-!
# Comparison of cocartesian squares

A square of diagrams is cocartesian for a target `C` exactly when restriction along it is a weak
equivalence of the homotopy coherent transformations into `C` that agree with any given one on a
corner.  It is also cocartesian when the opposite corner is, up to equivalences for `C`, a retract
of a diagram for which the extended square is cocartesian.

## Main definitions

* `Supplements.restrictLifts s a w C z`: restriction of the transformations that agree with `z` on
  a part.

## Main results

* `Supplements.isWeakEquivalence_hoPullback_lift_iff_hoFiber`: homotopy fibre products are
  detected on homotopy fibres.
* `Supplements.isCocartesianFor_iff_restrictLifts`: cocartesian squares in terms of restriction.
* `Supplements.isCocartesianFor_of_retract`: cocartesian squares and retracts.
-/

open CategoryTheory Simplicial HigherCat Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open CobordismProgram.Retract (IsEquivFor)

universe u

noncomputable section

namespace Supplements

section Squares

variable {W X Y Z T : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- The map from the path fibration of `b` to the homotopy fibre product, over `Y`. -/
abbrev pathComparison (w : a ≫ f = b ≫ g) : hoPullback b (𝟙 Y) ⟶ hoPullback f g :=
  hoPullback.map a (𝟙 Y) g w.symm rfl

/-- On fibres over `Y` this is the map of homotopy fibres. -/
theorem isWeakEquivalence_pullback_map_pathComparison_iff (w : a ≫ f = b ≫ g) (k : T ⟶ Y)
    {k₁ : T ⟶ Y} {k₂ : T ⟶ Z} (h₁ : k ≫ 𝟙 Y = k₁) (h₂ : k ≫ g = k₂) (hk : k₁ ≫ g = 𝟙 T ≫ k₂) :
    IsWeakEquivalence (pullback.map (hoPullback.snd b (𝟙 Y)) k (hoPullback.snd f g) k
      (pathComparison w) (𝟙 _) (𝟙 _) (by simp) (by simp)) ↔
    IsWeakEquivalence (hoPullback.map (f := b) (g := k₁) (f' := f) (g' := k₂) a (𝟙 T) g w.symm
      hk) := by
  subst h₁ h₂
  let e := (isPullback_hoPullback_map_snd k b (𝟙 Y)).isoPullback
  let e' := (isPullback_hoPullback_map_snd k f g).isoPullback
  have key : e.hom ≫ pullback.map (hoPullback.snd b (𝟙 Y)) k (hoPullback.snd f g) k
      (pathComparison w) (𝟙 _) (𝟙 _) (by simp) (by simp) =
        hoPullback.map (f := b) (g := k ≫ 𝟙 Y) (f' := f) (g' := k ≫ g) a (𝟙 T) g w.symm hk ≫
          e'.hom := by
    apply pullback.hom_ext
    · simp only [e, e', Category.assoc, pullback.map, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc, hoPullback.map_comp]
      simp only [Category.id_comp, Category.comp_id]
    · simp only [e, e', Category.assoc, pullback.map, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd, hoPullback.map_snd, Category.comp_id]
  exact ⟨fun h => .of_comp_right (isWeakEquivalence_of_isIso e'.hom)
      (key ▸ (isWeakEquivalence_of_isIso e.hom).comp h),
    fun h => .of_comp_left (isWeakEquivalence_of_isIso e.hom)
      (key ▸ h.comp (isWeakEquivalence_of_isIso e'.hom))⟩

/-- **Homotopy fibre products are detected on homotopy fibres.** A square of Kan complexes maps its
corner by a weak equivalence to the homotopy fibre product exactly when it is a weak equivalence on
the homotopy fibres over every vertex. -/
theorem isWeakEquivalence_hoPullback_lift_iff_hoFiber [SSet.KanComplex W] [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex Z] (w : a ≫ f = b ≫ g) :
    IsWeakEquivalence (hoPullback.lift w) ↔
      ∀ y : Y _⦋0⦌, IsWeakEquivalence (hoFiber.map a g w.symm y) := by
  have := fibration_hoPullback_snd b (𝟙 Y)
  have := fibration_hoPullback_snd f g
  have hl : IsWeakEquivalence (hoPullback.lift (a := 𝟙 W) (b := b) (f := b) (g := 𝟙 Y) (by simp)) :=
    (isWeakEquivalence_hoPullback_fst_of_isIso b (𝟙 Y)).of_comp_right
      ((hoPullback.lift_fst _).symm ▸ isWeakEquivalence_id W)
  have e : hoPullback.lift w = hoPullback.lift (a := 𝟙 W) (b := b) (f := b) (g := 𝟙 Y) (by simp) ≫
      pathComparison w := by
    rw [hoPullback.lift_map]
    exact hoPullback.lift_congr _ (Category.id_comp a).symm (Category.comp_id b).symm
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  refine ⟨fun h y => ?_, fun h => e ▸ hl.comp ?_⟩
  · exact (isWeakEquivalence_pullback_map_pathComparison_iff w (SSet.const y) (Category.comp_id _)
      (SSet.const_comp _ _) _).1 ((Bridge.isWeakEquivalence_iff _).1
        (Canon.IsWeakEquivalence.pullback_map_left ((Bridge.isWeakEquivalence_iff _).2
          (hl.of_comp_left (e ▸ h))) (by simp) _))
  · exact (Bridge.isWeakEquivalence_iff _).1
      (Canon.IsWeakEquivalence.of_fibres (p := hoPullback.snd b (𝟙 Y)) (p' := hoPullback.snd f g)
        (by simp) fun y => (Bridge.isWeakEquivalence_iff _).2
          ((isWeakEquivalence_pullback_map_pathComparison_iff w _ (Category.comp_id _)
            (SSet.const_comp _ _) _).2 (h y)))

end Squares

section Transformations

variable {K : Type} [SmallCategory K] {S A S' A' : K ⥤ SSet.{0}} {i : S ⟶ A} {i' : S' ⟶ A'}
  (s : S' ⟶ S) (a : A' ⟶ A) (w : i' ≫ a = s ≫ i)

/-- The transformations from `A` to `C` that agree with `z` on `S`, restricted along a map to
`S ⟶ A` from `S' ⟶ A'`. -/
abbrev restrictLifts (C : K ⥤ SSet.{0}) (z : (coherentNat S C) _⦋0⦌) :
    hoFiber (coherentNat.precomp i C) z ⟶
      hoFiber (coherentNat.precomp i' C) ((coherentNat.precomp s C).app _ z) :=
  hoFiber.map (coherentNat.precomp a C) (coherentNat.precomp s C)
    (by rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, w]) z

end Transformations

section Targets

open CobordismLow.Local CobordismSingularities

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {A B V D : Diagram N} {t : A ⟶ B}
  {l : A ⟶ V} {r : B ⟶ D} {b : V ⟶ D}

/-- A square is cocartesian for `C` exactly when restriction along it is a weak equivalence of the
transformations that agree with any given one on the corner `V`. -/
theorem isCocartesianFor_iff_restrictLifts (hC : IsTarget C) (w : t ≫ r = l ≫ b) :
    IsCocartesianFor C t l r b ↔
      ∀ z, IsWeakEquivalence (restrictLifts l r w (Functor.uncurry.obj C) z) := by
  have := Bridge.kanComplex_coherentNat A hC.kan
  have := Bridge.kanComplex_coherentNat B hC.kan
  have := Bridge.kanComplex_coherentNat V hC.kan
  have := Bridge.kanComplex_coherentNat D hC.kan
  exact (isCocartesianFor_iff_coherentNat hC w).trans
    (isWeakEquivalence_hoPullback_lift_iff_hoFiber _)

/-- Let maps `D ⟶ X ⟶ D` have a composite that is an equivalence for `C`.  A square with corner `D`
is cocartesian for `C` as soon as its extension to `X` is. -/
theorem isCocartesianFor_of_retract [Mono l] (hC : IsTarget C) (w : t ≫ r = l ≫ b) {X : Diagram N}
    (f : D ⟶ X) (g : X ⟶ D) (h : IsEquivFor C (f ≫ g))
    (H : IsCocartesianFor C t l (r ≫ f) (b ≫ f)) : IsCocartesianFor C t l r b := by
  have sq := IsPushout.of_hasPushout t l
  let k := sq.desc r b w
  have hr : pushout.inl t l ≫ k = r := sq.inl_desc r b w
  have hb : pushout.inr t l ≫ k = b := sq.inr_desc r b w
  have hkf : IsEquivFor C (k ≫ f) :=
    (isCocartesianFor_iff_isEquivFor_gap hC sq (k ≫ f) (by rw [reassoc_of% hr])
      (by rw [reassoc_of% hb])).1 H
  exact (isCocartesianFor_iff_isEquivFor_gap hC sq k hr hb).2
    ((IsEquivFor.middle hkf h).of_comp_right hkf)

end Targets

end Supplements
