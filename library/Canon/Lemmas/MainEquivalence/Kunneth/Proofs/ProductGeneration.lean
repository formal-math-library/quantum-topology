import Canon.Lemmas.MainEquivalence.Action.ExteriorAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.LocalRightAdjoint

/-!
# Generation by exterior products

Consider an exact functor of two variables that preserves coproducts in each of them, between
triangulated categories with compact generators.  If its values detect zero objects and are compact
for compact arguments, they generate the target, and generators of the first variable are enough.

## Main results

* `MainEquivalence.exists_localizingClosure`: compact generators generate.
* `MainEquivalence.localizingClosure_products`: exterior products generate.
* `MainEquivalence.isZero_of_products`: exterior products of generators detect zero objects.
-/

universe w

open CategoryTheory Limits Pretriangulated ExteriorProduct SatakeTheory.CoarseFunctor
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace MainEquivalence

section Orthogonal

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Maps to an object out of all objects that some objects generate are zero if they are so out of
the shifts of these objects. -/
theorem eq_zero_of_localizingClosure {S : ObjectProperty C} {Z : C}
    (hS : ∀ X, S X → ∀ (n : ℤ) (f : X⟦n⟧ ⟶ Z), f = 0) {X : C} (hX : S.localizingClosure.{w} X)
    (f : X ⟶ Z) : f = 0 := by
  let P : ObjectProperty C := fun Y => ∃ n : ℤ, Nonempty (Y ≅ Z⟦n⟧)
  have : P.IsStableUnderShift ℤ := ⟨fun n => ⟨fun Y ⟨m, ⟨e⟩⟩ =>
    ⟨m + n, ⟨(shiftFunctor C n).mapIso e ≪≫ (shiftFunctorAdd C m n).symm.app Z⟩⟩⟩⟩
  have hP : P.leftOrthogonal.IsLocalizing.{w} :=
    { of_iso e h W f hW := (cancel_epi e.hom).1 ((h _ hW).trans comp_zero.symm)
      isClosedUnderCoproducts J := ⟨fun W ⟨c⟩ Y f hY => c.isColimit.hom_ext fun j =>
        (c.prop_diag_obj j _ hY).trans comp_zero.symm⟩ }
  refine hX _ hP (fun W hW Y g ⟨n, ⟨e⟩⟩ => ?_) f ⟨0, ⟨((shiftFunctorZero C ℤ).app Z).symm⟩⟩
  let i : (W⟦-n⟧)⟦n⟧ ≅ W := (shiftFunctorCompIsoId C (-n) n (neg_add_cancel n)).app W
  obtain ⟨g', hg⟩ := (shiftFunctor C n).map_surjective (i.hom ≫ g ≫ e.hom)
  rw [hS W hW _ g', Functor.map_zero] at hg
  exact (cancel_epi i.hom).1 ((cancel_mono e.hom).1 (by simpa using hg.symm))

variable [IsTriangulated C] [HasCoproducts.{w} C]

/-- Compact generators generate under triangles and coproducts. -/
theorem exists_localizingClosure (h : HasCompactGenerators.{w} C) :
    ∃ (ι : Type w) (G : ι → C), (∀ i, factorsFiniteSums.{w} C (G i)) ∧
      ∀ X, ObjectProperty.localizingClosure.{w} (fun Y => ∃ i, G i = Y) X := by
  have := h.1
  obtain ⟨ι, G, hG, hdet⟩ := h.2
  exact ⟨ι, G, hG, fun X Q _ hQ => CompactLocalizing.prop_of_compact_generators Q G
    (fun i n => CompactLocalizing.finitelySupported_of_factorsFiniteSums
      (ObjectProperty.le_shift _ n _ (hG i))) (fun i => hQ _ ⟨i, rfl⟩) hdet X⟩

end Orthogonal

variable {T D₀ D₁ : Type*} [Category* T] [Category* D₀] [Category* D₁]
  [HasShift T ℤ] [HasZeroObject T] [Preadditive T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [HasShift D₀ ℤ] [HasZeroObject D₀] [Preadditive D₀]
  [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀] [HasShift D₁ ℤ] [HasZeroObject D₁]
  [Preadditive D₁] [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
  {p : T ⥤ D₀ ⥤ D₁} [∀ M, (p.obj M).CommShift ℤ] [∀ M, (p.obj M).IsTriangulated]
  [∀ M (J : Type w), PreservesColimitsOfShape (Discrete J) (p.obj M)]
  [∀ X, (p.flip.obj X).CommShift ℤ] [∀ X, (p.flip.obj X).IsTriangulated]
  [∀ X (J : Type w), PreservesColimitsOfShape (Discrete J) (p.flip.obj X)]
  {S : ObjectProperty T} (hS : ∀ N, S.localizingClosure.{w} N) {S₀ : ObjectProperty D₀}
  (hS₀ : ∀ A, S₀.localizingClosure.{w} A)

include hS hS₀

/-- Exterior products are built from those of generators. -/
theorem prop_of_products (P : ObjectProperty D₁) [P.IsLocalizing.{w}]
    (hP : ∀ N A, S N → S₀ A → P ((p.obj N).obj A)) (N : T) (A : D₀) : P ((p.obj N).obj A) :=
  hS₀ A _ (P.isLocalizing_inverseImage (p.obj N)) fun A hA =>
    hS N _ (P.isLocalizing_inverseImage (p.flip.obj A)) fun N hN => hP N A hN hA

variable (hdet : ∀ Z : D₁, (∀ N A (f : (p.obj N).obj A ⟶ Z), f = 0) → IsZero Z)

include hdet

/-- **Exterior products of generators detect zero objects** if all exterior products do. -/
theorem isZero_of_products {Z : D₁}
    (h : ∀ N A, S N → S₀ A → ∀ (n : ℤ) (f : ((p.obj N).obj A)⟦n⟧ ⟶ Z), f = 0) : IsZero Z :=
  hdet Z fun N A => eq_zero_of_localizingClosure.{w}
    (S := fun Y => ∃ N A, S N ∧ S₀ A ∧ (p.obj N).obj A = Y)
    (by rintro _ ⟨N, A, hN, hA, rfl⟩; exact h N A hN hA)
    fun _ _ hP => prop_of_products hS hS₀ _ (fun N A hN hA => hP _ ⟨N, A, hN, hA, rfl⟩) N A

omit hS hS₀

/-- **Exterior products generate** if they detect zero objects and those of compact objects are
compact. -/
theorem localizingClosure_products [IsTriangulated T] [IsTriangulated D₀] [IsTriangulated D₁]
    [HasCoproducts.{w} T] [HasCoproducts.{w} D₀] [HasCoproducts.{w} D₁] [LocallySmall.{w} D₁]
    (hT : HasCompactGenerators.{w} T) (hD₀ : HasCompactGenerators.{w} D₀)
    (hc : ∀ N A, factorsFiniteSums.{w} T N → factorsFiniteSums.{w} D₀ A →
      factorsFiniteSums.{w} D₁ ((p.obj N).obj A))
    (hS : ∀ N, S.localizingClosure.{w} N) (Y : D₁) :
    (products p S).localizingClosure.{w} Y := by
  obtain ⟨ι, a, ha, ha'⟩ := exists_localizingClosure hT
  obtain ⟨κ, b, hb, hb'⟩ := exists_localizingClosure hD₀
  exact fun Q hQ hp => CompactLocalizing.prop_of_compact_generators Q
    (fun i : ι × κ => (p.obj (a i.1)).obj (b i.2))
    (fun i n => CompactLocalizing.finitelySupported_of_factorsFiniteSums
      (ObjectProperty.le_shift _ n _ (hc _ _ (ha _) (hb _))))
    (fun i => prop_of_products hS hb' Q (fun N A hN _ => hp _ ⟨N, A, hN, rfl⟩) _ _)
    (fun Z hZ => isZero_of_products ha' hb' hdet (by
      rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      exact hZ (i, j))) Y

end MainEquivalence
