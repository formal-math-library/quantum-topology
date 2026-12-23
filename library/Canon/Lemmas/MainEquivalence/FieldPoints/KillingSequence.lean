import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.MainEquivalence.FieldPoints.ResidueFields
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Residue fields generate the values of an exact functor

An object of a triangulated category lies in a localizing subcategory if a sequence of morphisms
with cones in it starts there and each kills the maps from a detecting family of compact objects.
With free resolutions this gives the induction principle of residue fields for the values of a
functor from modules that sends short exact sequences to triangles and sums to sums.

## Main results

* `SatakeTheory.MainEquivalence.prop_of_killing_sequence`
* `SatakeTheory.MainEquivalence.prop_obj_of_residueField`
-/

universe w v u

open CategoryTheory Limits Pretriangulated Opposite DirectSum

namespace SatakeTheory.MainEquivalence

open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactLocalizing

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{w} C]
  (Q : ObjectProperty C) [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
  [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)] {ι : Type*} {G : ι → C}

/-- An object from which a sequence of morphisms with cones in a localizing property starts, each
killing the maps from a detecting family of compact objects, is in this property. -/
theorem prop_of_killing_sequence (hc : ∀ (i : ι) (n : ℤ), finitelySupported.{w} C ((G i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (W : ℕ → C) (t : ∀ n, W n ⟶ W (n + 1)) (ht : ∀ n, Q.trW (t n))
    (h : ∀ (i : ι) (n : ℤ) (k : ℕ) (f : (G i)⟦n⟧ ⟶ W k), f ≫ t k = 0) : Q (W 0) := by
  let a : ∀ n, W 0 ⟶ W n := fun n =>
    Nat.rec (motive := fun n => W 0 ⟶ W n) (𝟙 (W 0)) (fun k g => g ≫ t k) n
  have ha : ∀ n, Q.trW (a n) := by
    intro n
    induction n with
    | zero => exact MorphismProperty.id_mem _ _
    | succ n ih => exact MorphismProperty.comp_mem _ _ _ ih (ht n)
  let u : (∐ fun _ : ULift.{w} ℕ => W 0) ⟶ ∐ fun n : ULift.{w} ℕ => W n.down :=
    Limits.Sigma.map fun n => a n.down
  have hu : Q.trW u := trW_sigmaMap Q _ fun n => ha n.down
  have hcomm : (oneSubShift.{w} (fun _ => W 0) fun _ => 𝟙 (W 0)) ≫ u = u ≫ oneSubShift.{w} W t := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    simp only [u, oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.id_comp,
      Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc, Preadditive.comp_sub]
    rw [← Category.assoc]
  have := isIso_oneSubShift W t G hc hgen fun i n k f => h i n k f
  have hd : Q.trW (oneSubShift.{w} (fun _ => W 0) fun _ => 𝟙 (W 0)) := by
    refine trW_of_postcomp Q _ u hu ?_
    rw [hcomm]
    exact MorphismProperty.RespectsIso.postcomp Q.trW (oneSubShift.{w} W t) u hu
  obtain ⟨δ, hT⟩ := exists_triangle_oneSubShift_const.{w} (W 0)
  exact (Q.trW_iff_of_distinguished _ hT).1 hd

/-- **Residue fields generate.**  Let `Φ` send modules over a noetherian ring to a triangulated
category with a detecting family of compact objects, short exact sequences to triangles and sums to
sums, so that the maps from the family to its values lie in degree zero.  A localizing property of
the images of the residue fields holds at the images of all modules. -/
theorem prop_obj_of_residueField {A : Type w} [CommRing A] [IsNoetherianRing A]
    (hc : ∀ (i : ι) (n : ℤ), finitelySupported.{w} C ((G i)⟦n⟧))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    (Φ : ModuleCat.{w} A ⥤ C) [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]
    (hΦ : ∀ S : ShortComplex (ModuleCat.{w} A), S.ShortExact →
      ∃ δ : Φ.obj S.X₃ ⟶ (Φ.obj S.X₁)⟦(1 : ℤ)⟧,
        Triangle.mk (Φ.map S.f) (Φ.map S.g) δ ∈ distTriang C)
    (hdeg : ∀ (i : ι) (n : ℤ), n ≠ 0 → ∀ (V : ModuleCat.{w} A) (f : (G i)⟦n⟧ ⟶ Φ.obj V), f = 0)
    (hκ : ∀ (p : Ideal A) [p.IsPrime], Q (Φ.obj (ModuleCat.of A p.ResidueField)))
    (V : ModuleCat.{w} A) : Q (Φ.obj V) := by
  classical
  have hdeg' : ∀ (i : ι) (n m : ℤ), n ≠ m → ∀ (V : ModuleCat.{w} A)
      (f : (G i)⟦n⟧ ⟶ (Φ.obj V)⟦m⟧), f = 0 := by
    intro i n m hnm V f
    have h := hdeg i (n + -m) (by omega) V
      ((shiftFunctorAdd C n (-m)).hom.app (G i) ≫ f⟦-m⟧' ≫
        (shiftFunctorCompIsoId C m (-m) (by omega)).hom.app (Φ.obj V))
    rw [← Category.assoc, Preadditive.IsIso.comp_right_eq_zero,
      Preadditive.IsIso.comp_left_eq_zero] at h
    exact (shiftFunctor C (-m)).map_injective (h.trans ((shiftFunctor C (-m)).map_zero _ _).symm)
  refine forall_of_residueField (Q.inverseImage Φ) (fun S hS h₂ h₃ => ?_)
    (fun S hS h₁ h₃ => ?_) (fun {J} V _ _ hV => ?_) (fun R hR V hV => ?_) hκ V
  · obtain ⟨δ, hT⟩ := hΦ S hS
    exact Q.ext_of_isTriangulatedClosed₁ _ hT h₂ h₃
  · obtain ⟨δ, hT⟩ := hΦ S hS
    exact Q.ext_of_isTriangulatedClosed₂ _ hT h₁ h₃
  · refine Q.prop_of_iso ((PreservesCoproduct.iso Φ fun j => ModuleCat.of A (V j)).symm ≪≫
      Φ.mapIso (ModuleCat.coprodIsoDirectSum _)) (Q.prop_colimit _ fun j => hV j.as)
  · choose K W i q h hS hW hK using hR
    let M : ℕ → {N // R N} := fun n =>
      Nat.rec ⟨V, hV⟩ (fun _ N => ⟨K N.1 N.2, hK N.1 N.2⟩) n
    choose δ hT using fun n => hΦ _ (hS (M n).1 (M n).2)
    let X : ℕ → C := fun n => (Φ.obj (M n).1)⟦(n : ℤ)⟧
    let t : ∀ n, X n ⟶ X (n + 1) := fun n => (δ n)⟦(n : ℤ)⟧' ≫
      (shiftFunctorAdd' C (1 : ℤ) n ((n + 1 : ℕ) : ℤ) (by push_cast; ring)).inv.app _
    have ht : ∀ n, Q.trW (t n) := fun n =>
      MorphismProperty.RespectsIso.postcomp Q.trW _ _ (MorphismProperty.shift Q.trW
        (ObjectProperty.trW.mk' Q (rot_of_distTriang _ (hT n)) (hW (M n).1 (M n).2)) (n : ℤ))
    have := prop_of_killing_sequence Q hc hgen X t ht fun i n k f => by
      by_cases hn : n = k
      · exact hdeg' i n _ (by omega) _ _
      · rw [hdeg' i n k hn _ f, zero_comp]
    exact Q.prop_of_iso ((shiftFunctorZero C ℤ).app _) this

end SatakeTheory.MainEquivalence
