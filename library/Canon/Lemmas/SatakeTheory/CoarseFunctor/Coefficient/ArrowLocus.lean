import Canon.Lemmas.CategoryTheory.Triangulated.CompactLifting
import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Mathlib.Algebra.FiveLemma

/-!
# Where natural maps between groups of arrows are bijective

Let `G` and `H` be exact functors and let `t` be a natural map from the arrows `X ⟶ G N` to the
arrows `Y ⟶ H N`.  By the five lemma the objects `N` at all whose shifts `t` is bijective form a
triangulated subcategory.  If `X` and `Y` are compact, it is closed under the coproducts that `G`
and `H` preserve.  So `t` is bijective everywhere if it is so at the shifts of compact generators.

See more: Krause, Localization theory for triangulated categories, arXiv:0806.1324, Section 5.1,
Theorem 5.1.1, Remark 5.1.2(1); Section 5.3; Stacks Project, Tag 09QH.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.bijectiveLocus`: the objects at all whose shifts a map is bijective.
* `SatakeTheory.CoarseFunctor.bijective_of_compact_generators`: the criterion.
-/

universe w

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated
  CategoryTheory.Triangulated.CompactThick
open scoped ZeroObject

namespace SatakeTheory.CoarseFunctor

variable {T C D : Type*} [Category* T] [Category* C] [Category* D]

/-- The objects at all whose shifts a family of maps is bijective. -/
def bijectiveLocus [HasShift T ℤ] {A B : T → Type*} (t : ∀ N, A N → B N) : ObjectProperty T :=
  fun N => ∀ n : ℤ, Function.Bijective (t (N⟦n⟧))

variable [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Arrows into the image of a distinguished triangle form an exact sequence. -/
theorem exact_rightComp (G : T ⥤ C) [G.CommShift ℤ] [G.IsTriangulated] {S : Triangle T}
    (hS : S ∈ distTriang T) (X : C) :
    Function.Exact (Preadditive.rightComp X (G.map S.mor₁))
      (Preadditive.rightComp X (G.map S.mor₂)) := by
  refine fun f => ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (G.map_distinguished S hS) f h
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, rfl⟩
    change (g ≫ G.map S.mor₁) ≫ G.map S.mor₂ = 0
    rw [assoc, ← G.map_comp, comp_distTriang_mor_zero₁₂ S hS, G.map_zero, comp_zero]

variable {G : T ⥤ C} {H : T ⥤ D} [G.CommShift ℤ] [G.IsTriangulated] [H.CommShift ℤ]
  [H.IsTriangulated] {X : C} {Y : D} {t : ∀ N : T, (X ⟶ G.obj N) →+ (Y ⟶ H.obj N)}
  (ht : ∀ {N N' : T} (f : N ⟶ N') (x : X ⟶ G.obj N), t N' (x ≫ G.map f) = t N x ≫ H.map f)

include ht

omit [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [G.CommShift ℤ] [G.IsTriangulated] [H.CommShift ℤ] [H.IsTriangulated] [Preadditive T] in
/-- Bijectivity does not change under isomorphisms. -/
theorem bijective_of_iso {N N' : T} (e : N ≅ N') (h : Function.Bijective (t N)) :
    Function.Bijective (t N') := by
  refine ⟨fun x y hxy => (cancel_mono (G.map e.inv)).1 (h.1 ?_), fun y => ?_⟩
  · rw [ht, ht, hxy]
  · obtain ⟨x, hx⟩ := h.2 (y ≫ H.map e.inv)
    exact ⟨x ≫ G.map e.hom, by simp [ht, hx, ← H.map_comp]⟩

/-- The five lemma for arrows into the images of a distinguished triangle. -/
theorem bijective_obj₂ {S : Triangle T} (hS : S ∈ distTriang T)
    (h₀ : Function.Surjective (t (S.obj₃⟦(-1 : ℤ)⟧))) (h₁ : Function.Bijective (t S.obj₁))
    (h₃ : Function.Bijective (t S.obj₃)) (h₄ : Function.Injective (t (S.obj₁⟦(1 : ℤ)⟧))) :
    Function.Bijective (t S.obj₂) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (Preadditive.rightComp X (G.map S.invRotate.mor₁)) (Preadditive.rightComp X (G.map S.mor₁))
    (Preadditive.rightComp X (G.map S.mor₂)) (Preadditive.rightComp X (G.map S.mor₃))
    (Preadditive.rightComp Y (H.map S.invRotate.mor₁)) (Preadditive.rightComp Y (H.map S.mor₁))
    (Preadditive.rightComp Y (H.map S.mor₂)) (Preadditive.rightComp Y (H.map S.mor₃))
    (t (S.obj₃⟦(-1 : ℤ)⟧)) (t S.obj₁) (t S.obj₂) (t S.obj₃) (t (S.obj₁⟦(1 : ℤ)⟧))
    (AddMonoidHom.ext fun x => (ht S.invRotate.mor₁ x).symm)
    (AddMonoidHom.ext fun x => (ht _ x).symm) (AddMonoidHom.ext fun x => (ht _ x).symm)
    (AddMonoidHom.ext fun x => (ht _ x).symm)
    (exact_rightComp G (inv_rot_of_distTriang _ hS) X) (exact_rightComp G hS X)
    (exact_rightComp G (rot_of_distTriang _ hS) X)
    (exact_rightComp H (inv_rot_of_distTriang _ hS) Y) (exact_rightComp H hS Y)
    (exact_rightComp H (rot_of_distTriang _ hS) Y) h₀ h₁ h₃ h₄

/-- A natural map between arrows into images is bijective on a triangulated subcategory. -/
theorem isTriangulated_bijectiveLocus : (bijectiveLocus fun N => t N).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, fun n =>
    have hz : IsZero ((0 : T)⟦n⟧) := (shiftFunctor T n).map_isZero (isZero_zero T)
    ⟨fun _ _ _ => (G.map_isZero hz).eq_of_tgt _ _, fun _ => ⟨0, (H.map_isZero hz).eq_of_tgt _ _⟩⟩⟩
  isStableUnderShiftBy m :=
    ⟨fun N h n => bijective_of_iso ht ((shiftFunctorAdd T m n).app N) (h (m + n))⟩
  ext₂' S hS h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n =>
    bijective_obj₂ ht (Triangle.shift_distinguished S hS n)
      (bijective_of_iso ht ((shiftFunctorAdd T n (-1)).app S.obj₃) (h₃ (n + -1))).2 (h₁ n)
      (h₃ n) (bijective_of_iso ht ((shiftFunctorAdd T n 1).app S.obj₁) (h₁ (n + 1))).1

variable [HasCoproducts.{w} T] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) H]

/-- **Coproducts** keep bijectivity on the arrows out of compact objects. -/
theorem isClosedUnderColimitsOfShape_bijectiveLocus (hX : factorsFiniteSums.{w} C X)
    (hY : factorsFiniteSums.{w} D Y) (J : Type w) :
    (bijectiveLocus fun N => t N).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun Z ⟨p⟩ n => by
    let N : J → T := fun j => (p.diag.obj ⟨j⟩)⟦n⟧
    let e : ∐ N ≅ Z⟦n⟧ := IsColimit.coconePointsIsoOfNatIso
      (colimit.isColimit (Discrete.functor N))
      (isColimitOfPreserves (shiftFunctor T n) p.isColimit) (Discrete.natIso fun _ => Iso.refl _)
    have h (j) : Function.Bijective (t (N j)) := p.prop_diag_obj ⟨j⟩ n
    refine bijective_of_iso ht e ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict G N hX x
      rw [← hs, sigmaRestrict, G.map_sum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h₀ : x ≫ G.map (sigmaProj N j) = 0 := (h j).1 (by rw [ht, hx, zero_comp, map_zero])
      rw [G.map_comp, reassoc_of% h₀, zero_comp]
    · obtain ⟨s, hs⟩ := exists_finset_comp_map_sigmaRestrict H N hY y
      choose x hx using fun j => (h j).2 (y ≫ H.map (sigmaProj N j))
      refine ⟨∑ j ∈ s, x j ≫ G.map (Sigma.ι N j), Eq.trans ?_ hs⟩
      rw [map_sum, sigmaRestrict, H.map_sum, Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [ht, hx, assoc, H.map_comp]⟩

/-- **A natural map between arrows into images is bijective** if it is so at compact generators and
the sources of the arrows are compact. -/
theorem bijective_of_compact_generators [CategoryTheory.IsTriangulated T] [LocallySmall.{w} T]
    (hX : factorsFiniteSums.{w} C X) (hY : factorsFiniteSums.{w} D Y) {ι : Type w} (S : ι → T)
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} T ((S i)⟦n⟧))
    (hgen : ∀ N : T, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ N), f = 0) → IsZero N)
    (hS : ∀ (i : ι) (n : ℤ), Function.Bijective (t ((S i)⟦n⟧))) (N : T) :
    Function.Bijective (t N) := by
  have := isTriangulated_bijectiveLocus ht
  have : (bijectiveLocus fun N => t N).IsClosedUnderIsomorphisms :=
    ⟨fun e h n => bijective_of_iso ht ((shiftFunctor T n).mapIso e) (h n)⟩
  have := fun J : Type w => isClosedUnderColimitsOfShape_bijectiveLocus ht hX hY J
  exact bijective_of_iso ht ((shiftFunctorZero T ℤ).app N)
    (CompactLocalizing.prop_of_compact_generators (bijectiveLocus fun N => t N) S hc hS hgen N 0)

end SatakeTheory.CoarseFunctor
