import Canon.Lemmas.CategoryTheory.Triangulated.IsoLocus
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Transformations that agree with isomorphisms on summands of each degree

Let the values of an exact functor on a triangulated category be coproducts of shifts of their
arguments, and let an endomorphism of the functor agree, on the summands of each degree, with an
automorphism that may depend on the degree.  If the category has compact generators with homology
in one degree only, then the endomorphism is invertible: in each degree of homology only the
summands of one degree are seen.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_map_of_agrees`: the values of one functor.
* `SatakeTheory.CoarseFunctor.isIso_of_agrees_of_homology`: the criterion.
-/

universe w

open CategoryTheory Limits Pretriangulated CategoryTheory.Triangulated

namespace SatakeTheory.CoarseFunctor

variable {C A : Type*} [Category* C] [Category* A]

/-- A map out of a coproduct that agrees with an isomorphism on the summands that a functor does not
kill becomes an isomorphism. -/
theorem isIso_map_of_agrees {β : Type*} {H : C ⥤ A} [PreservesColimitsOfShape (Discrete β) H]
    {P : β → C} {X Y : C} {s : ∀ b, P b ⟶ X} (hs : IsColimit (Cofan.mk X s)) {z a : X ⟶ Y} [IsIso a]
    (h : ∀ b, IsZero (H.obj (P b)) ∨ s b ≫ z = s b ≫ a) : IsIso (H.map z) := by
  have : H.map z = H.map a := (isColimitCofanMkObjOfIsColimit H _ _ hs).hom_ext fun ⟨b⟩ => by
    change H.map (s b) ≫ H.map z = H.map (s b) ≫ H.map a
    obtain h | h := h b
    · exact h.eq_of_src _ _
    · rw [← H.map_comp, h, H.map_comp]
  rw [this]
  infer_instance

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] [HasCoproducts.{w} C] [LocallySmall.{w} C]

/-- **An endomorphism that agrees with automorphisms on the summands of each degree** is invertible,
if there are compact generators with homology in one degree. -/
theorem isIso_of_agrees_of_homology {G : C ⥤ C} [G.CommShift ℤ] [G.IsTriangulated]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] {H : ℤ → C ⥤ A}
    [∀ (m : ℤ) (J : Type w), PreservesColimitsOfShape (Discrete J) (H m)]
    (hH : ∀ {M N : C} (f : M ⟶ N), (∀ m, IsIso ((H m).map f)) → IsIso f) {ι : Type w} (S : ι → C)
    (hc : ∀ (i : ι) (n : ℤ), CompactLocalizing.finitelySupported.{w} C ((S i)⟦n⟧))
    (hgen : ∀ N : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ N), f = 0) → IsZero N)
    (hS : ∀ (i : ι) (m n : ℤ), m + n ≠ 0 → IsZero ((H m).obj ((S i)⟦n⟧)))
    {β : Type w} {d : β → ℤ} {P : β → C → C} (hP : ∀ b N, Nonempty (P b N ≅ N⟦d b⟧))
    {s : ∀ b N, P b N ⟶ G.obj N}
    (hs : ∀ N, Nonempty (IsColimit (Cofan.mk (G.obj N) fun b => s b N))) {z : G ⟶ G}
    (hz : ∀ i : ℤ, ∃ a : G ≅ G, ∀ b N, d b = i → s b N ≫ z.app N = s b N ≫ a.hom.app N) :
    IsIso z := by
  have := NatTrans.isIso_app_of_compact_generators z S hc hgen fun i n => hH _ fun m => by
    obtain ⟨a, ha⟩ := hz (-m - n)
    obtain ⟨h⟩ := hs ((S i)⟦n⟧)
    refine isIso_map_of_agrees h (a := a.hom.app _) fun b => ?_
    by_cases hb : d b = -m - n
    · exact Or.inr (ha b _ hb)
    · obtain ⟨e⟩ := hP b ((S i)⟦n⟧)
      exact Or.inl ((hS i m (n + d b) (by lia)).of_iso
        ((H m).mapIso (e ≪≫ ((shiftFunctorAdd C n (d b)).app (S i)).symm)))
  exact NatIso.isIso_of_isIso_app z

end SatakeTheory.CoarseFunctor
