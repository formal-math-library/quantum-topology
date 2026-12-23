/-
The value of a word is linear in a coupon.
-/
import Canon.Lyubashenko.Proofs.Bichrome.Value
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The value of a word is linear in a coupon
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Generator

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Lists

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A coupon on a blue bundle with blue ends above has blue lowered ends. -/
theorem isSeparated_coupon {red : κ → Prop} {l s t r : List (TangleEnd κ)} (f : Coupon s t)
    (hs : ∀ a ∈ s ++ t, ¬ red a.1) : IsSeparated red [(⟨l, .coupon f, r⟩ : Slice κ Coupon)] := by
  intro x hx _ a ha
  obtain rfl := List.mem_singleton.1 hx
  simp only [block, Generator.src, Generator.tgt, dualEnds, List.mem_append, List.mem_reverse,
    List.mem_map] at ha
  rcases ha with ⟨b, hb, rfl⟩ | hb
  · simpa [TangleEnd.flip] using hs b (List.mem_append_left _ hb)
  · exact hs a (List.mem_append_right _ hb)

end Lists

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} (hI : ModifiedTrace.IsIdeal I)
  (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)

/-- The value is linear in a coupon. -/
theorem exists_linearMap_value_coupon {b a : List (Sl C)} {l r s u : List (TangleEnd C)}
    (hb : IsPath [] b (l ++ (s ++ r))) (ha : IsPath (l ++ (u ++ r)) a [])
    (sb : IsSeparated red b) (sa : IsSeparated red a) :
    ∃ φ : (lineObj s ⟶ lineObj u) →ₗ[k] k, ∀ f : Box C s u,
      value j α red (fun P g => t P g) (b ++ (⟨l, .coupon f, r⟩ :: a)) = φ f := by
  have rb := reads_nf hb sb
  have ra := reads_nf ha sa
  set A := (nf red a).ends
  set W := carryWord (Coupon := NoCoupon C) l s r (dualEnds s ++ u) u
  set N := (nf red b).ends ++ ((dualEnds s ++ u) ++ A)
  set G := (nf red b).word.map (Slice.whisker · [] ((dualEnds s ++ u) ++ A)) ++
    (W.map (Slice.whisker · [] A) ++ (nf red a).word)
  by_cases hN : I (lineObj N)
  swap
  · refine ⟨0, fun f => ?_⟩
    rw [value, dif_neg fun h => hN ?_]
    · rfl
    simpa [nf_append, nf, low_of_keep_none (red := red) (x := (⟨l, .coupon f, r⟩ : Sl C)) rfl,
      Normal.below, block, Generator.src, Generator.tgt, N, A] using h.2
  have p₁ : IsPath [] ((nf red a).vec ++ (cupsWord (dualEnds s)).map (Slice.whisker · [] A))
      (dualEnds s ++ (s ++ A)) := by
    refine ra.vec.append ?_
    simpa [dualEnds_dualEnds] using
      (isPath_cupsWord (Coupon := Box C) (dualEnds s)).whisker [] A
  have p₂ : IsPath (dualEnds s ++ (u ++ A))
      ((nf red b).vec.map (Slice.whisker · [] ((dualEnds s ++ u) ++ A))) N := by
    simpa [N] using rb.vec.whisker [] ((dualEnds s ++ u) ++ A)
  have hadd : ∀ f g : lineObj s ⟶ lineObj u, padEnds id (dualEnds s) A (f + g) =
      padEnds id (dualEnds s) A f + padEnds id (dualEnds s) A g := fun f g => by
    simp [padEnds, MonoidalPreadditive.whiskerLeft_add, MonoidalPreadditive.add_whiskerRight]
  have hsmul : ∀ (x : k) (f : lineObj s ⟶ lineObj u), padEnds id (dualEnds s) A (x • f) =
      x • padEnds id (dualEnds s) A f := fun x f => by
    simp [padEnds]
  refine ⟨{
    toFun := fun f => t ⟨lineObj N, hN⟩ (zv j α (evs G) N ≫
      evalPath id boxMap _ p₁ ≫ padEnds id (dualEnds s) A f ≫ evalPath id boxMap _ p₂)
    map_add' := fun f g => by
      rw [hadd, Preadditive.add_comp]
      exact (congrArg (t _) ((congrArg (_ ≫ ·) (Preadditive.comp_add _ _ _ _ _ _)).trans
        (Preadditive.comp_add _ _ _ _ _ _))).trans (map_add _ _ _)
    map_smul' := fun x f => by
      rw [hsmul, Linear.smul_comp]
      exact (congrArg (t _) ((congrArg (_ ≫ ·) (Linear.comp_smul _ _ _ _ _ _)).trans
        (Linear.comp_smul _ _ _ _ _ _))).trans (map_smul _ _ _) }, fun f => ?_⟩
  have hn : nf red (b ++ (⟨l, .coupon f, r⟩ :: a)) = ⟨N,
      ((nf red a).vec ++ (cupsWord (dualEnds s)).map (Slice.whisker · [] A)) ++
        ((⟨dualEnds s, .coupon f, A⟩ : Sl C) ::
          (nf red b).vec.map (Slice.whisker · [] ((dualEnds s ++ u) ++ A))), G⟩ := by
    simp [nf_append, nf, low_of_keep_none (red := red) (x := (⟨l, .coupon f, r⟩ : Sl C)) rfl,
      Normal.below, block, blockWord, Generator.src, Generator.tgt, N, A, G, W, Slice.whisker,
      List.append_assoc]
  have px : IsPath (dualEnds s ++ (s ++ A)) ((⟨dualEnds s, .coupon f, A⟩ : Sl C) ::
      (nf red b).vec.map (Slice.whisker · [] ((dualEnds s ++ u) ++ A))) N := ⟨rfl, p₂⟩
  have gen : ∀ (U : List (Sl C)) (M : Normal C (Box C)), nf red U = M →
      ∀ (p : IsPath [] M.vec M.ends) (q : I (lineObj M.ends)),
        value j α red (fun P g => t P g) U =
          t ⟨lineObj M.ends, q⟩ (zv j α (evs M.word) M.ends ≫ evalPath id boxMap M.vec p) := by
    rintro U M rfl p q
    rw [value, dif_pos ⟨p, q⟩]
  rw [gen _ _ hn (p₁.append px) hN]
  refine congrArg (fun z => t ⟨lineObj N, hN⟩ (zv j α (evs G) N ≫ z)) ?_
  refine (evalPath_append id boxMap p₁ px (p₁.append px)).trans (congrArg (_ ≫ ·) ?_)
  simp only [evalPath, Slice.eval, Generator.eval, boxMap]
  exact Category.id_comp _

end Value

end Lyubashenko.Bichrome
