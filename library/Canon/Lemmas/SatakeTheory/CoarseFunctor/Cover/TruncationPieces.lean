import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Objects whose truncations to single degrees have a property

Let a triangulated category with a t-structure have compact generators from which there are only
zero maps to the objects of very low and of very high degree.  A triangulated property closed under
countable products and coproducts then holds for an object as soon as it holds for its truncations
to single degrees: the object is the colimit of its truncations from above, and each of these is the
limit of truncations to finitely many degrees.

## Main results

* `SatakeTheory.CoarseFunctor.prop_of_oneSubShift`: objects with compatible maps to a sequence.
* `SatakeTheory.CoarseFunctor.prop_of_truncGELE`: the statement.
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated Triangulated Triangulated.CompactLocalizing
  Triangulated.CompactThick Opposite
open scoped CategoryTheory.Pretriangulated.Opposite

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Composition with one minus the shift of a sequence is bijective on the maps to an object that
receives only zero maps from the later members of the sequence. -/
theorem bijective_oneSubShift_comp [HasCoproducts.{w} C] (W : ℕ → C) (t : ∀ n, W n ⟶ W (n + 1))
    {x : C} {m : ℕ} (hx : ∀ k, m ≤ k → ∀ f : W k ⟶ x, f = 0) :
    Function.Bijective fun f : (∐ fun n : ULift.{w} ℕ => W n.down) ⟶ x =>
      oneSubShift.{w} W t ≫ f := by
  let T : ULift.{w} ℕ → C := fun n => W n.down
  refine ⟨fun f f' h => ?_, fun h =>
    ⟨∑ j ∈ Finset.range m, telescopeTo W t j ≫ Sigma.ι T ⟨j⟩ ≫ h, ?_⟩⟩
  · have hg : ∀ k : ℕ, Sigma.ι T ⟨k⟩ ≫ (f - f') = t k ≫ Sigma.ι T ⟨k + 1⟩ ≫ (f - f') := fun k => by
      have h₀ : (Sigma.ι T ⟨k⟩ - t k ≫ Sigma.ι T ⟨k + 1⟩) ≫ (f - f') = 0 := by
        rw [← ι_oneSubShift, assoc, Preadditive.comp_sub]
        exact (congrArg (_ ≫ ·) (sub_eq_zero.2 h)).trans comp_zero
      rw [Preadditive.sub_comp, assoc] at h₀
      exact sub_eq_zero.1 h₀
    have hz : ∀ d k : ℕ, m ≤ k + d → Sigma.ι T ⟨k⟩ ≫ (f - f') = 0 := by
      intro d
      induction d with
      | zero => exact fun k hk => hx k hk _
      | succ d ih => exact fun k hk => by rw [hg, ih (k + 1) (by omega), comp_zero]
    exact sub_eq_zero.1 (Sigma.hom_ext _ _ fun ⟨k⟩ => (hz m k (by omega)).trans comp_zero.symm)
  · refine Sigma.hom_ext _ _ fun ⟨k⟩ => ?_
    have h₀ : oneSubShift.{w} W t ≫ ∑ j ∈ Finset.range m, telescopeTo W t j ≫ Sigma.ι T ⟨j⟩ ≫ h =
        ∑ j ∈ Finset.range m, sigmaProj T ⟨j⟩ ≫ Sigma.ι T ⟨j⟩ ≫ h := by
      rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← assoc]
      exact congrArg (· ≫ _) (telescopeMap_telescopeTo W t j)
    refine (congrArg (Sigma.ι T ⟨k⟩ ≫ ·) h₀).trans ?_
    rw [Preadditive.comp_sum]
    by_cases hk : k < m
    · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 hk) fun j _ hj => ?_, ← assoc,
        ι_sigmaProj_self, id_comp]
      rw [← assoc, ι_sigmaProj_of_ne _ (fun e => hj (congrArg ULift.down e).symm), zero_comp]
    · rw [Finset.sum_eq_zero fun j hj => ?_]
      · exact (hx k (not_lt.1 hk) _).symm
      · rw [← assoc, ι_sigmaProj_of_ne _ fun e => hk ((congrArg ULift.down e).trans_lt
          (Finset.mem_range.1 hj)), zero_comp]

/-- Composition with one minus the shift of a sequence is bijective on the maps from a compact
object from which there are only zero maps to the later members of the sequence. -/
theorem bijective_comp_oneSubShift [HasCoproducts.{w} C] (W : ℕ → C) (t : ∀ n, W n ⟶ W (n + 1))
    {x : C} (hc : factorsFiniteSums.{w} C x) {m : ℕ} (hx : ∀ k, m ≤ k → ∀ f : x ⟶ W k, f = 0) :
    Function.Bijective fun f : x ⟶ ∐ fun n : ULift.{w} ℕ => W n.down =>
      f ≫ oneSubShift.{w} W t := by
  let T : ULift.{w} ℕ → C := fun n => W n.down
  refine ⟨fun f f' h => sub_eq_zero.1 ?_, fun h => ?_⟩
  · obtain ⟨s, hs⟩ := hc T (f - f')
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun ⟨j⟩ _ => ?_
    have h₀ : (f - f') ≫ sigmaProj T ⟨j⟩ = 0 := by
      rw [← telescopeMap_telescopeTo W t j, ← assoc, Preadditive.sub_comp]
      exact (congrArg (· ≫ _) (sub_eq_zero.2 h)).trans zero_comp
    rw [← assoc, h₀, zero_comp]
  · have hk : ∀ d k : ℕ, m ≤ k + d → ∀ h : x ⟶ W k,
        ∃ f, f ≫ oneSubShift.{w} W t = h ≫ Sigma.ι T ⟨k⟩ := by
      intro d
      induction d with
      | zero => exact fun k hk h => ⟨0, by rw [hx k hk h, zero_comp, zero_comp]⟩
      | succ d ih =>
        intro k hk h
        obtain ⟨f, hf⟩ := ih (k + 1) (by omega) (h ≫ t k)
        refine ⟨h ≫ Sigma.ι T ⟨k⟩ + f, ?_⟩
        rw [Preadditive.add_comp, hf, assoc, ι_oneSubShift, Preadditive.comp_sub, assoc,
          sub_add_cancel]
    obtain ⟨s, hs⟩ := hc T h
    choose f hf using fun k => hk m k (by omega) (h ≫ sigmaProj T ⟨k⟩)
    refine ⟨∑ j ∈ s, f j.down, ?_⟩
    change (∑ j ∈ s, f j.down) ≫ oneSubShift.{w} W t = h
    rw [← hs, Preadditive.sum_comp, sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun j _ => (hf j.down).trans (assoc _ _ _)

variable [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]

/-- Let an object have compatible maps to the members of a sequence on the coproduct of which one
minus the shift is invertible.  If a triangulated property closed under countable coproducts holds
for the cones of the maps, it holds for the object. -/
theorem prop_of_oneSubShift [HasCoproducts.{w} C] (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))] {M : C}
    (W : ℕ → C) (t : ∀ n, W n ⟶ W (n + 1)) [IsIso (oneSubShift.{w} W t)] (a : ∀ n, M ⟶ W n)
    (ha : ∀ n, a n ≫ t n = a (n + 1)) (h : ∀ n, P.trW (a n)) : P M := by
  let u : (∐ fun _ : ULift.{w} ℕ => M) ⟶ ∐ fun n : ULift.{w} ℕ => W n.down :=
    Limits.Sigma.map fun n => a n.down
  have hu : P.trW u := trW_sigmaMap P _ fun n => h n.down
  have hcomm : (oneSubShift.{w} (fun _ => M) fun _ => 𝟙 M) ≫ u = u ≫ oneSubShift.{w} W t := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    simp only [u, oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, id_comp,
      Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc, Preadditive.comp_sub, ← ha, assoc]
  have hd : P.trW (oneSubShift.{w} (fun _ => M) fun _ => 𝟙 M) := by
    refine trW_of_postcomp P _ u hu ?_
    rw [hcomm]
    exact MorphismProperty.RespectsIso.postcomp P.trW (oneSubShift.{w} W t) u hu
  obtain ⟨δ, hT⟩ := exists_triangle_oneSubShift_const.{w} M
  exact (P.trW_iff_of_distinguished _ hT).1 hd

variable (t : TStructure C) (P : ObjectProperty C)

/-- The cone of a step between truncations from above is a truncation to one degree. -/
theorem trW_natTransTruncLTOfLE {M : C} {n m : ℤ} (hn : n + 1 = m)
    (h : P ((t.truncGELE n n).obj M)) :
    P.trW ((t.natTransTruncLTOfLE n m (by omega)).app M) := by
  subst hn
  have := t.isIso_truncLT_map_truncLTι_app n (n + 1) (by omega) M
  rw [← P.trW.cancel_left_of_respectsIso ((t.truncLT n).map ((t.truncLTι (n + 1)).app M)),
    show (t.truncLT n).map ((t.truncLTι (n + 1)).app M) ≫
      (t.natTransTruncLTOfLE n (n + 1) (by omega)).app M = (t.truncLTι n).app _ from ?_]
  · exact ObjectProperty.trW.mk P (t.triangleLTGE_distinguished n _) h
  · have : t.IsLE ((t.truncLT n).obj ((t.truncLT (n + 1)).obj M)) (n + 1 - 1) :=
      t.isLE_truncLT_obj _ _ _ (by omega)
    refine t.to_truncLT_obj_ext ?_
    rw [assoc, t.natTransTruncLTOfLE_ι_app]
    exact (t.truncLTι n).naturality _

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] in
/-- There are only zero maps from a shift of an object if there are only zero maps from the object
to the opposite shift of the target. -/
theorem hom_shift_eq_zero {x X : C} (n : ℤ) (h : ∀ f : x ⟶ X⟦-n⟧, f = 0) (f : x⟦n⟧ ⟶ X) : f = 0 :=
  ((shiftEquiv C n).toAdjunction.homEquiv x X).injective ((h _).trans (h _).symm)

variable [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] {ι : Type*} {G : ι → C}
  (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hG : ∀ i, ∃ a, ∀ X, t.IsLE X a → ∀ f : G i ⟶ X, f = 0)
include hgen hG

/-- A property closed under countable products holds for the truncations of an object from above if
it holds for those to single degrees. -/
theorem prop_truncLT_of_truncGELE [HasProducts.{w} C]
    [P.IsClosedUnderLimitsOfShape (Discrete (ULift.{w} ℕ))] {M : C}
    (hM : ∀ n, P ((t.truncGELE n n).obj M)) (b : ℤ) : P ((t.truncLT b).obj M) := by
  let W : ℕ → C := fun n => (t.truncLT (b - n)).obj M
  let s (n : ℕ) : W (n + 1) ⟶ W n :=
    (t.natTransTruncLTOfLE (b - (n + 1 : ℕ)) (b - n) (by omega)).app M
  let a (n : ℕ) : W n ⟶ (t.truncLT b).obj M := (t.natTransTruncLTOfLE _ _ (by omega)).app M
  have ha (n : ℕ) : s n ≫ a n = a (n + 1) := t.natTransTruncLTOfLE_trans_app _ _ _ _ _ M
  have h (n : ℕ) : P.trW (a n) := by
    induction n with
    | zero =>
      have h₀ : ∀ {c} (h : c = b), P.trW ((t.natTransTruncLTOfLE c b h.le).app M) := by
        rintro _ rfl
        rw [t.natTransTruncLTOfLE_refl_app]
        exact P.trW.id_mem _
      exact h₀ (by simp)
    | succ n ih =>
      exact ha n ▸ P.trW.comp_mem _ _
        (trW_natTransTruncLTOfLE t P (by push_cast; omega) (hM _)) ih
  have : IsIso (oneSubShift.{w} (fun n => op (W n)) fun n => (s n).op).unop := by
    refine isIso_of_bijective_of_detects (fun p : ι × ℤ => (G p.1)⟦p.2⟧) (fun p n =>
      ⟨(p.1, p.2 + n), ⟨(shiftFunctorAdd C p.2 n).app _⟩⟩)
      (fun Z hZ => hgen Z fun i n => hZ (i, n)) _ fun ⟨i, n⟩ => ?_
    obtain ⟨c, hc⟩ := hG i
    have h := bijective_oneSubShift_comp.{w} (fun n => op (W n)) (fun n => (s n).op)
      (x := op ((G i)⟦n⟧)) (m := (b - c + n).toNat) fun k hk f => Quiver.Hom.unop_inj <|
        hom_shift_eq_zero n (hc _ ?_) f.unop
    · exact ⟨fun f f' e => Quiver.Hom.op_inj (h.1 (Quiver.Hom.unop_inj e)), fun f =>
        (h.2 f.op).imp' Quiver.Hom.unop fun g hg => congrArg Quiver.Hom.unop hg⟩
    · have := t.isLE_truncLT_obj M (b - k) (c - n) (by omega)
      exact t.isLE_shift _ (c - n) (-n) c
  have := (isIso_unop_iff _).1 this
  have : P.IsClosedUnderLimitsOfShape (Discrete (ULift.{w} ℕ))ᵒᵖ :=
    P.isClosedUnderLimitsOfShape_iff_of_equivalence (Discrete.opposite _).symm |>.1 inferInstance
  exact prop_of_oneSubShift.{w} P.op (M := op ((t.truncLT b).obj M)) _ (fun n => (s n).op)
    (fun n => (a n).op) (fun n => congrArg Quiver.Hom.op (ha n)) fun n => P.trW_op_iff.2 (h n)

/-- **A property closed under countable products and coproducts holds for an object if it holds for
its truncations to single degrees.** -/
theorem prop_of_truncGELE [HasCoproducts.{w} C] [HasProducts.{w} C]
    [P.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    [P.IsClosedUnderLimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hc : ∀ i, factorsFiniteSums.{w} C (G i))
    (hG' : ∀ i, ∃ a, ∀ X, t.IsGE X a → ∀ f : G i ⟶ X, f = 0) {M : C}
    (hM : ∀ n, P ((t.truncGELE n n).obj M)) : P M := by
  let W : ℕ → C := fun n => (t.truncGE n).obj M
  let s (n : ℕ) : W n ⟶ W (n + 1) := (t.natTransTruncGEOfLE n (n + 1 : ℕ) (by omega)).app M
  have : IsIso (oneSubShift.{w} W s) := by
    refine isIso_of_bijective_of_detects (fun p : ι × ℤ => (G p.1)⟦p.2⟧) (fun p n =>
      ⟨(p.1, p.2 + n), ⟨(shiftFunctorAdd C p.2 n).app _⟩⟩)
      (fun Z hZ => hgen Z fun i n => hZ (i, n)) _ fun ⟨i, n⟩ => ?_
    obtain ⟨a, ha⟩ := hG' i
    refine bijective_comp_oneSubShift W s ((factorsFiniteSums.{w} C).le_shift n _ (hc i))
      (m := (a - n).toNat) fun k hk => hom_shift_eq_zero n (ha _ ?_)
    have := t.isGE_truncGE_obj M k (a - n) (by omega)
    exact t.isGE_shift _ (a - n) (-n) a
  exact prop_of_oneSubShift.{w} P W s (fun n => (t.truncGEπ n).app M)
    (fun n => t.π_natTransTruncGEOfLE_app _ _ _ M) fun n =>
      ObjectProperty.trW.mk' P (t.triangleLTGE_distinguished n M)
        (prop_truncLT_of_truncGELE t P hgen hG hM n)

end SatakeTheory.CoarseFunctor
