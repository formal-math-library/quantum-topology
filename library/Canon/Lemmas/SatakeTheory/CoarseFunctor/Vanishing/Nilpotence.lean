import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Sequences of maps that vanish on homology

Let homological functors on a triangulated category keep coproducts and detect zero objects.  If
each element of their values on a sequence of objects becomes zero after finitely many steps, the
telescope of the sequence is zero, so a map from a compact object to the first term becomes zero
after finitely many steps.

See more: Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
representability*, 1 and 2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_comp_stepTo_eq_zero`: the statement.
-/

universe w v u t t'

open CategoryTheory Limits Pretriangulated Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {C : Type u} [Category.{v} C]

/-- A subgroup of the value of a functor that keeps a coproduct is everything if it contains the
values of the summands. -/
theorem eq_top_of_map_ι_mem {J : Type w} (F : C ⥤ AddCommGrpCat.{t})
    [PreservesColimitsOfShape (Discrete J) F] (Y : J → C) [HasCoproduct Y]
    (G : AddSubgroup (F.obj (∐ Y))) (hG : ∀ j z, F.map (Sigma.ι Y j) z ∈ G) : G = ⊤ := by
  have h : AddCommGrpCat.ofHom (QuotientAddGroup.mk' G) = 0 :=
    (isColimitOfPreserves F (coproductIsCoproduct Y)).hom_ext fun ⟨j⟩ => by
      ext z
      exact (QuotientAddGroup.eq_zero_iff _).2 (hG j z)
  refine (AddSubgroup.eq_top_iff' G).2 fun x => (QuotientAddGroup.eq_zero_iff x).1 ?_
  exact ConcreteCategory.congr_hom h x

variable [Preadditive C]

/-- An element of the value of a coproduct is zero if its components are. -/
theorem eq_zero_of_map_sigmaProj {J : Type w} (F : C ⥤ AddCommGrpCat.{t}) [F.Additive]
    [PreservesColimitsOfShape (Discrete J) F] (Y : J → C) [HasCoproduct Y] {x : F.obj (∐ Y)}
    (hx : ∀ j, F.map (sigmaProj Y j) x = 0) : x = 0 := by
  classical
  let G : AddSubgroup (F.obj (∐ Y)) :=
    { carrier := {x | ∃ s, ∀ t, s ⊆ t → F.map (sigmaRestrict Y t) x = x}
      zero_mem' := ⟨∅, fun _ _ => map_zero _⟩
      add_mem' := by
        rintro a b ⟨s, hs⟩ ⟨s', hs'⟩
        exact ⟨s ∪ s', fun t ht => by
          rw [map_add, hs t (Finset.union_subset_left ht), hs' t (Finset.union_subset_right ht)]⟩
      neg_mem' := by
        rintro a ⟨s, hs⟩
        exact ⟨s, fun t ht => by rw [map_neg, hs t ht]⟩ }
  have hG : G = ⊤ := eq_top_of_map_ι_mem F Y G fun j z => ⟨{j}, fun t ht => by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp,
      ι_sigmaRestrict_of_mem Y (Finset.singleton_subset_iff.1 ht)]⟩
  obtain ⟨s, hs⟩ : x ∈ G := hG ▸ AddSubgroup.mem_top x
  rw [← hs s subset_rfl]
  refine Finset.sum_induction _ (fun g => F.map g x = 0) (fun g g' hg hg' => ?_) ?_ fun j _ => ?_
  · rw [F.map_add, AddCommGrpCat.hom_add_apply, hg, hg', add_zero]
  · rw [F.map_zero]
    rfl
  · rw [F.map_comp, ConcreteCategory.comp_apply, hx, map_zero]

variable [HasCoproducts.{w} C] (W : ℕ → C) (s : ∀ n, W n ⟶ W (n + 1))

/-- If the elements of the values of a functor that keeps coproducts become zero along a sequence,
the difference of the identity and the shift of the telescope is onto on values. -/
theorem range_map_telescopeMap (F : C ⥤ AddCommGrpCat.{t}) [F.Additive]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]
    (hs : ∀ n (z : F.obj (W n)), ∃ m, n ≤ m ∧ F.map (stepTo W s n m) z = 0) :
    (F.map (telescopeMap W s)).hom.range = ⊤ := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  refine eq_top_of_map_ι_mem F Y _ fun ⟨n⟩ z => ?_
  obtain ⟨m, hnm, hm⟩ := hs n z
  refine Nat.decreasingInduction' (n := m) (m := n) (P := fun k => ∀ z : F.obj (W k),
    F.map (stepTo W s k m) z = 0 → F.map (Sigma.ι Y ⟨k⟩) z ∈ (F.map (telescopeMap W s)).hom.range)
    (fun k hk _ ih z hz => ?_) hnm (fun z hz => ?_) z hm
  · rw [stepTo_succ W s hk, F.map_comp, ConcreteCategory.comp_apply] at hz
    have h : F.map (Sigma.ι Y ⟨k⟩) z = F.map (telescopeMap W s) (F.map (Sigma.ι Y ⟨k⟩) z) +
        F.map (Sigma.ι Y ⟨k + 1⟩) (F.map (s k) z) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.map_comp, ← F.map_comp,
        ← AddCommGrpCat.hom_add_apply, ← F.map_add, telescopeMap, Sigma.ι_desc, sub_add_cancel]
    rw [h]
    exact add_mem ⟨_, rfl⟩ (ih _ hz)
  · rw [stepTo_self, F.map_id] at hz
    rw [show z = 0 from hz, map_zero]
    exact zero_mem _

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- **Maps from a compact object along a sequence that vanishes on homology.** -/
theorem exists_comp_stepTo_eq_zero {ι : Type t'} (H : ι → C ⥤ AddCommGrpCat.{t})
    [∀ i, (H i).IsHomological] [∀ i, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (H i)]
    (hH : ∀ Z, (∀ i, IsZero ((H i).obj Z)) → IsZero Z) {y : C} (hy : factorsFiniteSums.{w} C y)
    (hs : ∀ i n (z : (H i).obj (W n)), ∃ m, n ≤ m ∧ (H i).map (stepTo W s n m) z = 0)
    (f : y ⟶ W 0) : ∃ N, f ≫ stepTo W s 0 N = 0 := by
  let Y := fun n : ULift.{w} ℕ => W n.down
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle (telescopeMap W s)
  have hZ : IsZero Z := hH Z fun i => by
    refine ((H i).map_distinguished_exact _ (rot_of_distTriang _ hT)).isZero_of_both_zeros ?_ ?_
    · change (H i).map a = 0
      ext x
      obtain ⟨x, rfl⟩ : x ∈ ((H i).map (telescopeMap W s)).hom.range :=
        range_map_telescopeMap W s (H i) (hs i) ▸ AddSubgroup.mem_top x
      change (H i).map a ((H i).map (telescopeMap W s) x) = 0
      rw [← ConcreteCategory.comp_apply, ← (H i).map_comp]
      exact (ConcreteCategory.congr_hom ((congrArg (H i).map
        (comp_distTriang_mor_zero₁₂ _ hT)).trans ((H i).map_zero _ _)) x)
    · change (H i).map b = 0
      ext x
      refine eq_zero_of_map_sigmaProj (shiftFunctor C (1 : ℤ) ⋙ H i) Y fun N => ?_
      rw [← telescopeMap_telescopeTo W s N.down, Functor.map_comp, ConcreteCategory.comp_apply]
      refine (congrArg _ ?_).trans (map_zero _)
      change (H i).map ((shiftFunctor C (1 : ℤ)).map (telescopeMap W s)) ((H i).map b x) = 0
      rw [← ConcreteCategory.comp_apply, ← (H i).map_comp]
      exact (ConcreteCategory.congr_hom ((congrArg (H i).map
        (comp_distTriang_mor_zero₃₁ _ hT)).trans ((H i).map_zero _ _)) x)
  have : IsIso (telescopeMap W s) := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
  let i₀ : W 0 ⟶ ∐ Y := Sigma.ι Y ⟨0⟩
  obtain ⟨t, ht⟩ := hy Y (f ≫ i₀ ≫ inv (telescopeMap W s))
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset t
  refine ⟨N.down, ?_⟩
  have h : i₀ ≫ telescopeTo W s N.down = stepTo W s 0 N.down := Sigma.ι_desc _ _
  have hp : sigmaRestrict Y t ≫ sigmaProj Y N = 0 := by
    rw [sigmaRestrict, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Category.assoc, ι_sigmaProj_of_ne _ (ne_of_mem_of_not_mem hj hN), comp_zero]
  calc f ≫ stepTo W s 0 N.down
      = (f ≫ i₀ ≫ inv (telescopeMap W s)) ≫ telescopeMap W s ≫ telescopeTo W s N.down := by
        rw [← h]
        simp
    _ = 0 := by
        rw [telescopeMap_telescopeTo, ← ht, Category.assoc]
        exact (congrArg (_ ≫ ·) hp).trans comp_zero

end SatakeTheory.CoarseFunctor
