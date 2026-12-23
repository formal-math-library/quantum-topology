/-
In Wehrli's category of dotted cobordisms every morphism is a combination of disks.
-/
import Canon.Khovanov.Mutation
import Canon.Lemmas.BarNatan.DottedSpan

/-!
# Disks span Wehrli's category

In `KhovanovB.Wehrli.CobEll` the three relations cut every component into disks, which may carry
any number of dots, beside closed components.  The proof is the one for `BarNatan.Cob3Dotl`
without the step that removes dots.

## Main results

* `KhovanovB.Wehrli.CobEll.homMk_neckOff`: neck cutting in closed form.
* `KhovanovB.Wehrli.CobEll.hom_induction`: morphisms are combinations of dotted cobordisms.
* `KhovanovB.Wehrli.CobEll.mem_span_disks`: they are combinations of disks and closed components.
-/

open CategoryTheory BarNatan

noncomputable section

namespace KhovanovB.Wehrli.CobEll

variable {k : ℕ} {O O' : Smoothing k}

/-- A formal combination among the generators of the relations is zero. -/
theorem map_eq_zero_of_mem_localGen
    {x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'} (hx : x ∈ localGen O O') :
    (CobEll.quotient k).map x = 0 := by
  have h : localRel k x 0 := AddSubgroup.subset_closure
    ⟨O, O', 𝟙 _, x, 𝟙 _, hx, by rw [sub_zero, Category.comp_id, Category.id_comp]⟩
  exact (CategoryTheory.Quotient.sound (localRel k) h).trans ((CobEll.quotient k).map_zero _ _)

/-- A sphere without dots kills a cobordism. -/
theorem homMk_eq_zero_of_sphere (C : DottedCobordism O O') (h : (0, 0) ∈ C.closed) :
    CobEll.homMk C = 0 :=
  map_eq_zero_of_mem_localGen (Or.inl ⟨C, h, rfl⟩)

/-- A sphere with one dot may be removed. -/
theorem homMk_addClosed_zero_one (C : DottedCobordism O O') :
    CobEll.homMk (C.addClosed 0 1) = CobEll.homMk C := by
  have h := map_eq_zero_of_mem_localGen (Or.inr (Or.inl ⟨C, rfl⟩) : _ ∈ localGen O O')
  rw [Functor.map_sub, sub_eq_zero] at h
  exact h

/-- Neck cutting, the tube and the two disks written as new loops that are capped off. -/
theorem homMk_neckOff (D : DottedCobordism (O.addLoops 2) O') :
    CobEll.homMk D.neckOff =
      CobEll.homMk (D.capOff ![1, 0]) + CobEll.homMk (D.capOff ![0, 1]) := by
  have h := map_eq_zero_of_mem_localGen (Or.inr (Or.inr ⟨D, rfl⟩) : _ ∈ localGen O O')
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero] at h
  rw [← DottedCobordism.neck_comp, ← DottedCobordism.caps_comp, ← DottedCobordism.caps_comp]
  exact h

/-- A morphism plus itself is zero. -/
theorem add_self {X Y : CobEll k} (f : X ⟶ Y) : f + f = 0 := by
  rw [← two_smul (ZMod 2) f, show (2 : ZMod 2) = 0 from by decide, zero_smul]

/-- A handle on a closed component kills a cobordism. -/
theorem homMk_addClosed_succ (C : DottedCobordism O O') (g d : ℕ) :
    CobEll.homMk (C.addClosed (g + 1) d) = 0 := by
  rw [← DottedCobordism.neckOff_withNeck, homMk_neckOff, DottedCobordism.capOff_withNeck,
    DottedCobordism.capOff_withNeck]
  exact add_self _

/-- To prove a property of all morphisms it suffices to prove it for zero, for the dotted
cobordisms, for sums and for multiples. -/
theorem hom_induction {P : (CobEll.of O ⟶ CobEll.of O') → Prop} (zero : P 0)
    (homMk : ∀ C : DottedCobordism O O', P (CobEll.homMk C))
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : ZMod 2) f, P f → P (r • f))
    (f : CobEll.of O ⟶ CobEll.of O') : P f := by
  obtain ⟨c, rfl⟩ := (CobEll.quotient k).map_surjective f
  induction c using Cob3Dot.hom_induction with
  | zero => exact ((CobEll.quotient k).map_zero _ _).symm ▸ zero
  | freeMk C => exact homMk C
  | add c₁ c₂ h₁ h₂ => exact ((CobEll.quotient k).map_add).symm ▸ add _ _ h₁ h₂
  | smul r c h => exact smul r _ h

/-- A dotted cobordism is a combination of cobordisms all of whose components with boundary are
disks. -/
theorem homMk_mem_span_disks (C : DottedCobordism O O') :
    CobEll.homMk C ∈ Submodule.span (ZMod 2)
      {f | ∃ C' : DottedCobordism O O', (∀ y, C'.IsDiskAt y) ∧ f = CobEll.homMk C'} := by
  induction hn : C.excess using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases hex : ∃ x, ¬ C.IsDiskAt x
    · obtain ⟨x, hx⟩ := hex
      rw [← C.neckOff_cutCircle x, homMk_neckOff]
      exact add_mem (ih _ (hn ▸ C.excess_capOff_cutCircle_lt hx _) _ rfl)
        (ih _ (hn ▸ C.excess_capOff_cutCircle_lt hx _) _ rfl)
    · exact Submodule.subset_span ⟨C, fun y => not_not.1 (not_exists.1 hex y), rfl⟩

/-- **Every morphism is a combination of cobordisms all of whose components with boundary are
disks.** -/
theorem mem_span_disks (f : CobEll.of O ⟶ CobEll.of O') :
    f ∈ Submodule.span (ZMod 2)
      {f | ∃ C' : DottedCobordism O O', (∀ y, C'.IsDiskAt y) ∧ f = CobEll.homMk C'} :=
  hom_induction (zero_mem _) homMk_mem_span_disks (fun _ _ hf hg => add_mem hf hg)
    (fun r _ hf => Submodule.smul_mem _ r hf) f

end KhovanovB.Wehrli.CobEll
