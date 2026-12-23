/-
The system of sections of a bounded below complex of flasque sheaves is continuous and satisfies
the deformation lemma; supported stalks as acyclicity of restriction.
-/
import Canon.Lemmas.MicrolocalSheaf.Deformation
import Canon.Lemmas.MicrolocalSheaf.Estimates.Restrictions
import Canon.Lemmas.MicrolocalSheaf.SectionsSystem
import Canon.Lemmas.MicrolocalSheaf.SupportBridge

/-!
# The system of sections in the form of the estimates

For a bounded below complex of flasque sheaves the system of sections is continuous and
deformation invariant, and its restriction is acyclic at a point exactly when the relative
sections are; for injectives this is the vanishing of the supported stalk.

## Main results

* `TopCat.SheafComplex.restrictionAcyclicAt_iff`.
* `TopCat.SheafComplex.isContinuous_sectionsSystem`,
  `TopCat.SheafComplex.isDeformationInvariant_sectionsSystem`.
* `MicrolocalSheaf.supportStalkVanishes_iff_restrictionAcyclicAt`.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace TopCat.SheafComplex

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} (hfl : ∀ i, (F.X i).IsFlasque)
  {n₀ : ℤ} (hb : ∀ i < n₀, IsZero (F.X i))

/-- Acyclicity of restriction to `Ω` at a point is acyclicity of the sections vanishing on `Ω`. -/
theorem restrictionAcyclicAt_iff (Ω : Opens X) (x : X) :
    (sectionsSystem F hfl hb).RestrictionAcyclicAt Ω x ↔ RelAcyclicAt F Ω ⊤ x := by
  constructor
  · intro h k V hxV c hc
    obtain ⟨W, hW, hxW, hbc⟩ := (h k V hxV).1 (cohomologyClass F ⟨c, hc.1⟩) <| by
      refine (cohomologyClass_eq_zero_iff F
        (cocyclesRes F (inf_le_left : V ⊓ ⊤ ⊓ Ω ≤ V ⊓ ⊤) ⟨c, hc.1⟩)).2 ?_
      show IsRelCoboundary ⊥ (res F inf_le_left c)
      rw [hc.2.res_eq_zero inf_le_left inf_le_right]
      exact isRelCoboundary_zero
    obtain ⟨b, -, hdb⟩ := (cohomologyClass_eq_zero_iff F
      (cocyclesRes F (inf_le_inf_right ⊤ hW) ⟨c, hc.1⟩)).1 hbc
    change diff F (k - 1) k _ b = res F (inf_le_inf_right ⊤ hW) c at hdb
    have hzb : ∀ j, diff F (k - 1) j _ (res F (inf_le_left : W ⊓ ⊤ ⊓ Ω ≤ W ⊓ ⊤) b) = 0 := by
      intro j
      by_cases hj : k - 1 + 1 = j
      · obtain rfl : k = j := by omega
        rw [← res_diff, hdb, res_res]
        exact hc.2.res_eq_zero _ inf_le_right
      · exact diff_of_ne hj _
    obtain ⟨W₂, hW₂, hxW₂, a, ha⟩ := (h (k - 1) W hxW).2 (cohomologyClass F ⟨_, hzb⟩)
    obtain ⟨z, rfl⟩ := cohomologyClass_surjective F a
    obtain ⟨e, -, he⟩ := (cohomologyClass_eq_iff F (cocyclesRes F inf_le_left z)
      (cocyclesRes F (inf_le_inf_right Ω (inf_le_inf_right ⊤ hW₂)) ⟨_, hzb⟩)).1 ha
    have := hfl (k - 1 - 1)
    obtain ⟨e', he'⟩ := res_surjective (F := F)
      (inf_le_left : W₂ ⊓ ⊤ ⊓ Ω ≤ W₂ ⊓ ⊤) e
    refine ⟨W₂, hW₂.trans hW, hxW₂,
      res F (inf_le_inf_right ⊤ hW₂) b - z.1 + diff F (k - 1 - 1) (k - 1) _ e', ?_, ?_⟩
    · rw [IsRel, map_add, map_sub, res_diff, he', he]
      show _ - res F inf_le_left z.1 + (res F inf_le_left z.1 -
        res F (inf_le_inf_right Ω (inf_le_inf_right ⊤ hW₂)) (res F inf_le_left b)) = 0
      simp only [res_res]
      abel
    · rw [map_add, map_sub, diff_diff, add_zero, z.2, sub_zero, ← res_diff, hdb, res_res]
  · intro h k V hxV
    refine ⟨fun a ha => ?_, fun a => ?_⟩
    · obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
      obtain ⟨e, -, he⟩ := (cohomologyClass_eq_zero_iff F (cocyclesRes F inf_le_left c)).1 ha
      have := hfl (k - 1)
      obtain ⟨e', he'⟩ := res_surjective (F := F) (inf_le_left : V ⊓ ⊤ ⊓ Ω ≤ V ⊓ ⊤) e
      have hrel : IsRelCocycle Ω (c.1 - diff F (k - 1) k _ e') := by
        refine ⟨fun j => by rw [map_sub, c.2, diff_diff, sub_zero], ?_⟩
        rw [IsRel, map_sub, res_diff, he', he]
        exact sub_self _
      obtain ⟨W, hW, hxW, b, -, hdb⟩ := h k V hxV _ hrel
      refine ⟨W, hW, hxW, (cohomologyClass_eq_zero_iff F
        (cocyclesRes F (inf_le_inf_right ⊤ hW) c)).2
        ⟨b + res F (inf_le_inf_right ⊤ hW) e', isRel_bot _, ?_⟩⟩
      rw [map_add, hdb, ← res_diff, ← map_add, sub_add_cancel]
      rfl
    · obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
      have := hfl k
      obtain ⟨c', hc'⟩ := res_surjective (F := F) (inf_le_left : V ⊓ ⊤ ⊓ Ω ≤ V ⊓ ⊤) c.1
      have hrel : IsRelCocycle Ω (diff F k (k + 1) _ c') :=
        ⟨fun j => diff_diff c', by rw [IsRel, res_diff, hc', c.2]⟩
      obtain ⟨W, hW, hxW, hcob⟩ := h (k + 1) V hxV _ hrel
      obtain ⟨f, hf, hdf⟩ := hcob.exists_diff rfl
      have hzc : (res F (inf_le_inf_right ⊤ hW) c' - f : sec F k (W ⊓ ⊤)) ∈
          cocycles F k (W ⊓ ⊤) := fun j => by
        by_cases hj : k + 1 = j
        · subst hj
          rw [map_sub, hdf, ← res_diff, sub_self]
        · exact diff_of_ne hj _
      refine ⟨W, hW, hxW, cohomologyClass F ⟨_, hzc⟩,
        congrArg (cohomologyClass F) (Subtype.ext ?_)⟩
      show res F inf_le_left (res F (inf_le_inf_right ⊤ hW) c' - f) = res F _ c.1
      rw [map_sub, hf.res_eq_zero inf_le_left inf_le_right, sub_zero, ← hc']
      simp only [res_res]

/-- The system of sections is continuous along increasing sequences. -/
theorem isContinuous_sectionsSystem : (sectionsSystem F hfl hb).IsContinuous where
  exists_class i V hV a ha := by
    choose c hc using fun n => cohomologyClass_surjective F (a n)
    obtain ⟨t, ht, htc⟩ := exists_cocycle_of_iSup hfl hV (le_iSup V) le_rfl (fun n => (c n).1)
      (fun n => ⟨(c n).2, isRel_bot _⟩) fun n =>
        (cohomologyClass_eq_iff F (cocyclesRes F (hV n.le_succ) (c (n + 1))) (c n)).1
          ((congrArg (cohomologyRes F (hV n.le_succ)) (hc (n + 1))).trans
            ((ha n).trans (hc n).symm))
    refine ⟨cohomologyClass F ⟨t, ht.1⟩, fun n => ?_⟩
    exact ((cohomologyClass_eq_iff F (cocyclesRes F (le_iSup V n) ⟨t, ht.1⟩) (c n)).2
      (htc n)).trans (hc n)
  eq_zero i V hV hs a ha := by
    obtain ⟨c, rfl⟩ := cohomologyClass_surjective F a
    exact (cohomologyClass_eq_zero_iff F c).2 (isRelCoboundary_bot_of_iSup hfl hV (le_iSup V)
      le_rfl (fun n => (resSurjective_iff _).2 (hs n))
      fun n => (cohomologyClass_eq_zero_iff F (cocyclesRes F (le_iSup V n) c)).1 (ha n))

/-- The system of sections satisfies the deformation lemma. -/
theorem isDeformationInvariant_sectionsSystem [T2Space X] :
    (sectionsSystem F hfl hb).IsDeformationInvariant := by
  intro U hU hleft hcpt hZ s t h i
  obtain ⟨h₁, h₂⟩ := resInjective_and_resSurjective_of_deformation hfl hb hU hleft
    (S := Set.univ) (fun x hx => (hx (Set.mem_univ x)).elim)
    (fun s t hst => by rw [Set.inter_univ]; exact hcpt s t hst)
    (fun s t hst x _ hx hxt => (restrictionAcyclicAt_iff hfl hb _ x).1 (hZ s t hst x hx hxt))
    i s t h
  exact ⟨(resInjective_iff _).1 h₁, (resSurjective_iff _).1 h₂⟩

end TopCat.SheafComplex

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {X : TopCat.{u}}
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  {I : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ} [I.IsKInjective]
  [∀ i, Injective (I.X i)] {n₀ : ℤ} (hb : ∀ i < n₀, IsZero (I.X i))

/-- For a bounded below complex of injectives the supported stalk vanishes exactly when restriction
to the open set is acyclic at the point. -/
theorem supportStalkVanishes_iff_restrictionAcyclicAt (Ω : Opens X) (x : X) :
    SupportStalkVanishes Ω x (DerivedCategory.Q.obj I) ↔
      (TopCat.SheafComplex.sectionsSystem I (fun i => isFlasque_of_injective (I.X i))
        hb).RestrictionAcyclicAt Ω x :=
  (supportStalkVanishes_iff_relAcyclicAt Ω x).trans
    (TopCat.SheafComplex.restrictionAcyclicAt_iff _ hb Ω x).symm

end MicrolocalSheaf
