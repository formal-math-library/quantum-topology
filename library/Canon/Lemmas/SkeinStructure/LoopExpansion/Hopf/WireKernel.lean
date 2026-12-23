import Canon.Lemmas.Jacobi.Wheeling.LegsOnlyKernel
import Canon.Lemmas.Jacobi.Wheeling.ModuleAssembly
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct

/-!
# The kernel of the Wheeling theorem as a symmetrisation

Symmetrising, at the colour `z`, parallel struts from `z` to a plain colour `x` gives the same
struts from a strand at `z`: the other ends carry no order. So the kernel `Ω(x) · exp X` is the
symmetrisation at `z` of the same series with a colour at `z`.

## Main results

* `SkeinStructure.LoopExpansion.symmetrizationAt_struts`: the struts.
* `SkeinStructure.LoopExpansion.symmetrizationAt_colourHom_mul_struts`: the terms of the kernel.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace
open Jacobi.TangleDiagram (struts)

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ κm : S → SiteKind}
  {z x : S}

omit [CharZero k] in
/-- Parallel struts with their ends at one site in another order. -/
theorem of_setLegs_struts (hzx : z ≠ x) (hx : κm x = SiteKind.asterisk) (n : ℕ)
    {q : List (struts z x hzx n).L} (hq : q.Perm ((struts z x hzx n).legs z)) :
    of k κm ((struts z x hzx n).setLegs z q) = of k κm (struts z x hzx n) := by
  rw [TangleDiagram.struts_legs_left] at hq
  obtain ⟨r, hr, rfl⟩ : ∃ r : List (Fin n), r.Perm (List.finRange n) ∧
      r.map Sum.inl = q := by
    refine ⟨q.filterMap Sum.getLeft?, ?_, ?_⟩
    · refine (hq.filterMap _).trans (List.Perm.of_eq ?_)
      erw [List.filterMap_map]
      exact List.filterMap_some
    · refine (List.map_filterMap ..).trans ((List.filterMap_congr fun a ha => ?_).trans
        List.filterMap_some)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 (hq.subset ha)
      rfl
  have hlen : r.length = n := by rw [hr.length_eq, List.length_finRange]
  have hnd : r.Nodup := hr.nodup_iff.2 (List.nodup_finRange n)
  have hbij : Function.Bijective fun i : Fin n => r.get (i.cast hlen.symm) := by
    refine Finite.injective_iff_bijective.1 fun a b h => ?_
    exact Fin.cast_injective _ (hnd.injective_get h)
  set σ := Equiv.ofBijective _ hbij
  have hσ : (List.finRange n).map σ = r := by
    refine List.ext_get (by simp [hlen]) fun i h1 h2 => ?_
    simp [σ]
  refine of_iso (TangleDiagram.Iso.of_pair (D := struts z x hzx n)
    (E := (struts z x hzx n).setLegs z (r.map Sum.inl)) (Equiv.refl _)
    (show (struts z x hzx n).L ≃ (struts z x hzx n).L from Equiv.sumCongr σ σ)
    (fun w => ?_) fun u => ?_)
  · rcases w with ⟨v, -⟩ | (l | l)
    · exact v.elim
    all_goals rfl
  · by_cases h1 : u = z
    · subst h1
      refine SiteKind.SameLegs.of_eq _ ?_
      rw [TangleDiagram.setLegs_legs_self _ (by
        rw [TangleDiagram.struts_legs_left]; exact hr.map _), TangleDiagram.struts_legs_left]
      conv_lhs => rw [← hσ]
      exact (List.map_map ..).trans (Eq.symm ((List.map_map ..).trans rfl))
    · rw [TangleDiagram.setLegs_legs_of_ne _ _ h1]
      by_cases h2 : u = x
      · subst h2
        rw [hx, TangleDiagram.struts_legs_right]
        change List.Perm _ _
        refine ((List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map Sum.inr_injective)
          ((List.nodup_finRange n).map (Sum.inr_injective.comp σ.injective))).2 fun a => ?_).trans
          (List.Perm.of_eq (Eq.symm ((List.map_map ..).trans rfl)))
        constructor
        · intro ha
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
          exact List.mem_map.2 ⟨σ.symm i, List.mem_finRange _,
            congrArg Sum.inr (σ.apply_symm_apply i)⟩
        · intro ha
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
          exact List.mem_map.2 ⟨σ i, List.mem_finRange _, rfl⟩
      · rw [TangleDiagram.struts_legs_of_ne z x hzx n h1 h2]
        exact SiteKind.SameLegs.of_eq _ rfl

/-- Symmetrising parallel struts at one of their sites leaves them as they are. -/
theorem symmetrizationAt_struts (hzx : z ≠ x) (hz : κ z = SiteKind.asterisk)
    (hm : κm z = SiteKind.interval) (hκm : ∀ t, t ≠ z → κm t = κ t)
    (hx : κ x = SiteKind.asterisk) (n : ℕ) :
    symmetrizationAt k z κ κm (Or.inl ⟨hz, hm⟩) hκm (of k κ (struts z x hzx n)) =
      of k κm (struts z x hzx n) := by
  refine (lift_of _ _ _ _ _ _ _).trans ?_
  rw [List.map_congr_left (g := fun _ => of k κm (struts z x hzx n)) fun q hq =>
      of_setLegs_struts hzx ((hκm x hzx.symm).trans hx) n (List.mem_permutations.1 hq),
    List.map_const', List.sum_replicate, List.length_permutations, TangleDiagram.struts_legs_left,
    TangleDiagram.numLegs, TangleDiagram.struts_legs_left]
  erw [List.length_map, List.length_finRange]
  rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

variable [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  [Fact (∀ s, κm s = SiteKind.interval ∨ κm s = SiteKind.asterisk)]

/-- Symmetrising at `z` an open diagram placed at another colour leaves it as it is. -/
theorem symmetrizationAt_colourHom (hzx : z ≠ x) (hz : κ z = SiteKind.asterisk)
    (hm : κm z = SiteKind.interval) (hκm : ∀ t, t ≠ z → κm t = κ t)
    (hx : κ x = SiteKind.asterisk) (c : OpenSpace k) :
    symmetrizationAt k z κ κm (Or.inl ⟨hz, hm⟩) hκm (colourHom k κ x hx c) =
      colourHom k κm x ((hκm x hzx.symm).trans hx) c := by
  induction c using induction_on with
  | h0 => simp only [map_zero]
  | hof C =>
    rw [colourHom_apply, stack_one_def, union_of_of, colourHom_apply, stack_one_def, union_of_of]
    have hl : (TangleDiagram.unionAt x C (TangleDiagram.empty S)).legs z = [] := by
      change (if z = x then (C.legs ()).map (Sum.inl : C.L → C.L ⊕ Empty) else []) ++
        (([] : List Empty).map (Sum.inr : Empty → C.L ⊕ Empty)) = []
      rw [if_neg hzx]
      rfl
    refine (lift_of _ _ _ _ _ _ _).trans ?_
    rw [TangleDiagram.numLegs, hl, List.permutations_nil]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.length_nil,
      Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    rw [← hl, TangleDiagram.setLegs_self]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- **The terms of the kernel**: symmetrising at `z` an open diagram at `x` times struts from `z`
to `x` gives the same product with a strand at `z`. -/
theorem symmetrizationAt_colourHom_mul_struts (hzx : z ≠ x) (hz : κ z = SiteKind.asterisk)
    (hm : κm z = SiteKind.interval) (hκm : ∀ t, t ≠ z → κm t = κ t)
    (hx : κ x = SiteKind.asterisk) (c : OpenSpace k) (n : ℕ) :
    symmetrizationAt k z κ κm (Or.inl ⟨hz, hm⟩) hκm
        (colourHom k κ x hx c * of k κ (struts z x hzx n)) =
      colourHom k κm x ((hκm x hzx.symm).trans hx) c * of k κm (struts z x hzx n) := by
  rw [mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κ hx c),
    symmetrizationAt_mul_of_legFree_eq hz hm hκm (U := {x}) (fun h : z = x => hzx h)
      (of_struts_mem_legsOnly hzx n) (colourHom_mem_legsOnly hx c),
    symmetrizationAt_struts hzx hz hm hκm hx, symmetrizationAt_colourHom hzx hz hm hκm hx]
  exact (mul_comm_of_mem_freeLegged (colourHom_mem_freeLegged k κm _ c) _).symm

end SkeinStructure.LoopExpansion
