import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Junction
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.BandKernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.LiftProduct

/-!
# The kernel of a ring round a band as an exponential

The terms of the lifted kernel of a ring round a band are those of the wheels at the colour times
the exponential of the struts from the colour to the strands of the band.

## Main statements

* `SkeinStructure.LoopExpansion.bandLift_struts`: a strut lifts to the sum of the struts to the
  strands of the band.
* `SkeinStructure.LoopExpansion.component_bandKernel`: the terms of the lifted kernel.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram GradedCompletion Beads

variable {k : Type*} [Field k] [CharZero k] {T : Type} [DecidableEq T] [Fintype T]
  (b : T → Option (Fin 1))

omit [CharZero k] in
/-- **A strut lifts to the struts to the strands of the band.** -/
theorem bandLift_struts :
    bandLift k b (of k (besideColour (Fin 1))
        (struts (some 0) none (Option.some_ne_none 0) 1)) =
      colourWinding k (fun _ : T => SiteKind.interval)
        fun t => if b t = some 0 then 1 else 0 := by
  classical
  set D := struts (some (0 : Fin 1)) none (Option.some_ne_none 0) 1
  simp only [colourWinding, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
  rw [bandLift, liftSites_of, liftSum, sum_dite_eq_sum_subtype,
    Finset.sum_subtype (p := fun t => b t = some 0) (Finset.univ.filter fun t => b t = some 0)
      (fun t => by simp)]
  have hL : D.legs (some 0) = [Sum.inl 0] := struts_legs_left _ _ (Option.some_ne_none 0) 1
  have hR : D.legs none = [Sum.inr 0] := struts_legs_right _ _ (Option.some_ne_none 0) 1
  have hl : ∀ g : D.L → Option T, IsSiteLift (bandSites b) D g →
      ∃ t, b t = some 0 ∧ g (Sum.inl 0) = some t ∧ g (Sum.inr 0) = none := fun g hg => by
    have h0 := hg (some 0) (Sum.inl 0)
      (by rw [hL]; exact List.mem_singleton_self _)
    have h1 := hg none (Sum.inr 0)
      (by rw [hR]; exact List.mem_singleton_self _)
    rcases e : g (Sum.inl 0) with _ | t
    · simp [e, bandSites] at h0
    · refine ⟨t, ?_, rfl, eq_none_of_bandSites b _ h1⟩
      rw [e] at h0
      obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.mp h0
      rw [hi, Subsingleton.elim i 0]
  choose u hu hu₁ hu₂ using hl
  have hin : ∀ t, b t = some 0 →
      IsSiteLift (bandSites b) D (Sum.elim (fun _ => some t) fun _ => none) := by
    intro t ht s l hl
    rcases l with l | l
    · obtain rfl : s = some 0 := by
        by_contra hne
        refine D.legs_disjoint s (some 0) hne hl ?_
        rw [hL, Subsingleton.elim l 0]
        exact List.mem_singleton_self _
      simp [bandSites, ht]
    · obtain rfl : s = none := by
        by_contra hne
        refine D.legs_disjoint s none hne hl ?_
        rw [hR, Subsingleton.elim l 0]
        exact List.mem_singleton_self _
      rfl
  let e : {g : D.L → Option T // IsSiteLift (bandSites b) D g} ≃ {t // b t = some 0} :=
    { toFun := fun g => ⟨u g.1 g.2, hu g.1 g.2⟩
      invFun := fun t => ⟨Sum.elim (fun _ => some t.1) fun _ => none, hin t.1 t.2⟩
      left_inv := fun g => Subtype.ext (funext fun l => by
        rcases l with l | l <;> rw [Subsingleton.elim l 0]
        exacts [(hu₁ g.1 g.2).symm, (hu₂ g.1 g.2).symm])
      right_inv := fun t => Subtype.ext (Option.some.inj (hu₁ _ (hin t.1 t.2)).symm) }
  refine Fintype.sum_equiv e _ _ fun g => ?_
  refine congrArg (of k _) (mk_legs_congr _ (funext fun s => ?_) ..)
  change ((bandSites b s).elim [] D.legs).filter (fun l => decide (g.1 l = s)) =
    (struts (some (u g.1 g.2)) none (Option.some_ne_none _) 1).legs s
  rcases s with _ | t
  · rw [struts_legs_right]
    change (D.legs none).filter _ = _
    rw [hR]
    exact List.filter_eq_self.mpr fun l hl => by simp [List.mem_singleton.mp hl, hu₂ g.1 g.2]
  · by_cases ht : t = u g.1 g.2
    · subst ht
      rw [struts_legs_left]
      simp only [bandSites, hu g.1 g.2, Option.map_some, Option.elim_some, hL]
      exact List.filter_eq_self.mpr fun l hl => by simp [List.mem_singleton.mp hl, hu₁ g.1 g.2]
    · rw [struts_legs_of_ne _ _ _ _ (fun h => ht (Option.some.inj h)) (Option.some_ne_none t)]
      refine List.filter_eq_nil_iff.mpr fun l hl hl' => ?_
      rcases l with l | l <;> rw [Subsingleton.elim l 0] at hl'
      · simp [hu₁ g.1 g.2, Ne.symm ht] at hl'
      · simp [hu₂ g.1 g.2] at hl'

/-- **The terms of the lifted kernel.** -/
theorem component_bandKernel (d : ℕ) :
    component (degreePart k (besideColour T)) d (bandKernel k b) =
      ∑ p ∈ Finset.antidiagonal d,
        union k (besideColour T) none (Or.inl (besideColour_none T))
          (component _ p.1 (wheelsElement k))
          ((p.2.factorial : k)⁻¹ • colourWinding k (fun _ : T => SiteKind.interval)
            (fun t => if b t = some 0 then 1 else 0) ^ p.2) := by
  rw [bandKernel, component_mapL, component_kernel, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← union_eq_colourHom_mul k (besideColour (Fin 1)) none (besideColour_none (Fin 1)), bandLift,
    liftSites_union _ _ (f := bandSites b) (x := none) (x' := none) rfl (eq_none_of_bandSites b)
      (Or.inl (besideColour_none (Fin 1))) (Or.inl (besideColour_none T)), map_smul]
  refine congrArg _ (congrArg _ ?_)
  induction p.2 with
  | zero =>
    rw [pow_zero, of_struts_zero, liftSites_one]
  | succ n ih => rw [← of_struts_mul, liftSites_mul, ih, pow_succ, ← bandLift, bandLift_struts]

end SkeinStructure.LoopExpansion

end
