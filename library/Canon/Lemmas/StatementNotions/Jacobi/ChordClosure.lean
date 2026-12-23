/-
Closing two-legged diagrams, and gluing them into two struts.
-/
import Canon.Jacobi.ChordSubstitution
import Canon.Lemmas.Jacobi.ChordSubstitution.MapChord
import Canon.Lemmas.Jacobi.EdgeActionTheta
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.Jacobi.WheelGraph

/-!
# A two-legged diagram glued into two struts

A diagram with two legs glued into two struts from a free site to a colour is twice that diagram.

## Main result

* `StatementNotions.UnivalentRecipe.gluingPairing_struts_atChord`: the gluing into two struts.
-/

noncomputable section

namespace StatementNotions.UnivalentRecipe

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable (k : Type*) [Field k] [CharZero k]

/-- Closing an open diagram at its legs. -/
abbrev closeLegs : OpenSpace k →ₗ[k] ClosedSpace k :=
  symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)

/-- The colours of two struts from a free site to one colour. -/
abbrev twoKinds : Unit ⊕ Colour 1 → SiteKind :=
  fun _ => SiteKind.asterisk

/-- A diagram with two legs glued into two struts is twice that diagram. -/
theorem gluingPairing_struts_atChord (E : TangleDiagram Unit) (hE : Fintype.card E.L = 2) :
    gluingPairing k twoKinds (fun _ => Or.inl rfl)
        (of k twoKinds (struts (Sum.inl () : Unit ⊕ Colour 1) (Sum.inr 0) Sum.inl_ne_inr 2))
        (atChord k (0 : Colour 1) (of k _ E)) =
      (2 : k) • of k (fun _ : Unit => SiteKind.asterisk) E := by
  classical
  have hat : atChord k (0 : Colour 1) (of k _ E) = of k (colourKinds 1) (E.colourLegs 0) :=
    lift_of _ _ _ _ _ _ E
  set z : Unit ⊕ Colour 1 := Sum.inl ()
  set y : Unit ⊕ Colour 1 := Sum.inr 0
  rw [hat]
  refine (gluingPairing_of_of k (twoKinds) (fun _ => Or.inl rfl) _ _).trans ?_
  have hiso :
      Iso (fun _ : Unit => SiteKind.asterisk) E (E.colourLegs (0 : Colour 1)).forgetColours :=
    ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, fun u =>
      (List.perm_ext_iff_of_nodup ((E.colourLegs (0 : Colour 1)).forgetColours.legs_nodup u)
        ((E.legs_nodup u).map (Equiv.refl _).injective)).mpr fun l =>
          ⟨fun _ => List.mem_map.mpr ⟨l, E.mem_legs_unit l, rfl⟩,
            fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)⟩⟩
  have hjoin : ∀ C, (E.colourLegs (0 : Colour 1)).joinSum k (twoKinds) C =
      E.diffOp k (twoKinds) y C := fun C => by
    rw [← diffOp_iso_left k (twoKinds) y hiso C, ← glueSum_const, joinSum_eq_glueSum]
    congr 1
    funext l
    exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hfree : ∀ x : TangleSpace k (twoKinds),
      skeletonPart k (twoKinds) (fun _ => Or.inl rfl)
          (legFree (twoKinds) y (Or.inl rfl) x) =
        skeletonPart k (twoKinds) (fun _ => Or.inl rfl) x := fun x => by
    refine LinearMap.congr_fun (f := (skeletonPart k (twoKinds) fun _ => Or.inl rfl).comp
      (legFree (twoKinds) y (Or.inl rfl))) (hom_ext fun C => ?_) x
    rw [LinearMap.comp_apply, legFree_of]
    split_ifs with h
    · rfl
    · rw [map_zero, skeletonPart_of, dif_neg fun h' => h (h' 0)]
  rw [hjoin, ← hfree, legFree_diffOp_struts, if_pos hE.symm, map_list_sum, List.map_map]
  have hterm : ∀ l ∈ (E.legs ()).permutations,
      skeletonPart k (twoKinds) (fun _ => Or.inl rfl)
        (of k (twoKinds) ((E.setLegs () l).placeAt z)) =
      of k (fun _ : Unit => SiteKind.asterisk) E := fun l hl => by
    have hp : l.Perm (E.legs ()) := List.mem_permutations.mp hl
    have h0 : ∀ i, ((E.setLegs () l).placeAt z).numLegs (Sum.inr i) = 0 := fun i => by
      rw [numLegs, placeAt_legs_of_ne _ _ Sum.inr_ne_inl]
      rfl
    rw [skeletonPart_of, dif_pos h0]
    refine of_iso ⟨Equiv.refl _, Equiv.refl _, Diagram.eq_map_sumCongr_refl _, fun u => ?_⟩
    change List.Perm _ _
    cases u
    refine (List.Perm.of_eq ?_).trans (hp.trans (List.Perm.of_eq (List.map_id _).symm))
    exact (placeAt_legs_self z (E.setLegs () l)).trans (setLegs_legs_self E hp)
  refine (congrArg List.sum (List.map_congr_left hterm)).trans ?_
  rw [List.map_const', List.sum_replicate, List.length_permutations,
    show (E.legs ()).length = 2 from E.numLegs_unit.trans hE, Nat.factorial_two,
    ← Nat.cast_smul_eq_nsmul k, Nat.cast_ofNat]

end StatementNotions.UnivalentRecipe

end
