/-
The coefficients of struts under symmetrization.
-/
import Canon.Lemmas.Jacobi.RemoveChord
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Rings

/-!
# Symmetrization keeps the coefficients of struts

The functionals of the numbers of legs, read on the diagrams without vertices, are not changed by
symmetrization or by renaming sites.  So a series of diagrams on the colours of a presentation
whose closed symmetrization has no strut has no strut.

## Main results

* `SkeinStructure.LoopExpansion.chordCount_closedSymmetrization`: all sites of a presentation.
* `SkeinStructure.LoopExpansion.chordCount_eq_zero_of_closedSymmetrization`: no strut.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [Fintype S] [DecidableEq S]
  {κ κ' : S → SiteKind}

omit [Fintype S] in
/-- Symmetrization keeps the functionals of the numbers of legs. -/
theorem legCount_symmetrizationAt {s : S}
    (hs : (κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval) ∨
      ((κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) ∧ κ' s = SiteKind.circle))
    (hκ : ∀ t, t ≠ s → κ' t = κ t) (g : (S → ℕ) → k) (x : TangleSpace k κ) :
    legCount k κ' g (symmetrizationAt k s κ κ' hs hκ x) = legCount k κ g x := by
  refine LinearMap.congr_fun (TangleSpace.hom_ext (f := (legCount k κ' g).comp
    (symmetrizationAt k s κ κ' hs hκ)) fun D => ?_) x
  rw [LinearMap.comp_apply]
  refine (congrArg _ (lift_of _ _ _ _ _ _ D)).trans ?_
  rw [map_smul, map_list_sum, List.map_map]
  have hval : ∀ l ∈ (D.legs s).permutations,
      (legCount k κ' g ∘ fun l => of k κ' (D.setLegs s l)) l = legCount k κ g (of k κ D) := by
    intro l hl
    rw [Function.comp_apply, legCount_of, legCount_of]
    refine if_congr Iff.rfl (congrArg g (funext fun t => ?_)) rfl
    show (Function.update D.legs s (D.reorder s l) t).length = (D.legs t).length
    by_cases ht : t = s
    · subst ht
      rw [Function.update_self]
      exact (D.reorder_perm t l).length_eq
    · rw [Function.update_of_ne ht]
  rw [List.map_congr_left hval, List.map_const', List.sum_replicate, List.length_permutations,
    show (D.legs s).length = D.numLegs s from rfl, smul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

omit [Fintype S] in
/-- Symmetrization at a list of sites keeps the functionals of the numbers of legs. -/
theorem legCount_symmetrizeOn :
    ∀ (l : List S) (κ κ' : S → SiteKind) (h : IsPlainOn l κ κ') (g : (S → ℕ) → k)
      (x : TangleSpace k κ),
      legCount k κ' g (symmetrizeOn k l κ κ' h x) = legCount k κ g x
  | [], κ, κ', h, g, x => by
    obtain rfl := h.nil_eq
    rfl
  | a :: l, κ, κ', h, g, x => by
    rw [symmetrizeOn, LinearMap.comp_apply, legCount_symmetrizeOn l _ κ' h.tail,
      legCount_symmetrizationAt]

variable {m : ℕ}

/-- **The closed symmetrization keeps the coefficient of a strut.** -/
theorem chordCount_closedSymmetrization (a b : Fin (m + 1))
    (x : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :
    chordCount k (allCircles (Fin (m + 1))) a b (closedSymmetrization k m x) =
      chordCount k (ringKinds m SiteKind.asterisk SiteKind.asterisk) (finSuccEquiv m a)
        (finSuccEquiv m b) x := by
  rw [chordCount, chordCount, closedSymmetrization, LinearMap.comp_apply, legCount_symmetrizeOn]
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    rw [joinColours_of, legCount_of, legCount_of]
    refine if_congr Iff.rfl (if_congr ⟨fun h => funext fun t => ?_, fun h => funext fun s => ?_⟩
      rfl rfl) rfl
    · obtain ⟨s, rfl⟩ := (finSuccEquiv m).surjective t
      have h2 := congrFun h s
      rw [numLegs, join_legs_singleton (c := fun u => [finSuccEquiv m u]) (s₀ := s) D _ rfl] at h2
      refine h2.trans ?_
      simp [chordFeet]
    · have h2 := congrFun h (finSuccEquiv m s)
      rw [numLegs] at h2 ⊢
      rw [join_legs_singleton (c := fun u => [finSuccEquiv m u]) (s₀ := s) D _ rfl]
      refine h2.trans ?_
      simp [chordFeet]
  | hadd p q hp hq => simp only [map_add, hp, hq]
  | hsmul r p hp => simp only [map_smul, hp]

/-- **No strut.**  If the closed symmetrization of an element has no strut between two circles,
the element has no strut between the two rings, in particular if the closed symmetrization
vanishes. -/
theorem chordCount_eq_zero_of_closedSymmetrization
    {x : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)}
    (hx : closedSymmetrization k m x = 0) (a b : Option (Fin m)) :
    chordCount k (ringKinds m SiteKind.asterisk SiteKind.asterisk) a b x = 0 := by
  obtain ⟨a, rfl⟩ := (finSuccEquiv m).surjective a
  obtain ⟨b, rfl⟩ := (finSuccEquiv m).surjective b
  rw [← chordCount_closedSymmetrization, hx, map_zero]

end SkeinStructure.LoopExpansion

end
