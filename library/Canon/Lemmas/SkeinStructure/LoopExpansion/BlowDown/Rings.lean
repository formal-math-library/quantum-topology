import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.SkeinStructure.LoopExpansion.Pairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.RingStep

/-!
# The pairing at all rings

A link has the knot as component `0` and the rings as the components `i.succ`. Pairing at every
ring leaves a diagram on one circle. On a closed symmetrization it is the pairing over the rings
of the symmetrized colours, symmetrized.

## Main definitions

* `SkeinStructure.LoopExpansion.ringsPairing k m n`: the pairing with `n i` struts at every ring.
* `SkeinStructure.LoopExpansion.closedSymmetrization k m`: all sites of a presentation closed to
  circles.

## Main statements

* `SkeinStructure.LoopExpansion.ringsPairing_closedSymmetrization`: the comparison.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {k : Type*} [Field k] [CharZero k]

section restrict

variable {S U : Type} [DecidableEq S] {e : U → S} (he : Function.Injective e)
  {κT κT' : U → SiteKind} {a : S} {κ κ' : S → SiteKind}

/-- Symmetrizing a site that is then forgotten changes nothing. -/
theorem restrictSites_symmetrizationAt_of_notMem (hκT : ∀ t, κ (e t) = κT t)
    (hκT' : ∀ t, κ' (e t) = κT t) (hs : PlacesAt a κ κ') (hκ : ∀ u, u ≠ a → κ' u = κ u)
    (ha : ∀ t, e t ≠ a) (f : TangleSpace k κ) :
    TangleSpace.restrictSites k κT κ' he hκT' (symmetrizationAt k a κ κ' hs hκ f) =
      TangleSpace.restrictSites k κT κ he hκT f := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [symmetrizationAt_of_eq, map_smul, map_list_sum, List.map_map]
    by_cases h : D.legs a = []
    · have hD : D.setLegs a [] = D :=
        (congrArg (D.setLegs a) h.symm).trans (setLegs_self D a)
      have hn : D.numLegs a = 0 := congrArg List.length h
      rw [hn, h, List.permutations_nil, List.map_singleton, List.sum_singleton,
        Function.comp_apply, hD, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        restrictSites_of, restrictSites_of]
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h
      rw [restrictSites_of, dif_neg (not_forall_exists_mem_legs_of_mem D ha hl),
        List.sum_eq_zero (fun y hy => ?_), smul_zero]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      rw [Function.comp_apply, restrictSites_of, dif_neg]
      refine not_forall_exists_mem_legs_of_mem _ ha (l := l) ?_
      rw [setLegs_legs_self D (List.mem_permutations.mp hq)]
      exact (List.mem_permutations.mp hq).mem_iff.mpr hl
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- Symmetrizing at a site that stays commutes with forgetting the others. -/
theorem restrictSites_symmetrizationAt [DecidableEq U] {u : U} (hκT : ∀ t, κ (e t) = κT t)
    (hκT' : ∀ t, κ' (e t) = κT' t) (hs : PlacesAt (e u) κ κ')
    (hκ : ∀ v, v ≠ e u → κ' v = κ v) (hu : PlacesAt u κT κT')
    (hκu : ∀ v, v ≠ u → κT' v = κT v) (f : TangleSpace k κ) :
    TangleSpace.restrictSites k κT' κ' he hκT' (symmetrizationAt k (e u) κ κ' hs hκ f) =
      symmetrizationAt k u κT κT' hu hκu (TangleSpace.restrictSites k κT κ he hκT f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [symmetrizationAt_of_eq, map_smul, map_list_sum, List.map_map]
    have hmem : ∀ q ∈ (D.legs (e u)).permutations, ∀ (l : D.L) (v : S),
        l ∈ (D.setLegs (e u) q).legs v ↔ l ∈ D.legs v := by
      intro q hq l v
      by_cases hv : v = e u
      · rw [hv, setLegs_legs_self D (List.mem_permutations.mp hq)]
        exact (List.mem_permutations.mp hq).mem_iff
      · rw [setLegs_legs_of_ne D q hv]
        rfl
    by_cases hD : ∀ l, ∃ t, l ∈ D.legs (e t)
    · rw [restrictSites_of, dif_pos hD, symmetrizationAt_of_eq]
      refine congrArg _ (congrArg List.sum (List.map_congr_left fun q hq => ?_))
      refine (restrictSites_of k κT' κ' he hκT' _).trans ((dif_pos (fun l =>
        (hD l).imp fun t ht => (hmem q hq l (e t)).mpr ht)).trans ?_)
      refine congrArg (of k κT') (mk_legs_congr _ (funext fun t => ?_) ..)
      have hq' := List.mem_permutations.mp hq
      by_cases ht : t = u
      · subst ht
        exact (setLegs_legs_self D hq').trans
          (setLegs_legs_self (D.restrictSites he hD) hq').symm
      · exact (setLegs_legs_of_ne D q (he.ne ht)).trans
          (setLegs_legs_of_ne (D.restrictSites he hD) q ht).symm
    · rw [restrictSites_of, dif_neg hD, map_zero, List.sum_eq_zero (fun y hy => ?_), smul_zero]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      rw [Function.comp_apply, restrictSites_of, dif_neg]
      exact fun h => hD fun l => (h l).imp fun t ht => (hmem q hq l (e t)).mp ht
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- Symmetrizing sites that are then forgotten changes nothing. -/
theorem restrictSites_symmetrizeOn :
    ∀ (l : List S) (κ κ' : S → SiteKind) (h : IsPlainOn l κ κ') (_ : ∀ a ∈ l, ∀ t, e t ≠ a)
      (hκT : ∀ t, κ (e t) = κT t) (hκT' : ∀ t, κ' (e t) = κT t) (f : TangleSpace k κ),
      TangleSpace.restrictSites k κT κ' he hκT' (symmetrizeOn k l κ κ' h f) =
        TangleSpace.restrictSites k κT κ he hκT f
  | [], κ, κ', h, _, _, _, f => by
    obtain rfl := h.nil_eq
    rfl
  | a :: l, κ, κ', h, hl, hκT, hκT', f => by
    rw [symmetrizeOn, LinearMap.comp_apply,
      restrictSites_symmetrizeOn l _ κ' h.tail (fun b hb => hl b (List.mem_cons_of_mem a hb))
        (fun t => (Function.update_of_ne (hl a List.mem_cons_self t) _ _).trans (hκT t)) hκT',
      restrictSites_symmetrizationAt_of_notMem he hκT _ _ _ (hl a List.mem_cons_self)]

end restrict

variable (k) (m : ℕ)

/-- The sites of a presentation, numbered with the knot first. -/
theorem isColouredJoining_finSuccEquiv :
    IsColouredJoining (ringKinds m SiteKind.asterisk SiteKind.asterisk)
      (fun _ : Fin (m + 1) => SiteKind.asterisk) fun s => [finSuccEquiv m s] := by
  refine ⟨⟨fun s => List.nodup_singleton _, fun s s' h => ?_, fun t => ?_⟩, fun s => Or.inl ?_⟩
  · exact List.singleton_disjoint.mpr fun e =>
      h ((finSuccEquiv m).injective (List.mem_singleton.mp e))
  · exact ⟨(finSuccEquiv m).symm t, by simp⟩
  · refine ⟨finSuccEquiv m s, rfl, ?_, ?_⟩ <;> cases finSuccEquiv m s <;>
      first | rfl | exact fun e => by cases e

/-- All sites of a presentation, numbered with the knot first, are closed to circles. -/
theorem isPlainOn_finRange :
    IsPlainOn (List.finRange (m + 1)) (fun _ => SiteKind.asterisk) (allCircles (Fin (m + 1))) where
  nodup := List.nodup_finRange _
  plain _ _ := rfl
  circle _ _ := rfl
  others s hs := absurd (List.mem_finRange s) hs

/-- The symmetrization of all sites of a presentation to circles, the knot first. -/
def closedSymmetrization :
    TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk) →ₗ[k]
      TangleSpace k (allCircles (Fin (m + 1))) :=
  symmetrizeOn k (List.finRange (m + 1)) _ _ (isPlainOn_finRange m) ∘ₗ
    joinColours k (isColouredJoining_finSuccEquiv m)

/-- The pairing with `n i` struts at every ring `i.succ`, on the one remaining circle. -/
def ringsPairing (n : Fin m → ℕ) :
    TangleSpace k (allCircles (Fin (m + 1))) →ₗ[k] TangleSpace k (allCircles (Fin 1)) :=
  TangleSpace.restrictSites k (allCircles (Fin 1)) (allCircles (Fin (m + 1)))
      (e := fun _ : Fin 1 => (0 : Fin (m + 1))) (fun a b _ => Subsingleton.elim a b)
      (fun _ => rfl) ∘ₗ
    ringSteps k (Fin.cases 0 n) ((List.finRange m).map Fin.succ)

/-- The one site of a presentation without rings. -/
theorem isColouredJoining_unit :
    IsColouredJoining (fun _ : Unit => SiteKind.asterisk) (fun _ : Fin 1 => SiteKind.asterisk)
      fun _ => [()] :=
  ⟨⟨fun _ => List.nodup_singleton _, fun s s' h => absurd (Subsingleton.elim s s') h,
    fun _ => ⟨0, List.mem_singleton.mpr rfl⟩⟩,
    fun _ => Or.inl ⟨(), rfl, rfl, fun e => by cases e⟩⟩

/-- The symmetrization of the colour of the knot to one circle. -/
def knotSymmetrization :
    TangleSpace k (fun _ : Unit => SiteKind.asterisk) →ₗ[k] TangleSpace k (allCircles (Fin 1)) :=
  symmetrizationAt k (0 : Fin 1) (fun _ => SiteKind.asterisk) (allCircles (Fin 1))
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun s hs => absurd (Subsingleton.elim s 0) hs) ∘ₗ
    joinColours k isColouredJoining_unit

variable {k m}

/-- **Pairing at all rings of a closed symmetrization is the pairing over the rings of the
symmetrized colours.** -/
theorem ringsPairing_closedSymmetrization (n : Fin m → ℕ)
    (f : TangleSpace k (ringKinds m SiteKind.asterisk SiteKind.asterisk)) :
    ringsPairing k m n (closedSymmetrization k m f) =
      knotSymmetrization k (pairRings SiteKind.asterisk (Or.inl rfl) n f) := by
  have hJ := isColouredJoining_finSuccEquiv m
  have hsucc : ∀ i : Fin m, (fun s => [finSuccEquiv m s]) i.succ = [some i] := fun i => by
    simp
  -- the rings
  have hsteps : ∀ l : List (Fin m),
      ringSteps k (Fin.cases 0 n) (l.map Fin.succ) (closedSymmetrization k m f) =
        closedSymmetrization k m (strutPairingOver SiteKind.asterisk (Or.inl rfl) n l f) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, ringSteps, LinearMap.comp_apply, ih, closedSymmetrization,
        LinearMap.comp_apply, ringStep_symmetrizeOn _ _ _ _ (List.mem_finRange _),
        LinearMap.comp_apply, strutPairingOver, LinearMap.comp_apply, Fin.cases_succ]
      exact congrArg _ ((joinColours_legFree k hJ (hsucc i) rfl rfl _).trans
        (congrArg _ (joinColours_diffOp k hJ (hsucc i) rfl rfl _ _))).symm
  rw [ringsPairing, LinearMap.comp_apply, hsteps, pairRings, LinearMap.comp_apply,
    knotSymmetrization, LinearMap.comp_apply]
  generalize strutPairingOver SiteKind.asterisk (Or.inl rfl) n (List.finRange m) f = g
  -- the knot
  have hκ₁ : ∀ t : Fin 1, (fun _ : Fin (m + 1) => SiteKind.asterisk) ((fun _ => 0) t) =
      (fun _ : Fin 1 => SiteKind.asterisk) t := fun _ => rfl
  rw [closedSymmetrization, LinearMap.comp_apply]
  simp only [List.finRange_succ, symmetrizeOn, LinearMap.comp_apply]
  have he : Function.Injective fun _ : Fin 1 => (0 : Fin (m + 1)) :=
    fun a b _ => Subsingleton.elim a b
  refine (restrictSites_symmetrizeOn he _ _ _ _ (fun a ha _ => ?_) (fun _ => ?_)
    (fun _ => rfl) _).trans ?_
  rotate_left 2
  · refine (restrictSites_symmetrizationAt (u := (0 : Fin 1)) he hκ₁ _ _ _
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun v hv => absurd (Subsingleton.elim v 0) hv) _).trans ?_
    refine congrArg _ ?_
    induction g using induction_on with
    | h0 => simp
    | hof D =>
      have hiff : (∀ l, ∃ t : Fin 1, l ∈ (D.join _ hJ.toIsCutting).legs ((fun _ => 0) t)) ↔
          ∀ l, ∃ t : Unit, l ∈ D.legs ((fun _ => none) t) := by
        have h0 : (D.join _ hJ.toIsCutting).legs 0 = D.legs none :=
          join_legs_singleton D hJ.toIsCutting (by simp)
        exact forall_congr' fun l => ⟨fun ⟨_, h⟩ => ⟨(), h0 ▸ h⟩, fun ⟨_, h⟩ => ⟨0, h0.symm ▸ h⟩⟩
      rw [joinColours_of, restrictSites_of, restrictSites_of]
      by_cases h : ∀ l, ∃ t : Unit, l ∈ D.legs ((fun _ => none) t)
      · rw [dif_pos (hiff.mpr h), dif_pos h, joinColours_of]
        refine congrArg (of k _) (mk_legs_congr _ (funext fun t => ?_) ..)
        exact (join_legs_singleton D hJ.toIsCutting (by simp)).trans
          (List.flatMap_singleton ..).symm
      · rw [dif_neg fun h' => h (hiff.mp h'), dif_neg h, map_zero]
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    exact (Fin.succ_ne_zero i).symm
  · exact Function.update_self _ _ _

end SkeinStructure.LoopExpansion

end
