import Canon.Jacobi.Stack
import Canon.Jacobi.SymmetrizationAt
import Canon.Jacobi.Wheeling
import Canon.Lemmas.Jacobi.Wheeling.LinkKernel
import Canon.Lemmas.Jacobi.GlueInto

/-!
# Joining pieces beside colours

The pieces of the skeleton are joined end to end while colours stay. Symmetrization and the
gluing of open diagrams at a colour commute with this.

## Main definitions

* `SkeinStructure.LoopExpansion.IsColouredJoining κT κ c`: the hypotheses.
* `SkeinStructure.LoopExpansion.joinColours`: the linear map.

## Main statements

* `SkeinStructure.LoopExpansion.joinColours_diffOp`, `joinColours_legFree`,
  `joinColours_symmetrizationAt`: the compatibilities.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {S T : Type}

/-- Every site is one piece of the same kind or is made of intervals. -/
def IsColouredJoining (κT : T → SiteKind) (κ : S → SiteKind) (c : S → List T) : Prop :=
  IsCutting c ∧ ∀ s, (∃ t, c s = [t] ∧ κ s = κT t ∧ κT t ≠ SiteKind.circledAsterisk) ∨
    ((∀ t ∈ c s, κT t = SiteKind.interval) ∧
      (κ s = SiteKind.interval ∨ κ s = SiteKind.circle))

namespace IsColouredJoining

variable {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T}

/-- The pieces cut the skeleton. -/
theorem toIsCutting (hc : IsColouredJoining κT κ c) : IsCutting c :=
  hc.1

/-- A joining is a coloured joining. -/
theorem of_isJoining (hc : IsJoining κT κ c) : IsColouredJoining κT κ c :=
  ⟨hc.toIsCutting, fun s => (hc.kind s).imp
    (fun ⟨t, ht, hT, hS⟩ => ⟨t, ht, hS.trans hT.symm, by rw [hT]; exact fun e => by cases e⟩) id⟩

/-- No piece carries link relations. -/
theorem ne_circledAsterisk (hc : IsColouredJoining κT κ c) (t : T) :
    κT t ≠ SiteKind.circledAsterisk := by
  obtain ⟨s, hs⟩ := hc.toIsCutting.cover t
  rcases hc.2 s with ⟨t', ht', -, h⟩ | ⟨h, -⟩
  · rw [ht', List.mem_singleton] at hs
    exact hs ▸ h
  · rw [h t hs]
    exact fun e => by cases e

/-- A piece of a strand lies on a strand. -/
theorem kind_of_mem (hc : IsColouredJoining κT κ c) {s : S} {t : T} (hs : t ∈ c s)
    (ht : κT t = SiteKind.interval ∨ κT t = SiteKind.circle) :
    κ s = SiteKind.interval ∨ κ s = SiteKind.circle := by
  rcases hc.2 s with ⟨t', ht', h, -⟩ | ⟨-, h⟩
  · rw [ht', List.mem_singleton] at hs
    exact h ▸ hs ▸ ht
  · exact h

/-- Identified diagrams on the pieces give identified diagrams. -/
theorem iso (hc : IsColouredJoining κT κ c) {D E : TangleDiagram T} (h : Iso κT D E) :
    Iso κ (D.join c hc.toIsCutting) (E.join c hc.toIsCutting) := by
  obtain ⟨f, g, hg, hl⟩ := h
  refine ⟨f, g, hg, fun s => ?_⟩
  change (κ s).SameLegs ((c s).flatMap E.legs) (((c s).flatMap D.legs).map g)
  rcases hc.2 s with ⟨t, ht, hκ, -⟩ | ⟨hκT, -⟩
  · rw [ht, hκ, List.flatMap_singleton, List.flatMap_singleton]
    exact hl t
  · refine SiteKind.SameLegs.of_eq _ ?_
    rw [List.map_flatMap]
    refine List.flatMap_congr fun t ht => ?_
    have h1 := hl t
    rw [hκT t ht] at h1
    exact h1

end IsColouredJoining

variable (k : Type*) [CommRing k] {κT : T → SiteKind} {κ : S → SiteKind} {c : S → List T}

/-- Joining the pieces beside colours. -/
def joinColours (hc : IsColouredJoining κT κ c) : TangleSpace k κT →ₗ[k] TangleSpace k κ :=
  lift (fun D => of k κ (D.join c hc.toIsCutting))
    (fun _ _ h => of_iso (hc.iso h))
    (fun D v _ _ hij => of_join_swapSlots D hc.toIsCutting v hij)
    (fun D _ _ hD hvw => of_join_ihx D hc.toIsCutting hD hvw)
    (fun D t l₁ l₂ p q hpq ht hl => by
      obtain ⟨s, hs⟩ := hc.toIsCutting.cover t
      obtain ⟨a, b, hab⟩ := flatMap_legs_of_mem D c hs
      have e : (c s).flatMap D.legs = (a ++ l₁) ++ p :: q :: (l₂ ++ b) := by
        rw [hab, hl]
        simp
      rw [join_fuse, join_permLegs]
      exact of_stu (k := k) (κ := κ) (D.join c hc.toIsCutting) hpq (hc.kind_of_mem hs ht) e)
    (fun _ t _ ht _ => absurd ht (hc.ne_circledAsterisk t))

/-- The value of joining. -/
@[simp]
theorem joinColours_of (hc : IsColouredJoining κT κ c) (D : TangleDiagram T) :
    joinColours k hc (of k κT D) = of k κ (D.join c hc.toIsCutting) :=
  lift_of _ _ _ _ _ _ D

/-- A joining is the same map. -/
theorem joinColours_eq_join (hc : IsJoining κT κ c) (f : TangleSpace k κT) :
    joinColours k (IsColouredJoining.of_isJoining hc) f = TangleSpace.join k κT κ c hc f :=
  rfl

variable {s₀ : S} {t₀ : T}

/-- At a site of one piece the legs are those of the piece. -/
theorem join_legs_singleton (D : TangleDiagram T) (hc : IsCutting c) (hs : c s₀ = [t₀]) :
    (D.join c hc).legs s₀ = D.legs t₀ := by
  change (c s₀).flatMap D.legs = _
  rw [hs, List.flatMap_singleton]

/-- Keeping the diagrams without legs at a colour commutes with joining. -/
theorem joinColours_legFree (hc : IsColouredJoining κT κ c) (hs : c s₀ = [t₀])
    (ht : κT t₀ = SiteKind.asterisk) (hs' : κ s₀ = SiteKind.asterisk) (f : TangleSpace k κT) :
    joinColours k hc (legFree κT t₀ (Or.inl ht) f) =
      legFree κ s₀ (Or.inl hs') (joinColours k hc f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    have h : (D.join c hc.toIsCutting).numLegs s₀ = D.numLegs t₀ :=
      congrArg List.length (join_legs_singleton D hc.toIsCutting hs)
    rw [joinColours_of, legFree_of, legFree_of, h]
    split_ifs
    · exact joinColours_of k hc D
    · exact map_zero _
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- **The gluing of open diagrams at a colour commutes with joining.** -/
theorem joinColours_diffOp [Invertible (2 : k)] (hc : IsColouredJoining κT κ c)
    (hs : c s₀ = [t₀]) (ht : κT t₀ = SiteKind.asterisk) (hs' : κ s₀ = SiteKind.asterisk)
    (a : OpenSpace k) (f : TangleSpace k κT) :
    joinColours k hc (Jacobi.diffOp k t₀ (Or.inl ht) a f) =
      Jacobi.diffOp k s₀ (Or.inl hs') a (joinColours k hc f) := by
  induction a using induction_on with
  | h0 => simp
  | hof C =>
    induction f using induction_on with
    | h0 => simp
    | hof D =>
      rw [joinColours_of, diffOp_of_of, diffOp_of_of]
      unfold TangleDiagram.diffOp
      rw [map_sum]
      refine Finset.sum_congr rfl fun (φ : C.L ↪ D.L) _ => ?_
      by_cases h : (∀ l, φ l ∈ D.legs t₀) ∧ C.GlueAdmissible D φ
      · have h' : (∀ l, φ l ∈ (D.join c hc.toIsCutting).legs s₀) ∧
            C.GlueAdmissible (D.join c hc.toIsCutting) φ :=
          ⟨fun l => (join_legs_singleton D hc.toIsCutting hs).symm ▸ h.1 l, h.2⟩
        rw [dif_pos h]
        refine (joinColours_of k hc _).trans (Eq.trans ?_ (dif_pos h').symm)
        refine congrArg (of k κ) (mk_legs_congr _ (funext fun s => ?_) ..)
        exact (List.filterMap_flatMap ..).symm
      · rw [dif_neg h, map_zero]
        split_ifs with h'
        · exact absurd ⟨fun l => join_legs_singleton D hc.toIsCutting hs ▸ h'.1 l, h'.2⟩ h
        · rfl
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, ha]
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

section symmetrization

variable (k : Type*) [Field k] [CharZero k] [DecidableEq S] [DecidableEq T]
  {κT' : T → SiteKind} {κ' : S → SiteKind}

/-- Reordering the legs on a piece that is a site commutes with joining. -/
theorem setLegs_join (D : TangleDiagram T) (hc : IsCutting c) (hs : c s₀ = [t₀]) {l : List D.L}
    (hl : l.Perm (D.legs t₀)) :
    (D.setLegs t₀ l).join c hc = (D.join c hc).setLegs s₀ l := by
  refine mk_legs_congr _ (funext fun s => ?_) ..
  change (c s).flatMap (D.setLegs t₀ l).legs = ((D.join c hc).setLegs s₀ l).legs s
  by_cases h : s = s₀
  · subst h
    refine Eq.trans ?_
      (setLegs_legs_self (D.join c hc) ((join_legs_singleton D hc hs).symm ▸ hl)).symm
    rw [hs, List.flatMap_singleton, setLegs_legs_self D hl]
  · refine Eq.trans ?_ (setLegs_legs_of_ne (D.join c hc) _ h).symm
    exact List.flatMap_congr fun t ht => setLegs_legs_of_ne D _ fun e =>
      hc.disjoint s s₀ h ht (hs ▸ List.mem_singleton.mpr e)

/-- **Symmetrization commutes with joining.** -/
theorem joinColours_symmetrizationAt (hc : IsColouredJoining κT κ c)
    (hc' : IsColouredJoining κT' κ' c) (hs : c s₀ = [t₀])
    (ht : (κT t₀ = SiteKind.asterisk ∧ κT' t₀ = SiteKind.interval) ∨
      ((κT t₀ = SiteKind.asterisk ∨ κT t₀ = SiteKind.circledAsterisk) ∧
        κT' t₀ = SiteKind.circle))
    (htκ : ∀ t, t ≠ t₀ → κT' t = κT t)
    (hs' : (κ s₀ = SiteKind.asterisk ∧ κ' s₀ = SiteKind.interval) ∨
      ((κ s₀ = SiteKind.asterisk ∨ κ s₀ = SiteKind.circledAsterisk) ∧
        κ' s₀ = SiteKind.circle))
    (hsκ : ∀ s, s ≠ s₀ → κ' s = κ s) (f : TangleSpace k κT) :
    joinColours k hc' (symmetrizationAt k t₀ κT κT' ht htκ f) =
      symmetrizationAt k s₀ κ κ' hs' hsκ (joinColours k hc f) := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    have hl : (D.join c hc.toIsCutting).legs s₀ = D.legs t₀ :=
      join_legs_singleton D hc.toIsCutting hs
    rw [joinColours_of]
    refine (congrArg _ (lift_of _ _ _ _ _ _ D)).trans
      (Eq.trans ?_ (lift_of _ _ _ _ _ _ (D.join c hc.toIsCutting)).symm)
    rw [map_smul, map_list_sum, List.map_map, hl,
      show (D.join c hc.toIsCutting).numLegs s₀ = D.numLegs t₀ from congrArg List.length hl]
    congr 2
    exact List.map_congr_left fun l hl' => (joinColours_of k hc' _).trans
      (congrArg (of k κ') (setLegs_join D hc.toIsCutting hs (List.mem_permutations.mp hl')))
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end symmetrization

end SkeinStructure.LoopExpansion

end
