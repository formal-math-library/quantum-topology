import Canon.Lemmas.Jacobi.Wheeling.Kernel
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct
import Canon.Lemmas.SkeinStructure.LoopExpansion.BeadedLink.GroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Rings
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingCircle

/-!
# The rings closed at the axis

When the ring is the component `0`, symmetrizing the colour and joining the pieces to circles is
the closed symmetrization of the series with free legs at the other components.

## Main statements

* `SkeinStructure.LoopExpansion.closedSymmetrization_ringSymm_symm`: the comparison.
* `SkeinStructure.LoopExpansion.ringSymm_union`: open diagrams at the colour of the axis.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Beads

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

/-- The sites of a presentation as numbered circles, the knot first. -/
abbrev numberPieces (m : ℕ) : Fin (m + 1) → List (Option (Fin m)) := fun s => [finSuccEquiv m s]

omit [CharZero k] in
/-- Joining in two steps. -/
theorem joinColours_joinColours {S U V : Type} {κS : S → SiteKind} {κU : U → SiteKind}
    {κV : V → SiteKind} {a : U → List S} {b : V → List U} {c : V → List S}
    (he : ∀ v, c v = (b v).flatMap a) (ha : IsColouredJoining κS κU a)
    (hb : IsColouredJoining κU κV b) (hc : IsColouredJoining κS κV c) (f : TangleSpace k κS) :
    joinColours k hb (joinColours k ha f) = joinColours k hc f := by
  induction f using induction_on with
  | h0 => simp
  | hof D =>
    rw [joinColours_of, joinColours_of, joinColours_of]
    refine of_iso (Iso.of_same (V := D.V) (L := D.L) rfl (fun s => ?_) ..)
    change (b s).flatMap (fun u => (a u).flatMap D.legs) = (c s).flatMap D.legs
    rw [he, List.flatMap_assoc]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

/-- **Symmetrizing rings and numbering the sites.** -/
theorem joinColours_symmetrization_rings :
    ∀ (l : List (Fin m)) (κT κT' : Option (Fin m) → SiteKind)
      (κS κS' : Fin (m + 1) → SiteKind)
      (hl : (l.map some).Nodup)
      (h : ∀ t ∈ l.map some, κT t = SiteKind.asterisk ∧ κT' t = SiteKind.interval)
      (hκ : ∀ t, t ∉ l.map some → κT' t = κT t) (hS : IsPlainOn (l.map Fin.succ) κS κS')
      (hJ : IsColouredJoining κT κS (numberPieces m))
      (hJ' : IsColouredJoining κT' κS' (numberPieces m)) (f : TangleSpace k κT),
      joinColours k hJ' (symmetrization k (l.map some) κT κT' hl h hκ f) =
        symmetrizeOn k (l.map Fin.succ) κS κS' hS (joinColours k hJ f)
  | [], κT, κT', κS, κS', hl, h, hκ, hS, hJ, hJ', f => by
    obtain rfl : κT' = κT := funext fun t => hκ t List.not_mem_nil
    obtain rfl : κS = κS' := funext fun s => (hS.others s List.not_mem_nil).symm
    refine congrArg _ ?_
    exact LinearMap.congr_fun (TangleSpace.hom_ext
      (f := symmetrization k [] κT' κT' hl h hκ) (g := LinearMap.id) fun D =>
        symmetrization_of_of_numLegs_le_one k [] κT' κT' hl h hκ D
          fun s hs => absurd hs List.not_mem_nil) f
  | a :: l, κT, κT', κS, κS', hl, h, hκ, hS, hJ, hJ', f => by
    have hl' : (l.map some).Nodup := (List.nodup_cons.mp hl).2
    have hal : some a ∉ l.map some := (List.nodup_cons.mp hl).1
    have hp : κT (some a) = SiteKind.asterisk := (h _ List.mem_cons_self).1
    set κm := Function.update κT (some a) SiteKind.interval with hκm'
    have hm : κm (some a) = SiteKind.interval := Function.update_self _ _ _
    have hκm : ∀ t, t ≠ some a → κm t = κT t := fun t ht => Function.update_of_ne ht _ _
    have h' : ∀ t ∈ l.map some, κm t = SiteKind.asterisk ∧ κT' t = SiteKind.interval :=
      fun t ht => ⟨(hκm t fun e => hal (e ▸ ht)).trans (h t (List.mem_cons_of_mem _ ht)).1,
        (h t (List.mem_cons_of_mem _ ht)).2⟩
    have hκ' : ∀ t, t ∉ l.map some → κT' t = κm t := fun t ht => by
      by_cases e : t = some a
      · subst e
        exact (h _ List.mem_cons_self).2.trans hm.symm
      · exact (hκ t fun h' => (List.mem_cons.mp h').elim e ht).trans (hκm t e).symm
    have hJm : IsColouredJoining κm (Function.update κS a.succ SiteKind.circle)
        (numberPieces m) := by
      refine ⟨hJ.toIsCutting, fun s => ?_⟩
      by_cases e : s = a.succ
      · subst e
        refine Or.inr ⟨fun t ht => ?_, Or.inr (Function.update_self _ _ _)⟩
        rw [List.mem_singleton.1 ht, finSuccEquiv_succ]
        exact hm
      · have hne : finSuccEquiv m s ≠ some a := fun h' =>
          e ((finSuccEquiv m).injective (h'.trans (finSuccEquiv_succ a).symm))
        rw [Function.update_of_ne e]
        rcases hJ.2 s with ⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩
        · obtain rfl : finSuccEquiv m s = t := List.singleton_inj.1 ht
          exact Or.inl ⟨_, rfl, (hκm _ hne).symm ▸ h1, (hκm _ hne).symm ▸ h2⟩
        · refine Or.inr ⟨fun t ht => ?_, h2⟩
          rw [List.mem_singleton.1 ht, hκm _ hne]
          exact h1 _ (List.mem_singleton_self _)
    simp only [List.map_cons, symmetrizeOn, LinearMap.comp_apply]
    rw [symmetrization_eq_comp_symmetrizationAt (k := k)
      (l := some a :: l.map some) (rest := l.map some) (p := some a) (κm := κm)
      (List.perm_append_singleton _ _).symm hl h hκ hl' hp hm hκm h' hκ' f,
      joinColours_symmetrization_rings l κm κT' _ κS' hl' h' hκ' hS.tail hJm hJ']
    exact congrArg _ (joinColours_symmetrizationAt k hJ hJm (s₀ := a.succ)
      (by simp) (Or.inl ⟨hp, hm⟩) hκm hS.head
      (fun _ ht => Function.update_of_ne ht _ _) f)

variable (m) in
/-- The knot is a colour and the rings are circles. -/
theorem isColouredJoining_numberPieces :
    IsColouredJoining (withColour fun _ : Fin m => SiteKind.interval)
      (plainAt (0 : Fin (m + 1))) (numberPieces m) := by
  refine ⟨(isColouredJoining_finSuccEquiv m).toIsCutting, fun s => ?_⟩
  cases s using Fin.cases with
  | zero => exact Or.inl ⟨none, by simp [numberPieces], plainAt_self _, fun e => nomatch e⟩
  | succ i =>
    refine Or.inr ⟨fun t ht => ?_, Or.inr (plainAt_of_ne (Fin.succ_ne_zero i))⟩
    rw [List.mem_singleton.1 ht, finSuccEquiv_succ]
    rfl

/-- **The closed symmetrization of colours at the rings** is their symmetrization, the knot
symmetrized last. -/
theorem closedSymmetrization_eq
    (F : TangleSpace k (withColour fun _ : Fin m => SiteKind.asterisk)) :
    closedSymmetrization k m (castKinds k (ringKinds_asterisk SiteKind.asterisk).symm F) =
      symmetrizationAt k (0 : Fin (m + 1)) (plainAt 0) (allCircles (Fin (m + 1)))
        (Or.inr ⟨Or.inl (plainAt_self 0), rfl⟩) (fun _ ht => (plainAt_of_ne ht).symm)
        (joinColours k (isColouredJoining_numberPieces m) (ringSymm k m F)) := by
  have hJ : IsColouredJoining (withColour fun _ : Fin m => SiteKind.asterisk)
      (fun _ : Fin (m + 1) => SiteKind.asterisk) (numberPieces m) :=
    ringKinds_asterisk SiteKind.asterisk ▸ isColouredJoining_finSuccEquiv m
  have hcast : ∀ (κ : Option (Fin m) → SiteKind)
      (e : κ = ringKinds m SiteKind.asterisk SiteKind.asterisk)
      (hκ : IsColouredJoining κ (fun _ : Fin (m + 1) => SiteKind.asterisk) (numberPieces m))
      (x : TangleSpace k κ),
      joinColours k (isColouredJoining_finSuccEquiv m) (castKinds k e x) = joinColours k hκ x := by
    rintro κ rfl hκ x
    rfl
  have h0 : (0 : Fin (m + 1)) ∉ (List.finRange m).map Fin.succ := fun h => by
    obtain ⟨i, -, hi⟩ := List.mem_map.1 h
    exact Fin.succ_ne_zero i hi
  have h₂ : IsPlainOn ((List.finRange m).map Fin.succ) (fun _ => SiteKind.asterisk)
      (plainAt (0 : Fin (m + 1))) :=
    { nodup := (List.nodup_finRange m).map (Fin.succ_injective m)
      plain := fun _ _ => rfl
      circle := fun s hs => plainAt_of_ne fun e => h0 (e ▸ hs)
      others := fun s hs => by
        cases s using Fin.cases with
        | zero => exact plainAt_self 0
        | succ i => exact absurd (List.mem_map_of_mem (List.mem_finRange i)) hs }
  rw [closedSymmetrization, LinearMap.comp_apply, hcast _ _ hJ]
  simp only [List.finRange_succ, symmetrizeOn, LinearMap.comp_apply]
  rw [symmetrizeOn_symmetrizationAt ((List.finRange m).map Fin.succ) _ _ (plainAt 0) _ h0 _ h₂ _ _
    (Or.inr ⟨Or.inl (plainAt_self 0), rfl⟩) (fun _ ht => (plainAt_of_ne ht).symm)]
  exact congrArg _ (joinColours_symmetrization_rings (List.finRange m) _ _ _ _ (nodup_ringSites m)
    (kinds_ringSites m) (kinds_notMem_ringSites m) h₂ hJ
    (isColouredJoining_numberPieces m) F).symm

variable {ι T : Type} [DecidableEq T] {o : Fin (m + 1) → List ι} {e : T → ι}
  {p : ι → Option T}

/-- **The rings closed at the axis.** With `c i` the pieces of the component `i.succ`, the diagram
beside the axis, symmetrized and joined to circles, is the closed symmetrization of the free legs
of its closure. -/
theorem closedSymmetrization_ringSymm_symm (hc : IsCutting o) (h : IsRingPieces e p (o 0))
    {c : Fin m → List T} (hcut : IsCutting c)
    (hcp : ∀ i : Fin m, (o i.succ).map p = (c i).map some) (f : TangleSpace k (besideColour T)) :
    joinColours k (IsColouredJoining.of_isJoining (isJoining_circlePieces hc h))
        (colourToStrand f) =
      closedSymmetrization k m (castKinds k (ringKinds_asterisk SiteKind.asterisk).symm
        ((ringSymm k m).symm (joinColours k (isColouredJoining_cutColour hcut) f))) := by
  rw [closedSymmetrization_eq, LinearEquiv.apply_symm_apply, colourToStrand,
    joinColours_symmetrizationAt k (isColouredJoining_circlePieces hc h) _ (s₀ := 0) (if_pos rfl)
      (Or.inl ⟨besideColour_none T, rfl⟩) _ (Or.inr ⟨Or.inl (plainAt_self 0), rfl⟩)
      (fun _ ht => (plainAt_of_ne ht).symm)]
  refine congrArg _ (joinColours_joinColours (fun s => ?_) _ _
    (isColouredJoining_circlePieces hc h) f).symm
  cases s using Fin.cases with
  | zero => simp [circlePieces, cutColour, numberPieces]
  | succ i =>
    rw [circlePieces, if_neg (Fin.succ_ne_zero i), hcp]
    simp [numberPieces, cutColour]

/-- Open diagrams at the colour of the axis pass the symmetrization at the rings. -/
theorem ringSymm_union (a : OpenSpace k)
    (F : TangleSpace k (withColour fun _ : Fin m => SiteKind.asterisk)) :
    ringSymm k m (TangleSpace.union k _ none (Or.inl rfl) a F) =
      TangleSpace.union k (withColour fun _ : Fin m => SiteKind.interval) none (Or.inl rfl) a
        (ringSymm k m F) := by
  have hmem : ∀ a : OpenSpace k, colourHom k (withColour fun _ : Fin m => SiteKind.asterisk) none
      rfl a ∈ legsOnly k _ {s : Option (Fin m) | s = none} ∧
      ringSymm k m (colourHom k _ none rfl a) =
        colourHom k (withColour fun _ : Fin m => SiteKind.interval) none rfl a := by
    intro a
    induction a using induction_on with
    | h0 => simp
    | hof C =>
      have hD : ∀ i : Fin m, (unionAt none C (TangleDiagram.empty (Option (Fin m)))).numLegs
          (some i) = 0 := fun i => List.length_eq_zero_iff.2 rfl
      show TangleSpace.union k _ none (Or.inl rfl) (of k _ C)
          (of k _ (TangleDiagram.empty (Option (Fin m)))) ∈ _ ∧
        ringSymm k m (TangleSpace.union k _ none (Or.inl rfl) (of k _ C)
          (of k _ (TangleDiagram.empty (Option (Fin m))))) =
        TangleSpace.union k (withColour fun _ : Fin m => SiteKind.interval) none (Or.inl rfl)
          (of k _ C) (of k _ (TangleDiagram.empty (Option (Fin m))))
      rw [union_of_of, union_of_of]
      refine ⟨of_mem_legsOnly fun s hs => ?_, ?_⟩
      · rcases s with _ | i
        exacts [absurd rfl hs, hD i]
      · exact symmetrization_of_of_numLegs_le_one k _ _ _ (nodup_ringSites m) (kinds_ringSites m)
          (kinds_notMem_ringSites m) _ fun s hs => by
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
          exact (hD i).le.trans zero_le_one
    | hadd a b ha hb =>
      simp only [map_add, ha.2, hb.2, and_true]
      exact add_mem ha.1 hb.1
    | hsmul r a ha =>
      simp only [map_smul, ha.2, and_true]
      exact Submodule.smul_mem _ r ha.1
  have hall : F ∈ legsOnly k (withColour fun _ : Fin m => SiteKind.asterisk) Set.univ := by
    induction F using induction_on with
    | h0 => exact zero_mem _
    | hof D => exact of_mem_legsOnly fun c hc => absurd (Set.mem_univ c) hc
    | hadd a b ha hb => exact add_mem ha hb
    | hsmul r a ha => exact Submodule.smul_mem _ r ha
  rw [union_eq_colourHom_mul k _ none rfl, union_eq_colourHom_mul k _ none rfl, ← (hmem a).2]
  refine Jacobi.symmetrization_mul (nodup_ringSites m) (kinds_ringSites m)
    (kinds_notMem_ringSites m) (fun s hs => Or.inl ?_) (hmem a).1 hall
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
  exact Option.some_ne_none i

end SkeinStructure.LoopExpansion

end
