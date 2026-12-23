import Canon.Lemmas.StrandChord.ClosureIsolated
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.LiftPairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.SymmetrizationPairing
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.PullLift
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingBand

/-!
# The kernel of a ring round a band

The kernel of a ring round one strand, with the strand lifted to the strands of a band, pairs
with `n` struts to the `n`-th power of the chord of the band in degree `2 n` and to zero in the
other degrees. This is the input of the ring step.

## Main definitions

* `SkeinStructure.LoopExpansion.bandSites b`: the strands of the band over one strand, beside
  the colour.
* `SkeinStructure.LoopExpansion.bandKernel k b`: the lifted kernel.

## Main statements

* `SkeinStructure.LoopExpansion.strutPairing_component_bandKernel`: the pairing.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram GradedCompletion StrandChord

variable {k : Type*} [Field k] [CharZero k] {T : Type} [DecidableEq T] [Fintype T]
  (b : T → Option (Fin 1))

/-- The strands of a band over one strand, beside the colour. -/
def bandSites : Option T → Option (Option (Fin 1))
  | none => some none
  | some t => (b t).map some

omit [DecidableEq T] [Fintype T] in
/-- The sites have the kinds of those below them. -/
theorem besideColour_bandSites (t : Option T) (s : Option (Fin 1))
    (h : bandSites b t = some s) : besideColour T t = besideColour (Fin 1) s := by
  rcases t with _ | t
  · obtain rfl := Option.some.inj h
    rfl
  · obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

omit [DecidableEq T] [Fintype T] in
/-- The colour has one copy. -/
theorem eq_none_of_bandSites (t : Option T) (h : bandSites b t = some none) : t = none := by
  rcases t with _ | t
  · rfl
  · obtain ⟨i, -, hi⟩ := Option.map_eq_some_iff.mp h
    cases hi

variable (k) in
/-- The lift of diagrams beside the colour to the strands of the band. -/
def bandLift : TangleSpace k (besideColour (Fin 1)) →ₗ[k] TangleSpace k (besideColour T) :=
  liftSites k (besideColour (Fin 1)) (besideColour T) (bandSites b)
    (Beads.fact_withColour_interval (S := Fin 1)).out (besideColour_bandSites b)

omit [CharZero k] in
/-- The lift keeps the degree. -/
theorem bandLift_mem_degreePart (d : ℕ) (x : TangleSpace k (besideColour (Fin 1)))
    (hx : x ∈ degreePart k (besideColour (Fin 1)) d) :
    bandLift k b x ∈ degreePart k (besideColour T) d :=
  liftSites_mem_degreePart k _ _ hx

variable (k) in
/-- The kernel of a ring round one strand, lifted to the band. -/
def bandKernel : GradedCompletion (degreePart k (besideColour T)) :=
  GradedCompletion.mapL (bandLift k b)
    (bandLift_mem_degreePart b)
    (kernel k (besideColour (Fin 1)) (some 0) none (Option.some_ne_none 0)
      (besideColour_none (Fin 1)))

omit [CharZero k] in
/-- Placing on the strand and lifting is placing, lifting and forgetting that there is a colour. -/
theorem bandLift_placeAt (w : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    bandLift k b (TangleSpace.placeAt k (besideColour (Fin 1)) (some 0) (besideColour_some 0) w) =
      besideColourHom k T (liftSites k (fun _ : Fin 1 => SiteKind.interval)
        (fun _ : T => SiteKind.interval) b (fun _ => Or.inl rfl) (fun _ _ _ => rfl)
        (TangleSpace.placeAt k (fun _ : Fin 1 => SiteKind.interval) 0 rfl w)) := by
  classical
  induction w using induction_on with
  | h0 => simp
  | hof D =>
    set D₁ := D.placeAt (some (0 : Fin 1)) with hD₁
    set D₀ := D.placeAt (0 : Fin 1) with hD₀
    have hmem₁ : ∀ l : D.L, l ∈ D₁.legs (some 0) := fun l =>
      Eq.mpr (congrArg (l ∈ ·) (placeAt_legs_self _ D)) (mem_legs_unit D l)
    have hmem₀ : ∀ l : D.L, l ∈ D₀.legs 0 := fun l =>
      Eq.mpr (congrArg (l ∈ ·) (placeAt_legs_self _ D)) (mem_legs_unit D l)
    have hout : ∀ g : D.L → T, IsSiteLift b D₀ g →
        IsSiteLift (bandSites b) D₁ fun l => some (g l) := fun g hg s l hl => by
      obtain rfl : s = some 0 := by
        by_contra hne
        exact D₁.legs_disjoint s (some 0) hne hl (hmem₁ l)
      exact congrArg (Option.map some) (hg 0 l (hmem₀ l))
    have hb : ∀ g : D.L → Option T, IsSiteLift (bandSites b) D₁ g → ∀ l, ∃ t, g l = some t ∧
        b t = some 0 := fun g hg l => by
      have h := hg (some 0) l (hmem₁ l)
      rcases e : g l with _ | t
      · rw [e] at h
        exact absurd (Option.some.inj h) (Option.some_ne_none _).symm
      · rw [e] at h
        obtain ⟨i, hi, -⟩ := Option.map_eq_some_iff.mp h
        exact ⟨t, rfl, hi.trans (congrArg some (Subsingleton.elim i 0))⟩
    choose u hu hub using hb
    let E : {g : D₀.L → T // IsSiteLift b D₀ g} ≃
        {g : D₁.L → Option T // IsSiteLift (bandSites b) D₁ g} :=
      { toFun := fun g => ⟨fun l => some (g.1 l), hout g.1 g.2⟩
        invFun := fun g => ⟨u g.1 g.2, fun s l _ => by
          rw [hub g.1 g.2 l]
          exact congrArg some (Subsingleton.elim 0 s)⟩
        left_inv := fun g => Subtype.ext (funext fun l =>
          (Option.some.inj (hu _ (hout g.1 g.2) l)).symm)
        right_inv := fun g => Subtype.ext (funext fun l => (hu g.1 g.2 l).symm) }
    rw [bandLift, placeAt_of, placeAt_of, liftSites_of, liftSites_of, liftSum, liftSum,
      sum_dite_eq_sum_subtype, sum_dite_eq_sum_subtype, map_sum]
    refine (Fintype.sum_equiv E _ _ fun g => ?_).symm
    refine (embedSites_of k _ (besideColour T) Beads.isPartialInv_some besideColour_some _).trans ?_
    refine congrArg (of k _) (mk_legs_congr _ (funext fun t => ?_) ..)
    rcases t with _ | t
    · refine (List.eq_nil_iff_forall_not_mem.mpr fun l hl => ?_).symm
      exact Option.some_ne_none _ ((mem_liftedLegs (hout g.1 g.2)).mp hl)
    · change ((b t).elim [] D₀.legs).filter (fun l => decide (g.1 l = t)) =
        ((bandSites b (some t)).elim [] D₁.legs).filter fun l => decide (some (g.1 l) = some t)
      rcases e : b t with _ | i
      · simp only [bandSites, e, Option.map_none, Option.elim_none]
        rfl
      · obtain rfl : i = 0 := Subsingleton.elim i 0
        simp only [bandSites, e, Option.map_some, Option.elim_some, Option.some.injEq]
        exact congrArg _ ((placeAt_legs_self (0 : Fin 1) D).trans
          (placeAt_legs_self (some (0 : Fin 1)) D).symm)
  | hadd a c ha hc => simp only [map_add, ha, hc]
  | hsmul r a ha => simp only [map_smul, ha]

omit [CharZero k] in
/-- Placing on a strand is multiplicative. -/
theorem placeAt_fin_one_mul (v w : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    TangleSpace.placeAt k (fun _ : Fin 1 => SiteKind.interval) 0 rfl (v * w) =
      TangleSpace.placeAt k (fun _ : Fin 1 => SiteKind.interval) 0 rfl v *
        TangleSpace.placeAt k (fun _ : Fin 1 => SiteKind.interval) 0 rfl w := by
  induction v using induction_on with
  | h0 => simp
  | hof D =>
    induction w using induction_on with
    | h0 => simp
    | hof E => rw [strand_of_mul_of, placeAt_of, placeAt_of, placeAt_of, strand_of_mul_of,
        placeAt_stack]
    | hadd a c ha hc => simp only [mul_add, map_add, ha, hc]
    | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
  | hadd a c ha hc => simp only [add_mul, map_add, ha, hc]
  | hsmul r a ha => simp only [smul_mul_assoc, map_smul, ha]

/-- The symmetrized strut is the chord. -/
theorem placeAt_lineSymmetrization_strut :
    TangleSpace.placeAt k (fun _ : Fin 1 => SiteKind.interval) 0 rfl
        (lineSymmetrization k (of k _ SmallDiagram.strut)) =
      strandClassHom k (Fin 1) (ChordAlgebra.of k (Fin 1) (Diagram.chord 0 0)) := by
  set pos : Fin 2 → Fin 1 × ℕ := fun a => (0, (a : ℕ)) with hpos'
  have hpos : Function.Injective pos := fun a c h => Fin.ext (Prod.mk.inj h).2
  have hτ : Function.Involutive (Equiv.swap (0 : Fin 2) 1) := fun a => Equiv.swap_apply_self _ _ a
  have hτ' : ∀ a : Fin 2, Equiv.swap (0 : Fin 2) 1 a ≠ a := by decide
  have hR : strandClassHom k (Fin 1) (ChordAlgebra.of k (Fin 1) (Diagram.chord 0 0)) =
      of k _ (strandTangle (Equiv.swap (0 : Fin 2) 1) hτ hτ' pos hpos) := by
    rw [strandClassHom_of, diagramClass, chordTangleClass_eq (Diagram.isValid_chords _)
      (hτ := hτ) (hτ' := hτ') (hpos := hpos) (fun a => ?_) (fun z hz => ?_)]
    · rw [Diagram.chords_chord_diag, Finset.mem_singleton]
      fin_cases a <;> simp [pos, Sym2.eq_swap]
    · rw [Diagram.chords_chord_diag, Raw.points_singleton, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hlist : strandList pos hpos 0 = [1, 0] :=
    (isStrandList_strandList pos hpos 0).unique ⟨by decide, by simp [pos]⟩
  have hterm : ∀ l : List (Fin 2), l ∈ [(0 : Fin 2), 1].permutations →
      of k (fun _ : Fin 1 => SiteKind.interval)
          ((SmallDiagram.strut.setLegs () l).placeAt (0 : Fin 1)) =
        of k _ (strandTangle (Equiv.swap (0 : Fin 2) 1) hτ hτ' pos hpos) := by
    intro l hl
    have hp := List.mem_permutations.mp hl
    have hlegs : ∀ s : Fin 1, ((SmallDiagram.strut.setLegs () l).placeAt (0 : Fin 1)).legs s = l :=
      fun s => by
        obtain rfl : s = 0 := Subsingleton.elim s 0
        exact (placeAt_legs_self _ _).trans (setLegs_legs_self SmallDiagram.strut hp)
    have hl2 : ∃ σ : Equiv.Perm (Fin 2), l = [1, 0].map σ ∧
        ∀ a, Equiv.swap (0 : Fin 2) 1 (σ a) = σ (Equiv.swap (0 : Fin 2) 1 a) := by
      have : l = [(1 : Fin 2), 0] ∨ l = [(0 : Fin 2), 1] := by
        have h : l.Perm [(0 : Fin 2), 1] := hp
        exact (List.perm_pair.mp h).symm
      rcases this with rfl | rfl
      exacts [⟨Equiv.refl _, rfl, fun _ => rfl⟩, ⟨Equiv.swap 0 1, rfl, fun _ => rfl⟩]
    obtain ⟨σ, hσl, hσ⟩ := hl2
    refine of_iso (Iso.of_pair (D := strandTangle (Equiv.swap (0 : Fin 2) 1) hτ hτ' pos hpos)
      (E := (SmallDiagram.strut.setLegs () l).placeAt (0 : Fin 1))
      (@Equiv.equivOfIsEmpty (Fin 0) Empty _ _) σ (fun z => ?_) fun s => ?_)
    · rcases z with ⟨v, -⟩ | a
      · exact v.elim0
      · exact congrArg Sum.inr (hσ a)
    · obtain rfl : s = 0 := Subsingleton.elim s 0
      refine SiteKind.SameLegs.of_eq _ ?_
      rw [hlegs]
      exact hσl.trans (congrArg (List.map σ) hlist.symm)
  rw [hR, lineSymmetrization, symmetrizationAt_of_eq, map_smul, map_list_sum, List.map_map]
  refine (congrArg (fun L => ((SmallDiagram.strut.numLegs ()).factorial : k)⁻¹ • List.sum L)
    (List.map_congr_left fun l hl => (placeAt_of k _ (0 : Fin 1) rfl _).trans
      (hterm l hl))).trans ?_
  simp only [List.map_const', List.sum_replicate, List.length_permutations,
    ← Nat.cast_smul_eq_nsmul k, smul_smul]
  change (((2 : ℕ).factorial : k)⁻¹ * ((2 : ℕ).factorial : k)) • _ = _
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]

/-- The powers of the chord. -/
theorem placeAt_lineSymmetrization_strut_pow (n : ℕ) :
    TangleSpace.placeAt k (fun _ : Fin 1 => SiteKind.interval) 0 rfl
        (lineSymmetrization k (of k _ SmallDiagram.strut) ^ n) =
      strandClassHom k (Fin 1) (ChordAlgebra.of k (Fin 1) (Diagram.chord 0 0) ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    refine Eq.trans ?_ (map_one (strandClassHom k (Fin 1))).symm
    refine (placeAt_of k (fun _ : Fin 1 => SiteKind.interval) 0 rfl
      (TangleDiagram.empty Unit)).trans ?_
    exact congrArg (of k _) (mk_legs_congr _ (funext fun s => List.flatMap_eq_nil_iff.mpr
      fun _ _ => rfl) ..)
  | succ n ih =>
    rw [pow_succ, pow_succ, placeAt_fin_one_mul, ih, placeAt_lineSymmetrization_strut, map_mul]

/-- **The pairing of struts with the kernel of a band.** -/
theorem strutPairing_component_bandKernel (n d : ℕ) :
    strutPairing (besideColour T) none (Or.inl (besideColour_none T)) n
        (component (degreePart k (besideColour T)) d (bandKernel k b)) =
      if d = 2 * n then
        besideColourHom k T (strandClassHom k T (ChordAlgebra.pull k b
          (ChordAlgebra.of k (Fin 1) (Diagram.chord 0 0) ^ n)))
      else 0 := by
  rw [bandKernel, component_mapL, bandLift,
    strutPairing_liftSites_component_kernel _ _ (f := bandSites b) (x := none) (x' := none) rfl
      (eq_none_of_bandSites b) _ (besideColour_some 0)]
  split_ifs
  · refine (bandLift_placeAt b _).trans ?_
    rw [placeAt_lineSymmetrization_strut_pow, ← strandClassHom_pull]
  · rfl

end SkeinStructure.LoopExpansion

end
