/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.InsertedSteps
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedComponents
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SwitchedPlat
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingIteration
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Closure
import Canon.Lemmas.StrandChord.ClosuresCap
import Canon.Lemmas.StrandChord.GluePull

/-!
# The edges of a diagram with rings and those of the knot

The edges of a knot diagram with other kinds of crossings map to those edges of the diagram with
rings that lie on no ring, keeping directions and the order along the knot.  On the edges the
levels with rings are, level by level, the rings and the chords of the changed levels moved along
this map, and these levels with bands are the same product with bands in place of the rings.
Forgetting the rings, a series moved along the map has the value it had on the knot.

## Main results

* `SkeinStructure.LoopExpansion.restrictSites_edgesValue_pull`: new circles without ends.
* `SkeinStructure.LoopExpansion.exists_insertedSteps`: the edges, the products and the values.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open StrandChord.CompletedChordAlgebra GradedCompletion SemidirectProduct
open Function (partialInv)
open Kontsevich (Level ParenthesizedDiagram)
open Kontsevich.Level.Shape

noncomputable section

namespace SkeinStructure.LoopExpansion

section skip

open Jacobi

variable {k : Type*} [Field k] [CharZero k] {ι κ : Type} [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] {m : ℕ}

omit [CharZero k] in
/-- **New circles without ends.**  A formal sum on strands of one circle, moved to strands among
those of more circles in the same order along the first, has the same value on the first. -/
theorem restrictSites_edgesValue_pull {φ : ι → κ} (hφ : φ.Injective) {u₀ : ι → Bool}
    {u : κ → Bool} (hu : ∀ i, u (φ i) = u₀ i) {comp₀ : ι → Fin 1} {o₀ : Fin 1 → List ι}
    (ho₀ : ∀ i, i ∈ o₀ 0) (hnd : (o₀ 0).Nodup) {comp : κ → Fin (m + 1)}
    {o : Fin (m + 1) → List κ} (ho : ∀ y, y ∈ o (comp y)) (hcomp : ∀ i, comp (φ i) = 0)
    (h0 : o 0 = (o₀ 0).map φ) (Z : CompletedChordAlgebra k ι) (d : ℕ) :
    TangleSpace.restrictSites k (allCircles (Fin 1)) (allCircles (Fin (m + 1)))
        (e := fun _ : Fin 1 => (0 : Fin (m + 1))) (fun a b _ => Subsingleton.elim a b)
        (fun _ => rfl) (edgesValue u comp o d (CompletedChordAlgebra.pull k (partialInv φ) Z)) =
      edgesValue u₀ comp₀ o₀ d Z := by
  classical
  have hf : ∀ y i, partialInv φ y = some i ↔ φ i = y := fun y i => partialInv_eq_some hφ
  have hglue : CompletedChordAlgebra.glue k (fun a => (a, 0)) u
      (CompletedChordAlgebra.pull k (partialInv φ) Z) =
      CompletedChordAlgebra.pull k (partialInv φ)
        (CompletedChordAlgebra.glue k (fun a => (a, 0)) u₀ Z) := by
    rw [CompletedChordAlgebra.glue_pull_of_injective hf (fun a b e => (Prod.mk.inj e).1),
      CompletedChordAlgebra.pull_glue_of_injective hf (fun a b e => (Prod.mk.inj e).1), funext hu]
  simp only [edgesValue, LinearMap.comp_apply, hglue, CompletedChordAlgebra.component_pull]
  generalize component (ChordAlgebra.degreePart k ι) d
    (CompletedChordAlgebra.glue k (fun a => (a, 0)) u₀ Z) = y
  set o₂ : Fin (m + 1) → List ι := Fin.cases (o₀ 0) fun _ => []
  have hzero : ∀ i, comp₀ i = 0 := fun i => Subsingleton.elim _ _
  have ho₂ : ∀ i, i ∈ o₂ ((fun _ => (0 : Fin (m + 1))) i) := ho₀
  have hid : ChordAlgebra.glue k (fun a : ι => (a, 0)) (fun _ => false) y = y := by
    show ChordAlgebra.glue k (fun a => (id a, 0)) (fun _ => false) y = y
    rw [← ChordAlgebra.pull_eq_glue_of_injective (e := id) (f := some) (fun a i => by
      rw [Option.some.injEq]; exact ⟨fun h => h.symm, fun h => h.symm⟩), ChordAlgebra.pull_some]
    rfl
  rw [ChordAlgebra.pull_eq_glue_of_injective hf,
    ChordAlgebra.closures_glue (R := k) (comp := fun _ : ι => (0 : Fin (m + 1))) (o := o₂) ho₂ ho
      (fun a b e => hφ (Prod.mk.inj e).1) (fun _ => false) hcomp (fun a b _ hlt => by
        refine Or.inl ?_
        have key : ∀ a, ((o₀ 0).map φ).idxOf (φ a) = (o₀ 0).idxOf a := fun a => by
          have ha := List.idxOf_lt_length_of_mem (ho₀ a)
          have h := (hnd.map hφ).idxOf_getElem ((o₀ 0).idxOf a) (by simpa using ha)
          simpa using h
        show (o 0).idxOf (φ a) < (o 0).idxOf (φ b)
        rw [h0, key, key]
        exact hlt), hid]
  have hc₂ : IsCutting o₂ := by
    refine ⟨fun s => ?_, fun s s' hss => ?_, fun t => ⟨0, ho₀ t⟩⟩
    · induction s using Fin.cases with
      | zero => exact hnd
      | succ s => exact List.nodup_nil
    · induction s using Fin.cases with
      | zero =>
        induction s' using Fin.cases with
        | zero => exact absurd rfl hss
        | succ s' => exact fun t _ ht => by simp [o₂] at ht
      | succ s => exact fun t ht => by simp [o₂] at ht
  have hc₀ : IsCutting o₀ :=
    ⟨fun s => by rw [Subsingleton.elim s 0]; exact hnd,
      fun s s' hss => absurd (Subsingleton.elim s s') hss, fun t => ⟨0, ho₀ t⟩⟩
  have hJ₀ : IsJoining (fun _ : ι => SiteKind.interval) (fun _ : Fin 1 => SiteKind.circle) o₀ :=
    ⟨hc₀, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  have hJ₂ : IsJoining (fun _ : ι => SiteKind.interval) (fun _ : Fin (m + 1) => SiteKind.circle)
      o₂ := ⟨hc₂, fun _ => Or.inr ⟨fun _ _ => rfl, Or.inr rfl⟩⟩
  rw [circleClass_closures hc₂ ho₂ hJ₂,
    circleClass_closures hc₀ (fun i => by rw [hzero]; exact ho₀ i) hJ₀]
  induction strandClass k (fun _ : ι => SiteKind.interval) (fun _ => Or.inl rfl) y using
    TangleSpace.induction_on with
  | h0 => simp
  | hof T =>
    have hcov : ∀ l, ∃ t : Fin 1, l ∈ (T.join o₂ hc₂).legs ((fun _ => (0 : Fin (m + 1))) t) :=
      fun l => by
        obtain ⟨s, hs⟩ := (T.join o₂ hc₂).legs_cover l
        induction s using Fin.cases with
        | zero => exact ⟨0, hs⟩
        | succ s =>
          obtain ⟨t, ht, -⟩ := List.mem_flatMap.1 hs
          simp [o₂] at ht
    rw [TangleSpace.join_of, TangleSpace.join_of]
    refine (TangleSpace.restrictSites_of ..).trans ((dif_pos hcov).trans ?_)
    refine TangleSpace.of_iso (TangleDiagram.Iso.of_same (V := T.V) (L := T.L) rfl (fun s => ?_) ..)
    change (o₂ 0).flatMap T.legs = (o₀ s).flatMap T.legs
    rw [Subsingleton.elim s 0]
    rfl
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]

end skip

/-- A map that keeps parities and pairs keeps partners. -/
theorem KeepsPairs.partner {n n' : ℕ} {ψ : Fin (2 * n) → Fin (2 * n')} (hψ : KeepsPairs ψ)
    (a : Fin (2 * n)) :
    ψ (StrandChord.Plat.partner a) = StrandChord.Plat.partner (ψ a) := by
  have hv : ∀ {N : ℕ} (x : Fin (2 * N)), (StrandChord.Plat.partner x).val =
      if x.val % 2 = 0 then 2 * (x.val / 2) + 1 else 2 * (x.val / 2) := fun x => by
    unfold StrandChord.Plat.partner
    split_ifs <;> simp
  refine Fin.ext ?_
  have h1 := hψ.parity (StrandChord.Plat.partner a)
  have h2 := hψ.pair (StrandChord.Plat.partner a) a (by rw [hv]; split_ifs <;> omega)
  rw [hv] at h1
  have h3 := hψ.parity a
  rw [hv]
  split_ifs at h1 ⊢ <;> omega

/-- **The order along a curve is kept.**  A pair of one-to-one maps that keep parities and pairs
and fit two plats takes the list of a curve to the list of the curve through the image of its
base pair. -/
theorem order_eq_map_of_fits {n n' k k' : ℕ} {τ : Equiv.Perm (Fin (2 * n))}
    (hτ : ∀ a, (τ a).val % 2 = a.val % 2) {τ' : Equiv.Perm (Fin (2 * n'))}
    {φ ψ : Fin (2 * n) → Fin (2 * n')} (hψ : ψ.Injective) (hkφ : KeepsPairs φ)
    (hkψ : KeepsPairs ψ) (hcomm : ∀ y, τ' (ψ y) = φ (τ y)) {f : Fin k → Fin n}
    {f' : Fin k' → Fin n'} {i : Fin k} {i' : Fin k'}
    (hf : f' i' = StrandChord.Plat.slot (ψ (StrandChord.Plat.even (f i)))) :
    StrandChord.Plat.order τ' f' i' = (StrandChord.Plat.order τ f i).map φ := by
  set g : Fin n → Fin n' := fun j => StrandChord.Plat.slot (ψ (StrandChord.Plat.even j)) with hg
  have heven : ∀ j, StrandChord.Plat.even (g j) = ψ (StrandChord.Plat.even j) := fun j =>
    StrandChord.Plat.even_slot (by rw [hkψ.parity]; simp)
  have hodd : ∀ j, StrandChord.Plat.odd (g j) = ψ (StrandChord.Plat.odd j) := fun j => by
    rw [← StrandChord.Plat.partner_even, heven, ← hkψ.partner, StrandChord.Plat.partner_even]
  have hginj : g.Injective := fun a c e => StrandChord.Plat.even_injective (hψ (by
    rw [← heven, ← heven, e]))
  have hrho : Function.Semiconj g (StrandChord.Plat.rho τ) (StrandChord.Plat.rho τ') := fun j => by
    have e : τ' (StrandChord.Plat.odd (g (StrandChord.Plat.rho τ j))) =
        StrandChord.Plat.partner (τ' (StrandChord.Plat.even (g j))) := by
      rw [hodd, hcomm, StrandChord.Plat.apply_odd_rho hτ, hkφ.partner, heven, hcomm]
    conv_rhs => rw [StrandChord.Plat.rho, ← e, Equiv.symm_apply_apply, StrandChord.Plat.slot_odd]
  have hper : StrandChord.Plat.period τ' f' i' = StrandChord.Plat.period τ f i := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun N => ?_
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt, hf,
      ← (hrho.iterate_right N).eq (f i)]
    exact hginj.eq_iff
  have hit : ∀ N j, List.iterate (StrandChord.Plat.rho τ') (g j) N =
      (List.iterate (StrandChord.Plat.rho τ) j N).map g := by
    intro N
    induction N with
    | zero => intro j; rfl
    | succ N ih => intro j; rw [List.iterate, List.iterate, List.map_cons, ← hrho.eq, ih]
  rw [StrandChord.Plat.order, StrandChord.Plat.order, StrandChord.Plat.edgeOrder,
    StrandChord.Plat.edgeOrder, hper, show f' i' = g (f i) from hf, hit, List.flatMap_map,
    List.map_flatMap, List.map_flatMap, List.map_flatMap]
  refine congrArg (fun F => List.flatMap F _) (funext fun j => ?_)
  simp only [List.map_cons, List.map_nil, ← hrho.eq, heven, hodd, hcomm]

/-- The exponent of a changed level is not zero, and its crossing is at the place of the pair. -/
theorem switchExponent_ne_zero_iff (D : ParenthesizedDiagram 1) (b : ℕ → Bool) (j : ℕ) :
    (switchExponent D (b j) j ≠ 0 ↔ ∃ i, switchedPlace D b j = some i) ∧
      ∀ i, switchedPlace D b j = some i → crossingPlace D j = i := by
  unfold switchedPlace switchExponent crossingPlace
  cases hg : D.levels[j]? with
  | none => simp
  | some l =>
    cases l with
    | @crossing pos t i hi =>
      by_cases h : b j = pos
      · simp [changedPlace, h]
      · cases pos <;> simp_all [changedPlace]
    | cap t i => simp [changedPlace]
    | cup t i => simp [changedPlace]
    | move rev t i A B C => simp [changedPlace]

/-- The two sides of a ring at the cut below its maximum, and the edges of its other points. -/
theorem exists_ringSides {D : ParenthesizedDiagram 1} {b : ℕ → Bool} {k' : ℕ}
    {D' : ParenthesizedDiagram k'} (hl : D'.levels = ringedLevels D b) {j i : ℕ}
    (hj : j < D.levels.length) (hsw : switchedPlace D b j = some i) :
    ∃ s₂ s₃ : D'.Strand, s₂.1 = (ringOffset D b j + 1, i + 2) ∧
      s₃.1 = (ringOffset D b j + 1, i + 3) ∧ D'.isUp s₃.1 = !D'.isUp s₂.1 ∧
      (∀ z, D'.componentOf z = D'.componentOf s₂ ↔ IsRingPoint (ringOffset D b j) i z.1) ∧
      D'.componentOf s₃ = D'.componentOf s₂ ∧
      ∀ z : D'.Strand, IsRingPoint (ringOffset D b j) i z.1 →
        D'.edge z = D'.edge s₂ ∨ D'.edge z = D'.edge s₃ := by
  obtain ⟨t, i', hi, pos, hlev, hsw', he⟩ | ⟨hnone, -⟩ := ringedShapes_cases D b hj
  swap
  · simp [hnone] at hsw
  obtain rfl : i' = i := Option.some.inj (hsw'.symm.trans hsw)
  obtain ⟨pre, post, hpre, hdec⟩ := exists_ringedLevels_eq D b hj
  rw [he, List.append_assoc, ← hl] at hdec
  rw [← hpre]
  have h14 : (ringPairShapes t i' hi).length = 14 := rfl
  have hlen : pre.length + 15 ≤ D'.levels.length := by
    rw [hdec]; simp [h14]; omega
  have hget : ∀ c, c < 14 → ∀ h : pre.length + c < D'.levels.length,
      ∃ h' : c < (ringPairShapes t i' hi).length,
        D'.levels[pre.length + c] = (ringPairShapes t i' hi)[c] := by
    intro c hc h
    refine ⟨by omega, ?_⟩
    simp only [hdec]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
    simp
  have hw := Level.Shape.cutWidth_eq (ls := D'.levels) (j := pre.length + 1) (by omega)
  rw [(hget 1 (by omega) (by omega)).2,
    length_above_ringPairShapes t i' hi 1 (by omega) Nat.one_pos] at hw
  obtain ⟨s₂, hs₂⟩ : ∃ s : D'.Strand, s.1 = (pre.length + 1, i' + 2) :=
    ⟨⟨_, D'.mem_cutPoints_iff.2 ⟨by show _ < _; omega, by show _ < _; rw [hw]; omega⟩⟩, rfl⟩
  obtain ⟨s₃, hs₃⟩ : ∃ s : D'.Strand, s.1 = (pre.length + 1, i' + 3) :=
    ⟨⟨_, D'.mem_cutPoints_iff.2 ⟨by show _ < _; omega, by show _ < _; rw [hw]; omega⟩⟩, rfl⟩
  have hiff : ∀ z, D'.componentOf z = D'.componentOf s₂ ↔ IsRingPoint pre.length i' z.1 :=
    fun z => componentOf_eq_iff_ringPair D' hdec hs₂ z
  refine ⟨s₂, s₃, hs₂, hs₃, ?_, hiff,
    (hiff s₃).2 ⟨by rw [hs₃]; simp, by rw [hs₃]; simp, Or.inr (by rw [hs₃])⟩, ?_⟩
  · obtain ⟨T, hT, S₁, S₂, h₁, h₂, M, -, -, -, -, e⟩ := ringPairShapes_eq t i' hi
    obtain ⟨_, h0⟩ := hget 0 (by omega) (by omega)
    simp only [Nat.add_zero, e, List.getElem_cons_zero] at h0
    rw [hs₂, hs₃]
    exact isUp_ne_of_isCapEnd D' (j := pre.length) (by omega) (by simp [h0, IsCapEnd])
      (by simp [h0, IsCapEnd]) (by omega)
  · rintro z ⟨h1, h2, h3⟩
    have hthru : ∀ c (hc : c < z.1.1), pre.length + 1 ≤ c →
        (¬ (D'.levels[c]'(by omega)).IsCupEnd (i' + ringPairLeft (c - pre.length)) ∧
          (D'.levels[c]'(by omega)).thru (i' + ringPairLeft (c - pre.length)) =
            i' + ringPairLeft (c + 1 - pre.length)) ∧
        (¬ (D'.levels[c]'(by omega)).IsCupEnd (i' + 3) ∧
          (D'.levels[c]'(by omega)).thru (i' + 3) = i' + 3) := by
      intro c hc hc1
      obtain ⟨n, rfl⟩ : ∃ n, c = pre.length + n := ⟨c - pre.length, by omega⟩
      rw [(hget n (by omega) (by omega)).2, Nat.add_sub_cancel_left,
        show pre.length + n + 1 - pre.length = n + 1 by omega]
      exact thru_ringPairShapes t i' hi n (by omega) (by omega) (by omega)
    have hb : z.1.1 < D'.levels.length := (D'.mem_cutPoints_iff.1 z.2).1
    rcases h3 with h3 | h3
    · obtain ⟨v, hv, hev⟩ := exists_edge_eq_of_thru D'
        (fun c => i' + ringPairLeft (c - pre.length)) (a := pre.length + 1) h1 hb
        (fun c hc hc1 => (hthru c hc hc1).1) (s := s₂) (by simp [hs₂, ringPairLeft])
      exact Or.inl (by rw [← hev, show z = v from Subtype.ext (by rw [hv, ← h3])])
    · obtain ⟨v, hv, hev⟩ := exists_edge_eq_of_thru D'
        (fun _ => i' + 3) (a := pre.length + 1) h1 hb
        (fun c hc hc1 => (hthru c hc hc1).2) (s := s₃) hs₃
      exact Or.inr (by rw [← hev, show z = v from Subtype.ext (by rw [hv, ← h3])])

/-- No point lies below a diagram. -/
theorem getD_dirs_length_levels {k : ℕ} (G : ParenthesizedDiagram (k + 1)) :
    G.dirs.getD G.levels.length [] = [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (G.walk_ne_nil 0)
  have hpos := (G.mem_cutPoints_iff.1 (G.mem_cutPoints_of_mem_walk hx)).1
  have hlast : G.levels.length - 1 < G.levels.length := by omega
  have hb := (Level.Shape.dirs_of_orientedRow (G.oriented hlast)).2.1
  rw [Nat.sub_add_cancel (Nat.one_le_of_lt hpos)] at hb
  refine List.eq_nil_of_length_eq_zero (hb.trans ?_)
  have hc := G.chained.below_eq hlast
  rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hpos), Level.Shape.cutWidth_of_le le_rfl] at hc

/-- A band on the pair under a ring, seen on the edges with rings. -/
theorem bind_band_eq {N N' : ℕ} {φ : Fin N → Fin N'} (hφ : φ.Injective) {e : Fin 4 → Fin N'}
    (he : e.Injective) {e₀ : Fin 2 → Fin N} (he₀ : e₀.Injective) (h0 : φ (e₀ 0) = e 0)
    (h1 : φ (e₀ 1) = e 1) (h2 : e 2 ∉ Set.range φ) (h3 : e 3 ∉ Set.range φ) (s : Fin N') :
    ((partialInv φ s).bind fun a => (partialInv e₀ a).bind fun _ => some (0 : Fin 1)) =
      (partialInv e s).bind ![some 0, some 0, none, none] := by
  rcases hs : partialInv φ s with _ | a
  · rw [partialInv_eq_none hφ] at hs
    rcases hs' : partialInv e s with _ | r
    · rfl
    · rw [partialInv_eq_some he] at hs'
      subst hs'
      fin_cases r
      · exact absurd ⟨_, h0⟩ hs
      · exact absurd ⟨_, h1⟩ hs
      · rfl
      · rfl
  · rw [partialInv_eq_some hφ] at hs
    subst hs
    rcases hs' : partialInv e₀ a with _ | r
    · rcases hs'' : partialInv e (φ a) with _ | r
      · simp [hs']
      · rw [partialInv_eq_some he] at hs''
        rw [partialInv_eq_none he₀] at hs'
        fin_cases r
        · exact absurd ⟨0, hφ (h0.trans hs'')⟩ hs'
        · exact absurd ⟨1, hφ (h1.trans hs'')⟩ hs'
        · exact absurd ⟨a, hs''.symm⟩ h2
        · exact absurd ⟨a, hs''.symm⟩ h3
    · rw [partialInv_eq_some he₀] at hs'
      subst hs'
      fin_cases r
      · simp [(partialInv_eq_some he).2 h0.symm, (partialInv_eq_some he₀).2 rfl]
      · simp [(partialInv_eq_some he).2 h1.symm, (partialInv_eq_some he₀).2 rfl]

variable {k : Type*} [Field k] [CharZero k] {Φ : CompletedChordAlgebra k (Fin 3)}

/-- **The edges of the diagram with rings.**  The map `φ` of the edges of the knot with other
kinds of crossings, the rings `e j` and the chords `w j`: both products, the components, and the
value of a series moved along `φ`. -/
theorem exists_insertedSteps (h : IsAssociator k Φ) (D : ParenthesizedDiagram 1) (b : ℕ → Bool)
    {D' : ParenthesizedDiagram ((switchedLevels D b).length + 1)}
    (hl : D'.levels = ringedLevels D b)
    (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)
    (hring : ∀ (a : Fin (switchedLevels D b).length) (i : ℕ),
      switchedPlace D b (switchedLevels D b)[(a : ℕ)] = some i → ∀ z : D'.Strand,
        D'.componentOf z = a.succ ↔
          IsRingPoint (ringOffset D b (switchedLevels D b)[(a : ℕ)]) i z.1)
    (hzero : ∀ z : D'.Strand, D'.componentOf z = 0 ↔
      ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
        ¬ IsRingPoint (ringOffset D b j) i z.1)
    (hside : ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
      D'.isUp (ringOffset D b j + 1, i + 2) = false)
    (p₀ : Fin 1 → (withPos D b).Strand) (hp₀ : ∀ c, (withPos D b).componentOf (p₀ c) = c) :
    ∃ (φ : Fin (2 * (withPos D b).maxima) → Fin (2 * D'.maxima))
      (w : ℕ → (CompletedChordAlgebra k (Fin (2 * (withPos D b).maxima)))ˣ)
      (e : ℕ → Fin 4 → Fin (2 * D'.maxima))
      (p : Fin ((switchedLevels D b).length + 1) → D'.Strand)
      (hp : ∀ c, D'.componentOf (p c) = c),
      φ.Injective ∧ (∀ x, StrandChord.Plat.isUp (φ x) = StrandChord.Plat.isUp x) ∧
      (∀ x, (D'.isBase_pairBelow p hp).comp (φ x) = 0) ∧
      (∀ (a : Fin (switchedLevels D b).length) (s : Fin (2 * D'.maxima)),
        (D'.isBase_pairBelow p hp).comp s = a.succ ↔
          s = e (switchedLevels D b)[(a : ℕ)] 2 ∨ s = e (switchedLevels D b)[(a : ℕ)] 3) ∧
      (∀ j < D.levels.length, switchExponent D (b j) j ≠ 0 →
        (e j).Injective ∧ (D'.isBase_pairBelow p hp).comp (e j 0) = 0 ∧
          (D'.isBase_pairBelow p hp).comp (e j 1) = 0 ∧
          StrandChord.Plat.isUp (e j 2) = false ∧ StrandChord.Plat.isUp (e j 3) = true) ∧
      (steps h (2 * D'.maxima) D'.levels D'.dirs 0).left =
        ((List.range D.levels.length).map fun j =>
          (if switchExponent D (b j) j ≠ 0 then
            pullU k (fun s => (partialInv (e j) s).bind ![some 0, some 0, some 1, some 2])
              (ringElement h true)
          else 1) * pullU k (partialInv φ) (w j)).prod ∧
      pullU k (partialInv φ) (decoratedSteps h (2 * (withPos D b).maxima)
          (switchBands k _ D b) (withPos D b).dirs 0).left =
        ((List.range D.levels.length).map fun j =>
          (if switchExponent D (b j) j ≠ 0 then
            pullU k (fun s => (partialInv (e j) s).bind ![some 0, some 0, none, none])
              (rMatrix k (0 : Fin 1) 0 ^ switchExponent D (b j) j)
          else 1) * pullU k (partialInv φ) (w j)).prod ∧
      ∀ Z d, Jacobi.TangleSpace.restrictSites k (allCircles (Fin 1))
          (allCircles (Fin ((switchedLevels D b).length + 1)))
          (e := fun _ : Fin 1 => (0 : Fin ((switchedLevels D b).length + 1)))
          (fun a c _ => Subsingleton.elim a c) (fun _ => rfl)
          (edgesValue StrandChord.Plat.isUp (D'.isBase_pairBelow p hp).comp
            (StrandChord.Plat.order D'.platPerm fun c => D'.pairBelow (p c)) d
            (CompletedChordAlgebra.pull k (partialInv φ) Z)) =
        edgesValue StrandChord.Plat.isUp ((withPos D b).isBase_pairBelow p₀ hp₀).comp
          (StrandChord.Plat.order (withPos D b).platPerm
            fun c => (withPos D b).pairBelow (p₀ c)) d Z := by
  classical
  have hdirs : ∀ j ≤ D.levels.length,
      D'.dirs.getD (ringOffset D b j) [] = D.dirs.getD j [] := by
    intro j hj
    rcases hj.lt_or_eq with hj | rfl
    · exact List.map_injective_iff.2 (fun x y => by cases x <;> cases y <;> simp) (hsigns j hj)
    · rw [ringOffset_length, ← hl, getD_dirs_length_levels, getD_dirs_length_levels]
  obtain ⟨φ, ψ, hφ, hψ, -, hkφ, hkψ, hright, w, Y, X, hbig, hsmall, hnone, hsome⟩ :=
    exists_insertion h D.levels b (withPos D b).dirs D'.dirs 0 1
      (N := 2 * (withPos D b).maxima) (N' := 2 * D'.maxima) D.chained
      (by simp [ParenthesizedDiagram.maxima, levels_withPos D b, numCaps_mapIdx_withPos]; rfl)
      (by rw [maxima_withPos]; simp only [ParenthesizedDiagram.maxima, hl, ringedLevels]; omega)
      (fun j hj => by rw [dirs_withPos D b]; exact hdirs j hj)
  change ∀ j, (hj : j < D.levels.length) → _ at hnone
  rw [show (D.levels.mapIdx fun j l => ringedShapes (b j) l).flatten = D'.levels from hl.symm]
    at hright hbig hsome
  rw [← levels_withPos D b, right_steps_eq h, right_steps_eq h] at hright
  have hcomm : ∀ y, D'.platPerm (ψ y) = φ ((withPos D b).platPerm y) := hright
  have hsw : ∀ (j : ℕ) (hj : j < D.levels.length),
      changedPlace (b j) D.levels[j] = switchedPlace D b j := fun j hj => by
    simp [switchedPlace, List.getElem?_eq_getElem hj]
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ (D'.walk_ne_nil 0)
  set junk : Fin (2 * D'.maxima) := D'.edge ⟨x₀, D'.mem_cutPoints_of_mem_walk hx₀⟩
  have hex : ∀ j, ∃ e : Fin 4 → Fin (2 * D'.maxima), ∀ (hj : j < D.levels.length) (i : ℕ),
      switchedPlace D b j = some i → ∃ e₀ : Fin 2 → Fin (2 * (withPos D b).maxima),
        e.Injective ∧ e₀.Injective ∧ φ (e₀ 0) = e 0 ∧ φ (e₀ 1) = e 1 ∧
        e 2 ∉ Set.range φ ∧ e 3 ∉ Set.range φ ∧
        StrandChord.Plat.isUp (e 2) = false ∧ StrandChord.Plat.isUp (e 3) = true ∧
        (∀ z : D'.Strand, IsRingPoint (ringOffset D b j) i z.1 ↔
          D'.edge z = e 2 ∨ D'.edge z = e 3) ∧
        Y j = pullU k (partialInv e) (bandRing h) ∧
        ∀ z, X j z = pullU k (partialInv e₀) (pullU k (fun _ : Fin 2 => some 0) z) := by
    intro j
    by_cases hj : j < D.levels.length
    swap
    · exact ⟨fun _ => junk, fun h => absurd h hj⟩
    rcases hs : switchedPlace D b j with _ | i
    · exact ⟨fun _ => junk, fun _ i h => by simp at h⟩
    obtain ⟨e, e₀, he, he₀, h0, h1, h2, h3, hz, hY, hX⟩ :=
      hsome j hj i ((hsw j hj).trans hs)
    obtain ⟨s₂, s₃, hs₂, hs₃, hud, hcomp, hc₃, hedge⟩ := exists_ringSides hl hj hs
    have hedge' : ∀ (r : Fin 2) (s : D'.Strand), s.1 = (ringOffset D b j + 1, i + 2 + r.val) →
        D'.edge s = e ⟨2 + r.val, by omega⟩ := by
      intro r s hs'
      obtain ⟨z, hz1, hz2⟩ := hz r
      rw [← hz2, show z = D'.edgePlace s from Fin.ext (by
        simp only [ParenthesizedDiagram.edgePlace, hs', hz1, Nat.add_assoc]
        rfl)]
      simp only [ParenthesizedDiagram.edge, hs']
      rfl
    have he₂ : D'.edge s₂ = e 2 := hedge' 0 s₂ (by simpa using hs₂)
    have he₃ : D'.edge s₃ = e 3 := hedge' 1 s₃ (by simpa using hs₃)
    have hu₂ : StrandChord.Plat.isUp (e 2) = false := by
      rw [← he₂, ← D'.isUp_eq_isUp_edge, hs₂]
      exact hside j hj i hs
    refine ⟨e, fun _ i' hi' => ?_⟩
    obtain rfl := Option.some.inj hi'
    refine ⟨e₀, he, he₀, h0, h1, h2, h3, hu₂, ?_, fun z => ⟨fun hzr => ?_, ?_⟩, hY, hX⟩
    · rw [← he₃, ← D'.isUp_eq_isUp_edge, hud, D'.isUp_eq_isUp_edge, he₂, hu₂]
      rfl
    · rw [← he₂, ← he₃]
      exact hedge z hzr
    · rintro (hze | hze)
      · exact (hcomp z).1 (D'.componentOf_eq_of_edge_eq (hze.trans he₂.symm))
      · exact (hcomp z).1 ((D'.componentOf_eq_of_edge_eq (hze.trans he₃.symm)).trans hc₃)
  choose e hfacts using hex
  -- edges in the image of the knot lie on the component `0`
  have himage : ∀ z : D'.Strand, D'.edge z ∈ Set.range φ → D'.componentOf z = 0 := by
    refine fun z hz => (hzero z).2 fun j hj i hi hzr => ?_
    obtain ⟨e₀, -, -, -, -, h2, h3, -, -, hiff, -⟩ := hfacts j hj i hi
    rcases (hiff z).1 hzr with hze | hze
    · exact h2 (hze ▸ hz)
    · exact h3 (hze ▸ hz)
  obtain ⟨z₀, hz₀⟩ := D'.exists_edge_eq
    (φ ((withPos D b).platPerm (StrandChord.Plat.even ((withPos D b).pairBelow (p₀ 0)))))
  choose r hr using fun c => List.exists_mem_of_ne_nil _ (D'.walk_ne_nil c)
  obtain ⟨p, hp, hp0⟩ : ∃ p : Fin ((switchedLevels D b).length + 1) → D'.Strand,
      (∀ c, D'.componentOf (p c) = c) ∧ p 0 = z₀ := by
    refine ⟨Fin.cases z₀ fun a => ⟨r a.succ, D'.mem_cutPoints_of_mem_walk (hr a.succ)⟩,
      fun c => ?_, rfl⟩
    induction c using Fin.cases with
    | zero => exact himage _ ⟨_, hz₀.symm⟩
    | succ a => exact (D'.componentOf_eq_iff _ _).2 (hr a.succ)
  set hb := D'.isBase_pairBelow p hp
  have hcomp : ∀ x, hb.comp (φ x) = 0 := fun x => by
    obtain ⟨z, hz⟩ := D'.exists_edge_eq (φ x)
    rw [← hz, D'.comp_edge p hp]
    exact himage z ⟨x, hz.symm⟩
  have hchanged : ∀ j, switchExponent D (b j) j ≠ 0 → ∃ i, switchedPlace D b j = some i :=
    fun j => ((switchExponent_ne_zero_iff D b j).1).1
  have hunchanged : ∀ j (hj : j < D.levels.length), ¬ switchExponent D (b j) j ≠ 0 →
      Y j = 1 ∧ ∀ z, X j z = 1 := fun j hj hx => hnone j hj (by
    rw [hsw j hj]
    by_contra hn
    exact hx ((switchExponent_ne_zero_iff D b j).1.2 (Option.ne_none_iff_exists'.1 hn)))
  refine ⟨φ, w, e, p, hp, hφ, fun x => ?_, hcomp, fun a s => ?_, fun j hj hx => ?_, ?_, ?_,
    fun Z d => ?_⟩
  · simp only [StrandChord.Plat.isUp, hkφ.parity]
  · obtain ⟨h1, h2⟩ : (switchedLevels D b)[(a : ℕ)] ∈ List.range D.levels.length ∧
        (switchedPlace D b (switchedLevels D b)[(a : ℕ)]).isSome = true :=
      List.mem_filter.1 (List.getElem_mem (l := switchedLevels D b) a.2)
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨e₀, -, -, -, -, -, -, -, -, hiff, -⟩ := hfacts _ (List.mem_range.1 h1) i hi
    obtain ⟨z, rfl⟩ := D'.exists_edge_eq s
    rw [D'.comp_edge p hp, hring a i hi, hiff]
  · obtain ⟨i, hi⟩ := hchanged j hx
    obtain ⟨e₀, he, -, h0, h1, -, -, hu2, hu3, -⟩ := hfacts j hj i hi
    exact ⟨he, h0 ▸ hcomp _, h1 ▸ hcomp _, hu2, hu3⟩
  · rw [hbig]
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    rw [List.mem_range] at hj
    congr 1
    split_ifs with hx
    · obtain ⟨i, hi⟩ := hchanged j hx
      obtain ⟨e₀, -, -, -, -, -, -, -, -, -, hY, -⟩ := hfacts j hj i hi
      rw [hY, bandRing, pullU_pullU]
    · exact (hunchanged j hj (not_not.2 (not_not.1 hx))).1
  · have hlist : switchBands k (2 * (withPos D b).maxima) D b =
        D.levels.mapIdx fun j l => (shapeWithPos (b j) l, bandAbove _ (b j) l
          (rMatrix k (0 : Fin 1) 0 ^ switchExponent D (b j) j)) := by
      rw [switchBands_eq]
      refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_mapIdx, Fin.cast_mk]
      refine congrArg (Prod.mk _) (funext fun d => ?_)
      rw [bandAbove, hsw]
      split_ifs with hx
      · obtain ⟨i, hi⟩ := hchanged j hx
        rw [hi, (switchExponent_ne_zero_iff D b j).2 i hi]
        rfl
      · rw [Option.not_isSome_iff_eq_none.1 fun hs => hx ((switchExponent_ne_zero_iff D b j).1.2
          (Option.isSome_iff_exists.1 hs))]
        rfl
    rw [hlist, hsmall fun j => rMatrix k (0 : Fin 1) 0 ^ switchExponent D (b j) j,
      map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    rw [List.mem_range] at hj
    rw [Function.comp_apply, map_mul]
    congr 1
    split_ifs with hx
    · obtain ⟨i, hi⟩ := hchanged j hx
      obtain ⟨e₀, he, he₀, h0, h1, h2, h3, -, -, -, -, hX⟩ := hfacts j hj i hi
      rw [hX, pullU_pullU, pullU_pullU]
      exact congrArg (fun f => pullU k f _) (funext fun s =>
        (Option.bind_assoc _ _ _).trans (bind_band_eq hφ he he₀ h0 h1 h2 h3 s))
    · rw [(hunchanged j hj hx).2, map_one]
  · refine restrictSites_edgesValue_pull hφ (fun x => ?_) (fun x => ?_)
      (((withPos D b).isBase_pairBelow p₀ hp₀).nodup_order 0) (fun y => ?_) hcomp ?_ Z d
    · simp only [StrandChord.Plat.isUp, hkφ.parity]
    · exact (((withPos D b).isBase_pairBelow p₀ hp₀).mem_order_iff x 0).2 (Subsingleton.elim _ _)
    · exact (hb.mem_order_iff y _).2 rfl
    · refine order_eq_map_of_fits (withPos D b).platPerm_mod_two hψ hkφ hkψ hcomm ?_
      simp only [hp0, ParenthesizedDiagram.pairBelow]
      rw [hz₀, ← hcomm, Equiv.symm_apply_apply]
      rfl

end SkeinStructure.LoopExpansion

end
