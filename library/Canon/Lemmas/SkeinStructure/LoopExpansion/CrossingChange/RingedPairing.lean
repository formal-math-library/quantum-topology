/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.BandRing
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.InsertedValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedCounts
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SwitchedPlat

/-!
# A knot as an unknot with rings paired

Let a diagram have, above every changed crossing of a knot diagram, a ring round the pair of
its strands.  If the element of a ring is the kernel up to rotations, the value at framing zero
of the diagram with rings, paired at the rings with weights half the exponents of the switches,
is that of the knot diagram.

## Main results

* `SkeinStructure.LoopExpansion.edgesValue_switchBands_mul_bead`: the knot from the changed levels.
* `SkeinStructure.LoopExpansion.circlesPairing_ringedDiagram`: the diagram with rings paired.
-/

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion Kontsevich
open Function (partialInv)

noncomputable section

namespace SkeinStructure.LoopExpansion

section support

variable {k : Type*} [CommRing k] {ι κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [DecidableEq η] {m : ℕ} {comp : ι → Fin (m + 1)}

omit [Fintype κ] [DecidableEq κ] in
/-- A series on some pieces stays off a component that none of these pieces meets. -/
theorem supportedOn_pull_bind_partialInv {E : κ → ι} {f : ι → Option κ}
    (hf : Function.IsPartialInv E f) (g : κ → Option η) (Z : CompletedChordAlgebra k η)
    {x : Fin (m + 1)} (hE : ∀ t, comp (E t) ≠ x) :
    CompletedChordAlgebra.SupportedOn k {s | comp s ≠ x}
      (CompletedChordAlgebra.pull k (fun s => (f s).bind g) Z) :=
  (CompletedChordAlgebra.supportedOn_pull _ _).mono fun s hs => by
    rcases ht : f s with _ | t
    · exact absurd (show (f s).bind g = none by rw [ht]; rfl) hs
    · obtain rfl := (hf t s).1 ht
      exact hE t

omit [Fintype κ] in
/-- The factors off the rings stay off the rings. -/
theorem supportedOn_of_mem_factors {φ : κ → ι} {f : ι → Option κ}
    (hf : Function.IsPartialInv φ f) (hφ : ∀ a, comp (φ a) = 0) {n : ℕ}
    {w : ℕ → (CompletedChordAlgebra k κ)ˣ}
    {L : List (CompletedChordAlgebra k ι ⊕ Fin m)}
    (hL : ∀ y, Sum.inl y ∈ L →
      y = 1 ∨ ∃ j < n, y = CompletedChordAlgebra.pull k f (w j).val)
    {y : CompletedChordAlgebra k ι} (hy : Sum.inl y ∈ L) (i : Fin m) :
    CompletedChordAlgebra.SupportedOn k {s | comp s ≠ i.succ} y := by
  rcases hL y hy with rfl | ⟨j, -, rfl⟩
  · rw [← map_one (CompletedChordAlgebra.pull k fun _ => (none : Option κ))]
    exact (CompletedChordAlgebra.supportedOn_pull _ _).mono fun s h => absurd rfl h
  · refine (CompletedChordAlgebra.supportedOn_pull _ _).mono fun s hs => ?_
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hs
    rw [← (hf a s).1 ha]
    exact fun h => Fin.succ_ne_zero i (h.symm.trans (hφ a))

/-- The orders along the closed curves of a plat cut its edges. -/
theorem isCutting_order {n l : ℕ} {τ : Equiv.Perm (Fin (2 * n))} {f : Fin l → Fin n}
    (hf : StrandChord.Plat.IsBase τ f) : Jacobi.IsCutting (StrandChord.Plat.order τ f) :=
  ⟨hf.nodup_order, fun c c' hcc t ht ht' => hcc (((hf.mem_order_iff t c).1 ht).symm.trans
    ((hf.mem_order_iff t c').1 ht')), fun t => ⟨_, (hf.mem_order_iff t _).2 rfl⟩⟩

end support

variable {k : Type*} [Field k] [CharZero k] {Φ : CompletedChordAlgebra k (Fin 3)}
  {D : ParenthesizedDiagram 1} {b : ℕ → Bool}

/-- The changed levels with bands and one bead of the right closure give the value at framing
zero of the knot. -/
theorem edgesValue_switchBands_mul_bead (hΦ : IsAssociator k Φ)
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1))
    (p₀ : Fin 1 → (withPos D b).Strand) (hp₀ : ∀ c, (withPos D b).componentOf (p₀ c) = c)
    {q : Fin (2 * (withPos D b).maxima)} (hq : StrandChord.Plat.isUp q = false)
    {β : CompletedChordAlgebra k (Fin 1)}
    (hβ : circleClosure k β =
      framingSeries k (algebraMap ℚ k (-((withPos D b).selfWrithe 0 : ℚ) / 2)) *
        Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ D.numMaxima 0) (d : ℕ) :
    edgesValue StrandChord.Plat.isUp ((withPos D b).isBase_pairBelow p₀ hp₀).comp
        (StrandChord.Plat.order (withPos D b).platPerm fun c => (withPos D b).pairBelow (p₀ c)) d
        ((decoratedSteps hΦ (2 * (withPos D b).maxima) (switchBands k _ D b)
            (withPos D b).dirs 0).left.val * CompletedChordAlgebra.pull k (beadOn q) β) =
      circleClass k 1 (zeroFramedValue D Φ d : ChordDiagram.Space k 1) := by
  obtain ⟨y, -, hy, hval⟩ := exists_beads_zeroFramedValue_switched_withPos D hΦ b hopp p₀ hp₀ hq
  set hb₀ := (withPos D b).isBase_pairBelow p₀ hp₀
  obtain ⟨G, hG⟩ := ChordAlgebra.exists_series_closures k hb₀.comp
    (StrandChord.Plat.order (withPos D b).platPerm fun c => (withPos D b).pairBelow (p₀ c))
    (CompletedChordAlgebra.glue k (fun a => (a, 0)) StrandChord.Plat.isUp
      (decoratedSteps hΦ (2 * (withPos D b).maxima) (switchBands k _ D b)
        (withPos D b).dirs 0).left.val)
  have hbead : CompletedChordAlgebra.pull k (beadOn q) β =
      beads (k := 1) (fun _ => q) fun _ => β := by simp [beads, List.finRange_succ]
  have key := fun z => edgesValue_mul_beads hb₀.mem_order_iff hb₀.nodup_order
    (s := fun _ : Fin 1 => q) (fun _ => Subsingleton.elim _ _) (fun _ => hq) (fun _ => z) _ G hG d
  rw [hbead, key, hβ, ← hy, ← key y, hval]
  rfl

/-- The chords of the levels as a product of elements. -/
theorem val_prod_ite_mul {A : Type*} [Monoid A] (l : List ℕ) (c : ℕ → Bool) (Y : ℕ → Aˣ)
    (W : ℕ → Aˣ) : ((l.map fun j => (if c j then Y j else 1) * W j).prod : Aˣ).val =
      (l.map fun j => (if c j then (Y j).val else 1) * (W j).val).prod := by
  rw [← Units.coeHom_apply, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j _ => ?_)
  by_cases h : c j <;> simp [h]

/-- **The diagram with rings paired.**  Paired at the rings with half the exponents of the switches,
the value at framing zero of the diagram with rings is that of the knot diagram. -/
theorem circlesPairing_ringedDiagram (hΦ : IsAssociator k Φ)
    (hkernel : ∀ β, circleClosure k β = Ring.inverse (ParenthesizedDiagram.humpValue Φ) → ∀ d,
      ringClass (component (ChordAlgebra.degreePart k (Fin 3)) d
          ((ringElement hΦ true).val * CompletedChordAlgebra.pull k (beadOn 1) β)) -
        colourToStrand (component (Jacobi.TangleSpace.degreePart k (besideColour (Fin 1))) d
          (Jacobi.TangleSpace.kernel k (besideColour (Fin 1)) (some 0) none
            (Option.some_ne_none 0) (besideColour_none (Fin 1)))) ∈
          rotationDefects k
            (fun _ : Option (Fin 1) => Jacobi.SiteKind.interval) none)
    (hopp : ∀ (j : ℕ) (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j]? = some (.crossing pos t i (hi := hi)) → D.isUp (j, i) ≠ D.isUp (j, i + 1))
    {D' : ParenthesizedDiagram ((switchedLevels D b).length + 1)}
    (hl : D'.levels = ringedLevels D b)
    (hsigns : ∀ j < D.levels.length, D'.signs (ringOffset D b j) = D.signs j)
    (hrings : ∀ (a : Fin (switchedLevels D b).length) (i : ℕ),
      switchedPlace D b (switchedLevels D b)[(a : ℕ)] = some i → ∀ z : D'.Strand,
        D'.componentOf z = a.succ ↔
          IsRingPoint (ringOffset D b (switchedLevels D b)[(a : ℕ)]) i z.1)
    (hzero : ∀ z : D'.Strand, D'.componentOf z = 0 ↔
      ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
        ¬ IsRingPoint (ringOffset D b j) i z.1)
    (hside : ∀ j < D.levels.length, ∀ i, switchedPlace D b j = some i →
      D'.isUp (ringOffset D b j + 1, i + 2) = false)
    {N d : ℕ} (hN : d ≤ N) :
    circlesPairing (fun i : Fin (switchedLevels D b).length =>
        algebraMap ℚ k ((switchExponent D (b (switchedLevels D b)[(i : ℕ)])
          (switchedLevels D b)[(i : ℕ)] : ℚ) / 2))
      N d (fun e => circleClass k ((switchedLevels D b).length + 1)
        (zeroFramedValue D' Φ e : ChordDiagram.Space k ((switchedLevels D b).length + 1))) =
      circleClass k 1 (zeroFramedValue D Φ d : ChordDiagram.Space k 1) := by
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ ((withPos D b).walk_ne_nil 0)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Fin 1 → (withPos D b).Strand,
      ∀ c, (withPos D b).componentOf (p₀ c) = c :=
    ⟨fun _ => ⟨x₀, (withPos D b).mem_cutPoints_of_mem_walk hx₀⟩, fun _ => Subsingleton.elim _ _⟩
  obtain ⟨φ, w, e, p, hp, hφ, hφu, hφc, hec, hedge, hbig, hsmall, hskip⟩ :=
    exists_insertedSteps hΦ D b hl hsigns hrings hzero hside p₀ hp₀
  obtain ⟨s₀, -, hs₀⟩ := exists_downward_edge (withPos D b) p₀ hp₀
  have hiff : ∀ j, switchExponent D (b j) j ≠ 0 ↔ (switchedPlace D b j).isSome = true := fun j =>
    (switchExponent_ne_zero_iff D b j).1.trans Option.isSome_iff_exists.symm
  have hE : ∀ i : Fin (switchedLevels D b).length, _ := fun i =>
    hedge (switchedLevels D b)[(i : ℕ)]
      (List.mem_range.1 (List.mem_filter.1 (List.getElem_mem (l := switchedLevels D b) i.2)).1)
      ((hiff _).2 (List.mem_filter.1 (List.getElem_mem (l := switchedLevels D b) i.2)).2)
  have hoff : ∀ i j : Fin (switchedLevels D b).length, i ≠ j → ∀ t,
      (D'.isBase_pairBelow p hp).comp (e (switchedLevels D b)[(j : ℕ)] t) ≠ i.succ := fun i j hij =>
    Fin.forall_fin_succ.2 ⟨fun h => Fin.succ_ne_zero i (h.symm.trans (hE j).2.1),
      Fin.forall_fin_succ.2 ⟨fun h => Fin.succ_ne_zero i (h.symm.trans (hE j).2.2.1),
        Fin.forall_fin_two.2
          ⟨fun h => hij (Fin.succ_injective _ (h.symm.trans ((hec j _).2 (Or.inl rfl)))),
            fun h => hij (Fin.succ_injective _ (h.symm.trans ((hec j _).2 (Or.inr rfl))))⟩⟩⟩
  simp only [hiff] at hbig hsmall
  obtain ⟨L, hL, hinl, hprod⟩ := exists_factorsProd_range D.levels.length
    (fun j => (switchedPlace D b j).isSome)
    fun j => CompletedChordAlgebra.pull k (partialInv φ) (w j).val
  refine circlesPairing_zeroFramedValue (ι₀ := Fin (2 * (withPos D b).maxima)) D' hΦ p hp
    (s₀ := s₀ 0) (e₀ := φ (s₀ 0)) (f := partialInv φ)
    (fun s => (partialInv_eq_some hφ).trans eq_comm) (hφc _) ((hφu _).trans (hs₀ 0))
    (fun i => e (switchedLevels D b)[(i : ℕ)] 2)
    (fun i => (hec i _).2 (Or.inl rfl)) (fun i => (hE i).2.2.2.1)
    (fun i => (writhe_ringedDiagram_succ hl hsigns hrings hopp i).1)
    (numMaxima_ringedDiagram_succ hl hrings) hL
    (Y := fun i => CompletedChordAlgebra.pull k
      (fun s => (partialInv (e (switchedLevels D b)[(i : ℕ)]) s).bind
        ![some 0, some 0, some 1, some 2]) (ringElement hΦ true).val)
    (T := fun i n => CompletedChordAlgebra.pull k
      (fun s => (partialInv (e (switchedLevels D b)[(i : ℕ)]) s).bind
        ![some 0, some 0, none, none])
      (CompletedChordAlgebra.ofDiagram k ((Diagram.chord (0 : Fin 1) 0) ^ n)))
    (fun y hy i => ?_) (fun i j hij => ?_) (fun i j hij n => ?_) ?_ (fun i β hβ => ?_) _
    (E := fun i => (pullU k (fun s => (partialInv (e (switchedLevels D b)[(i : ℕ)]) s).bind
        ![some 0, some 0, none, none])
      (rMatrix k 0 0 ^ switchExponent D (b (switchedLevels D b)[(i : ℕ)])
        (switchedLevels D b)[(i : ℕ)])).val)
    (fun i n d' hd => component_pull_ofDiagram_chord_pow_of_ne _ hd)
    (fun i d' => component_pullU_rMatrix_zpow _ _ d')
    (X := (decoratedSteps hΦ (2 * (withPos D b).maxima) (switchBands k _ D b)
      (withPos D b).dirs 0).left.val) ?_
    hskip (V := fun d => circleClass k 1 (zeroFramedValue D Φ d : ChordDiagram.Space k 1))
    (fun β d' hβ => ?_) hN
  · exact supportedOn_of_mem_factors hφ.isPartialInv hφc hinl hy i
  · exact supportedOn_pull_bind_partialInv (hE j).1.isPartialInv _ _ (hoff i j hij)
  · exact supportedOn_pull_bind_partialInv (hE j).1.isPartialInv _ _ (hoff i j hij)
  · rw [hbig, val_prod_ite_mul]
    exact (hprod fun j => CompletedChordAlgebra.pull k
      (fun s => (partialInv (e j) s).bind ![some 0, some 0, some 1, some 2])
      (ringElement hΦ true).val).symm
  · exact isRingFactor_band (isCutting_order (D'.isBase_pairBelow p hp))
      (fun s => ((D'.isBase_pairBelow p hp).mem_order_iff s _).2 rfl) (hE i).1.isPartialInv
      (fun h => Fin.succ_ne_zero i (h.symm.trans (hE i).2.1))
      (fun h => Fin.succ_ne_zero i (h.symm.trans (hE i).2.2.1)) (hec i) (hE i).2.2.2.1
      (hE i).2.2.2.2 _ β (hkernel β hβ)
  · rw [← val_pullU, hsmall, val_prod_ite_mul]
    exact hprod fun j => (pullU k (fun s => (partialInv (e j) s).bind
      ![some 0, some 0, none, none]) (rMatrix k 0 0 ^ switchExponent D (b j) j)).val
  · rw [selfWrithe_ringedDiagram_zero hl hsigns hzero, numMaxima_ringedDiagram_zero hl hsigns
      hzero] at hβ
    exact edgesValue_switchBands_mul_bead hΦ hopp p₀ hp₀ (hs₀ 0) hβ d'

end SkeinStructure.LoopExpansion

end
