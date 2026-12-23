/-
Reading the closure of chord diagrams on strands off the strands.
-/
import Canon.Lemmas.StrandChord.ClosureHilbert90
import Canon.Lemmas.StrandChord.ClosuresChords
import Canon.Lemmas.StrandChord.PlatHump
import Canon.Published3.StrandChord.Closure
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The closure of chord diagrams on strands, loop by loop

The loops of `Published3.strandClosure` pass once through each of their strands.  The closure of a
product of chords is read off the strands, and for a permutation with a single cycle the closure is
`StrandChord.ChordAlgebra.closurePerm`, from any strand.
-/

namespace Published3.strandClosure

open ChordDiagram StrandChord

variable {n l : ℕ} (s : Equiv.Perm (Fin n))

/-- The number of strands on a loop is the period of the permutation at its leftmost strand. -/
theorem card_sameCycle (a : Fin n) :
    Finset.card {b | s.SameCycle a b} = Function.minimalPeriod (⇑s⁻¹) a := by
  have ha : a ∈ Function.periodicPts (⇑s⁻¹) := Function.Injective.mem_periodicPts s⁻¹.injective a
  have h : (Finset.univ.filter fun b => s.SameCycle a b) =
      ((List.range (Function.minimalPeriod (⇑s⁻¹) a)).map fun k => (⇑s⁻¹)^[k] a).toFinset := by
    ext b
    rw [List.mem_toFinset, Finset.mem_filter]
    have hb := Function.mem_periodicOrbit_iff ha (y := b)
    rw [Function.periodicOrbit, Cycle.mem_coe_iff] at hb
    rw [hb]
    constructor
    · rintro ⟨-, h⟩
      obtain ⟨i, hi⟩ := (Equiv.Perm.sameCycle_inv.mpr h).exists_nat_pow_eq
      exact ⟨i, by rw [← hi, ← Equiv.Perm.iterate_eq_pow]⟩
    · rintro ⟨i, hi⟩
      refine ⟨Finset.mem_univ b, Equiv.Perm.sameCycle_inv.mp ⟨i, ?_⟩⟩
      rw [zpow_natCast, ← hi, ← Equiv.Perm.iterate_eq_pow]
  rw [h, List.toFinset_card_of_nodup, List.length_map, List.length_range]
  exact Cycle.nodup_coe_iff.mp (Function.nodup_periodicOrbit)

/-- The strands of a loop, read from its leftmost strand until the loop returns there. -/
theorem strands_eq (c : Fin (leftmost s).card) :
    strands s c = (List.range (Function.minimalPeriod (⇑s⁻¹) (first s c))).map
      fun k => (⇑s⁻¹)^[k] (first s c) := by
  rw [strands, card_sameCycle, List.range_map_iterate]

/-- A loop passes only once through each of its strands. -/
theorem nodup_strands (c : Fin (leftmost s).card) : (strands s c).Nodup := by
  rw [strands_eq]
  exact Cycle.nodup_coe_iff.mp (Function.nodup_periodicOrbit (f := ⇑s⁻¹))

/-- The loop number `c` passes through the strands that lie on it. -/
theorem mem_strands (a : Fin n) (c : Fin (leftmost s).card) : a ∈ strands s c ↔ loop s a = c := by
  have hc : first s c ∈ Function.periodicPts (⇑s⁻¹) :=
    Function.Injective.mem_periodicPts s⁻¹.injective _
  have h : a ∈ strands s c ↔ s.SameCycle (first s c) a := by
    have hb := Function.mem_periodicOrbit_iff hc (y := a)
    rw [Function.periodicOrbit, Cycle.mem_coe_iff] at hb
    rw [strands_eq, hb]
    constructor
    · rintro ⟨i, hi⟩
      refine Equiv.Perm.sameCycle_inv.mp ⟨i, ?_⟩
      rw [zpow_natCast, ← hi, ← Equiv.Perm.iterate_eq_pow]
    · intro h
      obtain ⟨i, hi⟩ := (Equiv.Perm.sameCycle_inv.mpr h).exists_nat_pow_eq
      exact ⟨i, by rw [← hi, ← Equiv.Perm.iterate_eq_pow]⟩
  rw [h]
  constructor
  · exact fun h' => ((existsUnique_sameCycle s a).choose_spec.2 c h').symm
  · rintro rfl
    exact (existsUnique_sameCycle s a).choose_spec.1

variable (R : Type*) [CommRing R]

/-- The closure of a pair `(D, s)` lies in the summand of the number of cycles of `s`. -/
theorem strandClosure_pair (D : CompletedChordAlgebra R (Fin n)) :
    strandClosure R n (crossedProduct.pair R D s) =
      DirectSum.lof R ℕ (fun l => Space.Completed R l) (leftmost s).card (along s R D) := by
  change Finsupp.lsum R _ (Finsupp.single s D) = _
  rw [Finsupp.lsum_single]
  rfl

/-- The closure of a pair `(D, s)` as a chord diagram on the `l` cycles of `s`, term by term. -/
theorem component_strandClosure_pair (h : (leftmost s).card = l)
    (D : CompletedChordAlgebra R (Fin n)) (d : ℕ) :
    (DirectSum.component R ℕ (fun l => Space.Completed R l) l
        (strandClosure R n (crossedProduct.pair R D s))).term d =
      ChordAlgebra.closures R (fun a => Fin.cast h (loop s a))
        (fun c => strands s (Fin.cast h.symm c))
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d D) := by
  subst h
  rw [strandClosure_pair, DirectSum.component.lof_self]
  rfl

/-- The closure of a product of chords between different strands, the first of them on top: every
loop reads on each of its strands the names of the chords that end there, from the top. -/
theorem closures_prod_chord (h : (leftmost s).card = l) (cs : List (ℕ × Fin n × Fin n))
    (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (hT : (cs.map Prod.fst).Nodup) :
    ChordAlgebra.closures R (fun a => Fin.cast h (loop s a))
        (fun c => strands s (Fin.cast h.symm c))
        (cs.map fun c => ChordAlgebra.of R (Fin n) (Diagram.chord c.2.1 c.2.2)).prod =
      Space.ofWords R fun c => (strands s (Fin.cast h.symm c)).flatMap fun a =>
        (cs.filter fun c => c.2.1 = a ∨ c.2.2 = a).map Prod.fst := by
  subst h
  have key := ChordAlgebra.closures_glue_const_prod_chord R (comp := loop s) (o := strands s)
    (fun a c => mem_strands s a c) (nodup_strands s) cs hcs hT id (fun _ _ _ _ h => h) false
  rw [ChordAlgebra.glue_eq_self_of_mem_supportedOn (S := Set.univ)
    (fun _ _ e => (Prod.mk.inj e).1) (fun _ _ => ⟨rfl, rfl⟩)
    (ChordAlgebra.mem_supportedOn_univ _)] at key
  exact key

/-- When `s` has a single cycle, the closure of a pair `(D, s)` to one loop is the closure along the
permutation `s` from any strand `a`, term by term. -/
theorem component_one_strandClosure_pair (h : (leftmost s).card = 1) (a : Fin n)
    (D : CompletedChordAlgebra R (Fin n)) (d : ℕ) :
    (DirectSum.component R ℕ (fun l => Space.Completed R l) 1
        (strandClosure R n (crossedProduct.pair R D s))).term d =
      ChordAlgebra.closurePerm R s a
        (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d D) := by
  have hall : ∀ b, b ∈ strands s (Fin.cast h.symm 0) := fun b =>
    (mem_strands s b _).mpr (Fin.cast_injective h (Subsingleton.elim _ _))
  have hcard : Finset.card {b | s.SameCycle (first s (Fin.cast h.symm 0)) b} = n := by
    refine (congrArg Finset.card (Finset.filter_true_of_mem fun b _ => ?_)).trans
      (Finset.card_fin n)
    obtain ⟨c, hc, -⟩ := existsUnique_sameCycle s b
    rwa [Fin.cast_injective h (Subsingleton.elim (Fin.cast h c) (Fin.cast h (Fin.cast h.symm 0)))]
      at hc
  rw [component_strandClosure_pair s R h, ChordAlgebra.closures_eq_closure R hall,
    ChordAlgebra.closurePerm_basePoint R s a (first s (Fin.cast h.symm 0)),
    ChordAlgebra.closurePerm, Fintype.card_fin, strands, hcard]

end Published3.strandClosure
