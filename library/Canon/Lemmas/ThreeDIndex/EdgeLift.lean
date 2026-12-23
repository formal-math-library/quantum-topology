/-
Maps out of the edges of a triangulation, given on pairs of vertices of its tetrahedra.
-/
import Canon.Lemmas.ThreeDIndex.CuspKernel
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.ThreeDIndex.NormalVector
import Canon.ThreeDIndex.Index

/-!
# Edges and cusps read at pairs of vertices

A map on pairs of vertices that respects the gluings descends to the edges; the cusp lattice and
the incidence numbers are read at pairs of vertices.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro

/-- An edge of a tetrahedron determines its two ends. -/
theorem TetEdge.join_inj : ∀ a b a' b' : Fin 4, a ≠ b → a' ≠ b' →
    TetEdge.join a b = TetEdge.join a' b' → (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  decide +kernel

namespace GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

section

variable (T : GluedTetrahedra M)

/-- Glued sides carry the same edges. -/
theorem joinEdge_neighbourSide {t : T.Tet} {a c b : Fin 4} (hac : a ≠ c) (ha : a ≠ b)
    (hc : c ≠ b) :
    T.joinEdge (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c) =
      T.joinEdge t a c := by
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  cases i
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact T.joinEdge_glue f hac ha hc
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    have hne {x : Fin 4} (hx : x ≠ (T.side (f, true)).2) :
        (T.perm f).symm x ≠ (T.side (f, false)).2 := fun e =>
      hx (by rw [← T.perm_apex, ← e, Equiv.apply_symm_apply])
    have := T.joinEdge_glue f ((T.perm f).symm.injective.ne hac) (hne ha) (hne hc)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm

/-- Glued vertices are at the same cusp. -/
theorem cuspAt_neighbourSide {t : T.Tet} {a b : Fin 4} (ha : a ≠ b) :
    T.cuspAt (T.neighbourSide t b).1 (T.gluingPerm t b a) = T.cuspAt t a := by
  obtain ⟨f, i, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [h]
  cases i
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact (Quot.sound ⟨f, rfl, ha, rfl⟩).symm
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    refine Quot.sound ⟨f, rfl, fun e => ha ?_, Prod.ext rfl (Equiv.apply_symm_apply _ _).symm⟩
    rw [← T.perm_apex, ← e, Equiv.apply_symm_apply]

/-- Edges agree if their pairs of vertices correspond across the sides of the faces. -/
theorem exists_edgeLift {X : Type*} (F : T.Tet → Fin 4 → Fin 4 → X)
    (hsymm : ∀ t a c, a ≠ c → F t a c = F t c a)
    (hglue : ∀ f a c, a ≠ c → a ≠ (T.side (f, false)).2 → c ≠ (T.side (f, false)).2 →
      F (T.side (f, true)).1 (T.perm f a) (T.perm f c) = F (T.side (f, false)).1 a c) :
    ∃ φ : T.Edge → X, ∀ t a c, a ≠ c → φ (T.joinEdge t a c) = F t a c := by
  choose a b hab hs using TetEdge.exists_join
  have key {t : T.Tet} {s : TetEdge} {x y : Fin 4} (hxy : x ≠ y) (h : s = TetEdge.join x y) :
      F t (a s) (b s) = F t x y := by
    obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ :=
      TetEdge.join_inj _ _ _ _ (hab s) hxy ((hs s).symm.trans h) <;> rw [e1, e2]
    exact hsymm t _ _ hxy.symm
  refine ⟨Quot.lift (fun p : T.Tet × TetEdge => F p.1 (a p.2) (b p.2)) ?_,
    fun t x y h => key h rfl⟩
  rintro ⟨t, s⟩ ⟨t', s'⟩ ⟨f, ht, hf, ht', hs'⟩
  simp only at ht hf ht' hs' ⊢
  subst ht ht'
  have hmem : a s ∈ s.1 ∧ b s ∈ s.1 := by
    have := congrArg Subtype.val (hs s)
    simp only [TetEdge.join, TetEdge.mk', hab s, dif_neg, not_false_iff] at this
    simp [this]
  rw [← hglue f _ _ (hab s) (fun e => hf (e ▸ hmem.1)) fun e => hf (e ▸ hmem.2)]
  refine (key ((T.perm f).injective.ne (hab s)) ?_).symm
  rw [← TetEdge.map_join _ _ _ (hab s), ← hs s]
  exact Subtype.ext hs'

/-- A real combination of the rows of the incidence matrix, at an edge of a tetrahedron. -/
theorem sum_smul_cuspIncidence (u : T.Cusp → ℝ) (t : T.Tet) (x : TetEdge) :
    ∑ h, u h * (T.cuspIncidence h (T.edge t x) : ℝ) = ∑ a ∈ x.1, u (T.cuspAt t a) := by
  classical
  rw [← Finset.sum_fiberwise x.1 (T.cuspAt t) fun a => u (T.cuspAt t a)]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2], sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- The cusp lattice consists of the redundant weights. -/
theorem cuspLattice_eq_redundantWeights : T.cuspLattice = T.redundantWeights := by
  classical
  ext s
  change (fun e => (s e : ℝ)) ∈ T.cuspRelationSpan ↔ _
  rw [cuspRelationSpan, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨u, hu⟩
    have hs (t : T.Tet) {a b : Fin 4} (h : a ≠ b) :
        (s (T.joinEdge t a b) : ℝ) = u (T.cuspAt t a) + u (T.cuspAt t b) := by
      rw [← congrFun hu, joinEdge, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [sum_smul_cuspIncidence,
        show (TetEdge.join a b).1 = {a, b} by simp [TetEdge.join, h, TetEdge.mk'], sum_pair h]
    intro t j
    have h1 : ∀ i, ((T.pairWeight s t i : ℤ) : ℝ) = ∑ a, u (T.cuspAt t a) := fun i => by
      rw [pairWeight, Int.cast_add, hs t (by revert i; decide), hs t (by revert i; decide),
        Fin.sum_univ_four]
      fin_cases i <;> simp <;> ring
    exact_mod_cast (h1 j).trans (h1 1).symm
  · intro hs
    obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff s).1 hs
    let u : T.Cusp → ℝ := fun c => (w c : ℝ) / 2
    refine ⟨u, funext fun e => ?_⟩
    induction e using Quot.ind with | mk x => ?_
    obtain ⟨t, x⟩ := x
    obtain ⟨a, b, hab, rfl⟩ := TetEdge.exists_join x
    refine (Finset.sum_apply _ _ fun h => u h • fun e => (T.cuspIncidence h e : ℝ)).trans ?_
    refine (T.sum_smul_cuspIncidence u t _).trans ?_
    rw [show (TetEdge.join a b).1 = {a, b} by simp [TetEdge.join, hab, TetEdge.mk'], sum_pair hab]
    have h2 : (2 : ℝ) * (s (T.joinEdge t a b) : ℤ) =
        (w (Quot.mk _ (t, a)) : ℤ) + (w (Quot.mk _ (t, b)) : ℤ) := by exact_mod_cast hw t a b hab
    change _ = (s (T.joinEdge t a b) : ℝ)
    simp only [u, cuspAt]
    linarith

/-- The cusp lattice in terms of pairs of vertices: the coefficients can be taken rational. -/
theorem mem_cuspLattice_iff {s : T.Edge → ℤ} : s ∈ T.cuspLattice ↔ ∃ u : T.Cusp → ℚ,
    ∀ t a b, a ≠ b → (s (T.joinEdge t a b) : ℚ) = u (T.cuspAt t a) + u (T.cuspAt t b) := by
  rw [cuspLattice_eq_redundantWeights]
  constructor
  · intro hs
    obtain ⟨w, hw⟩ := (T.mem_redundantWeights_iff s).1 hs
    refine ⟨fun c => (w c : ℚ) / 2, fun t a b hab => ?_⟩
    have h2 : (2 : ℚ) * (s (T.joinEdge t a b) : ℤ) =
        (w (Quot.mk _ (t, a)) : ℤ) + (w (Quot.mk _ (t, b)) : ℤ) := by exact_mod_cast hw t a b hab
    simp only [cuspAt]
    linarith
  · rintro ⟨u, hu⟩ t j
    have h1 : ∀ i, ((T.pairWeight s t i : ℤ) : ℚ) = ∑ a, u (T.cuspAt t a) := fun i => by
      rw [pairWeight, Int.cast_add]
      change (s (T.joinEdge t _ _) : ℚ) + (s (T.joinEdge t _ _) : ℚ) = _
      rw [hu t _ _ (by revert i; decide), hu t _ _ (by revert i; decide), Fin.sum_univ_four]
      fin_cases i <;> simp <;> ring
    exact_mod_cast (h1 j).trans (h1 1).symm

open Classical in
/-- The incidence number of an edge with a pair of opposite edges. -/
theorem incidence_pairIndex (e : T.Edge) (t : T.Tet) {n : Fin 4 → Fin 4}
    (hn : Function.Injective n) :
    (T.edgeCount e t (pairIndex (n 0) (n 1)) : ℤ) =
      (if T.joinEdge t (n 0) (n 1) = e then 1 else 0) +
        if T.joinEdge t (n 2) (n 3) = e then 1 else 0 := by
  have key : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (TetEdge.join 0 (![1, 2, 3] (pairIndex a b)) = TetEdge.join a b ∧
        TetEdge.join (![2, 1, 1] (pairIndex a b)) (![3, 3, 2] (pairIndex a b)) =
          TetEdge.join c d) ∨
      (TetEdge.join 0 (![1, 2, 3] (pairIndex a b)) = TetEdge.join c d ∧
        TetEdge.join (![2, 1, 1] (pairIndex a b)) (![3, 3, 2] (pairIndex a b)) =
          TetEdge.join a b) := by
    decide +kernel
  have h := T.sum_mul_edgeCount (fun x => if x = e then (1 : ℤ) else 0) t (pairIndex (n 0) (n 1))
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true, pairWeight] at h
  rw [h]
  obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := key (n 0) (n 1) (n 2) (n 3) (hn.ne (by decide)) (hn.ne (by decide))
    (hn.ne (by decide)) (hn.ne (by decide)) (hn.ne (by decide)) (hn.ne (by decide))
  · rw [show T.joinEdge t 0 (![1, 2, 3] (pairIndex (n 0) (n 1))) = T.joinEdge t (n 0) (n 1) from
        congrArg (T.edge t) h1,
      show T.joinEdge t (![2, 1, 1] (pairIndex (n 0) (n 1))) (![3, 3, 2] (pairIndex (n 0) (n 1))) =
        T.joinEdge t (n 2) (n 3) from congrArg (T.edge t) h2]
  · rw [show T.joinEdge t 0 (![1, 2, 3] (pairIndex (n 0) (n 1))) = T.joinEdge t (n 2) (n 3) from
        congrArg (T.edge t) h1,
      show T.joinEdge t (![2, 1, 1] (pairIndex (n 0) (n 1))) (![3, 3, 2] (pairIndex (n 0) (n 1))) =
        T.joinEdge t (n 0) (n 1) from congrArg (T.edge t) h2]
    exact add_comm _ _

end

/-- Each parameter is that of some pair of opposite edges. -/
theorem exists_pairIndex_eq (j : Fin 3) :
    ∃ n : Fin 4 → Fin 4, Function.Injective n ∧ pairIndex (n 0) (n 1) = j := by
  fin_cases j
  exacts [⟨![0, 1, 2, 3], by unfold Function.Injective; decide, by decide⟩,
    ⟨![0, 2, 1, 3], by unfold Function.Injective; decide, by decide⟩,
    ⟨![0, 3, 1, 2], by unfold Function.Injective; decide, by decide⟩]

end GluedTetrahedra

end TuraevViro

end
