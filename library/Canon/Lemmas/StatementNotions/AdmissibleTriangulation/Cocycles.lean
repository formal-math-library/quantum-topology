import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.Homology
import Canon.Lemmas.StatementNotions.AdmissibleTriangulation.RelativeCocycle
import Canon.StatementNotions.AdmissibleTriangulation
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Admissible triangulations and functions on the edges

If no integral function on the edges but `0` adds up on every side and vanishes on the boundary, the
space of the triangulation without its vertices has no second homology.

## Main results

* `StatementNotions.isAdmissibleTriangulation_of_forall_eq_zero`: a triangulation without relative
  cocycles is admissible.
-/

noncomputable section

open AlgebraicTopology QuantumTeichmuller SingularHomology Topology TuraevViro

namespace StatementNotions

namespace TriangulatedSpace

/-- The edge of a tetrahedron opposite to the `k`-th vertex in the side opposite to `i`. -/
def sideEdge (s : Fin 4 × Fin 3) : TetEdge :=
  ⟨{s.1, s.1.succAbove s.2}ᶜ, by
    rw [Finset.card_compl, Finset.card_pair (s.1.succAbove_ne s.2).symm]
    rfl⟩

/-- The other side and vertex with the same edge. -/
def otherSide (s : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  (s.1.succAbove s.2, s.2.predAbove s.1)

/-- The sign of a vertex of a side. -/
def flagSign (s : Fin 4 × Fin 3) : ℤ :=
  (-1) ^ (s.1 : ℕ) * (-1) ^ (s.2 : ℕ)

theorem sideEdge_eq_iff : ∀ s s' : Fin 4 × Fin 3,
    sideEdge s' = sideEdge s ↔ s' = s ∨ s' = otherSide s := by
  decide

theorem otherSide_ne : ∀ s : Fin 4 × Fin 3, otherSide s ≠ s := by
  decide

theorem flagSign_otherSide : ∀ s : Fin 4 × Fin 3, flagSign (otherSide s) = -flagSign s := by
  decide

theorem flagSign_mul_self : ∀ s : Fin 4 × Fin 3, flagSign s * flagSign s = 1 := by
  decide

theorem exists_sideEdge_eq : ∀ e : TetEdge, ∃ s, sideEdge s = e := by
  decide

theorem sideEdge_pair : ∀ (i : Fin 4) (j k m : Fin 3), j ≠ k → m ≠ j → m ≠ k →
    (sideEdge (i, m)).1 = {i.succAbove j, i.succAbove k} := by
  decide

theorem exists_side : ∀ a b c : Fin 4, a < b → b < c → ∃ i : Fin 4,
    a = i.succAbove 0 ∧ b = i.succAbove 1 ∧ c = i.succAbove 2 := by
  decide

variable {X : OrderedTriangulation}

theorem flag_subset_top {s : Fin 4 × Fin 3} {P : Prop} {x : Fin 4 → ℝ}
    (h : x ∈ cone (Flag s.1 s.2) P) : x ∈ cone (Top (sideEdge s)) P := by
  refine mem_cone.2 ⟨fun a b ⟨ha, hb⟩ => (mem_cone.1 h).1 a b ?_, (mem_cone.1 h).2⟩
  have ha' : a = s.1 ∨ a = s.1.succAbove s.2 :=
    or_iff_not_imp_left.2 (by simpa [sideEdge] using ha)
  have hb : b ≠ s.1 ∧ b ≠ s.1.succAbove s.2 := by simpa [sideEdge] using hb
  rcases ha' with rfl | rfl
  · exact .inl ⟨rfl, hb.1⟩
  · exact .inr ⟨rfl, hb.1, hb.2⟩

/-- The second homology of the space without its vertices, in terms of the flags of the
tetrahedra. -/
theorem isAdmissibleTriangulation_iff_flags : IsAdmissibleTriangulation X ↔
    ∀ y : ((X.Tet × Fin 4) × Fin 3) →₀ ℤ, Finsupp.mapDomain Prod.fst y = 0 →
      Finsupp.mapDomain (fun s => (s.1.1, sideEdge (s.1.2, s.2))) y = 0 →
        Finsupp.mapDomain (fun s => (X.face s.1.1 s.1.2, s.2)) y = 0 → y = 0 := by
  have t1 := (tetSheets X).subsingleton_homology one_ne_zero
  have t2 := (tetSheets X).subsingleton_homology two_ne_zero
  have f1 := (faceSheets X).subsingleton_homology one_ne_zero
  have f2 := (faceSheets X).subsingleton_homology two_ne_zero
  have e1 := (edgeSheets X).subsingleton_homology one_ne_zero
  have e2 := (edgeSheets X).subsingleton_homology two_ne_zero
  have tf := (sideSheets X).subsingleton_homology one_ne_zero
  have te := (tetEdgeSheets X).subsingleton_homology one_ne_zero
  have fe := (flagSheets X).subsingleton_homology one_ne_zero
  have hi := tet_inter_face_inter_edge (X := X)
  have i1 : (tetFlagSheets X).carrier ⊆ (sideSheets X).carrier := by
    rw [← hi, ← tet_inter_face]
    exact Set.inter_subset_left
  have i2 : (tetFlagSheets X).carrier ⊆ (tetEdgeSheets X).carrier := by
    rw [← hi, ← tet_inter_edge]
    exact fun _ h => ⟨h.1.1, h.2⟩
  have i3 : (tetFlagSheets X).carrier ⊆ (flagSheets X).carrier := by
    rw [← hi, ← face_inter_edge]
    exact fun _ h => ⟨h.1.2, h.2⟩
  have h1 := (tetFlagSheets X).homologyEquiv_incl (sideSheets X) Prod.fst i1 fun k p hk =>
    ⟨k.1, ⟨hk.1, cone_flag_subset _ _ _ hk.2⟩, rfl⟩
  have h2 := (tetFlagSheets X).homologyEquiv_incl (tetEdgeSheets X)
    (fun s => (s.1.1, sideEdge (s.1.2, s.2))) i2 fun k p hk =>
      ⟨(k.1.1, sideEdge (k.1.2, k.2)), ⟨hk.1, flag_subset_top hk.2⟩, rfl⟩
  have h3 := (tetFlagSheets X).homologyEquiv_incl (flagSheets X)
    (fun s => (X.face s.1.1 s.1.2, s.2)) i3 fun k p hk =>
      ⟨k, ⟨hk.1, mem_cone.2 ⟨(mem_cone.1 hk.2).1, False.elim⟩⟩, rfl⟩
  have key := subsingleton_two_union_iff (ModuleCat.of ℤ ℤ) (tetSheets X).isOpen_carrier
    (faceSheets X).isOpen_carrier (edgeSheets X).isOpen_carrier tet_inter_face tet_inter_edge
    face_inter_edge hi union_eq i1 i2 i3
  refine (ModuleCat.isZero_iff_subsingleton.trans key).trans ⟨fun h y y1 y2 y3 => ?_,
    fun h z z1 z2 z3 => ?_⟩
  · obtain ⟨z, rfl⟩ := (tetFlagSheets X).homologyEquiv.surjective y
    rw [h z ((sideSheets X).homologyEquiv.injective ((h1 z).trans (y1.trans (map_zero _).symm)))
      ((tetEdgeSheets X).homologyEquiv.injective ((h2 z).trans (y2.trans (map_zero _).symm)))
      ((flagSheets X).homologyEquiv.injective ((h3 z).trans (y3.trans (map_zero _).symm))),
      map_zero]
  · refine (tetFlagSheets X).homologyEquiv.injective ((h _ ?_ ?_ ?_).trans (map_zero _).symm)
    · rw [← h1, z1, map_zero]
    · rw [← h2, z2, map_zero]
    · rw [← h3, z3, map_zero]

theorem mapDomain_eq_zero_iff {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) (y : α →₀ ℤ) :
    Finsupp.mapDomain f y = 0 ↔ ∀ a, ∑ a' with f a' = f a, y a' = 0 := by
  have h (a : α) : Finsupp.mapDomain f y (f a) = ∑ a' with f a' = f a, y a' := by
    rw [Finsupp.mapDomain_apply_eq_sum]
    refine Finset.sum_subset (Finset.filter_subset_filter _ (Finset.subset_univ _))
      fun a' h h' => ?_
    by_contra hy
    exact h' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hy, (Finset.mem_filter.1 h).2⟩)
  refine ⟨fun h' a => by rw [← h, h', Finsupp.zero_apply], fun h' => Finsupp.ext fun b => ?_⟩
  by_cases hb : b ∈ Set.range f
  · obtain ⟨a, rfl⟩ := hb
    rw [h, h', Finsupp.zero_apply]
  · exact Finsupp.mapDomain_of_notMem_range _ _ hb

theorem face_eq_iff {s s' : X.Tet × Fin 4} :
    X.face s'.1 s'.2 = X.face s.1 s.2 ↔ s' = s ∨ s' = X.partner s := by
  constructor
  · intro h
    have e : ({s', X.partner s'} : Set (X.Tet × Fin 4)) = {s, X.partner s} :=
      congrArg (Quot.lift (fun s => ({s, X.partner s} : Set (X.Tet × Fin 4))) (by
        rintro s _ rfl
        rw [X.partner_involutive s, Set.pair_comm])) h
    exact (e ▸ Set.mem_insert s' _ : s' ∈ ({s, X.partner s} : Set (X.Tet × Fin 4)))
  · rintro (rfl | rfl)
    · rfl
    · exact face_partner s

/-- The conditions on functions of the flags, written out. -/
theorem flags_iff (y : ((X.Tet × Fin 4) × Fin 3) →₀ ℤ) :
    (Finsupp.mapDomain Prod.fst y = 0 ∧
      Finsupp.mapDomain (fun s => (s.1.1, sideEdge (s.1.2, s.2))) y = 0 ∧
        Finsupp.mapDomain (fun s => (X.face s.1.1 s.1.2, s.2)) y = 0) ↔
    (∀ s, ∑ k, y (s, k) = 0) ∧
    (∀ t s, y ((t, (otherSide s).1), (otherSide s).2) = -y ((t, s.1), s.2)) ∧
    ∀ s k, (X.partner s ≠ s → y (X.partner s, k) = -y (s, k)) ∧
      (X.partner s = s → y (s, k) = 0) := by
  classical
  simp only [mapDomain_eq_zero_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · have h (s : X.Tet × Fin 4) : ∑ a' with a'.1 = s, y a' = ∑ k, y (s, k) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      exact (Finset.sum_eq_single s (fun s' _ h => Finset.sum_eq_zero fun k _ => if_neg h)
        fun h => absurd (Finset.mem_univ s) h).trans (Finset.sum_congr rfl fun k _ => if_pos rfl)
    exact ⟨fun h' s => (h s).symm.trans (h' (s, 0)), fun h' a => (h a.1).trans (h' a.1)⟩
  · have h (t : X.Tet) (s : Fin 4 × Fin 3) :
        ∑ a' : (X.Tet × Fin 4) × Fin 3 with (a'.1.1, sideEdge (a'.1.2, a'.2)) = (t, sideEdge s),
          y a' = y ((t, s.1), s.2) + y ((t, (otherSide s).1), (otherSide s).2) := by
      rw [← Finset.sum_pair fun h => otherSide_ne s (Prod.ext (congrArg (fun a => a.1.2) h).symm
        (congrArg (fun a => a.2) h).symm)]
      refine Finset.sum_congr (Finset.ext fun a' => ?_) fun _ _ => rfl
      obtain ⟨⟨t', i⟩, k⟩ := a'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sideEdge_eq_iff,
        Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      tauto
    refine ⟨fun h' t s => ?_, fun h' a => ?_⟩
    · have := (h t s).symm.trans (h' ((t, s.1), s.2))
      linarith
    · refine (h a.1.1 (a.1.2, a.2)).trans ?_
      rw [h', add_neg_cancel]
  · have h (s : X.Tet × Fin 4) (k : Fin 3) :
        ({a' : (X.Tet × Fin 4) × Fin 3 | (X.face a'.1.1 a'.1.2, a'.2) = (X.face s.1 s.2, k)} :
          Finset _) = {(s, k), (X.partner s, k)} := by
      ext a'
      obtain ⟨s', k'⟩ := a'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, face_eq_iff,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    refine ⟨fun h' s k => ?_, fun h' a => ?_⟩
    · have e := h' (s, k)
      rw [h] at e
      refine ⟨fun hs => ?_, fun hs => ?_⟩
      · rw [Finset.sum_pair fun h => hs (congrArg Prod.fst h).symm] at e
        linarith
      · rwa [hs, Finset.pair_eq_singleton, Finset.sum_singleton] at e
    · rw [h]
      by_cases hs : X.partner a.1 = a.1
      · rw [hs, Finset.pair_eq_singleton, Finset.sum_singleton]
        exact (h' a.1 a.2).2 hs
      · rw [Finset.sum_pair fun h => hs (congrArg Prod.fst h).symm, (h' a.1 a.2).1 hs,
          add_neg_cancel]

theorem sign_mul_flagSign_partner {s : X.Tet × Fin 4} (h : X.partner s ≠ s) (k : Fin 3) :
    (X.sign (X.partner s).1 : ℤ) * flagSign ((X.partner s).2, k) =
      -((X.sign s.1 : ℤ) * flagSign (s.2, k)) := by
  have e := congrArg (fun u : ℤˣ => (u : ℤ)) (X.sign_partner s h)
  simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one] at e
  simp only [flagSign]
  linear_combination (-1) ^ (k : ℕ) * e

end TriangulatedSpace

open TriangulatedSpace in
/-- A triangulation is admissible if a function on the edges that adds up on the sides and vanishes
on the boundary is always `0`. -/
theorem isAdmissibleTriangulation_of_forall_eq_zero {X : OrderedTriangulation}
    (h : ∀ w : X.Edge → ℤ, IsRelativeCocycle X w → w = 0) : IsAdmissibleTriangulation X := by
  refine isAdmissibleTriangulation_iff_flags.2 fun y h1 h2 h3 => ?_
  obtain ⟨y1, y2, y3⟩ := (flags_iff y).1 ⟨h1, h2, h3⟩
  let V (t : X.Tet) (s : Fin 4 × Fin 3) : ℤ := X.sign t * flagSign s * y ((t, s.1), s.2)
  let W (a : X.Tet × TetEdge) : ℤ := V a.1 (exists_sideEdge_eq a.2).choose
  have hW (t : X.Tet) (s : Fin 4 × Fin 3) : W (t, sideEdge s) = V t s := by
    rcases (sideEdge_eq_iff s _).1 (exists_sideEdge_eq (sideEdge s)).choose_spec with e | e
    · exact congrArg (V t) e
    · refine (congrArg (V t) e).trans ?_
      simp only [V, flagSign_otherSide, y2]
      ring
  have hV (s : X.Tet × Fin 4) (k : Fin 3) (hs : X.partner s ≠ s) :
      V (X.partner s).1 ((X.partner s).2, k) = V s.1 (s.2, k) := by
    simp only [V, sign_mul_flagSign_partner hs, Prod.mk.eta, (y3 s k).1 hs]
    ring
  let w : X.Edge → ℤ := Quot.lift W (by
    rintro ⟨t, e⟩ ⟨t', e'⟩ ⟨i, j, k, hs, rfl, he, he'⟩
    have hjk : j ≠ k := by
      rintro rfl
      have := e.2
      rw [he] at this
      simp at this
    obtain ⟨m, hmj, hmk⟩ := exists_third j k
    obtain rfl : e = sideEdge (i, m) :=
      Subtype.ext (he.trans (sideEdge_pair i j k m hjk hmj hmk).symm)
    obtain rfl : e' = sideEdge ((X.partner (t, i)).2, m) :=
      Subtype.ext (he'.trans (sideEdge_pair _ j k m hjk hmj hmk).symm)
    exact ((hW _ _).trans ((hV (t, i) m hs).trans (hW _ _).symm)).symm)
  have hwV (t : X.Tet) (s : Fin 4 × Fin 3) : w (X.edge t (sideEdge s)) = V t s := hW t s
  have hw : IsRelativeCocycle X w := by
    refine ⟨fun t a b c hab hbc => ?_, fun e he => ?_⟩
    · obtain ⟨i, rfl, rfl, rfl⟩ := exists_side a b c hab hbc
      have e (m j k : Fin 3) (hjk : j ≠ k) (hj : m ≠ j) (hk : m ≠ k)
          (h : ({i.succAbove j, i.succAbove k} : Finset (Fin 4)).card = 2) :
          sideEdge (i, m) = ⟨{i.succAbove j, i.succAbove k}, h⟩ :=
        Subtype.ext (sideEdge_pair i j k m hjk hj hk)
      rw [← e 1 0 2 (by decide) (by decide) (by decide),
        ← e 2 0 1 (by decide) (by decide) (by decide),
        ← e 0 1 2 (by decide) (by decide) (by decide), hwV, hwV, hwV]
      have := y1 (t, i)
      rw [Fin.sum_univ_three] at this
      simp only [V, flagSign]
      simp
      linear_combination (-(X.sign t : ℤ) * (-1) ^ (i : ℕ)) * this
    · simp only [OrderedTriangulation.IsInternalEdge, not_forall, not_not] at he
      obtain ⟨t, i, s, hs, his, rfl⟩ := he
      obtain ⟨j, k, hjk, e⟩ := exists_eq_pair his
      obtain ⟨m, hmj, hmk⟩ := exists_third j k
      obtain rfl : s = sideEdge (i, m) :=
        Subtype.ext (e.trans (sideEdge_pair i j k m hjk hmj hmk).symm)
      rw [hwV]
      simp only [V, (y3 (t, i) m).2 hs, mul_zero]
  ext ⟨⟨t, i⟩, k⟩
  have e := hwV t (i, k)
  rw [h w hw, Pi.zero_apply] at e
  have hs : flagSign (i, k) ≠ 0 := fun h0 => by
    have := flagSign_mul_self (i, k)
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  exact (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero (Units.ne_zero _) hs)

end StatementNotions

end
