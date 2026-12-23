/-
Neumann's vectors of the edges and the counts of an integral charge.
-/
import Canon.QuantumHyperbolic.DTriangulation
import Canon.Lemmas.SpineCalculus.DTriangulation.LinkDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Moving an integral charge along an edge

On a triangulation with coherently oriented tetrahedra every edge `e` has a vector `w(e)` in the
charges: an occurrence of `e` in a tetrahedron adds `1` to one of the two other pairs of opposite
edges and takes `1` from the other, by the orientation.  Its sums at the corners, around the edges
and along normal loops vanish, the last modulo `2`, so adding it keeps a charge integral.

## Main results

* `SpineCalculus.isIntegralCharge_add_edgeVector`: the move keeps integrality.
* `QuantumHyperbolic.DecoratedTriangulation.ncard_distinguished`: as many distinguished edges as
  vertices, for a tame link.
-/

noncomputable section

open Finset TuraevViro QuantumHyperbolic

namespace SpineCalculus

/-- The pair of opposite edges to which an edge of a tetrahedron belongs. -/
def edgePairIndex (s : TetEdge) : Fin 3 :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then 0 else if s.1 = {1, 2} ∨ s.1 = {0, 3} then 1 else 2

/-- What an occurrence at `u` contributes at `s`, the vertices numbered positively: `1` after the
pair of `u` in the cyclic order, `-1` before it, `0` on it. -/
def turnSign (u s : TetEdge) : ℤ :=
  (![0, 1, -1] : Fin 3 → ℤ) (edgePairIndex s - edgePairIndex u)

/-- Two edges with a non-zero turn lie together in exactly one side of the tetrahedron. -/
theorem sum_sides_turnSign : ∀ u s : TetEdge,
    (∑ a : Fin 4, if a ∉ u.1 ∧ a ∉ s.1 then turnSign u s else 0) = turnSign u s := by
  decide +kernel

/-- A renumbering of the vertices multiplies every turn by its sign. -/
theorem turnSign_image : ∀ (p : Equiv.Perm (Fin 4)) (u s u' s' : TetEdge),
    u'.1 = u.1.image p → s'.1 = s.1.image p →
      turnSign u' s' = (Equiv.Perm.sign p : ℤ) * turnSign u s := by
  decide +kernel

/-- Modulo `2` a turn at `s` counts the sides at `s` that contain the other edge. -/
theorem turnSign_mod_two : ∀ (u s : TetEdge) (a b : Fin 4), a ≠ b → a ∉ s.1 → b ∉ s.1 →
    ((turnSign u s : ℤ) : ZMod 2) =
      (if a ∉ u.1 then 1 else 0) + (if b ∉ u.1 then 1 else 0) := by
  decide +kernel

/-- Opposite edges turn alike. -/
theorem turnSign_opposite : ∀ u s s' : TetEdge, Disjoint s.1 s'.1 →
    turnSign u s = turnSign u s' := by
  decide +kernel

/-- The turns at the three edges of one vertex cancel. -/
theorem sum_vertex_turnSign : ∀ (u : TetEdge) (a : Fin 4),
    ∑ s ∈ univ.filter (fun s : TetEdge => a ∈ s.1), turnSign u s = 0 := by
  decide +kernel

variable {W : Type*} [TopologicalSpace W] (T : GluedTetrahedra W)

/-- The signs `ε` orient the tetrahedra coherently: by the numbering of the vertices, reversed
where `ε` is `-1`, the two sides of every face get opposite orientations. -/
def IsCoherentSign (ε : T.Tet → ℤˣ) : Prop :=
  ∀ f : T.Face, ε (T.side (f, true)).1 * Equiv.Perm.sign (T.perm f) = -ε (T.side (f, false)).1

open Classical in
/-- The vector `w(e)` of an edge, as a change of the charge on each edge of each tetrahedron. -/
def edgeVector (ε : T.Tet → ℤˣ) (e : T.Edge) (t : T.Tet) (s : TetEdge) : ℤ :=
  (ε t : ℤ) * ∑ u : TetEdge, if T.edge t u = e then turnSign u s else 0

/-- Gluing identifies an edge of a side with its image. -/
theorem edge_image_eq (f : T.Face) {u u' : TetEdge} (hu : (T.side (f, false)).2 ∉ u.1)
    (h : u'.1 = u.1.image (T.perm f)) :
    T.edge (T.side (f, true)).1 u' = T.edge (T.side (f, false)).1 u :=
  (Quot.sound ⟨f, rfl, hu, rfl, h⟩).symm

/-- The edges of a tetrahedron renumbered by a permutation of its vertices. -/
def renumberEdge (p : Equiv.Perm (Fin 4)) : TetEdge ≃ TetEdge :=
  (Equiv.finsetCongr p).subtypeEquiv fun s => by simp

/-- A renumbered edge has the image as its vertices. -/
theorem renumberEdge_val (p : Equiv.Perm (Fin 4)) (u : TetEdge) :
    (renumberEdge p u).1 = u.1.image p := by
  ext a
  simp only [renumberEdge, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
    Finset.mem_image]
  exact ⟨fun h => ⟨p.symm a, h, p.apply_symm_apply a⟩, fun ⟨b, hb, e⟩ => by simpa [← e] using hb⟩

open Classical in
/-- Opposite sides of a face see the pairs of edges in two given classes with opposite turns. -/
theorem sum_sideTurn (ε : T.Tet → ℤˣ) (hε : IsCoherentSign T ε) (e e' : T.Edge) :
    (∑ x : T.Tet × Fin 4, (ε x.1 : ℤ) * ∑ u : TetEdge, ∑ s : TetEdge,
      if (x.2 ∉ u.1 ∧ x.2 ∉ s.1) ∧ T.edge x.1 u = e ∧ T.edge x.1 s = e' then turnSign u s
      else 0) = 0 := by
  rw [← Equiv.sum_comp T.side, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Fintype.sum_bool]
  set p := T.perm f
  rw [← Equiv.sum_comp (renumberEdge p) (fun u => ∑ s : TetEdge,
    if ((T.side (f, true)).2 ∉ u.1 ∧ (T.side (f, true)).2 ∉ s.1) ∧
      T.edge (T.side (f, true)).1 u = e ∧ T.edge (T.side (f, true)).1 s = e' then turnSign u s
    else 0)]
  have key : ∀ u s : TetEdge,
      (if ((T.side (f, true)).2 ∉ (renumberEdge p u).1 ∧
          (T.side (f, true)).2 ∉ (renumberEdge p s).1) ∧
        T.edge (T.side (f, true)).1 (renumberEdge p u) = e ∧
        T.edge (T.side (f, true)).1 (renumberEdge p s) = e'
      then turnSign (renumberEdge p u) (renumberEdge p s) else 0) =
      (Equiv.Perm.sign p : ℤ) * if ((T.side (f, false)).2 ∉ u.1 ∧ (T.side (f, false)).2 ∉ s.1) ∧
        T.edge (T.side (f, false)).1 u = e ∧ T.edge (T.side (f, false)).1 s = e'
      then turnSign u s else 0 := by
    intro u s
    have hm : ∀ v : TetEdge,
        (T.side (f, true)).2 ∈ (renumberEdge p v).1 ↔ (T.side (f, false)).2 ∈ v.1 := fun v => by
      rw [renumberEdge_val, ← T.perm_apex f, p.injective.mem_finset_image]
    by_cases h : (T.side (f, false)).2 ∉ u.1 ∧ (T.side (f, false)).2 ∉ s.1
    · rw [edge_image_eq T f h.1 (renumberEdge_val p u),
        edge_image_eq T f h.2 (renumberEdge_val p s),
        turnSign_image p u s _ _ (renumberEdge_val p u) (renumberEdge_val p s)]
      simp only [hm]
      split_ifs <;> simp
    · simp only [hm, h, false_and, if_false, mul_zero]
  rw [Finset.sum_congr rfl fun u _ => (Equiv.sum_comp (renumberEdge p) _).symm]
  simp only [key, ← Finset.mul_sum, ← mul_assoc]
  rw [← add_mul, show (ε (T.side (f, true)).1 : ℤ) * (Equiv.Perm.sign p : ℤ) =
    -(ε (T.side (f, false)).1 : ℤ) by rw [← Units.val_mul, hε f, Units.val_neg]]
  simp

open Classical in
/-- Around every edge the vector of an edge has total `0`. -/
theorem sum_edgeVector (ε : T.Tet → ℤˣ) (hε : IsCoherentSign T ε) (e e' : T.Edge) :
    ∑ x ∈ univ.filter (fun x : T.Tet × TetEdge => T.edge x.1 x.2 = e'),
      edgeVector T ε e x.1 x.2 = 0 := by
  have h := sum_sideTurn T ε hε e e'
  rw [Fintype.sum_prod_type] at h
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) h
  dsimp only [edgeVector]
  rw [← Finset.mul_sum]
  simp only [← mul_ite_zero, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm (s := (univ : Finset (Fin 4)))]
  simp only [ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hu : T.edge t u = e <;> by_cases hs : T.edge t s = e' <;>
    simp [hu, hs, sum_sides_turnSign u s]

open Classical in
/-- The number of occurrences of an edge in a side, modulo `2`. -/
def sideParity (e : T.Edge) (x : T.Tet × Fin 4) : ZMod 2 :=
  ∑ u : TetEdge, if x.2 ∉ u.1 ∧ T.edge x.1 u = e then 1 else 0

/-- The two sides of a face have the same occurrences of an edge. -/
theorem sideParity_glued (e : T.Edge) (f : T.Face) :
    sideParity T e (T.side (f, true)) = sideParity T e (T.side (f, false)) := by
  classical
  unfold sideParity
  rw [← Equiv.sum_comp (renumberEdge (T.perm f))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : (T.side (f, true)).2 ∈ (renumberEdge (T.perm f) u).1 ↔
      (T.side (f, false)).2 ∈ u.1 := by
    rw [renumberEdge_val, ← T.perm_apex f, (T.perm f).injective.mem_finset_image]
  by_cases h : (T.side (f, false)).2 ∈ u.1
  · simp [hm, h]
  · simp [hm, h, edge_image_eq T f h (renumberEdge_val _ u)]

/-- Modulo `2` the vector of an edge at `s` is the sum over the two sides at `s`. -/
theorem edgeVector_mod_two (ε : T.Tet → ℤˣ) (e : T.Edge) (t : T.Tet) {s : TetEdge} {a b : Fin 4}
    (hab : a ≠ b) (ha : a ∉ s.1) (hb : b ∉ s.1) :
    ((edgeVector T ε e t s : ℤ) : ZMod 2) = sideParity T e (t, a) + sideParity T e (t, b) := by
  classical
  have h1 : (((ε t : ℤˣ) : ℤ) : ZMod 2) = 1 := by
    rcases Int.units_eq_one_or (ε t) with h | h <;> rw [h] <;> decide
  rw [edgeVector, Int.cast_mul, h1, one_mul, Int.cast_sum, sideParity, sideParity,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : T.edge t u = e
  · simp [h, turnSign_mod_two u s a b hab ha hb]
  · simp [h]

/-- Adding a multiple of the vector of an edge keeps a charge integral. -/
theorem isIntegralCharge_add_edgeVector {H : Set T.Edge} {c : T.Tet → TetEdge → ℤ}
    (hc : IsIntegralCharge T H c) (ε : T.Tet → ℤˣ) (hε : IsCoherentSign T ε) (e : T.Edge)
    (k : ℤ) : IsIntegralCharge T H fun t s => c t s + k * edgeVector T ε e t s := by
  classical
  refine ⟨fun t s s' h => ?_, fun t a => ?_, fun e' => ?_, fun m _ tet enter leave s hl hs => ?_⟩
  · simp only [edgeVector, turnSign_opposite _ s s' h, hc.1 t s s' h]
  · have h0 : ∑ s ∈ univ.filter (fun s : TetEdge => a ∈ s.1), edgeVector T ε e t s = 0 := by
      simp only [edgeVector, ← Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_zero fun u _ => ?_, mul_zero]
      by_cases hu : T.edge t u = e <;> simp [hu, sum_vertex_turnSign u a]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero]
    exact hc.2.1 t a
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeVector T ε hε, mul_zero, add_zero]
    exact hc.2.2.1 e'
  · have hN : ∀ i, sideParity T e (tet i, leave i) =
        sideParity T e (tet (i + 1), enter (i + 1)) := fun i => by
      obtain ⟨-, f, b, h1, h2⟩ := hl i
      rw [← h1, ← h2]
      cases b
      · exact (sideParity_glued T e f).symm
      · exact sideParity_glued T e f
    have hw : ((∑ i, edgeVector T ε e (tet i) (s i) : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl fun i _ =>
        edgeVector_mod_two T ε e (tet i) (hl i).1 (hs i).1 (hs i).2, Finset.sum_add_distrib]
      simp only [hN]
      rw [show ∑ i, sideParity T e (tet (i + 1), enter (i + 1)) = ∑ i, sideParity T e (tet i, enter i)
        from Equiv.sum_comp (Equiv.addRight (1 : Fin m)) fun i => sideParity T e (tet i, enter i)]
      exact CharTwo.add_self_eq_zero _
    have hw' : Even (∑ i, edgeVector T ε e (tet i) (s i)) :=
      even_iff_two_dvd.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hw)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (hc.2.2.2 m tet enter leave s hl hs).add (hw'.mul_left k)

end SpineCalculus

namespace QuantumHyperbolic.DecoratedTriangulation

open SpineCalculus

variable {W : Type*} [TopologicalSpace W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DecoratedTriangulation W L ρ)

/-- For a tame link there are as many distinguished edges as vertices of the triangulation. -/
theorem ncard_distinguished [T2Space W] (hL : IsTameLink L) :
    T.H.ncard =
      (Set.range fun x : T.tri.Tet × Fin 4 => corner T.tri T.not_ideal x.1 x.2).ncard := by
  classical
  set hT := T.isQuasiRegular
  have hp : ∀ t a, corner T.tri T.not_ideal t a = cornerPoint hT t a := fun _ _ => rfl
  let V : Finset W := univ.image fun x : T.tri.Tet × Fin 4 => cornerPoint hT x.1 x.2
  let _ : Fintype T.tri.Edge := Fintype.ofFinite _
  let E : Finset T.tri.Edge := univ.filter (· ∈ T.H)
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E) (t := V)
    (fun e p => p ∈ edgeEnds hT e)
  have hA : ∀ e ∈ E, (V.bipartiteAbove (fun e p => p ∈ edgeEnds hT e) e).card = 2 := by
    intro e _
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    refine (congrArg Finset.card ?_).trans
      (card_pair ((cornerPoint_injective hT t).ne hab))
    ext p
    simp only [bipartiteAbove, mem_filter, edgeEnds_edgeOf hT hab, Sym2.mem_iff, mem_insert,
      mem_singleton, and_iff_right_iff_imp]
    rintro (rfl | rfl)
    · exact mem_image.2 ⟨(t, a), mem_univ _, rfl⟩
    · exact mem_image.2 ⟨(t, b), mem_univ _, rfl⟩
  have hB : ∀ p ∈ V, (E.bipartiteBelow (fun e p => p ∈ edgeEnds hT e) p).card = 2 := by
    intro p hpV
    obtain ⟨⟨t, a⟩, -, rfl⟩ := mem_image.1 hpV
    rw [← T.ncard_linkEdges_at hL t a, ← Set.ncard_coe_finset]
    exact congrArg Set.ncard (by ext e; simp [E, bipartiteBelow, and_comm])
  rw [sum_congr rfl hA, sum_congr rfl hB] at h
  simp only [sum_const, smul_eq_mul] at h
  have hE : T.H.ncard = E.card := by
    rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext; simp [E])
  have hV : (Set.range fun x : T.tri.Tet × Fin 4 => corner T.tri T.not_ideal x.1 x.2).ncard =
      V.card := by
    rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (by ext; simp [V, hp])
  omega

end QuantumHyperbolic.DecoratedTriangulation

end
