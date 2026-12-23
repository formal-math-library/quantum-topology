/-
Every action on a tree with finitely many orbits of edges realises a finite graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Layout
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Card

/-!
# The graph of groups of an action on a tree

An action on a tree without inversions and with finitely many orbits of edges realises a finite
graph of groups, with the stabilisers of chosen positions as vertex groups.  The positions are
chosen along the distance from one of them, so that the darts of a spanning tree need no element,
and the elements of opposite darts are chosen inverse.

## Main results

* `LowDimensionalTopology.GraphGroup.exists_positions`, `LowDimensionalTopology.GraphGroup.exists_darts`.
* `LowDimensionalTopology.GraphGroup.exists_realisation`.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

open MulAction

universe u w

variable {O : Type u} [_root_.Group O] {X : Type w} [MulAction O X] {T : SimpleGraph X}

/-- One position in each orbit of vertices, each but the root next to one of lower rank. -/
theorem exists_positions (hT : T.IsTree)
    (hadj : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y))
    (hfin : ∃ s : Finset (X × X), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s) :
    ∃ (n : ℕ) (pos : Fin n → X) (root : Fin n) (rank : Fin n → ℕ),
      (∀ v w (g : O), g • pos v = pos w → v = w) ∧ (∀ x, ∃ v, ∃ g : O, g • pos v = x) ∧
      ∀ v ≠ root, ∃ w, rank w < rank v ∧ T.Adj (pos w) (pos v) := by
  classical
  obtain ⟨s, hs⟩ := hfin
  have := hT.connected.nonempty
  let x₀ : X := Classical.arbitrary X
  let mk : X → orbitRel.Quotient O X := Quotient.mk''
  have hmk : ∀ {x y}, mk x = mk y ↔ ∃ g : O, g • y = x := fun {x y} =>
    Quotient.eq''.trans (Iff.trans orbitRel_apply mem_orbit_iff)
  have : Finite (orbitRel.Quotient O X) := by
    refine Finite.of_surjective (fun p : Option s => mk (p.elim x₀ fun q => q.1.1))
      (fun q => Quotient.inductionOn' q fun x => ?_)
    by_cases hx : x = x₀
    · exact ⟨none, congrArg mk hx.symm⟩
    obtain ⟨W⟩ := hT.connected.preconnected x x₀
    obtain ⟨y, hxy, -, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hx W
    obtain ⟨g, hg⟩ := hs _ _ hxy
    exact ⟨some ⟨_, hg⟩, hmk.2 ⟨g, rfl⟩⟩
  have hne : ∀ q, ∃ k, ∃ x, mk x = q ∧ T.dist x₀ x = k :=
    fun q => Quotient.inductionOn' q fun x => ⟨_, x, rfl, rfl⟩
  let rank : orbitRel.Quotient O X → ℕ := fun q => Nat.find (hne q)
  have hstep : ∀ q, q ≠ mk x₀ → ∃ q', rank q' < rank q ∧
      ∀ z, mk z = q' → ∃ x, mk x = q ∧ T.Adj z x := fun q hq => by
    obtain ⟨x, hxq, hxd⟩ := Nat.find_spec (hne q)
    obtain ⟨W, hW⟩ := hT.connected.exists_walk_length_eq_dist x x₀
    obtain ⟨y, hxy, W', rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne
      (fun e => hq (by rw [← hxq, e])) W
    refine ⟨mk y, ?_, fun z hz => ?_⟩
    · calc rank (mk y) ≤ T.dist x₀ y := Nat.find_min' _ ⟨y, rfl, rfl⟩
        _ ≤ W'.length := by rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le W'
        _ < rank q := by
          change _ < Nat.find (hne q)
          rw [← hxd, SimpleGraph.dist_comm, ← hW, SimpleGraph.Walk.length_cons]
          omega
    · obtain ⟨g, rfl⟩ := hmk.1 hz
      exact ⟨g • x, hxq ▸ hmk.2 ⟨g, rfl⟩, hadj g hxy.symm⟩
  choose par hlt hnext using hstep
  choose next hnext_mk hnext_adj using hnext
  let pick : ∀ q, {x : X // mk x = q} := (measure rank).wf.fix fun q ih =>
    if h : q = mk x₀ then ⟨x₀, h.symm⟩
    else ⟨next q h (ih (par q h) (hlt q h)).1 (ih (par q h) (hlt q h)).2, hnext_mk ..⟩
  have hpick : ∀ q (h : q ≠ mk x₀), T.Adj (pick (par q h)).1 (pick q).1 := fun q h => by
    conv_rhs => rw [show pick = (measure rank).wf.fix _ from rfl, WellFounded.fix_eq, dif_neg h]
    exact hnext_adj ..
  let e := Finite.equivFin (orbitRel.Quotient O X)
  refine ⟨_, fun v => (pick (e.symm v)).1, e (mk x₀), fun v => rank (e.symm v),
    fun v w g hg => ?_, fun x => ⟨e (mk x), ?_⟩, fun v hv => ?_⟩
  · refine e.symm.injective ?_
    rw [← (pick (e.symm v)).2, ← (pick (e.symm w)).2]
    exact (hmk.2 ⟨g, hg⟩).symm
  · dsimp only
    rw [e.symm_apply_apply]
    exact hmk.1 (pick (mk x)).2.symm
  · have h : e.symm v ≠ mk x₀ := fun h => hv (by rw [← h, e.apply_symm_apply])
    refine ⟨e (par _ h), by simpa using hlt _ h, ?_⟩
    have hcast : ∀ q q', q = q' → (pick q).1 = (pick q').1 := fun _ _ hq => hq ▸ rfl
    dsimp only
    rw [hcast _ _ (e.symm_apply_apply _)]
    exact hpick _ h

/-- One dart in each orbit of ordered edges, opposite darts with inverse elements, and the
identity wherever two positions are adjacent. -/
theorem exists_darts (hadj : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y))
    (hinv : ∀ (g : O) ⦃x y : X⦄, T.Adj x y → g • x = y → g • y ≠ x)
    (hfin : ∃ s : Finset (X × X), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s) {n : ℕ}
    (pos : Fin n → X) (hpos : ∀ v w (g : O), g • pos v = pos w → v = w)
    (hcov : ∀ x, ∃ v, ∃ g : O, g • pos v = x) :
    ∃ (m : ℕ) (src : Fin m → Fin n) (rev : Fin m → Fin m) (elem : Fin m → O),
      (∀ d, rev (rev d) = d) ∧ (∀ d, rev d ≠ d) ∧ (∀ d, elem (rev d) = (elem d)⁻¹) ∧
      (∀ d, T.Adj (pos (src d)) (elem d • pos (src (rev d)))) ∧
      (∀ v x, T.Adj (pos v) x → ∃ d, src d = v ∧
        ∃ g : O, g • pos v = pos v ∧ g • elem d • pos (src (rev d)) = x) ∧
      (∀ d d' (g : O), src d = src d' → g • pos (src d) = pos (src d) →
        g • elem d • pos (src (rev d)) = elem d' • pos (src (rev d')) → d = d') ∧
      ∀ v w, T.Adj (pos v) (pos w) → ∃ d, src d = v ∧ src (rev d) = w ∧ elem d = 1 := by
  classical
  obtain ⟨s, hs⟩ := hfin
  let mk : X × X → orbitRel.Quotient O (X × X) := Quotient.mk''
  have hmk : ∀ {p q}, mk p = mk q ↔ ∃ g : O, g • q.1 = p.1 ∧ g • q.2 = p.2 := fun {p q} =>
    (Quotient.eq''.trans (Iff.trans orbitRel_apply mem_orbit_iff)).trans
      (exists_congr fun g => Prod.ext_iff)
  let E : Set (orbitRel.Quotient O (X × X)) := {e | ∃ p : X × X, T.Adj p.1 p.2 ∧ mk p = e}
  have : Finite E := by
    refine ((s.finite_toSet.image mk).subset ?_).to_subtype
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨g, hg⟩ := hs _ _ hp
    exact ⟨_, hg, hmk.2 ⟨g, rfl, rfl⟩⟩
  have hswap : ∀ {p q : X × X}, mk p = mk q → mk p.swap = mk q.swap := fun h => by
    obtain ⟨g, h1, h2⟩ := hmk.1 h
    exact hmk.2 ⟨g, h2, h1⟩
  let P : E → O → Prop := fun e g => ∃ v w, mk (pos v, g • pos w) = e.1
  have huniq : ∀ {g g' : O} {v w v' w'}, mk (pos v, g • pos w) = mk (pos v', g' • pos w') →
      v = v' ∧ w = w' := fun {g g' v w v' w'} h => by
    obtain ⟨k, h1, h2⟩ := hmk.1 h
    refine ⟨(hpos _ _ k h1).symm, (hpos w' w (g⁻¹ * k * g') ?_).symm⟩
    rw [mul_smul, mul_smul, h2, inv_smul_smul]
  have hP : ∀ e, ∃ g, P e g := by
    rintro ⟨_, ⟨x, y⟩, -, rfl⟩
    obtain ⟨v, h, hv⟩ := hcov x
    obtain ⟨w, k, hw⟩ := hcov y
    exact ⟨h⁻¹ * k, v, w, hmk.2 ⟨h⁻¹, by simp [← hv], by simp [← hw, mul_smul]⟩⟩
  let sw : E → E := fun e => ⟨mk e.2.choose.swap, _, e.2.choose_spec.1.symm, rfl⟩
  have hsw : ∀ (e : E) p, mk p = e.1 → (sw e).1 = mk p.swap := fun e p hp =>
    hswap (e.2.choose_spec.2.trans hp.symm)
  have hsw2 : ∀ e, sw (sw e) = e := fun e => Subtype.ext <| by
    obtain ⟨p, -, hp⟩ := e.2
    rw [hsw (sw e) p.swap (hsw e p hp).symm, Prod.swap_swap, hp]
  have hswne : ∀ e, sw e ≠ e := fun e h => by
    obtain ⟨p, hadjp, hp⟩ := e.2
    have h' := hp.trans ((congrArg Subtype.val h).symm.trans (hsw e p hp))
    obtain ⟨g, h1, h2⟩ := hmk.1 h'
    exact hinv g hadjp h2 h1
  have hPsw : ∀ e g, P e g → P (sw e) g⁻¹ := fun e g ⟨v, w, h⟩ => by
    refine ⟨w, v, ?_⟩
    rw [hsw e _ h]
    exact hmk.2 ⟨g⁻¹, by simp, by simp⟩
  let x₀ : E → O := fun e => if P e 1 then 1 else (hP e).choose
  have hx₀ : ∀ e, P e (x₀ e) := fun e => by
    by_cases h : P e 1
    · simp [x₀, h]
    · simpa [x₀, h] using (hP e).choose_spec
  let ord := Finite.equivFin E
  let el : E → O := fun e => if ord e < ord (sw e) then x₀ e else (x₀ (sw e))⁻¹
  have hel : ∀ e, P e (el e) := fun e => by
    by_cases h : ord e < ord (sw e)
    · rw [show el e = x₀ e from if_pos h]
      exact hx₀ e
    · rw [show el e = (x₀ (sw e))⁻¹ from if_neg h]
      simpa [hsw2] using hPsw _ _ (hx₀ (sw e))
  have hel1 : ∀ e, P e 1 → el e = 1 := fun e h => by
    have h' : P (sw e) 1 := by simpa using hPsw e 1 h
    simp [el, x₀, h, h']
  have helsw : ∀ e, el (sw e) = (el e)⁻¹ := fun e => by
    rcases lt_or_gt_of_ne (fun h => hswne e (ord.injective h)) with h | h
    · dsimp only [el]
      simp only [hsw2, if_neg (not_lt.2 h.le), if_pos h, inv_inv]
    · dsimp only [el]
      simp only [hsw2, if_neg (not_lt.2 h.le), if_pos h]
  choose src tgt hrep using hel
  have htgt : ∀ e, src (sw e) = tgt e := fun e => by
    refine (huniq (g := el (sw e)) (g' := (el e)⁻¹) (w := tgt (sw e)) (w' := src e) ?_).1
    rw [hrep, hsw e _ (hrep e)]
    exact hmk.2 ⟨el e, by simp, by simp⟩
  have hadj' : ∀ e, T.Adj (pos (src e)) (el e • pos (tgt e)) := fun e => by
    obtain ⟨p, hp, hpe⟩ := e.2
    obtain ⟨g, h1, h2⟩ := hmk.1 ((hrep e).trans hpe.symm)
    simpa [h1, h2] using hadj g hp
  let f := ord.symm
  refine ⟨_, fun i => src (f i), fun i => ord (sw (f i)), fun i => el (f i), fun i => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_, fun v x hx => ?_, fun i j g hs' h1 h2 => ?_,
    fun v w hvw => ?_⟩
  all_goals simp only [f, Equiv.symm_apply_apply, htgt] at *
  · rw [hsw2, ord.apply_symm_apply]
  · exact fun h => hswne _ (ord.injective (by rw [h, ord.apply_symm_apply]))
  · exact helsw _
  · exact hadj' _
  · refine ⟨ord ⟨_, (pos v, x), hx, rfl⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    set e : E := ⟨mk (pos v, x), (pos v, x), hx, rfl⟩
    obtain ⟨g, h1, h2⟩ := hmk.1 (hrep e).symm
    have hv := hpos _ _ g h1
    rw [hv] at h1
    exact ⟨hv, g, h1, h2⟩
  · refine ord.symm.injective (Subtype.ext ?_)
    rw [← hrep (ord.symm i), ← hrep (ord.symm j)]
    exact hmk.2 ⟨g⁻¹, by rw [← hs']; exact inv_smul_eq_iff.2 h1.symm, inv_smul_eq_iff.2 h2.symm⟩
  · refine ⟨ord ⟨_, (pos v, pos w), hvw, rfl⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    set e : E := ⟨mk (pos v, pos w), (pos v, pos w), hvw, rfl⟩
    have h1 : el e = 1 := hel1 e ⟨v, w, by rw [one_smul]⟩
    obtain ⟨hv, hw⟩ := huniq (g := el e) (g' := 1) (v' := v) (w' := w) (by rw [hrep e, one_smul])
    exact ⟨hv, hw, h1⟩

/-- **An action on a tree realises a finite graph of groups.** -/
theorem exists_realisation (hT : T.IsTree)
    (hadj : ∀ (g : O) {x y : X}, T.Adj x y → T.Adj (g • x) (g • y))
    (hinv : ∀ (g : O) ⦃x y : X⦄, T.Adj x y → g • x = y → g • y ≠ x)
    (hfin : ∃ s : Finset (X × X), ∀ x y, T.Adj x y → ∃ g : O, (g • x, g • y) ∈ s) :
    ∃ (n m : ℕ) (Γ : GraphGroup O (Fin n) (Fin m)), Nonempty (Realisation Γ O T) := by
  obtain ⟨n, pos, root, rank, hpos, hcov, hpar⟩ := exists_positions hT hadj hfin
  obtain ⟨m, src, rev, elem, h_rev, h_ne, h_elem, h_adj, h_cover, h_inj, h_one⟩ :=
    exists_darts hadj hinv hfin pos hpos hcov
  choose par hrank hparadj using hpar
  choose parent hp1 hp2 hp3 using fun v h => h_one _ _ (hparadj v h)
  let L : Layout O T (Fin n) (Fin m) :=
    { pos := pos
      root := root
      rank := rank
      src := src
      rev := rev
      elem := elem
      parent := parent
      rev_rev := h_rev
      rev_ne := h_ne
      elem_rev := h_elem
      src_rev_parent := hp2
      rank_parent := fun v h => by rw [hp1]; exact hrank v h
      elem_parent := hp3
      adj := h_adj
      pos_inj := hpos
      pos_cover := hcov
      dart_cover := h_cover
      dart_inj := h_inj }
  exact ⟨n, m, L.graph, ⟨L.realisation⟩⟩

end LowDimensionalTopology.GraphGroup
