import Canon.Other.Proofs.Knot.Diagram.Smoothing
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula

/-!
# Smoothings of planar codes are planar

In a planar code every circulation on the edges has a potential on the faces. A circulation of a
smoothed code extends along the arcs at the smoothed crossing to one of the code, and its potential
takes the same value on the two corners that the smoothing joins, so it restricts to the smoothed
code.
-/

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram}

/-- Every circulation of a planar code has a potential on its faces. -/
theorem IsPlanar.exists_potential (hD : D.IsPlanar) {z : Fin D.numCrossings × Fin 4 → ℝ}
    (hz : ∀ x, z (D.edge x) = -z x) (hz' : ∀ c, ∑ s, z (c, s) = 0) :
    ∃ ψ : Fin D.numCrossings × Fin 4 → ℝ,
      (∀ x, ψ (D.turn (D.edge x)) = ψ x) ∧ ∀ x, ψ (D.edge x) - ψ x = z x := by
  have hle : LinearMap.range D.faceDifference ≤ D.circulations := fun _ ⟨f, hf⟩ =>
    hf ▸ D.faceDifference_mem_circulations f
  have h₁ := D.finrank_range_faceDifference
  have h₂ := D.finrank_circulations
  simp only [IsPlanar] at hD
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨f, hf⟩ := heq.ge (mem_circulations_iff.2 ⟨hz, hz'⟩)
  exact ⟨fun x => f (Quotient.mk'' x),
    fun x => congrArg f (Quotient.sound (Relation.EqvGen.symm _ _ (.rel _ _ (Or.inl rfl)))),
    fun x => congrFun hf x⟩

section Extend

variable {c : Fin D.numCrossings} {b : Bool}
  {z' : Fin (D.numCrossings - 1) × Fin 4 → ℝ}

/-- A function of the slots of a smoothed code, continued to the slots of the smoothed crossing
along the runs of edges and arcs, with zero on the loops that stay at the crossing. -/
noncomputable def extendChain (c : Fin D.numCrossings) (b : Bool)
    (z' : Fin (D.numCrossings - 1) × Fin 4 → ℝ) (x : Fin D.numCrossings × Fin 4) : ℝ :=
  if h : (D.bypass c b x).1 = c then 0 else -z' (D.slotsAway c ⟨_, h⟩)

/-- The continued function agrees with the given one away from the smoothed crossing. -/
theorem extendChain_apply_away (hz : ∀ y, z' ((D.smooth c b).edge y) = -z' y)
    (x : {x : Fin D.numCrossings × Fin 4 // x.1 ≠ c}) :
    D.extendChain c b z' x = z' (D.slotsAway c x) := by
  have e : (D.smooth c b).edge (D.slotsAway c x) =
      D.slotsAway c ⟨D.bypass c b x, (bypass_spec c b x.2).1⟩ :=
    congrArg (fun w => D.slotsAway c (D.bypassPerm c b w)) ((D.slotsAway c).symm_apply_apply x)
  rw [extendChain, dif_neg (bypass_spec c b x.2).1]
  have := hz (D.slotsAway c x)
  erw [e] at this
  linarith

/-- If the run from a slot at `c` has not left `c` after two edges then it never does. -/
theorem bypass_fst_eq {u : Fin D.numCrossings × Fin 4} (hu : u.1 = c) (h₁ : (D.edge u).1 = c)
    (h₂ : (D.edge (D.arcPartner b (D.edge u))).1 = c) : (D.bypass c b u).1 = c := by
  simp only [bypass, h₁, h₂, ne_eq, not_true_eq_false, if_false]
  set v := D.edge u
  set w := D.edge (D.arcPartner b v)
  by_cases hv : v = D.arcPartner b u
  · have hw : w = v := by simp only [w, hv, D.arcPartner_arcPartner]; exact hv
    rw [hw]
    exact h₂
  · rcases D.eq_of_fst_eq b (h₁.trans hu.symm) (h₂.trans hu.symm) (D.edge_ne u) hv with
      h | h | h | h
    · exact absurd (D.edge.injective (h.trans (D.edge_edge u).symm)) (D.arcPartner_ne b v)
    · rw [h, D.arcPartner_arcPartner]
      exact h₁
    · exact absurd (D.edge.injective h)
        fun e => hv (by rw [← e, D.arcPartner_arcPartner])
    · exact absurd h (D.edge_ne _)

/-- The continued function is odd along the arcs at the smoothed crossing. -/
theorem extendChain_arcPartner (hz : ∀ y, z' ((D.smooth c b).edge y) = -z' y)
    {u : Fin D.numCrossings × Fin 4} (hu : u.1 = c) :
    D.extendChain c b z' (D.arcPartner b u) = -D.extendChain c b z' u := by
  have key : ∀ u : Fin D.numCrossings × Fin 4, u.1 = c → (D.edge u).1 ≠ c →
      D.extendChain c b z' (D.arcPartner b u) = -D.extendChain c b z' u := by
    intro u hu h₁
    have e : D.bypass c b u = D.edge u := if_pos h₁
    have hw := extendChain_apply_away hz ⟨D.edge u, h₁⟩
    have e' : D.bypass c b (D.arcPartner b u) = D.bypass c b (D.edge u) := by
      obtain ⟨hne, -, -⟩ := bypass_spec c b h₁
      revert hne
      simp only [bypass, D.edge_edge, hu, ne_eq, not_true_eq_false, if_false]
      split_ifs <;> simp_all
    have h₂ : D.extendChain c b z' (D.arcPartner b u) = D.extendChain c b z' (D.edge u) := by
      simp only [extendChain, e']
    have h₃ : D.extendChain c b z' u = -z' (D.slotsAway c ⟨D.edge u, h₁⟩) := by
      simp only [extendChain, e, h₁, dif_neg, not_false_eq_true]
    rw [h₂, hw, h₃, neg_neg]
  by_cases h₁ : (D.edge u).1 = c
  swap
  · exact key u hu h₁
  by_cases h₂ : (D.edge (D.arcPartner b u)).1 = c
  swap
  · have := key (D.arcPartner b u) hu h₂
    rw [D.arcPartner_arcPartner] at this
    linarith
  have hloop : ∀ w : Fin D.numCrossings × Fin 4, w.1 = c → (D.edge w).1 = c →
      (D.edge (D.arcPartner b w)).1 = c → (D.bypass c b w).1 = c := by
    intro w hw h₁ h₂
    refine bypass_fst_eq hw h₁ ?_
    by_cases hv : D.edge w = D.arcPartner b w
    · rw [hv, D.arcPartner_arcPartner]
      exact h₁
    rcases D.eq_of_fst_eq b (h₁.trans hw.symm) (h₂.trans hw.symm) (D.edge_ne w) hv with
      h | h | h | h
    · exact absurd (D.edge.injective (show D.edge (D.edge w) = D.edge (D.arcPartner b w) by
        rw [h, D.edge_edge])) hv
    · exact absurd h (D.edge_ne _)
    · exact absurd (D.edge.injective h) (D.arcPartner_ne b w)
    · rw [← h, D.edge_edge]
      exact hw
  have h₃ := hloop u hu h₁ h₂
  have h₄ := hloop (D.arcPartner b u) hu h₂ (by rwa [D.arcPartner_arcPartner])
  simp [extendChain, h₃, h₄]

/-- The continued function is odd along edges. -/
theorem extendChain_edge (hz : ∀ y, z' ((D.smooth c b).edge y) = -z' y)
    (x : Fin D.numCrossings × Fin 4) :
    D.extendChain c b z' (D.edge x) = -D.extendChain c b z' x := by
  have key : ∀ x : Fin D.numCrossings × Fin 4, (D.edge x).1 ≠ c →
      D.extendChain c b z' (D.edge x) = -D.extendChain c b z' x := by
    intro x h
    have e : D.bypass c b x = D.edge x := if_pos h
    rw [extendChain_apply_away hz ⟨_, h⟩]
    simp only [extendChain, e, h, dif_neg, not_false_eq_true, neg_neg]
  by_cases h₁ : (D.edge x).1 = c
  swap
  · exact key x h₁
  by_cases hx : x.1 = c
  swap
  · have := key (D.edge x) (by rwa [D.edge_edge])
    rw [D.edge_edge] at this
    linarith
  -- both ends of the edge are at the crossing
  have hneg := extendChain_arcPartner hz (u := D.edge x) h₁
  by_cases h₂ : (D.edge (D.arcPartner b (D.edge x))).1 = c
  · have hb := bypass_fst_eq hx h₁ h₂
    have hb' : (D.bypass c b (D.edge x)).1 = c := by
      refine bypass_fst_eq h₁ (by rwa [D.edge_edge]) ?_
      rw [D.edge_edge]
      have := bypass_fst_eq hx h₁ h₂
      simp only [bypass, h₁, h₂, ne_eq, not_true_eq_false, if_false] at this
      by_cases hv : D.edge x = D.arcPartner b x
      · rw [← hv, D.edge_edge]
        exact hx
      rcases D.eq_of_fst_eq b (h₁.trans hx.symm) (h₂.trans hx.symm) (D.edge_ne x) hv with
        h | h | h | h
      · exact absurd (D.edge.injective (h.trans (D.edge_edge x).symm)) (D.arcPartner_ne b _)
      · rw [← h, D.edge_edge]
        exact h₁
      · exact absurd (D.edge.injective h) fun e =>
          hv ((D.arcPartner_arcPartner b (D.edge x)).symm.trans (congrArg _ e))
      · exact absurd h (D.edge_ne _)
    simp [extendChain, hb, hb']
  · have e : D.extendChain c b z' x = D.extendChain c b z' (D.arcPartner b (D.edge x)) := by
      have e₁ : D.bypass c b x = D.edge (D.arcPartner b (D.edge x)) := by simp [bypass, h₁, h₂]
      have e₂ : D.bypass c b (D.arcPartner b (D.edge x)) = D.edge (D.arcPartner b (D.edge x)) :=
        if_pos h₂
      simp only [extendChain, e₁, e₂]
    linarith

end Extend

/-- The potential of a chain that changes sign along the arcs at `c` has one value on the corners
joined by the smoothing. -/
theorem potential_arcPartner {c : Fin D.numCrossings} {b : Bool}
    {z ψ : Fin D.numCrossings × Fin 4 → ℝ} (hturn : ∀ y, ψ (D.turn y) = ψ y + z y)
    (harc : ∀ u, u.1 = c → z (D.arcPartner b u) = -z u)
    {u : Fin D.numCrossings × Fin 4} (hu : u.1 = c) :
    ψ (D.arcPartner b u) = ψ (D.turn u) := by
  obtain ⟨d, s⟩ := u
  obtain rfl : d = c := hu
  have t0 := hturn (d, 0)
  have t1 := hturn (d, 1)
  have t2 := hturn (d, 2)
  have t3 := hturn (d, 3)
  have a0 := harc (d, 0) rfl
  have a1 := harc (d, 1) rfl
  have a2 := harc (d, 2) rfl
  simp only [turn, show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl] at t0 t1 t2 t3
  fin_cases s <;> cases b <;>
    simp [arcPartner, smoothPartner, turn] at a0 a1 a2 ⊢ <;> linarith

/-- A smoothing of a planar code is planar. -/
theorem IsPlanar.smooth (hD : D.IsPlanar) (c : Fin D.numCrossings) (b : Bool) :
    (D.smooth c b).IsPlanar := by
  refine isPlanar_of_exists_potential fun z' hz₁ hz₂ => ?_
  let z' : Fin (D.numCrossings - 1) × Fin 4 → ℝ := z'
  set z := D.extendChain c b z'
  have haway := extendChain_apply_away (D := D) (c := c) (b := b) (z' := z') hz₁
  have harc : ∀ u, u.1 = c → z (D.arcPartner b u) = -z u :=
    fun u hu => extendChain_arcPartner hz₁ hu
  have hsum : ∀ d, ∑ s, z (d, s) = 0 := by
    intro d
    by_cases hd : d = c
    · have a0 := harc (d, 0) hd
      have a1 := harc (d, 1) hd
      have a2 := harc (d, 2) hd
      rw [Fin.sum_univ_four]
      cases b <;> simp [arcPartner, smoothPartner] at a0 a1 a2 <;> linarith
    · refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (hz₂ (skipEquiv c ⟨d, hd⟩))
      exact haway ⟨(d, s), hd⟩
  obtain ⟨ψ, hface, hjump⟩ := hD.exists_potential (extendChain_edge hz₁) hsum
  have hturn : ∀ y, ψ (D.turn y) = ψ y + z y := by
    intro y
    have h₁ := hface (D.edge y)
    have h₂ := hjump y
    rw [D.edge_edge] at h₁
    linarith
  let ι : Fin (D.numCrossings - 1) × Fin 4 → Fin D.numCrossings × Fin 4 :=
    fun y => ((D.slotsAway c).symm y).1
  refine ⟨fun y => ψ (ι y), ?_⟩
  have hrun : ∀ y, ψ (D.bypass c b (ι y)) - ψ (ι y) = z (ι y) ∧
      ψ (D.turn (D.bypass c b (ι y))) = ψ (ι y) := by
    intro y
    set x := ι y
    let P := fun q => ψ q - ψ x = z x ∧ ψ (D.turn q) = ψ x ∧ z q = -z x
    have h₀ : P (D.edge x) := ⟨hjump x, hface x, extendChain_edge hz₁ x⟩
    have hstep : ∀ q, q.1 = c → P q → P (D.edge (D.arcPartner b q)) := by
      intro q hq ⟨h₁, h₂, h₃⟩
      have e₁ := potential_arcPartner hturn harc hq
      have e₂ := harc q hq
      have e₃ := hjump (D.arcPartner b q)
      refine ⟨by linarith, ?_, ?_⟩
      · rw [hface, e₁, h₂]
      · rw [show z (D.edge _) = _ from extendChain_edge hz₁ _]
        linarith
    suffices P (D.bypass c b x) from ⟨this.1, this.2.1⟩
    simp only [bypass]
    split_ifs with h₁ h₂
    · exact h₀
    · exact hstep _ (not_not.1 h₁) h₀
    · exact hstep _ (not_not.1 h₂) (hstep _ (not_not.1 h₁) h₀)
  have hι : ∀ y, ι ((D.smooth c b).edge y) = D.bypass c b (ι y) := fun y => by
    show ((D.slotsAway c).symm (D.slotsAway c _)).1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨fun y => ?_, fun y => ?_⟩
  · show ψ (ι ((D.smooth c b).turn ((D.smooth c b).edge y))) = ψ (ι y)
    have : ι ((D.smooth c b).turn ((D.smooth c b).edge y)) =
        D.turn (ι ((D.smooth c b).edge y)) := rfl
    rw [this, hι]
    exact (hrun y).2
  · show ψ (ι ((D.smooth c b).edge y)) - ψ (ι y) = z' y
    rw [hι, (hrun y).1]
    exact (haway ((D.slotsAway c).symm y)).trans (congrArg z' ((D.slotsAway c).apply_symm_apply y))

end Canon.UnorientedDiagram
