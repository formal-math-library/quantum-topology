import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.EulerFormula
import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.SmoothingPlanar

/-!
# A kink can be put on any edge of a planar code

A new crossing on an edge, two adjacent slots joined by a monogon and the other two to the ends
of the edge, keeps a code planar: a potential of the old code extends to the new faces. Erasing
the new crossing gives back the old code.

## Main results

* `Canon.UnorientedDiagram.IsPlanar.exists_kink`
-/

noncomputable section

namespace Canon.UnorientedDiagram

/-- The four slots of a crossing. -/
private theorem four_cases : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide

variable (D : UnorientedDiagram) (x₀ : Fin D.numCrossings × Fin 4)

/-- An old slot in the code with one crossing more. -/
def oldSlot (y : Fin D.numCrossings × Fin 4) : Fin (D.numCrossings + 1) × Fin 4 :=
  (y.1.castSucc, y.2)

/-- The edges after a kink is put on the edge at `x₀`. -/
def kinkEdge (x : Fin (D.numCrossings + 1) × Fin 4) : Fin (D.numCrossings + 1) × Fin 4 :=
  Fin.lastCases
    (![(Fin.last _, 1), (Fin.last _, 0), D.oldSlot x₀, D.oldSlot (D.edge x₀)] x.2)
    (fun c => if (c, x.2) = x₀ then (Fin.last _, 2)
      else if (c, x.2) = D.edge x₀ then (Fin.last _, 3) else D.oldSlot (D.edge (c, x.2))) x.1

/-- The new edges at an old slot. -/
theorem kinkEdge_old (y : Fin D.numCrossings × Fin 4) :
    D.kinkEdge x₀ (D.oldSlot y) = if y = x₀ then (Fin.last _, 2)
      else if y = D.edge x₀ then (Fin.last _, 3) else D.oldSlot (D.edge y) := by
  simp [kinkEdge, oldSlot]

/-- The new edges at the kink. -/
theorem kinkEdge_last (s : Fin 4) :
    D.kinkEdge x₀ (Fin.last _, s) =
      ![(Fin.last _, 1), (Fin.last _, 0), D.oldSlot x₀, D.oldSlot (D.edge x₀)] s := by
  simp [kinkEdge]

/-- The new edges pair the slots. -/
theorem kinkEdge_kinkEdge (x) : D.kinkEdge x₀ (D.kinkEdge x₀ x) = x := by
  have hne : D.edge x₀ ≠ x₀ := D.edge_ne x₀
  obtain ⟨c, s⟩ := x
  induction c using Fin.lastCases with
  | last =>
    rw [kinkEdge_last]
    obtain rfl | rfl | rfl | rfl := four_cases s
    · exact (D.kinkEdge_last x₀ 1).trans rfl
    · exact (D.kinkEdge_last x₀ 0).trans rfl
    · exact (D.kinkEdge_old x₀ x₀).trans (if_pos rfl)
    · exact (D.kinkEdge_old x₀ _).trans ((if_neg hne).trans (if_pos rfl))
  | cast c =>
    show D.kinkEdge x₀ (D.kinkEdge x₀ (D.oldSlot (c, s))) = D.oldSlot (c, s)
    rw [kinkEdge_old]
    split_ifs with h h'
    · exact (D.kinkEdge_last x₀ 2).trans (congrArg D.oldSlot h.symm)
    · exact (D.kinkEdge_last x₀ 3).trans (congrArg D.oldSlot h'.symm)
    · rw [kinkEdge_old, if_neg, if_neg, D.edge_edge]
      · exact fun e => h (D.edge.injective e)
      · exact fun e => h' (by rw [← e, D.edge_edge])

/-- No new edge joins a slot to itself. -/
theorem kinkEdge_ne (x) : D.kinkEdge x₀ x ≠ x := by
  obtain ⟨c, s⟩ := x
  induction c using Fin.lastCases with
  | last =>
    rw [kinkEdge_last]
    obtain rfl | rfl | rfl | rfl := four_cases s
    all_goals intro h
    all_goals have h1 := congrArg Prod.fst h
    all_goals have h2 := congrArg Prod.snd h
    all_goals simp [oldSlot, Fin.castSucc_ne_last] at h1 h2
  | cast c =>
    show D.kinkEdge x₀ (D.oldSlot (c, s)) ≠ D.oldSlot (c, s)
    rw [kinkEdge_old]
    split_ifs with h h' <;> intro e <;> have e1 := congrArg Prod.fst e <;>
      simp [oldSlot] at e1 e
    · exact (Fin.castSucc_ne_last c e1.symm)
    · exact (Fin.castSucc_ne_last c e1.symm)
    · exact D.edge_ne (c, s) (Prod.ext e1 e.2)

/-- The code with a kink on the edge at `x₀`. -/
def insertKink : UnorientedDiagram where
  numCrossings := D.numCrossings + 1
  numFreeCircles := D.numFreeCircles
  edge := Function.Involutive.toPerm _ (D.kinkEdge_kinkEdge x₀)
  edge_edge := D.kinkEdge_kinkEdge x₀
  edge_ne := D.kinkEdge_ne x₀

/-- A kink keeps a code planar. -/
theorem IsPlanar.insertKink {D : UnorientedDiagram} (hD : D.IsPlanar)
    (x₀ : Fin D.numCrossings × Fin 4) : (D.insertKink x₀).IsPlanar := by
  set y₀ := D.edge x₀ with hy₀
  refine isPlanar_of_exists_potential fun (z : Fin (D.numCrossings + 1) × Fin 4 → ℝ)
    (hz : ∀ x, z (D.kinkEdge x₀ x) = -z x)
    (hz' : ∀ c : Fin (D.numCrossings + 1), ∑ s, z (c, s) = 0) => ?_
  have h01 := hz (Fin.last _, 0)
  have h2 := hz (Fin.last _, 2)
  have h3 := hz (Fin.last _, 3)
  have hsum := hz' (Fin.last _)
  rw [Fin.sum_univ_four] at hsum
  simp only [kinkEdge_last, Matrix.cons_val] at h01 h2 h3
  rw [h01] at hsum
  have hxy : z (D.oldSlot y₀) = -z (D.oldSlot x₀) := by
    rw [hy₀]; linarith
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hD.exists_potential (z := fun y => z (D.oldSlot y))
    (fun y => by
      by_cases h : y = x₀
      · subst h; exact hxy
      by_cases h' : y = y₀
      · subst h'
        rw [hy₀, D.edge_edge, ← hy₀]
        linarith
      have := hz (D.oldSlot y)
      rwa [kinkEdge_old, if_neg h, if_neg (hy₀ ▸ h')] at this)
    fun c => hz' c.castSucc
  let φ : Fin (D.numCrossings + 1) × Fin 4 → ℝ := fun x =>
    Fin.lastCases (![ψ y₀, ψ y₀ + z (Fin.last _, 0), ψ y₀, ψ x₀] x.2) (fun c => ψ (c, x.2)) x.1
  have hold : ∀ y, φ (D.oldSlot y) = ψ y := fun y => by simp [φ, oldSlot]
  have hlast : ∀ s, φ (Fin.last _, s) = ![ψ y₀, ψ y₀ + z (Fin.last _, 0), ψ y₀, ψ x₀] s :=
    fun s => by
    simp [φ]
  have hturn : ∀ y, (D.insertKink x₀).turn (D.oldSlot y) = D.oldSlot (D.turn y) :=
    fun _ => rfl
  have hturn' : ∀ s : Fin 4,
      (D.insertKink x₀).turn ((Fin.last _, s) : Fin (D.numCrossings + 1) × Fin 4) =
      ((Fin.last _, s + 1) : Fin (D.numCrossings + 1) × Fin 4) := fun _ => rfl
  have hx := hψ₂ x₀
  have hfx := hψ₁ x₀
  have hfy := hψ₁ y₀
  rw [← hy₀] at hx hfx
  rw [show D.edge y₀ = x₀ by rw [hy₀, D.edge_edge]] at hfy
  refine ⟨φ, fun (x : Fin (D.numCrossings + 1) × Fin 4) => ?_,
    fun (x : Fin (D.numCrossings + 1) × Fin 4) => ?_⟩
  · show φ ((D.insertKink x₀).turn (D.kinkEdge x₀ x)) = φ x
    obtain ⟨c, s⟩ := x
    induction c using Fin.lastCases with
    | last =>
      rw [kinkEdge_last, hlast]
      obtain rfl | rfl | rfl | rfl := four_cases s
      · exact ((congrArg φ (hturn' 1)).trans (hlast _)).trans rfl
      · exact ((congrArg φ (hturn' 0)).trans (hlast _)).trans rfl
      · exact ((congrArg φ (hturn x₀)).trans (hold _)).trans hfy
      · exact ((congrArg φ (hturn y₀)).trans (hold _)).trans hfx
    | cast c =>
      show φ ((D.insertKink x₀).turn (D.kinkEdge x₀ (D.oldSlot (c, s)))) = φ (D.oldSlot (c, s))
      rw [kinkEdge_old, hold]
      split_ifs with h h'
      · rw [h]; exact ((congrArg φ (hturn' 2)).trans (hlast _)).trans rfl
      · rw [h']; exact ((congrArg φ (hturn' 3)).trans (hlast _)).trans rfl
      · rw [hturn, hold]; exact hψ₁ _
  · show φ (D.kinkEdge x₀ x) - φ x = z x
    obtain ⟨c, s⟩ := x
    induction c using Fin.lastCases with
    | last =>
      rw [kinkEdge_last, hlast]
      obtain rfl | rfl | rfl | rfl := four_cases s
      all_goals simp only [Matrix.cons_val, hold, hlast]
      · ring
      · linarith
      · linarith
      · linarith
    | cast c =>
      show φ (D.kinkEdge x₀ (D.oldSlot (c, s))) - φ (D.oldSlot (c, s)) = z (D.oldSlot (c, s))
      rw [kinkEdge_old, hold]
      split_ifs with h h'
      · rw [h, hlast]; simp only [Matrix.cons_val]; linarith
      · rw [h', hlast, ← hy₀]; simp only [Matrix.cons_val]; linarith
      · rw [hold]; exact hψ₂ _

/-- Any edge of a planar code takes a kink, whose erasure gives the code back. -/
theorem IsPlanar.exists_kink {D : UnorientedDiagram} (hD : D.IsPlanar)
    (x₀ : Fin D.numCrossings × Fin 4) :
    ∃ (U D' : UnorientedDiagram) (c : Fin U.numCrossings) (s : Fin 4)
      (e : Fin D'.numCrossings → Fin U.numCrossings),
      U.IsPlanar ∧ U.IsKink c s ∧ U.IsErasure {c} D' e ∧ D'.IsIso D := by
  let u : Fin (D.insertKink x₀).numCrossings := Fin.last D.numCrossings
  obtain ⟨D', e, hE⟩ := exists_isErasure (D.insertKink x₀) {u}
  refine ⟨_, D', u, 0, e, hD.insertKink x₀, D.kinkEdge_last x₀ 0, hE, ?_⟩
  have hne : ∀ d, (e d : Fin (D.numCrossings + 1)) ≠ Fin.last D.numCrossings := fun d h =>
    hE.apply_not_mem d (Finset.mem_singleton.2 h)
  have hcast : ∀ d, ((e d : Fin (D.numCrossings + 1)).castPred (hne d)).castSucc = e d := fun d =>
    Fin.castSucc_castPred _ _
  let φ : Fin D'.numCrossings ≃ Fin D.numCrossings := Equiv.ofBijective
    (fun d => (e d : Fin (D.numCrossings + 1)).castPred (hne d))
    ⟨fun d d' h => hE.injective (by
      have := congrArg Fin.castSucc h
      rwa [hcast, hcast] at this), fun c => by
      obtain ⟨d, hd⟩ := (hE.mem_range c.castSucc).2 (fun h =>
        Fin.castSucc_ne_last c (Finset.mem_singleton.1 h))
      exact ⟨d, Fin.castSucc_injective _ ((hcast d).trans hd)⟩⟩
  have hmap : ∀ y, Prod.map e id y = D.oldSlot (φ y.1, y.2) := fun y =>
    Prod.ext (hcast y.1).symm rfl
  set R := (D.insertKink x₀).throughSetoid {u}
  have hR1 : ∀ x : Fin (D.numCrossings + 1) × Fin 4, R x (D.kinkEdge x₀ x) := fun x =>
    .rel _ _ (Or.inl rfl)
  have hR2 : ∀ s : Fin 4, R ((Fin.last _, s) : Fin (D.numCrossings + 1) × Fin 4)
      ((Fin.last _, s + 2) : Fin (D.numCrossings + 1) × Fin 4) := fun s =>
    .rel _ _ (Or.inr (by
      show (D.insertKink x₀).passThrough {u} (u, s) = (u, s + 2)
      rw [passThrough]
      exact if_pos (Finset.mem_singleton_self u)))
  have hxy : R (D.oldSlot x₀) (D.oldSlot (D.edge x₀)) := by
    have a := hR1 (D.oldSlot x₀)
    rw [kinkEdge_old, if_pos rfl] at a
    have b := hR1 (Fin.last _, (0 : Fin 4))
    rw [kinkEdge_last] at b
    have c' := hR1 (Fin.last _, (3 : Fin 4))
    rw [kinkEdge_last] at c'
    exact R.trans' (R.trans' (R.trans' (R.trans' a (R.symm' (hR2 0))) b) (hR2 1)) c'
  refine isIso_iff.2 ⟨?_, φ, fun _ => false, fun y => ?_⟩
  · rw [hE.numFreeCircles_eq]
    suffices hE.isStopAt.numLost (D.insertKink x₀).edge = 0 by
      rw [this]; rfl
    refine Nat.card_eq_zero.2 (Or.inl ⟨fun q => ?_⟩)
    obtain ⟨q, hq⟩ := q
    induction q using Quotient.inductionOn with | h x => ?_
    have key : ∀ y : Fin D.numCrossings × Fin 4, ¬ R x (D.oldSlot y) := fun y hy => by
      refine hq (φ.symm y.1, y.2) (Quotient.sound ?_)
      rwa [hmap, φ.apply_symm_apply]
    obtain ⟨c, s⟩ := (x : Fin (D.numCrossings + 1) × Fin 4)
    induction c using Fin.lastCases with
    | last =>
      have a := hR1 (Fin.last _, (2 : Fin 4))
      rw [kinkEdge_last] at a
      have b := hR1 (Fin.last _, (3 : Fin 4))
      rw [kinkEdge_last] at b
      obtain rfl | rfl | rfl | rfl := four_cases s
      · exact key _ (R.trans' (hR2 0) a)
      · exact key _ (R.trans' (hR2 1) b)
      · exact key _ a
      · exact key _ b
    | cast c => exact key (c, s) (R.refl' _)
  · have hz : ∀ w, slotEquiv (D' := D) φ (fun _ => false) w = (φ w.1, w.2) := fun w =>
      Prod.ext rfl (add_zero w.2)
    rw [hz, hz]
    set w : Fin D.numCrossings × Fin 4 := (φ y.1, y.2) with hw
    have hwe : ((φ.symm (D.edge w).1, (D.edge w).2) : Fin D'.numCrossings × Fin 4) ≠ y :=
        fun h => by
      have := congrArg (fun t : Fin D'.numCrossings × Fin 4 => (φ t.1, t.2)) h
      simp only [φ.apply_symm_apply] at this
      exact D.edge_ne w this
    rw [hE.edge_eq hwe ?_]
    · exact Prod.ext (φ.apply_symm_apply _) rfl
    rw [hmap, hmap, φ.apply_symm_apply]
    show R (D.oldSlot w) (D.oldSlot (D.edge w))
    by_cases h : w = x₀
    · rw [h]; exact hxy
    by_cases h' : w = D.edge x₀
    · rw [h', D.edge_edge]; exact R.symm' hxy
    · have a := hR1 (D.oldSlot w)
      rwa [kinkEdge_old, if_neg h, if_neg h'] at a

end Canon.UnorientedDiagram

end
