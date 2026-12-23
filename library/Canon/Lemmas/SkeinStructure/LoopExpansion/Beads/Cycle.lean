/-
Closing a beaded edge gives a wheel.
-/
import Canon.Jacobi.WheelDiagram
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Glue

/-!
# Closed chains of beads

When the two ends of one edge are glued and `d` beads stand on it, the beads become the rim and
their legs the spokes of the wheel with `d` spokes.  With the mark `f` on the edge the closed
chain therefore stands for the wheels weighted by the coefficients of `f`.

## Main results

* `SkeinStructure.LoopExpansion.Beads.glue_attachGraph_loop`: the closed beaded edge is the
  wheel, with the same cyclic orders at the vertices.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace SkeinStructure.LoopExpansion.Beads

variable {V L : Type*} [IsEmpty V] [DecidableEq L] {G : Diagram V L} {a b : L}
  (n : HalfEdge V L → ℕ)

/-- The next vertex on the rim. -/
theorem val_finRotate_eq_ite {m : ℕ} (i : Fin m) :
    (finRotate m i : ℕ) = if i.1 + 1 < m then i.1 + 1 else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.pos; omega⟩
  rw [coe_finRotate]
  split_ifs with h1 h2 h2
  · exact absurd h2 (by rw [h1]; simp)
  · rfl
  · rfl
  · exact absurd (Fin.ext (show i.1 = k by omega)) h1

/-- The vertices of one closed beaded edge are numbered along the edge. -/
def loopVertex (hLab : ∀ l, l = a ∨ l = b) (hna : n (Sum.inr a) = 0) :
    Fin (n (Sum.inr b)) ≃ V ⊕ Bead n :=
  Equiv.ofBijective (fun i => Sum.inr ⟨Sum.inr b, i⟩) ⟨fun i j h => by
      simpa using h, by
    rintro (v | ⟨⟨v, j⟩ | l, i⟩)
    · exact (IsEmpty.false v).elim
    · exact (IsEmpty.false v).elim
    · rcases hLab l with rfl | rfl
      · exact absurd i.2 (by omega)
      · exact ⟨i, rfl⟩⟩

/-- The legs left on one closed beaded edge are those of the beads. -/
def loopLeg (hab : a ≠ b) (hLab : ∀ l, l = a ∨ l = b) (hna : n (Sum.inr a) = 0) :
    Fin (n (Sum.inr b)) ≃ {x : L ⊕ Bead n // Equiv.swap (Sum.inl a) (Sum.inl b) x = x} :=
  Equiv.ofBijective
    (fun i => ⟨Sum.inr ⟨Sum.inr b, i⟩, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩)
    ⟨fun i j h => by simpa using h, by
    rintro ⟨l | ⟨⟨v, j⟩ | l, i⟩, hx⟩
    · rcases hLab l with rfl | rfl <;> simp [hab, hab.symm] at hx
    · exact (IsEmpty.false v).elim
    · rcases hLab l with rfl | rfl
      · exact absurd i.2 (by omega)
      · exact ⟨i, rfl⟩⟩

/-- The half-edges of the wheel as those of the closed beaded edge. -/
def loopEquiv (hab : a ≠ b) (hLab : ∀ l, l = a ∨ l = b) (hna : n (Sum.inr a) = 0) :
    HalfEdge (Fin (n (Sum.inr b))) (Fin (n (Sum.inr b))) ≃
      HalfEdge (V ⊕ Bead n) {x : L ⊕ Bead n // Equiv.swap (Sum.inl a) (Sum.inl b) x = x} :=
  Equiv.sumCongr (Equiv.prodCongr (loopVertex n hLab hna) (Equiv.refl _))
    (loopLeg n hab hLab hna)

/-- **One closed beaded edge is a wheel.** -/
theorem glue_attachGraph_loop [Fintype (L ⊕ Bead n)] (hab : a ≠ b)
    (hpair : G.pair (Sum.inr a) = Sum.inr b)
    (hLab : ∀ l, l = a ∨ l = b) (hna : n (Sum.inr a) = 0) (hd : 0 < n (Sum.inr b))
    (hv : (attachGraph G n).GlueValid (Equiv.swap (Sum.inl a) (Sum.inl b))) :
    ((attachGraph G n).glue (Equiv.swap (Sum.inl a) (Sum.inl b)) hv).map
        (loopEquiv n hab hLab hna).symm = wheelGraph (n (Sum.inr b)) := by
  classical
  have hpb : G.pair (Sum.inr b) = Sum.inr a := by rw [← hpair, G.pair_pair]
  have hba : 0 < n (G.pair (Sum.inr a)) := by rw [hpair]; exact hd
  have hab' : (Sum.inl a : L ⊕ Bead n) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
  have hadj : (attachGraph G n).pair (Sum.inr (Sum.inl a)) ≠ Sum.inr (Sum.inl b) := by
    rw [attachGraph_pair]
    change enter G n (Sum.inr a) ≠ oldHalf n (Sum.inr b)
    rw [enter, dif_neg (by omega), dif_pos hba]
    simp [oldHalf]
  refine Diagram.ext fun x => ?_
  rw [map_pair, Equiv.symm_symm, Equiv.symm_apply_eq]
  apply glueIncl_injective
  rw [glueIncl_glue_pair, glueEnd_swap (attachGraph G n) _ _ hab' hadj]
  set β : Fin (n (Sum.inr b)) → Bead n := fun i => ⟨Sum.inr b, i⟩
  have hslot : ∀ i j, glueIncl (Equiv.swap (Sum.inl a : L ⊕ Bead n) (Sum.inl b))
      (loopEquiv n hab hLab hna (Sum.inl (i, j))) = Sum.inl (Sum.inr (β i), j) := fun _ _ => rfl
  have hleg : ∀ i, glueIncl (Equiv.swap (Sum.inl a : L ⊕ Bead n) (Sum.inl b))
      (loopEquiv n hab hLab hna (Sum.inr i)) = Sum.inr (Sum.inr (β i)) := fun _ => rfl
  have hlast : attachFun G n (Sum.inr (Sum.inl a)) =
      Sum.inl (Sum.inr (β ⟨n (Sum.inr b) - 1, Nat.sub_lt hd Nat.one_pos⟩), 1) := by
    change enter G n (Sum.inr a) = _
    rw [enter, dif_neg (by omega), dif_pos hba]
    exact lastBead_congr n hpair hba hd
  have hfirst : attachFun G n (Sum.inr (Sum.inl b)) = Sum.inl (Sum.inr (β ⟨0, hd⟩), 2) :=
    dif_pos hd
  rcases x with ⟨i, j⟩ | i
  · fin_cases j
    · simp [wheelGraph, wheelFun, hslot, hleg, attachGraph_pair, attachFun, β]
    · change _ = glueIncl _ (loopEquiv n hab hLab hna (Sum.inl (finRotate _ i, 2)))
      simp only [Fin.isValue, Fin.mk_one]
      rw [hslot, hslot]
      simp only [attachGraph_pair]
      by_cases hi : i.1 + 1 < n (Sum.inr b)
      · have e : finRotate _ i = (⟨i.1 + 1, hi⟩ : Fin (n (Sum.inr b))) :=
          Fin.ext (by rw [val_finRotate_eq_ite, if_pos hi])
        simp [attachFun, β, hi, e]
      · have e : finRotate _ i = (⟨0, hd⟩ : Fin (n (Sum.inr b))) :=
          Fin.ext (by rw [val_finRotate_eq_ite, if_neg hi])
        have h : attachFun G n (Sum.inl (Sum.inr (β i), 1)) = Sum.inr (Sum.inl a) := by
          simp [attachFun, β, hi, beyond, hpb, hna, oldHalf]
        simp [h, hfirst, e]
    · change _ = glueIncl _ (loopEquiv n hab hLab hna (Sum.inl ((finRotate _).symm i, 1)))
      simp only [Fin.isValue, Fin.reduceFinMk]
      rw [hslot, hslot]
      simp only [attachGraph_pair]
      by_cases hi : 0 < i.1
      · have e : (finRotate _).symm i = (⟨i.1 - 1, by omega⟩ : Fin (n (Sum.inr b))) := by
          refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
          rw [val_finRotate_eq_ite, if_pos (by simp only; omega)]
          simp only
          omega
        simp [attachFun, β, hi, e]
      · have e : (finRotate _).symm i =
            (⟨n (Sum.inr b) - 1, by omega⟩ : Fin (n (Sum.inr b))) := by
          refine (Equiv.symm_apply_eq _).2 (Fin.ext ?_)
          rw [val_finRotate_eq_ite, if_neg (by simp only; omega)]
          omega
        have h : attachFun G n (Sum.inl (Sum.inr (β i), 2)) = Sum.inr (Sum.inl b) := by
          simp [attachFun, β, hi, oldHalf]
        simp [h, hlast, hab.symm, e]
  · simp [wheelGraph, wheelFun, hslot, hleg, attachGraph_pair, attachFun, β]

end SkeinStructure.LoopExpansion.Beads
