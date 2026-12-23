/-
Planar codes with all end points on the bottom line, side by side.
-/
import Canon.Lemmas.Tangle.FlowPlanar

/-!
# Codes side by side

Two raw codes of tangle diagrams whose end points all lie on the bottom line are placed side by
side, without any arc from one to the other.  The code obtained in this way is planar if the two
codes are.

## Main definition

* `Published3.Links.TangleMoves.beside`: two codes side by side.

## Main results

* `Published3.Links.TangleMoves.isPlanar_beside`: planar codes side by side.
* `Published3.Links.TangleMoves.isPlanar_of_faces`: planarity from a list of the faces.
-/

open Equiv CombinatorialMapB TangleB RawPD

namespace Published3.Links.TangleMoves

variable {a b : ℕ} (S : RawPD a 0) (T : RawPD b 0)

/-- The ends of arcs of two codes as those of the code in which they are placed side by side: the
crossings and the end points of the first code come before those of the second one. -/
def besideDart : S.Dart ⊕ T.Dart ≃
    (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ (Fin (a + b) ⊕ Fin 0) :=
  (sumSumSumComm _ _ _ _).trans (sumCongr
    ((sumProdDistrib _ _ _).symm.trans (prodCongr finSumFinEquiv (Equiv.refl _)))
    ((sumSumSumComm _ _ _ _).trans (sumCongr finSumFinEquiv (sumEmpty _ _))))

/-- **Two codes side by side**, `T` on the right of `S`: no arc joins the two. -/
def beside : RawPD (a + b) 0 where
  numCrossings := S.numCrossings + T.numCrossings
  edge d := besideDart S T (Sum.map S.edge T.edge ((besideDart S T).symm d))
  edge_edge d := by
    rw [Equiv.symm_apply_apply, ← Equiv.eq_symm_apply]
    rcases (besideDart S T).symm d with d | d
    · exact congrArg Sum.inl (S.edge_edge d)
    · exact congrArg Sum.inr (T.edge_edge d)
  edge_ne d := by
    rw [Ne, ← Equiv.eq_symm_apply]
    rcases (besideDart S T).symm d with d | d
    · exact fun h => S.edge_ne d (Sum.inl_injective h)
    · exact fun h => T.edge_ne d (Sum.inr_injective h)
  oddOver := Fin.append S.oddOver T.oddOver
  loops := S.loops + T.loops

/-- The ends of arcs of two codes as ends of arcs of the two codes side by side. -/
def besideEquiv : S.Dart ⊕ T.Dart ≃ (beside S T).Dart :=
  besideDart S T

/-- The arcs of two codes side by side. -/
theorem edge_besideEquiv (d : S.Dart ⊕ T.Dart) :
    (beside S T).edge (besideEquiv S T d) = besideEquiv S T (Sum.map S.edge T.edge d) :=
  congrArg (fun d => besideDart S T (Sum.map S.edge T.edge d)) ((besideDart S T).symm_apply_apply d)

/-- The strands in front at the crossings of the first of two codes side by side. -/
theorem isOver_beside_left (c : S.Crossing) (i : ZMod 4) :
    (beside S T).isOver (Fin.castAdd T.numCrossings c, i) = S.isOver (c, i) :=
  congrArg (decide (i = 1 ∨ i = 3) == ·) (Fin.append_left S.oddOver T.oddOver c)

/-- The strands in front at the crossings of the second of two codes side by side. -/
theorem isOver_beside_right (c : T.Crossing) (i : ZMod 4) :
    (beside S T).isOver (Fin.natAdd S.numCrossings c, i) = T.isOver (c, i) :=
  congrArg (decide (i = 1 ∨ i = 3) == ·) (Fin.append_right S.oddOver T.oddOver c)

/-- The turn to the next end point about the region outside the strip, for a code with all end
points on the bottom line. -/
theorem rotPerm_inr_inl {i j : Fin a} (h : (j : ℕ) + 1 = i ∨ (j : ℕ) + 1 = a ∧ (i : ℕ) = 0) :
    S.rotPerm (Sum.inr (Sum.inl i)) = Sum.inr (Sum.inl j) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one.2 i.pos
  rw [rotPerm_apply_inr]
  refine congrArg Sum.inr ?_
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  refine Fin.ext (Eq.trans ?_ (coe_finRotate j).symm)
  change (i : ℕ) = _
  split_ifs with hj
  · have := congrArg Fin.val hj
    simp only [Fin.val_last] at this
    omega
  · have : (j : ℕ) ≠ a := fun h => hj (Fin.ext h)
    omega

variable {S T}

/-- **Planar codes side by side** form a planar code. -/
theorem isPlanar_beside (hS : S.IsPlanar) (hT : T.IsPlanar) : (beside S T).IsPlanar := by
  have hα : ∀ d, sumCongr S.edgePerm T.edgePerm (sumCongr S.edgePerm T.edgePerm d) = d := by
    rintro (d | d)
    · exact congrArg Sum.inl (S.edge_edge d)
    · exact congrArg Sum.inr (T.edge_edge d)
  have h₀ := hS.hasPotentials.sumCongr hT.hasPotentials
  have key {σ : Perm (S.Dart ⊕ T.Dart)} (h : HasPotentials σ (sumCongr S.edgePerm T.edgePerm))
      (h₁ : ∀ x, σ (Sum.inl (Sum.inl x)) = Sum.inl (S.rotPerm (Sum.inl x)))
      (h₂ : ∀ x, σ (Sum.inr (Sum.inl x)) = Sum.inr (T.rotPerm (Sum.inl x)))
      (h₃ : ∀ i, (beside S T).rotPerm (besideEquiv S T (Sum.inl (Sum.inr (Sum.inl i)))) =
        besideEquiv S T (σ (Sum.inl (Sum.inr (Sum.inl i)))))
      (h₄ : ∀ i, (beside S T).rotPerm (besideEquiv S T (Sum.inr (Sum.inr (Sum.inl i)))) =
        besideEquiv S T (σ (Sum.inr (Sum.inr (Sum.inl i))))) : (beside S T).IsPlanar := by
    refine isPlanar_of_hasPotentials _ (h.of_injective (besideEquiv S T).symm
      (besideEquiv S T).symm.injective (fun d => ?_) fun d => Equiv.symm_apply_apply _ _)
    obtain ⟨d, rfl⟩ := (besideEquiv S T).surjective d
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_apply]
    rcases d with (x | i | i) | (x | i | i)
    · rw [h₁]
      exact (rotPerm_apply_inl (beside S T) _).trans
        (congrArg (fun d => besideEquiv S T (Sum.inl d)) (S.rotPerm_apply_inl x).symm)
    · exact h₃ i
    · exact i.elim0
    · rw [h₂]
      exact (rotPerm_apply_inl (beside S T) _).trans
        (congrArg (fun d => besideEquiv S T (Sum.inr d)) (T.rotPerm_apply_inl x).symm)
    · exact h₄ i
    · exact i.elim0
  have hS' (i : Fin a) (hi : 0 < (i : ℕ)) :
      (beside S T).rotPerm (besideEquiv S T (Sum.inl (Sum.inr (Sum.inl i)))) =
        besideEquiv S T (Sum.inl (S.rotPerm (Sum.inr (Sum.inl i)))) :=
    (rotPerm_inr_inl (beside S T) (i := Fin.castAdd b i) (j := Fin.castAdd b ⟨i - 1, by omega⟩)
      (Or.inl (Nat.sub_add_cancel hi))).trans (congrArg (fun d => besideEquiv S T (Sum.inl d))
        (rotPerm_inr_inl S (Or.inl (Nat.sub_add_cancel hi))).symm)
  have hT' (i : Fin b) (hi : 0 < (i : ℕ)) :
      (beside S T).rotPerm (besideEquiv S T (Sum.inr (Sum.inr (Sum.inl i)))) =
        besideEquiv S T (Sum.inr (T.rotPerm (Sum.inr (Sum.inl i)))) :=
    (rotPerm_inr_inl (beside S T) (j := Fin.natAdd a ⟨i - 1, by omega⟩)
      (Or.inl (by simp; omega))).trans (congrArg (fun d => besideEquiv S T (Sum.inr d))
        (rotPerm_inr_inl T (Or.inl (Nat.sub_add_cancel hi))).symm)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine key h₀ (fun _ => rfl) (fun _ => rfl) (fun i => i.elim0) fun i => ?_
    rcases Nat.eq_zero_or_pos i with hi | hi
    · exact (rotPerm_inr_inl (beside S T) (j := Fin.natAdd 0 ⟨b - 1, by omega⟩)
        (Or.inr ⟨by simp; omega, by simp [hi]⟩)).trans
        (congrArg (fun d => besideEquiv S T (Sum.inr d))
          (rotPerm_inr_inl T (Or.inr ⟨Nat.sub_add_cancel i.pos, hi⟩)).symm)
    · exact hT' i hi
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · refine key h₀ (fun _ => rfl) (fun _ => rfl) (fun i => ?_) fun i => i.elim0
    rcases Nat.eq_zero_or_pos i with hi | hi
    · exact (rotPerm_inr_inl (beside S T) (j := Fin.castAdd 0 ⟨a - 1, by omega⟩)
        (Or.inr ⟨by simp; omega, hi⟩)).trans (congrArg (fun d => besideEquiv S T (Sum.inl d))
          (rotPerm_inr_inl S (Or.inr ⟨Nat.sub_add_cancel ha, hi⟩)).symm)
    · exact hS' i hi
  -- the vertices outside the two strips are merged
  refine key (h₀.mul_swap hα
    (p := Sum.inl (Sum.inr (Sum.inl ⟨0, ha⟩))) (q := Sum.inr (Sum.inr (Sum.inl ⟨0, hb⟩)))
    (Sum.elim (fun _ => 1) fun _ => 0) (by rintro (d | d) <;> rfl) (by rintro (d | d) <;> rfl) rfl
    rfl) (fun x => ?_) (fun x => ?_) (fun i => ?_) fun i => ?_
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp)]
    rfl
  · rcases Nat.eq_zero_or_pos i with hi | hi
    · obtain rfl : i = ⟨0, ha⟩ := Fin.ext hi
      rw [Perm.mul_apply, swap_apply_left]
      exact (rotPerm_inr_inl (beside S T) (j := Fin.natAdd a ⟨b - 1, by omega⟩)
        (Or.inr ⟨by simp; omega, rfl⟩)).trans (congrArg (fun d => besideEquiv S T (Sum.inr d))
          (rotPerm_inr_inl T (Or.inr ⟨Nat.sub_add_cancel hb, rfl⟩)).symm)
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, hi.ne']) (by simp)]
      exact hS' i hi
  · rcases Nat.eq_zero_or_pos i with hi | hi
    · obtain rfl : i = ⟨0, hb⟩ := Fin.ext hi
      rw [Perm.mul_apply, swap_apply_right]
      exact (rotPerm_inr_inl (beside S T) (i := Fin.natAdd a ⟨0, hb⟩)
        (j := Fin.castAdd b ⟨a - 1, by omega⟩) (Or.inl (Nat.sub_add_cancel ha))).trans
        (congrArg (fun d => besideEquiv S T (Sum.inl d))
          (rotPerm_inr_inl S (Or.inr ⟨Nat.sub_add_cancel ha, rfl⟩)).symm)
    · rw [Perm.mul_apply, swap_apply_of_ne_of_ne (by simp) (by simp [Fin.ext_iff, hi.ne'])]
      exact hT' i hi

/-- **Planarity from a list of the faces.**  A code all of whose end points are joined to crossings
is planar if its ends of arcs can be labelled by faces in such a way that every flow is the
difference of a function on the faces. -/
theorem isPlanar_of_faces {F : Type*} {D : RawPD a b} (f : D.Dart → F)
    (hf : ∀ d, f (D.rotPerm (D.edge d)) = f d) (he : ∀ p, ∃ x, D.edge (Sum.inl x) = Sum.inr p)
    (h : ∀ z, D.IsFlow z → ∃ v : F → ℤ,
      ∀ x, z (Sum.inl x) = v (f (Sum.inl x)) - v (f (D.edge (Sum.inl x)))) : D.IsPlanar := by
  refine isPlanar_of_forall_isFacePotential _ fun z hz => ?_
  obtain ⟨v, hv⟩ := h z hz
  refine ⟨fun d => v (f d), fun d => congrArg (fun i => (v i : ℚ)) (hf d), ?_⟩
  rintro (x | p)
  · rw [hv, Int.cast_sub]
  · obtain ⟨x, hx⟩ := he p
    rw [← hx, hz.1, hv, D.edge_edge]
    push_cast
    ring

end Published3.Links.TangleMoves
