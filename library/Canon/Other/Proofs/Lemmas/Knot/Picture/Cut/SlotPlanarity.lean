import Canon.Other.Proofs.Lemmas.Knot.Tangle.ArcPlanarity
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Planarity
import Mathlib.Algebra.BigOperators.Fin

/-!
# Arc codes found in planar diagrams

Let the boundary components of an arc code be placed in a planar diagram, each either as one
crossing or as a cycle of crossings, one for each marked point, joined round by edges. If the
arcs are edges of the diagram, then the pairing is planar.

## Main results

* `Canon.ArcCode.exists_turn_potential`: potentials round the boundary components;
* `Canon.ArcCode.isPlanarPairing_of_slots`: the planarity of such a pairing.
-/

namespace Canon.ArcCode

open Function Finset Sum

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- Round a cycle a function with sum zero is the difference of a potential. -/
theorem exists_finRotate_potential {n : ℕ} (g : Fin n → ZMod 2) (hg : ∑ a, g a = 0) :
    ∃ P : Fin n → ZMod 2, ∀ a, P (finRotate n a) = P a + g a := by
  rcases n with _ | n
  · exact ⟨g, fun a => a.elim0⟩
  refine ⟨fun a => ∑ b ∈ Iio a, g b, fun a => ?_⟩
  dsimp only
  rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
  · rw [finRotate_apply, Fin.coeSucc_eq_succ,
      show Iio a.succ = insert a.castSucc (Iio a.castSucc) by
        ext b
        simp only [mem_Iio, mem_insert, Fin.lt_def, Fin.val_succ, Fin.ext_iff, Fin.val_castSucc]
        omega,
      sum_insert (by simp), add_comm]
  · rw [finRotate_apply, Fin.last_add_one,
      show Iio (0 : Fin (n + 1)) = ∅ by ext; simp, sum_empty, add_comm,
      ← sum_insert (f := g) (show Fin.last n ∉ Iio (Fin.last n) by simp),
      show insert (Fin.last n) (Iio (Fin.last n)) = univ from by
        ext b
        simpa using (Fin.eq_castSucc_or_eq_last b).symm.imp_right fun ⟨c, hc⟩ => ⟨c, hc.symm⟩]
    exact hg.symm

/-- A function with sum zero on each boundary component is the difference of a potential along
the turns. -/
theorem exists_turn_potential {g : Point k l → ZMod 2} (hhole : ∀ i, ∑ j, g (inl ⟨i, j⟩) = 0)
    (hrim : ∑ o, g (inr o) = 0) :
    ∃ Q : Point k l → ZMod 2, ∀ x, Q (turn k l x) = Q x + g x := by
  choose P hP using fun i => exists_finRotate_potential (fun j => g (inl ⟨i, j⟩)) (hhole i)
  obtain ⟨R, hR⟩ := exists_finRotate_potential (fun o => g (inr (finRotate l o)))
    ((Equiv.sum_comp (finRotate l) fun o => g (inr o)).trans hrim)
  refine ⟨Sum.elim (fun y => P y.1 y.2) R, ?_⟩
  rintro (⟨i, j⟩ | o)
  · exact hP i j
  · have h := hR ((finRotate l).symm o)
    simp only [Equiv.apply_symm_apply] at h
    change R ((finRotate l).symm o) = R o + g (inr o)
    rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- A pairing is planar when it is found in a planar diagram: `φ` places the marked points at
slots and the arcs at edges; at the points in `S` the crossing serves the one point and the edges
at its sides run along the boundary component; elsewhere the boundary component is a crossing. -/
theorem isPlanarPairing_of_slots {D : UnorientedDiagram} (hD : D.IsPlanar)
    {p : Point k l → Point k l} (hp : Involutive p) (hne : ∀ x, p x ≠ x)
    (φ : Point k l → Fin D.numCrossings × Fin 4) (hφ : Injective φ)
    (S : Fin d → Prop) [DecidablePred S]
    (hseam : ∀ x, Sum.elim (fun y => S y.1) (fun _ => True) x →
      ∀ y, (φ y).1 = (φ x).1 → y = x)
    (harc : ∀ x, D.edge (φ x) = φ (p x))
    (hside : ∀ x, Sum.elim (fun y => S y.1) (fun _ => True) x →
      D.edge ((φ x).1, (φ x).2 + 1) = ((φ (turn k l x)).1, (φ (turn k l x)).2 + 3))
    (hcross : ∀ i, ¬ S i → ∀ j, φ (turn k l (inl ⟨i, j⟩)) = D.turn (φ (inl ⟨i, j⟩)))
    (hfst : ∀ i, ¬ S i → ∀ j j', (φ (inl ⟨i, j⟩)).1 = (φ (inl ⟨i, j'⟩)).1) :
    IsPlanarPairing k l p := by
  classical
  refine isPlanarPairing_of_faceFunction hp hne fun g hg hhole hrim => ?_
  obtain ⟨Q, hQ⟩ := exists_turn_potential hhole hrim
  let T : Point k l → Prop := Sum.elim (fun y => S y.1) fun _ => True
  have hT : ∀ x, T (turn k l x) ↔ T x := by rintro (⟨i, j⟩ | o) <;> rfl
  let u : Point k l → Fin D.numCrossings × Fin 4 := fun x => ((φ x).1, (φ x).2 + 1)
  let v : Point k l → Fin D.numCrossings × Fin 4 := fun x => ((φ x).1, (φ x).2 + 3)
  let z : Fin D.numCrossings × Fin 4 → ZMod 2 := fun a =>
    ∑ x, ((if φ x = a then g x else 0) +
      ((if T x ∧ u x = a then Q (turn k l x) else 0) + if T x ∧ v x = a then Q x else 0))
  have hze : ∀ a, z (D.edge a) = z a := fun a => by
    simp only [z, sum_add_distrib]
    have hedge : ∀ b, (b = D.edge a ↔ D.edge b = a) := fun b =>
      ⟨fun h => h ▸ D.edge_edge a, fun h => h ▸ (D.edge_edge b).symm⟩
    have h₂ : ∀ x, T x → (u x = D.edge a ↔ v (turn k l x) = a) := fun x hx =>
      (hedge _).trans (by rw [hside x hx])
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Fintype.sum_equiv hp.toPerm _ _ fun x => ?_
      rw [hp.coe_toPerm, hg]
      exact if_congr ((hedge _).trans (by rw [harc])) rfl rfl
    · rw [add_comm]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine (Fintype.sum_equiv (turn k l) _ _ fun x => ?_).symm
        refine if_congr ?_ rfl rfl
        rw [hT]
        exact and_congr_right fun hx => by
          rw [hedge (v (turn k l x)), ← show D.edge (u x) = v (turn k l x) from hside x hx,
            D.edge_edge]
      · refine Fintype.sum_equiv (turn k l) _ _ fun x => ?_
        refine if_congr ?_ rfl rfl
        rw [hT]
        exact and_congr_right (h₂ x)
  have hzc : ∀ c, ∑ s, z (c, s) = 0 := fun c => by
    simp only [z]
    rw [sum_comm]
    have hone : ∀ x, ∀ s₀ : Fin 4, ∀ a : ZMod 2,
        (∑ s, if ((φ x).1, s₀) = (c, s) then a else 0) = if (φ x).1 = c then a else 0 :=
      fun x s₀ a => by
        by_cases h : (φ x).1 = c
        · subst h
          simp
        · simp [h]
    have : ∀ x, (∑ s, ((if φ x = (c, s) then g x else 0) +
        ((if T x ∧ u x = (c, s) then Q (turn k l x) else 0) +
          if T x ∧ v x = (c, s) then Q x else 0))) =
        if (φ x).1 = c ∧ ¬ T x then g x else 0 := fun x => by
      simp only [sum_add_distrib]
      rw [show (∑ s, if φ x = (c, s) then g x else 0) = if (φ x).1 = c then g x else 0 from
        hone x _ _]
      by_cases hx : T x
      · simp only [hx, true_and, not_true, and_false, if_false, u, v, hone]
        split_ifs with h
        · rw [hQ]
          have h2 : ∀ a b : ZMod 2, a + (b + a + b) = 0 := by decide
          exact h2 _ _
        · simp
      · simp [hx]
    rw [sum_congr rfl fun x _ => this x, Fintype.sum_sum_type, Fintype.sum_sigma]
    have hr : ∀ o : Fin l, T (inr o) := fun _ => trivial
    simp only [hr, not_true, and_false, if_false, sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : S i
    · simp [T, hi]
    · by_cases h : ∃ j, (φ (inl ⟨i, j⟩)).1 = c
      · obtain ⟨j, hj⟩ := h
        simp [T, hi, fun j' => (hfst i hi j' j).trans hj, hhole i]
      · simp only [not_exists] at h
        simp [h]
  have hφz : ∀ y, z (φ y) = g y := fun y => by
    simp only [z]
    rw [Fintype.sum_eq_single y fun x hx => ?_]
    · simp [u, v, Prod.ext_iff]
    · have h : ∀ w : Fin 4, ¬ (T x ∧ ((φ x).1, w) = φ y) := fun w hw =>
        hx (hseam x hw.1 y (congrArg Prod.fst hw.2).symm).symm
      simp [hφ.eq_iff, hx, u, v, h]
  obtain ⟨F, hturn, hedge⟩ := hD.exists_faceFunction hze hzc
  refine ⟨F ∘ φ, fun x => ?_, fun x => ?_⟩
  · show F (φ (turn k l x)) = F (φ x) + g x
    by_cases hx : T x
    · have h₁ : F (u x) = F (φ x) + g x := (hturn (φ x)).trans (by rw [hφz])
      have h₂ : F (v (turn k l x)) = F (u x) + z (u x) :=
        (congrArg F (hside x hx).symm).trans (hedge _)
      have h₃ : F (φ (turn k l x)) = F (v (turn k l x)) + z (v (turn k l x)) := by
        refine Eq.trans (congrArg F ?_) (hturn _)
        simp [v, UnorientedDiagram.turn, add_assoc]
      rw [h₃, h₂, show v (turn k l x) = D.edge (u x) from (hside x hx).symm, hze, h₁, add_assoc,
        CharTwo.add_self_eq_zero, add_zero]
    · rcases x with ⟨i, j⟩ | o
      · rw [hcross i hx j, hturn, hφz]
      · exact absurd trivial hx
  · show F (φ (p x)) = F (φ x) + g x
    rw [← harc, hedge, hφz]

end Canon.ArcCode
