import Canon.Other.Proofs.FiniteType.JacobiSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Invariance
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# The cross product weight of open diagrams

Each edge is labelled by one of three basis vectors, each internal vertex weighted by the
structure constants of the cross product, and each leg given the first vector. The resulting
number respects AS and IHX, so it tells classes of open diagrams apart.
-/

namespace Canon.FiniteType

open JacobiDiagram

/-- The structure constants of the cross product: the sign of `(a, b, c)` as a permutation of the
three labels, and zero if two of them agree. -/
def cycSign (a b c : Fin 3) : ℤ :=
  if b = a + 1 ∧ c = a + 2 then 1 else if b = a + 2 ∧ c = a + 1 then -1 else 0

theorem cycSign_rotate : ∀ (f : Fin 3 → Fin 3) (r : Fin 3),
    cycSign (f r) (f (r + 1)) (f (r + 2)) = cycSign (f 0) (f 1) (f 2) := by
  decide

theorem cycSign_swap : ∀ a b c : Fin 3, cycSign a c b = -cycSign a b c := by
  decide

/-- The Jacobi identity, which here holds for each label of the middle edge separately. -/
theorem cycSign_jacobi : ∀ a x y z t : Fin 3,
    cycSign a x y * cycSign a z t + cycSign a z x * cycSign a y t +
      cycSign a y z * cycSign a x t = 0 := by
  decide

namespace JacobiDiagram

variable {X : Skeleton} {C : Type*}

/-- The sign at the vertex `w` under a labelling of the ends. -/
abbrev vertexSign (D : JacobiDiagram X C) (σ : D.Ends → Fin 3) (w : Fin D.numVertices) : ℤ :=
  cycSign (σ (vertexEnd w 0)) (σ (vertexEnd w 1)) (σ (vertexEnd w 2))

/-- The weight of a labelling of the ends: zero unless the two ends of each edge agree and all
other ends than those at internal vertices have the first label. -/
def labelWeight (D : JacobiDiagram X C) (σ : D.Ends → Fin 3) : ℤ :=
  if (∀ a, σ (D.mate a) = σ a) ∧ ∀ b, σ (.inr b) = 0 then ∏ w, D.vertexSign σ w else 0

/-- The cross product weight of a diagram. -/
def crossProductWeight (D : JacobiDiagram X C) : ℤ :=
  ∑ σ : D.Ends → Fin 3, D.labelWeight σ

variable {D D' : JacobiDiagram X C}

theorem crossProductWeight_eq_of_iso (e : D.Iso D') :
    D.crossProductWeight = D'.crossProductWeight := by
  let E : D.Ends ≃ D'.Ends := Equiv.ofBijective e.endMap e.endMap_bijective
  refine (Fintype.sum_equiv (E.symm.arrowCongr (Equiv.refl (Fin 3))) _ _ fun σ ↦ ?_).symm
  have hE : ∀ a, E a = e.endMap a := fun a ↦ rfl
  have hw : ∀ v i, e.endMap (vertexEnd v i) = vertexEnd (e.vertexEquiv v) (i + e.rotation v) :=
    fun v i ↦ rfl
  change D'.labelWeight σ = D.labelWeight fun a ↦ σ (E a)
  simp only [labelWeight, vertexSign, hE]
  refine if_congr (Iff.and ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩ ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩) ?_ rfl
  · exact (congrArg σ (e.mate_comm a)).trans (h _)
  · obtain ⟨a, rfl⟩ := e.endMap_bijective.2 a
    exact (congrArg σ (e.mate_comm a)).symm.trans (h a)
  · rcases b with p | j <;> exact h _
  · obtain ⟨a, ha⟩ := e.endMap_bijective.2 (.inr b)
    rcases a with ⟨v, i⟩ | a
    · simp [Iso.endMap, relabelEnd] at ha
    · rw [← ha]
      exact h a
  · rw [← e.vertexEquiv.prod_comp]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [hw, hw, hw, zero_add, add_comm 1, add_comm 2]
    exact (cycSign_rotate (fun k ↦ σ (vertexEnd (e.vertexEquiv v) k)) (e.rotation v)).symm

/-- The weight of a rewiring which fixes all ends off the internal vertices. -/
theorem crossProductWeight_rewire (D : JacobiDiagram X C) (g : Equiv.Perm D.Ends)
    (hg : ∀ b, g (.inr b) = .inr b) :
    (D.rewire g).crossProductWeight = ∑ σ : D.Ends → Fin 3,
      if (∀ a, σ (D.mate a) = σ a) ∧ ∀ b, σ (.inr b) = 0 then
        ∏ w, D.vertexSign (σ ∘ g.symm) w
      else 0 := by
  refine (Fintype.sum_equiv (g.arrowCongr (Equiv.refl (Fin 3))) _ _ fun σ ↦ ?_).symm
  change _ = (D.rewire g).labelWeight (σ ∘ g.symm)
  refine if_congr (Iff.and ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩ (forall_congr' fun b ↦ ?_)) rfl rfl
  · change σ (g.symm (g (D.mate (g.symm a)))) = σ (g.symm a)
    rw [Equiv.symm_apply_apply, h]
  · have := h (g a)
    change σ (g.symm (g (D.mate (g.symm (g a))))) = σ (g.symm (g a)) at this
    simpa using this
  · show σ (.inr b) = 0 ↔ σ (g.symm (.inr b)) = 0
    rw [g.symm_apply_eq.2 (hg b).symm]

theorem crossProductWeight_add_flipVertex (D : JacobiDiagram X C) (w : Fin D.numVertices) :
    D.crossProductWeight + (D.flipVertex w).crossProductWeight = 0 := by
  rw [flipVertex, crossProductWeight_rewire _ _ fun b ↦
    Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl Sum.inr_ne_inl]
  rw [crossProductWeight, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [labelWeight]
  split_ifs with h
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
      Finset.prod_congr rfl (g := fun v ↦ D.vertexSign σ v)
        (f := fun v ↦ D.vertexSign (σ ∘ _) v) fun v hv ↦ ?_, ← add_mul]
    · refine mul_eq_zero_of_left ?_ _
      simp only [vertexSign, Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (show (vertexEnd w 0 : D.Ends) ≠
        vertexEnd w 1 by simp) (show (vertexEnd w 0 : D.Ends) ≠ vertexEnd w 2 by simp)]
      rw [cycSign_swap _ (σ (vertexEnd w 1))]
      exact add_neg_cancel _
    · have hne := Finset.ne_of_mem_erase hv
      simp [vertexSign, Equiv.swap_apply_def, hne]
  · simp

theorem crossProductWeight_add_ihxCycle (D : JacobiDiagram X C) {u : Fin D.numVertices}
    {i : Fin 3} {w : Fin D.numVertices} {j : Fin 3} (huw : u ≠ w)
    (he : D.mate (vertexEnd u i) = vertexEnd w j) :
    D.crossProductWeight + (D.rewire (D.ihxCycle u i w j)).crossProductWeight +
      (D.rewire (D.ihxCycle u i w j * D.ihxCycle u i w j)).crossProductWeight = 0 := by
  set g := D.ihxCycle u i w j with hgdef
  have h3 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by decide
  have hfix : ∀ a, a ≠ vertexEnd u (i + 1) → a ≠ vertexEnd u (i + 2) →
      a ≠ vertexEnd w (j + 1) → g a = a := fun a ↦ D.ihxCycle_apply_of_ne u i w j
  have hinr : ∀ b, g (.inr b) = .inr b := fun b ↦
    hfix _ Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl
  have hx : g (vertexEnd u (i + 1)) = vertexEnd u (i + 2) := by
    simp [hgdef, ihxCycle, Equiv.swap_apply_def, h3, huw]
  have hy : g (vertexEnd u (i + 2)) = vertexEnd w (j + 1) := by
    simp [hgdef, ihxCycle, Equiv.swap_apply_def, huw.symm]
  have hz : g (vertexEnd w (j + 1)) = vertexEnd u (i + 1) := by
    simp [hgdef, ihxCycle]
  have hoff : ∀ v k, v ≠ u ∧ v ≠ w ∨ (v = u ∧ k = i) ∨ (v = w ∧ (k = j ∨ k = j + 2)) →
      g (vertexEnd v k) = vertexEnd v k := by
    intro v k hv
    rcases hv with ⟨h₁, h₂⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> apply hfix <;>
      simp [*, huw.symm, (h3 _).1.symm, (h3 _).2.1.symm, (h3 _).2.2.symm]
  rw [crossProductWeight_rewire _ _ hinr, crossProductWeight_rewire _ _ fun b ↦ by
    rw [Equiv.Perm.mul_apply, hinr, hinr]]
  rw [crossProductWeight, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [labelWeight]
  split_ifs with h
  swap
  · simp
  set rest := ∏ v ∈ (Finset.univ.erase u).erase w, D.vertexSign σ v
  have hsplit : ∀ τ : D.Ends → Fin 3,
      (∀ v k, v ≠ u ∧ v ≠ w → τ (vertexEnd v k) = σ (vertexEnd v k)) →
      ∏ v, D.vertexSign τ v =
        cycSign (τ (vertexEnd u i)) (τ (vertexEnd u (i + 1))) (τ (vertexEnd u (i + 2))) *
          cycSign (τ (vertexEnd w j)) (τ (vertexEnd w (j + 1))) (τ (vertexEnd w (j + 2))) *
          rest := by
    intro τ hτ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨huw.symm, Finset.mem_univ w⟩), ← mul_assoc]
    rw [cycSign_rotate (fun k ↦ τ (vertexEnd u k)) i, cycSign_rotate (fun k ↦ τ (vertexEnd w k)) j]
    refine congrArg _ (Finset.prod_congr rfl fun v hv ↦ ?_)
    simp only [Finset.mem_erase] at hv
    simp only [vertexSign, hτ v _ ⟨hv.2.1, hv.1⟩]
  have hs : ∀ a b, g a = b → g.symm b = a := fun a b hab ↦ g.symm_apply_eq.2 hab.symm
  rw [hsplit σ fun _ _ _ ↦ rfl,
    hsplit (σ ∘ g.symm) fun v k hv ↦ congrArg σ (hs _ _ (hoff v k (Or.inl hv))),
    hsplit (σ ∘ (g * g).symm) fun v k hv ↦ congrArg σ (by
      rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, hoff v k (Or.inl hv),
        hoff v k (Or.inl hv)])]
  have sx := hs _ _ hx
  have sy := hs _ _ hy
  have sz := hs _ _ hz
  have su := hs _ _ (hoff u i (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have sw := hs _ _ (hoff w j (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
  have st := hs _ _ (hoff w (j + 2) (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)))
  have hmid : σ (vertexEnd w j) = σ (vertexEnd u i) := by rw [← he, h.1]
  have hsq : ∀ a, (g * g).symm a = g.symm (g.symm a) := fun a ↦ rfl
  simp only [Function.comp_apply, hsq, sx, sy, sz, su, sw, st, hmid]
  rw [← add_mul, ← add_mul]
  exact mul_eq_zero_of_left (cycSign_jacobi _ _ _ _ _) _

end JacobiDiagram

variable (R : Type*) [CommRing R] (C : Type*)

/-- The cross product weight as a linear functional on open diagrams. -/
noncomputable def crossProductFunctional : OpenJacobiSpace R C →ₗ[R] R :=
  JacobiModule.lift (fun D ↦ (D.1.crossProductWeight : R)) fun r hr ↦
    linearCombination_relation_eq_zero isStablePredicate_hasNoClosedComponent
      (fun D ↦ (D.1.crossProductWeight : R))
      (fun _ _ e ↦ by rw [crossProductWeight_eq_of_iso e])
      (fun D D' w h ↦ by
        rw [← Int.cast_add, h, crossProductWeight_add_flipVertex, Int.cast_zero])
      (fun D D₁ D₂ u i w j huw he h₁ h₂ ↦ by
        rw [← Int.cast_add, ← Int.cast_add, h₁, h₂, crossProductWeight_add_ihxCycle D.1 huw he,
          Int.cast_zero]) r hr

@[simp]
theorem crossProductFunctional_mk (D : JacobiDiagram (Skeleton.circles 0) C)
    (h : D.HasNoClosedComponent) :
    crossProductFunctional R C (JacobiModule.mk D h) = (D.crossProductWeight : R) :=
  JacobiModule.lift_mk _ _ D h

end Canon.FiniteType
