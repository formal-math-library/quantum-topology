import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Checkerboard
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Diagram

/-!
# Planar codes are flat

With rational coefficients, Euler's formula says that the space of flows on the edges of a planar
code has the dimension of the space of jumps of functions on the faces, so every flow is such a
jump.
-/

namespace Canon

namespace LinkDiagram

open Module

variable (D : LinkDiagram)

/-- The net amount of a chain of edges that enters each crossing. -/
private def netInflow :
    (Fin D.numCrossings × Bool → ℚ) →ₗ[ℚ] (Fin D.numCrossings → ℚ) where
  toFun Z c := Z (c, false) + Z (c, true) - Z (D.visitPerm (c, false)) -
    Z (D.visitPerm (c, true))
  map_add' Z Z' := by ext c; simp; ring
  map_smul' a Z := by ext c; simp; ring

/-- The jump of a function on faces across the edge that ends at a visit, from left to right. -/
private def faceJump :
    (Quotient D.faceSetoid → ℚ) →ₗ[ℚ] (Fin D.numCrossings × Bool → ℚ) where
  toFun f w := f (Quotient.mk'' (D.visitIn w)) - f (Quotient.mk'' (D.turn (D.visitIn w)))
  map_add' f f' := by ext w; simp; ring
  map_smul' a f := by ext w; simp; ring

/-- An edge followed by a turn stays in the same face. -/
private theorem mk_turn_edge (x : Fin D.numCrossings × Fin 4) :
    (Quotient.mk'' (D.turn (D.edge x)) : Quotient D.faceSetoid) = Quotient.mk'' x :=
  Quotient.sound' (.symm _ _ (.rel _ _ (Or.inl rfl)))

/-- The other end of an edge lies in the face of the next slot round the crossing. -/
private theorem mk_edge (x : Fin D.numCrossings × Fin 4) :
    (Quotient.mk'' (D.edge x) : Quotient D.faceSetoid) = Quotient.mk'' (D.turn x) := by
  conv_rhs => rw [← D.edge_edge x]
  exact (D.mk_turn_edge (D.edge x)).symm

/-- The slot after the exit of the north-running visit is the entry of the east-running one. -/
private theorem turn_visitOut_true (c : Fin D.numCrossings) :
    D.turn (D.visitOut (c, true)) = D.visitIn (c, false) := by
  cases h : D.isPositive c <;>
    simp [visitIn, visitOut, inSlot, outSlot, UnorientedDiagram.turn, h]

/-- The slot after the entry of the east-running visit is the entry of the north-running one. -/
private theorem turn_visitIn_false (c : Fin D.numCrossings) :
    D.turn (D.visitIn (c, false)) = D.visitIn (c, true) := by
  cases h : D.isPositive c <;> simp [visitIn, inSlot, UnorientedDiagram.turn, h]

/-- The slot after the exit of the east-running visit is the exit of the north-running one. -/
private theorem turn_visitOut_false (c : Fin D.numCrossings) :
    D.turn (D.visitOut (c, false)) = D.visitOut (c, true) := by
  cases h : D.isPositive c <;> simp [visitOut, outSlot, UnorientedDiagram.turn, h]

/-- The slot after the entry of the north-running visit is the exit of the east-running one. -/
private theorem turn_visitIn_true (c : Fin D.numCrossings) :
    D.turn (D.visitIn (c, true)) = D.visitOut (c, false) := by
  cases h : D.isPositive c <;> simp [visitIn, visitOut, inSlot, outSlot, UnorientedDiagram.turn, h]

/-- A function of the faces is a potential for its jump across the edges. -/
private theorem faceJump_spec (f : Quotient D.faceSetoid → ℚ) :
    SkeinState.IsPotential D.visitPerm Finset.univ (D.faceJump f)
      fun w => f (Quotient.mk'' (D.visitIn w)) := by
  refine ⟨fun v hv => absurd (Finset.mem_univ _) hv, fun c _ => ⟨?_, ?_, ?_⟩⟩
  · simp only [visitIn_visitPerm, mk_edge, turn_visitOut_true]
  · simp [faceJump, turn_visitIn_false]
  · simp only [faceJump, LinearMap.coe_mk, AddHom.coe_mk, visitIn_visitPerm, mk_turn_edge,
      mk_edge, turn_visitOut_true, turn_visitOut_false]
    ring

/-- The jump of a function of the faces has no net inflow at any crossing. -/
private theorem faceJump_mem_ker (f : Quotient D.faceSetoid → ℚ) :
    netInflow D (D.faceJump f) = 0 := by
  ext c
  simp only [netInflow, faceJump, LinearMap.coe_mk, AddHom.coe_mk, visitIn_visitPerm, mk_turn_edge,
    mk_edge, turn_visitOut_true, turn_visitOut_false, turn_visitIn_false, turn_visitIn_true,
    Pi.zero_apply]
  ring

/-- The crossings modulo net inflows have at most one generator for each piece. -/
private theorem numCrossings_le :
    D.numCrossings ≤ Nat.card (Quotient D.pieceSetoid) + finrank ℚ
      (LinearMap.range (netInflow D)) := by
  classical
  set W := LinearMap.range (netInflow D)
  let e : Fin D.numCrossings → (Fin D.numCrossings → ℚ) ⧸ W := fun c =>
    Submodule.Quotient.mk (Pi.single c 1)
  have hnext : ∀ w : Fin D.numCrossings × Bool, e (D.visitPerm w).1 = e w.1 := fun w => by
    refine (Submodule.Quotient.eq W).2 ⟨Pi.single (D.visitPerm w) 1, ?_⟩
    obtain ⟨a, b⟩ := w
    ext c
    simp only [netInflow, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.single_apply,
      EmbeddingLike.apply_eq_iff_eq]
    generalize D.visitPerm (a, b) = u
    obtain ⟨a', b'⟩ := u
    simp only [Prod.mk.injEq]
    by_cases h₁ : c = a' <;> by_cases h₂ : c = a <;> cases b <;> cases b' <;>
      simp [h₁, h₂]
  have hstep : ∀ x, e x.1 = e (D.edge x).1 := by
    intro x
    cases hx : D.isOutgoing x
    · have h' : D.isOutgoing (D.edge x) = true := by rw [isOutgoing_edge, hx]; rfl
      have := hnext (D.slotVisit (D.edge x))
      rwa [D.visitPerm_slotVisit h', D.edge_edge] at this
    · have := hnext (D.slotVisit x)
      rw [D.visitPerm_slotVisit hx] at this
      exact this.symm
  have hconst : D.pieceSetoid ≤ Setoid.ker fun x => e x.1 := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact hstep x
    · rfl
  let F : (Quotient D.pieceSetoid → ℚ) →ₗ[ℚ] (Fin D.numCrossings → ℚ) ⧸ W :=
    Fintype.linearCombination ℚ (Quotient.lift (fun x => e x.1) fun _ _ h => hconst h)
  have hsurj : Function.Surjective F := by
    intro v
    induction v using Submodule.Quotient.induction_on with | _ f => ?_
    rw [← LinearMap.mem_range, pi_eq_sum_univ f]
    change W.mkQ (∑ c, f c • fun j => if c = j then (1 : ℚ) else 0) ∈ LinearMap.range F
    rw [map_sum]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ⟨Pi.single (Quotient.mk _ (c, 0)) 1, ?_⟩
    simp only [F, Fintype.linearCombination_apply_single, one_smul, Quotient.lift_mk, e]
    congr 1
    ext j
    simp [Pi.single_apply, eq_comm]
  have h := LinearMap.finrank_range_le F
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fintype_fun_eq_card,
    ← Nat.card_eq_fintype_card] at h
  have h' := W.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at h'
  omega

/-- A planar code is flat. -/
theorem isFlat_visitPerm (hD : D.IsPlanar) :
    SkeinState.IsFlat D.visitPerm Finset.univ := by
  classical
  intro Z hZ
  have hturn : Function.Injective D.turn :=
    Function.LeftInverse.injective (g := fun x => (x.1, x.2 - 1)) fun x => by
      simp [UnorientedDiagram.turn]
  have hker : finrank ℚ (LinearMap.ker (netInflow D)) ≤
      D.numCrossings + Nat.card (Quotient D.pieceSetoid) := by
    have h := LinearMap.finrank_range_add_finrank_ker (netInflow D)
    rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    have := D.numCrossings_le
    omega
  have hrange : Nat.card (Quotient D.faceSetoid) ≤
      Nat.card (Quotient D.pieceSetoid) + finrank ℚ (LinearMap.range D.faceJump) := by
    have hfp : D.faceSetoid ≤ D.pieceSetoid := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact .trans _ _ _ (.rel _ _ (Or.inl rfl)) (.rel _ _ (Or.inr rfl))
      · exact .refl _
    let P : (Quotient D.pieceSetoid → ℚ) →ₗ[ℚ] (Quotient D.faceSetoid → ℚ) :=
      LinearMap.funLeft ℚ ℚ (Quotient.map' id hfp)
    have hkerP : LinearMap.ker D.faceJump ≤ LinearMap.range P := by
      intro f hf
      have hin : ∀ w, f (Quotient.mk'' (D.visitIn w)) = f (Quotient.mk'' (D.turn (D.visitIn w))) :=
        fun w => sub_eq_zero.1 (congrFun hf w)
      have hall : ∀ x, f (Quotient.mk'' x) = f (Quotient.mk'' (D.turn x)) := by
        intro x
        cases hx : D.isOutgoing x
        · rw [← D.visitIn_slotVisit hx]; exact hin _
        · have h' : D.isOutgoing (D.edge x) = false := by rw [isOutgoing_edge, hx]; rfl
          have := hin (D.slotVisit (D.edge x))
          rw [D.visitIn_slotVisit h', mk_edge, mk_turn_edge] at this
          exact this.symm
      have hpiece : D.pieceSetoid ≤ Setoid.ker fun x => f (Quotient.mk'' x) := by
        refine Setoid.eqvGen_le ?_
        rintro x y (rfl | rfl)
        · show f _ = f _
          rw [mk_edge, ← hall]
        · exact hall x
      exact ⟨Quotient.lift (fun x => f (Quotient.mk'' x)) fun _ _ h => hpiece h,
        funext fun q => Quotient.inductionOn' q fun x => rfl⟩
    have h := LinearMap.finrank_range_add_finrank_ker D.faceJump
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h
    have h' := (Submodule.finrank_mono hkerP).trans P.finrank_range_le
    rw [finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h'
    omega
  have heq : LinearMap.range D.faceJump = LinearMap.ker (netInflow D) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact D.faceJump_mem_ker f
    · have hF : numClassesUnder (fun x => D.turn (D.edge x)) id =
          Nat.card (Quotient D.faceSetoid) :=
        numClassesUnder_eq_card_quotient (hturn.comp D.edge.injective) Function.injective_id
      have hk : numClassesUnder D.edge D.turn = Nat.card (Quotient D.pieceSetoid) :=
        numClassesUnder_eq_card_quotient D.edge.injective hturn
      have hp : numClassesUnder (fun x => D.turn (D.edge x)) id =
          D.numCrossings + 2 * numClassesUnder D.edge D.turn := hD
      omega
  have hmem : Z ∈ LinearMap.ker (netInflow D) := by
    rw [LinearMap.mem_ker]
    ext c
    simp only [netInflow, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    linarith [hZ.2 c (Finset.mem_univ c)]
  rw [← heq] at hmem
  obtain ⟨f, rfl⟩ := hmem
  exact ⟨_, D.faceJump_spec f⟩

end LinkDiagram

end Canon
