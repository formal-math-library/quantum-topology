/-
The value of one marked edge closed into a loop.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Cycle
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Value
import Canon.Lemmas.SkeinStructure.LoopExpansion.OneLoop.Wheels

/-!
# One marked edge closed into a loop

An edge between two legs that are paired has, in the degree `d > 0` of the marks, the wheel with
`d` spokes times the coefficient of `x ^ d` in its mark as part with one loop; without legs of
the marks it is a circle and counts zero.

## Main results

* `SkeinStructure.LoopExpansion.closedTerm_loop`: the term for given numbers of legs.
* `SkeinStructure.LoopExpansion.closedValue_loop`: the value in a degree.
-/

noncomputable section

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace SkeinStructure.LoopExpansion

open Beads

variable {k : Type*} [Field k] [CharZero k]

omit [CharZero k] in
/-- The wheel, read with the colour zero, is the wheel. -/
theorem toOpenLinear_openClass_wheelGraph (d : ℕ) :
    colouredOpenAlgebra.toOpenLinear k
        (openClass k (fun _ : Fin d => (0 : Colour 1)) ((wheelGraph d).cls k)) = wheel k d := by
  have hlinked : AllLinked (wheelGraph d) := (wheelDiagram d).linked_leg
  rw [openClass_cls, openValue_of_linked _ hlinked,
    colouredOpenAlgebra.toOpenLinear_of]
  refine TangleSpace.of_iso (TangleDiagram.Iso.of_pair (Equiv.refl _) (Equiv.refl _)
    (fun x => ?_) fun s => ?_)
  · have e : ∀ y : HalfEdge (Fin d) (Fin d),
        TangleDiagram.halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) y = y := by
      rintro (⟨v, i⟩ | l) <;> rfl
    exact (congrArg (wheelGraph d).pair (e x)).trans (e _).symm
  · cases s
    change List.Perm ((Finset.univ.filter fun _ : Fin d => (0 : Colour 1) = 0).toList)
      ((List.finRange d).map (Equiv.refl _))
    refine List.Perm.trans ?_ (List.Perm.of_eq (List.map_id _).symm)
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange d)).mpr
      fun l => iff_of_true (by simp) (List.mem_finRange l)

variable {V L : Type} [Fintype V] [DecidableEq V] [IsEmpty V] [Fintype L] [DecidableEq L]
  {G : Diagram V L} {a b : L} (hab : a ≠ b) (hpair : G.pair (Sum.inr a) = Sum.inr b)
  (hLab : ∀ l, l = a ∨ l = b)

include hab hpair hLab in
/-- The term of one closed edge. -/
theorem closedTerm_loop (n : HalfEdge V L → ℕ) (hna : n (Sum.inr a) = 0) :
    closedTerm k 1 G (onePair a b) n =
      if n (Sum.inr b) = 0 then 0 else wheel k (n (Sum.inr b)) := by
  obtain rfl : ‹DecidableEq V› = fun a b => decidableEq_of_subsingleton a b :=
    Subsingleton.elim _ _
  let : DecidableEq V := fun a b => decidableEq_of_subsingleton a b
  have hm : (Sum.map (Equiv.swap a b) id : L ⊕ Bead n → L ⊕ Bead n) =
      Equiv.swap (Sum.inl a) (Sum.inl b) := by
    funext x
    rcases x with l | β
    · exact Sum.inl_injective.map_swap a b l
    · exact (Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)).symm
  have hpb : G.pair (Sum.inr b) = Sum.inr a := by rw [← hpair, G.pair_pair]
  have hM : ∀ x, Equiv.swap (Sum.inl a) (Sum.inl b) (Equiv.swap (Sum.inl a) (Sum.inl b) x) =
      (x : L ⊕ Bead n) := fun x => Equiv.swap_apply_self _ _ x
  have hab' : (Sum.inl a : L ⊕ Bead n) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
  have key : ∀ (M' : L ⊕ Bead n → L ⊕ Bead n) (hM' : ∀ x, M' (M' x) = x) (x : Space k (L ⊕ Bead n)),
      M' = Equiv.swap (Sum.inl a) (Sum.inl b) →
      openClass k (fun _ => (0 : Colour 1)) (Space.contract k 0 M' hM' x) =
        openClass k (fun _ => (0 : Colour 1)) (Space.contract k 0 _ hM x) := by
    rintro _ _ x rfl
    rfl
  unfold closedTerm
  rw [key _ _ _ hm]
  split_ifs with hb
  · have hcircle : ¬(attachGraph G n).GlueProper
        (Equiv.swap (Sum.inl a) (Sum.inl b) : L ⊕ Bead n → L ⊕ Bead n) := fun hP => by
      have hpb' : attachFun G n (oldHalf n (Sum.inr b)) = oldHalf n (Sum.inr a) := by
        rw [attachFun_oldHalf, enter, dif_neg (by omega), dif_neg (by rw [hpb]; omega), hpb]
      have hchase : ∀ c, (attachGraph G n).chase
          (Equiv.swap (Sum.inl a) (Sum.inl b) : L ⊕ Bead n → L ⊕ Bead n) c
            (oldHalf n (Sum.inr a)) = oldHalf n (Sum.inr a) := by
        intro c
        induction c with
        | zero => rfl
        | succ c ih =>
          rw [chase, if_neg (by simp [oldHalf, legMap, hab.symm])]
          rw [show legMap (Equiv.swap (Sum.inl a) (Sum.inl b) : L ⊕ Bead n → L ⊕ Bead n)
            (oldHalf n (Sum.inr a)) = (oldHalf n (Sum.inr b) : BeadedHalfEdge n) from
              congrArg Sum.inr (Equiv.swap_apply_left _ _), attachGraph_pair, hpb', ih]
      have h := hP (Sum.inl a)
      rw [show (Sum.inr (Sum.inl a) : BeadedHalfEdge n) = oldHalf n (Sum.inr a) from rfl,
        hchase] at h
      have h2 : Equiv.swap (Sum.inl a) (Sum.inl b) (Sum.inl a) = (Sum.inl a : L ⊕ Bead n) :=
        Sum.inr_injective h
      rw [Equiv.swap_apply_left] at h2
      exact hab' h2.symm
    rw [contract_zero_eq_zero _ hM hcircle, map_zero, map_zero, map_zero]
  · have hadj : (attachGraph G n).pair (Sum.inr (Sum.inl a)) ≠ Sum.inr (Sum.inl b) := by
      rw [attachGraph_pair]
      change enter G n (Sum.inr a) ≠ oldHalf n (Sum.inr b)
      rw [enter, dif_neg (by omega), dif_pos (by rw [hpair]; omega)]
      simp [oldHalf]
    let g := loopLeg n hab hLab hna
    have hcls : ∀ hv, ((attachGraph G n).glue
          (Equiv.swap (Sum.inl a) (Sum.inl b) : L ⊕ Bead n → L ⊕ Bead n) hv).cls k =
        Space.relabelLegs k g ((wheelGraph (n (Sum.inr b))).cls k) := fun hv => by
      have he : loopEquiv n hab hLab hna =
          (legEquiv (Fin (n (Sum.inr b))) g).trans (vertexEquiv _ (loopVertex n hLab hna)) := by
        ext x
        rcases x with ⟨v, i⟩ | l <;> rfl
      have hgraph : ((wheelGraph (n (Sum.inr b))).relabelLegs g).relabel (loopVertex n hLab hna) =
          (attachGraph G n).glue _ hv := by
        rw [← glue_attachGraph_loop n hab hpair hLab hna (Nat.pos_of_ne_zero hb) hv,
          Diagram.relabel, Diagram.relabelLegs, Diagram.map_map, ← he, Diagram.map_map,
          Equiv.symm_trans_self, Diagram.map_refl]
      rw [Space.relabelLegs_cls, ← hgraph, Diagram.cls_relabel]
    rw [contract_zero_of_glueProper _ hM (glueProper_swap hab' hadj), hcls,
      openClass_relabelLegs g _ _ (fun _ => rfl), toOpenLinear_openClass_wheelGraph]
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hb
    rw [he, loopComponent_wheel_succ, if_pos rfl]

include hab hpair hLab in
/-- **One closed edge stands for wheels.** -/
theorem closedValue_loop {f : HalfEdge V L → PowerSeries k} (hfa : f (Sum.inr a) = 1) (d : ℕ) :
    closedValue k 1 G (onePair a b) f d =
      if d = 0 then 0 else PowerSeries.coeff d (f (Sum.inr b)) • wheel k d := by
  classical
  have hne : (Sum.inr a : HalfEdge V L) ≠ Sum.inr b := fun e => hab (Sum.inr_injective e)
  have hcases : ∀ h : HalfEdge V L, h = Sum.inr a ∨ h = Sum.inr b := by
    rintro (⟨v, _⟩ | l)
    · exact isEmptyElim v
    · exact (hLab l).imp (congrArg Sum.inr) (congrArg Sum.inr)
  have huniv : (Finset.univ : Finset (HalfEdge V L)) = {Sum.inr a, Sum.inr b} :=
    Finset.ext fun h => by simpa using hcases h
  rw [closedValue, Finset.sum_eq_single
    (Function.update (fun _ => 0) (Sum.inr b) d : HalfEdge V L → ℕ)]
  · rw [closedTerm_loop hab hpair hLab _ (Function.update_of_ne hne _ _), Function.update_self,
      huniv, Finset.prod_pair hne, Function.update_self, Function.update_of_ne hne, hfa]
    simp [smul_ite]
  · intro n hn hn'
    rw [Finset.mem_filter, huniv, Finset.sum_pair hne] at hn
    rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inr a)), zero_smul]
    rw [hfa, PowerSeries.coeff_one, if_neg]
    intro h0
    refine hn' (funext fun h => ?_)
    rcases hcases h with rfl | rfl
    · rw [h0, Function.update_of_ne hne]
    · rw [Function.update_self]
      omega
  · intro hn
    refine absurd ?_ hn
    rw [Finset.mem_filter, huniv, Finset.sum_pair hne, Fintype.mem_piFinset]
    refine ⟨fun h => ?_, by simp [hne]⟩
    rcases hcases h with rfl | rfl <;> simp [hne]

end SkeinStructure.LoopExpansion

end
