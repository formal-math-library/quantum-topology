/-
Thickenings as moves keeping marks.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EdgeCycle
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedRoots
import Canon.Lemmas.Topology.TetrahedralGluing.RootedReduction
import Canon.Lemmas.Topology.TetrahedralGluing.VPatch

/-!
# A thickening by the four moves

A 1–4 move on the middle tetrahedron of a thickening makes both edges of degree two edges of
degree three.  The 3–2 moves around them leave the cones over the faces of the tetrahedron.  So
the thickening of one of several tetrahedra follows the four moves, which keep the marks.
-/

open Equiv

namespace TetrahedralGluing

namespace Patch

/-- The thickening after a 1–4 move on its middle tetrahedron. -/
def thickCones : Patch (Fin 2 ⊕ Fin 4) (Fin 4) where
  partner
    | .inl (.inl i, c) =>
      if i = 0 ↔ c.val < 2 then .inl (.inr c, c) else .inr c
    | .inl (.inr a, c) =>
      if c = a then .inl (.inl (if a.val < 2 then 0 else 1), a) else .inl (.inr c, a)
    | .inr b => .inl (.inl (if b.val < 2 then 1 else 0), b)
  map
    | .inl (.inl i, c) => if i = 0 ↔ c.val < 2 then 1 else swap c 3
    | .inl (.inr a, c) => if c = a then 1 else swap a c
    | .inr b => swap b 3
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port _ := rfl

/-- The thickening after the 1–4 move and the first 3–2 move. -/
def thickHalf : Patch (Fin 3 ⊕ Fin 2) (Fin 4) where
  partner
    | .inl (.inl k, c) => ![![.inr 0, .inr 1, .inl (.inl 1, 2), .inl (.inl 2, 3)],
        ![.inl (.inr 1, 1), .inl (.inr 1, 2), .inl (.inl 0, 2), .inl (.inl 2, 2)],
        ![.inl (.inr 0, 1), .inl (.inr 0, 2), .inl (.inl 1, 3), .inl (.inl 0, 3)]] k c
    | .inl (.inr i, c) => ![![.inr 3, .inl (.inl 2, 0), .inl (.inl 2, 1), .inl (.inr 1, 3)],
        ![.inr 2, .inl (.inl 1, 0), .inl (.inl 1, 1), .inl (.inr 0, 3)]] i c
    | .inr b => ![.inl (.inl 0, 0), .inl (.inl 0, 1), .inl (.inr 1, 0), .inl (.inr 0, 0)] b
  map
    | .inl (.inl k, c) => ![![swap 0 3, swap 1 3, 1, 1],
        ![labelPerm ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide),
          labelPerm ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide), 1, swap 2 3],
        ![labelPerm ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
          labelPerm ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide), swap 2 3, 1]] k c
    | .inl (.inr i, c) => ![![labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
          labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
          labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide), 1],
        ![labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
          labelPerm ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide),
          labelPerm ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide), 1]] i c
    | .inr b => ![swap 0 3, swap 1 3,
        labelPerm ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
        labelPerm ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)] b
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port := by decide +kernel

/-- The middle tetrahedron of a thickening apart. -/
def thickSplit : Fin 3 ≃ Fin 2 ⊕ Fin 1 where
  toFun := ![.inl 0, .inr 0, .inl 1]
  invFun := Sum.elim ![0, 2] fun _ => 1
  left_inv := by decide
  right_inv := by decide

/-- The tetrahedra around the first edge of degree three apart. -/
def firstRingSplit : Fin 2 ⊕ Fin 4 ≃ Fin 3 ⊕ Fin 3 where
  toFun := Sum.elim ![.inr 0, .inl 0] ![.inr 1, .inr 2, .inl 1, .inl 2]
  invFun := Sum.elim ![.inl 1, .inr 2, .inr 3] ![.inl 0, .inr 0, .inr 1]
  left_inv := by decide
  right_inv := by decide

/-- The labels around the first edge of degree three. -/
def firstRingLabel : Fin 2 ⊕ Fin 4 → Perm (Fin 4) :=
  Sum.elim ![labelPerm ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide), 1]
    ![labelPerm ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide),
      labelPerm ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide), 1, 1]

/-- The labels around the second edge of degree three. -/
def secondRingLabel : Fin 3 ⊕ Fin 2 → Perm (Fin 4) :=
  Sum.elim ![labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
      labelPerm ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide),
      labelPerm ![3, 2, 1, 0] ![3, 2, 1, 0] (by decide) (by decide)] ![1, 1]

/-- The cones read as the two left and the two made by the last move. -/
def coneSplit : Fin 4 ≃ Fin 2 ⊕ Fin 2 where
  toFun := ![.inr 1, .inr 0, .inl 1, .inl 0]
  invFun := Sum.elim ![3, 2] ![1, 0]
  left_inv := by decide
  right_inv := by decide

/-- The labels of the cones after the last move. -/
def coneLabel : Fin 4 → Perm (Fin 4) :=
  ![labelPerm ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide),
    labelPerm ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    labelPerm ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide),
    labelPerm ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide)]

/-- The vertices in the thickening after the 1–4 move, the new one the last. -/
def thickConesVertex : (Fin 2 ⊕ Fin 4) × Fin 4 → Fin 5
  | (.inl _, c) => c.castSucc
  | (.inr a, c) => if c = a then 4 else c.castSucc

/-- The vertices in the thickening after the first 3–2 move. -/
def thickHalfVertex : (Fin 3 ⊕ Fin 2) × Fin 4 → Fin 5
  | (.inl k, c) => if k = 1 ∧ c = 2 ∨ k = 2 ∧ c = 3 then 4 else c.castSucc
  | (.inr i, c) => ![![4, 0, 1, 2], ![4, 0, 1, 3]] i c

/-- The vertices of the first move around an edge. -/
def firstAxisVertex : Fin 5 → Fin 5 :=
  ![4, 0, 1, 2, 3]

/-- A thickening is exchanged for the cones over the faces of the tetrahedron by moves keeping
the marks of the four old vertices. -/
theorem markedEquivalent_thickTetrahedron (μ : Fin 5 → Prop) (hμ : ¬μ 4) :
    thickTetrahedron.MarkedEquivalent (fun c => μ c.2.castSucc) coneTetrahedra
      fun c => μ (fourVertex c) := by
  have hone : ∀ (τ : Type) (C : Context τ (Fin 4)) (m : τ × Fin 4 → Prop),
      (Nonempty (Fin 2) → Nonempty τ) → TetrahedralGluing.MarkedEquivalent
        (tetrahedron.withMarks C m fun c => μ (oneVertex c))
        (coneTetrahedra.withMarks C m fun c => μ (fourVertex c)) := fun τ C m hτ =>
    have := hτ inferInstance
    Relation.EqvGen.rel _ _ (.oneFour C m μ hμ)
  have hthree : ∀ ν : Fin 5 → Prop, threeBipyramid.MarkedEquivalent
      (fun c => ν (threeVertex c)) twoBipyramid fun c => ν (twoVertex c) := fun ν τ C m =>
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (.twoThree C m ν))
  have h1 := MarkedEquivalent.inside
    (P₀ := thickTetrahedron.relabelled thickSplit fun _ => 1) (Q₀ := thickCones)
    (fun τ C => exists_assemble_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) C) hone fun c => μ c.2.castSucc
  have h2 := MarkedEquivalent.inside
    (P₀ := thickCones.relabelled firstRingSplit firstRingLabel) (Q₀ := thickHalf)
    (fun τ C => exists_assemble_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) C) (fun τ C m _ => hthree (fun i => μ (firstAxisVertex i)) τ C m)
    fun c => μ (thickHalfVertex (.inl c.1, c.2))
  have h3 := MarkedEquivalent.inside
    (P₀ := thickHalf.relabelled (Equiv.sumComm _ _) secondRingLabel)
    (Q₀ := coneTetrahedra.relabelled coneSplit coneLabel)
    (fun τ C => exists_assemble_eq (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) C) (fun τ C m _ => hthree (fun i => μ (axisVertex i)) τ C m)
    fun c => μ (thickHalfVertex (.inr c.1, c.2))
  have a1 : ∀ c : (Fin 2 ⊕ Fin 1) × Fin 4, ((thickSplit.symm c.1, (1 : Perm (Fin 4))⁻¹ c.2) :
      Fin 3 × Fin 4).2.castSucc = Sum.elim (fun _ => c.2.castSucc)
        (fun i => oneVertex (i, c.2)) c.1 := by decide +kernel
  have a2 : ∀ c : (Fin 2 ⊕ Fin 4) × Fin 4,
      Sum.elim (fun _ => c.2.castSucc) (fun a => fourVertex (a, c.2)) c.1 = thickConesVertex c := by
    decide +kernel
  have a3 : ∀ c : (Fin 3 ⊕ Fin 3) × Fin 4,
      thickConesVertex (firstRingSplit.symm c.1,
          (firstRingLabel (firstRingSplit.symm c.1))⁻¹ c.2) =
        Sum.elim (fun k => thickHalfVertex (.inl k, c.2))
          (fun k => firstAxisVertex (threeVertex (k, c.2))) c.1 := by decide +kernel
  have a4 : ∀ c : (Fin 3 ⊕ Fin 2) × Fin 4,
      Sum.elim (fun k => thickHalfVertex (.inl k, c.2))
          (fun i => firstAxisVertex (twoVertex (i, c.2))) c.1 = thickHalfVertex c := by
    decide +kernel
  have a5 : ∀ c : (Fin 2 ⊕ Fin 3) × Fin 4,
      thickHalfVertex ((Equiv.sumComm (Fin 3) (Fin 2)).symm c.1,
          (secondRingLabel ((Equiv.sumComm (Fin 3) (Fin 2)).symm c.1))⁻¹ c.2) =
        Sum.elim (fun i => thickHalfVertex (.inr i, c.2))
          (fun k => axisVertex (threeVertex (k, c.2))) c.1 := by decide +kernel
  have a6 : ∀ c : (Fin 2 ⊕ Fin 2) × Fin 4,
      fourVertex (coneSplit.symm c.1, (coneLabel (coneSplit.symm c.1))⁻¹ c.2) =
        Sum.elim (fun i => thickHalfVertex (.inr i, c.2))
          (fun i => axisVertex (twoVertex (i, c.2))) c.1 := by decide +kernel
  have e1 : (fun c : (Fin 2 ⊕ Fin 4) × Fin 4 => Sum.elim (fun _ => μ c.2.castSucc)
      (fun a => μ (fourVertex (a, c.2))) c.1) = fun c => μ (thickConesVertex c) :=
    funext fun c => by rw [← a2]; rcases c with ⟨g | a, i⟩ <;> rfl
  have e2 : (fun c : (Fin 3 ⊕ Fin 2) × Fin 4 => Sum.elim
      (fun g => μ (thickHalfVertex (.inl g, c.2)))
      (fun i => μ (firstAxisVertex (twoVertex (i, c.2)))) c.1) = fun c => μ (thickHalfVertex c) :=
    funext fun c => by rw [← a4]; rcases c with ⟨g | a, i⟩ <;> rfl
  have s1 : thickTetrahedron.MarkedEquivalent (fun c => μ c.2.castSucc) thickCones
      fun c => μ (thickConesVertex c) := by
    refine (markedEquivalent_relabelled _ thickSplit (fun _ => 1) _).trans ?_
    rw [← e1]
    convert h1 using 2 with c
    rw [a1]
    rcases c with ⟨g | i, a⟩ <;> rfl
  have s2 : thickCones.MarkedEquivalent (fun c => μ (thickConesVertex c)) thickHalf
      fun c => μ (thickHalfVertex c) := by
    refine (markedEquivalent_relabelled _ firstRingSplit firstRingLabel _).trans ?_
    rw [← e2]
    convert h2 using 2 with c
    rw [a3]
    rcases c with ⟨g | i, a⟩ <;> rfl
  refine (s1.trans s2).trans ((markedEquivalent_relabelled _ (Equiv.sumComm _ _)
    secondRingLabel _).trans ?_)
  refine MarkedEquivalent.trans ?_
    (markedEquivalent_relabelled _ coneSplit coneLabel fun c => μ (fourVertex c)).symm
  convert h3 using 2 with c c
  · rw [a5]
    rcases c with ⟨g | i, a⟩ <;> rfl
  · rw [a6]
    rcases c with ⟨g | i, a⟩ <;> rfl

end Patch

open Patch in
/-- Thickening one of several tetrahedra is a sequence of rooted moves that carries the roots. -/
theorem rootedEquivalent_thick {τ : Type} [Nonempty τ] (C : Context τ (Fin 4))
    {S : Set (tetrahedron.assemble C).EndPair}
    (hS : ∀ r ∈ S, (tetrahedron.assemble C).tail r = r) :
    RootedEquivalent ⟨_, tetrahedron.assemble C, S⟩
      ⟨_, thickTetrahedron.assemble C, thickReplacement.oldClass C '' S⟩ := by
  classical
  let K := tetrahedron.assemble C
  let μ : Fin 5 → Prop := Fin.snoc (fun i => K.cornerClass (.inr 0, i) ∈ S) False
  have h4 : ¬μ 4 := fun h => by
    change Fin.snoc (α := fun _ => Prop) _ False (Fin.last 4) at h
    rw [Fin.snoc_last] at h
    exact h
  have hμ : ∀ i : Fin 4, μ i.castSucc ↔ K.cornerClass (.inr 0, i) ∈ S := fun i => by simp [μ]
  let m : τ × Fin 4 → Prop := fun c => K.cornerClass (.inl c.1, c.2) ∈ S
  have hmark : ∀ c, (tetrahedron.withMarks C m fun c => μ (oneVertex c)).mark c ↔
      K.cornerClass c ∈ S := by
    rintro ⟨t | s, i⟩
    · exact Iff.rfl
    · obtain rfl := Subsingleton.elim s 0
      exact hμ i
  have hroots : markRoots K (tetrahedron.withMarks C m fun c => μ (oneVertex c)).mark = S := by
    ext v
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (hmark c).1 hc
    · intro hv
      obtain ⟨c, rfl⟩ := exists_cornerClass (hS v hv)
      exact ⟨c, (hmark c).2 hv, rfl⟩
  have hresp : K.RespectsGluing (tetrahedron.withMarks C m fun c => μ (oneVertex c)).mark :=
    fun t a c hac =>
    by
    have e : K.cornerClass ((K.partner (t, a)).1, K.vertexMap (t, a) c) = K.cornerClass (t, c) :=
      K.endPair_map hac hac
    exact ((hmark _).trans (iff_of_eq (congrArg (· ∈ S) e))).trans (hmark (t, c)).symm
  have hM : TetrahedralGluing.MarkedEquivalent
      (tetrahedron.withMarks C m fun c => μ (oneVertex c))
      (thickTetrahedron.withMarks C m fun c => μ c.2.castSucc) :=
    .trans (Relation.EqvGen.rel _ _ (.oneFour C m μ h4))
      (Relation.EqvGen.symm _ _ (markedEquivalent_thickTetrahedron μ h4 τ C m))
  have h := hM.rootedEquivalent_of_respectsGluing.2 hresp
  change RootedEquivalent ⟨_, K, markRoots K _⟩ ⟨_, _, markRoots _ _⟩ at h
  have e : markRoots (thickTetrahedron.assemble C)
      (thickTetrahedron.withMarks C m fun c => μ c.2.castSucc).mark = _ :=
    markRoots_replace thickReplacement C m (μ := fun c => μ (oneVertex c))
    (ν := fun c : Fin 3 × Fin 4 => μ c.2.castSucc) (fun r hr => by
      have key : ∀ r : Fin 1 × Fin 4,
          (thickReplacement.fwd (r.1, r.2, r.2)).2.1.castSucc = oneVertex r := by decide +kernel
      rw [key r]
      exact hr)
    fun d hd => ⟨(0, d.2), hd, by
      have key : ∀ d : Fin 3 × Fin 4, thickTetrahedron.InnerNear thickReplacement.depth
          (thickReplacement.fwd (0, d.2, d.2)) (d.1, d.2, d.2) := by decide +kernel
      exact key d⟩
  rw [hroots] at h e
  change RootedEquivalent _ ⟨_, thickTetrahedron.assemble C, markRoots (thickTetrahedron.assemble C)
    (thickTetrahedron.withMarks C m fun c => μ c.2.castSucc).mark⟩ at h
  rwa [e] at h

open Patch in
/-- Thickening keeps the number of vertices. -/
theorem card_vertices_thick {τ : Type} (C : Context τ (Fin 4)) :
    Nat.card (thickTetrahedron.assemble C).Vertices = Nat.card (tetrahedron.assemble C).Vertices :=
  (Nat.card_congr (Equiv.ofBijective
    (fun v : (tetrahedron.assemble C).Vertices =>
      (⟨thickReplacement.oldClass C v,
        (thickReplacement.transfer_inl_isVertex C v).2 v.2⟩ :
          (thickTetrahedron.assemble C).Vertices))
    ⟨fun u v h => Subtype.ext (thickReplacement.oldClass_injective C rfl
        (congrArg Subtype.val h)),
      fun w => by
        obtain ⟨v, hv, hvw⟩ := thickReplacement.exists_oldClass_eq C (by decide +kernel) w w.2
        exact ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩)).symm

end TetrahedralGluing
