/-
The sum of tangle diagrams in the plane and of virtual tangle diagrams.
-/
import Canon.Diagram.TangleSum
import Canon.Lemmas.BarNatan.ArcDiagramExt
import Canon.Published3.VirtualTangle.Operations
import Canon.Published3.VirtualTangle.PlaneTangle

/-!
# The sum of plane tangle diagrams

The sum of two plane tangle diagrams with four ends is their sum as virtual tangle diagrams, and
adding a crossing on the right is adding a tangle with one crossing.  So the integer tangle `n + 1`
is the sum of the integer tangles `n` and `1`.

## Main results

* `Published3.Links.ofPlane_tangleSum`: the sum in the plane is the sum of virtual diagrams.
* `Published3.Links.hTwist_eq_tangleSum`: a crossing added on the right.
* `Published3.Links.integerTangle_succ`, `Published3.Links.integerTangle_neg_succ`: integer tangles
  as repeated sums.
-/

namespace Published3.Links

open BarNatan VirtualTangleDiagram Diagram

section Sum

/-- The partner of a place after the last two ends are joined. -/
theorem joinIncl_pair {k : ℕ} (D : VirtualTangleDiagram (k + 2))
    (x : ArcEnd (Fin D.numCrossings) (fun _ => 4) k) :
    joinIncl D.numCrossings k (D.joinLastEnds.arcs.pair x) =
      detach D.arcs.pair (Sum.inl (Fin.natAdd k 0)) (Sum.inl (Fin.natAdd k 1))
        (joinIncl D.numCrossings k x) := by
  obtain ⟨y, hy⟩ := exists_detach_joinIncl D.arcs x
  exact (congrArg _ (pull_eq (joinProj_joinIncl _ _) hy)).trans hy.symm

/-- The points of two plane tangle diagrams with four ends, as places of the virtual diagram whose
inner ends are joined in the sum. -/
def sumPlace (m n : ℕ) :
    ((Fin m × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ≃
      ArcEnd (Fin (m + n)) (fun _ => 4) (4 + 2 + 2) :=
  ((Equiv.sumCongr (planeEnd m 2 2) (planeEnd n 2 2)).trans (juxtaposeEnd m n 4 4)).trans
    (Equiv.sumCongr sumEnds (Equiv.refl _))

/-- The arcs of two plane diagrams are those of the virtual diagram made from them. -/
theorem sumPlace_map (S T : TangleB.PD 2 2) (u) :
    sumPlace S.numCrossings T.numCrossings (Sum.map S.edge T.edge u) =
      (((ofPlane S).juxtapose (ofPlane T)).renumber sumEnds).arcs.pair
        (sumPlace S.numCrossings T.numCrossings u) := by
  rcases u with u | u <;> simp [sumPlace, renumber, juxtapose, ofPlane]

/-- The points of a sum of plane diagrams are the places other than the four joined ends. -/
theorem sumPlace_sumIncl (m n : ℕ) (x : (Fin (m + n) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    sumPlace m n (sumIncl m n x) =
      joinIncl (m + n) (4 + 2) (joinIncl (m + n) 4 (planeEnd (m + n) 2 2 x)) := by
  rcases x with ⟨c, i⟩ | i | i
  · induction c using Fin.addCases with
    | left c =>
      have : sumIncl m n (Sum.inl (Fin.castAdd n c, i)) = Sum.inl (Sum.inl (c, i)) := by
        simp [sumIncl]
      rw [this]
      rfl
    | right c =>
      have : sumIncl m n (Sum.inl (Fin.natAdd m c, i)) = Sum.inr (Sum.inl (c, i)) := by
        simp [sumIncl]
      rw [this]
      rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl

/-- The partner of a point in the sum of two plane diagrams. -/
theorem sumIncl_edge (S T : TangleB.PD 2 2)
    (x : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    sumIncl S.numCrossings T.numCrossings ((tangleSum S T).edge x) =
      detach (detach (Sum.map S.edge T.edge)
        (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)))
        (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inr endSW)) (sumIncl _ _ x) := by
  obtain ⟨y, hy⟩ := exists_detach_detach_sumIncl S T x
  exact (congrArg _ (pull_eq (sumProj_sumIncl _ _) hy)).trans hy.symm

/-- The arcs of the sum of two plane diagrams are those of the sum of the virtual diagrams. -/
theorem planeEnd_edge (S T : TangleB.PD 2 2)
    (x : (Fin (S.numCrossings + T.numCrossings) × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) :
    planeEnd (S.numCrossings + T.numCrossings) 2 2 ((tangleSum S T).edge x) =
      (sum (ofPlane S) (ofPlane T)).arcs.pair
        (planeEnd (S.numCrossings + T.numCrossings) 2 2 x) := by
  apply joinIncl_injective _ 4
  apply joinIncl_injective _ (4 + 2)
  refine (sumPlace_sumIncl _ _ _).symm.trans ((congrArg _ (sumIncl_edge S T x)).trans ?_)
  refine (map_detach (sumPlace _ _).injective
    (map_detach (sumPlace _ _).injective (sumPlace_map S T) _ _) _ _ _).trans ?_
  let D : VirtualTangleDiagram (4 + 2 + 2) :=
    ((ofPlane S).juxtapose (ofPlane T)).renumber sumEnds
  have h₁ := congrArg (joinIncl D.numCrossings (4 + 2)) (joinIncl_pair (k := 4) D.joinLastEnds
    (planeEnd (S.numCrossings + T.numCrossings) 2 2 x))
  have h₂ := map_detach (joinIncl_injective _ _) (joinIncl_pair (k := 4 + 2) D)
    (Sum.inl (Fin.natAdd 4 0)) (Sum.inl (Fin.natAdd 4 1))
    (joinIncl D.numCrossings 4 (planeEnd (S.numCrossings + T.numCrossings) 2 2 x))
  exact Eq.trans (congrArg _ (sumPlace_sumIncl _ _ _)) (h₁.trans h₂).symm

/-- After the top ends are joined, the inner bottom ends are joined to each other when both
diagrams have an arc between their inner ends. -/
theorem detach_map_eq_iff (S T : TangleB.PD 2 2) :
    detach (Sum.map S.edge T.edge) (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW))
        (Sum.inl (Sum.inr endSE)) = Sum.inr (Sum.inr endSW) ↔
      S.edge (Sum.inr endNE) = Sum.inr endSE ∧ T.edge (Sum.inr endNW) = Sum.inr endSW := by
  have h₁ : Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.map S.edge T.edge (Sum.inr (Sum.inr endNW)))
      (Sum.inl (Sum.inr endSE)) = Sum.inl (Sum.inr endSE) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  rw [detach, h₁, Sum.map_inl, Sum.map_inr]
  by_cases h : S.edge (Sum.inr endNE) = Sum.inr endSE
  · rw [← h, S.edge_edge, Equiv.swap_apply_left]
    simp
  · rw [Equiv.swap_apply_of_ne_of_ne (fun h' => h ?_) (by simp)]
    · simp [h]
    · rw [← Sum.inl_injective h', S.edge_edge]

/-- The sum of two plane diagrams has as many closed curves as the sum of the virtual diagrams. -/
theorem loops_sum (S T : TangleB.PD 2 2) :
    (sum (ofPlane S) (ofPlane T)).arcs.loops = (tangleSum S T).loops := by
  let D : VirtualTangleDiagram (4 + 2 + 2) :=
    ((ofPlane S).juxtapose (ofPlane T)).renumber sumEnds
  have h₁ : ¬ D.arcs.pair (Sum.inl (Fin.natAdd (4 + 2) 0)) = Sum.inl (Fin.natAdd (4 + 2) 1) := by
    intro h
    have h' := (sumPlace_map S T (Sum.inl (Sum.inr endNE))).trans h
    exact Sum.inl_ne_inr ((sumPlace S.numCrossings T.numCrossings).injective
      (h'.trans (rfl : _ = sumPlace S.numCrossings T.numCrossings (Sum.inr (Sum.inr endNW)))))
  have h₂ : D.joinLastEnds.arcs.pair (Sum.inl (Fin.natAdd 4 0)) = Sum.inl (Fin.natAdd 4 1) ↔
      S.edge (Sum.inr endNE) = Sum.inr endSE ∧ T.edge (Sum.inr endNW) = Sum.inr endSW := by
    have h₃ := (joinIncl_pair (k := 4 + 2) D (Sum.inl (Fin.natAdd 4 0))).trans
      (map_detach (sumPlace S.numCrossings T.numCrossings).injective (sumPlace_map S T)
        (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inr endNW)) (Sum.inl (Sum.inr endSE))).symm
    refine Iff.trans ?_ (detach_map_eq_iff S T)
    refine (joinIncl_injective D.numCrossings (4 + 2)).eq_iff.symm.trans
      ((Eq.congr_left h₃).trans ?_)
    exact (sumPlace S.numCrossings T.numCrossings).injective.eq_iff' rfl
  exact congrArg₂ (· + ·) (congrArg (S.loops + T.loops + ·) (if_neg h₁)) (if_congr h₂ rfl rfl)

/-- The sum of two plane tangle diagrams with four ends is their sum as virtual tangle diagrams. -/
theorem ofPlane_tangleSum (S T : TangleB.PD 2 2) :
    ofPlane (tangleSum S T) = sum (ofPlane S) (ofPlane T) := by
  have h₁ : ∀ x, (ofPlane (tangleSum S T)).arcs.pair x =
      (sum (ofPlane S) (ofPlane T)).arcs.pair x := fun x =>
    (planeEnd_edge S T ((planeEnd (S.numCrossings + T.numCrossings) 2 2).symm x)).trans
      (congrArg _ (Equiv.apply_symm_apply _ _))
  have h₂ : (tangleSum S T).oddOver = Fin.append S.oddOver T.oddOver := by
    funext c
    induction c using Fin.addCases with
    | left c => simp [tangleSum]
    | right c => simp [tangleSum]
  exact congrArg₂ (VirtualTangleDiagram.mk (S.numCrossings + T.numCrossings))
    (ArcDiagram.ext h₁ (loops_sum S T).symm) h₂

end Sum

section Crossing

/-- The arcs of a tangle diagram with one crossing added on the right, in terms of the arcs of the
diagram and of a pairing of the four darts of the new crossing. -/
theorem hTwist_edge (pos : Bool) (T : TangleB.PD 2 2)
    (u : ((Fin T.numCrossings × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ZMod 4) :
    (hTwist pos T).edge (joinLastCrossing u) = joinLastCrossing
      (Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr 1)
        (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr 0)
          (Sum.map T.edge (fun i => 3 - i) (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr 0)
            (Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr 1) u))))) := by
  have h : ∀ v, lastCrossingEquiv (Sum.map T.edge (fun i => 3 - i) v) =
      extendEdge T.edge (fun i => 3 - i) (lastCrossingEquiv v) := by
    intro v
    simp [lastCrossingEquiv, extendEdge, splitLastCrossing_joinLastCrossing]
  have h₁ := map_detach lastCrossingEquiv.injective (map_detach lastCrossingEquiv.injective h
    (Sum.inl (Sum.inr endNE)) (Sum.inr 3)) (Sum.inl (Sum.inr endSE)) (Sum.inr 2) u
  refine Eq.trans h₁.symm (congrArg joinLastCrossing ?_)
  have e₁ : Sum.map T.edge (fun i : ZMod 4 => 3 - i) (Sum.inr 3) = Sum.inr 0 := rfl
  have e₂ : detach (Sum.map T.edge fun i : ZMod 4 => 3 - i) (Sum.inl (Sum.inr endNE)) (Sum.inr 3)
      (Sum.inr 2) = Sum.inr 1 := by
    refine detach_of_pair (fun v => ?_) rfl (by simp) (by simp)
      (fun h => absurd (Sum.inr_injective h) (by decide))
      (fun h => absurd (Sum.inr_injective h) (by decide))
    rcases v with v | v
    · simp [T.edge_edge]
    · simp
  rw [detach, e₂, detach, e₁]

/-- The arcs after the inner ends of a diagram and of a tangle with one crossing are joined. -/
theorem detach_sum_one {P : Type*} [DecidableEq P] (σ : P → P) (hσ : ∀ x, σ (σ x) = x) (ne se : P)
    (X : (Fin 1 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 → (Fin 1 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)
    (hX : ∀ x, X (X x) = x) (h₀ : X (Sum.inr endNW) = Sum.inl (0, 0))
    (h₁ : X (Sum.inr endSW) = Sum.inl (0, 1)) (u : P ⊕ ((Fin 1 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)) :
    detach (detach (Sum.map σ X) (Sum.inl ne) (Sum.inr (Sum.inr endNW)))
      (Sum.inl se) (Sum.inr (Sum.inr endSW)) u =
      Equiv.swap (Sum.inl se) (Sum.inr (Sum.inl (0, 1)))
        (Equiv.swap (Sum.inl ne) (Sum.inr (Sum.inl (0, 0)))
          (Sum.map σ X (Equiv.swap (Sum.inl ne) (Sum.inr (Sum.inl (0, 0)))
            (Equiv.swap (Sum.inl se) (Sum.inr (Sum.inl (0, 1))) u)))) := by
  have e₂ : detach (Sum.map σ X) (Sum.inl ne)
      (Sum.inr (Sum.inr endNW)) (Sum.inr (Sum.inr endSW)) = Sum.inr (Sum.inl (0, 1)) := by
    refine detach_of_pair (fun v => ?_) (by simp [h₁]) (by simp) (by simp) (by simp) (by simp)
    rcases v with v | v
    · simp [hσ]
    · simp [hX]
  rw [detach, e₂, detach, Sum.map_inr, h₀]

/-- Joining a tangle with one crossing on the right and adding a crossing on the right give the
same arcs. -/
theorem swap_sumIncl_joinLastCrossing (n : ℕ)
    (σ : (Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 → (Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)
    (X : (Fin 1 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2 → (Fin 1 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2)
    (h₂ : X (Sum.inl (0, 2)) = Sum.inr endSE) (h₃ : X (Sum.inl (0, 3)) = Sum.inr endNE)
    (h₂' : X (Sum.inr endSE) = Sum.inl (0, 2)) (h₃' : X (Sum.inr endNE) = Sum.inl (0, 3))
    (u : ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ZMod 4) :
    Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inl (0, 1)))
      (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inl (0, 0)))
        (Sum.map σ X (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inl (0, 0)))
          (Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inl (0, 1)))
            (sumIncl n 1 (joinLastCrossing u)))))) =
      sumIncl n 1 (joinLastCrossing
        (Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr 1)
          (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr 0)
            (Sum.map σ (fun i => 3 - i) (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr 0)
              (Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr 1) u)))))) := by
  have a : ∀ d, sumIncl n 1 (joinLastCrossing (Sum.inl (Sum.inl d))) = Sum.inl (Sum.inl d) := by
    intro d
    simp [joinLastCrossing, sumIncl]
  have b : ∀ i, sumIncl n 1 (joinLastCrossing (Sum.inr i)) = Sum.inr (Sum.inl (0, i)) := by
    intro i
    simp [joinLastCrossing, sumIncl]
  have c₁ : sumIncl n 1 (joinLastCrossing (Sum.inl (Sum.inr endSE))) = Sum.inr (Sum.inr endSE) :=
    rfl
  have c₃ : sumIncl n 1 (joinLastCrossing (Sum.inl (Sum.inr endNE))) = Sum.inr (Sum.inr endNE) :=
    rfl
  have d : ∀ p, p ≠ Sum.inr endSE → p ≠ Sum.inr endNE →
      sumIncl n 1 (joinLastCrossing (Sum.inl p)) = Sum.inl p := by
    rintro (p | p | p) h h'
    · exact a p
    · fin_cases p
      · rfl
      · exact absurd rfl h
    · fin_cases p
      · rfl
      · exact absurd rfl h'
  obtain ⟨z₁, z₂, z₃, z₄, z₅⟩ : (0 : ZMod 4) ≠ 1 ∧ (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1 ∧
    (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 := by decide
  have w : (3 : ZMod 4) - 1 = 2 ∧ (3 : ZMod 4) - 2 = 1 := by decide
  have e : ∀ p : (Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2,
      Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr (Sum.inl ((0 : Fin 1), (1 : ZMod 4))))
        (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr (Sum.inl (0, 0)))
          (Sum.inl p : ((Fin n × ZMod 4) ⊕ Fin 2 ⊕ Fin 2) ⊕ ((Fin 1 × ZMod 4) ⊕ Fin 2 ⊕ Fin 2))) =
      sumIncl n 1 (joinLastCrossing (Equiv.swap (Sum.inl (Sum.inr endSE)) (Sum.inr 1)
        (Equiv.swap (Sum.inl (Sum.inr endNE)) (Sum.inr 0) (Sum.inl p)))) := by
    intro p
    by_cases h : p = Sum.inr endNE
    · subst h
      simp [Equiv.swap_apply_def, b, z₁]
    · by_cases h' : p = Sum.inr endSE
      · subst h'
        simp [Equiv.swap_apply_def, b]
      · simp [Equiv.swap_apply_def, h, h', d]
  rcases u with p | i
  · by_cases h : p = Sum.inr endNE
    · subst h
      simp [c₃, Equiv.swap_apply_def, b, h₃', z₄, z₅]
    · by_cases h' : p = Sum.inr endSE
      · subst h'
        simp [c₁, Equiv.swap_apply_def, b, h₂', w.1, z₁.symm, z₂, z₃]
      · have h₁ := e (σ p)
        rw [d p h' h]
        simpa [Equiv.swap_apply_def, h, h'] using h₁
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    · have h₁ := e (σ (Sum.inr endNE))
      rw [b]
      simpa [Equiv.swap_apply_def, z₁] using h₁
    · have h₁ := e (σ (Sum.inr endSE))
      rw [b]
      simpa [Equiv.swap_apply_def] using h₁
    · rw [b]
      simp [Equiv.swap_apply_def, h₂, w.2, z₁.symm, z₂, z₃, c₁]
    · rw [b]
      simp [Equiv.swap_apply_def, h₃, z₄, z₅, c₃]

/-- Plane tangle diagrams with the same arcs, over strands and closed curves are equal. -/
theorem plane_mk_eq {a b n : ℕ}
    {e e' : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)}
    {h₂ : ∀ d, e (e d) = d} {h₂' : ∀ d, e' (e' d) = d} {h₁ : ∀ d, e d ≠ d} {h₁' : ∀ d, e' d ≠ d}
    {o o' : Fin n → Bool} {l l' : ℕ} {p : TangleB.PD.IsPlanar e} {p' : TangleB.PD.IsPlanar e'}
    (he : e = e') (ho : o = o') (hl : l = l') :
    (⟨n, e, h₂, h₁, o, l, p⟩ : TangleB.PD a b) = ⟨n, e', h₂', h₁', o', l', p'⟩ := by
  subst he ho hl
  rfl

/-- To add a crossing on the right of a tangle diagram is to add the tangle with one crossing. -/
theorem hTwist_eq_tangleSum (pos : Bool) (T : TangleB.PD 2 2) :
    hTwist pos T = tangleSum T (hTwist pos Diagram.zeroTangle) := by
  refine plane_mk_eq (funext fun x => ?_) (funext fun c => ?_) ?_
  · obtain ⟨u, rfl⟩ := lastCrossingEquiv.surjective x
    refine (hTwist_edge pos T u).trans (pull_eq (sumProj_sumIncl _ _) ?_).symm
    refine (detach_sum_one T.edge T.edge_edge _ _ _ (hTwist pos Diagram.zeroTangle).edge_edge
      rfl rfl _).trans ?_
    exact swap_sumIncl_joinLastCrossing T.numCrossings T.edge _ rfl rfl rfl rfl u
  · by_cases hc : c.val < T.numCrossings
    · refine (dif_pos hc).trans ?_
      rw [dif_pos hc]
    · refine (dif_neg hc).trans ?_
      rw [dif_neg hc]
      rfl
  · have h : ¬ (T.edge (Sum.inr endNE) = Sum.inr endSE ∧
        (hTwist pos Diagram.zeroTangle).edge (Sum.inr endNW) = Sum.inr endSW) :=
      fun h => Sum.inl_ne_inr h.2
    rw [if_neg h]
    rfl

/-- The integer tangle `n` is a row of `n` positive crossings. -/
theorem rationalTangle_natCast (n : ℕ) :
    Diagram.rationalTangle [(n : ℤ)] = (hTwist true)^[n] Diagram.zeroTangle := by
  rcases n with - | n
  · rfl
  · have h : decide ((0 : ℤ) < ((n + 1 : ℕ) : ℤ)) = true := decide_eq_true (by omega)
    have h' : (((n + 1 : ℕ) : ℤ)).natAbs = n + 1 := Int.natAbs_natCast _
    change (hTwist (decide ((0 : ℤ) < ((n + 1 : ℕ) : ℤ))))^[(((n + 1 : ℕ) : ℤ)).natAbs] _ = _
    rw [h, h']
    rfl

/-- The integer tangle `-n` is a row of `n` negative crossings. -/
theorem rationalTangle_neg_natCast (n : ℕ) :
    Diagram.rationalTangle [(-n : ℤ)] = (hTwist false)^[n] Diagram.zeroTangle := by
  have h : decide ((0 : ℤ) < (-n : ℤ)) = false := decide_eq_false (by omega)
  have h' : ((-n : ℤ)).natAbs = n := by simp
  change (hTwist (decide ((0 : ℤ) < (-n : ℤ))))^[((-n : ℤ)).natAbs] _ = _
  rw [h, h']
  rfl

/-- The integer tangle `n + 1` is the sum of the integer tangles `n` and `1`. -/
theorem integerTangle_succ (n : ℕ) :
    integerTangle (n + 1 : ℕ) = (integerTangle n).sum (integerTangle 1) := by
  have h : Diagram.rationalTangle [((n + 1 : ℕ) : ℤ)] =
      tangleSum (Diagram.rationalTangle [(n : ℤ)]) (Diagram.rationalTangle [1]) := by
    rw [rationalTangle_natCast, Function.iterate_succ_apply', ← rationalTangle_natCast]
    exact hTwist_eq_tangleSum true _
  exact (congrArg ofPlane h).trans (ofPlane_tangleSum _ _)

/-- The integer tangle `-(n + 1)` is the sum of the integer tangles `-n` and `-1`. -/
theorem integerTangle_neg_succ (n : ℕ) :
    integerTangle (-(n + 1 : ℕ)) = (integerTangle (-n)).sum (integerTangle (-1)) := by
  have h : Diagram.rationalTangle [(-(n + 1 : ℕ) : ℤ)] =
      tangleSum (Diagram.rationalTangle [(-n : ℤ)]) (Diagram.rationalTangle [-1]) := by
    rw [rationalTangle_neg_natCast, Function.iterate_succ_apply', ← rationalTangle_neg_natCast]
    exact hTwist_eq_tangleSum false _
  exact (congrArg ofPlane h).trans (ofPlane_tangleSum _ _)

end Crossing

end Published3.Links
