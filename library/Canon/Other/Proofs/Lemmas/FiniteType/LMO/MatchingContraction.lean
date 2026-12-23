import Canon.Other.Proofs.Lemmas.FiniteType.LMO.ForestTwoPoints
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Family
import Canon.Other.Proofs.Lemmas.FiniteType.Trivalent.Matching
import Canon.Other.Proofs.FiniteType.Jacobi.DisjointUnion

/-!
# The contraction of the standard graph of a matching

The standard graph of a matching `p` of slots at `v` vertices has two circles at each slot, a ring
and a meridian: the slot is joined to the first point of its ring, the first points of the
meridians are joined as `p` joins the slots, and every other point of a ring is joined to its
namesake on the meridian. Replacing each circle by all pairings of its points leaves the trivalent
graph of `p` every time, with circles that are counted slot by slot.

## Main results

* `Canon.FiniteType.LMO.pairCls_familyCls_forest_eq_smul_matchingDiagram`: with forests
  `T^n_{2n}` on the circles the value is `slotFactor ^ (3 v)` times the graph of the matching.
* `Canon.FiniteType.LMO.slotFactor_mul`, `Canon.FiniteType.LMO.isUnit_slotFactor`: the factor times
  `-2n` is the number of pairings times the value of `T^n_{2n}` on a pairing, so it is a unit.
-/

noncomputable section

namespace Canon.FiniteType

open LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype

namespace LMO

variable {R : Type} [CommRing R]

section Chords

variable {V L : Type} [Fintype V] [Fintype L]

/-- Pairing with a graph of edges joins the legs as the edges do. -/
theorem pairCls_cls_chordGraph (c : R) (G : LeggedGraph V L) (τ : LegPairing L) :
    pairCls c (cls R G) (cls R (chordGraph τ)) =
      joinValue c (G.mapLegs (Equiv.sumEmpty L Empty).symm) τ.1 τ.2.1 τ.2.2 := by
  classical
  rw [pairCls_cls, joinValue, joinValue]
  set K := G.mapLegs (Equiv.sumEmpty L Empty).symm
  set H := pairGraph G (chordGraph τ)
  set F : LeggedPort (V ⊕ Empty) ((L ⊕ L) ⊕ Empty) → LeggedPort V (L ⊕ Empty) :=
    Sum.elim (fun x => x.1.elim (fun w => .inl (w, x.2)) Empty.elim)
      (Sum.elim (fun l => .inr (.inl (l.elim id id))) Empty.elim)
  set back : LeggedPort V (L ⊕ Empty) → LeggedPort (V ⊕ Empty) ((L ⊕ L) ⊕ Empty) :=
    Sum.elim (fun x => .inl (.inl x.1, x.2)) fun l => .inr (l.map Sum.inl id)
  set σ : Equiv.Perm (L ⊕ L) := Equiv.sumComm L L
  set d : LeggedPort V L ≃ LeggedPort V (L ⊕ Empty) :=
    (Equiv.refl _).sumCongr (Equiv.sumEmpty L Empty).symm
  have hFl : ∀ q, F (pairPorts (.inl q)) = d q := by rintro (x | l) <;> rfl
  have hback : ∀ q, back (d q) = pairPorts (.inl q) := by rintro (x | l) <;> rfl
  have hcopy : ∀ l : L, Quot.mk (ArcStep H.mate (legGluing σ))
      (pairPorts (.inr (.inr l))) = Quot.mk _ (pairPorts (.inl (.inr l))) := fun l =>
    (mk_glue (g := legGluing σ) (pairPorts (V := V) (W := Empty) (.inl (.inr l)))).symm ▸ rfl
  have hchord : ∀ l : L, (chordGraph τ).mate (.inr l) = .inr (τ.1 l) := fun l => rfl
  have hF : ∀ x y, ArcStep H.mate (legGluing σ) x y →
      Quot.mk (ArcStep K.mate (legGluing τ.1)) (F x) = Quot.mk _ (F y) := by
    rintro x y (rfl | rfl)
    · obtain ⟨q | (⟨w, -⟩ | l), rfl⟩ := pairPorts.surjective x
      · rw [pairGraph_mate, Sum.map_inl, hFl, hFl, ← mk_arc (ι := K.mate) (d q)]
        exact congrArg _ (map_mate d G q)
      · exact w.elim
      · rw [pairGraph_mate, Sum.map_inr, hchord]
        exact (mk_glue (g := legGluing τ.1) (.inr (.inl l))).symm
    · rcases x with x | (l | l) | l <;> rfl
  have hB : ∀ x y, ArcStep K.mate (legGluing τ.1) x y →
      Quot.mk (ArcStep H.mate (legGluing σ)) (back x) = Quot.mk _ (back y) := by
    rintro x y (rfl | rfl)
    · obtain ⟨q, rfl⟩ := d.surjective x
      rw [show K.mate (d q) = d (G.mate q) from map_mate d G q, hback, hback,
        ← mk_arc (ι := H.mate) (pairPorts (.inl q)), pairGraph_mate, Sum.map_inl]
    · rcases x with x | l | l
      · rfl
      · show Quot.mk _ (pairPorts (.inl (.inr l))) = Quot.mk _ (pairPorts (.inl (.inr (τ.1 l))))
        rw [← hcopy, ← mk_arc (ι := H.mate) (pairPorts (.inr (.inr l))), pairGraph_mate,
          Sum.map_inr, hchord, hcopy]
      · exact l.elim
  have hcirc : numJoinCircles H σ = numJoinCircles K τ.1 := by
    refine numCircles_eq_of_maps F back hF hB ?_ ?_ ?_ ?_
    · intro x
      obtain ⟨q | (⟨w, -⟩ | l), rfl⟩ := pairPorts.surjective x
      · rw [hFl, hback]
      · exact w.elim
      · exact (hcopy l).symm
    · intro y
      obtain ⟨q, rfl⟩ := d.surjective y
      rw [hback, hFl]
    · rintro (⟨x | x, i⟩ | (l | l) | l) hx
      · rfl
      · exact x.elim
      · simp [legGluing, σ] at hx
      · simp [legGluing, σ] at hx
      · exact l.elim
    · rintro (x | l | l) hy
      · rfl
      · exact absurd (Sum.inl.inj (Sum.inr.inj hy)) (τ.2.2 l)
      · exact l.elim
  have hgraph : joinLegs H σ sumComm_involutive sumComm_ne =
      (joinLegs K τ.1 τ.2.1 τ.2.2).mapVertices (Equiv.sumEmpty V Empty).symm := by
    refine eq_of_mate fun p => ?_
    set e := ((Equiv.sumEmpty V Empty).symm.prodCongr (Equiv.refl (Fin 3))).sumCongr
      (Equiv.refl Empty)
    obtain ⟨q, rfl⟩ := e.surjective p
    rw [mapVertices, rewire, map_mate]
    refine joinLegs_mate_eq _ _ _ _ ?_
      (e.injective.ne ((joinLegs K τ.1 τ.2.1 τ.2.2).mate_ne q))
    have hfree : ∀ r, freePort (e r) = back (freePort r) := by
      rintro (x | l) <;> rfl
    rw [hfree, hfree]
    exact congrArg (Quot.lift (fun x => Quot.mk _ (back x)) hB)
      (mk_joinLegs_mate K τ.1 τ.2.1 τ.2.2 q)
  rw [hcirc, hgraph]
  exact congrArg _ (cls_mapVertices _ _)

/-- Pairings of the points of several circles, side by side. -/
def sigmaPairing {ι : Type} {A : ι → Type} (σ : ∀ i, LegPairing (A i)) : LegPairing (Σ i, A i) :=
  ⟨Equiv.sigmaCongrRight fun i => (σ i).1, fun x => Sigma.ext rfl (heq_of_eq ((σ x.1).2.1 x.2)),
    fun x h => (σ x.1).2.2 x.2 (eq_of_heq (Sigma.ext_iff.1 h).2)⟩

/-- Disjoint graphs of edges are the graph of edges of the pairings side by side. -/
theorem familyCls_chordGraph : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)]
    (σ : ∀ i, LegPairing (A i)),
    familyCls R A (fun i => cls R (chordGraph (σ i))) = cls R (chordGraph (sigmaPairing σ))
  | 0, A, _, σ => by
    rw [familyCls, mapLegsCls_cls]
    refine congrArg _ (eq_of_mate ?_)
    rintro (q | x)
    · exact q.1.elim
    · exact x.1.elim0
  | k + 1, A, _, σ => by
    rw [familyCls_succ, familyCls_chordGraph (fun i => A i.succ) fun i => σ i.succ, unionCls_cls,
      mapLegsCls_cls, ← cls_mapVertices _ (Equiv.sumEmpty Empty Empty)]
    refine congrArg _ (eq_of_mate ?_)
    rintro (q | x)
    · exact q.1.elim
    · obtain ⟨x, rfl⟩ := (sigmaFinSucc A).surjective x
      rw [mapVertices, rewire, map_mate_apply, mapLegs, map_mate_apply]
      simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_symm,
        Equiv.coe_refl, id_eq, Equiv.symm_apply_apply]
      rcases x with a | x
      · rw [show (Sum.inr (Sum.inl a) : LeggedPort (Empty ⊕ Empty) (A 0 ⊕ Σ i : Fin k, A i.succ)) =
          unionPorts (.inl (.inr a)) from rfl, union_mate_inl]
        rfl
      · rw [show (Sum.inr (Sum.inr x) : LeggedPort (Empty ⊕ Empty) (A 0 ⊕ Σ i : Fin k, A i.succ)) =
          unionPorts (.inr (.inr x)) from rfl, union_mate_inr]
        rfl

/-- The disjoint union of sums is the sum of the disjoint unions of their terms. -/
theorem familyCls_sum : ∀ {k : ℕ} (A : Fin k → Type) [∀ i, Fintype (A i)] {P : Fin k → Type}
    [∀ i, Fintype (P i)] (f : ∀ i, P i → LeggedSpace R (A i)),
    familyCls R A (fun i => ∑ a, f i a) = ∑ σ : ∀ i, P i, familyCls R A fun i => f i (σ i)
  | 0, A, _, P, _, f => by
    rw [Fintype.sum_unique]
    rfl
  | k + 1, A, _, P, _, f => by
    rw [familyCls_succ, familyCls_sum (fun i => A i.succ) fun i => f i.succ]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm, ← (Fin.consEquiv P).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun σ _ => ?_
    rw [familyCls_succ]
    rfl

end Chords

section Slot

variable {J : Type}

/-- The edges at one slot: the pairing of the ring, marked `false`, and that of the meridian. -/
def slotArcs (a b : LegPairing J) : Equiv.Perm (Bool × J) :=
  Equiv.prodCongrRight fun β => cond β b.1 a.1

/-- The edges at a slot, on a point. -/
theorem slotArcs_apply (a b : LegPairing J) (β : Bool) (j : J) :
    slotArcs a b (β, j) = (β, (cond β b.1 a.1) j) := rfl

/-- The edges at a slot form an involution. -/
theorem slotArcs_involutive (a b : LegPairing J) : Function.Involutive (slotArcs a b) := by
  rintro ⟨β | β, j⟩ <;> simp [slotArcs_apply, a.2.1 j, b.2.1 j]

/-- No point is its own edge. -/
theorem slotArcs_ne (a b : LegPairing J) : ∀ x, slotArcs a b x ≠ x := by
  rintro ⟨β | β, j⟩ <;> simp [slotArcs_apply, a.2.2 j, b.2.2 j]

variable [DecidableEq J] (z : J)

/-- The gluing at a slot: a point of the ring other than the first goes to its namesake on the
meridian. -/
def slotGluing : Equiv.Perm (Bool × J) :=
  Function.Involutive.toPerm (fun x => if x.2 = z then x else (!x.1, x.2)) fun x => by
    by_cases h : x.2 = z <;> simp [h]

/-- The gluing at a slot, on a point. -/
theorem slotGluing_apply (x : Bool × J) :
    slotGluing z x = if x.2 = z then x else (!x.1, x.2) := rfl

/-- The gluing at a slot is an involution. -/
theorem slotGluing_involutive : Function.Involutive (slotGluing z) := fun x => by
  by_cases h : x.2 = z <;> simp [slotGluing_apply, h]

/-- The first points are left unglued. -/
theorem slotGluing_eq_self_iff {x : Bool × J} : slotGluing z x = x ↔ x.2 = z := by
  by_cases h : x.2 = z <;> simp [slotGluing_apply, h, Prod.ext_iff]

/-- The circles closed at one slot. -/
def slotCircles (a b : LegPairing J) : ℕ := numCircles (slotArcs a b) (slotGluing z)

variable [Fintype J] (a b : LegPairing J)

/-- The first point of the ring is on the path of the first point of the meridian. -/
theorem mk_slot_first :
    Quot.mk (ArcStep (slotArcs a b) (slotGluing z)) ((false, z) : Bool × J) =
      Quot.mk _ (true, z) := by
  set x : {x // slotGluing z x = x} := ⟨(false, z), (slotGluing_eq_self_iff z).2 rfl⟩
  set y := glueArcs (slotArcs_involutive a b) (slotGluing_involutive z) x
  have hy : y.1.2 = z := (slotGluing_eq_self_iff z).1 y.2
  have hne : y ≠ x :=
    glueArcs_apply_ne (slotArcs_involutive a b) (slotGluing_involutive z) (slotArcs_ne a b) x
  have h : y.1 = (true, z) := by
    rcases hb : y.1.1 with _ | _
    · exact absurd (Subtype.ext (Prod.ext hb hy)) hne
    · exact Prod.ext hb hy
  exact h ▸ (mk_glueArcs (slotArcs_involutive a b) (slotGluing_involutive z) x).symm

/-- Gluing the two first points as well closes one more circle, and then the circles are those of
the two pairings joined to each other. -/
theorem numJoinCircles_chordGraph :
    numJoinCircles ((chordGraph a).mapLegs (Equiv.sumEmpty J Empty).symm) b.1 =
      slotCircles z a b + 1 := by
  classical
  set g : Equiv.Perm (Bool × J) :=
    Function.Involutive.toPerm (fun x => (!x.1, x.2)) fun x => by simp
  set g₂ : Equiv.Perm (Bool × J) :=
    Function.Involutive.toPerm (fun x => if x.2 = z then (!x.1, x.2) else x) fun x => by
      by_cases h : x.2 = z <;> simp [h, Prod.ext_iff]
  have hgx : ∀ x, g x = (!x.1, x.2) := fun x => rfl
  have hg₂x : ∀ x, g₂ x = if x.2 = z then (!x.1, x.2) else x := fun x => rfl
  have hg : Function.Involutive g := fun x => by simp [hgx]
  have hg₂ : Function.Involutive g₂ := fun x => by
    by_cases h : x.2 = z <;> simp [hg₂x, h, Prod.ext_iff]
  have hsplit : ∀ x, g x = slotGluing z x ∧ g₂ x = x ∨ g x = g₂ x ∧ slotGluing z x = x := fun x => by
    by_cases h : x.2 = z <;>
      simp [hgx, hg₂x, slotGluing_apply, h, Prod.ext_iff]
  have hone : numCircles (glueArcs (slotArcs_involutive a b) (slotGluing_involutive z))
      (restGluing hg₂ fun _ h => fixed_step_apply hg₂ hsplit h) = 1 := by
    set r := restGluing hg₂ fun _ h => fixed_step_apply (g := g) hg₂ hsplit h
    set x₀ : {x // slotGluing z x = x} := ⟨(false, z), (slotGluing_eq_self_iff z).2 rfl⟩
    have hr : ∀ x, r x ≠ x := fun x h => by
      have h2 := congrArg Subtype.val h
      simp [r, hg₂x, (slotGluing_eq_self_iff z).1 x.2, Prod.ext_iff] at h2
    have hall : ∀ x, Quot.mk (ArcStep (glueArcs (slotArcs_involutive a b)
        (slotGluing_involutive z)) r) x = Quot.mk _ x₀ := fun x => by
      rcases hb : x.1.1 with _ | _
      · rw [show x = x₀ from Subtype.ext (Prod.ext hb ((slotGluing_eq_self_iff z).1 x.2))]
      · rw [show x = r x₀ from Subtype.ext (Prod.ext (by simpa [r, hg₂x, x₀] using hb)
          (by simpa [r, hg₂x, x₀] using
            (slotGluing_eq_self_iff z).1 x.2)), mk_glue]
    have : Subsingleton (ClosedComponent (glueArcs (slotArcs_involutive a b)
        (slotGluing_involutive z)) r) := ⟨fun c d => Subtype.ext (by
      obtain ⟨⟨x⟩, -⟩ := c
      obtain ⟨⟨y⟩, -⟩ := d
      exact (hall x).trans (hall y).symm)⟩
    have : Nonempty (ClosedComponent (glueArcs (slotArcs_involutive a b)
        (slotGluing_involutive z)) r) := ⟨⟨Quot.mk _ x₀, fun x _ => hr x⟩⟩
    exact Nat.card_unique
  have hcomp := numCircles_compose (slotArcs_involutive a b) hg (slotGluing_involutive z) hg₂
    hsplit
  rw [hone] at hcomp
  refine Eq.trans ?_ hcomp
  set K := (chordGraph a).mapLegs (Equiv.sumEmpty J Empty).symm
  have hK : ∀ j : J, K.mate (.inr (.inl j)) = .inr (.inl (a.1 j)) := fun j => rfl
  have hgl : ∀ x : Bool × J, Quot.mk (ArcStep (slotArcs a b) g) (!x.1, x.2) = Quot.mk _ x :=
    fun x => mk_glue x
  have harc : ∀ x : Bool × J,
      Quot.mk (ArcStep (slotArcs a b) g) (slotArcs a b x) = Quot.mk _ x := fun x => mk_arc x
  refine numCircles_eq_of_maps
    (fun x => match x with
      | .inl q => q.1.elim
      | .inr (.inl j) => (false, j)
      | .inr (.inr l) => l.elim)
    (fun x => .inr (.inl x.2)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (⟨w, -⟩ | j | l) y (rfl | rfl)
    all_goals try exact w.elim
    all_goals try exact l.elim
    · rw [hK]
      exact (harc (false, j)).symm
    · show Quot.mk _ ((false, j) : Bool × J) = Quot.mk _ ((false, b.1 j) : Bool × J)
      rw [← hgl (false, j), ← harc (!false, j), ← hgl (false, b.1 j)]
      rfl
  · rintro ⟨β, j⟩ y (rfl | rfl)
    · rcases β with _ | _
      · exact (mk_arc (ι := K.mate) (g := legGluing b.1) (.inr (.inl j))).symm.trans (by rw [hK]; rfl)
      · exact (mk_glue (ι := K.mate) (g := legGluing b.1) (.inr (.inl j))).symm
    · rfl
  · rintro (⟨w, -⟩ | j | l)
    · exact w.elim
    · rfl
    · exact l.elim
  · rintro ⟨β, j⟩
    rcases β with _ | _
    · rfl
    · exact hgl (true, j)
  · rintro (⟨w, -⟩ | j | l) h
    · exact w.elim
    · exact absurd (Sum.inl.inj (Sum.inr.inj h)) (b.2.2 j)
    · exact l.elim
  · rintro x h
    simp [hgx, Prod.ext_iff] at h

end Slot

/-- What the ring and the meridian of one slot contribute: the sum over the pairings of both of
`c` to the number of circles closed at the slot. -/
def slotFactor {J : Type} [Fintype J] [DecidableEq J] (c : R) (z : J) : R :=
  ∑ q : LegPairing J × LegPairing J, c ^ slotCircles z q.1 q.2

variable [Algebra ℚ R] {n : ℕ}

/-- The factor times the value of a circle is the number of pairings times `∏_{i<n} (c + 2i)`. -/
theorem slotFactor_mul (c : R) (z : Fin (2 * n)) :
    slotFactor c z * c = (Fintype.card (LegPairing (Fin (2 * n))) : R) *
      ∏ i ∈ Finset.range n, (c + 2 * i) := by
  classical
  set w : LeggedSpace R Empty →ₗ[R] R := liftSpace R (L := Empty) (fun k _ => if k = 0 then 1 else 0)
    (fun {k l} _ σ => by rw [show k = l by simpa using Fintype.card_congr σ])
    (fun {k} _ v _ => by rw [if_neg fun h : k = 0 => (h ▸ v).elim0, smul_zero])
    (fun {k} _ v _ _ _ => by
      have : k ≠ 0 := fun h => (h ▸ v).elim0
      simp [this])
  have hw : ∀ (W : Type) [Fintype W] [IsEmpty W] (G : LeggedGraph W Empty), w (cls R G) = 1 :=
    fun W _ _ G => (liftSpace_cls _ _ _ _ G (Fintype.equivFin W)).trans (if_pos Fintype.card_eq_zero)
  have ha : ∀ a : LegPairing (Fin (2 * n)),
      ∑ b : LegPairing (Fin (2 * n)), c ^ slotCircles z a b * c =
        ∏ i ∈ Finset.range n, (c + 2 * i) := fun a => by
    have h := congrArg w (pairCls_cls_forest_two_mul c n (chordGraph a))
    rw [forest_two_mul, map_sum, map_sum, map_smul, hw, smul_eq_mul, mul_one] at h
    rw [← h]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pairCls_cls_chordGraph, joinValue, map_smul, numJoinCircles_chordGraph z a b, hw,
      smul_eq_mul, mul_one, pow_succ]
  rw [slotFactor, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.sum_congr rfl fun a _ => (Finset.sum_mul _ _ _).trans (ha a), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

/-- With a circle worth `-2n` the factor is a unit. -/
theorem isUnit_slotFactor (z : Fin (2 * n)) : IsUnit (slotFactor (-(2 * n : R)) z) := by
  have hn : n ≠ 0 := fun h => by subst h; exact z.elim0
  have : Nonempty (LegPairing (Fin (2 * n))) :=
    ⟨LegPairing.congr (finSumFinEquiv.trans (finCongr (two_mul n).symm))
      ⟨Equiv.sumComm (Fin n) (Fin n), sumComm_involutive, sumComm_ne⟩⟩
  refine isUnit_of_mul_isUnit_left (y := -(2 * n : R)) ?_
  rw [slotFactor_mul, prod_neg_two_mul_add]
  have hq : IsUnit (algebraMap ℚ R ((Fintype.card (LegPairing (Fin (2 * n))) : ℚ) *
      ((-2) ^ n * (n.factorial : ℚ)))) :=
    (IsUnit.mk0 _ (mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 n.factorial_ne_zero)))).map _
  simpa [map_mul, map_pow, map_neg, map_ofNat] using hq

section Matching

variable {v k : ℕ}

omit [Algebra ℚ R] in
/-- Every choice of pairings on the circles leaves the graph of the matching, and the circles it
closes are those closed at the slots. -/
theorem joinValue_slots {J : Type} [Fintype J] [DecidableEq J] (c : R) (z : J)
    (p : Equiv.Perm (Fin v × Fin 3)) (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a)
    (e : Fin k ≃ (Fin v × Fin 3) × Bool) (G : LeggedGraph (Fin v) (Σ _ : Fin k, J))
    (hring : ∀ s, G.mate (.inl s) = .inr ⟨e.symm (s, false), z⟩)
    (hrung : ∀ s j, j ≠ z → G.mate (.inr ⟨e.symm (s, false), j⟩) = .inr ⟨e.symm (s, true), j⟩)
    (hmer : ∀ s, G.mate (.inr ⟨e.symm (s, true), z⟩) = .inr ⟨e.symm (p s, true), z⟩)
    (σ : Fin k → LegPairing J) :
    TrivalentSpace.ofLegged
      (joinValue c (G.mapLegs (Equiv.sumEmpty _ Empty).symm) (sigmaPairing σ).1
        (sigmaPairing σ).2.1 (sigmaPairing σ).2.2) =
      c ^ (∑ s, slotCircles z (σ (e.symm (s, false))) (σ (e.symm (s, true)))) •
        (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) := by
  classical
  set τ := sigmaPairing σ
  set K := G.mapLegs (Equiv.sumEmpty (Σ _ : Fin k, J) Empty).symm
  set d : LeggedPort (Fin v) (Σ _ : Fin k, J) ≃ LeggedPort (Fin v) ((Σ _ : Fin k, J) ⊕ Empty) :=
    (Equiv.refl _).sumCongr (Equiv.sumEmpty (Σ _ : Fin k, J) Empty).symm
  have hK : ∀ x, K.mate (d x) = d (G.mate x) := map_mate d G
  let leg : Fin v × Fin 3 → Bool × J → LeggedPort (Fin v) ((Σ _ : Fin k, J) ⊕ Empty) :=
    fun s x => d (.inr ⟨e.symm (s, x.1), x.2⟩)
  have hleg : ∀ q, ∃ s x, leg s x = .inr (.inl q) := fun q =>
    ⟨(e q.1).1, ((e q.1).2, q.2), by simp [leg, d]⟩
  let arcs : Fin v × Fin 3 → Equiv.Perm (Bool × J) := fun s =>
    slotArcs (σ (e.symm (s, false))) (σ (e.symm (s, true)))
  have hτ : ∀ s x, legGluing τ.1 (leg s x) = leg s (arcs s x) := by
    rintro s ⟨β | β, j⟩ <;> simp [leg, d, legGluing, τ, sigmaPairing, arcs, slotArcs_apply]
  have hmate : ∀ s β j, j ≠ z → K.mate (leg s (β, j)) = leg s (!β, j) := by
    intro s β j hj
    refine (hK _).trans (congrArg d ?_)
    rcases β with _ | _
    · exact hrung s j hj
    · exact (congrArg G.mate (hrung s j hj)).symm.trans (G.mate_mate _)
  have hmate₀ : ∀ s, K.mate (leg s (false, z)) = .inl s ∧ K.mate (.inl s) = leg s (false, z) ∧
      K.mate (leg s (true, z)) = leg (p s) (true, z) := fun s =>
    ⟨(hK (.inr _)).trans (congrArg d ((congrArg G.mate (hring s)).symm.trans (G.mate_mate _))),
      (hK (.inl s)).trans (congrArg d (hring s)), (hK (.inr _)).trans (congrArg d (hmer s))⟩
  have hlegRel : ∀ s x y, ArcStep (arcs s) (slotGluing z) x y →
      Quot.mk (ArcStep K.mate (legGluing τ.1)) (leg s x) = Quot.mk _ (leg s y) := by
    rintro s x y (rfl | rfl)
    · rw [← hτ, mk_glue]
    · by_cases h : x.2 = z
      · rw [(slotGluing_eq_self_iff z).2 h]
      · rw [slotGluing_apply, if_neg h, ← hmate s x.1 x.2 h, mk_arc]
  let up : ∀ s, ArcComponent (arcs s) (slotGluing z) → ArcComponent K.mate (legGluing τ.1) :=
    fun s => Quot.lift (fun x => Quot.mk _ (leg s x)) (hlegRel s)
  -- the path through a slot
  have hfirst : ∀ s, Quot.mk (ArcStep K.mate (legGluing τ.1)) (Sum.inl s) =
      Quot.mk _ (leg s (true, z)) := fun s => by
    rw [← mk_arc (ι := K.mate) (Sum.inl s), (hmate₀ s).2.1]
    exact congrArg (up s) (mk_slot_first z _ _)
  have hpath : ∀ s, Quot.mk (ArcStep K.mate (legGluing τ.1)) (Sum.inl (p s)) =
      Quot.mk _ (Sum.inl s) := fun s => by
    rw [hfirst, hfirst, ← (hmate₀ s).2.2, mk_arc]
  let M : LeggedGraph (Fin v) Empty :=
    ofDiagram (matchingDiagram p hp hne) ⟨fun i => i.elim0, fun x => x.elim⟩
  have hM : ∀ s, M.mate (.inl s) = .inl (p s) := fun s =>
    ofDiagram_mate (matchingDiagram p hp hne) _ (.inl s)
  have hgraph : joinLegs K τ.1 τ.2.1 τ.2.2 = M := by
    refine eq_of_mate fun q => ?_
    rcases q with s | l
    · rw [hM]
      exact joinLegs_mate_eq _ _ _ _ (hpath s) fun h => hne s (Sum.inl_injective h)
    · exact l.elim
  -- the circles
  have hcirc : numJoinCircles K τ.1 =
      ∑ s, slotCircles z (σ (e.symm (s, false))) (σ (e.symm (s, true))) := by
    let Closed : ∀ s, ArcComponent (arcs s) (slotGluing z) → Prop := fun s c =>
      ∀ x, Quot.mk _ x = c → slotGluing z x ≠ x
    let val : ∀ s, ArcComponent (arcs s) (slotGluing z) →
        Option (Σ s, ClosedComponent (arcs s) (slotGluing z)) := fun s c =>
      if h : Closed s c then some ⟨s, c, h⟩ else none
    have hval₀ : ∀ s β, val s (Quot.mk _ (β, z)) = none := fun s β =>
      dif_neg fun h => h (β, z) rfl ((slotGluing_eq_self_iff z).2 rfl)
    let f : LeggedPort (Fin v) ((Σ _ : Fin k, J) ⊕ Empty) →
        Option (Σ s, ClosedComponent (arcs s) (slotGluing z)) :=
      Sum.elim (fun _ => none)
        (Sum.elim (fun q => val (e q.1).1 (Quot.mk _ ((e q.1).2, q.2))) Empty.elim)
    have hf : ∀ s x, f (leg s x) = val s (Quot.mk _ x) := by
      intro s x
      simp only [f, leg, d, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumEmpty_symm_apply,
        Sum.elim_inr, Sum.elim_inl]
      rw [Equiv.apply_symm_apply]
    have hfRel : ∀ q r, ArcStep K.mate (legGluing τ.1) q r → f q = f r := by
      intro q r hqr
      rcases q with s | q | l
      · rcases hqr with rfl | rfl
        · rw [(hmate₀ s).2.1, hf, hval₀]; rfl
        · rfl
      · obtain ⟨s, ⟨β, j⟩, h⟩ := hleg q
        rw [← h] at hqr ⊢
        rcases hqr with rfl | rfl
        · by_cases hj : j = z
          · subst hj
            rw [hf, hval₀]
            cases β
            · rw [(hmate₀ s).1]; rfl
            · rw [(hmate₀ s).2.2, hf, hval₀]
          · rw [hmate s β j hj, hf, hf]
            refine congrArg (val s) (Eq.trans ?_ (mk_glue (g := slotGluing z) (β, j))).symm
            simp [slotGluing_apply, hj]
        · rw [hτ, hf, hf, mk_arc]
      · exact l.elim
    let F : ArcComponent K.mate (legGluing τ.1) →
        Option (Σ s, ClosedComponent (arcs s) (slotGluing z)) := Quot.lift f hfRel
    have hFup : ∀ s c, F (up s c) = val s c := fun s c => Quot.inductionOn c (hf s)
    let φ : (Σ s, ClosedComponent (arcs s) (slotGluing z)) →
        ClosedComponent K.mate (legGluing τ.1) := fun u => ⟨up u.1 u.2.1, by
      rintro (s | q | l) hq hfix
      · have := (congrArg F hq).trans ((hFup u.1 u.2.1).trans (dif_pos u.2.2))
        exact absurd this (by simp [F, f])
      · exact τ.2.2 q (Sum.inl.inj (Sum.inr.inj hfix))
      · exact l.elim⟩
    have hbij : Function.Bijective φ := by
      refine ⟨fun u u' h => ?_, fun w => ?_⟩
      · have := congrArg (fun w => F w.1) h
        simp only [φ, hFup] at this
        rw [show val u.1 u.2.1 = some u from dif_pos u.2.2,
          show val u'.1 u'.2.1 = some u' from dif_pos u'.2.2] at this
        exact Option.some_injective _ this
      · obtain ⟨⟨q⟩, hw⟩ := w
        rcases q with s | q | l
        · exact absurd rfl (hw (.inl s) rfl)
        · obtain ⟨s, x, h⟩ := hleg q
          by_cases hc : Closed s (Quot.mk _ x)
          · exact ⟨⟨s, Quot.mk _ x, hc⟩,
              Subtype.ext (congrArg (Quot.mk (ArcStep K.mate (legGluing τ.1))) h)⟩
          · simp only [Closed, not_forall, not_not] at hc
            obtain ⟨⟨β, j⟩, hy, hfix⟩ := hc
            obtain rfl : j = z := (slotGluing_eq_self_iff z).1 hfix
            refine absurd rfl (hw (.inl s) ?_)
            have hy' := congrArg (up s) hy
            rw [hfirst, ← h]
            refine Eq.trans ?_ hy'
            cases β
            · exact (congrArg (up s) (mk_slot_first j _ _)).symm
            · rfl
        · exact l.elim
    rw [numJoinCircles, numCircles, ← Nat.card_eq_of_bijective φ hbij, Nat.card_sigma]
    rfl
  rw [joinValue, hcirc, hgraph, map_smul]
  refine congrArg _ ?_
  exact (congrArg TrivalentSpace.ofLegged
    (cls_ofDiagram (matchingDiagram p hp hne) _)).trans (weaken_mk _ _ _ _)

/-- Each circle of the standard graph of a matching replaced by `T^n_{2n}`, a circle without
vertices being worth `-2n`, gives a power of `slotFactor` times the graph of the matching. -/
theorem pairCls_familyCls_forest_eq_smul_matchingDiagram (z : Fin (2 * n))
    (p : Equiv.Perm (Fin v × Fin 3)) (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a)
    (e : Fin k ≃ (Fin v × Fin 3) × Bool) (G : LeggedGraph (Fin v) (Σ _ : Fin k, Fin (2 * n)))
    (hring : ∀ s, G.mate (.inl s) = .inr ⟨e.symm (s, false), z⟩)
    (hrung : ∀ s j, j ≠ z → G.mate (.inr ⟨e.symm (s, false), j⟩) = .inr ⟨e.symm (s, true), j⟩)
    (hmer : ∀ s, G.mate (.inr ⟨e.symm (s, true), z⟩) = .inr ⟨e.symm (p s, true), z⟩) :
    TrivalentSpace.ofLegged (pairCls (-(2 * n : R)) (cls R G)
        (familyCls R (fun _ : Fin k => Fin (2 * n)) fun _ => forest R n (2 * n))) =
      slotFactor (-(2 * n : R)) z ^ (3 * v) •
        (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) := by
  classical
  simp only [forest_two_mul]
  rw [familyCls_sum, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun σ _ => by
    rw [familyCls_chordGraph, pairCls_cls_chordGraph,
      joinValue_slots _ z p hp hne e G hring hrung hmer σ]]
  rw [← Finset.sum_smul]
  congr 1
  rw [slotFactor, show 3 * v = Fintype.card (Fin v × Fin 3) by simp [mul_comm],
    ← Finset.card_univ, ← Finset.prod_const, Fintype.prod_sum]
  refine Fintype.sum_equiv ((e.arrowCongr (Equiv.refl _)).trans
    ((Equiv.curry (Fin v × Fin 3) Bool _).trans
      (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd _))) _ _ fun x => ?_
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

end Matching

end LMO

end Canon.FiniteType
