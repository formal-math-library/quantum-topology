import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Attach
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Kirchhoff
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.MovePoint
import Mathlib.Algebra.BigOperators.Fin

/-!
# Moving a point of the skeleton round

The three ways of attaching a loose edge at one internal vertex cancel by IHX, and those at the
vertices of a circle cancel by STU, so moving the first vertex of a component to the last place
changes a class by the attachments at the legs only when all other components are circles.
-/

namespace Canon.FiniteType

open JacobiDiagram JacobiSpace

variable {R : Type*} [CommRing R] {X : Skeleton} {C : Type*}
  (D : JacobiDiagram X C) (c : X.Component) (hc : 0 < D.numPoints c)

section Vertices

variable (G : JacobiDiagram X C) (n w : Fin G.numVertices) (i : Fin 3)

/-- The six ends at two internal vertices, those at `w` numbered from `i`. -/
def twoVertices (x : Fin 2 × Fin 3) : G.Ends :=
  if x.1 = 0 then vertexEnd n x.2 else vertexEnd w (i + x.2)

theorem twoVertices_injective (hwn : n ≠ w) : Function.Injective (twoVertices G n w i) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  fin_cases a <;> fin_cases b <;> simp [twoVertices, hwn, hwn.symm] at h ⊢ <;> exact h

theorem eq_of_twoVertices {P Q : Equiv.Perm G.Ends}
    (h : ∀ x, P (twoVertices G n w i x) = Q (twoVertices G n w i x))
    (h' : ∀ a, (∀ x, a ≠ twoVertices G n w i x) → P a = Q a) : P = Q := by
  refine Equiv.ext fun a => ?_
  by_cases ha : ∃ x, a = twoVertices G n w i x
  · obtain ⟨x, rfl⟩ := ha; exact h x
  · exact h' a (not_exists.1 ha)

namespace JacobiSpace

variable {G n w i}

theorem cls_ihx_fst (hwn : n ≠ w) :
    cls R (G.rewire (G.ihxCycle n 1 w i * G.ihxCycle n 1 w i)) =
      cls R (G.rewire (Equiv.swap (vertexEnd n 2) (vertexEnd w i) *
        Equiv.swap (vertexEnd w i) (vertexEnd w (i + 1)))) := by
  let ι := twoVertices G n w i
  have hι : Function.Injective ι := twoVertices_injective G n w i hwn
  let S : Fin 2 × Fin 3 → Fin 2 × Fin 3 → Equiv.Perm G.Ends := fun x y => Equiv.swap (ι x) (ι y)
  have hS : ∀ x y z, S x y (ι z) = ι (Equiv.swap x y z) := fun x y z => hι.swap_apply x y z
  have hσ : G.ihxCycle n 1 w i = S (0, 2) (0, 0) * S (0, 0) (1, 1) := rfl
  have hg : (Equiv.swap (vertexEnd n 2) (vertexEnd w i) *
      Equiv.swap (vertexEnd w i) (vertexEnd w (i + 1)) : Equiv.Perm G.Ends) =
        S (0, 2) (1, 0) * S (1, 0) (1, 1) := by simp [S, ι, twoVertices]
  have key : ∀ z : Fin 2 × Fin 3,
      Equiv.swap (0, 2) (1, 0) (Equiv.swap (1, 0) (1, 1) z) =
      Equiv.swap (0, 0) (0, 2) (Equiv.swap (1, 0) (1, 1) (Equiv.swap (0, 2) (0, 0)
        (Equiv.swap (0, 0) (1, 1) (Equiv.swap (0, 2) (0, 0)
          (Equiv.swap (0, 0) (1, 1) z))))) := by
    decide
  have hperm : S (0, 2) (1, 0) * S (1, 0) (1, 1) =
      S (0, 0) (0, 2) * (S (1, 0) (1, 1) * (G.ihxCycle n 1 w i * G.ihxCycle n 1 w i)) := by
    rw [hσ]
    refine eq_of_twoVertices G n w i (fun z => ?_) fun a ha => ?_
    · simp only [Equiv.Perm.mul_apply]
      rw [hS, hS, hS, hS, hS, hS, hS, hS]
      exact congrArg ι (key z)
    · simp [S, Equiv.swap_apply_of_ne_of_ne, ha, ι]
  have hw : S (1, 0) (1, 1) = Equiv.swap (vertexEnd w i) (vertexEnd w (i + 1)) := by
    simp [S, ι, twoVertices]
  have hn : S (0, 0) (0, 2) = Equiv.swap (vertexEnd n 0) (vertexEnd n 2) := by
    simp [S, ι, twoVertices]
  let E := G.rewire (G.ihxCycle n 1 w i * G.ihxCycle n 1 w i)
  have e1 : cls R (E.rewire (S (1, 0) (1, 1))) = -cls R E := by
    rw [hw]
    exact cls_rewire_swap E w (a := i) (b := i + 1) (by simp)
  have e2 : cls R ((E.rewire (S (1, 0) (1, 1))).rewire (S (0, 0) (0, 2))) =
      -cls R (E.rewire (S (1, 0) (1, 1))) := by
    rw [hn]
    exact cls_rewire_swap (R := R) (E.rewire (S (1, 0) (1, 1))) n (a := 0) (b := 2) (by decide)
  rw [hg, hperm]
  show cls R E = cls R ((E.rewire (S (1, 0) (1, 1))).rewire (S (0, 0) (0, 2)))
  exact ((e2.trans (congrArg (fun x => -x) e1)).trans (neg_neg (cls R E))).symm

theorem cls_ihx_snd (hwn : n ≠ w) (h1 : G.mate (vertexEnd n 1) = vertexEnd w i) :
    cls R (G.rewire (G.ihxCycle n 1 w i)) =
      cls R (G.rewire (Equiv.swap (vertexEnd n 2) (vertexEnd w i) *
        Equiv.swap (vertexEnd w i) (vertexEnd w (i + 2)))) := by
  let ι := twoVertices G n w i
  have hι : Function.Injective ι := twoVertices_injective G n w i hwn
  let S : Fin 2 × Fin 3 → Fin 2 × Fin 3 → Equiv.Perm G.Ends := fun x y => Equiv.swap (ι x) (ι y)
  have hS : ∀ x y z, S x y (ι z) = ι (Equiv.swap x y z) := fun x y z => hι.swap_apply x y z
  have hσ : G.ihxCycle n 1 w i = S (0, 2) (0, 0) * S (0, 0) (1, 1) := rfl
  have hg : (Equiv.swap (vertexEnd n 2) (vertexEnd w i) *
      Equiv.swap (vertexEnd w i) (vertexEnd w (i + 2)) : Equiv.Perm G.Ends) =
        S (0, 2) (1, 0) * S (1, 0) (1, 2) := by simp [S, ι, twoVertices]
  let r : Fin G.numVertices → Fin 3 := fun v => if v = n then i - 1 else if v = w then 1 - i else 0
  let P : Equiv.Perm G.Ends := G.vertexPerm (Equiv.swap n w) r
  let p : Fin 2 × Fin 3 → Fin 2 × Fin 3 :=
    fun x => if x.1 = 0 then (1, x.2 - 1) else (0, x.2 + 1)
  have hP : ∀ x, P (ι x) = ι (p x) := by
    rintro ⟨a, t⟩
    fin_cases a <;> simp [P, ι, p, r, twoVertices, vertexPerm, hwn.symm] <;> abel
  have key : ∀ z : Fin 2 × Fin 3,
      Equiv.swap (0, 2) (1, 0) (Equiv.swap (1, 0) (1, 2) (Equiv.swap (0, 1) (1, 0) z)) =
      p (Equiv.swap (1, 1) (1, 2) (Equiv.swap (0, 0) (0, 1) (Equiv.swap (0, 2) (0, 0)
        (Equiv.swap (0, 0) (1, 1) z)))) := by
    decide
  have hperm : S (0, 2) (1, 0) * S (1, 0) (1, 2) * S (0, 1) (1, 0) =
      P * (S (1, 1) (1, 2) * (S (0, 0) (0, 1) * G.ihxCycle n 1 w i)) := by
    rw [hσ]
    refine eq_of_twoVertices G n w i (fun z => ?_) fun a ha => ?_
    · simp only [Equiv.Perm.mul_apply]
      rw [hS, hS, hS, hS, hS, hS, hS, hP]
      exact congrArg ι (key z)
    · simp [S, Equiv.swap_apply_of_ne_of_ne, ha, ι]
      rcases a with ⟨v, t⟩ | a
      · have hvn : v ≠ n := fun h => ha (0, t) (by simp [twoVertices, h])
        have hvw : v ≠ w := fun h => ha (1, t - i) (by simp [twoVertices, h])
        simp [P, r, vertexPerm, hvn, hvw, Equiv.swap_apply_of_ne_of_ne]
      · simp [P, vertexPerm]
  have he : G.rewire (S (0, 1) (1, 0)) = G := rewire_eq_self fun a => by
    have h2 : G.mate (vertexEnd w i) = vertexEnd n 1 := by rw [← h1, mate_mate]
    show Equiv.swap (ι (0, 1)) (ι (1, 0)) (G.mate a) = G.mate (Equiv.swap (ι (0, 1)) (ι (1, 0)) a)
    simp only [ι, twoVertices, if_true, one_ne_zero, if_false, add_zero]
    rw [← G.mate_involutive.injective.swap_apply, h1, h2, Equiv.swap_comm]
  have hw : S (1, 1) (1, 2) = Equiv.swap (vertexEnd w (i + 1)) (vertexEnd w (i + 2)) := by
    simp [S, ι, twoVertices]
  have hn : S (0, 0) (0, 1) = Equiv.swap (vertexEnd n 0) (vertexEnd n 1) := by
    simp [S, ι, twoVertices]
  let E := G.rewire (G.ihxCycle n 1 w i)
  have e1 : cls R (E.rewire (S (0, 0) (0, 1))) = -cls R E := by
    rw [hn]
    exact cls_rewire_swap E n (a := 0) (b := 1) (by decide)
  have e2 : cls R ((E.rewire (S (0, 0) (0, 1))).rewire (S (1, 1) (1, 2))) =
      -cls R (E.rewire (S (0, 0) (0, 1))) := by
    rw [hw]
    exact cls_rewire_swap (R := R) (E.rewire (S (0, 0) (0, 1))) w (a := i + 1) (b := i + 2)
      (by simp)
  have e3 : cls R (((E.rewire (S (0, 0) (0, 1))).rewire (S (1, 1) (1, 2))).rewire P) =
      cls R ((E.rewire (S (0, 0) (0, 1))).rewire (S (1, 1) (1, 2))) :=
    cls_rewire_vertexPerm ((E.rewire (S (0, 0) (0, 1))).rewire (S (1, 1) (1, 2)))
      (Equiv.swap n w) r
  have e4 : cls R (G.rewire (S (0, 2) (1, 0) * S (1, 0) (1, 2) * S (0, 1) (1, 0))) =
      cls R (G.rewire (S (0, 2) (1, 0) * S (1, 0) (1, 2))) := by
    have hgen : ∀ (E' : JacobiDiagram X C) (g' : Equiv.Perm E'.Ends), E' = G →
        HEq g' (S (0, 2) (1, 0) * S (1, 0) (1, 2)) →
        E'.rewire g' = G.rewire (S (0, 2) (1, 0) * S (1, 0) (1, 2)) := by
      rintro E' g' rfl h; rw [eq_of_heq h]
    exact congrArg (cls R) (hgen (G.rewire (S (0, 1) (1, 0))) _ he HEq.rfl)
  rw [hg, ← e4, hperm]
  show cls R E = cls R (((E.rewire (S (0, 0) (0, 1))).rewire (S (1, 1) (1, 2))).rewire P)
  exact ((e3.trans (e2.trans (congrArg (fun x => -x) e1))).trans (neg_neg (cls R E))).symm

end JacobiSpace

end Vertices

namespace JacobiSpace

set_option backward.isDefEq.respectTransparency false in
theorem graftClass_vertex (u : Fin D.numVertices) (i : Fin 3) :
    graftClass R D c hc (vertexEnd u i) + graftClass R D c hc (vertexEnd u (i + 1)) +
      graftClass R D c hc (vertexEnd u (i + 2)) = 0 := by
  rw [graftClass_of_ne D c hc (by simp), graftClass_of_ne D c hc (by simp),
    graftClass_of_ne D c hc (by simp)]
  have hwn : D.newVertex c hc (vertexEnd u i) ≠ u.castSucc := (Fin.castSucc_lt_last u).ne'
  have h1 : (D.pointGraft c hc (vertexEnd u i)).mate
      (vertexEnd (D.newVertex c hc (vertexEnd u i)) 1) = vertexEnd u.castSucc i := by
    have := D.mate_pointGraft c hc (vertexEnd u i) (.inr 0)
    simp [pointGraftEnd, tornEnd] at this
    exact this
  rw [← D.pointGraft_vertex c hc u (show i ≠ i + 1 by simp),
    ← D.pointGraft_vertex c hc u (show i ≠ i + 2 by simp), ← cls_ihx_fst hwn,
    ← cls_ihx_snd hwn h1, add_right_comm]
  exact cls_ihx _ hwn h1

theorem cls_pointGraft_pointEnd (p : ℕ) (hp : p + 1 < D.numPoints c) :
    graftClass R D c hc (pointEnd c ⟨p + 1, hp⟩) =
      cls R (D.rewire (D.movePerm c p)) - cls R (D.rewire (D.movePerm c (p + 1))) := by
  have hne : (pointEnd c ⟨p + 1, hp⟩ : D.Ends) ≠ pointEnd c ⟨0, hc⟩ := by simp
  rw [graftClass, if_neg hne,
    cls_eq_of_iso (R := R) (Classical.choice (D.mergePoints_movePerm c p hp)),
        ← swapPoints_movePerm D c p hp]
  exact cls_stu (R := R) (D.rewire (D.movePerm c p)) c p hp

/-- When all other components are circles, moving the first vertex of a component to the last place
changes the class by the sum of the attachments at the legs. -/
theorem cls_sub_cls_movePerm [Invertible (2 : R)] (hX : ∀ y, y ≠ c → y.isLeft) :
    cls R D - cls R (D.rewire (D.movePerm c (D.numPoints c - 1))) =
      -∑ b, graftClass R D c hc (legEnd b) := by
  have h := sum_graftClass (R := R) D c hc
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  have hv : ∑ u, ∑ t, graftClass R D c hc (.inl (u, t)) = 0 := Finset.sum_eq_zero fun u _ => by
    rw [Fin.sum_univ_three]
    exact graftClass_vertex D c hc u 0
  have hp : ∑ q : Σ y, Fin (D.numPoints y), graftClass R D c hc (.inr (.inl q)) =
      cls R D - cls R (D.rewire (D.movePerm c (D.numPoints c - 1))) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single c fun y hy => by
      obtain ⟨z, rfl⟩ := Sum.isLeft_iff.1 (hX y hy)
      exact sum_graftClass_circle D c hc z hy]
    obtain ⟨k, hk⟩ : ∃ k, D.numPoints c = k + 1 := ⟨D.numPoints c - 1, by omega⟩
    let T : ℕ → StarredSpace R X C := fun p => cls R (D.rewire (D.movePerm c p))
    rw [← (finCongr hk.symm).sum_comp, Fin.sum_univ_succ]
    have h0 : graftClass R D c hc
        (.inr (.inl ⟨c, finCongr hk.symm (0 : Fin (k + 1))⟩)) = 0 :=
      if_pos rfl
    rw [h0, zero_add]
    refine (Finset.sum_congr rfl fun p _ => ?_).trans
      ((Fin.sum_univ_eq_sum_range (fun p => T p - T (p + 1)) k).trans
        ((Finset.sum_range_sub' T k).trans ?_))
    · exact cls_pointGraft_pointEnd D c hc p (by omega)
    · rw [hk, Nat.add_sub_cancel]
      rfl
  rw [hv, hp, zero_add] at h
  exact eq_neg_of_add_eq_zero_left h

end JacobiSpace

namespace JacobiDiagram

/-- The place of a univalent end once the first vertex of `c` has become a last leg. -/
def releaseEnd :
    (Σ y, Fin (D.numPoints y)) ⊕ Fin D.numLegs →
      (Σ y, Fin (if y = c then D.numPoints y - 1 else D.numPoints y)) ⊕ Fin (D.numLegs + 1)
  | .inl ⟨y, j⟩ =>
    if h : y = c ∧ (j : ℕ) = 0 then .inr (Fin.last _)
    else .inl ⟨y, ⟨if y = c then j - 1 else j, by
      rcases eq_or_ne y c with rfl | hy
      · simp only [true_and, if_true] at h ⊢
        omega
      · simp [hy]⟩⟩
  | .inr b => .inr b.castSucc

theorem releaseEnd_bijective : Function.Bijective (D.releaseEnd c hc) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have key : ∀ q q' : Σ y, Fin (D.numPoints y), q.1 = q'.1 → (q.2 : ℕ) = q'.2 → q = q' := by
      rintro ⟨y, j⟩ ⟨y', j'⟩ (e : y = y') h
      subst e
      exact congrArg (Sigma.mk y) (Fin.ext h)
    intro a b h
    rcases a with ⟨y, j⟩ | j <;> rcases b with ⟨y', j'⟩ | j' <;> simp only [releaseEnd] at h
    all_goals repeat' split at h
    all_goals replace h := congrArg (Sum.map (fun q => (q.1, (q.2 : ℕ))) Fin.val) h
    all_goals simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq,
      reduceCtorEq, Fin.val_castSucc, Fin.val_last] at h
    all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
    all_goals first | grind | (apply key <;> grind)
  · have hsum : ∑ y, ((if y = c then D.numPoints y - 1 else D.numPoints y) +
        if y = c then 1 else 0) = ∑ y, D.numPoints y := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases eq_or_ne y c with rfl | hy
      · simp only [if_true]; omega
      · simp [hy]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, if_true] at hsum
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    omega

/-- The diagram with the first vertex of `c` released as a last leg of colour `y`. -/
def release (y : C) : JacobiDiagram X C :=
  D.reboundary (Fin.snoc D.colour y) (D.releaseEnd c hc) (D.releaseEnd_bijective c hc)

set_option backward.isDefEq.respectTransparency false in
/-- Grafting the released leg is attaching the torn edge. -/
theorem graft_release (y : C) (b : Fin D.numLegs) :
    Nonempty (((D.release c hc y).graft (Fin.last D.numLegs : Fin (D.release c hc y).numLegs)
      b.castSucc (Fin.castSucc_lt_last b).ne).Iso (D.pointGraft c hc (legEnd b))) := by
  refine ⟨Iso.ofParam (Equiv.refl (Fin (D.numVertices + 1))) rfl
    (Equiv.refl (Fin D.numLegs)) (fun j => ?_) (Sum.map D.mate Fin.rev)
    ((D.release c hc y).graftEnd (Fin.last D.numLegs : Fin (D.release c hc y).numLegs) b.castSucc
        (Fin.castSucc_lt_last b).ne ∘
      Sum.map (Sum.map id (D.releaseEnd c hc)) id)
    (((D.release c hc y).graftEnd_bijective _ _ _).2.comp
      ((Function.bijective_id.sumMap (D.releaseEnd_bijective c hc)).2.sumMap
        Function.surjective_id))
    (D.pointGraftEnd c hc (legEnd b)) (fun e => ?_) (D.mate_pointGraft c hc _) (fun e => ?_)⟩
  · show D.colour j = Fin.snoc (α := fun _ => C) D.colour y
        ⟨if (j : ℕ) < D.numLegs then j else j + 1, _⟩
    rw [show (⟨if (j : ℕ) < D.numLegs then (j : ℕ) else j + 1, _⟩ : Fin (D.numLegs + 1)) =
      j.castSucc from Fin.ext (if_pos j.2), Fin.snoc_castSucc]
  · refine ((D.release c hc y).mate_graft _ _ _ _).trans (congrArg _ ?_)
    rcases e with x | i
    · exact congrArg Sum.inl (D.mate_reboundary _ _ (D.releaseEnd_bijective c hc) x)
    · rfl
  · apply endVal_injective
    rcases e with (⟨w, k⟩ | ⟨z, j⟩ | j) | i
    · simp [graftEnd, pointGraftEnd, tornEnd, relabelEnd, endVal]
      rfl
    · by_cases h : z = c ∧ (j : ℕ) = 0
      · simp [graftEnd, pointGraftEnd, tornEnd, releaseEnd, relabelEnd, endVal, h]
        rfl
      · simp [graftEnd, pointGraftEnd, tornEnd, releaseEnd, relabelEnd, endVal, h]
    · rcases eq_or_ne j b with rfl | hj
      · simp [graftEnd, pointGraftEnd, releaseEnd, relabelEnd, endVal, (Fin.castSucc_lt_last j).ne]
        rfl
      · simp [graftEnd, pointGraftEnd, tornEnd, releaseEnd, relabelEnd, endVal, hj,
          (Fin.castSucc_lt_last j).ne, not_lt.2 (Fin.le_last j.castSucc)]
        rfl
    · fin_cases i <;>
        simp [graftEnd, pointGraftEnd, tornEnd, relabelEnd, endVal,
          not_lt.2 (Fin.le_last b.castSucc)] <;> rfl

end JacobiDiagram

namespace JacobiSpace

theorem sum_graftClass_legEnd_mem [DecidableEq C] (hD : D.HasNoClosedComponent) :
    ∑ b, graftClass R D c hc (legEnd b) ∈ linkRelations R := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := D.colour) (t := Finset.univ.image D.colour)
    (fun b _ => Finset.mem_image_of_mem _ (Finset.mem_univ b))]
  refine Submodule.sum_mem _ fun y _ => Submodule.subset_span ?_
  let E := D.release c hc y
  have hE : E.HasNoClosedComponent := hD.reboundary _ _ (D.releaseEnd_bijective c hc)
  let a : Fin E.numLegs := Fin.last D.numLegs
  refine ⟨E, a, y, fun b => (E.hasNoClosedComponent_graft _ _ _).2 hE, hE, ?_⟩
  rw [Finset.sum_subtype (p := fun b => D.colour b = y) _ (by simp)]
  have hcol : ∀ b : Fin D.numLegs, E.colour b.castSucc = D.colour b := fun b =>
    Fin.snoc_castSucc (α := fun _ => C) _ _ _
  let G : {b : Fin D.numLegs // D.colour b = y} →
      {b : Fin E.numLegs // b ≠ a ∧ E.colour b = y} :=
    fun b => ⟨b.1.castSucc, (Fin.castSucc_lt_last b.1).ne, (hcol b.1).trans b.2⟩
  refine Fintype.sum_bijective G ⟨fun p q h => Subtype.ext (Fin.castSucc_injective _
    (congrArg Subtype.val h)), fun b => ?_⟩ _ _ fun b => ?_
  · obtain ⟨b', hb'⟩ := Fin.exists_castSucc_eq.2 b.2.1
    exact ⟨⟨b', by rw [← hcol, hb']; exact b.2.2⟩, Subtype.ext hb'⟩
  · rw [graftClass, if_neg (by simp), ← cls_of]
    exact (cls_eq_of_iso (Classical.choice (D.graft_release c hc y b.1))).symm

end JacobiSpace

namespace JacobiDiagram

theorem hasNoClosedComponent_rewire_of_inl {g : Equiv.Perm D.Ends}
    (hg : ∀ w, g (.inl w) = .inl w) :
    (D.rewire g).HasNoClosedComponent ↔ D.HasNoClosedComponent := by
  refine ⟨fun h => ?_, fun h w => (h.reachesBoundary (vertexEnd w 0)).rewire hg⟩
  have hg' : ∀ w, g⁻¹ (.inl w) = .inl w := fun w => g.symm_apply_eq.2 (hg w).symm
  have e : (D.rewire g).rewire g⁻¹ = D :=
    (rewire_rewire D g g⁻¹).trans (by rw [inv_mul_cancel]; rfl)
  intro w
  have key := ReachesBoundary.rewire (D := D.rewire g) (g := g⁻¹) hg'
    (h.reachesBoundary (vertexEnd w 0))
  have transfer : ∀ (E : JacobiDiagram X C) (w' : Fin E.numVertices), E = D →
      E.ReachesBoundary (vertexEnd w' 0) → (w' : ℕ) = w → D.ReachesBoundary (vertexEnd w 0) := by
    rintro E w' rfl hr hw
    rwa [Fin.ext hw] at hr
  exact transfer ((D.rewire g).rewire g⁻¹) w e key rfl

end JacobiDiagram

namespace JacobiSpace

include hc in
/-- When all other components are circles, moving the first vertex of a component to the last place
changes a class by a link relation. -/
theorem cls_sub_cls_movePerm_mem [DecidableEq C] [Invertible (2 : R)]
    (hX : ∀ y, y ≠ c → y.isLeft) :
    cls R D - cls R (D.rewire (D.movePerm c (D.numPoints c - 1))) ∈ linkRelations R := by
  by_cases hD : D.HasNoClosedComponent
  · rw [cls_sub_cls_movePerm D c hc hX]
    exact Submodule.neg_mem _ (sum_graftClass_legEnd_mem D c hc hD)
  · rw [cls, cls, classMap_single_of_not hD, classMap_single_of_not
      (mt (hasNoClosedComponent_rewire_of_inl D fun w => D.movePerm_inl c _ w).1 hD), sub_zero]
    exact Submodule.zero_mem _

end JacobiSpace

end Canon.FiniteType
