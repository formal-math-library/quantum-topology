import Canon.Other.Proofs.Lemmas.Manifold.GluedTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Barycentric
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricCoordinates

/-!
# Barycentric subdivision does not change the truncated space

A point of a piece of the subdivision gives sorted barycentric coordinates in its old tetrahedron,
which are pushed along the rays from the first corner when that is ideal. This respects the
gluings, and so does the inverse, which takes any decreasing order of the coordinates. So the
glued spaces are homeomorphic, truncation triangles onto truncation triangles.

## Main results

* `Canon.TetrahedralGluing.exists_homeomorph_barycentric`;
* `Canon.GluedTriangulation.barycentric`: the subdivision as a triangulation of the same manifold.
-/

noncomputable section

open scoped Classical
open Set Topology

namespace Canon

open BarycentricChamber

namespace TetrahedralGluing

variable (T : TetrahedralGluing)

theorem ofCentred_sub (x : Fin 4 → ℝ) : ofCentred x 0 - ofCentred x 1 = x 0 := by
  simp [ofCentred]

/-- The sorted coordinates in the old tetrahedron of a point of a piece of the subdivision. -/
def sortedPoint (p : T.barycentric.TruncatedPieces) : Fin 4 → ℝ :=
  push (T.IsIdealCorner p.1.1.1 (p.1.1.2 0)) (ofCentred (p.1.2 : Fin 4 → ℝ))

theorem sub_le_of_piece (p : T.barycentric.TruncatedPieces)
    (h : T.IsIdealCorner p.1.1.1 (p.1.1.2 0)) :
    ofCentred (p.1.2 : Fin 4 → ℝ) 0 - ofCentred (p.1.2 : Fin 4 → ℝ) 1 ≤ 2 / 3 := by
  have := p.2 0 ⟨rfl, h⟩
  simp [ofCentred]
  linarith

theorem sortedPoint_spec (p : T.barycentric.TruncatedPieces) :
    IsSorted (T.sortedPoint p) ∧ (T.IsIdealCorner p.1.1.1 (p.1.1.2 0) → T.sortedPoint p 0 ≤ 2 / 3) ∧
      pull (T.IsIdealCorner p.1.1.1 (p.1.1.2 0)) (T.sortedPoint p) =
        ofCentred (p.1.2 : Fin 4 → ℝ) ∧
      (T.IsIdealCorner p.1.1.1 (p.1.1.2 0) →
        (T.sortedPoint p 0 = 2 / 3 ↔ (p.1.2 : Fin 4 → ℝ) 0 = 2 / 3)) := by
  obtain ⟨h1, h2, h3, h4⟩ := push_spec (P := T.IsIdealCorner p.1.1.1 (p.1.1.2 0))
    (isSorted_ofCentred p.1.2.2) (T.sub_le_of_piece p)
  exact ⟨h1, h2, h3, fun h ↦ (h4 h).trans (Eq.congr_left (ofCentred_sub _))⟩

/-- A point of a piece of the subdivision in the old truncated pieces. -/
def barycentricPoint (p : T.barycentric.TruncatedPieces) : T.TruncatedPieces :=
  ⟨⟨p.1.1.1, ⟨fun v ↦ T.sortedPoint p (p.1.1.2.symm v),
    fun _ ↦ (isSorted_iff.1 (T.sortedPoint_spec p).1).1.1 _,
    (Equiv.sum_comp p.1.1.2.symm _).trans (isSorted_iff.1 (T.sortedPoint_spec p).1).1.2⟩⟩,
    fun v hv ↦ by
      obtain ⟨j, rfl⟩ := p.1.1.2.surjective v
      show T.sortedPoint p (p.1.1.2.symm (p.1.1.2 j)) ≤ 2 / 3
      rw [Equiv.symm_apply_apply]
      rcases eq_or_ne j 0 with rfl | hj
      · exact (T.sortedPoint_spec p).2.1 hv
      · obtain ⟨h3, h2, h1, h0, hsum⟩ := (T.sortedPoint_spec p).1
        fin_cases j <;> simp at hj ⊢ <;> linarith⟩

theorem barycentricPoint_apply (p : T.barycentric.TruncatedPieces) (j : Fin 4) :
    ((T.barycentricPoint p).1.2 : Fin 4 → ℝ) (p.1.1.2 j) = T.sortedPoint p j :=
  congrArg (T.sortedPoint p) (p.1.1.2.symm_apply_apply j)

theorem isSorted_comp (q : T.TruncatedPieces) (π : Equiv.Perm (Fin 4))
    (hπ : Antitone ((q.1.2 : Fin 4 → ℝ) ∘ π)) : IsSorted ((q.1.2 : Fin 4 → ℝ) ∘ π) :=
  isSorted_iff.2 ⟨⟨fun _ ↦ q.1.2.2.1 _,
    (Equiv.sum_comp π (q.1.2 : Fin 4 → ℝ)).trans q.1.2.2.2⟩, hπ⟩

/-- A point of a truncated piece in the piece of a flag whose order sorts its coordinates. -/
def barycentricBack (q : T.TruncatedPieces) (π : Equiv.Perm (Fin 4))
    (hπ : Antitone ((q.1.2 : Fin 4 → ℝ) ∘ π)) : T.barycentric.TruncatedPieces :=
  ⟨⟨(q.1.1, π), ⟨toCentred (pull (T.IsIdealCorner q.1.1 (π 0)) ((q.1.2 : Fin 4 → ℝ) ∘ π)),
    toCentred_mem (pull_spec (T.isSorted_comp q π hπ) fun h ↦ q.2 _ h).1⟩⟩,
    fun v ⟨hv, h⟩ ↦ by
      subst hv
      have := (pull_spec (T.isSorted_comp q π hπ) fun h ↦ q.2 _ h).2.1 h
      show toCentred _ 0 ≤ (2 / 3 : ℝ)
      simpa [toCentred] using this⟩

theorem piece_ext {S : TetrahedralGluing} {p q : S.TruncatedPieces} (h : p.1.1 = q.1.1)
    (h' : ∀ v, (p.1.2 : Fin 4 → ℝ) v = (q.1.2 : Fin 4 → ℝ) v) : p = q := by
  obtain ⟨⟨t, x⟩, hp⟩ := p
  obtain ⟨⟨t', x'⟩, hq⟩ := q
  obtain rfl : t = t' := h
  exact Subtype.ext (congrArg (Sigma.mk t) (Subtype.ext (funext h')))

theorem toCentred_eq_zero {z : Fin 4 → ℝ} : ∀ {j : Fin 4}, j ≠ 3 → z j = z (j + 1) →
    toCentred z j = 0 := by
  intro j hj h
  fin_cases j <;> simp at hj h ⊢ <;> simp [toCentred, h]

theorem mk_barycentricBack_eq {q : T.TruncatedPieces} {π π' : Equiv.Perm (Fin 4)}
    (hπ : Antitone ((q.1.2 : Fin 4 → ℝ) ∘ π)) (hπ' : Antitone ((q.1.2 : Fin 4 → ℝ) ∘ π')) :
    (Quot.mk _ (T.barycentricBack q π hπ) : T.barycentric.GluedSpace) =
      Quot.mk _ (T.barycentricBack q π' hπ') := by
  have key := eq_of_antitone hπ hπ' (fun ρ ↦ if h : Antitone ((q.1.2 : Fin 4 → ℝ) ∘ ρ) then
    some (Quot.mk _ (T.barycentricBack q ρ h) : T.barycentric.GluedSpace) else none) ?_
  · simpa only [dif_pos hπ, dif_pos hπ', Option.some.injEq] using key
  intro ρ hρ j hj he
  have hz := T.isSorted_comp q ρ hρ
  have hcomp : (q.1.2 : Fin 4 → ℝ) ∘ (ρ * Equiv.swap j (j + 1) : Equiv.Perm (Fin 4)) =
      (q.1.2 : Fin 4 → ℝ) ∘ ρ := by
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
    exact comp_swap_of_eq he
  have hρ' : Antitone ((q.1.2 : Fin 4 → ℝ) ∘ (ρ * Equiv.swap j (j + 1) : Equiv.Perm (Fin 4))) := by
    rwa [hcomp]
  simp only [dif_pos hρ, dif_pos hρ', Option.some.injEq]
  symm
  refine Quot.sound ⟨j, toCentred_eq_zero hj (pull_comp_swap hz hj he), ?_, fun u ↦ ?_⟩
  · exact (T.move_of_ne hj (q.1.1, ρ)).symm
  · show toCentred _ ((1 : Equiv.Perm (Fin 4)) u) = toCentred _ u
    rw [Equiv.Perm.one_apply, hcomp]
    rcases eq_or_ne j 0 with rfl | hj0
    · have hle : ((q.1.2 : Fin 4 → ℝ) ∘ ρ) 0 ≤ 1 / 2 := by
        obtain ⟨h3, h2, h1, h0, hs⟩ := hz
        simp only [Function.comp_apply] at h3 h2 h1 hs ⊢
        simp only [zero_add] at he
        linarith
      rw [pull_eq_self fun _ ↦ hle, pull_eq_self fun _ ↦ hle]
    · simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hj0.symm (succ_spec hj).1.symm]

/-- A point of a truncated piece in the subdivision. -/
def barycentricBackMap (q : T.TruncatedPieces) : T.barycentric.GluedSpace :=
  Quot.mk _ (T.barycentricBack q _ (exists_antitone (q.1.2 : Fin 4 → ℝ)).choose_spec)

theorem barycentricBackMap_eq (q : T.TruncatedPieces) (π : Equiv.Perm (Fin 4))
    (hπ : Antitone ((q.1.2 : Fin 4 → ℝ) ∘ π)) :
    T.barycentricBackMap q = Quot.mk _ (T.barycentricBack q π hπ) :=
  T.mk_barycentricBack_eq _ hπ

theorem barycentricBackMap_eq_of_rel {q q' : T.TruncatedPieces} (h : T.PointRel q q') :
    T.barycentricBackMap q = T.barycentricBackMap q' := by
  obtain ⟨i, hi, ht, hν⟩ := h
  obtain ⟨π, hπ, hlast⟩ := exists_antitone_last q.1.2.2.1 hi
  subst hlast
  have hcomp : (q'.1.2 : Fin 4 → ℝ) ∘ (T.vertexMap (q.1.1, π 3) * π : Equiv.Perm (Fin 4)) =
      (q.1.2 : Fin 4 → ℝ) ∘ π := funext fun v ↦ hν (π v)
  have hπ' : Antitone ((q'.1.2 : Fin 4 → ℝ) ∘
      (T.vertexMap (q.1.1, π 3) * π : Equiv.Perm (Fin 4))) := by rwa [hcomp]
  rw [T.barycentricBackMap_eq q π hπ, T.barycentricBackMap_eq q' _ hπ']
  refine Quot.sound ⟨3, ?_, ?_, fun u ↦ ?_⟩
  · show toCentred _ 3 = (0 : ℝ)
    simp [toCentred, pull_apply_three (z := (q.1.2 : Fin 4 → ℝ) ∘ π) hi]
  · show (q'.1.1, T.vertexMap (q.1.1, π 3) * π) = T.move 3 (q.1.1, π)
    rw [move_three, ht]
  · show toCentred _ ((1 : Equiv.Perm (Fin 4)) u) = toCentred _ u
    rw [Equiv.Perm.one_apply, hcomp, ht]
    simp only [Equiv.Perm.mul_apply, propext (T.isIdealCorner_glue (q.1.1, π 3) (π 0)
      fun e ↦ absurd (π.injective e) (by decide)).symm]

theorem mk_barycentricPoint_eq {p p' : T.barycentric.TruncatedPieces}
    (h : T.barycentric.PointRel p p') :
    (Quot.mk _ (T.barycentricPoint p) : T.GluedSpace) = Quot.mk _ (T.barycentricPoint p') := by
  obtain ⟨j, hj, ht, hν⟩ := h
  obtain ⟨⟨⟨t, π⟩, x⟩, hp⟩ := p
  obtain ⟨⟨b', x'⟩, hp'⟩ := p'
  obtain rfl : b' = T.move j (t, π) := ht
  obtain rfl : x' = x := Subtype.ext (funext fun v ↦ hν v)
  change (x' : Fin 4 → ℝ) j = 0 at hj
  by_cases h3 : j = 3
  · subst h3
    have hP : T.IsIdealCorner (T.move 3 (t, π)).1 ((T.move 3 (t, π)).2 0) ↔
        T.IsIdealCorner t (π 0) := by
      rw [move_three]
      exact (T.isIdealCorner_glue (t, π 3) (π 0) fun e ↦ absurd (π.injective e) (by decide)).symm
    refine Quot.sound ⟨π 3, ?_, congrArg Prod.fst (T.move_three (t, π)), fun u ↦ ?_⟩
    · refine (barycentricPoint_apply T ⟨⟨(t, π), x'⟩, hp⟩ 3).trans (push_apply_three ?_)
      simp [ofCentred, hj]
    · obtain ⟨k, rfl⟩ := π.surjective u
      show ((T.barycentricPoint ⟨⟨T.move 3 (t, π), x'⟩, hp'⟩).1.2 : Fin 4 → ℝ)
        ((T.vertexMap (t, π 3) * π) k) = _
      rw [show T.vertexMap (t, π 3) * π = (T.move 3 (t, π)).2 by rw [move_three]]
      refine (barycentricPoint_apply T ⟨⟨T.move 3 (t, π), x'⟩, hp'⟩ k).trans
        (Eq.trans ?_ (barycentricPoint_apply T ⟨⟨(t, π), x'⟩, hp⟩ k).symm)
      exact congrArg (fun P ↦ push P _ k) (propext hP)
  · have hm := T.move_of_ne h3 (t, π)
    have hzeq : ofCentred (x' : Fin 4 → ℝ) j = ofCentred (x' : Fin 4 → ℝ) (j + 1) := by
      revert hj h3
      fin_cases j <;> intro hj <;> simp [ofCentred] at * <;> linarith
    have hsort : IsSorted (ofCentred (x' : Fin 4 → ℝ)) := isSorted_ofCentred x'.2
    have hz : push (T.IsIdealCorner (T.move j (t, π)).1 ((T.move j (t, π)).2 0))
        (ofCentred (x' : Fin 4 → ℝ)) = push (T.IsIdealCorner t (π 0)) (ofCentred x') := by
      rw [hm]
      rcases eq_or_ne j 0 with rfl | hj0
      · have hle : ofCentred (x' : Fin 4 → ℝ) 0 ≤ 1 / 2 := by
          obtain ⟨a, b, c, d, e⟩ := hsort
          simp only [zero_add] at hzeq
          linarith
        rw [push_eq_self fun _ ↦ hle, push_eq_self fun _ ↦ hle]
      · simp only [Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne hj0.symm (succ_spec h3).1.symm]
    refine congrArg _ (piece_ext (congrArg Prod.fst hm).symm fun v ↦ ?_)
    obtain ⟨k, rfl⟩ := π.surjective v
    refine (barycentricPoint_apply T ⟨⟨(t, π), x'⟩, hp⟩ k).trans ?_
    conv_rhs => rw [show π k = (T.move j (t, π)).2 (Equiv.swap j (j + 1) k) by simp [hm]]
    refine Eq.trans ?_ (barycentricPoint_apply T ⟨⟨T.move j (t, π), x'⟩, hp'⟩ _).symm
    show push _ _ k = push _ _ (Equiv.swap j (j + 1) k)
    rw [hz]
    exact (congrFun (comp_swap_of_eq (push_comp_swap hsort h3 hzeq)) k).symm

theorem continuous_barycentricPoint : Continuous T.barycentricPoint := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p ↦ ?_) _
  have hopen : ∀ᶠ q in 𝓝 p, q.1.1 = p.1.1 :=
    (((isOpen_sigma_iff (s := {σ : Σ _ : T.barycentric.Tetrahedron, stdSimplex ℝ (Fin 4) |
      σ.1 = p.1.1})).2 fun t ↦ by
        by_cases h : t = p.1.1 <;> simp [h]).preimage continuous_subtype_val).mem_nhds rfl
  have hx : Continuous fun q : T.barycentric.TruncatedPieces ↦ (q.1.2 : Fin 4 → ℝ) :=
    Continuous.comp (g := fun σ : Σ _ : T.barycentric.Tetrahedron, stdSimplex ℝ (Fin 4) ↦
      (σ.2 : Fin 4 → ℝ)) (continuous_sigma fun _ ↦ continuous_subtype_val) continuous_subtype_val
  set P := T.IsIdealCorner p.1.1.1 (p.1.1.2 0)
  have hZ (j : Fin 4) : Continuous fun q : T.barycentric.TruncatedPieces ↦
      ofCentred (q.1.2 : Fin 4 → ℝ) j := by
    have hc (i : Fin 4) := (continuous_apply i).comp hx
    fin_cases j <;> simp [ofCentred] <;>
      first
        | exact (hc 3).div_const 4
        | exact ((hc 2).div_const 3).add ((hc 3).div_const 4)
        | exact (((hc 1).div_const 2).add ((hc 2).div_const 3)).add ((hc 3).div_const 4)
        | exact (((hc 0).add ((hc 1).div_const 2)).add ((hc 2).div_const 3)).add
            ((hc 3).div_const 4)
  have hrate : ContinuousAt (fun q : T.barycentric.TruncatedPieces ↦
      pushRate P (ofCentred (q.1.2 : Fin 4 → ℝ))) p := by
    unfold pushRate
    by_cases hP : P
    · simp only [if_pos hP]
      refine ((hZ 1).mul (continuous_const.max ((continuous_const.mul (hZ 0)).sub
        continuous_const))).continuousAt.div ((continuous_const.sub (hZ 0)).mul
        ((continuous_const.sub (hZ 0)).add (continuous_const.mul (hZ 1)))).continuousAt ?_
      obtain ⟨h3, h2, h1, h0, hs⟩ :=
        show IsSorted (ofCentred (p.1.2 : Fin 4 → ℝ)) from isSorted_ofCentred p.1.2.2
      have := T.sub_le_of_piece p hP
      exact mul_ne_zero (by linarith) (by linarith)
    · simp only [if_neg hP]
      exact continuousAt_const
  have hb : ContinuousAt (fun q : T.barycentric.TruncatedPieces ↦
      (T.barycentricPoint q).1.2) p := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_pi.2 fun v ↦ ?_)
    have key : ContinuousAt (fun q : T.barycentric.TruncatedPieces ↦
        (1 + pushRate P (ofCentred (q.1.2 : Fin 4 → ℝ))) *
          ofCentred (q.1.2 : Fin 4 → ℝ) (p.1.1.2.symm v) -
        if p.1.1.2.symm v = 0 then pushRate P (ofCentred (q.1.2 : Fin 4 → ℝ)) else 0) p := by
      refine ((continuousAt_const.add hrate).mul (hZ _).continuousAt).sub ?_
      split_ifs
      exacts [hrate, continuousAt_const]
    refine key.congr ?_
    filter_upwards [hopen] with q hq
    show dilate _ _ (p.1.1.2.symm v) = T.sortedPoint q (q.1.1.2.symm v)
    rw [sortedPoint, push, hq]
  refine ContinuousAt.congr (f := fun q ↦ (⟨p.1.1.1, (T.barycentricPoint q).1.2⟩ :
    Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4))) (continuous_sigmaMk.continuousAt.comp hb) ?_
  filter_upwards [hopen] with q hq
  exact Sigma.ext (congrArg Prod.fst hq).symm HEq.rfl

/-- The glued space of the barycentric subdivision is homeomorphic to that of the gluing, the
truncation triangles onto the truncation triangles. -/
theorem exists_homeomorph_barycentric [T2Space T.GluedSpace] :
    ∃ e : T.barycentric.GluedSpace ≃ₜ T.GluedSpace,
      e '' T.barycentric.truncationTriangles = T.truncationTriangles := by
  have := T.barycentric.compactSpace_gluedSpace
  have hFG : ∀ q π hπ, T.barycentricPoint (T.barycentricBack q π hπ) = q := by
    intro q π hπ
    refine piece_ext rfl fun v ↦ ?_
    obtain ⟨j, rfl⟩ := π.surjective v
    refine (T.barycentricPoint_apply (T.barycentricBack q π hπ) j).trans ?_
    show push _ (ofCentred (toCentred _)) j = _
    rw [ofCentred_toCentred]
    exact congrFun (pull_spec (T.isSorted_comp q π hπ) fun h ↦ q.2 _ h).2.2 j
  let E : T.barycentric.GluedSpace ≃ T.GluedSpace :=
  { toFun := Quot.lift (fun p ↦ Quot.mk _ (T.barycentricPoint p))
      fun _ _ ↦ T.mk_barycentricPoint_eq
    invFun := Quot.lift T.barycentricBackMap fun _ _ ↦ T.barycentricBackMap_eq_of_rel
    left_inv := Quot.ind fun p ↦ by
      have hcomp : ((T.barycentricPoint p).1.2 : Fin 4 → ℝ) ∘ p.1.1.2 = T.sortedPoint p :=
        funext (T.barycentricPoint_apply p)
      have hanti : Antitone (((T.barycentricPoint p).1.2 : Fin 4 → ℝ) ∘ p.1.1.2) :=
        hcomp ▸ (isSorted_iff.1 (T.sortedPoint_spec p).1).2
      refine (T.barycentricBackMap_eq (T.barycentricPoint p) p.1.1.2 hanti).trans
        (congrArg _ (piece_ext rfl fun v ↦ ?_))
      show toCentred (pull (T.IsIdealCorner p.1.1.1 (p.1.1.2 0)) _) v = _
      rw [hcomp, (T.sortedPoint_spec p).2.2.1, toCentred_ofCentred]
    right_inv := Quot.ind fun q ↦ congrArg (Quot.mk _) (hFG q _ _) }
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := E)
    (continuous_quot_lift _ (continuous_quot_mk.comp T.continuous_barycentricPoint)), ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨p, rfl, v, ⟨rfl, hv⟩, hx⟩, rfl⟩
    exact ⟨_, rfl, p.1.1.2 0, hv, by
      rw [barycentricPoint_apply]; exact ((T.sortedPoint_spec p).2.2.2 hv).2 hx⟩
  · rintro ⟨q, rfl, v, hv, hx⟩
    obtain ⟨π, hπ⟩ := exists_antitone (q.1.2 : Fin 4 → ℝ)
    obtain ⟨j, rfl⟩ := π.surjective v
    obtain rfl : j = 0 := by
      by_contra hj
      obtain ⟨h3, h2, h1, h0, hs⟩ := T.isSorted_comp q π hπ
      simp only [Function.comp_apply] at h3 h2 h1 h0 hs
      fin_cases j <;> simp at hj hx <;> linarith
    refine ⟨Quot.mk _ (T.barycentricBack q π hπ), ⟨_, rfl, 0, ⟨rfl, hv⟩, ?_⟩,
      congrArg (Quot.mk _) (hFG q π hπ)⟩
    refine ((T.sortedPoint_spec (T.barycentricBack q π hπ)).2.2.2 hv).1 ?_
    rw [← barycentricPoint_apply, hFG]
    exact hx

end TetrahedralGluing

namespace GluedTriangulation

variable {M : Type*} [TopologicalSpace M]

/-- The barycentric subdivision of a triangulation, as a triangulation of the same manifold. -/
def barycentric (T : GluedTriangulation M) : GluedTriangulation M where
  toTetrahedralGluing := T.toTetrahedralGluing.barycentric
  boundaryHomeomorph :=
    have : T2Space M := T.boundaryHomeomorph.2.1.t2Space
    have : T2Space T.GluedSpace := T.homeomorph.symm.t2Space
    ⟨(T.toTetrahedralGluing.exists_homeomorph_barycentric).choose.trans T.homeomorph,
      T.boundaryHomeomorph.2.1, by
        show (fun x ↦ T.homeomorph _) '' _ = _
        rw [← image_image]
        refine (congrArg _ ?_).trans T.boundaryHomeomorph.2.2
        exact (T.toTetrahedralGluing.exists_homeomorph_barycentric).choose_spec⟩

end GluedTriangulation

end Canon
