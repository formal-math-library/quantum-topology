/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FareySet.CornerFan
import Canon.Lemmas.FareySet.ShearDevelopment
import Canon.Lemmas.Teichmuller.Penner.Horocycle

/-!
# Horocycle vectors with prescribed lambda lengths

Let a triangulation on a Farey set have positive numbers `lam i` on its edges, with cusps on both
sides of every edge.  The developing vectors for the shear parameters `lam₁₄ lam₂₃ / (lam₁₂ lam₃₄)`
of the lifted squares, each multiplied by a positive number, give vectors with `|[u v]| = lam i`
along every edge of index `i` that respect the cyclic order of the cusps: Penner's reconstruction
of a decorated hyperbolic surface from its lambda lengths.

## Main definitions and statements

* `Teichmuller.edgeLength`, `Teichmuller.pennerShear`, `Teichmuller.pennerScale`,
  `Teichmuller.pennerVec`: the construction.
* `Teichmuller.abs_vecDet_pennerVec`: the lambda lengths of the vectors.
* `Teichmuller.vecDet3_pennerVec_pos`: the cyclic order.
-/

open FareySet FareySet.IdealTriangulation FareySet.Developing

namespace Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

variable (T : IdealTriangulation G p cusp ι) (lam : ι → ℝ)

/-- The number attached to a pair of cusps: that of its index if it is an edge, and `1`
otherwise. -/
noncomputable def edgeLength (a b : C) : ℝ :=
  (T.label s(a, b)).elim 1 lam

open Classical in
/-- The shear parameter of an index computed from lambda lengths in a chosen lifted square over
it. -/
noncomputable def pennerShear (i : ι) : ℝ :=
  if h : ∃ q : C × C × C × C, T.IsLiftedSquare q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      T.label s(q.2.1, q.2.2.2) = some i then
    edgeLength T lam h.choose.1 h.choose.2.2.2 * edgeLength T lam h.choose.2.1 h.choose.2.2.1 /
      (edgeLength T lam h.choose.1 h.choose.2.1 *
        edgeLength T lam h.choose.2.2.1 h.choose.2.2.2)
  else 1

/-- The pair of cusps is an edge and so carries the number of its index. -/
theorem edgeLength_of_label {a b : C} {i : ι} (h : T.label s(a, b) = some i) :
    edgeLength T lam a b = lam i := by
  simp [edgeLength, h]

/-- The number of a pair does not depend on the order of its ends. -/
theorem edgeLength_comm (a b : C) : edgeLength T lam b a = edgeLength T lam a b := by
  rw [edgeLength, Sym2.eq_swap, edgeLength]

/-- The number of a pair is invariant under deck transformations. -/
theorem edgeLength_smul (g : G) (a b : C) :
    edgeLength T lam (g • a) (g • b) = edgeLength T lam a b := by
  have h := T.label_smul g s(a, b)
  rw [Sym2.map_mk] at h
  rw [edgeLength, h, edgeLength]

variable {lam} (hlam : ∀ i, 0 < lam i)
include hlam

/-- The numbers are positive. -/
theorem edgeLength_pos (a b : C) : 0 < edgeLength T lam a b := by
  unfold edgeLength
  cases T.label s(a, b) <;> simp [hlam]

/-- The shear parameters are positive. -/
theorem pennerShear_pos (i : ι) : 0 < pennerShear T lam i := by
  unfold pennerShear
  split_ifs
  · exact div_pos (mul_pos (edgeLength_pos T hlam _ _) (edgeLength_pos T hlam _ _))
      (mul_pos (edgeLength_pos T hlam _ _) (edgeLength_pos T hlam _ _))
  · exact one_pos

omit hlam in
/-- All lifted squares over an index give the same shear parameter. -/
theorem pennerShear_eq {v₁ v₂ v₃ v₄ : C} {i : ι} (hsq : T.IsLiftedSquare v₁ v₂ v₃ v₄)
    (hi : T.label s(v₂, v₄) = some i) :
    pennerShear T lam i = edgeLength T lam v₁ v₄ * edgeLength T lam v₂ v₃ /
      (edgeLength T lam v₁ v₂ * edgeLength T lam v₃ v₄) := by
  have h : ∃ q : C × C × C × C, T.IsLiftedSquare q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
      T.label s(q.2.1, q.2.2.2) = some i := ⟨(v₁, v₂, v₃, v₄), hsq, hi⟩
  rw [pennerShear, dif_pos h]
  obtain ⟨hsq', hi'⟩ := h.choose_spec
  generalize h.choose = q at hsq' hi' ⊢
  obtain ⟨w₁, w₂, w₃, w₄⟩ := q
  dsimp only at hsq' hi' ⊢
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i hi' hi
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  have hsmul : ∀ a b c : C, sbtw a b c → sbtw (g • a) (g • b) (g • c) := fun a b c h =>
    have := T.isFareyAction
    (sbtw_smul_iff g).2 h
  have hedge : ∀ a b : C, T.IsEdge s(a, b) → T.IsEdge s(g • a, g • b) := fun a b h =>
    (T.isEdge_smul_iff g).2 h
  obtain ⟨s1, s2, e12, e23, e34, e41, -⟩ := hsq'
  obtain ⟨t1, t2, f12, f23, f34, f41, f24⟩ := hsq
  -- the two cusps off the diagonal
  have key : ∀ w v : C, sbtw (g • w₂) (g • w) (g • w₄) → sbtw (g • w₂) v (g • w₄) →
      T.IsEdge s(w₂, w) → T.IsEdge s(w, w₄) → T.IsEdge s(g • w₂, v) → T.IsEdge s(v, g • w₄) →
      g • w = v := fun w v h1 h2 a b c d =>
    T.face_unique h1 h2 (hedge _ _ a) (hedge _ _ b) c d
  have key' : ∀ w v : C, sbtw (g • w₄) (g • w) (g • w₂) → sbtw (g • w₄) v (g • w₂) →
      T.IsEdge s(w₄, w) → T.IsEdge s(w, w₂) → T.IsEdge s(g • w₄, v) → T.IsEdge s(v, g • w₂) →
      g • w = v := fun w v h1 h2 a b c d =>
    T.face_unique h1 h2 (hedge _ _ a) (hedge _ _ b) c d
  obtain ⟨L₁, hbot, hL⟩ := exists_linearOrder_sbtw w₁
  have c1 : sbtw w₂ w₃ w₄ ∧ sbtw w₄ w₁ w₂ := by
    have := hbot w₂; have := hbot w₃; have := hbot w₄
    simp only [hL] at *
    grind
  obtain ⟨L₂, hbot₂, hL₂⟩ := exists_linearOrder_sbtw v₁
  have c2 : sbtw v₂ v₃ v₄ ∧ sbtw v₄ v₁ v₂ := by
    have := hbot₂ v₂; have := hbot₂ v₃; have := hbot₂ v₄
    simp only [hL₂] at *
    grind
  have hs := hsmul _ _ _ c1.1
  have hs' := hsmul _ _ _ c1.2
  rw [← edgeLength_smul T lam g w₁ w₄, ← edgeLength_smul T lam g w₂ w₃,
    ← edgeLength_smul T lam g w₁ w₂, ← edgeLength_smul T lam g w₃ w₄]
  rcases hg with ⟨h2, h4⟩ | ⟨h2, h4⟩
  · rw [key w₃ v₃ hs (by rw [h2, h4]; exact c2.1) e23 e34 (by rw [h2]; exact f23)
      (by rw [h4]; exact f34), key' w₁ v₁ hs' (by rw [h2, h4]; exact c2.2) e41 e12
      (by rw [h4]; exact f41) (by rw [h2]; exact f12), h2, h4]
  · rw [key w₃ v₁ hs (by rw [h2, h4]; exact c2.2) e23 e34 (by rw [h2]; exact f41)
      (by rw [h4]; exact f12), key' w₁ v₃ hs' (by rw [h2, h4]; exact c2.1) e41 e12
      (by rw [h4]; exact f23) (by rw [h2]; exact f34), h2, h4]
    simp only [edgeLength_comm T lam v₂ v₃, edgeLength_comm T lam v₁ v₄]
    ring

omit hlam in
/-- Every cusp is the first vertex of a face. -/
theorem exists_isCorner (B : BaseFace T) (v : C) : ∃ x y, IsCorner T.label v x y := by
  obtain ⟨hb, e1, e2, e3⟩ := B.2
  by_cases hv : IsBase B v
  · rcases hv with rfl | rfl | rfl
    · exact ⟨_, _, hb, e1, e2, e3⟩
    · exact ⟨_, _, sbtw_cyclic_left hb, e2, e3, e1⟩
    · exact ⟨_, _, sbtw_cyclic_right hb, e3, e1, e2⟩
  · obtain ⟨a, b, -, hcut, h1, h2, -⟩ := exists_parent B hv
    exact ⟨b, a, sbtw_cyclic_left hcut.2.1, h2, T.isEdge_comm.mp hcut.1, h1⟩

variable (lam) (B : BaseFace T)

omit hlam in
/-- The square of the factor of the cusp `v`, read in the face `v a b`. -/
noncomputable def cornerScale (v a b : C) : ℝ :=
  edgeLength T lam v a * edgeLength T lam v b / edgeLength T lam a b *
    (|hdet (vec B (pennerShear T lam) a) (vec B (pennerShear T lam) b)| /
      (|hdet (vec B (pennerShear T lam) v) (vec B (pennerShear T lam) a)| *
        |hdet (vec B (pennerShear T lam) v) (vec B (pennerShear T lam) b)|))

omit hlam in
open Classical in
/-- The factor of the cusp `v`. -/
noncomputable def pennerScale (v : C) : ℝ :=
  Real.sqrt (cornerScale T lam B v (exists_isCorner T B v).choose
    (exists_isCorner T B v).choose_spec.choose)

omit hlam in
/-- The horocycle vector of a cusp. -/
noncomputable def pennerVec (v : C) : ℝ × ℝ :=
  pennerScale T lam B v • vec B (pennerShear T lam) v

variable {lam}

/-- Edges have independent ends. -/
theorem abs_hdet_pos {a b : C} (h : T.IsEdge s(a, b)) :
    0 < |hdet (vec B (pennerShear T lam) a) (vec B (pennerShear T lam) b)| :=
  abs_pos.2 ((isDeveloping_vec (B := B) fun i => (pennerShear_pos T hlam i).ne').1 a b h)

/-- The factor does not change between two adjacent corners. -/
theorem cornerScale_eq_of_adjacent {v a b c : C} (h : IsCorner T.label v a b)
    (h' : IsCorner T.label v b c) : cornerScale T lam B v a b = cornerScale T lam B v b c := by
  obtain ⟨s1, e1, e2, e3⟩ := h
  obtain ⟨s2, f1, f2, f3⟩ := h'
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
  have hord : sbtw a b c ∧ sbtw c v a := by
    have := hbot a; have := hbot b; have := hbot c
    simp only [hL] at *
    grind
  have hsq : T.IsLiftedSquare a b c v :=
    ⟨hord.1, hord.2, e2, f2, f3, e1, e3⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 e3
  have hrel := (isDeveloping_vec (B := B) fun i => (pennerShear_pos T hlam i).ne').2
    a b c v i hsq hi
  rw [pennerShear_eq T hsq hi] at hrel
  have habs := congrArg abs (eq_neg_of_add_eq_zero_left hrel)
  rw [abs_neg] at habs
  simp only [abs_mul, abs_div, abs_of_pos (edgeLength_pos T hlam _ _)] at habs
  have sw : ∀ x y : C, |hdet (vec B (pennerShear T lam) x) (vec B (pennerShear T lam) y)| =
      |hdet (vec B (pennerShear T lam) y) (vec B (pennerShear T lam) x)| := fun x y => by
    rw [hdet_swap, abs_neg]
  have p1 := abs_hdet_pos T hlam B e1
  have p2 := abs_hdet_pos T hlam B e2
  have p3 := abs_hdet_pos T hlam B f1
  have p4 := abs_hdet_pos T hlam B f2
  have p5 := abs_hdet_pos T hlam B (T.isEdge_comm.mp f3)
  rw [sw a v, sw c b, sw c v, edgeLength_comm T lam v a, edgeLength_comm T lam v c] at habs
  have := edgeLength_pos T hlam v a
  have := edgeLength_pos T hlam v b
  have := edgeLength_pos T hlam v c
  have := edgeLength_pos T hlam a b
  have := edgeLength_pos T hlam b c
  unfold cornerScale
  field_simp at habs ⊢
  linarith

/-- The factor of a cusp can be read in any of its faces. -/
theorem sq_pennerScale {v a b : C} (h : IsCorner T.label v a b) :
    pennerScale T lam B v ^ 2 = cornerScale T lam B v a b := by
  have hpos : ∀ {a b : C}, IsCorner T.label v a b → 0 < cornerScale T lam B v a b :=
    fun ⟨_, e1, e2, e3⟩ => mul_pos (div_pos (mul_pos (edgeLength_pos T hlam _ _)
      (edgeLength_pos T hlam _ _)) (edgeLength_pos T hlam _ _))
      (div_pos (abs_hdet_pos T hlam B e2) (mul_pos (abs_hdet_pos T hlam B e1)
        (abs_hdet_pos T hlam B (T.isEdge_comm.mp e3))))
  have h₀ := (exists_isCorner T B v).choose_spec.choose_spec
  rw [pennerScale, Real.sq_sqrt (hpos h₀).le]
  suffices ∀ x y : C × C, Relation.ReflTransGen (CornerAdj T.label v) x y →
      cornerScale T lam B v x.1 x.2 = cornerScale T lam B v y.1 y.2 from
    this (_, _) (a, b) (reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses h₀ h)
  intro x y hxy
  induction hxy with
  | refl => rfl
  | @tail q r _ hqr ih =>
    refine ih.trans ?_
    obtain ⟨hq, hr, heq | heq⟩ := hqr
    · rw [← heq]
      exact cornerScale_eq_of_adjacent T hlam B hq (heq ▸ hr)
    · rw [← heq]
      exact (cornerScale_eq_of_adjacent T hlam B hr (heq ▸ hq)).symm

/-- The factors are positive. -/
theorem pennerScale_pos (v : C) : 0 < pennerScale T lam B v := by
  obtain ⟨x, y, h, e1, e2, e3⟩ := exists_isCorner T B v
  have h2 := sq_pennerScale T hlam B ⟨h, e1, e2, e3⟩
  have hpos : 0 < cornerScale T lam B v x y :=
    mul_pos (div_pos (mul_pos (edgeLength_pos T hlam _ _) (edgeLength_pos T hlam _ _))
      (edgeLength_pos T hlam _ _)) (div_pos (abs_hdet_pos T hlam B e2)
        (mul_pos (abs_hdet_pos T hlam B e1) (abs_hdet_pos T hlam B (T.isEdge_comm.mp e3))))
  rw [← h2] at hpos
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) fun e => by
    have e' : pennerScale T lam B v = 0 := e.symm
    rw [e'] at hpos
    norm_num at hpos

/-- **The vectors have the prescribed lambda lengths.** -/
theorem abs_vecDet_pennerVec (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b) {a b : C} {i : ι}
    (h : T.label s(a, b) = some i) :
    |vecDet (pennerVec T lam B a) (pennerVec T lam B b)| = lam i := by
  have he := T.isEdge_of_label_eq_some h
  obtain ⟨c, hc⟩ := hin b a (T.isEdge_comm.mp he)
  obtain ⟨z, hz, h1, h2⟩ := T.exists_face (T.isEdge_comm.mp he) hc
  have hA : IsCorner T.label a b z := ⟨sbtw_cyclic_right hz, he, h1, h2⟩
  have hB : IsCorner T.label b z a := ⟨hz, h1, h2, he⟩
  have sA := sq_pennerScale T hlam B hA
  have sB := sq_pennerScale T hlam B hB
  have hsa := pennerScale_pos T hlam B a
  have hsb := pennerScale_pos T hlam B b
  have hd := abs_hdet_pos T hlam B he
  have e : vecDet (pennerVec T lam B a) (pennerVec T lam B b) =
      pennerScale T lam B a * pennerScale T lam B b *
        hdet (vec B (pennerShear T lam) a) (vec B (pennerShear T lam) b) := by
    simp only [pennerVec, vecDet, hdet, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [e, abs_mul, abs_mul, abs_of_pos hsa, abs_of_pos hsb]
  refine (sq_eq_sq₀ (by positivity) (hlam i).le).1 ?_
  rw [mul_pow, mul_pow, sA, sB]
  have p1 := abs_hdet_pos T hlam B h1
  have p2 := abs_hdet_pos T hlam B h2
  unfold cornerScale
  rw [hdet_swap (vec B (pennerShear T lam) a) (vec B (pennerShear T lam) b), abs_neg,
    hdet_swap (vec B (pennerShear T lam) z) (vec B (pennerShear T lam) a), abs_neg,
    edgeLength_comm T lam z a, edgeLength_comm T lam a b, edgeLength_of_label T lam h]
  have := edgeLength_pos T hlam z a
  have := edgeLength_pos T hlam b z
  field_simp

/-- **The vectors respect the cyclic order.** -/
theorem vecDet3_pennerVec_pos {a b c : C} (he : T.IsEdge s(a, b)) (hc : sbtw a c b) :
    0 < vecDet3 (pennerVec T lam B a) (pennerVec T lam B c) (pennerVec T lam B b) := by
  have h := orient_pos (B := B) (pennerShear_pos T hlam) he hc
  have ha := pennerScale_pos T hlam B a
  have hb := pennerScale_pos T hlam B b
  have hc := pennerScale_pos T hlam B c
  have e : vecDet3 (pennerVec T lam B a) (pennerVec T lam B c) (pennerVec T lam B b) =
      (pennerScale T lam B a * pennerScale T lam B b * pennerScale T lam B c) ^ 2 *
        orient (vec B (pennerShear T lam) a) (vec B (pennerShear T lam) c)
          (vec B (pennerShear T lam) b) := by
    simp only [pennerVec, vecDet3, vecDet, orient, hdet, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [e]
  positivity

end Teichmuller
