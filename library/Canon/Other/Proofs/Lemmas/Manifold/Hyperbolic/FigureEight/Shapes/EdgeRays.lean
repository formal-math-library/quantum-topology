import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.EdgePlaces
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Develop
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.EdgeWalk

/-!
# Tetrahedra of positive shapes round an edge

Round each edge the six tetrahedra are seen in a plane as six sectors, each turning by the
argument of a shape. For positive shapes the turns lie between zero and a half turn and make one
full turn, so sectors that are not neighbours meet only in the edge.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsPositive.ray_turn`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsPositive.sum_arg_ray`
* `Canon.UpperHalfSpace3.FigureEight.Parameters.IsPositive.eq_zero_of_sector_overlap`
-/

noncomputable section

open Matrix Set Topology
open scoped MatrixGroups ComplexConjugate

namespace Canon.UpperHalfSpace3.FigureEight.Parameters

open EisensteinInt IdealTetrahedron
open scoped QuadraticAlgebra

/-- The deformed null vector of a cusp at a place of a cycle. -/
def placeVector (P : Parameters) (c : Fin 2) (n : Fin 6) (k : Fin 4) : Fin 2 → ℂ :=
  (cycleElt P.pairing c n).1 *ᵥ P.cusp (cycleTile n) k

/-- The finite end of the first edge of a cycle. -/
def edgeEnd (P : Parameters) (c : Fin 2) : ℂ := P.cusp 0 (cycleEdge c 0).2 0

/-- The image in the plane of the null form of a vector, for the edge from `∞` to the finite end. -/
def transverse (P : Parameters) (c : Fin 2) (v : Fin 2 → ℂ) : ℂ :=
  (v 0 - P.edgeEnd c * v 1) * conj (v 1)

/-- The rays between the deformed sectors. -/
def ray (P : Parameters) (c : Fin 2) (n : Fin 6) : ℂ :=
  P.transverse c (P.placeVector c n (backCusp c n))

variable {P : Parameters}

/-- A multiple of a vector is sent to a non-negative multiple of the image. -/
theorem transverse_smul (c : Fin 2) (s : ℂ) (v : Fin 2 → ℂ) :
    P.transverse c (s • v) = (Complex.normSq s : ℂ) * P.transverse c v := by
  simp [transverse, Complex.normSq_eq_conj_mul_self]
  ring

/-- Glued cusps of consecutive places have proportional vectors. -/
theorem exists_placeVector_eq (hP : P.IsRiley) {c : Fin 2} {n : Fin 6} {k k' : Fin 4}
    (h : Corresponds c n k k') :
    ∃ s : ℂ, s ≠ 0 ∧ P.placeVector c (n + 1) k' = s • P.placeVector c n k := by
  have htile : ∀ m, cycleTile m = 0 ∧ cycleTile (m + 1) = 1 ∨
      cycleTile m = 1 ∧ cycleTile (m + 1) = 0 := by decide
  have hrel := cycleRelator_pairing hP c
  rcases htile n with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · simp only [Corresponds, if_pos h0] at h
    obtain ⟨hk, rfl⟩ := h
    refine ⟨(P.factor (crossing c n) k)⁻¹, inv_ne_zero (hP.factor_ne_zero _ _), ?_⟩
    rw [placeVector, placeVector, h0, h1, cycleElt_step hrel h0 (Or.inl ⟨rfl, rfl⟩),
      eq_inv_smul_iff₀ (hP.factor_ne_zero _ _), Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_smul, ← hP.pairing_mulVec _ _ hk, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ (((P.pairing (crossing c n))⁻¹ : SL(2, ℂ)).1),
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mulVec]
  · have h1' : cycleTile n ≠ 0 := by rw [h1]; decide
    simp only [Corresponds, if_neg h1'] at h
    obtain ⟨hk, rfl⟩ := h
    refine ⟨P.factor (crossing c n) k', hP.factor_ne_zero _ _, ?_⟩
    rw [placeVector, placeVector, h0, h1, ← Matrix.mulVec_smul, ← hP.pairing_mulVec _ _ hk,
      cycleElt_step hrel h0 (Or.inr ⟨rfl, rfl⟩), Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (((P.pairing (crossing c n))⁻¹ : SL(2, ℂ)).1),
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mulVec]

/-- The ends of the edge keep their places round the cycle. -/
theorem exists_placeVector_edge (hP : P.IsRiley) (c : Fin 2) (n : Fin 6) :
    (∃ s : ℂ, P.placeVector c n (cycleEdge c n).1 = s • ![1, 0]) ∧
      ∃ s : ℂ, P.placeVector c n (cycleEdge c n).2 = s • ![P.edgeEnd c, 1] := by
  have hzero : ∀ k : Fin 4, k ≠ 0 → P.cusp 0 k = ![P.cusp 0 k 0, 1] := fun k hk => by
    fin_cases k
    · exact absurd rfl hk
    all_goals simp [cusp]
  have step : ∀ m, ((∃ s : ℂ, P.placeVector c m (cycleEdge c m).1 = s • ![1, 0]) ∧
      ∃ s : ℂ, P.placeVector c m (cycleEdge c m).2 = s • ![P.edgeEnd c, 1]) →
      (∃ s : ℂ, P.placeVector c (m + 1) (cycleEdge c (m + 1)).1 = s • ![1, 0]) ∧
        ∃ s : ℂ, P.placeVector c (m + 1) (cycleEdge c (m + 1)).2 = s • ![P.edgeEnd c, 1] := by
    rintro m ⟨⟨s, hs⟩, t, ht⟩
    obtain ⟨h1, h2, -⟩ := corresponds_spec c m
    obtain ⟨s', -, hs'⟩ := exists_placeVector_eq hP h1
    obtain ⟨t', -, ht'⟩ := exists_placeVector_eq hP h2
    exact ⟨⟨s' * s, by rw [hs', hs, smul_smul]⟩, t' * t, by rw [ht', ht, smul_smul]⟩
  have base : (∃ s : ℂ, P.placeVector c 0 (cycleEdge c 0).1 = s • ![1, 0]) ∧
      ∃ s : ℂ, P.placeVector c 0 (cycleEdge c 0).2 = s • ![P.edgeEnd c, 1] := by
    obtain ⟨h1, h2⟩ := cycleEdge_zero c
    refine ⟨⟨1, ?_⟩, 1, ?_⟩
    · simp [placeVector, cycleElt, cycleTile, h1, cusp]
    · rw [one_smul, edgeEnd, ← hzero _ h2]
      simp [placeVector, cycleElt, cycleTile]
  fin_cases n
  exacts [base, step 0 base, step 1 (step 0 base), step 2 (step 1 (step 0 base)),
    step 3 (step 2 (step 1 (step 0 base))), step 4 (step 3 (step 2 (step 1 (step 0 base))))]

/-- The ends of the edge are sent to zero. -/
theorem transverse_edge (hP : P.IsRiley) (c : Fin 2) (n : Fin 6) :
    P.transverse c (P.placeVector c n (cycleEdge c n).1) = 0 ∧
      P.transverse c (P.placeVector c n (cycleEdge c n).2) = 0 := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ := exists_placeVector_edge hP c n
  rw [hs, ht, transverse_smul, transverse_smul]
  simp [transverse]

/-- The front cusp of a place is sent to a positive multiple of the next ray. -/
theorem exists_transverse_front (hP : P.IsRiley) (c : Fin 2) (n : Fin 6) :
    ∃ r : ℝ, 0 < r ∧ P.transverse c (P.placeVector c n (frontCusp c n)) = r * P.ray c (n + 1) := by
  obtain ⟨s, hs, h⟩ := exists_placeVector_eq hP (corresponds_spec c n).2.2
  refine ⟨(Complex.normSq s)⁻¹, inv_pos.2 (Complex.normSq_pos.2 hs), ?_⟩
  rw [ray, h, transverse_smul, Complex.ofReal_inv, inv_mul_cancel_left₀]
  exact_mod_cast (Complex.normSq_pos.2 hs).ne'

/-- The shape by whose argument the sector of a place turns. -/
def turn (P : Parameters) : Fin 2 → Fin 6 → ℂ :=
  let z := P.firstShape
  let w := P.secondShape
  ![![1 - z⁻¹, w, z, 1 - w⁻¹, z, w],
    ![(1 - z)⁻¹, 1 - w⁻¹, (1 - z)⁻¹, (1 - w)⁻¹, 1 - z⁻¹, (1 - w)⁻¹]]

/-- At each place the turn is the cross ratio of the four cusps, seen along the edge. -/
theorem vecDet_cusp_eq (hP : P.IsRiley) (h1 : P.secondShape ≠ 1) (c : Fin 2) (n : Fin 6) :
    let v := P.cusp (cycleTile n)
    let e := cycleEdge c n
    vecDet (v (frontCusp c n)) (v e.2) * vecDet (v e.1) (v (backCusp c n)) =
      P.turn c n *
        (vecDet (v (backCusp c n)) (v e.2) * vecDet (v e.1) (v (frontCusp c n))) := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_ne_zero
  have hr := hP.root_sq
  have h0 := hP.secondShape_ne_zero
  rw [secondShape] at h0 h1
  rw [coefficient] at hr
  fin_cases c <;> fin_cases n <;>
    simp [turn, cusp, originImage, cycleTile, cycleEdge, backCusp, frontCusp, oppositeCusp,
      crossing, vecDet, firstShape, secondShape] <;>
    field_simp <;> grind

namespace IsPositive

variable (hP : P.IsPositive)
include hP

/-- The second shape is not one. -/
theorem secondShape_ne_one : P.secondShape ≠ 1 := fun h =>
  hP.im_secondShape_pos.ne' (by simp [h])

/-- The turns lie in the upper half plane. -/
theorem im_turn_pos (c : Fin 2) (n : Fin 6) : 0 < (P.turn c n).im := by
  have hz := hP.im_firstShape_pos
  have hw := hP.im_secondShape_pos
  have hinv : ∀ {x : ℂ}, 0 < x.im → 0 < (1 - x)⁻¹.im ∧ 0 < (1 - x⁻¹).im := fun {x} hx => by
    have h1 : (1 : ℂ) - x ≠ 0 := fun h => hx.ne' (by rw [← sub_eq_zero.1 h, Complex.one_im])
    have h0 : x ≠ 0 := fun h => hx.ne' (by simp [h])
    constructor
    · simpa [Complex.inv_im] using div_pos hx (Complex.normSq_pos.2 h1)
    · simpa [Complex.inv_im, neg_div] using div_pos hx (Complex.normSq_pos.2 h0)
  fin_cases c <;> fin_cases n <;> simp only [turn, Matrix.cons_val'] <;>
    first | exact hz | exact hw | exact (hinv hz).1 | exact (hinv hz).2 | exact (hinv hw).1 |
      exact (hinv hw).2

/-- The next ray is a positive multiple of the ray turned by the turn. -/
theorem ray_step (c : Fin 2) (n : Fin 6) :
    ∃ r : ℝ, 0 < r ∧ P.ray c (n + 1) = r * P.turn c n * P.ray c n ∧ P.ray c n ≠ 0 := by
  obtain ⟨⟨s, hs⟩, t, ht⟩ := exists_placeVector_edge hP.toIsRiley c n
  set g := cycleElt P.pairing c n
  set v := P.cusp (cycleTile n)
  set e := cycleEdge c n
  have hdet : ∀ {k l : Fin 4}, k ≠ l → vecDet (v k) (v l) ≠ 0 := fun hkl h =>
    hP.cusp_independent (cycleTile n) hkl (sub_eq_zero.1 h)
  have key : ∀ k, conj s * t * P.transverse c (P.placeVector c n k) =
      vecDet (v k) (v e.2) * conj (vecDet (v e.1) (v k)) := fun k => by
    rw [← IdealGluing.vecDet_mulVec g, ← IdealGluing.vecDet_mulVec g (v e.1)]
    change _ = vecDet (P.placeVector c n k) (P.placeVector c n e.2) *
      conj (vecDet (P.placeVector c n e.1) (P.placeVector c n k))
    rw [hs, ht]
    simp [vecDet, transverse]
    ring
  obtain ⟨d1, d2, d3, d4, d5⟩ := cusp_distinct c n
  obtain ⟨r, hr, hfront⟩ := exists_transverse_front hP.toIsRiley c n
  set F := frontCusp c n
  set B := backCusp c n
  have hkb := key B
  have hkf := key F
  rw [hfront] at hkf
  rw [← ray] at hkb
  have hb0 : P.ray c n ≠ 0 := fun h => by
    rw [h, mul_zero] at hkb
    exact mul_ne_zero (hdet (Ne.symm d3)) ((map_ne_zero _).2 (hdet d1)) hkb.symm
  have hst : conj s * t ≠ 0 := fun h => by
    rw [h, zero_mul] at hkb
    exact mul_ne_zero (hdet (Ne.symm d3)) ((map_ne_zero _).2 (hdet d1)) hkb.symm
  have hturn := vecDet_cusp_eq hP.toIsRiley hP.secondShape_ne_one c n
  have hF : vecDet (v e.1) (v F) ≠ 0 := hdet d2
  have hB : vecDet (v e.1) (v B) ≠ 0 := hdet d1
  refine ⟨Complex.normSq (vecDet (v e.1) (v F)) / (r * Complex.normSq (vecDet (v e.1) (v B))),
    div_pos (Complex.normSq_pos.2 hF) (mul_pos hr (Complex.normSq_pos.2 hB)), ?_, hb0⟩
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hB' := (map_ne_zero (starRingEnd ℂ)).2 hB
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
  refine mul_left_cancel₀ hst ?_
  field_simp
  linear_combination (vecDet (v e.1) (v B) * conj (vecDet (v e.1) (v B))) * hkf -
    (P.turn c n * vecDet (v e.1) (v F) * conj (vecDet (v e.1) (v F))) * hkb +
    (conj (vecDet (v e.1) (v F)) * conj (vecDet (v e.1) (v B))) * hturn

/-- The rays turn anticlockwise. -/
theorem ray_turn (c : Fin 2) (n : Fin 6) : 0 < (P.ray c (n + 1) / P.ray c n).im := by
  obtain ⟨r, hr, h, h0⟩ := hP.ray_step c n
  rw [h, mul_div_cancel_right₀ _ h0, Complex.im_ofReal_mul]
  exact mul_pos hr (hP.im_turn_pos c n)

/-- The rays turn anticlockwise, as products with conjugates. -/
theorem im_conj_ray_mul_pos (c : Fin 2) (n : Fin 6) :
    0 < (conj (P.ray c n) * P.ray c (n + 1)).im := by
  obtain ⟨r, hr, h, h0⟩ := hP.ray_step c n
  rw [h, show conj (P.ray c n) * (r * P.turn c n * P.ray c n) =
    ((r * Complex.normSq (P.ray c n) : ℝ) : ℂ) * P.turn c n by
      push_cast; rw [Complex.normSq_eq_conj_mul_self]; ring, Complex.im_ofReal_mul]
  exact mul_pos (mul_pos hr (Complex.normSq_pos.2 h0)) (hP.im_turn_pos c n)

/-- The rays make one full turn. -/
theorem sum_arg_ray (c : Fin 2) :
    ∑ n, (P.ray c (n + 1) / P.ray c n).arg = 2 * Real.pi := by
  have harg : ∀ n, (P.ray c (n + 1) / P.ray c n).arg = (P.turn c n).arg := fun n => by
    obtain ⟨r, hr, h, h0⟩ := hP.ray_step c n
    rw [h, mul_div_cancel_right₀ _ h0, Complex.arg_real_mul _ hr]
  simp only [harg]
  set a := fun n => (P.turn c n).arg
  have ha : ∀ n, a n ∈ Ioo 0 Real.pi := fun n => IdealGluing.arg_mem_Ioo (hP.im_turn_pos c n)
  -- two turns whose product is in the upper half plane turn less than a half turn together
  have hpair : ∀ n m, 0 < (P.turn c n * P.turn c m).im → a n + a m < Real.pi := fun n m h => by
    by_contra hge
    obtain ⟨h1, h2⟩ := ha n
    obtain ⟨h3, h4⟩ := ha m
    have hsin : Real.sin (a n + a m) ≤ 0 := by
      rw [← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [not_lt.1 hge]) (by linarith)
    rw [← Complex.norm_mul_exp_arg_mul_I (P.turn c n),
      ← Complex.norm_mul_exp_arg_mul_I (P.turn c m), mul_mul_mul_comm, ← Complex.exp_add,
      ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im] at h
    exact h.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsin)
  have hz := hP.im_firstShape_pos
  have hw := hP.im_secondShape_pos
  have hz0 : P.firstShape ≠ 0 := fun h => hz.ne' (by simp [h])
  have hw0 : P.secondShape ≠ 0 := fun h => hw.ne' (by simp [h])
  have hz1 : 1 - P.firstShape ≠ 0 := fun h => hz.ne' (by
    rw [← sub_eq_zero.1 h, Complex.one_im])
  have hw1 : 1 - P.secondShape ≠ 0 := sub_ne_zero.2 hP.secondShape_ne_one.symm
  have hlt : ∑ n, a n < 4 * Real.pi := by
    simp only [Fin.sum_univ_six]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · have h1 := hpair 2 0 (by
        simp [turn, mul_sub, mul_inv_cancel₀ hz0, hz])
      have h2 := hpair 1 3 (by
        simp [turn, mul_sub, mul_inv_cancel₀ hw0, hw])
      linarith [(ha 4).2, (ha 5).2]
    · have h1 := hpair 0 4 (by
        rw [show P.turn 1 0 * P.turn 1 4 = -P.firstShape⁻¹ by
          simp [turn]; field_simp; ring]
        simpa [Complex.inv_im, neg_div] using div_pos hz (Complex.normSq_pos.2 hz0))
      have h2 := hpair 3 1 (by
        rw [show P.turn 1 3 * P.turn 1 1 = -P.secondShape⁻¹ by
          simp [turn]; field_simp; ring]
        simpa [Complex.inv_im, neg_div] using div_pos hw (Complex.normSq_pos.2 hw0))
      linarith [(ha 2).2, (ha 5).2]
  have hprod : ∏ n, P.turn c n = 1 := by
    have h := hP.shape_equation
    fin_cases c <;> simp [turn, Fin.prod_univ_six] <;> field_simp at h ⊢ <;> grind
  have hexp : Complex.exp ((∑ n, a n : ℝ) * Complex.I) = 1 := by
    have h : ∏ n, (‖P.turn c n‖ : ℂ) * Complex.exp (a n * Complex.I) = 1 := by
      simpa only [a, Complex.norm_mul_exp_arg_mul_I] using hprod
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_prod, ← norm_prod, hprod, norm_one, Complex.ofReal_one, one_mul] at h
    exact h
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 hexp
  have hk' : ∑ n, a n = k * (2 * Real.pi) := by simpa using congrArg Complex.im hk
  have hpos : 0 < ∑ n, a n := Finset.sum_pos (fun n _ => (ha n).1) Finset.univ_nonempty
  have hk0 : 0 < k := by
    have : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hk2 : k < 2 := by
    have : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  show ∑ n, a n = _
  rw [hk', show k = 1 by omega, Int.cast_one, one_mul]

/-- The sectors of two places that are not neighbours meet only in zero. -/
theorem eq_zero_of_sector_overlap {c : Fin 2} {n m : Fin 6} (h1 : m ≠ n) (h2 : m ≠ n + 1)
    (h3 : n ≠ m + 1) {α β α' β' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (heq : (α : ℂ) * P.ray c n + β * P.ray c (n + 1) =
      α' * P.ray c m + β' * P.ray c (m + 1)) : α = 0 ∧ β = 0 := by
  set e : ℕ → ℂ := fun t => P.ray c (Fin.ofNat 6 t)
  have he : ∀ t : Fin 6, e t.val = P.ray c t ∧ e (t.val + 1) = P.ray c (t + 1) := fun t => by
    refine ⟨congrArg (P.ray c) (Fin.ext (Nat.mod_eq_of_lt t.isLt)),
      congrArg (P.ray c) (Fin.ext ?_)⟩
    simp [Fin.val_add]
  have hturn : ∀ t < 6, 0 < (e (t + 1) / e t).im := fun t ht => by
    obtain ⟨e1, e2⟩ := he ⟨t, ht⟩
    rw [e1, e2]
    exact hP.ray_turn c _
  have hsum : IdealGluing.turned e 6 = 2 * Real.pi := by
    rw [← hP.sum_arg_ray c, IdealGluing.turned, Finset.sum_range fun t => (e (t + 1) / e t).arg]
    exact Finset.sum_congr rfl fun t _ => by rw [(he t).1, (he t).2]
  by_contra hne
  have hne' : (α : ℂ) * P.ray c n + β * P.ray c (n + 1) ≠ 0 := fun h0 => hne <| by
    obtain ⟨r, hr, hrr, hn0⟩ := hP.ray_step c n
    rw [hrr] at h0
    have h := congrArg Complex.im (mul_right_cancel₀ hn0
      (show ((α : ℂ) + β * (r * P.turn c n)) * P.ray c n = 0 * P.ray c n by
        rw [zero_mul, ← h0]; ring))
    have h' := congrArg Complex.re (mul_right_cancel₀ hn0
      (show ((α : ℂ) + β * (r * P.turn c n)) * P.ray c n = 0 * P.ray c n by
        rw [zero_mul, ← h0]; ring))
    simp at h h'
    obtain rfl : β = 0 := by
      rcases h with h | h | h
      exacts [h, absurd h hr.ne', absurd h (hP.im_turn_pos c n).ne']
    simpa using h'
  have hv : n.val ≠ m.val := fun h => h1 (Fin.ext h.symm)
  rcases hv.lt_or_gt with hlt | hlt
  · have := IdealGluing.sector_overlap_of_pos hturn hsum hlt m.isLt hα hβ hα' hβ'
      (by simpa only [(he n).1, (he n).2, (he m).1, (he m).2] using heq)
      (by simpa only [(he n).1, (he n).2] using hne')
    revert h2 h3 this
    fin_cases n <;> fin_cases m <;> simp
  · have := IdealGluing.sector_overlap_of_pos hturn hsum hlt n.isLt hα' hβ' hα hβ
      (by simpa only [(he n).1, (he n).2, (he m).1, (he m).2] using heq.symm)
      (by simpa only [(he m).1, (he m).2, ← heq] using hne')
    revert h2 h3 this
    fin_cases n <;> fin_cases m <;> simp

end IsPositive

end Canon.UpperHalfSpace3.FigureEight.Parameters

end
