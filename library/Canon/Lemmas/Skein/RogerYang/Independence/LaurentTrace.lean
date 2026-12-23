/-
Traces of framed representations as Laurent polynomials in the determinants along edges.
-/
import Canon.FareySet.IdealTriangulation
import Canon.Lemmas.CharacterVariety.TraceCoordinates
import Canon.Lemmas.FareySet.CornerInduction
import Canon.Lemmas.FareySet.LiftedCusp

/-!
# The Laurent phenomenon for framed representations

A representation in `SL₂(ℂ)` of the deck group of an ideal triangulation is framed by a vector at
every cusp when it moves the vectors as the deck transformations move the cusps, up to given
signs, and the two vectors along every edge are independent.  Across a side of a face the Plücker
relation expresses the new vector by the old ones, so all determinants of pairs of vectors, all
traces and all invariant regular functions are Laurent polynomials in the determinants of one lift
of each edge, the same for all framed representations.  An invariant function that vanishes at
framed representations whose edge determinants fill a product of infinite sets therefore vanishes
at every framed representation.

## Main statements

* `Skein.RogerYang.isEdgeLaurent_det`: the determinants.
* `Skein.RogerYang.isEdgeLaurent_trace`: the traces.
* `Skein.RogerYang.apply_eq_zero_of_isFramed`: the vanishing.
-/

open FareySet FareySet.IdealTriangulation Filter Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein.RogerYang

/-- The determinant of two vectors of the plane. -/
def cuspDet (u w : Fin 2 → ℂ) : ℂ :=
  u 0 * w 1 - u 1 * w 0

variable {S E G C K : Type*} [TopologicalSpace S] [TopologicalSpace E] [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

/-- The representation `r` moves the vectors `v` as the deck transformations move the cusps, with
the signs `ε`, and the vectors along the edges are independent. -/
structure IsFramed (T : IdealTriangulation G p cusp K) (ε : G → C → ℂ)
    (r : G →* SL(2, ℂ)) (v : C → Fin 2 → ℂ) : Prop where
  /-- The matrices move the vectors. -/
  mulVec_eq : ∀ a c, (r a).1 *ᵥ v c = ε a c • v (a • c)
  /-- The vectors along edges are independent. -/
  det_ne_zero : ∀ c d, T.IsEdge s(c, d) → cuspDet (v c) (v d) ≠ 0

/-- A chosen lift of an edge. -/
def edgeLift (T : IdealTriangulation G p cusp K) (e : K) : C × C :=
  (T.exists_label_eq e).choose.out

omit [TopologicalSpace S] [TopologicalSpace E] in
/-- The determinant of the images under a matrix of determinant one. -/
theorem det_mulVec_pair (M : SL(2, ℂ)) (u w : Fin 2 → ℂ) :
    cuspDet (M.1 *ᵥ u) (M.1 *ᵥ w) = cuspDet u w := by
  have h : M.1.det = 1 := M.2
  rw [det_fin_two] at h
  simp only [cuspDet, mulVec, dotProduct,
    Fin.sum_univ_two]
  linear_combination (u 0 * w 1 - u 1 * w 0) * h

omit [TopologicalSpace S] [TopologicalSpace E] in
/-- The trace of a matrix from the images of two vectors. -/
theorem trace_mul_det_pair (M : Matrix (Fin 2) (Fin 2) ℂ) (u w : Fin 2 → ℂ) :
    M.trace * cuspDet u w = cuspDet (M *ᵥ u) w + cuspDet u (M *ᵥ w) := by
  simp only [trace_fin_two, cuspDet, mulVec,
    dotProduct, Fin.sum_univ_two]
  ring

variable [Fintype K] {T : IdealTriangulation G p cusp K} {ε : G → C → ℂ}
  {r : G →* SL(2, ℂ)} {v : C → Fin 2 → ℂ}

/-- The determinants of the chosen lifts of the edges. -/
def edgeDet (T : IdealTriangulation G p cusp K) (v : C → Fin 2 → ℂ) (e : K) : ℂ :=
  cuspDet (v (edgeLift T e).1) (v (edgeLift T e).2)

omit [Fintype K] in
/-- The chosen lift is a lift. -/
theorem label_edgeLift (T : IdealTriangulation G p cusp K) (e : K) :
    T.label s((edgeLift T e).1, (edgeLift T e).2) = some e := by
  have h := (T.exists_label_eq e).choose_spec
  rwa [← Quot.out_eq (T.exists_label_eq e).choose] at h

omit [Fintype K] in
/-- The determinants of the chosen lifts do not vanish. -/
theorem IsFramed.edgeDet_ne_zero (h : IsFramed T ε r v) (e : K) : edgeDet T v e ≠ 0 :=
  h.det_ne_zero _ _ (by rw [IsEdge, label_edgeLift]; rfl)

/-- A function of representations and vectors that on framed ones is a polynomial in the
determinants of the chosen lifts of the edges divided by a monomial, always the same. -/
def IsEdgeLaurent (T : IdealTriangulation G p cusp K) (ε : G → C → ℂ)
    (f : (G →* SL(2, ℂ)) → (C → Fin 2 → ℂ) → ℂ) : Prop :=
  ∃ (m : K → ℕ) (P : MvPolynomial K ℂ), ∀ r v, IsFramed T ε r v →
    f r v * ∏ e, edgeDet T v e ^ m e = MvPolynomial.eval (edgeDet T v) P

namespace IsEdgeLaurent

variable {f f' : (G →* SL(2, ℂ)) → (C → Fin 2 → ℂ) → ℂ}

/-- Constants. -/
theorem const (z : ℂ) : IsEdgeLaurent T ε fun _ _ => z :=
  ⟨0, MvPolynomial.C z, fun r v _ => by simp⟩

/-- Only the values at framed representations matter. -/
theorem congr (hf : IsEdgeLaurent T ε f) (h : ∀ r v, IsFramed T ε r v → f r v = f' r v) :
    IsEdgeLaurent T ε f' := by
  obtain ⟨m, P, hP⟩ := hf
  exact ⟨m, P, fun r v hrv => by rw [← h r v hrv, hP r v hrv]⟩

/-- Sums. -/
theorem add (hf : IsEdgeLaurent T ε f) (hf' : IsEdgeLaurent T ε f') :
    IsEdgeLaurent T ε fun r v => f r v + f' r v := by
  obtain ⟨m, P, hP⟩ := hf
  obtain ⟨m', P', hP'⟩ := hf'
  refine ⟨m + m', P * (∏ e, MvPolynomial.X e ^ m' e) + P' * ∏ e, MvPolynomial.X e ^ m e,
    fun r v hrv => ?_⟩
  simp only [map_add, map_mul, map_prod, map_pow, MvPolynomial.eval_X, ← hP r v hrv,
    ← hP' r v hrv, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- Products. -/
theorem mul (hf : IsEdgeLaurent T ε f) (hf' : IsEdgeLaurent T ε f') :
    IsEdgeLaurent T ε fun r v => f r v * f' r v := by
  obtain ⟨m, P, hP⟩ := hf
  obtain ⟨m', P', hP'⟩ := hf'
  refine ⟨m + m', P * P', fun r v hrv => ?_⟩
  simp only [map_mul, ← hP r v hrv, ← hP' r v hrv, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

/-- Differences. -/
theorem sub (hf : IsEdgeLaurent T ε f) (hf' : IsEdgeLaurent T ε f') :
    IsEdgeLaurent T ε fun r v => f r v - f' r v :=
  (hf.add ((const (-1)).mul hf')).congr fun r v _ => by ring

end IsEdgeLaurent

variable (hε : ∀ a c, ε a c * ε a c = 1)
include hε

omit [Fintype K] [CircularOrder C] in
/-- The determinant of the vectors of two translates. -/
theorem det_smul_of_mulVec_eq (h : ∀ a c, (r a).1 *ᵥ v c = ε a c • v (a • c)) (a : G) (c d : C) :
    cuspDet (v (a • c)) (v (a • d)) = ε a c * ε a d * cuspDet (v c) (v d) := by
  have e := det_mulVec_pair (r a) (v c) (v d)
  simp only [h, cuspDet, Pi.smul_apply,
    smul_eq_mul] at e ⊢
  linear_combination (ε a c * ε a d) * e -
    (v (a • c) 0 * v (a • d) 1 - v (a • c) 1 * v (a • d) 0) * hε a c * ε a d * ε a d -
    (v (a • c) 0 * v (a • d) 1 - v (a • c) 1 * v (a • d) 0) * hε a d

/-- The determinant along a lift of an edge and its inverse. -/
theorem isEdgeLaurent_det_edge {a b : C} (hab : T.IsEdge s(a, b)) :
    IsEdgeLaurent T ε (fun _ v => cuspDet (v a) (v b)) ∧
      IsEdgeLaurent T ε fun _ v => (cuspDet (v a) (v b))⁻¹ := by
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 hab
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i (label_edgeLift T i) hi
  set q := edgeLift T i with hq
  obtain ⟨σ, hσ, key⟩ : ∃ σ : ℂ, σ * σ = 1 ∧
      ∀ r v, IsFramed T ε r v → cuspDet (v a) (v b) = σ * edgeDet T v i := by
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ε g q.1 * ε g q.2, by linear_combination hε g q.1 * ε g q.2 * ε g q.2 + hε g q.2,
        fun r v h => det_smul_of_mulVec_eq hε h.mulVec_eq g _ _⟩
    · refine ⟨-(ε g q.1 * ε g q.2),
        by linear_combination hε g q.1 * ε g q.2 * ε g q.2 + hε g q.2, fun r v h => ?_⟩
      rw [det_smul_of_mulVec_eq hε h.mulVec_eq g, edgeDet, ← hq]
      simp only [cuspDet]
      ring
  constructor
  · refine ⟨0, MvPolynomial.C σ * MvPolynomial.X i, fun r v h => ?_⟩
    simp [key r v h]
  · classical
    refine ⟨Pi.single i 1, MvPolynomial.C σ, fun r v h => ?_⟩
    dsimp only
    rw [key r v h, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
      (fun e _ he => by simp [he]), Pi.single_eq_same, pow_one, MvPolynomial.eval_C, mul_inv,
      mul_assoc, inv_mul_cancel₀ (h.edgeDet_ne_zero i), mul_one]
    exact inv_eq_of_mul_eq_one_right hσ

/-- **The determinants of the vectors are Laurent polynomials.** -/
theorem isEdgeLaurent_det (a b : C) : IsEdgeLaurent T ε fun _ v => cuspDet (v a) (v b) := by
  obtain ⟨a₀, -⟩ := T.exists_three
  obtain ⟨c₁, c₂, c₃, hB, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three a₀
  have hedge := fun {u w : C} (h : T.IsEdge s(u, w)) => isEdgeLaurent_det_edge hε h
  let P : C → Prop := fun d => IsEdgeLaurent T ε (fun _ v => cuspDet (v c₁) (v d)) ∧
    IsEdgeLaurent T ε fun _ v => cuspDet (v c₂) (v d)
  have hself : ∀ u : C, IsEdgeLaurent T ε fun _ v => cuspDet (v u) (v u) := fun u =>
    (IsEdgeLaurent.const 0).congr fun r v _ => by
      simp only [cuspDet]
      ring
  have key : ∀ {w x y : C}, IsCorner T.label w x y → P w ∧ P x ∧ P y := by
    intro w x y h
    refine forall_isCorner T hB (P := fun w x y => P w ∧ P x ∧ P y) ?_ ?_ ?_ h
    · exact ⟨⟨hself _, (hedge (T.isEdge_comm.1 hB.2.1)).1⟩, ⟨(hedge hB.2.1).1, hself _⟩,
        (hedge (T.isEdge_comm.1 hB.2.2.2)).1, (hedge hB.2.2.1).1⟩
    · exact fun w x y _ hP => ⟨hP.2.1, hP.2.2, hP.1⟩
    · intro w x y z hc hc' ⟨hw, hx, _⟩
      have hwx := hedge (T.isEdge_comm.1 hc'.2.1)
      have hwz := hedge hc'.2.2.1
      have hxz := hedge (T.isEdge_comm.1 hc'.2.2.2)
      have hz : ∀ c : C, IsEdgeLaurent T ε (fun _ v => cuspDet (v c) (v w)) →
          IsEdgeLaurent T ε (fun _ v => cuspDet (v c) (v x)) →
          IsEdgeLaurent T ε fun _ v => cuspDet (v c) (v z) := fun c hcw hcx => by
        refine (((hcx.mul hwz.1).sub (hcw.mul hxz.1)).mul hwx.2).congr fun r v h => ?_
        rw [← div_eq_mul_inv, div_eq_iff (h.det_ne_zero _ _ hc.2.1)]
        simp only [cuspDet]
        ring
      exact ⟨hx, hw, hz c₁ hw.1 hx.1, hz c₂ hw.2 hx.2⟩
  have hall : ∀ d, P d := fun d => by
    obtain ⟨x, y, z, hd, hxyz⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three d
    rcases hxyz with rfl | rfl | rfl
    exacts [(key hd).1, (key hd).2.1, (key hd).2.2]
  obtain ⟨ha1, ha2⟩ := hall a
  obtain ⟨hb1, hb2⟩ := hall b
  refine (((ha1.mul hb2).sub (hb1.mul ha2)).mul (hedge hB.2.1).2).congr fun r v h => ?_
  rw [← div_eq_mul_inv, div_eq_iff (h.det_ne_zero _ _ hB.2.1)]
  simp only [cuspDet]
  ring

/-- **The traces are Laurent polynomials.** -/
theorem isEdgeLaurent_trace (a : G) : IsEdgeLaurent T ε fun r _ => (r a).1.trace := by
  obtain ⟨a₀, -⟩ := T.exists_three
  obtain ⟨c₁, c₂, c₃, hB, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three a₀
  refine (((IsEdgeLaurent.const (ε a c₁)).mul (isEdgeLaurent_det hε (a • c₁) c₂)).add
    ((IsEdgeLaurent.const (ε a c₂)).mul (isEdgeLaurent_det hε c₁ (a • c₂))) |>.mul
      (isEdgeLaurent_det_edge hε hB.2.1).2).congr fun r v h => ?_
  rw [← div_eq_mul_inv, div_eq_iff (h.det_ne_zero _ _ hB.2.1), trace_mul_det_pair, h.mulVec_eq,
    h.mulVec_eq]
  simp only [cuspDet, Pi.smul_apply, smul_eq_mul]
  ring

/-- Invariant regular functions are Laurent polynomials. -/
theorem isEdgeLaurent_of_mem_invariantRing {f : (G →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ CharacterVariety.invariantRing G) : IsEdgeLaurent T ε fun r _ => f r := by
  rw [CharacterVariety.invariantRing_eq_adjoin_character] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    exact isEdgeLaurent_trace hε a
  | algebraMap z => exact IsEdgeLaurent.const z
  | add f f' _ _ hf hf' => exact hf.add hf'
  | mul f f' _ _ hf hf' => exact hf.mul hf'

/-- **Vanishing.**  An invariant function that vanishes at framed representations with edge
determinants filling a product of infinite sets vanishes at every framed representation. -/
theorem apply_eq_zero_of_isFramed {f : (G →* SL(2, ℂ)) → ℂ}
    (hf : f ∈ CharacterVariety.invariantRing G) (Z : K → Set ℂ) (hZ : ∀ e, (Z e).Infinite)
    (h0 : ∀ z : K → ℂ, (∀ e, z e ∈ Z e) → ∃ r v, IsFramed T ε r v ∧ edgeDet T v = z ∧ f r = 0)
    (h : IsFramed T ε r v) : f r = 0 := by
  obtain ⟨m, P, hP⟩ := isEdgeLaurent_of_mem_invariantRing (T := T) hε hf
  have hP0 : P = 0 := MvPolynomial.funext_set Z hZ fun z hz => by
    obtain ⟨r', v', hfr, rfl, hr⟩ := h0 z fun e => hz e (Set.mem_univ e)
    rw [map_zero, ← hP r' v' hfr]
    dsimp only
    rw [hr, zero_mul]
  have := hP r v h
  rw [hP0, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right
    (Finset.prod_ne_zero_iff.2 fun e _ => pow_ne_zero _ (h.edgeDet_ne_zero e))

end Skein.RogerYang
