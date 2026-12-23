/-
An exhaustion of a block model.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelCharts

/-!
# The height into the cusps of a block model

The logarithm of the pairing with a null vector is `1`-Lipschitz.  Taken over the ideal edges of
the blocks it gives a function on the space without the cusps that is `1`-Lipschitz on each piece,
with compact sublevels.

## Main results

* `Hyperbolic.UpperHalfSpace.pairing_le_exp_dist_mul`.
* `FundamentalShadowLink.BlockModel.exists_exhaustion`.
-/

noncomputable section

open Matrix Set Topology Real
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron
open Hyperbolic.UpperHalfSpace (sheetVector sheetVector_self cosh_dist_eq_pairing)

namespace Hyperbolic.UpperHalfSpace

open _root_.UpperHalfSpace (minkowskiPairing)

/-- **Horospherical heights are Lipschitz**: the pairing with a null vector grows at most by the
exponential of the distance. -/
theorem pairing_le_exp_dist_mul {N : Fin 4 → ℝ} (hN : minkowskiPairing N N = 0)
    (X Y : UpperHalfSpace) (h : 0 ≤ minkowskiPairing (sheetVector X) N) :
    minkowskiPairing (sheetVector Y) N ≤ exp (dist X Y) * minkowskiPairing (sheetVector X) N := by
  set x := sheetVector X
  set y := sheetVector Y
  set d := dist X Y
  set φ := minkowskiPairing x N
  set A := minkowskiPairing y N - cosh d * φ with hA
  have hx : minkowskiPairing x x = 1 := sheetVector_self X
  have hy : minkowskiPairing y y = 1 := sheetVector_self Y
  have hxy : minkowskiPairing x y = cosh d := (cosh_dist_eq_pairing X Y).symm
  have hyx : minkowskiPairing y x = cosh d := by
    rw [_root_.UpperHalfSpace.minkowskiPairing_comm, hxy]
  have hNx : minkowskiPairing N x = φ := _root_.UpperHalfSpace.minkowskiPairing_comm _ _
  have hkey : ∀ t : ℝ, 2 * t * A ≤ sinh d ^ 2 + t ^ 2 * φ ^ 2 := fun t => by
    set e := y - cosh d • x + t • (N - φ • x) with he
    have hperp : minkowskiPairing e x = 0 := by
      rw [he]
      simp only [_root_.UpperHalfSpace.minkowskiPairing_add_left,
        _root_.UpperHalfSpace.minkowskiPairing_sub_left,
        _root_.UpperHalfSpace.minkowskiPairing_smul_left, hx, hyx, hNx]
      ring
    have hle : minkowskiPairing e e ≤ 0 := by
      rcases eq_or_ne e 0 with h0 | h0
      · simp [h0, minkowskiPairing]
      · exact (_root_.UpperHalfSpace.minkowskiPairing_self_neg h0 (hx.symm ▸ one_pos) hperp).le
    rw [he] at hle
    simp only [_root_.UpperHalfSpace.minkowskiPairing_add_left,
      _root_.UpperHalfSpace.minkowskiPairing_sub_left,
      _root_.UpperHalfSpace.minkowskiPairing_add_right,
      _root_.UpperHalfSpace.minkowskiPairing_sub_right,
      _root_.UpperHalfSpace.minkowskiPairing_smul_left,
      _root_.UpperHalfSpace.minkowskiPairing_smul_right, hx, hy, hxy, hyx, hN, hNx,
      _root_.UpperHalfSpace.minkowskiPairing_comm N y] at hle
    change 2 * t * (minkowskiPairing y N - cosh d * φ) ≤ _
    rw [sinh_sq]
    linarith
  have hsinh : 0 ≤ sinh d := sinh_nonneg_iff.2 dist_nonneg
  have hA' : A ≤ sinh d * φ := by
    rcases h.eq_or_lt with h0 | h0
    · by_contra hlt
      rw [← h0, mul_zero, not_le] at hlt
      have := hkey ((sinh d ^ 2 + 1) / (2 * A))
      rw [← h0, zero_pow two_ne_zero, mul_zero, add_zero] at this
      field_simp at this
      linarith
    · have := hkey (A / φ ^ 2)
      field_simp at this
      refine le_of_abs_le ?_
      rw [← abs_of_nonneg (mul_nonneg hsinh h0.le)]
      exact sq_le_sq.1 (by linarith)
  rw [← cosh_add_sinh]
  linarith

end Hyperbolic.UpperHalfSpace

namespace FundamentalShadowLink.BlockModel

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  (Y : D.BlockModel a)

/-- The coordinate at a truncation is at least one. -/
theorem one_le_faceCoord_of_trunc {v : Fin g} {X : Hyperbolic.UpperHalfSpace}
    (hX : X ∈ (Y.tet v).body) {i : Fin 4}
    (hi : ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i = 0) :
    1 ≤ (Y.tet v).faceCoord X i := by
  set u := (Y.tet v).faceCoord X
  set V := (Y.tet v).vertexGram
  set S := ∑ k ∈ Finset.univ.erase i, u k
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => (hX k).1
  have htot : ∑ k, u k = u i + S := (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have h := Y.nearRegular v
  have hrow : V i i * u i + 24 / 100 * S ≤ 0 := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hi
    rw [Finset.mul_sum]
    have : ∑ k ∈ Finset.univ.erase i, 24 / 100 * u k ≤ ∑ k ∈ Finset.univ.erase i, V i k * u k :=
      Finset.sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_right (h.off (Finset.ne_of_mem_erase hk).symm).1 (hX k).1
    linarith
  have hwle : ∀ k, (V *ᵥ u) k ≤ 26 / 100 * (u i + S) := fun k => by
    rw [← htot, Finset.mul_sum, mulVec, dotProduct]
    refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (hX l).1
    rcases eq_or_ne k l with rfl | hkl
    exacts [by linarith [(h.diag k).2], (h.off hkl).2]
  have hq : 1 ≤ S * (26 / 100 * (u i + S)) := by
    rw [← (Y.tet v).faceCoord_quadratic X, dotProduct,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, mul_zero, zero_add, Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hwle k) (hX k).1
  have hle : S ≤ 13 / 12 * u i := by
    have := mul_le_mul_of_nonneg_right (h.diag i).1 (hX i).1
    linarith
  nlinarith [(hX i).1, mul_le_mul hle (add_le_add (le_refl (u i)) hle)
    (add_nonneg (hX i).1 hS) (by linarith [(hX i).1])]

/-- The height of a point over the edge between the faces `e 0`, `e 1`, where that edge is ideal. -/
def edgeHeight (v : Fin g) (e : Equiv.Perm (Fin 4)) (X : Hyperbolic.UpperHalfSpace) : ℝ :=
  open Classical in if a (D.strand v (strandBetween (e 2) (e 3))) = 0 then
    max 0 (-log ((Y.tet v).faceCoord X (e 0) + (Y.tet v).faceCoord X (e 1))) else 0

/-- The height of a point of a block into the cusps. -/
def height (v : Fin g) (X : Hyperbolic.UpperHalfSpace) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun e => Y.edgeHeight v e X

/-- Off the cusps the coordinates at an ideal edge do not both vanish. -/
theorem faceCoord_add_pos {v : Fin g} {e : Equiv.Perm (Fin 4)}
    (h0 : a (D.strand v (strandBetween (e 2) (e 3))) = 0) (X : (Y.tet v).body) :
    0 < (Y.tet v).faceCoord X.1 (e 0) + (Y.tet v).faceCoord X.1 (e 1) := by
  refine (add_nonneg (X.2 _).1 (X.2 _).1).lt_of_ne fun h => ?_
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (X.2 _).1 (X.2 _).1).1 h.symm
  refine (Y.block v X).2 ((D.mk_mem_cusps_iff a v _ false).2
    ⟨e 2, e 3, e.injective.ne (by decide), fun k hk2 hk3 => ?_, h0⟩)
  obtain ⟨k, rfl⟩ := e.surjective k
  fin_cases k
  exacts [(Y.block_eq_zero v X _).2 h1, (Y.block_eq_zero v X _).2 h2, absurd rfl hk2,
    absurd rfl hk3]

/-- The height is `1`-Lipschitz on a piece. -/
theorem abs_height_sub_le (v : Fin g) (X Z : (Y.tet v).body) :
    |Y.height v X.1 - Y.height v Z.1| ≤ dist X Z := by
  suffices h : ∀ P Q : (Y.tet v).body, Y.height v P.1 ≤ Y.height v Q.1 + dist P Q by
    rw [abs_le]
    constructor <;> linarith [h X Z, h Z X, dist_comm X Z]
  intro P Q
  refine Finset.sup'_le _ _ fun e _ => ?_
  refine le_trans ?_ (add_le_add_left
    (Finset.le_sup' (fun e => Y.edgeHeight v e Q.1) (Finset.mem_univ e)) _)
  simp only [edgeHeight]
  split_ifs with h0
  swap
  · linarith [dist_nonneg (x := P) (y := Q)]
  have hP := Y.faceCoord_add_pos h0 P
  have hQ := Y.faceCoord_add_pos h0 Q
  have hN : minkowskiPairing ((Y.tet v).unitNormal (e 0) + (Y.tet v).unitNormal (e 1))
      ((Y.tet v).unitNormal (e 0) + (Y.tet v).unitNormal (e 1)) = 0 := by
    have h1 := Y.pairing_unitNormal_eq v e
    rw [h0, abs_zero, mul_zero, cos_zero] at h1
    simp only [minkowskiPairing_add_left, minkowskiPairing_add_right, h1,
      minkowskiPairing_comm ((Y.tet v).unitNormal (e 1)) ((Y.tet v).unitNormal (e 0)),
      (Y.tet v).minkowskiPairing_unitNormal, gramMatrix, of_apply, if_pos]
    norm_num
  have hu : ∀ Z, minkowskiPairing (sheetVector Z)
      ((Y.tet v).unitNormal (e 0) + (Y.tet v).unitNormal (e 1)) =
      (Y.tet v).faceCoord Z (e 0) + (Y.tet v).faceCoord Z (e 1) :=
    fun Z => minkowskiPairing_add_right _ _ _
  have hle := Hyperbolic.UpperHalfSpace.pairing_le_exp_dist_mul hN P.1 Q.1 (by rw [hu]; exact hP.le)
  rw [hu, hu] at hle
  have := log_le_log hQ hle
  rw [log_mul (exp_pos _).ne' hP.ne', log_exp, ← Subtype.dist_eq] at this
  have := le_max_left 0 (-log ((Y.tet v).faceCoord Q.1 (e 0) + (Y.tet v).faceCoord Q.1 (e 1)))
  have := le_max_right 0 (-log ((Y.tet v).faceCoord Q.1 (e 0) + (Y.tet v).faceCoord Q.1 (e 1)))
  refine max_le ?_ ?_ <;> linarith [dist_nonneg (x := P) (y := Q)]

/-- The height is unchanged across a triangle. -/
theorem height_across {v : Fin g} {i : Fin 4} (X : (Y.tet v).body)
    (hw : ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X.1) i = 0) :
    Y.height (D.partner (v, i)).1 (Y.across v i X.1) = Y.height v X.1 := by
  set w := (D.partner (v, i)).1
  set γ := D.gluing (v, i) with hγ
  set Z := Y.across v i X.1
  have hZ : Z ∈ (Y.tet w).body := Y.across_mem v i X.1 X.2 hw
  have hwZ : ((Y.tet w).vertexGram *ᵥ (Y.tet w).faceCoord Z) (γ i) = 0 := by
    have := Y.across_trunc v i X.1
    rw [hw, zero_div, neg_zero, div_eq_zero_iff] at this
    exact this.resolve_right (Real.sqrt_pos.2
      (neg_pos.2 ((Y.tet _).minkowskiPairing_dualVertex_self_neg _))).ne'
  have hcomm : ∀ p q : Fin 4, strandBetween p q = strandBetween q p := by decide
  have hterm : ∀ e : Equiv.Perm (Fin 4), Y.edgeHeight w (γ * e) Z = Y.edgeHeight v e X.1 := by
    intro e
    by_cases hi : i = e 0 ∨ i = e 1
    · have hone := Y.one_le_faceCoord_of_trunc X.2 hw
      have hone' := Y.one_le_faceCoord_of_trunc hZ hwZ
      have h1 : 0 ≤ log ((Y.tet v).faceCoord X.1 (e 0) + (Y.tet v).faceCoord X.1 (e 1)) := by
        refine log_nonneg ?_
        rcases hi with rfl | rfl <;> linarith [(X.2 (e 0)).1, (X.2 (e 1)).1]
      have h2 : 0 ≤ log ((Y.tet w).faceCoord Z (γ (e 0)) + (Y.tet w).faceCoord Z (γ (e 1))) := by
        refine log_nonneg ?_
        rcases hi with rfl | rfl <;> linarith [(hZ (γ (e 0))).1, (hZ (γ (e 1))).1]
      have hz : ∀ (v' : Fin g) (e' : Equiv.Perm (Fin 4)) (Z' : Hyperbolic.UpperHalfSpace),
          0 ≤ log ((Y.tet v').faceCoord Z' (e' 0) + (Y.tet v').faceCoord Z' (e' 1)) →
          Y.edgeHeight v' e' Z' = 0 := fun v' e' Z' h => by
        simp only [edgeHeight]
        split_ifs
        exacts [max_eq_left (by linarith), rfl]
      rw [hz w (γ * e) Z h2, hz v e X.1 h1]
    · push Not at hi
      simp only [edgeHeight, Equiv.Perm.mul_apply]
      rw [Y.across_coord v i X.1 _ (Ne.symm hi.1), Y.across_coord v i X.1 _ (Ne.symm hi.2)]
      have hi' : i = e 2 ∨ i = e 3 := by
        obtain ⟨k, rfl⟩ := e.surjective i
        fin_cases k
        exacts [absurd rfl hi.1, absurd rfl hi.2, Or.inl rfl, Or.inr rfl]
      have hstrand : D.strand w (strandBetween (γ (e 2)) (γ (e 3))) =
          D.strand v (strandBetween (e 2) (e 3)) := by
        rcases hi' with h | h
        · have h' := D.strand_strandBetween_gluing (v, i) (k := e 3)
            (h.trans_ne (e.injective.ne (by decide)))
          rw [← D.gluing_apply, ← hγ] at h'
          rw [← h]
          exact h'
        · have h' := D.strand_strandBetween_gluing (v, i) (k := e 2)
            (h.trans_ne (e.injective.ne (by decide)))
          rw [← D.gluing_apply, ← hγ] at h'
          rw [← h, hcomm, hcomm (e 2)]
          exact h'
      exact if_congr (by rw [hstrand]) rfl rfl
  refine le_antisymm (Finset.sup'_le _ _ fun e _ => ?_) (Finset.sup'_le _ _ fun e _ => ?_)
  · rw [← mul_inv_cancel_left γ e, hterm]
    exact Finset.le_sup' (fun e => Y.edgeHeight v e X.1) (Finset.mem_univ _)
  · rw [← hterm]
    exact Finset.le_sup' (fun e => Y.edgeHeight w e Z) (Finset.mem_univ _)

/-- **Bounded height is compact.** -/
theorem isCompact_height_le (v : Fin g) (R : ℝ) :
    IsCompact {X : (Y.tet v).body | Y.height v X.1 ≤ R} := by
  classical
  set V := (Y.tet v).vertexGram
  set ε := exp (-R)
  set K : Set (Fin 4 → ℝ) := dualPolytope V ∩
    ⋂ e ∈ {e : Equiv.Perm (Fin 4) | a (D.strand v (strandBetween (e 2) (e 3))) = 0},
      {p | ε * min ((V *ᵥ p) (e 0)) ((V *ᵥ p) (e 1)) ≤ √(p ⬝ᵥ (V *ᵥ p))} with hK
  have hwc : ∀ k, Continuous fun p : Fin 4 → ℝ => (V *ᵥ p) k := fun k => by
    simp only [mulVec, dotProduct]
    fun_prop
  have hKc : IsCompact K := by
    refine (isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset (IsClosed.inter ?_ ?_)
      fun p hp => hp.1.1
    · simp only [dualPolytope, ofPred_and, ofPred_forall]
      exact (isClosed_stdSimplex ℝ (Fin 4)).inter
        (isClosed_iInter fun k => isClosed_le continuous_const (hwc k))
    · refine isClosed_biInter fun e _ => isClosed_le
        (continuous_const.mul ((hwc _).min (hwc _))) (Continuous.sqrt ?_)
      simp only [dotProduct]
      exact continuous_finsetSum _ fun k _ => (continuous_apply k).mul (hwc k)
  have hKopen : K ⊆ openPolytope V := by
    intro p hp
    have hterm : ∀ m, 0 ≤ p m * (V *ᵥ p) m := fun m => mul_nonneg (hp.1.1.1 m) (hp.1.2 m)
    refine ⟨hp.1, (Finset.sum_nonneg fun m _ => hterm m).lt_of_ne fun h0 => ?_⟩
    have hz : ∀ m, p m = 0 ∨ (V *ᵥ p) m = 0 := fun m => mul_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun m _ => hterm m).1 h0.symm m (Finset.mem_univ m))
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra h
      push Not at h
      have := hp.1.1.2
      simp [h] at this
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ p j ≠ 0 := by
      by_contra h
      push Not at h
      have hwi := (hz i).resolve_left hi
      rw [mulVec, dotProduct,
        Finset.sum_eq_single i (fun k _ hk => by rw [h k hk, mul_zero]) (by simp),
        mul_eq_zero] at hwi
      have := ((Y.nearRegular v).diag i).2
      rcases hwi with h' | h'
      · linarith
      · exact hi h'
    obtain ⟨hoth, heq⟩ := (Y.nearRegular v).of_mulVec_eq_zero_pair hp.1.1 hji
      ((hz j).resolve_left hj) ((hz i).resolve_left hi)
    obtain ⟨e, rfl, rfl⟩ := exists_perm_apply_two_three hji
    have hpos : ∀ k, k ≠ e 2 → k ≠ e 3 → 0 < (V *ᵥ p) k := fun k h1 h2 =>
      (Y.nearRegular v).mulVec_pos_of_eq_zero hp.1.1 (hoth k h1 h2)
    have := mem_iInter₂.1 hp.2 e ((vertexGram_eq_sq_iff Y.angles_eq Y.small v hji).1 heq)
    rw [mem_ofPred_eq, show p ⬝ᵥ (V *ᵥ p) = 0 from h0.symm, sqrt_zero] at this
    exact this.not_gt (mul_pos (exp_pos _) (lt_min
      (hpos _ (e.injective.ne (by decide)) (e.injective.ne (by decide)))
      (hpos _ (e.injective.ne (by decide)) (e.injective.ne (by decide)))))
  obtain ⟨f, hf⟩ := (Y.tet v).exists_homeomorph_openPolytope
  have hcpt : IsCompact (f ⁻¹' ((Subtype.val : openPolytope V → _) ⁻¹' K)) := by
    refine f.isCompact_preimage.2 ((IsEmbedding.subtypeVal.isCompact_iff).2 ?_)
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hKopen]
    exact hKc
  have hcont : Continuous fun X : (Y.tet v).body => Y.height v X.1 :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun X Z => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]; exact Y.abs_height_sub_le v X Z).continuous
  refine hcpt.of_isClosed_subset (isClosed_le hcont continuous_const) fun X hX => ?_
  have hs := (Y.tet v).sum_faceCoord_pos X.2
  set u := (Y.tet v).faceCoord X.1
  show (f X).1 ∈ K
  rw [hf X]
  refine ⟨⟨Y.normalise_mem_stdSimplex v X.2, fun k => ?_⟩, mem_iInter₂.2 fun e he => ?_⟩
  · rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hs.le) (X.2 k).2
  · have hh : Y.edgeHeight v e X.1 ≤ R :=
      (Finset.le_sup' (fun e => Y.edgeHeight v e X.1) (Finset.mem_univ e)).trans hX
    simp only [edgeHeight, if_pos (show a _ = 0 from he)] at hh
    have hε : ε ≤ u (e 0) + u (e 1) := by
      have h1 := (le_max_right 0 (-log (u (e 0) + u (e 1)))).trans hh
      rw [← exp_log (Y.faceCoord_add_pos he X)]
      exact exp_le_exp.2 (by linarith)
    rw [mem_ofPred_eq, mulVec_smul, smul_dotProduct, dotProduct_smul,
      show u ⬝ᵥ (V *ᵥ u) = 1 from (Y.tet v).faceCoord_quadratic X.1, smul_eq_mul, smul_eq_mul,
      mul_one, Real.sqrt_mul_self (inv_nonneg.2 hs.le), Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, ← mul_min_of_nonneg _ _ (inv_nonneg.2 hs.le), mul_left_comm]
    refine mul_le_of_le_one_right (inv_nonneg.2 hs.le) ?_
    set m := min ((V *ᵥ u) (e 0)) ((V *ᵥ u) (e 1))
    have hsum : ∑ k, u (e k) * (V *ᵥ u) (e k) = 1 :=
      (Equiv.sum_comp e fun k => u k * (V *ᵥ u) k).trans ((Y.tet v).faceCoord_quadratic X.1)
    rw [Fin.sum_univ_four] at hsum
    have hm : 0 ≤ m := le_min (X.2 _).2 (X.2 _).2
    have := mul_le_mul_of_nonneg_right hε hm
    have := mul_le_mul_of_nonneg_left (min_le_left ((V *ᵥ u) (e 0)) ((V *ᵥ u) (e 1))) (X.2 (e 0)).1
    have := mul_le_mul_of_nonneg_left (min_le_right ((V *ᵥ u) (e 0)) ((V *ᵥ u) (e 1)))
      (X.2 (e 1)).1
    have := mul_nonneg (X.2 (e 2)).1 (X.2 (e 2)).2
    have := mul_nonneg (X.2 (e 3)).1 (X.2 (e 3)).2
    linarith

/-- **The space without the cusps has an exhaustion** that is `1`-Lipschitz on each piece and has
compact sublevels in each. -/
theorem exists_exhaustion : ∃ F : D.Punctured a → ℝ,
    (∀ p (X Z : Y.Piece p), |F (Y.glue p X) - F (Y.glue p Z)| ≤ dist X Z) ∧
      ∀ p R, IsCompact {X : Y.Piece p | F (Y.glue p X) ≤ R} := by
  choose p X hpX using Y.exists_glue_eq
  have key : ∀ (q : Fin g × Bool) (Z : Y.Piece q),
      Y.height (p (Y.glue q Z)).1 (X (Y.glue q Z)).1 = Y.height q.1 Z.1 := by
    rintro ⟨v, b⟩ Z
    rcases Y.glue_eq_iff.1 (hpX (Y.glue (v, b) Z)).symm with ⟨h1, h2, -⟩ | ⟨i, hi, h1, h2, -⟩
    · exact (congrArg₂ Y.height h1 h2).symm
    · exact (congrArg₂ Y.height h1 h2).trans (Y.height_across Z hi)
  refine ⟨fun x => Y.height (p x).1 (X x).1, fun q Z Z' => ?_, fun q R => ?_⟩
  · simp only [key]
    exact Y.abs_height_sub_le q.1 Z Z'
  · simp only [key]
    exact Y.isCompact_height_le q.1 R

end FundamentalShadowLink.BlockModel
