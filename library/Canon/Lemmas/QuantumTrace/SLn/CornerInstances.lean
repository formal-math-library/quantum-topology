/-
The transport matrices at two corners of a triangle satisfy the relations of corners.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerMatrix
import Canon.Lemmas.SLnSkein.CornerExchange
import Canon.Lemmas.SLnSkein.CornerVertex

/-!
# The corners of a triangle

In a quiver family `z` the arcs of both directions at the corner `a` have the entries of a top and
of a bottom transport matrix.  With the rows on either of the two sides of the corner these are
values at a corner, of quantum determinant `1`, and those of two consecutive corners are
exchanged by the crossings.

## Main definitions

* `SLnTriangle.firstCornerArcs z a`, `SLnTriangle.lastCornerArcs z a`: the arcs at the corner
  `a`, with the states on the first or on the last side in the columns.

## Main results

* `SLnTriangle.isCorner_firstCornerArcs`, `SLnTriangle.isCorner_lastCornerArcs`.
* `SLnTriangle.qdet_bottomMatrix`: the bottom matrix has quantum determinant `1`.
* `SLnTriangle.isExchange_cornerArcs`: the exchange of two consecutive corners.
-/

open Finset SLnSkein Surface

noncomputable section

universe u w

namespace SLnTriangle

variable {R : Type u} [CommRing R] {n : ℕ} {ω : Rˣ} {B : Type w} [Ring B] [Algebra R B]

/-- The product of a family and the product of its inverses in the reverse order. -/
theorem prod_ofFn_mul_prod_ofFn_of_rev : ∀ {m : ℕ} (f g : Fin m → B),
    (∀ c, f c * g c.rev = 1) → (List.ofFn f).prod * (List.ofFn g).prod = 1
  | 0, _, _, _ => by simp
  | m + 1, f, g, h => by
    have h0 : f (Fin.last m) * g 0 = 1 := by simpa using h (Fin.last m)
    rw [List.ofFn_succ' f, List.concat_eq_append, List.prod_append, List.prod_singleton,
      List.ofFn_succ (f := g), List.prod_cons, mul_assoc, ← mul_assoc (f (Fin.last m)), h0,
      one_mul]
    exact prod_ofFn_mul_prod_ofFn_of_rev _ _ fun c => by simpa [Fin.rev_castSucc] using h c.castSucc

variable {y : (Point n → ℤ) → B}

/-- The bottom matrix of the rotated triangle is upper triangular. -/
theorem bottomMatrix_rot_eq_zero_of_lt (y : (Point n → ℤ) → B) {I J : Fin n} (h : J < I) :
    bottomMatrix n (fun a => y (a ∘ rotate n)) I J = 0 := by
  have := bottomMatrix_rot y I.rev J.rev
  rw [Fin.rev_rev, Fin.rev_rev] at this
  rw [this, chains_eq_nil (Fin.rev_lt_rev.2 h)]
  simp

/-- A diagonal entry of the top matrix is inverted by one of the bottom matrix. -/
theorem topMatrix_mul_bottomMatrix_diag (hy : IsMonomialFamily n ω y) (hn : 0 < n) (c : Fin n) :
    topMatrix n y c c * bottomMatrix n (fun a => y (a ∘ rotate n)) c.rev c.rev = 1 := by
  have h := sum_top_mul_bottom (R := R) hy hn c c
  rw [if_pos rfl, Fintype.sum_eq_single c fun r hr => ?_] at h
  · simpa using h
  · rcases lt_or_gt_of_ne hr with hr | hr
    · rw [bottomMatrix_rot_eq_zero_of_lt y (Fin.rev_lt_rev.2 hr), mul_zero, smul_zero]
    · rw [topMatrix_eq_zero_of_lt y hr, zero_mul, smul_zero]

/-- **The quantum determinant of the bottom matrix of the rotated triangle is `1`.** -/
theorem qdet_bottomMatrix (hy : IsMonomialFamily n ω y) (hn : 0 < n) (q : Rˣ) :
    QuantumGroup.qdet q (bottomMatrix n fun a => y (a ∘ rotate n)) = 1 := by
  unfold QuantumGroup.qdet
  rw [Fintype.sum_eq_single 1]
  · have h0 : QuantumGroup.inversions (1 : Equiv.Perm (Fin n)) = 0 := by
      simp only [QuantumGroup.inversions, card_eq_zero, filter_eq_empty_iff]
      rintro p - ⟨h1, h2⟩
      exact lt_asymm h1 h2
    rw [h0, pow_zero, one_smul]
    have := prod_ofFn_mul_prod_ofFn_of_rev (fun c => topMatrix n y c c)
      (fun c => bottomMatrix n (fun a => y (a ∘ rotate n)) c c)
      (topMatrix_mul_bottomMatrix_diag hy hn)
    rw [prod_topMatrix_diag hy hn, one_mul] at this
    exact this
  · intro σ hσ
    obtain ⟨i, hi⟩ : ∃ i, i < σ i := by
      by_contra h
      push Not at h
      refine hσ (Equiv.ext fun i => ?_)
      have hs : ∑ i, ((σ i : ℕ)) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp σ fun i => (i : ℕ)
      exact Fin.ext ((sum_eq_sum_iff_of_le fun i _ => Fin.val_le_of_le (h i)).1 hs i
        (mem_univ i))
    rw [List.prod_eq_zero, smul_zero]
    exact List.mem_ofFn.2 ⟨i, bottomMatrix_rot_eq_zero_of_lt y hi⟩

/-! ### The arcs at a corner -/

variable {z : (SmallVertex n → ℤ) → B} {a : Fin 3}

variable (z a) in
/-- The arcs at the corner `a`, the states on its first side in the columns. -/
def firstCornerArcs : Bool → Fin n → Fin n → B
  | true => fun p q => bottomMatrix n (cornerFamily z (a + 1)) p q
  | false => fun p q => topMatrix n (cornerFamily z a) q p

variable (z a) in
/-- The arcs at the corner `a`, the states on its last side in the columns. -/
def lastCornerArcs : Bool → Fin n → Fin n → B
  | true => fun p q => topMatrix n (cornerFamily z a) p q
  | false => fun p q => bottomMatrix n (cornerFamily z (a + 1)) q p

/-- The reversed wall constants in a ratio. -/
theorem wallConst_rev_mul_inv (v : Rˣ) (i j : Fin n) :
    wallConst v i.rev * (wallConst v j.rev)⁻¹ = wallConst v j * (wallConst v i)⁻¹ := by
  have hi := i.2
  have hj := j.2
  rw [wallConst_div, wallConst_div, Fin.val_rev, Fin.val_rev]
  congr 1
  omega

/-- The relations of the arcs with the columns on the first side. -/
theorem isCorner_firstCornerArcs (hz : IsQuiverFamily n ω z) (hn : 0 < n) :
    IsCorner (ω ^ n) (firstCornerArcs z a) where
  isQMatrix := isQMatrix_bottomMatrix (hz.isMonomialFamily _) hn
  cup b d := by
    have h := sum_top_mul_bottom (R := R) (hz.isMonomialFamily a) hn d b.rev
    rw [cornerFamily_comp_rotate, ← Equiv.sum_comp Fin.revPerm] at h
    simp only [Fin.revPerm_apply, Fin.rev_rev, wallConst_rev_mul_inv] at h
    have h' := congrArg (fun x => (wallConst (ω ^ n) b : R) • x) h
    simp only [Finset.smul_sum, smul_smul, smul_ite, smul_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (h'.trans ?_)
    · rw [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
      rfl
    · simp [Algebra.algebraMap_eq_smul_one]
  cap b d := by
    have h := sum_bottom_mul_top (R := R) (hz.isMonomialFamily a) hn d.rev b
    rw [cornerFamily_comp_rotate, ← Equiv.sum_comp Fin.revPerm] at h
    simp only [Fin.revPerm_apply, Fin.rev_rev, wallConst_rev_mul_inv] at h
    have h' := congrArg (fun x => (↑(wallConst (ω ^ n) d)⁻¹ : R) • x) h
    simp only [Finset.smul_sum, smul_smul, smul_ite, smul_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (h'.trans ?_)
    · rw [← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]
      rfl
    · simp [Algebra.algebraMap_eq_smul_one, eq_comm]

/-- The relations of the arcs with the columns on the last side. -/
theorem isCorner_lastCornerArcs (hz : IsQuiverFamily n ω z) (hn : 0 < n) :
    IsCorner (ω ^ n) (lastCornerArcs z a) where
  isQMatrix := isQMatrix_topMatrix (hz.isMonomialFamily _) hn
  cup b d := by
    have h := sum_bottom_mul_top (R := R) (hz.isMonomialFamily a) hn d.rev b
    rw [cornerFamily_comp_rotate] at h
    simp only [Fin.rev_rev] at h
    have h' := congrArg (fun x => (wallConst (ω ^ n) d.rev : R) • x) h
    simp only [Finset.smul_sum, smul_smul, smul_ite, smul_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (h'.trans ?_)
    · rw [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
      rfl
    · rw [if_congr (show d.rev = b ↔ d = b.rev from Fin.rev_eq_iff) rfl rfl]
      split_ifs with e
      · rw [e, Fin.rev_rev, Algebra.algebraMap_eq_smul_one]
      · rfl
  cap b d := by
    have h := sum_top_mul_bottom (R := R) (hz.isMonomialFamily a) hn d b.rev
    rw [cornerFamily_comp_rotate] at h
    simp only [Fin.rev_rev] at h
    have h' := congrArg (fun x => (↑(wallConst (ω ^ n) b.rev)⁻¹ : R) • x) h
    simp only [Finset.smul_sum, smul_smul, smul_ite, smul_zero] at h'
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (h'.trans ?_)
    · rw [← Units.val_mul, ← mul_assoc, inv_mul_cancel, one_mul]
      rfl
    · rw [if_congr (show d = b.rev ↔ b = d.rev from ⟨fun e => by rw [e, Fin.rev_rev],
        fun e => by rw [e, Fin.rev_rev]⟩) rfl rfl]
      split_ifs with e
      · rw [e, Fin.rev_rev, Algebra.algebraMap_eq_smul_one]
      · rfl

/-- Both directions at the corner `a`, the columns on the first side, are quantum matrices of
quantum determinant `1`. -/
theorem isQMatrix_firstCornerArcs (hz : IsQuiverFamily n ω z) (hn : 0 < n) (x : Bool) :
    QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (firstCornerArcs z a x) ∧
      QuantumGroup.qdet (qParam n (ω ^ n))⁻¹ (firstCornerArcs z a x) = 1 := by
  have ht := isQMatrix_topMatrix (R := R) (hz.isMonomialFamily a) hn
  cases x
  · exact ⟨ht.transpose, (QuantumGroup.qdet_transpose ht).trans
      (qdet_topMatrix (hz.isMonomialFamily a) hn _)⟩
  · refine ⟨isQMatrix_bottomMatrix (hz.isMonomialFamily _) hn, ?_⟩
    show QuantumGroup.qdet _ (bottomMatrix n (cornerFamily z (a + 1))) = 1
    rw [← cornerFamily_comp_rotate]
    exact qdet_bottomMatrix (hz.isMonomialFamily a) hn _

/-- Both directions at the corner `a`, the columns on the last side, are quantum matrices of
quantum determinant `1`. -/
theorem isQMatrix_lastCornerArcs (hz : IsQuiverFamily n ω z) (hn : 0 < n) (x : Bool) :
    QuantumGroup.IsQMatrix (qParam n (ω ^ n))⁻¹ (lastCornerArcs z a x) ∧
      QuantumGroup.qdet (qParam n (ω ^ n))⁻¹ (lastCornerArcs z a x) = 1 := by
  have hb := isQMatrix_bottomMatrix (R := R) (hz.isMonomialFamily (a + 1)) hn
  cases x
  · refine ⟨hb.transpose, (QuantumGroup.qdet_transpose hb).trans ?_⟩
    rw [← cornerFamily_comp_rotate]
    exact qdet_bottomMatrix (hz.isMonomialFamily a) hn _
  · exact ⟨isQMatrix_topMatrix (hz.isMonomialFamily _) hn,
      qdet_topMatrix (hz.isMonomialFamily a) hn _⟩

/-- Two strands of the second direction at two consecutive corners. -/
theorem isExchange_cornerArcs_false (hz : IsQuiverFamily n ω z) (hn : 0 < n) :
    IsExchange (ω ^ n) (firstCornerArcs z a) (lastCornerArcs z (a + 2))
      (.gen false) (.gen false) := by
  have hy := hz.isMonomialFamily (R := R) a
  have ha : a + 2 + 1 = a := (fin_three_add a).2.2.1
  rw [isExchange_gen_iff]
  intro r p s t
  have hw : ∀ F : Fin n → Fin n → B,
      ∑ p', ∑ r', rPos (ω ^ n) p' r' r p • F r' p' =
        posSwap (ω ^ n) p r • F r p + posStay (ω ^ n) r p • F p r := fun F => by
    simp [rPos, add_smul, Finset.sum_add_distrib, ite_smul, ite_and]
  simp only [firstCornerArcs, lastCornerArcs, ha, crossWeight, if_true]
  refine Eq.trans ?_ (hw fun r' p' => bottomMatrix n (cornerFamily z a) t r' *
    topMatrix n (cornerFamily z a) s p').symm
  have hd : ((ω ^ n)⁻¹ ^ 2 : Rˣ) = ω ^ (-(2 * n : ℤ)) := by
    rw [inv_pow, ← pow_mul, zpow_neg, ← zpow_natCast, Nat.cast_mul, mul_comm]
    norm_cast
  have he : ((ω ^ n)⁻¹ ^ 2 : Rˣ) * qParam n (ω ^ n) = ω ^ ((2 * n ^ 2 : ℤ) - 2 * n) := by
    rw [hd, qParam_eq_pow, ← zpow_natCast, ← zpow_add]
    congr 1
    push_cast
    ring
  rcases lt_trichotomy p r with hpr | rfl | hpr
  · obtain ⟨-, -, h3, h4⟩ := topMatrix_bottomMatrix_relations hy hn s t hpr
    rw [h4, h3]
    simp only [posSwap, posStay, hpr.ne, hpr, if_false, if_true, smul_smul]
    rw [hd]
    match_scalars <;> ring
  · simp only [posSwap, posStay, lt_irrefl, if_false, if_true, mul_zero, zero_smul, add_zero]
    rw [← Units.val_mul, he]
    by_cases h1 : ∃ l, p < l
    · obtain ⟨l, hl⟩ := h1
      exact (topMatrix_bottomMatrix_relations hy hn s t hl).1
    by_cases h2 : ∃ l, l < p
    · obtain ⟨l, hl⟩ := h2
      exact (topMatrix_bottomMatrix_relations hy hn s t hl).2.1
    push Not at h1 h2
    obtain rfl : n = 1 := by
      have e1 := h1 ⟨n - 1, by omega⟩
      have e2 := h2 ⟨0, hn⟩
      simp only [Fin.le_def] at e1 e2
      have := p.2
      omega
    have e := prod_topMatrix_diag hy hn
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at e
    rw [Subsingleton.elim s 0, Subsingleton.elim p 0, e]
    simp
  · obtain ⟨-, -, h3, -⟩ := topMatrix_bottomMatrix_relations hy hn s t hpr
    rw [h3]
    simp only [posSwap, posStay, hpr.ne', hpr.not_gt, if_false]
    rw [hd]
    match_scalars <;> ring

/-- **The arcs at two consecutive corners are exchanged by the crossings.** -/
theorem isExchange_cornerArcs (hz : IsQuiverFamily n ω z) (hn : 0 < n) (u w : Word Bool) :
    IsExchange (ω ^ n) (firstCornerArcs z a) (lastCornerArcs z (a + 2)) u w :=
  isExchange_word (isExchange_gen (isCorner_firstCornerArcs hz hn)
    (isCorner_lastCornerArcs hz hn) (isExchange_cornerArcs_false hz hn)) u w

end SLnTriangle
