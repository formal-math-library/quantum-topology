/-
The parts of a turned blackboard framing between two levels, and their framing numbers.
-/
import Canon.Lemmas.Tangle.SlabOf
import Canon.Lemmas.Tangle.FramedTurnScale

/-!
# The parts of a turned blackboard framing

Let the blackboard framing of a tangle `S` be turned by angle functions along its components
(`FramedTangleB.turn`), and cut the framed tangle at two levels with only regular levels between
them. The part between the levels is a bundle of strands, one for every piece of `S` between the
levels, and the framing number of a strand is the number of full turns of the angle along its
piece:

* `TangleB.exists_isPiece_of_forall_isLevelWord`: between two levels with only regular levels
  between them, every point of the tangle strictly between the levels lies inside a piece;
* `TangleB.IsPiece.sub_le_one`: the parameter interval of a piece has length at most one;
* `FramedTangleB.framingNumber_eq_of_pieceFrame_cos_sin`: the framing number of an arc that is a
  piece of a framed tangle along which the framing is the blackboard framing turned by an angle;
* `FramedTangleB.exists_isSlabOf_turn_blackboard`: the part of a turned blackboard framing
  between two levels, with the framing numbers of its arcs.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- Between two levels with only regular levels between them, a point of a component strictly
between the levels lies in the interior of a piece; for a closed curve the parameter is moved by
an integer. -/
theorem exists_isPiece_of_forall_isLevelWord {S : TangleB a c} {p q : ℝ} (h0 : 0 ≤ p)
    (h1 : q ≤ S.height) (hreg : ∀ z ∈ Icc p q, ∃ l, S.IsLevelWord 0 S.width z l)
    {κ : Fin a ⊕ Fin c} {τ : ℝ} (hτ : τ ∈ familyDomain κ)
    (hz : (S.comp κ τ).2.2 ∈ Ioo p q) :
    ∃ (s t : ℝ) (n : ℤ), S.IsPiece p q (κ, s, t) ∧ (κ.isLeft = true → n = 0) ∧
      τ - n ∈ Ioo s t := by
  rcases exists_isPiece_of_mem_Ioo h0 h1 hτ hz with ⟨j, -, hall⟩ | h
  · -- a closed curve between the levels has a critical point of the height
    exfalso
    have hd : Differentiable ℝ (S.circle j) := (S.circle_contDiff j).differentiable (by simp)
    have hd2 : Differentiable ℝ fun s => (S.circle j s).2.2 := fun s => (hd s).snd.snd
    obtain ⟨t, -, h0'⟩ := exists_deriv_eq_zero (f := fun s => (S.circle j s).2.2) zero_lt_one
      hd2.continuous.continuousOn (by
        show (S.circle j 0).2.2 = (S.circle j 1).2.2
        have := S.circle_periodic j 0
        rw [zero_add] at this
        rw [this])
    have hbox := S.circle_mem_openBox j t
    obtain ⟨l, hl⟩ := hreg (S.circle j t).2.2 (Ioo_subset_Icc_self (hall t))
    refine hl.snd_snd_ne_zero (j := (S.circle j t, deriv (S.circle j) t)) (Or.inr ⟨j, t, rfl⟩)
      rfl ⟨hbox.1, hbox.2.1⟩ ?_
    show (deriv (S.circle j) t).2.2 = 0
    rw [Curve.deriv_snd_snd (hd t)]
    exact h0'
  · exact h

/-- The parameter interval of a piece of a tangle between two levels has length at most one. -/
theorem IsPiece.sub_le_one {S : TangleB a c} {p q : ℝ} {x : (Fin a ⊕ Fin c) × ℝ × ℝ}
    (hx : S.IsPiece p q x) : x.2.2 ≤ x.2.1 + 1 := by
  obtain ⟨κ, s, t⟩ := x
  rcases κ with i | j
  · have h2 : t ≤ 1 := hx.2.2.2 rfl
    have h3 : 0 ≤ s := hx.2.1
    show t ≤ s + 1
    linarith
  · by_contra hlt
    have hlt' : s + 1 < t := not_le.1 hlt
    have h2 : (S.circle j (s + 1)).2.2 ∈ Ioo p q := hx.1.2.2.2 (s + 1) ⟨by linarith, hlt'⟩
    rw [S.circle_periodic j s] at h2
    exact notMem_Ioo_of_eq_or_eq hx.1.2.1 h2

end TangleB

namespace FramedTangleB

variable {a c a' c' : ℕ}

/-- **The framing number of a piece of a turned blackboard framing.** Let an arc of the framed
tangle `X`, whose diagram reads as the empty word, be the curve of the piece `(κ, s, t)` of the
framed tangle `T` with the framing of `T` along it, and on this piece let the framing of `T` be
the blackboard framing `(0, -1, 0)` turned by the angle `θ` towards `γ' × (0, -1, 0)`, where `θ`
is smooth and an integer multiple of `2π` at `s` and at `t`. Then the framing number of the arc
of `X` is the number of turns of `θ` from `s` to `t`. -/
theorem framingNumber_eq_of_pieceFrame_cos_sin {T : FramedTangleB a c} {X : FramedTangleB a' c'}
    (hX : X.toTangleB.IsMorseWord []) (n : Fin a') {z₀ : ℝ} {p : (Fin a ⊕ Fin c) × ℝ × ℝ}
    (hst : p.2.1 < p.2.2) (harc : X.arc n = T.toTangleB.pieceCurve z₀ p)
    (hframe : X.arcFrame n = T.pieceFrame p) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {k₀ k₁ : ℤ}
    (h0 : θ p.2.1 = k₀ * (2 * Real.pi)) (h1 : θ p.2.2 = k₁ * (2 * Real.pi))
    (hT : ∀ τ ∈ Icc p.2.1 p.2.2, T.compFrame p.1 τ =
      Real.cos (θ τ) • ((0, -1, 0) : ℝ × ℝ × ℝ) +
        Real.sin (θ τ) • TangleB.cross (deriv (T.toTangleB.comp p.1) τ) (0, -1, 0)) :
    X.framingNumber n = k₁ - k₀ := by
  have hpos : 0 < p.2.2 - p.2.1 := sub_pos.2 hst
  refine framingNumber_eq_of_isMorseWord_nil_of_cos_sin hX n
    (ϑ := fun u => θ ((p.2.2 - p.2.1) * u + p.2.1)) (r := (p.2.2 - p.2.1)⁻¹)
    (hθ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)) ?_ ?_ (inv_pos.2 hpos)
    fun u hu => ?_
  · show θ ((p.2.2 - p.2.1) * 0 + p.2.1) = _
    rw [mul_zero, zero_add, h0]
  · show θ ((p.2.2 - p.2.1) * 1 + p.2.1) = _
    rw [mul_one, sub_add_cancel, h1]
  · rw [hframe, harc, TangleB.deriv_pieceCurve]
    show T.compFrame p.1 ((p.2.2 - p.2.1) * u + p.2.1) = _
    rw [hT _ (TangleB.affine_mem_Icc hst hu)]
    congr 1
    have hc : ∀ (k : ℝ) (v w : ℝ × ℝ × ℝ), TangleB.cross (k • v) w = k • TangleB.cross v w := by
      intro k v w
      simp only [TangleB.cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
    rw [hc, smul_smul, mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]

/-- **The parts of a turned blackboard framing.** Let the blackboard framing of a tangle `S` be
turned by angles `θ`, and let `p < q` be two levels at which `S` is vertical and the turned
framing is `(0, -1, 0)`, with only regular levels between them. Then the turned framed tangle
has a part between `p` and `q` whose arcs are the curves of the pieces of `S` between the two
levels, and the framing number of the arc of a piece is the number of full turns of the angle
along the piece. -/
theorem exists_isSlabOf_turn_blackboard {S : TangleB a c}
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (S.arc i) t).1 ≠ 0 ∨ (deriv (S.arc i) t).2.2 ≠ 0)
    (hcircle : ∀ j t, (deriv (S.circle j) t).1 ≠ 0 ∨ (deriv (S.circle j) t).2.2 ≠ 0)
    {θA : Fin a → ℝ → ℝ} {θC : Fin c → ℝ → ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ (θA i)) (hC : ∀ j, ContDiff ℝ ∞ (θC j))
    (hA0 : ∀ i, ∃ k : ℤ, θA i 0 = k * (2 * Real.pi))
    (hA1 : ∀ i, ∃ k : ℤ, θA i 1 = k * (2 * Real.pi))
    (hCp : ∀ j, ∃ k : ℤ, ∀ t, θC j (t + 1) = θC j t + k * (2 * Real.pi))
    {p q : ℝ} (h0 : 0 ≤ p) (hpq : p < q) (h1 : q ≤ S.height)
    (hvp : S.IsVerticalAt p) (hvq : S.IsVerticalAt q)
    (hfp : ((blackboard S harc hcircle).turn θA θC hA hC hA0 hA1 hCp).IsFlatAt p)
    (hfq : ((blackboard S harc hcircle).turn θA θC hA hC hA0 hA1 hCp).IsFlatAt q)
    (hreg : ∀ z ∈ Icc p q, ∃ l, S.IsLevelWord 0 S.width z l)
    (k₀ k₁ : {x // S.IsPiece p q x} → ℤ)
    (hk₀ : ∀ x : {x // S.IsPiece p q x},
      Sum.elim θA θC x.1.1 x.1.2.1 = k₀ x * (2 * Real.pi))
    (hk₁ : ∀ x : {x // S.IsPiece p q x},
      Sum.elim θA θC x.1.1 x.1.2.2 = k₁ x * (2 * Real.pi)) :
    ∃ (a' c' : ℕ) (X : FramedTangleB a' c') (e : Fin a' ≃ {x // S.IsPiece p q x}),
      X.IsSlabOf ((blackboard S harc hcircle).turn θA θC hA hC hA0 hA1 hCp) p q ∧
      (∀ n, X.arc n = S.pieceCurve p (e n)) ∧
      ∀ n, X.framingNumber n = k₁ (e n) - k₀ (e n) := by
  obtain ⟨a', c', X, e, hX, harc', hfr⟩ := exists_isSlabOf_pieces
    (T := (blackboard S harc hcircle).turn θA θC hA hC hA0 hA1 hCp) h0 hpq h1 hvp hvq hfp hfq
  -- the part is a bundle of strands
  have hXw : X.toTangleB.IsMorseWord [] := by
    have hw : S.IsWordIn 0 S.width p q [] [] :=
      ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl,
        fun z hz _ => ⟨hreg z hz, by simp⟩⟩
    exact TangleB.IsWordIn.isMorseWord_of_slab hw h0 h1 hX.1 hX.2.1 hX.2.2.1
  refine ⟨a', c', X, e, hX, harc', fun n => ?_⟩
  have hθ : ContDiff ℝ ∞ (Sum.elim θA θC (e n).1.1) := by
    rcases (e n).1.1 with i | j
    · exact hA i
    · exact hC j
  refine framingNumber_eq_of_pieceFrame_cos_sin hXw n (p := (e n).1) (e n).2.1.1 (harc' n)
    (hfr n) hθ (hk₀ (e n)) (hk₁ (e n)) fun τ _ => ?_
  rcases (e n).1.1 with i | j
  · rfl
  · rfl

end FramedTangleB
