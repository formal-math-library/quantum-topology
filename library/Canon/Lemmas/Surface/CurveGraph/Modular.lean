/-
The cusps of a surface group in the modular group, as a Farey set with a placement.
-/
import Canon.Lemmas.FareySet.Development.Cusps
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.Unicorn.Paths

/-!
# The Farey set of a surface group in the modular group

A punctured surface is the quotient of the upper half-plane by a subgroup `Γ` of finite index of
`SL(2, ℤ)` in which only `1` and `-1` fix a point; the subgroup contains `-1`. Its cusps are the
rational points of the boundary circle, and the arcs are orbits of pairs of cusps. The conic
`(p : q) ↦ (q², p q, p²)` places the cusps on a convex curve, so unicorn paths are available, and
two pairs of cusps have only finitely many crossing translates, by Plücker's relation for the
integer vectors.

* `Surface.IsModularSurfaceGroup Γ`, `Surface.deckGroup Γ`.
* `Surface.modularPlacement`, `isInnerPair_cusp`, `finite_cr_smul`.
-/

open scoped MatrixGroups
open FareySet FareySet.Modular

namespace Surface

/-- A subgroup of finite index of the modular group containing `-1` in which every matrix other
than `±1` is hyperbolic or parabolic. -/
structure IsModularSurfaceGroup (Γ : Subgroup SL(2, ℤ)) : Prop where
  neg_one_mem : -1 ∈ Γ
  finiteIndex : Γ.FiniteIndex
  two_le_abs_trace : ∀ γ ∈ Γ, 2 ≤ |γ 0 0 + γ 1 1|

/-- The permutations of the cusps by the matrices of `Γ`: the matrices up to sign. -/
def deckGroup (Γ : Subgroup SL(2, ℤ)) : Subgroup (Equiv.Perm Cusp) :=
  Γ.map (MulAction.toPermHom SL(2, ℤ) Cusp)

variable {Γ : Subgroup SL(2, ℤ)}

/-- An element of the deck group acts as a matrix of the group. -/
theorem exists_of_mem_deckGroup (g : deckGroup Γ) :
    ∃ γ ∈ Γ, ∀ x : Cusp, g • x = γ • x := by
  obtain ⟨γ, hγ, e⟩ := Subgroup.mem_map.1 g.2
  refine ⟨γ, hγ, fun x => ?_⟩
  rw [Subgroup.smul_def, Equiv.Perm.smul_def, ← e]
  rfl

/-- The deck transformation of a matrix. -/
def deck (γ : Γ) : deckGroup Γ :=
  ⟨MulAction.toPerm (γ : SL(2, ℤ)), ⟨γ, γ.2, rfl⟩⟩

/-- The deck image of a matrix acts as the matrix. -/
theorem deck_smul (γ : Γ) (x : Cusp) : deck γ • x = (γ : SL(2, ℤ)) • x := rfl

/-- The deck group of a modular surface group acts on the cusps as a Farey action. -/
theorem IsModularSurfaceGroup.isFareyAction (h : IsModularSurfaceGroup Γ) :
    IsFareyAction (deckGroup Γ) Cusp where
  btw_smul g a b c habc := by
    obtain ⟨γ, -, hγ⟩ := exists_of_mem_deckGroup g
    rw [hγ, hγ, hγ]
    rw [btw_iff_not_sbtw] at habc ⊢
    exact fun h' => habc ((Modular.sbtw_smul_iff γ c b a).mp h')
  eq_one_of_smul_eq g a b hab ha hb := by
    obtain ⟨γ, -, hγ⟩ := exists_of_mem_deckGroup g
    rw [hγ] at ha hb
    refine Subtype.ext (Equiv.ext fun x => ?_)
    change g • x = x
    rw [hγ, (Development.eqSign_one_of_smul_eq_of_ne hab ha hb).smul_eq, one_smul]
  eq_one_of_pow_eq_one g n hn hg := by
    obtain ⟨γ, hmem, hγ⟩ := exists_of_mem_deckGroup g
    obtain ⟨t, ht⟩ : ∃ t, γ ^ t = 1 ∧ t ≠ 0 := by
      have hm : ∀ (m : ℕ) (x : Cusp), g ^ m • x = (γ ^ m) • x := fun m x => by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', pow_succ', mul_smul, mul_smul, hγ, ih]
      have hs : ∀ x : Cusp, (γ ^ n) • x = x := fun x => by rw [← hm, hg, one_smul]
      rcases Development.eqSign_one_of_smul_eq_of_ne Development.infty_ne_ofRat_zero (hs infty)
        (hs _) with e | e
      · exact ⟨n, e, hn⟩
      · exact ⟨2 * n, by rw [mul_comm, pow_mul, e]; simp, by omega⟩
    obtain ⟨h01, h10⟩ := offDiag_eq_zero_of_pow_eq_one γ (h.two_le_abs_trace γ hmem) ht.2 ht.1
    refine Subtype.ext (Equiv.ext fun x => ?_)
    change g • x = x
    have h1 : γ • infty = infty := by
      rw [Development.smul_infty, h10, ofVec_of_eq_zero rfl]
    have h2 : γ • ofRat 0 = ofRat 0 := by
      rw [Development.smul_ofRat_zero, h01, Development.ofRat_zero_eq_ofVec,
        ofVec_eq_ofVec_iff]
      · simp [Modular.det]
      · have := γ.det_coe
        rw [Matrix.det_fin_two] at this
        intro e
        rw [Prod.mk_eq_zero] at e
        simp [h01, e.2] at this
      · simp
    rw [hγ, (Development.eqSign_one_of_smul_eq h1 h2).smul_eq, one_smul]

/-- The real vector of a cusp on the conic. -/
noncomputable def conicVec (x : Cusp) : ℝ × ℝ × ℝ :=
  (((vec x).2 : ℝ) ^ 2, (vec x).1 * (vec x).2, ((vec x).1 : ℝ) ^ 2)

/-- Three points of the conic have the product of the three determinants as determinant. -/
theorem det3_conic (u v w : ℤ × ℤ) :
    det3 ((u.2 : ℝ) ^ 2, (u.1 : ℝ) * u.2, (u.1 : ℝ) ^ 2)
        ((v.2 : ℝ) ^ 2, (v.1 : ℝ) * v.2, (v.1 : ℝ) ^ 2)
        ((w.2 : ℝ) ^ 2, (w.1 : ℝ) * w.2, (w.1 : ℝ) ^ 2) =
      ((Modular.det u v * Modular.det v w * Modular.det w u : ℤ) : ℝ) := by
  simp only [det3, Modular.det]
  push_cast
  ring

/-- The vector of a translated cusp is the translated vector up to sign. -/
theorem isCoprime_vec_smul (γ : SL(2, ℤ)) (x : Cusp) :
    vec (γ • x) = act γ (vec x) ∨ vec (γ • x) = -act γ (vec x) := by
  refine eq_or_eq_neg_of_det_eq_zero (isCoprime_act γ (isCoprime_vec x)) (isCoprime_vec _) ?_
  rw [← ofVec_eq_ofVec_iff (vec_ne_zero _) (act_ne_zero γ (vec_ne_zero x)), ofVec_vec, smul_def]

/-- The placement of the cusps on the conic. -/
noncomputable def modularPlacement (Γ : Subgroup SL(2, ℤ)) : Placement (deckGroup Γ) Cusp where
  vec := conicVec
  det_pos a b c h := by
    rw [conicVec, conicVec, conicVec, det3_conic, Int.cast_pos,
      ← sbtw_ofVec_iff (vec_ne_zero a) (vec_ne_zero b) (vec_ne_zero c)]
    simpa [ofVec_vec] using h
  det_smul g := by
    obtain ⟨γ, -, hγ⟩ := exists_of_mem_deckGroup g
    refine ⟨1, fun _ => 1, one_pos, fun _ => one_pos, fun a b c => ?_⟩
    have key : ∀ x, conicVec (γ • x) = (((act γ (vec x)).2 : ℝ) ^ 2,
        ((act γ (vec x)).1 : ℝ) * (act γ (vec x)).2, ((act γ (vec x)).1 : ℝ) ^ 2) := fun x => by
      rcases isCoprime_vec_smul γ x with e | e <;> simp [conicVec, e]
    rw [hγ, hγ, hγ, key, key, key, det3_conic, conicVec, conicVec, conicVec, det3_conic,
      det_act, det_act, det_act]
    simp

/-- There are cusps on both sides of every pair. -/
theorem isInnerPair_cusp (a b : Cusp) (hab : a ≠ b) : IsInnerPair s(a, b) := by
  intro x y e
  have hxy : x ≠ y := fun e' => hab (by
    rw [e'] at e
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
  set u := vec x
  set w := vec y
  have hD : Modular.det u w ≠ 0 := fun h0 => hxy (by
    rw [← ofVec_vec x, ← ofVec_vec y, ofVec_eq_ofVec_iff (vec_ne_zero x) (vec_ne_zero y)]
    exact h0)
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ε * Modular.det u w < 0 :=
    ⟨-Modular.det u w, by rw [neg_mul, neg_lt_zero]; exact mul_self_pos.2 hD⟩
  set c : ℤ × ℤ := (ε * u.1 + w.1, ε * u.2 + w.2) with hc
  have h1 : Modular.det u c = Modular.det u w := by
    simp only [Modular.det, hc]; ring
  have h2 : Modular.det c w = ε * Modular.det u w := by
    simp only [Modular.det, hc]; ring
  have hc0 : c ≠ 0 := fun e0 => hD (by rw [← h1, e0]; simp [Modular.det])
  refine ⟨ofVec c, ?_⟩
  rw [← ofVec_vec x, ← ofVec_vec y, sbtw_ofVec_iff (vec_ne_zero x) hc0 (vec_ne_zero y), h1, h2,
    det_swap u w]
  have := mul_pos (mul_self_pos.2 hD) (neg_pos.2 hε)
  linarith

/-- Cusps at bounded determinant from two given cusps are finitely many. -/
theorem finite_abs_det_le {a b : Cusp} (hab : a ≠ b) (K : ℤ) :
    {x : Cusp | |Modular.det (vec a) (vec x)| ≤ K ∧ |Modular.det (vec b) (vec x)| ≤ K}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => (Modular.det (vec a) (vec x),
    Modular.det (vec b) (vec x))) (((Set.finite_Icc (-K) K).prod (Set.finite_Icc (-K) K)).subset ?_)
    fun x _ y _ e => ?_
  · rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    have hD : Modular.det (vec a) (vec b) ≠ 0 := fun h0 => hab (by
      rw [← ofVec_vec a, ← ofVec_vec b, ofVec_eq_ofVec_iff (vec_ne_zero a) (vec_ne_zero b)]
      exact h0)
    rw [← ofVec_vec x, ← ofVec_vec y]
    congr 1
    simp only [Modular.det] at e1 e2 hD
    refine Prod.ext (mul_left_cancel₀ hD ?_) (mul_left_cancel₀ hD ?_)
    · linear_combination (vec b).1 * e1 - (vec a).1 * e2
    · linear_combination (vec b).2 * e1 - (vec a).2 * e2

/-- Each of two numbers of opposite sign is at most their distance in absolute value. -/
theorem abs_le_abs_sub_of_mul_neg {X Y : ℤ} (h : X * Y < 0) : |X| ≤ |X - Y| ∧ |Y| ≤ |X - Y| := by
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;>
    rcases abs_cases X with hX | hX <;> rcases abs_cases Y with hY | hY <;>
    rcases abs_cases (X - Y) with hZ | hZ <;> omega

/-- Multiplying by a non-zero integer does not lower the absolute value. -/
theorem abs_le_abs_mul_self_of_ne_zero {X y : ℤ} (hy : y ≠ 0) : |X| ≤ |X * y| := by
  rw [abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hy)

/-- Two pairs of cusps have only finitely many crossing translates. -/
theorem IsModularSurfaceGroup.finite_cr_smul (h : IsModularSurfaceGroup Γ) (s t : Cusp × Cusp) :
    {g : deckGroup Γ | Cr s (g • t)}.Finite := by
  have := h.isFareyAction
  by_cases hst : s.1 = s.2 ∨ t.1 = t.2
  · refine Set.finite_empty.subset fun g hg => ?_
    rcases hst with e | e
    · exact (Crosses.not_isDiag_left hg (by simp [e])).elim
    · exact (Crosses.not_isDiag_right hg (by simp [e])).elim
  push Not at hst
  set K := |Modular.det (vec s.1) (vec s.2)| * |Modular.det (vec t.1) (vec t.2)|
  refine Set.Finite.of_finite_image (f := fun g => (g • t.1, g • t.2))
    (((finite_abs_det_le hst.1 K).prod (finite_abs_det_le hst.1 K)).subset ?_) fun g _ k _ e => ?_
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨γ, -, hγ⟩ := exists_of_mem_deckGroup g
    set a := vec s.1
    set b := vec s.2
    set c := vec (g • t.1)
    set d := vec (g • t.2)
    have hcd : |Modular.det c d| = |Modular.det (vec t.1) (vec t.2)| := by
      simp only [c, d, hγ]
      have hn : ∀ u v : ℤ × ℤ, Modular.det (-u) v = -Modular.det u v ∧
          Modular.det u (-v) = -Modular.det u v := fun u v =>
        ⟨by simp [Modular.det]; ring, by simp [Modular.det]; ring⟩
      rcases isCoprime_vec_smul γ t.1 with e | e <;> rcases isCoprime_vec_smul γ t.2 with e' | e' <;>
        simp [e, e', (hn _ _).1, (hn _ _).2, det_act]
    have hdet : ∀ x y z, (modularPlacement Γ).det x y z =
        ((Modular.det (vec x) (vec y) * Modular.det (vec y) (vec z) *
          Modular.det (vec z) (vec x) : ℤ) : ℝ) := fun x y z => det3_conic _ _ _
    have hop := (modularPlacement Γ).cr_iff.1 hg
    rw [hdet, hdet, ← Int.cast_mul, Int.cast_lt_zero] at hop
    simp only [Prod.smul_fst, Prod.smul_snd] at hop
    rw [det_swap (vec s.1) (vec (g • t.1)), det_swap (vec s.1) (vec (g • t.2))] at hop
    have hX : (Modular.det a c * Modular.det b d) * (Modular.det a d * Modular.det b c) < 0 := by
      have := mul_self_nonneg (Modular.det a b)
      by_contra hcon
      have h' := mul_nonneg this (not_lt.1 hcon)
      simp only [a, b, c, d] at *
      linarith
    have hxz := left_ne_zero_of_mul hX.ne
    have hyw := right_ne_zero_of_mul hX.ne
    obtain ⟨k1, k2⟩ := abs_le_abs_sub_of_mul_neg hX
    rw [← det_mul_det, abs_mul (Modular.det a b), hcd] at k1 k2
    have hA := left_ne_zero_of_mul hxz
    have hB := right_ne_zero_of_mul hxz
    have hC := left_ne_zero_of_mul hyw
    have hE := right_ne_zero_of_mul hyw
    refine ⟨⟨(abs_le_abs_mul_self_of_ne_zero hB).trans k1, ?_⟩,
      ⟨(abs_le_abs_mul_self_of_ne_zero hE).trans k2, ?_⟩⟩
    · rw [mul_comm] at k2
      exact (abs_le_abs_mul_self_of_ne_zero hC).trans k2
    · rw [mul_comm] at k1
      exact (abs_le_abs_mul_self_of_ne_zero hA).trans k1
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only at e1 e2
    exact (inv_mul_eq_one.1 (IsFareyAction.eq_one_of_smul_eq (k⁻¹ * g) t.1 t.2 hst.2
      (by rw [mul_smul, e1, inv_smul_smul]) (by rw [mul_smul, e2, inv_smul_smul]))).symm

end Surface
