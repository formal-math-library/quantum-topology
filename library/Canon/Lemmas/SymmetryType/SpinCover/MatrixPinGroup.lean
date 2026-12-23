/-
The pin group as a group of pairs of an orthogonal matrix and a matrix over the gamma matrices.
-/
import Canon.Lemmas.SymmetryType.SpinCover.GammaMatrix
import Canon.Lemmas.SymmetryType.SpinCover.TurnGroup
import Canon.Lemmas.SymmetryType.Tower

/-!
# The pin group in gamma matrices

`gammaPairs m` is the group of pairs `(A, x)` of orthogonal matrices for which `x` conjugates the
gamma matrix of `w` to `det A` times that of `A w` and the grading to `det A` times itself.  The
pairs `(reflection in e, gammaMatrix e)` generate `pinMatrices m`, a compact double cover of
`O(m)` for `m ≥ 3` that embeds in `pinMatrices (m + 1)`.
-/

noncomputable section

open Matrix

namespace SymmetryType

/-- The determinant of an orthogonal matrix has square one. -/
theorem det_mul_det_of_orthogonal {m : ℕ} (A : orthogonalGroup (Fin m) ℝ) :
    (A : Matrix (Fin m) (Fin m) ℝ).det * (A : Matrix (Fin m) (Fin m) ℝ).det = 1 := by
  have := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin m) ℝ).1 A.2)
  simpa [det_mul] using this

/-- Pairs of an orthogonal matrix and an orthogonal matrix acting over it on the gamma
matrices and the grading. -/
def gammaPairs (m : ℕ) :
    Subgroup (orthogonalGroup (Fin m) ℝ × orthogonalGroup (Fin (2 ^ m)) ℝ) where
  carrier := {p | (∀ w, (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) * gammaMatrix m w *
      (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ =
        (p.1 : Matrix (Fin m) (Fin m) ℝ).det •
            gammaMatrix m ((p.1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ w)) ∧
    (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) * gradingMatrix m *
      (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ =
        (p.1 : Matrix (Fin m) (Fin m) ℝ).det • gradingMatrix m}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    have key : ∀ {M N N' : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ} {a b : ℝ},
        (q.2 : Matrix _ _ ℝ) * M * (q.2 : Matrix _ _ ℝ)ᵀ = b • N →
        (p.2 : Matrix _ _ ℝ) * N * (p.2 : Matrix _ _ ℝ)ᵀ = a • N' →
        ((p * q).2 : Matrix _ _ ℝ) * M * ((p * q).2 : Matrix _ _ ℝ)ᵀ = (a * b) • N' := by
      intro M N N' a b h1 h2
      rw [Prod.snd_mul, Submonoid.coe_mul, transpose_mul]
      calc _ = (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) *
            ((q.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) * M *
              (q.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ) *
            (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ := by simp only [mul_assoc]
        _ = _ := by rw [h1, mul_smul_comm, smul_mul_assoc, h2, smul_smul, mul_comm]
    refine ⟨fun w => ?_, ?_⟩
    · simp only [Prod.fst_mul, Submonoid.coe_mul, det_mul, ← mulVec_mulVec]
      exact key (hq.1 w) (hp.1 _)
    · simp only [Prod.fst_mul, Submonoid.coe_mul, det_mul]
      exact key hq.2 hp.2
  inv_mem' {p} hp := by
    have hx := (mem_orthogonalGroup_iff' _ ℝ).1 p.2.2
    have hA := (mem_orthogonalGroup_iff _ ℝ).1 p.1.2
    have key : ∀ {M N : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ},
        (p.2 : Matrix _ _ ℝ) * M * (p.2 : Matrix _ _ ℝ)ᵀ =
            (p.1 : Matrix (Fin m) (Fin m) ℝ).det • N →
        (p.2 : Matrix _ _ ℝ)ᵀ * N * (p.2 : Matrix _ _ ℝ) =
            (p.1 : Matrix (Fin m) (Fin m) ℝ).det • M := by
      intro M N h
      have h' : N = (p.1 : Matrix (Fin m) (Fin m) ℝ).det •
          ((p.2 : Matrix _ _ ℝ) * M * (p.2 : Matrix _ _ ℝ)ᵀ) :=
        by rw [h, smul_smul, det_mul_det_of_orthogonal, one_smul]
      rw [h', mul_smul_comm, smul_mul_assoc]
      congr 1
      simp only [mul_assoc, hx, mul_one]
      rw [← mul_assoc, hx, one_mul]
    refine ⟨fun w => ?_, ?_⟩
    · show (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ * _ *
        ((p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ)ᵀ = ((p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ).det •
          gammaMatrix m ((p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ *ᵥ w)
      rw [transpose_transpose, det_transpose]
      refine key ?_
      rw [hp.1, mulVec_mulVec, hA, one_mulVec]
    · show (p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ * _ *
        ((p.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ)ᵀ = ((p.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ).det •
          gradingMatrix m
      rw [transpose_transpose, det_transpose]
      exact key hp.2

/-- The pair of a reflection and its gamma matrix. -/
def reflectionPair {m : ℕ} (e : Fin m → ℝ) (he : e ⬝ᵥ e = 1) : gammaPairs m :=
  ⟨(⟨reflectionIn e, reflectionIn_mem he⟩, ⟨gammaMatrix m e, gammaMatrix_mem he⟩), by
    refine ⟨fun w => ?_, ?_⟩
    · show gammaMatrix m e * gammaMatrix m w * (gammaMatrix m e)ᵀ =
        (reflectionIn e).det • gammaMatrix m (reflectionIn e *ᵥ w)
      rw [transpose_gammaMatrix, gammaMatrix_conj he, det_reflectionIn he, reflectionIn_mulVec,
        neg_one_smul]
    · show gammaMatrix m e * gradingMatrix m * (gammaMatrix m e)ᵀ =
        (reflectionIn e).det • gradingMatrix m
      rw [transpose_gammaMatrix, mul_assoc, gradingMatrix_mul_gammaMatrix, mul_neg, ← mul_assoc,
        gammaMatrix_mul_self, he, one_smul, one_mul, det_reflectionIn he, neg_one_smul]⟩

variable {m : ℕ}

/-- The orthogonal matrix of a pair. -/
def gammaPairsHom (m : ℕ) : gammaPairs m →* orthogonalGroup (Fin m) ℝ :=
  (MonoidHom.fst _ _).comp (gammaPairs m).subtype

/-- The matrix over the gamma matrices of a pair. -/
abbrev gammaPart (p : gammaPairs m) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  (p.1.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)

theorem gammaPairs_ext {p q : gammaPairs m}
    (h1 : (p.1.1 : Matrix (Fin m) (Fin m) ℝ) = q.1.1) (h2 : gammaPart p = gammaPart q) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

theorem reflectionPair_mul_self {e : Fin m → ℝ} (he : e ⬝ᵥ e = 1) :
    reflectionPair e he * reflectionPair e he = 1 :=
  gammaPairs_ext (reflectionIn_mul_self he)
    (show gammaMatrix m e * gammaMatrix m e = 1 by rw [gammaMatrix_mul_self, he, one_smul])

theorem gammaPart_conj (g : gammaPairs m) (a b : Fin m → ℝ) :
    gammaPart g * (gammaMatrix m a * gammaMatrix m b) * (gammaPart g)ᵀ =
      gammaMatrix m ((g.1.1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ a) *
        gammaMatrix m ((g.1.1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ b) := by
  have hx := (mem_orthogonalGroup_iff' _ ℝ).1 g.1.2.2
  calc _ = gammaPart g * gammaMatrix m a * (gammaPart g)ᵀ *
        (gammaPart g * gammaMatrix m b * (gammaPart g)ᵀ) := by
        simp only [mul_assoc]
        rw [← mul_assoc (gammaPart g)ᵀ (gammaPart g), hx, one_mul]
    _ = _ := by
        rw [g.2.1, g.2.1, smul_mul_assoc, mul_smul_comm, smul_smul, det_mul_det_of_orthogonal,
          one_smul]

open Classical in
/-- The lift of a plane rotation: two gamma matrices. -/
def gammaTurn (u v : Fin m → ℝ) (t : ℝ) : gammaPairs m :=
  if h : IsOrthoPair u v then
    reflectionPair (Real.cos (t / 2) • u + Real.sin (t / 2) • v) (h.turn (t / 2)).left *
      reflectionPair u h.left
  else 1

theorem coe_gammaTurn {u v : Fin m → ℝ} (h : IsOrthoPair u v) (t : ℝ) :
    ((gammaTurn u v t).1.1 : Matrix (Fin m) (Fin m) ℝ) = rotationIn u v t ∧
      gammaPart (gammaTurn u v t) =
        gammaMatrix m (Real.cos (t / 2) • u + Real.sin (t / 2) • v) * gammaMatrix m u := by
  rw [gammaTurn, dif_pos h]
  exact ⟨reflectionIn_mul_reflectionIn h t, rfl⟩

theorem gammaPart_gammaTurn {u v : Fin m → ℝ} (h : IsOrthoPair u v) (t : ℝ) :
    gammaPart (gammaTurn u v t) =
      Real.cos (t / 2) • 1 + Real.sin (t / 2) • (gammaMatrix m v * gammaMatrix m u) := by
  rw [(coe_gammaTurn h t).2, gammaMatrix_add, gammaMatrix_smul, gammaMatrix_smul, add_mul,
    smul_mul_assoc, smul_mul_assoc, gammaMatrix_mul_self, h.left, one_smul]

/-- The lifts of plane rotations in gamma matrices. -/
def gammaTurnSystem (m : ℕ) : TurnSystem m (gammaPairs m) where
  π := gammaPairsHom m
  turn := gammaTurn
  turn_add {u v} h s t := by
    refine gammaPairs_ext ?_ ?_
    · show _ = ((gammaTurn u v s).1.1 : Matrix (Fin m) (Fin m) ℝ) * (gammaTurn u v t).1.1
      rw [(coe_gammaTurn h _).1, (coe_gammaTurn h _).1, (coe_gammaTurn h _).1, rotationIn_mul h]
    · show _ = gammaPart (gammaTurn u v s) * gammaPart (gammaTurn u v t)
      rw [gammaPart_gammaTurn h, gammaPart_gammaTurn h, gammaPart_gammaTurn h]
      have hsq : gammaMatrix m v * gammaMatrix m u * (gammaMatrix m v * gammaMatrix m u) = -1 := by
        have hac := gammaMatrix_anticomm m u v
        rw [h.inner, mul_zero, zero_smul, add_eq_zero_iff_eq_neg] at hac
        rw [mul_assoc, ← mul_assoc (gammaMatrix m u), hac, neg_mul, mul_neg,
          mul_assoc (gammaMatrix m v) (gammaMatrix m u), gammaMatrix_mul_self, h.left, one_smul,
          mul_one, gammaMatrix_mul_self, h.right, one_smul]
      simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hsq, one_mul, mul_one,
        add_div, Real.cos_add, Real.sin_add]
      module
  coe_π_turn h t := (coe_gammaTurn h t).1
  conj_turn g {u v} h t := by
    have h' := h.mulVec g.1.1.2
    refine gammaPairs_ext ?_ ?_
    · show (g.1.1 : Matrix (Fin m) (Fin m) ℝ) * (gammaTurn u v t).1.1 *
        (g.1.1 : Matrix (Fin m) (Fin m) ℝ)ᵀ = _
      rw [(coe_gammaTurn h t).1, conj_rotationIn g.1.1.2]
      exact (coe_gammaTurn h' t).1.symm
    · show gammaPart g * gammaPart (gammaTurn u v t) * (gammaPart g)ᵀ = _
      rw [(coe_gammaTurn h t).2, gammaPart_conj, mulVec_add, mulVec_smul, mulVec_smul]
      exact (coe_gammaTurn h' t).2.symm
  turn_neg_right {u v} h t := by
    refine gammaPairs_ext ?_ ?_
    · rw [(coe_gammaTurn h.neg_right t).1, (coe_gammaTurn h _).1, rotationIn_neg_right]
    · rw [(coe_gammaTurn h.neg_right t).2, (coe_gammaTurn h _).2, neg_div, Real.cos_neg,
        Real.sin_neg, smul_neg, neg_smul]

theorem continuous_gammaTurn :
    Continuous fun p : {q : (Fin m → ℝ) × (Fin m → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      (gammaTurnSystem m).turn p.1.1.1 p.1.1.2 p.2 := by
  have h1 : Continuous fun p : {q : (Fin m → ℝ) × (Fin m → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      ((gammaTurn p.1.1.1 p.1.1.2 p.2).1.1 : Matrix (Fin m) (Fin m) ℝ) := by
    simp only [fun p : {q : (Fin m → ℝ) × (Fin m → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      (coe_gammaTurn p.1.2 p.2).1, rotationIn, planeProjection, planeTangent]
    fun_prop
  have h2 : Continuous fun p : {q : (Fin m → ℝ) × (Fin m → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      gammaPart (gammaTurn p.1.1.1 p.1.1.2 p.2) := by
    simp only [fun p : {q : (Fin m → ℝ) × (Fin m → ℝ) // IsOrthoPair q.1 q.2} × ℝ =>
      (coe_gammaTurn p.1.2 p.2).2]
    have := continuous_gammaMatrix m
    fun_prop
  exact continuous_induced_rng.2 ((h1.subtype_mk fun p => (gammaTurn _ _ _).1.1.2).prodMk
    (h2.subtype_mk fun p => (gammaTurn _ _ _).1.2.2))

/-- The pin group in gamma matrices. -/
def pinMatrices (m : ℕ) : Subgroup (gammaPairs m) :=
  Subgroup.closure {g | ∃ (e : Fin m → ℝ) (he : e ⬝ᵥ e = 1), reflectionPair e he = g}

theorem reflectionPair_mem {e : Fin m → ℝ} (he : e ⬝ᵥ e = 1) :
    reflectionPair e he ∈ pinMatrices m :=
  Subgroup.subset_closure ⟨e, he, rfl⟩

theorem gammaTurn_mem {u v : Fin m → ℝ} (h : IsOrthoPair u v) (t : ℝ) :
    gammaTurn u v t ∈ pinMatrices m := by
  rw [gammaTurn, dif_pos h]
  exact mul_mem (reflectionPair_mem _) (reflectionPair_mem _)

section Cover

variable (hm : 3 ≤ m)
include hm

/-- The full turn is the pair of one and minus one. -/
theorem gammaPart_fullTurn :
    gammaPart ((gammaTurnSystem m).fullTurn (by omega)) = -1 := by
  show gammaPart (gammaTurn _ _ _) = _
  rw [gammaPart_gammaTurn (isOrthoPair_single (by simp)), mul_div_cancel_left₀ _ two_ne_zero]
  simp

theorem turnGroup_le_pinMatrices : (gammaTurnSystem m).turnGroup hm 0 ≤ pinMatrices m := by
  refine (Subgroup.closure_le _).2 (Set.union_subset ?_ ?_)
  · rintro g rfl
    exact gammaTurn_mem (isOrthoPair_single (by simp)) _
  · rintro g ⟨u, -, v, -, t, h, rfl⟩
    exact gammaTurn_mem h t

/-- A product of two reflection pairs is a lifted rotation. -/
theorem reflectionPair_mul_mem {a b : Fin m → ℝ} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    reflectionPair a ha * reflectionPair b hb ∈ (gammaTurnSystem m).turnGroup hm 0 := by
  obtain ⟨w₀, hw₀⟩ := TurnSystem.exists_orthoPair hm hb
  obtain ⟨w, -, α, hw, rfl⟩ := exists_turn_eq ⊤ Submodule.mem_top Submodule.mem_top hb ha
    ⟨w₀, Submodule.mem_top, hw₀⟩
  have he : reflectionPair _ ha * reflectionPair b hb = gammaTurn b w (2 * α) := by
    rw [gammaTurn, dif_pos hw]
    exact gammaPairs_ext (by simp [reflectionPair]) (by simp [reflectionPair])
  rw [he]
  exact (gammaTurnSystem m).turn_mem_turnGroup_zero hm hw _

/-- An element of the pin group is a lifted rotation or one times a reflection pair. -/
theorem mem_turnGroup_or_mul_mem {r : Fin m → ℝ} (hr : r ⬝ᵥ r = 1) {g : gammaPairs m}
    (hg : g ∈ pinMatrices m) :
    g ∈ (gammaTurnSystem m).turnGroup hm 0 ∨
      reflectionPair r hr * g ∈ (gammaTurnSystem m).turnGroup hm 0 := by
  have step : ∀ {e : Fin m → ℝ} (he : e ⬝ᵥ e = 1) {y : gammaPairs m},
      y ∈ (gammaTurnSystem m).turnGroup hm 0 ∨
        reflectionPair r hr * y ∈ (gammaTurnSystem m).turnGroup hm 0 →
      reflectionPair e he * y ∈ (gammaTurnSystem m).turnGroup hm 0 ∨
        reflectionPair r hr * (reflectionPair e he * y) ∈ (gammaTurnSystem m).turnGroup hm 0 := by
    rintro e he y (hy | hy)
    · exact Or.inr (by rw [← mul_assoc]; exact mul_mem (reflectionPair_mul_mem hm hr he) hy)
    · refine Or.inl ?_
      have : reflectionPair e he * y =
          reflectionPair e he * reflectionPair r hr * (reflectionPair r hr * y) := by
        rw [mul_assoc, ← mul_assoc (reflectionPair r hr), reflectionPair_mul_self, one_mul]
      rw [this]
      exact mul_mem (reflectionPair_mul_mem hm he hr) hy
  induction hg using Subgroup.closure_induction_left with
  | one => exact Or.inl (one_mem _)
  | mul_left x hx y _ hy =>
    obtain ⟨e, he, rfl⟩ := hx
    exact step he hy
  | inv_mul_cancel x hx y _ hy =>
    obtain ⟨e, he, rfl⟩ := hx
    rw [inv_eq_of_mul_eq_one_right (reflectionPair_mul_self he)]
    exact step he hy

/-- The elements of determinant one of the pin group are lifted rotations. -/
theorem mem_turnGroup_of_det {g : gammaPairs m} (hg : g ∈ pinMatrices m)
    (hd : ((gammaPairsHom m g : orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det = 1) :
    g ∈ (gammaTurnSystem m).turnGroup hm 0 := by
  have hr : (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ)) ⬝ᵥ Pi.single ⟨0, by omega⟩ 1 = 1 := by simp
  rcases mem_turnGroup_or_mul_mem hm hr hg with h | h
  · exact h
  · exfalso
    have := (gammaTurnSystem m).det_mat_of_mem hm h
    rw [TurnSystem.mat_mul, det_mul] at this
    change (reflectionIn _).det * _ = _ at this
    rw [det_reflectionIn hr] at this
    change -1 * ((gammaPairsHom m g : orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det = 1
      at this
    rw [hd] at this
    norm_num at this

/-- Only one and the full turn of the pin group lie over the identity. -/
theorem eq_or_eq_of_gammaPairsHom_eq_one {g : gammaPairs m} (hg : g ∈ pinMatrices m)
    (h : gammaPairsHom m g = 1) : g = 1 ∨ g = (gammaTurnSystem m).fullTurn (by omega) :=
  (gammaTurnSystem m).eq_or_eq_of_π_eq_one hm (mem_turnGroup_of_det hm hg (by simp [h])) h

/-- The pin group covers `O(m)`. -/
theorem exists_gammaPairsHom_eq (A : orthogonalGroup (Fin m) ℝ) :
    ∃ g ∈ pinMatrices m, gammaPairsHom m g = A := by
  rcases mul_self_eq_one_iff.1 (det_mul_det_of_orthogonal A) with h | h
  · obtain ⟨g, hg, e⟩ := (gammaTurnSystem m).exists_π_eq hm h
    exact ⟨g, turnGroup_le_pinMatrices hm hg, e⟩
  · have hr : (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ)) ⬝ᵥ Pi.single ⟨0, by omega⟩ 1 = 1 := by
      simp
    set r := reflectionPair _ hr with hr'
    obtain ⟨g, hg, e⟩ := (gammaTurnSystem m).exists_π_eq hm (A := gammaPairsHom m r * A) (by
      rw [Submonoid.coe_mul, det_mul, h]
      show (reflectionIn _).det * (-1 : ℝ) = 1
      rw [det_reflectionIn hr]
      norm_num)
    refine ⟨r * g, mul_mem (reflectionPair_mem hr) (turnGroup_le_pinMatrices hm hg), ?_⟩
    change gammaPairsHom m g = _ at e
    rw [map_mul, e, ← mul_assoc, ← map_mul, hr', reflectionPair_mul_self, map_one, one_mul]

/-- The pin group is compact. -/
theorem isCompact_pinMatrices : IsCompact (pinMatrices m : Set (gammaPairs m)) := by
  have hr : (Pi.single (⟨0, by omega⟩ : Fin m) (1 : ℝ)) ⬝ᵥ Pi.single ⟨0, by omega⟩ 1 = 1 := by simp
  have hK := (gammaTurnSystem m).isCompact_turnGroup_zero hm continuous_gammaTurn
  have : (pinMatrices m : Set (gammaPairs m)) = ((gammaTurnSystem m).turnGroup hm 0 : Set _) ∪
      (fun y => reflectionPair _ hr * y) '' ((gammaTurnSystem m).turnGroup hm 0 : Set _) := by
    refine Set.Subset.antisymm (fun g hg => ?_) (Set.union_subset
      (turnGroup_le_pinMatrices hm) ?_)
    · rcases mem_turnGroup_or_mul_mem hm hr hg with h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, h, by simp only [← mul_assoc, reflectionPair_mul_self, one_mul]⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact mul_mem (reflectionPair_mem hr) (turnGroup_le_pinMatrices hm hy)
  rw [this]
  exact hK.union (hK.image (continuous_const.mul continuous_id))

end Cover

/-- The blockwise action of `diag(1, A)`. -/
theorem succDiag_mulVec (A : Matrix (Fin m) (Fin m) ℝ) (w : Fin (m + 1) → ℝ) :
    succDiag A *ᵥ w = Fin.cons (w 0) (A *ᵥ Fin.tail w) := by
  ext i
  induction i using Fin.cases with
  | zero => simp [mulVec, dotProduct, Fin.sum_univ_succ]
  | succ i => simp [mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

/-- The stabilisation of a pair doubles its gamma part. -/
def doubledPair (m : ℕ) : gammaPairs m →* gammaPairs (m + 1) where
  toFun p := ⟨(orthogonalGroup.succEmbedding m p.1.1,
      ⟨doubled (p.1.2 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ), by
        rw [mem_orthogonalGroup_iff, transpose_doubled, ← doubled_mul,
          (mem_orthogonalGroup_iff _ ℝ).1 p.1.2.2, doubled_one]⟩), by
    refine ⟨fun w => ?_, ?_⟩
    · simp only [orthogonalGroup.coe_succEmbedding, det_succDiag, succDiag_mulVec, gammaMatrix,
        Fin.tail_cons, Fin.cons_zero, doubled, transpose_quadBlock, transpose_zero, quadBlock_mul,
        smul_quadBlock, mul_zero, zero_mul, smul_zero, add_zero, zero_add, mul_smul_comm,
            smul_mul_assoc, p.2.1, p.2.2]
      simp only [smul_comm (w 0)]
    · simp only [orthogonalGroup.coe_succEmbedding, det_succDiag, gradingMatrix, doubled,
        transpose_quadBlock, transpose_zero, quadBlock_mul, smul_quadBlock, mul_zero, zero_mul,
            add_zero, zero_add,
        mul_neg, neg_mul, p.2.2, smul_neg, smul_zero, neg_zero]⟩
  map_one' := gammaPairs_ext
    (by show succDiag 1 = 1; exact succDiag_one) (doubled_one m)
  map_mul' p q := gammaPairs_ext (succDiag_mul _ _) (doubled_mul _ _)

theorem succDiag_reflectionIn (e : Fin m → ℝ) :
    succDiag (reflectionIn e) = reflectionIn (Fin.cons 0 e) := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [reflectionIn, vecMulVec_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, one_apply]

/-- The stabilisation maps the pin group into the next one. -/
theorem doubledPair_mem {g : gammaPairs m} (hg : g ∈ pinMatrices m) :
    doubledPair m g ∈ pinMatrices (m + 1) := by
  revert g
  show pinMatrices m ≤ (pinMatrices (m + 1)).comap (doubledPair m)
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨e, he, rfl⟩
  have he' : (Fin.cons 0 e : Fin (m + 1) → ℝ) ⬝ᵥ Fin.cons 0 e = 1 := by
    simp [dotProduct, Fin.sum_univ_succ] at he ⊢
    exact he
  show doubledPair m (reflectionPair e he) ∈ pinMatrices (m + 1)
  have : doubledPair m (reflectionPair e he) = reflectionPair (Fin.cons 0 e) he' :=
    gammaPairs_ext (succDiag_reflectionIn e) (gammaMatrix_cons_zero m e).symm
  rw [this]
  exact reflectionPair_mem he'

end SymmetryType

end
