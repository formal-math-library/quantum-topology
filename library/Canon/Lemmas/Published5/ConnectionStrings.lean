import Canon.Lemmas.Published5.OpenStrings
import Canon.Published5.Connection

/-!
# The open strings of a connection and of its contragredient
-/

open Filter Topology UniformSpace
open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

noncomputable section

namespace Published5.Connection

open PointedGraph PathSystem

variable {K L : PointedGraph} (α : Connection K L)

/-- The combinations of open strings of length `n`. -/
abbrev Level (n : ℕ) : Type := ∀ w, Matrix (α.paths.path n w) (L.paths.path n w) ℂ

variable {α} in
/-- A combination of open strings of length `n` as one of length `n + 1`. -/
def embed (n : ℕ) (x : α.Level n) : α.Level (n + 1) := fun w =>
  α.paths.rewrite n w * amplify L.Edge x w

/-- The embedding of open strings in coordinates. -/
theorem embed_apply {n : ℕ} (x : α.Level n) {v v' : K.Vertex} {w w' : L.Vertex}
    (ξ : K.Path n v) (k : K.Edge v v') (m' : α.Edge v' w') (η : L.Path n w) (l : L.Edge w w') :
    embed n x w' ⟨v', ⟨v, ξ, k⟩, m'⟩ ⟨w, η, l⟩ = ∑ m, α.val k m m' l * x w ⟨v, ξ, m⟩ η := by
  refine (mul_amplify_apply x w' (α.paths.rewrite n w') _ w η l).trans ?_
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single v (fun v₁ _ h => ?_)
    fun h => absurd (Finset.mem_univ v) h).trans ?_)
  · refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_left ?_ _
    exact exchange_apply_of_ne (c := α.matrix) w' h.symm ξ q.1 k m' q.2 l
  · refine (Fintype.sum_prod_type _).trans ((Finset.sum_eq_single ξ (fun ξ₁ _ h => ?_)
      fun h => absurd (Finset.mem_univ ξ) h).trans ?_)
    · refine Finset.sum_eq_zero fun m _ => mul_eq_zero_of_left ?_ _
      exact (exchange_apply (c := α.matrix) w' v ξ ξ₁ k m' m l).trans (if_neg h.symm)
    · refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
      exact (exchange_apply (c := α.matrix) w' v ξ ξ k m' m l).trans (if_pos rfl)

/-- A vertical edge makes the eigenvalues of the two graphs agree. -/
theorem norm_eq {v : K.Vertex} {w : L.Vertex} (m : α.Edge v w) : K.norm = L.norm := by
  have hc : ∀ x z, ∑ y, Fintype.card (K.Edge x y) * Fintype.card (α.Edge y z) =
      ∑ w, Fintype.card (α.Edge x w) * Fintype.card (L.Edge w z) := fun x z => by
    have h1 := congrArg Matrix.trace (α.matrix_mul_conjTranspose x z)
    have h2 := congrArg Matrix.trace (α.conjTranspose_mul_matrix x z)
    rw [Matrix.trace_mul_comm, h2, Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at h1
    simpa only [Fintype.card_sigma, Fintype.card_prod] using h1.symm
  have hs : ∀ y, ∑ x, K.weight x * Fintype.card (K.Edge x y) = K.norm * K.weight y := fun y => by
    rw [← K.sum_weight y]
    exact Finset.sum_congr rfl fun x _ => by
      rw [mul_comm, Fintype.card_congr (revEquiv x y)]
  have h1 : ∑ x, ∑ z, K.weight x * L.weight z *
      ∑ y, (Fintype.card (K.Edge x y) * Fintype.card (α.Edge y z) : ℝ) =
        K.norm * ∑ y, ∑ z, K.weight y * L.weight z * Fintype.card (α.Edge y z) := by
    simp only [Finset.mul_sum]
    refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans <| Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun y _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← hs, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h2 : ∑ x, ∑ z, K.weight x * L.weight z *
      ∑ w, (Fintype.card (α.Edge x w) * Fintype.card (L.Edge w z) : ℝ) =
        L.norm * ∑ y, ∑ z, K.weight y * L.weight z * Fintype.card (α.Edge y z) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun w _ => ?_
    have : ∀ c d : ℝ, L.norm * (c * L.weight w * d) = c * (L.norm * L.weight w) * d :=
      fun c d => by ring
    rw [this, ← L.sum_weight w, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have h3 : 0 < ∑ y, ∑ z, K.weight y * L.weight z * Fintype.card (α.Edge y z) := by
    have h4 : ∀ y z, 0 ≤ K.weight y * L.weight z * Fintype.card (α.Edge y z) := fun y z =>
      mul_nonneg (mul_pos (K.weight_pos y) (L.weight_pos z)).le (Nat.cast_nonneg _)
    refine Finset.sum_pos' (fun y _ => Finset.sum_nonneg fun z _ => h4 y z)
      ⟨v, Finset.mem_univ v, ?_⟩
    refine Finset.sum_pos' (fun z _ => h4 v z) ⟨w, Finset.mem_univ w, ?_⟩
    exact mul_pos (mul_pos (K.weight_pos v) (L.weight_pos w))
      (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨m⟩))
  refine mul_right_cancel₀ h3.ne' (h1.symm.trans (Eq.trans ?_ h2))
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => congrArg _ ?_
  exact_mod_cast hc x z

variable {α} {n : ℕ}

/-- An open string read in the contragredient connection. -/
def flip (x : α.Level n) : α.contragredient.Level n := fun v => Matrix.of fun p ξ =>
  √(L.weight p.1 / K.weight v) * conj (x p.1 ⟨v, ξ, p.2.2⟩ p.2.1)

/-- An open string of the contragredient connection read in the connection. -/
def unflip (y : α.contragredient.Level n) : α.Level n := fun w => Matrix.of fun p η =>
  √(K.weight p.1 / L.weight w) * conj (y p.1 ⟨w, η, p.2.2⟩ p.2.1)

theorem sqrt_mul_sqrt_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : √(a / b) * √(b / a) = 1 := by
  rw [← Real.sqrt_mul (div_pos ha hb).le]
  have : a / b * (b / a) = 1 := by field_simp
  rw [this, Real.sqrt_one]

theorem unflip_flip (x : α.Level n) : unflip (flip x) = x := by
  funext w
  ext ⟨v, ξ, m⟩ η
  show (√(K.weight v / L.weight w) : ℂ) * conj (√(L.weight w / K.weight v) *
    conj (x w ⟨v, ξ, m⟩ η)) = x w ⟨v, ξ, m⟩ η
  rw [map_mul, Complex.conj_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    sqrt_mul_sqrt_inv (K.weight_pos v) (L.weight_pos w), Complex.ofReal_one, one_mul]

theorem flip_unflip (y : α.contragredient.Level n) : flip (unflip y) = y := by
  funext v
  ext ⟨w, η, m⟩ ξ
  show (√(L.weight w / K.weight v) : ℂ) * conj (√(K.weight v / L.weight w) *
    conj (y v ⟨w, η, m⟩ ξ)) = y v ⟨w, η, m⟩ ξ
  rw [map_mul, Complex.conj_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    sqrt_mul_sqrt_inv (L.weight_pos w) (K.weight_pos v), Complex.ofReal_one, one_mul]

theorem sqrt_mul_conj_val_mul {v v' : K.Vertex} {w w' : L.Vertex} (k : K.Edge v v')
    (m : α.Edge v w) (m' : α.Edge v' w') (l : L.Edge w w') (c : ℂ) :
    (√(L.weight w' / K.weight v') : ℂ) * conj (α.val k m m' l * c) =
      α.val (K.rev k) m' m (L.rev l) * (√(L.weight w / K.weight v) * conj c) := by
  have h : √(L.weight w' / K.weight v') = √(K.weight v * L.weight w' / (K.weight v' * L.weight w)) *
      √(L.weight w / K.weight v) := by
    have := K.weight_pos v
    have := K.weight_pos v'
    have := L.weight_pos w
    have := L.weight_pos w'
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [α.val_rev, map_mul, h, Complex.ofReal_mul]
  ring

/-- The renormalised connection embeds the flipped open strings. -/
theorem flip_embed (x : α.Level n) : flip (embed n x) = embed n (flip x) := by
  funext v'
  ext ⟨w', ⟨w, η, l⟩, m'⟩ ⟨v, ξ, k⟩
  refine Eq.trans ?_ (embed_apply α.contragredient (flip x) η l m' ξ k).symm
  refine (congrArg (fun c => (√(L.weight w' / K.weight v') : ℂ) * conj c)
    (embed_apply α x ξ k m' η l)).trans ?_
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => sqrt_mul_conj_val_mul k m m' l _

theorem unflip_embed (y : α.contragredient.Level n) :
    unflip (embed n y) = embed n (unflip y) := by
  rw [← unflip_flip (embed n (unflip y)), flip_embed, flip_unflip]

/-- Multiplication by a string from the left is multiplication by its adjoint from the right. -/
theorem flip_mul (a : ∀ v, Matrix (K.paths.path n v) (K.paths.path n v) ℂ) (x : α.Level n)
    (v : K.Vertex) :
    flip (fun w => amplify α.Edge a w * x w : α.Level n) v = flip x v * (a v)ᴴ := by
  ext ⟨w, η, m⟩ ξ
  refine (congrArg (fun c => (√(L.weight w / K.weight v) : ℂ) * conj c)
    (amplify_mul_apply a w (x w) v ξ m η)).trans ?_
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ' _ => ?_
  rw [map_mul]
  exact (mul_left_comm _ _ _).trans (mul_comm _ _)

theorem weight_mul_conj_mul {v : K.Vertex} {w : L.Vertex} (c d : ℂ) :
    (K.weight v : ℂ) * (conj (√(L.weight w / K.weight v) * conj c) *
      (√(L.weight w / K.weight v) * conj d)) = L.weight w * (conj d * c) := by
  have h : K.weight v * (√(L.weight w / K.weight v) * √(L.weight w / K.weight v)) = L.weight w := by
    rw [Real.mul_self_sqrt (div_pos (L.weight_pos w) (K.weight_pos v)).le,
      mul_div_cancel₀ _ (K.weight_pos v).ne']
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  push_cast at h'
  rw [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination c * conj d * h'

theorem sum_weight_mul_trace_flip (x y : α.Level n) :
    ∑ v, (K.weight v : ℂ) * ((flip x v)ᴴ * flip y v).trace =
      ∑ w, ∑ v, ∑ ξ, ∑ η, ∑ m : α.Edge v w,
        (L.weight w : ℂ) * (conj (y w ⟨v, ξ, m⟩ η) * x w ⟨v, ξ, m⟩ η) := by
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) Finset.sum_comm
  refine Eq.trans ?_ Finset.sum_comm
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun w _ =>
    (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun η _ =>
      Finset.sum_congr rfl fun m _ => ?_))
  exact weight_mul_conj_mul _ _

theorem sum_weight_mul_trace (x y : α.Level n) :
    ∑ w, (L.weight w : ℂ) * ((y w)ᴴ * x w).trace =
      ∑ w, ∑ v, ∑ ξ, ∑ η, ∑ m : α.Edge v w,
        (L.weight w : ℂ) * (conj (y w ⟨v, ξ, m⟩ η) * x w ⟨v, ξ, m⟩ η) := by
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Eq.trans ?_ (Finset.sum_comm.trans (Finset.sum_congr rfl fun v _ => Finset.sum_comm))
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  exact (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun v _ => Fintype.sum_prod_type _)

/-- Flipping keeps the inner products. -/
theorem stringTrace_flip (x y : α.Level n) : (stringTrace n fun v => (flip x v)ᴴ * flip y v) =
    stringTrace n fun w => (y w)ᴴ * x w := by
  refine (stringTrace_apply n _).trans (Eq.trans ?_ (stringTrace_apply n _).symm)
  rw [sum_weight_mul_trace_flip, sum_weight_mul_trace]
  by_cases h : ∃ v w, Nonempty (α.Edge v w)
  · obtain ⟨v, w, ⟨m⟩⟩ := h
    rw [α.norm_eq m]
  · have h0 : ∀ v w, IsEmpty (α.Edge v w) := fun v w => not_nonempty_iff.1 fun m => h ⟨v, w, m⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero, mul_zero]

end Published5.Connection
