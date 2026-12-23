import Canon.Lemmas.Published5.PointedGraph
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The matrices of products and reflections of cells
-/

open scoped ComplexConjugate Matrix

noncomputable section

namespace Published5

/-- The values of the cells that are cut into two cells, one above the other. -/
theorem cellMatrix_prod {V V' W W' X X' : Type} [DecidableEq W] [Fintype W] [DecidableEq W']
    [Fintype W'] {top : V → V' → Type} {left₁ : V → W → Type} {right₁ : V' → W' → Type}
    {mid : W → W' → Type} {left₂ : W → X → Type} {right₂ : W' → X' → Type} {bottom : X → X' → Type}
    [∀ v w, DecidableEq (left₁ v w)] [∀ v w, Fintype (left₁ v w)] [∀ w w', Fintype (mid w w')]
    [∀ w x, DecidableEq (right₂ w x)] [∀ w x, Fintype (right₂ w x)]
    (a : ∀ {x y z w}, top x y → left₁ x z → right₁ y w → mid z w → ℂ)
    (b : ∀ {x y z w}, mid x y → left₂ x z → right₂ y w → bottom z w → ℂ) (x : V) (u : X') :
    cellMatrix (left := fun x => Prolong (left₁ x) left₂)
    (right := fun y => Prolong (right₁ y) right₂)
        (fun k m m' l => ∑ h, a k m.2.1 m'.2.1 h * b h m.2.2 m'.2.2 l) x u =
      Matrix.submatrix (amplify right₂ (cellMatrix @a x) u * exchange (left₁ x) (cellMatrix @b) u)
        prolongAssoc.symm id := by
  ext ⟨y, k, z', m', p'⟩ ⟨u', ⟨z, m, p⟩, l⟩
  refine Eq.trans ?_ (amplify_mul_apply (cellMatrix @a x) u _ z'
    (⟨y, k, m'⟩ : Prolong (top x) right₁ z') p' _).symm
  rw [Fintype.sum_sigma, Finset.sum_eq_single z, Fintype.sum_prod_type, Finset.sum_eq_single m]
  · refine Finset.sum_congr rfl fun h _ => congrArg (a k m m' h * ·) ?_
    exact ((exchange_apply (c := cellMatrix @b) u z m m h p' p l).trans (if_pos rfl)).symm
  · refine fun m₁ _ hm => Finset.sum_eq_zero fun h _ => mul_eq_zero_of_right _ ?_
    exact (exchange_apply (c := cellMatrix @b) u z m₁ m h p' p l).trans (if_neg hm)
  · exact fun h => absurd (Finset.mem_univ m) h
  · refine fun z₁ _ hz => Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_
    exact exchange_apply_of_ne (c := cellMatrix @b) u hz q.1 m q.2 p' p l
  · exact fun h => absurd (Finset.mem_univ z) h

theorem sqrt_div_mul_sqrt_div {a b c d e f : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) : √(a * d / (b * c)) = √(a * f / (b * e)) * √(e * d / (f * c)) := by
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem sqrt_div_mul_sqrt_div_inv {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    √(a * b / (c * d)) * √(d * c / (b * a)) = 1 := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
  congr 1
  field_simp

/-- The cells of a trivial connection. -/
theorem cellMatrix_one {V : Type} {E : V → V → Type} [∀ v w, DecidableEq (E v w)] (x w : V) :
    cellMatrix (top := E) (left := fun x z => PLift (x = z)) (right := fun y w => PLift (y = w))
        (bottom := E) (fun k m m' l => if m'.down ▸ m.down ▸ k = l then 1 else 0) x w =
      (1 : Matrix (E x w) (E x w) ℂ).submatrix (prolongRefl (E x) w) (reflProlong E x w) := by
  ext ⟨y, k, ⟨rfl⟩⟩ ⟨z, ⟨rfl⟩, l⟩
  exact (Matrix.one_apply).symm

namespace PointedGraph

variable {K : PointedGraph}

/-- A pair of consecutive edges read backwards. -/
def turnEquiv {V : Type} (E : V → K.Vertex → Type) (x : K.Vertex) (v : V) :
    Prolong (K.Edge x) (fun y v => E v y) v ≃ Prolong (E v) K.Edge x :=
  Equiv.sigmaCongrRight fun y => (Equiv.prodComm _ _).trans
    ((Equiv.refl _).prodCongr (revEquiv x y))

/-- A pair of consecutive edges read backwards. -/
def turnEquiv' {V : Type} (E : K.Vertex → V → Type) (x : V) (v : K.Vertex) :
    Prolong (fun y => E y x) K.Edge v ≃ Prolong (K.Edge v) E x :=
  Equiv.sigmaCongrRight fun y => (Equiv.prodComm _ _).trans
    ((revEquiv y v).prodCongr (Equiv.refl _))

/-- The cells turned upside down. -/
theorem cellMatrix_turn {L : PointedGraph} {E : K.Vertex → L.Vertex → Type}
    (a : ∀ {x y z w}, K.Edge x y → E x z → E y w → L.Edge z w → ℂ) (w : L.Vertex) (v : K.Vertex) :
    cellMatrix (left := fun w v => E v w) (right := fun w v => E v w)
        (fun l m m' k => a (K.rev k) m' m (L.rev l)) w v =
      (cellMatrix @a v w)ᵀ.submatrix (turnEquiv E w v) (turnEquiv' E w v) :=
  rfl

end PointedGraph

end Published5
