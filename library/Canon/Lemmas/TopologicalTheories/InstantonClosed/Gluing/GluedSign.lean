/-
The relative sign of glued borders.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.InstantonFloer.RelSignCocycle
import Mathlib.Topology.Instances.Matrix

/-!
# The sign of glued borders

Two borders glued from pieces are compared by a matrix.  If, as the glueing is stretched, the
solutions that give its columns tend to those of the pieces, with no interaction, then the
determinant tends to the product of those of the pieces, so in the end the relative sign of the
glued borders is the product of the two signs.

* `FarTopology.InstantonClosed.tendsto_det_compMatrix_append`: the determinant.
* `FarTopology.InstantonClosed.eventually_relSign_eq_sign`: the sign.
-/

open Filter Topology SingularInstanton

noncomputable section

namespace FarTopology.InstantonClosed

variable {U T X : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {μ₁ ν₁ μ₂ ν₂ : ℕ}

/-- The matrix with the entries of `1` plus the columns of solutions `p` and differences `q`. -/
def compColumns {μ ν : ℕ} (M : Matrix (Fin ν) (Fin μ) ℝ)
    (p : Fin μ ⊕ Fin ν → Fin μ → ℝ) (q : Fin μ ⊕ Fin ν → Fin ν → ℝ) :
    Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ :=
  1 + Matrix.of fun l k => Sum.elim (p k) (q k + M.mulVec (p k)) l

/-- The reindexing of the unknowns and equations of two pieces. -/
def pieceEquiv (μ₁ ν₁ μ₂ ν₂ : ℕ) :
    (Fin μ₁ ⊕ Fin ν₁) ⊕ (Fin μ₂ ⊕ Fin ν₂) ≃ Fin (μ₁ + μ₂) ⊕ Fin (ν₁ + ν₂) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

/-- The matrix of two borders put side by side. -/
def blockMatrix (M : Matrix (Fin ν₁) (Fin μ₁) ℝ) (N : Matrix (Fin ν₂) (Fin μ₂) ℝ) :
    Matrix (Fin (ν₁ + ν₂)) (Fin (μ₁ + μ₂)) ℝ :=
  Matrix.of fun i j =>
    Fin.addCases (fun i₁ => Fin.addCases (M i₁) 0 j) (fun i₂ => Fin.addCases 0 (N i₂) j) i

/-- The right hand sides of the columns of the comparison of two borders. -/
def columnData {μ ν : ℕ} (ψ ψ' : Fin μ → T) : Fin μ ⊕ Fin ν → T × (Fin ν → ℝ) :=
  Sum.elim (fun j => (ψ j - ψ' j, 0)) fun i => (0, Pi.single i 1)

/-- The columns of a block matrix, glued from those of the blocks. -/
theorem blockMatrix_mulVec (M : Matrix (Fin ν₁) (Fin μ₁) ℝ) (N : Matrix (Fin ν₂) (Fin μ₂) ℝ)
    (p : Fin μ₁ → ℝ) (p' : Fin μ₂ → ℝ) :
    (blockMatrix M N).mulVec (Fin.append p p') = Fin.append (M.mulVec p) (N.mulVec p') := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp [blockMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_add]

/-- Differences of block matrices are block matrices. -/
theorem blockMatrix_sub (M M' : Matrix (Fin ν₁) (Fin μ₁) ℝ) (N N' : Matrix (Fin ν₂) (Fin μ₂) ℝ) :
    blockMatrix M N - blockMatrix M' N' = blockMatrix (M - M') (N - N') := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> simp [blockMatrix]

variable {D : X → U → T} {U0 : Set U}

omit [Module ℝ U] in
/-- **The determinant of the comparison of glued borders tends to the product.** -/
theorem tendsto_det_compMatrix_append {l : Filter X}
    (M M' : Matrix (Fin ν₁) (Fin μ₁) ℝ) (N N' : Matrix (Fin ν₂) (Fin μ₂) ℝ)
    (ψ ψ' : X → Fin (μ₁ + μ₂) → T) (Q Q' : X → U → Fin (ν₁ + ν₂) → ℝ)
    (p₁ : Fin μ₁ ⊕ Fin ν₁ → Fin μ₁ → ℝ) (q₁ : Fin μ₁ ⊕ Fin ν₁ → Fin ν₁ → ℝ)
    (p₂ : Fin μ₂ ⊕ Fin ν₂ → Fin μ₂ → ℝ) (q₂ : Fin μ₂ ⊕ Fin ν₂ → Fin ν₂ → ℝ)
    (S : X → (Fin μ₁ ⊕ Fin ν₁) ⊕ (Fin μ₂ ⊕ Fin ν₂) → U × (Fin (μ₁ + μ₂) → ℝ))
    (hS : ∀ x k, S x k = Border.solve (D x) U0 (ψ' x) (Q' x) (blockMatrix M' N')
      (columnData (ψ x) (ψ' x) (pieceEquiv μ₁ ν₁ μ₂ ν₂ k)))
    (hp₁ : ∀ k, Tendsto (fun x => (S x (.inl k)).2) l (𝓝 (Fin.append (p₁ k) 0)))
    (hq₁ : ∀ k, Tendsto (fun x => Q x (S x (.inl k)).1 - Q' x (S x (.inl k)).1) l
      (𝓝 (Fin.append (q₁ k) 0)))
    (hp₂ : ∀ k, Tendsto (fun x => (S x (.inr k)).2) l (𝓝 (Fin.append 0 (p₂ k))))
    (hq₂ : ∀ k, Tendsto (fun x => Q x (S x (.inr k)).1 - Q' x (S x (.inr k)).1) l
      (𝓝 (Fin.append 0 (q₂ k)))) :
    Tendsto (fun x => (Border.compMatrix (D x) U0 (ψ x) (ψ' x) (Q x) (Q' x) (blockMatrix M N)
        (blockMatrix M' N')).det) l
      (𝓝 ((compColumns (M - M') p₁ q₁).det * (compColumns (N - N') p₂ q₂).det)) := by
  set e := pieceEquiv μ₁ ν₁ μ₂ ν₂
  have hdet : ∀ x, (Border.compMatrix (D x) U0 (ψ x) (ψ' x) (Q x) (Q' x) (blockMatrix M N)
      (blockMatrix M' N')).det = ((1 : Matrix _ _ ℝ) + Matrix.of fun l k =>
        Sum.elim (S x k).2 (Q x (S x k).1 - Q' x (S x k).1 +
          (blockMatrix (M - M') (N - N')).mulVec (S x k).2) (e l)).det := fun x => by
    rw [← Matrix.det_submatrix_equiv_self e]
    congr 1
    ext l k
    simp [Border.compMatrix, columnData, hS, blockMatrix_sub, Matrix.one_apply, e.injective.eq_iff]
  simp only [hdet]
  rw [← Matrix.det_fromBlocks_zero₂₁ (compColumns (M - M') p₁ q₁) 0 (compColumns (N - N') p₂ q₂)]
  set K := blockMatrix (M - M') (N - N') with hK
  let P : (Fin μ₁ ⊕ Fin ν₁) ⊕ (Fin μ₂ ⊕ Fin ν₂) → Fin (μ₁ + μ₂) → ℝ :=
    Sum.elim (fun k => Fin.append (p₁ k) 0) fun k => Fin.append 0 (p₂ k)
  let Y : (Fin μ₁ ⊕ Fin ν₁) ⊕ (Fin μ₂ ⊕ Fin ν₂) → Fin (ν₁ + ν₂) → ℝ :=
    Sum.elim (fun k => Fin.append (q₁ k) 0) fun k => Fin.append 0 (q₂ k)
  have hlim : Matrix.fromBlocks (compColumns (M - M') p₁ q₁) 0 0
      (compColumns (N - N') p₂ q₂) =
      1 + Matrix.of fun l k => Sum.elim (P k) (Y k + K.mulVec (P k)) (e l) := by
    ext l k
    rcases k with k | k <;> rcases l with (j | i) | (j | i) <;>
      simp [P, Y, hK, e, pieceEquiv, compColumns, blockMatrix_mulVec, Matrix.one_apply]
  have hP : ∀ k, Tendsto (fun x => (S x k).2) l (𝓝 (P k)) := Sum.rec hp₁ hp₂
  have hY : ∀ k, Tendsto (fun x => Q x (S x k).1 - Q' x (S x k).1) l (𝓝 (Y k)) :=
    Sum.rec hq₁ hq₂
  rw [hlim]
  refine ((Continuous.matrix_det continuous_id).tendsto _).comp ?_
  refine tendsto_const_nhds.add (tendsto_pi_nhds.2 fun l' => tendsto_pi_nhds.2 fun k => ?_)
  show Tendsto (fun x => Sum.elim (S x k).2
    (Q x (S x k).1 - Q' x (S x k).1 + K.mulVec (S x k).2) (e l')) l _
  rcases h : e l' with j | i
  · simpa [h] using tendsto_pi_nhds.1 (hP k) j
  · simpa [h] using tendsto_pi_nhds.1 ((hY k).add
      (((Continuous.matrix_mulVec continuous_const continuous_id).tendsto _).comp (hP k))) i

/-- **The relative sign of glued borders.**  If the determinant tends to a number which is not
zero, the sign is in the end the sign of that number. -/
theorem eventually_relSign_eq_sign {l : Filter X} {W : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q0 : Set (U → ℝ)} (hD : ∀ x, IsLinearMap ℝ fun u : W => D x u) {f g : X → Border U T}
    (hf : ∀ x, (f x).IsFraming (D x) W T0 Q0) (hg : ∀ x, (g x).IsFraming (D x) W T0 Q0)
    (hm : ∀ x, (f x).m = (g x).m) (hn : ∀ x, (f x).n = (g x).n) {d : ℝ} (hd : d ≠ 0)
    (h : Tendsto (fun x => (Border.compMatrix (D x) (W : Set U) ((f x).padψ (f x).m)
      ((g x).padψ (f x).m) ((f x).padQ (f x).n) ((g x).padQ (f x).n)
      ((f x).padM (f x).m (f x).n) ((g x).padM (f x).m (f x).n)).det) l (𝓝 d)) :
    ∀ᶠ x in l, relSign (D x) (W : Set U) T0 Q0 (f x) (g x) = (SignType.sign d : ℤ) := by
  have hs : ∀ᶠ y in 𝓝 d, SignType.sign y = SignType.sign d := by
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · filter_upwards [eventually_lt_nhds hneg] with y hy
      rw [sign_neg hy, sign_neg hneg]
    · filter_upwards [eventually_gt_nhds hpos] with y hy
      rw [sign_pos hy, sign_pos hpos]
  filter_upwards [h.eventually hs] with x hx
  rw [relSign_eq (hD x) (hf x) (hg x) (a := 0) (b := 0) (μ := (f x).m) (ν := (f x).n) rfl rfl
    (hm x) (hn x), hx]

end FarTopology.InstantonClosed

end
