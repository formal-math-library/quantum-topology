/-
The maps of the sweep are piecewise rational.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.RationalFamily
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Frame
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.Positions

/-!
# The maps between the chains at a jump

Refining a frame along a flag, coarsening a chain, and reading the flag off a refined chain are
made of images, preimages, suprema and tuples, finitely many as high powers of `x` vanish.  So
they give rational families of subspaces when the frame is piecewise rational.

## Main definitions

* `SkeinStructure.PlaneCurve.unrefineFlag`: the flag above a frame read off a chain.

## Main results

* `SkeinStructure.PlaneCurve.IsRationalFamily.coarsen`,
  `SkeinStructure.PlaneCurve.IsRationalFamily.refineFlag`,
  `SkeinStructure.PlaneCurve.IsRationalFamily.unrefineFlag`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} {μ : YoungDiagram} {D J l : ℕ} {σ : ℤ} {τ : Type}
  {X : Set (τ → ℝ)}

variable (f μ D J l σ) in
/-- The flag above a frame read off a chain at the index `J - σ`. -/
def unrefineFlag (b : μ.cells → ChainWindow f l → ℂ)
    (P : Submodule ℂ (Fin D × ChainWindow f l → ℂ)) : Submodule ℂ (μ.cells × μ.cells → ℂ) :=
  tupleSubspace fun q : μ.cells => ⨆ p : μ.cells,
    gradePiece (frameDegree μ D J) (frameDegree μ D J p) ⊓
      (periodic (chainBound f.natDegree l) f.natDegree D
        (fun u => P.map (LinearMap.funLeft ℂ ℂ (Prod.mk u)))
        ((D : ℤ) + cellResidue D J p.1 + σ * content q.1).toNat).comap
        (mulX (chainBound f.natDegree l) f.natDegree ∘ₗ Fintype.linearCombination ℂ b)

/-- A supremum over a condition which does not depend on the point. -/
theorem IsRationalFamily.iSup_prop {ι : Type} [Fintype ι] [DecidableEq ι]
    {Φ : (τ → ℝ) → Submodule ℂ (ι → ℂ)} (h : IsRationalFamily Φ X) (P : Prop) :
    IsRationalFamily (fun x => ⨆ _ : P, Φ x) X := by
  by_cases hP : P
  · simpa [hP] using h
  · simpa [hP] using IsRationalFamily.const (⊥ : Submodule ℂ (ι → ℂ)) X

/-- A supremum over the natural numbers of families that vanish from some index on. -/
theorem IsRationalFamily.iSup_nat {ι : Type} [Fintype ι] [DecidableEq ι]
    {Φ : ℕ → (τ → ℝ) → Submodule ℂ (ι → ℂ)} (h : ∀ q, IsRationalFamily (Φ q) X)
    (hX : IsConstructible X) (M : ℕ) (hM : ∀ q, M ≤ q → ∀ x ∈ X, Φ q x = ⊥) :
    IsRationalFamily (fun x => ⨆ q, Φ q x) X := by
  refine (IsRationalFamily.iSup (fun q : Fin M => h q) hX).congr fun x hx => ?_
  refine le_antisymm (iSup_le fun q => ?_) (iSup_le fun q => le_iSup_of_le (q : ℕ) le_rfl)
  by_cases hq : q < M
  · exact le_iSup (fun q : Fin M => Φ q x) ⟨q, hq⟩
  · simp [hM q (not_lt.1 hq) x hx]

/-- The periodic extension of a rational tuple. -/
theorem IsRationalFamily.periodic {L n : ℕ} {Φ : (τ → ℝ) → Submodule ℂ (Fin D × Fin L × Fin n → ℂ)}
    (h : IsRationalFamily Φ X) (hX : IsConstructible X) (u : ℕ) :
    IsRationalFamily (fun x => periodic L n D
      (fun v => (Φ x).map (LinearMap.funLeft ℂ ℂ (Prod.mk v))) u) X := by
  unfold SkeinStructure.PlaneCurve.periodic
  by_cases hD : 0 < D
  · simpa only [dif_pos hD] using (h.map_const hX _).map_const hX _
  · simpa only [dif_neg hD] using IsRationalFamily.const _ X

/-- The matrix of the combinations of a frame. -/
theorem toLin'_frameMatrix (b : μ.cells → ChainWindow f l → ℂ) :
    (Matrix.of fun i p => b p i).toLin' = Fintype.linearCombination ℂ b := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- A fixed map after the combinations of a piecewise rational frame is piecewise rational. -/
theorem isPiecewiseRationalOn_comp_frame {b : (τ → ℝ) → μ.cells → ChainWindow f l → ℂ}
    (hb : ∀ p i, IsPiecewiseRationalOn (fun x => b x p i) X)
    (T : End ℂ (ChainWindow f l → ℂ)) (i : ChainWindow f l) (p : μ.cells) :
    IsPiecewiseRationalOn
      (fun x => (LinearMap.toMatrix' T * Matrix.of fun i p => b x p i) i p) X :=
  isPiecewiseRationalOn_mul_apply (A := fun _ : τ → ℝ => LinearMap.toMatrix' T)
    (B := fun x => (Matrix.of fun i p => b x p i : Matrix (ChainWindow f l) μ.cells ℂ))
    (fun i k => IsPiecewiseRationalOn.const (LinearMap.toMatrix' T i k) X) (fun i p => hb p i) i p

/-- **Coarsening is piecewise rational.** -/
theorem IsRationalFamily.coarsen (hD : 0 < D) (hμ : μ.cells.card = f.natDegree)
    (hσ : σ = 1 ∨ σ = -1) {Φ : (τ → ℝ) → Submodule ℂ (Fin D × ChainWindow f l → ℂ)}
    (h : IsRationalFamily Φ X) (hX : IsConstructible X) :
    IsRationalFamily (fun x => coarsen f μ D J l σ (Φ x)) X := by
  set L := chainBound f.natDegree l
  refine IsRationalFamily.tuple (fun v => IsRationalFamily.comap_const ?_ hX _) hX
  refine IsRationalFamily.iSup_nat (fun q => IsRationalFamily.iSup (fun p =>
    (h.periodic hX _).iSup_prop _) hX) hX (L + f.natDegree) fun q hq x _ => ?_
  refine iSup_eq_bot.2 fun p => iSup_eq_bot.2 fun _ => ?_
  rw [SkeinStructure.PlaneCurve.periodic, dif_pos hD, mulX_pow_eq_zero, Submodule.map_zero]
  rw [Nat.le_div_iff_mul_le hD]
  have hc := abs_lt.1 (abs_content_lt_card p.2)
  rw [hμ] at hc
  have h0 : (0 : ℤ) ≤ L * D := by positivity
  have hr : (0 : ℤ) ≤ cellResidue D J p.1 := Int.natCast_nonneg _
  have h1 : (L + f.natDegree : ℤ) * D ≤ q * D :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hq) (Int.natCast_nonneg _)
  have h2 : (f.natDegree : ℤ) ≤ f.natDegree * D :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (by exact_mod_cast hD)
  rw [Int.le_toNat] <;> rcases hσ with rfl | rfl <;> push_cast <;> linarith

/-- **Refining is piecewise rational.** -/
theorem IsRationalFamily.refineFlag {b : (τ → ℝ) → μ.cells → ChainWindow f l → ℂ}
    {Φ : (τ → ℝ) → Submodule ℂ (μ.cells × μ.cells → ℂ)} (h : IsRationalFamily Φ X)
    (hb : ∀ p i, IsPiecewiseRationalOn (fun x => b x p i) X) (hX : IsConstructible X) :
    IsRationalFamily (fun x => refineFlag f μ D J l σ (b x) (Φ x)) X := by
  refine IsRationalFamily.tuple (fun u => ?_) hX
  refine IsRationalFamily.iSup_nat (fun q => IsRationalFamily.iSup (fun p =>
    IsRationalFamily.iSup_prop ?_ _) hX) hX (chainBound f.natDegree l) fun q hq x _ => ?_
  · have := ((h.map_const hX (LinearMap.funLeft ℂ ℂ (Prod.mk p))).inf
      (IsRationalFamily.const (gradePiece (frameDegree μ D J) (frameDegree μ D J p)) X) hX).map hX
        (isPiecewiseRationalOn_comp_frame hb (mulX (chainBound f.natDegree l) f.natDegree ^ q))
    simpa only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', toLin'_frameMatrix] using this
  · simp [mulX_pow_eq_zero hq]

/-- **Reading the flag is piecewise rational.** -/
theorem IsRationalFamily.unrefineFlag {b : (τ → ℝ) → μ.cells → ChainWindow f l → ℂ}
    {Φ : (τ → ℝ) → Submodule ℂ (Fin D × ChainWindow f l → ℂ)} (h : IsRationalFamily Φ X)
    (hb : ∀ p i, IsPiecewiseRationalOn (fun x => b x p i) X) (hX : IsConstructible X) :
    IsRationalFamily (fun x => unrefineFlag f μ D J l σ (b x) (Φ x)) X := by
  refine IsRationalFamily.tuple (fun q => IsRationalFamily.iSup (fun p =>
    (IsRationalFamily.const _ X).inf ?_ hX) hX) hX
  have := (h.periodic hX
      ((D : ℤ) + cellResidue D J p.1 + σ * content q.1).toNat).comap hX
    (isPiecewiseRationalOn_comp_frame hb (mulX (chainBound f.natDegree l) f.natDegree))
  simpa only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', toLin'_frameMatrix] using this

end SkeinStructure.PlaneCurve

end
