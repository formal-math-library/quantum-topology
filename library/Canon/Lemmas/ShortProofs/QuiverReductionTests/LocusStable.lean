/-
The fibres of the moment map of the open locus are stable under the action.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusPoints
import Canon.Lemmas.ShortProofs.QuiverFinite.SectionsNoetherian
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus

/-!
# Stability of the fibres of the moment map on `M_fr(Q, d)°`

The Lie algebra changes the matrices of the moment map by commutators, so it keeps the ideal of the
fibre over scalar matrices.

## Main results

* `ShortProofs.QuiverReductionTests.act_mem_locusIdeal`: the ideal of a fibre is stable.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReductionTests

open QuiverFinite

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ}

/-- An element of the Lie algebra at a vertex acts by a derivation. -/
def vertexDerivation {Z : Type*} [CommRing Z] [Algebra ℂ Z] (σ : GlModuleAlgebra d Z) (v : Q.I₀)
    (X' : (gl (d v)).lieAlgebra ℂ) : Derivation ℂ Z Z :=
  Derivation.mk' ((σ.atVertex v).act (envelopingAlgebra.ι _ ℂ X')) fun a b => by
    rw [GlModuleAlgebra.atVertex_act_ι_mul, smul_eq_mul, smul_eq_mul]
    ring

/-- A matrix changed by a bracket is so after subtracting a scalar. -/
theorem bracket_sub_smul_one {Z : Type*} [CommRing Z] [Algebra ℂ Z] (D : Derivation ℂ Z Z) {n : ℕ}
    {P M : Matrix (Fin n) (Fin n) Z} (c : ℂ) (hM : M.map D = P * M - M * P) :
    (M - c • (1 : Matrix (Fin n) (Fin n) Z)).map D = P * (M - c • 1) - (M - c • 1) * P := by
  rw [Matrix.map_sub _ (map_sub D), Matrix.map_smul _ _ (D.map_smul c), hM, bracket_one D P]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  abel

variable [Fintype Q.I₁]

/-- The transposed matrix of an element of the Lie algebra at `v`, at the vertex `w`. -/
def actingMatrix [DecidableEq Q.I₀] (v : Q.I₀) (X' : (gl (d v)).lieAlgebra ℂ) (w : Q.I₀) :
    Matrix (Fin (d w)) (Fin (d w)) (FramedLocusRing ℂ Q d) :=
  (actingFamily v (lieVectorRep (d v) X') w).transpose.map (algebraMap ℂ _)

/-- The matrices of the coordinates are changed by brackets. -/
theorem bracket_locusGen [DecidableEq Q.I₀] (v : Q.I₀) (X' : (gl (d v)).lieAlgebra ℂ)
    (x : Q.I₁ ⊕ Q.I₁) :
    (FramedLocusRing.gen ℂ Q d x).map (vertexDerivation (FramedLocusRing.action Q d) v X') =
      actingMatrix v X' (Q.doubledSource x) * FramedLocusRing.gen ℂ Q d x -
        FramedLocusRing.gen ℂ Q d x * actingMatrix v X' (Q.doubledTarget x) := by
  ext i j
  refine ((locusAction_toLocus v _ (QuiverCoordinateRing.gen ℂ Q d x i j)).trans
    (congrArg toLocus ((derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _
      (naturalDerivation v) X' _).trans (familyDerivation_X _ x i j)))).trans ?_
  refine (map_sub toLocus _ _).trans (congrArg₂ (· - ·)
    ((map_sum toLocus _ _).trans (Finset.sum_congr rfl fun k _ => ?_))
    ((map_sum toLocus _ _).trans (Finset.sum_congr rfl fun k _ => ?_)))
  · exact (map_smul toLocus _ _).trans (Algebra.smul_def _ _)
  · exact (map_smul toLocus _ _).trans ((Algebra.smul_def _ _).trans (mul_comm _ _))

section Factor

variable {D : Derivation ℂ (FramedLocusRing ℂ Q d) (FramedLocusRing ℂ Q d)}
  {P : ∀ w, Matrix (Fin (d w)) (Fin (d w)) (FramedLocusRing ℂ Q d)}
  (hG : ∀ x, (FramedLocusRing.gen ℂ Q d x).map D =
    P (Q.doubledSource x) * FramedLocusRing.gen ℂ Q d x -
      FramedLocusRing.gen ℂ Q d x * P (Q.doubledTarget x))

include hG

/-- The factors of the moment map are changed by brackets. -/
theorem bracket_momentFactor (a : Q.I₁ ⊕ Q.I₁) :
    (momentFactor ℂ Q d a).map D = P (Q.doubledSource a) * momentFactor ℂ Q d a -
      momentFactor ℂ Q d a * P (Q.doubledSource a) := by
  have h1 : ∀ {n : ℕ} {A M : Matrix (Fin n) (Fin n) (FramedLocusRing ℂ Q d)},
      M.map D = A * M - M * A → (1 + M).map D = A * (1 + M) - (1 + M) * A := fun h => by
    have := bracket_one_add_smul D 1 h
    simpa only [one_smul] using this
  rcases a with e | e
  · exact h1 (bracket_mul D (hG (.inl e)) (hG (.inr e)))
  · let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (FramedLocusRing ℂ Q d) :=
      FramedLocusRing.gen ℂ Q d (.inl e)
    let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (FramedLocusRing ℂ Q d) :=
      FramedLocusRing.gen ℂ Q d (.inr e)
    have hu : IsUnit (1 + Y * X) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_one_add_mul_comm]
      exact isUnit_det_locus ℂ d e
    exact bracket_inv D hu (h1 (bracket_mul D (hG (.inr e)) (hG (.inl e))))

variable [DecidableEq Q.I₀] [LinearOrder Q.I₁]

/-- The moment map is changed by the bracket at its vertex. -/
theorem bracket_locusMoment (v : Q.I₀) :
    (FramedLocusRing.momentMap ℂ Q d v).map D =
      P v * FramedLocusRing.momentMap ℂ Q d v - FramedLocusRing.momentMap ℂ Q d v * P v := by
  unfold FramedLocusRing.momentMap
  induction (Finset.univ : Finset Q.I₁).sort.reverse.flatMap fun e => [Sum.inr e, Sum.inl e] with
  | nil => exact bracket_one D (P v)
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    refine bracket_mul D ?_ ih
    split_ifs with h
    · exact bracket_atVertexMatrix D P h (bracket_momentFactor hG a)
    · exact bracket_one D (P v)

end Factor

variable [DecidableEq Q.I₀] [LinearOrder Q.I₁]

/-- **The infinitesimal action keeps the ideal of a fibre of the moment map.** -/
theorem act_mem_locusIdeal (g : Q.I₀ → ℂ) (v : Q.I₀) (X' : (gl (d v)).lieAlgebra ℂ)
    {z : FramedLocusRing ℂ Q d} (hz : z ∈ FramedLocusRing.fibreIdeal ℂ Q d g) :
    vertexDerivation (FramedLocusRing.action Q d) v X' z ∈ FramedLocusRing.fibreIdeal ℂ Q d g := by
  set D := vertexDerivation (FramedLocusRing.action Q d) v X'
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, i, j, rfl⟩ := hz
    have h : D ((FramedLocusRing.momentMap ℂ Q d w - g w • 1) i j) = _ :=
      congrFun (congrFun (bracket_sub_smul_one D (g w)
        (bracket_locusMoment (bracket_locusGen (Q := Q) v X') w)) i) j
    rw [h, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact sub_mem (sum_mem fun k _ => Ideal.mul_mem_left _ _ (Submodule.subset_span ⟨w, k, j, rfl⟩))
      (sum_mem fun k _ => Ideal.mul_mem_right _ _ (Submodule.subset_span ⟨w, i, k, rfl⟩))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _ hx)

end ShortProofs.QuiverReductionTests

end
