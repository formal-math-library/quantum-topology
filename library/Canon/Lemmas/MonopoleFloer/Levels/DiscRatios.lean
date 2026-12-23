/-
Official signs of two copies over a set of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DiscSigns
import Canon.Lemmas.MonopoleFloer.Signs.OfficialRatios
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.OppositeGreen

/-!
# Official signs over a set of data

Two strips stand beside the monopole equations for two families of data, with signs for all
parameters.  At each parameter, the strips stand beside the adjoints of the equations which are read
backwards, and the signs are compared with official ones.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.AreSignsOver.exists_areOfficialRatios`: **numbers of pairs
  of ends** which compare the signs with official ones.
-/

open Manifold UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {H H' K K' W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [TopologicalSpace W]
  {S S' : W → Type*} [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)]
  [∀ w, CompleteSpace (S w)] [∀ w, NormedAddCommGroup (S' w)] [∀ w, InnerProductSpace ℝ (S' w)]
  [∀ w, CompleteSpace (S' w)] {A : ∀ w, S w ≃L[ℝ] K} {A' : ∀ w, S' w ≃L[ℝ] K'} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {G : ∀ w, PathOperator (S w)} {R' : PathOperator H'}
  {G' : ∀ w, PathOperator (S' w)}
  {J C : ∀ w, Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)}
  {f : ∀ w, (unitInterval → Copies H (S w) H' (S' w) →L[ℝ] Copies H (S w) H' (S' w)) →
    BorderFunction (SquarePaths (Copies H (S w) H' (S' w)))
      (SquarePaths (Copies H (S w) H' (S' w)))}

/-- Two copies of strips stand beside the adjoints of operators `g` and `g'`.  They have a complex
structure, and the signs `f` agree with complex ones. -/
private structure AreSignedCopies {S S' : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [CompleteSpace S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] [CompleteSpace S']
    (hσ : σ * σ = 1) (R : PathOperator H) (g : PathOperator S) (R' : PathOperator H')
    (g' : PathOperator S') (J C : Copies H S H' S' →L[ℝ] Copies H S H' S')
    (f : (unitInterval → Copies H S H' S' →L[ℝ] Copies H S H' S') →
      BorderFunction (SquarePaths (Copies H S H' S')) (SquarePaths (Copies H S H' S'))) : Prop where
  isComplexFor : IsComplexFor (copiesGreen R (adjoint g) R' (adjoint g')) J C
  areLinearSigns : AreLinearSigns hσ (copiesGreen R (adjoint g) R' (adjoint g')) J C 0 f

/-- Signs of two copies for all parameters are signs for each of them. -/
private theorem AreCopiesSigns.areSignedCopies (h : AreCopiesSigns A A' hσ R G R' G' J C f)
    (hJ : AreCopiesStructures A A' R G R' G' J C) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hR : IsStatic a R) (hR' : IsStatic a R') {w : W} {g : PathOperator (S w)}
    {g' : PathOperator (S' w)} (hG : IsStatic b (G w)) (hG' : IsStatic b (G' w))
    (hg : adjoint g = G w) (hg' : adjoint g' = G' w) :
    AreSignedCopies hσ R g R' g' (J w) (C w) (f w) := by
  constructor
  · rw [hg, hg']
    exact (hJ.isCopiesStructure w).isComplexFor ha hb hR hG hR' hG'
  · rw [hg, hg']
    exact h.areLinearSigns w

end InstantonKnot

namespace MonopoleKnot.DataPath

open InstantonKnot hiding LimitPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {P P' : DataPath Y V} {S : Set V} {R : PathOperator H}
  {t : ∀ z : S, (P.datum z).Limit} {t' : ∀ z : S, (P'.datum z).Limit}
  {u : ∀ z : S, (P.datum z).LimitSigns → ℤ} {u' : ∀ z : S, (P'.datum z).LimitSigns → ℤ}
  {J C : ∀ z : S, CopiesAt H P P' z →L[ℝ] CopiesAt H P P' z}
  {f : ∀ z : S, (unitInterval → CopiesAt H P P' z →L[ℝ] CopiesAt H P P' z) →
    BorderFunction (SquarePaths (CopiesAt H P P' z)) (SquarePaths (CopiesAt H P P' z))}
  (h : P.AreSignsOver P' S R t t' u u' J C f) {a : ℝ} (ha : a ≠ 0) (hR : IsStatic a R)

include h ha hR

/-- Signs over a set of data are signs of two copies for each of them. -/
private theorem AreSignsOver.areSignedCopies (z : S) :
    AreSignedCopies (one_mul (1 : ℝ)) R (oppositeOperator ((P.datum z).green (t z).term)) R
      (oppositeOperator ((P'.datum z).green (t' z).term)) (J z) (C z) (f z) := by
  refine AreCopiesSigns.areSignedCopies h.areCopiesSigns h.areCopiesStructures ha
    (neg_ne_zero.2 one_ne_zero) hR hR ?_ ?_ ?_ ?_
  · exact ((P.datum z).isStatic_green (h.isSymmetric z) (t z).isInvertible_line).neg
  · exact ((P'.datum z).isStatic_green (h.isSymmetric' z) (t' z).isInvertible_line).neg
  · exact (P.datum z).adjoint_oppositeOperator_green (h.isSymmetric z) (t z).isInvertible_line
  · exact (P'.datum z).adjoint_oppositeOperator_green (h.isSymmetric' z) (t' z).isInvertible_line

/-- **Numbers of pairs of ends** compare official signs with signs over a set of data. -/
theorem AreSignsOver.exists_areOfficialRatios (O : OfficialLines) {𝓛 : Type*} {b : 𝓛 → H →L[ℝ] H}
    {υ : Option 𝓛 → Option 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
    (hυ : IsGreenLine (one_mul (1 : ℝ)) R (fun l : Option 𝓛 => l.elim 0 b) υ) (z : S) {e : ℤ}
    (he : e * e = 1) :
    ∃ (τ₀ : _) (τ₀' : _) (τ : _) (E : _),
      (P.datum z).AreEndSigns (t z).term (O.line _) R b (fun l l' => υ (some l) (some l')) τ₀ ∧
      (P'.datum z).AreEndSigns (t' z).term (O.line _) R b (fun l l' => υ (some l) (some l')) τ₀' ∧
      ArePairSigns (one_mul (1 : ℝ)) ((P.datum z).besideGreen R (t z).term)
        ((P'.datum z).besideGreen R (t' z).term) (J z) (C z) ((P.datum z).besideTerm (t z).term b)
          ((P'.datum z).besideTerm (t' z).term b) τ₀ τ₀' τ E ∧
      SliceDatum.AreOfficialRatios O R b υ (t z) (t' z) e (J z) (C z) (f z) E :=
  have h1 := h.areSignedCopies ha hR z
  SliceDatum.exists_areOfficialRatios hυ h1.isComplexFor h1.areLinearSigns he

end MonopoleKnot.DataPath

end FurtherProofs
