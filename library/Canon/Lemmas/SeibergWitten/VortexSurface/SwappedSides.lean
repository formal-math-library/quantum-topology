/-
The exchange of two copies that change places.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides

/-!
# The exchange of two copies that change places

The exchange of two copies of the same three-manifold looks the same from both of them, up to a
sign. So its complex structure becomes the opposite one if the copies change places.

## Main results

* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.arrowCongr_swapCopies_exchange`: **the complex
  structure.**
* `FurtherProofs.InstantonKnot.HasCommutator.arrowCongr_swapCopies`: its commutator.
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MeasureTheory FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open UniformSpace
open scoped ContDiff Matrix Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H}

/-- Commutators are carried to isomorphic spaces. -/
private theorem HasCommutator.carried {J C : H →L[ℝ] H} (A : H ≃L[ℝ] H')
    (h : HasCommutator R R J C) : HasCommutator (operatorEquiv A R) (operatorEquiv A R)
      (A.arrowCongr A J) (A.arrowCongr A C) := by
  have h1 (X : H →L[ℝ] H) (f : SquarePaths H) :
      (A.arrowCongr A X).compLpL 2 volume (pathEquiv A f) = pathEquiv A (X.compLpL 2 volume f) := by
    have h2 : A.arrowCongr A X ∘L (A : H →L[ℝ] H') = (A : H →L[ℝ] H') ∘L X :=
      ContinuousLinearMap.ext fun x => congrArg (fun x => A (X x)) (A.symm_apply_apply x)
    exact (compLpL_compLpL _ _ f).trans ((congrArg (fun L : H →L[ℝ] H' => L.compLpL 2 volume f)
      h2).trans (compLpL_compLpL _ _ f).symm)
  intro f
  obtain ⟨f, rfl⟩ := (pathEquiv A).surjective f
  have h2 := congrArg (pathEquiv A) (h f)
  rw [map_sub] at h2
  rw [operatorEquiv_apply_pathEquiv, h1, h1, h1, operatorEquiv_apply_pathEquiv,
    operatorEquiv_apply_pathEquiv, h2]

/-- If a complex structure on two copies becomes the opposite one when they change places, then so
does its commutator. -/
theorem HasCommutator.arrowCongr_swapCopies {J C : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (h : HasCommutator (greenSum R R) (greenSum R R) J C) (hR : Function.Injective R)
    (hR' : DenseRange R) (hJ : (swapCopies H H).arrowCongr (swapCopies H H) J = -J) :
    (swapCopies H H).arrowCongr (swapCopies H H) C = -C := by
  have h1 := h.carried (swapCopies H H)
  rw [operatorEquiv_swapCopies, hJ] at h1
  exact h1.eq (denseRange_greenSum hR' hR') (injective_greenSum hR hR) h.neg

end

section

variable {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]

private theorem arrowCongr_swapCopies_of_eq {K K' A : H →L[ℝ] H} (hK : K' = -K)
    (hA : adjoint A = A) : (swapCopies H H).arrowCongr (swapCopies H H) (exchange K K' A) =
      -exchange K K' A := by
  subst hK
  rw [arrowCongr_swapCopies_exchange, hA, neg_neg]

/-- The exchange of two copies, which looks the same from both of them up to a sign. -/
theorem arrowCongr_swapCopies_copiesExchange {w w' a : H →L[ℝ] H} {k k' e : S →L[ℝ] S}
    (hw : w' = -w) (hk : k' = -k) (ha : adjoint a = a) (he : adjoint e = e) :
    (swapCopies (WithLp 2 (H × S)) (WithLp 2 (H × S))).arrowCongr
      (swapCopies (WithLp 2 (H × S)) (WithLp 2 (H × S))) (copiesExchange w w' a k k' e) =
        -copiesExchange w w' a k k' e := by
  subst hw hk
  refine arrowCongr_swapCopies_of_eq (ContinuousLinearMap.ext fun p => WithLp.ofLp_injective 2
    (Prod.ext ?_ ?_)) ?_
  · change -w p.fst + 0 = -(w p.fst + 0)
    rw [add_zero, add_zero]
  · change 0 + -k p.snd = -(0 + k p.snd)
    rw [zero_add, zero_add]
  · rw [adjoint_blockTerm, ha, he, map_zero, map_zero]

end

end FurtherProofs.InstantonKnot

namespace SeibergWitten.VortexSurface

section

variable {d : ℕ} {K α β : ℝ} {p : Fin d → Bool → ℝ} {B B' : Bool → Matrix (Fin d) (Fin d) ℝ} {υ : ℂ}
  {c s : ℝ → ℝ}

private theorem mixTerm_congr (h : IsStripExchange K p B υ c s) (h' : IsStripExchange K p B' υ c s)
    (hB : B = B') : h.mixTerm α β = h'.mixTerm α β := by
  subst hB
  rfl

end

variable {D : SliceDatum}

private theorem coreTerm_congr {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {H H' H₁ H₁' : ι → OpenPartialHomeomorph X D.Slice} {B B' : Matrix ι ι ℝ}
    {χ χ' χ₁ χ₁' : D.Slice → ℝ} (h : D.AreCores D H H' B χ χ') (h' : D.AreCores D H₁ H₁' B' χ₁ χ₁')
    (hH : H = H₁) (hH' : H' = H₁') (hB : B = B') (hχ : χ = χ₁) (hχ' : χ' = χ₁') :
    h.coreTerm = h'.coreTerm := by
  subst hH hH' hB hχ hχ'
  rfl

variable {g : ℕ} {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {E E' : ExchangeSide D.Slice g}

/-- **The complex structure** which exchanges two copies becomes the opposite one if the copies
change places. -/
theorem ExchangeSide.AreSides.arrowCongr_swapCopies_exchange (h : AreSides D D Z B E E')
    (hB : ∀ s, (B s).IsSymm) (hE : E'.handle = E.handle) (hc : E'.cosine = -E.cosine)
    (hs : E'.sine = -E.sine) (hv : E'.v = E.v) :
    (swapCopies _ _).arrowCongr (swapCopies _ _) h.exchange = -h.exchange := by
  have h1 : D.fieldTerm h.isSmooth'.turn = -D.fieldTerm h.isSmooth.turn := by
    rw [← map_neg]
    refine congrArg _ (ContinuousMap.ext fun y => ContinuousLinearMap.ext fun p => ?_)
    refine (turnField_apply _ _ _ _ p).trans (Eq.trans ?_ (congrArg Neg.neg
      (turnField_apply _ _ _ _ p)).symm)
    rw [hs, hv, Pi.neg_apply, neg_smul]
  have h2 : adjoint (h.isStripExchange.mixTerm Z.α Z.β) = h.isStripExchange.mixTerm Z.α Z.β :=
    h.isStripExchange.adjoint_mixTerm.trans (mixTerm_congr _ _ (funext fun s => by
      rw [(hB s).eq, (hB s).eq]))
  have h3 : adjoint h.areCores.coreTerm = h.areCores.coreTerm := by
    refine h.areCores.adjoint_coreTerm.trans (coreTerm_congr _ _ ?_ ?_ ?_ ?_ ?_)
    · rw [hE]
    · rw [hE]
    · rw [Matrix.blockDiagonal_transpose]
      exact congrArg _ (funext fun s => by rw [Matrix.transpose_transpose, (hB s).eq])
    · rw [hc, neg_neg]
    · rw [hc, neg_neg]
  exact arrowCongr_swapCopies_copiesExchange rfl h1 h2 h3

end SeibergWitten.VortexSurface
