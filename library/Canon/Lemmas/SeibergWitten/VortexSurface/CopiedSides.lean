/-
The complex structures which exchange two copies, over slices which correspond to each other.
-/
import Canon.Lemmas.MonopoleFloer.Copies.CoreTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangeMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedSides

/-!
# Exchanges over slices which correspond to each other

Two copies of a three-manifold and of a wide strip are exchanged. If isometries carry both
three-manifolds to two other ones, and the sides of one exchange to those of the other one, then
they carry one complex structure to the other one.

## Main definition

* `SeibergWitten.VortexSurface.ExchangeSide.IsCarried`: isometries which carry one side to another
  one.

## Main result

* `SeibergWitten.VortexSurface.ExchangeSide.AreSides.arrowCongr_exchange`: **the complex structures
  correspond to each other.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold MonopoleFloer FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open UniformSpace
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

section Abstract

variable {H S H' S' K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] [NormedAddCommGroup S'] [InnerProductSpace ℝ S']
  [CompleteSpace S'] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] [CompleteSpace K'] {k : S →L[ℝ] S}
  {k' : S' →L[ℝ] S'} {e : S →L[ℝ] S'} {k₀ : K →L[ℝ] K} {k₀' : K' →L[ℝ] K'} {e₀ : K →L[ℝ] K'}

omit [CompleteSpace H] [CompleteSpace H'] [CompleteSpace K] [CompleteSpace K'] in
private theorem blockTerm_equiv (A : H ≃L[ℝ] K) (B : H' ≃L[ℝ] K') :
    blockTerm A.toContinuousLinearMap 0 0 B.toContinuousLinearMap =
      (pairEquiv A B).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun _ => WithLp.ofLp_injective 2 (Prod.ext (add_zero _) (zero_add _))

/-- Isometries which respect the parts of an exchange respect the exchange. -/
private theorem arrowCongr_copiesExchange {w w₀ : H →L[ℝ] H} {w' w₀' : H' →L[ℝ] H'}
    {a a₀ : H →L[ℝ] H'} (hw : w₀ = w) (hw' : w₀' = w') (ha : a₀ = a) (L : S ≃ₗᵢ[ℝ] K)
    (L' : S' ≃ₗᵢ[ℝ] K') (hk : ∀ s, k₀ (L s) = L (k s)) (hk' : ∀ s, k₀' (L' s) = L' (k' s))
    (he : ∀ s, e₀ (L s) = L' (e s)) :
    let X := copiesEquiv H H' L.toContinuousLinearEquiv L'.toContinuousLinearEquiv
    X.arrowCongr X (copiesExchange w w' a k k' e) = copiesExchange w₀ w₀' a₀ k₀ k₀' e₀ := by
  subst hw hw' ha
  have h1 (s : S') : adjoint e₀ (L' s) = L (adjoint e s) := ext_inner_right ℝ fun t => by
    obtain ⟨t, rfl⟩ := L.surjective t
    rw [ContinuousLinearMap.adjoint_inner_left, he, L'.inner_map_map, L.inner_map_map,
      ContinuousLinearMap.adjoint_inner_left]
  have h2 := copiesExchange_comp_diagonal (w := w₀) (w' := w₀') (a := a₀) (w₀ := w₀) (w₀' := w₀')
    (a₀ := a₀) (A := (ContinuousLinearEquiv.refl ℝ H).toContinuousLinearMap)
    (A' := (ContinuousLinearEquiv.refl ℝ H').toContinuousLinearMap)
    (X := L.toContinuousLinearEquiv.toContinuousLinearMap)
    (X' := L'.toContinuousLinearEquiv.toContinuousLinearMap) rfl rfl rfl rfl
    (ContinuousLinearMap.ext hk) (ContinuousLinearMap.ext hk') (ContinuousLinearMap.ext he)
    (ContinuousLinearMap.ext h1)
  rw [blockTerm_equiv, blockTerm_equiv, blockTerm_equiv] at h2
  intro X
  exact ContinuousLinearMap.ext fun p => (DFunLike.congr_fun h2 (X.symm p)).symm.trans
    (congrArg (copiesExchange w₀ w₀' a₀ k₀ k₀' e₀) (X.apply_symm_apply p))

end Abstract

/-- **The side `E` is carried to `G`** by the bijection `F` of pairs, which turns the one-forms. -/
structure ExchangeSide.IsCarried {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y'] {g : ℕ}
    (F : PairIso Y Y') (E : ExchangeSide Y g) (G : ExchangeSide Y' g) : Prop where
  cosine_eq (y : Y') : G.cosine y = E.cosine (F.map y)
  sine_eq (y : Y') : G.sine y = E.sine (F.map y)
  v_eq {y : Y'} (hy : G.sine y ≠ 0) : G.v y = F.form y (E.v (F.map y))
  exists_rotation (y : Y') : ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ R.det = 1 ∧
    ∀ a, F.form y a = R *ᵥ a

variable {D M : SliceDatum} {F : PairIso D.Slice M.Slice}
  (hF : F.CarriesGradient D.isLocalFrameOn D.field D.perturbation M.isLocalFrameOn M.field
    M.perturbation)

include hF in
/-- The directions of the spinors correspond to each other. -/
private theorem spinor_mul_direction (y : M.Slice) (p : ℍ[ℝ]) :
    F.spinor y (p * imQ (direction D.isLocalFrameOn D.field (F.map y))) =
      F.spinor y p * imQ (direction M.isLocalFrameOn M.field y) := by
  have h1 := congrFun (congrArg Prod.snd (hF.gaugeField_pair (fun _ => Complex.I)
    ⟨contMDiff_const, fun _ => by simp⟩ (0, fun _ => p))) y
  have h2 : spinorSMul (direction M.isLocalFrameOn M.field y) Complex.I (F.spinor y p + 0) =
      F.spinor y (spinorSMul (direction D.isLocalFrameOn D.field (F.map y)) Complex.I p) + 0 := h1
  simpa [spinorSMul, eq_comm] using h2

variable {g : ℕ} {E : ExchangeSide D.Slice g} {G : ExchangeSide M.Slice g}

include hF in
/-- The turns of the own fields correspond to each other. -/
private theorem turn_value (h : E.IsCarried F G) (hE : E.IsSmooth) (hG : G.IsSmooth) (y : M.Slice)
    (p : SpinorPair) : hG.turn y (F.value y p) = F.value y (hE.turn (F.map y) p) := by
  refine (turnField_apply _ _ _ _ _).trans (Eq.symm ((congrArg (F.value y)
    (turnField_apply _ _ _ _ _)).trans (((F.value y).map_smul _ _).trans ?_)))
  rw [← h.sine_eq]
  obtain hy | hy := eq_or_ne (G.sine y) 0
  · rw [hy, zero_smul, zero_smul]
  obtain ⟨R, hR, hdet, hRF⟩ := h.exists_rotation y
  have h1 (a : ℍ[ℝ]) : (a.re : ℍ[ℝ]) + imQ (F.form y (imVec a)) = rotQ R a := by
    rw [rotQ_eq_coe_add_imQ, hRF]
  have h2 (v : Fin 3 → ℝ) : imQ (F.form y v) = rotQ R (imQ v) := by
    rw [rotQ_imQ, hRF]
  refine congrArg _ (WithLp.ofLp_injective 2 (Prod.ext ?_ (spinor_mul_direction hF y p.snd)))
  change (((p.fst * imQ (E.v (F.map y))).re : ℍ[ℝ]) : ℍ[ℝ]) +
    imQ (F.form y (imVec (p.fst * imQ (E.v (F.map y))))) =
      ((p.fst.re : ℍ[ℝ]) + imQ (F.form y (imVec p.fst))) * imQ (G.v y)
  rw [h1, h1, h.v_eq hy, h2, rotQ_mul hR hdet]

variable (hi : F.IsIsometry)

private theorem fieldTerm_turn (h : E.IsCarried F G) (hE : E.IsSmooth) (hG : G.IsSmooth)
    (s : Completion (SmoothSection D.pairs)) : M.fieldTerm hG.turn (PairIso.sectionIso hF hi s) =
      PairIso.sectionIso hF hi (D.fieldTerm hE.turn s) :=
  PairIso.fieldTerm_sectionIso (K := hE.turn) (K' := hG.turn) hF hi (turn_value hF h hE hG) s

/-- The exchanges of strips are given by their functions. -/
private theorem strip_eq {d : ℕ} {K K' : ℝ} {P : Fin d → Bool → ℝ}
    {C : Bool → Matrix (Fin d) (Fin d) ℝ} {υ υ' : ℂ} {c s c' s' : ℝ → ℝ}
    (h : IsStripExchange K P C υ c s) (h' : IsStripExchange K' P C υ' c' s')
    (hυ : υ' = υ ∧ c' = c ∧ s' = s) (α β : ℝ) :
    h'.turnTerm α β = h.turnTerm α β ∧ h'.mixTerm α β = h.mixTerm α β := by
  obtain ⟨rfl, rfl, rfl⟩ := hυ
  exact ⟨rfl, rfl⟩

namespace ExchangeSide.AreSides

variable {D' M' : SliceDatum} {F' : PairIso D'.Slice M'.Slice}
  (hF' : F'.CarriesGradient D'.isLocalFrameOn D'.field D'.perturbation M'.isLocalFrameOn M'.field
    M'.perturbation) (hi' : F'.IsIsometry) {Z : StripSize g} {B : Bool → Matrix (Fin g) (Fin g) ℝ}
  {E' : ExchangeSide D'.Slice g} {G' : ExchangeSide M'.Slice g} (h : AreSides D D' Z B E E')
  (k : AreSides M M' Z B G G') (hE : E.IsCarried F G) (hE' : E'.IsCarried F' G')
  (hZ : G.unit = E.unit ∧ G.cosine₁ = E.cosine₁ ∧ G.sine₁ = E.sine₁)
  (hB : ∀ s i, ∀ p ∈ (G'.handle i s).source, G'.cosine (G'.handle i s p) ≠ 0 →
    ∃ q ∈ (E'.handle i s).source, F'.map (G'.handle i s p) = E'.handle i s q ∧ ∀ j, B s j i ≠ 0 →
      F.map (G.handle j s p) = E.handle j s q ∧
        F.value (G.handle j s p) = F'.value (G'.handle i s p))
include hE' hB

private theorem coreTerm_areCores (s : Completion (SmoothSection D.pairs)) : k.areCores.coreTerm
    (PairIso.sectionIso hF hi s) = PairIso.sectionIso hF' hi' (h.areCores.coreTerm s) := by
  refine PairIso.coreTerm_sectionIso hF hi hF' hi' h.areCores k.areCores
    (fun y => congrArg Neg.neg (hE'.cosine_eq y)) (fun l p hp h0 => ?_) s
  obtain ⟨i, s⟩ := l
  obtain ⟨q, hq, h3, h4⟩ := hB s i p hp fun h => h0 (neg_eq_zero.2 h)
  refine ⟨q, hq, h3, fun j hj => ?_⟩
  obtain ⟨j, s'⟩ := j
  rw [Matrix.blockDiagonal_apply] at hj
  obtain ⟨rfl, hj⟩ := ite_ne_right_iff.1 hj
  exact h4 j hj

include hE hZ in
/-- **The complex structures** which exchange two copies correspond to each other, if the isometries
move the cores of both copies in the same way. -/
theorem arrowCongr_exchange :
    let L := copiesEquiv (IntervalFunctions g Z.α Z.β) (IntervalFunctions g Z.α Z.β)
      (PairIso.sectionIso hF hi).toContinuousLinearEquiv
      (PairIso.sectionIso hF' hi').toContinuousLinearEquiv
    L.arrowCongr L h.exchange = k.exchange := by
  have h1 := strip_eq h.isStripExchange k.isStripExchange hZ Z.α Z.β
  exact arrowCongr_copiesExchange h1.1 (congrArg Neg.neg h1.1) h1.2 (PairIso.sectionIso hF hi)
    (PairIso.sectionIso hF' hi') (fieldTerm_turn hF hi hE h.isSmooth k.isSmooth)
    (fieldTerm_turn hF' hi' hE' h.isSmooth' k.isSmooth')
    (coreTerm_areCores hF hi hF' hi' h k hE' hB)

end ExchangeSide.AreSides

end SeibergWitten.VortexSurface
