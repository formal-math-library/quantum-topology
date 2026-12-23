/-
Derivations along maps out of the chart.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.FrameChart
import Mathlib.Algebra.Lie.Prod
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# The chart is versal

The derivations along a map of families out of the chart are given by their matrix on the frame and
their values on the coordinates, which are arbitrary.  So they are the extension of scalars of a
Lie algebra of derivations of the chart.

* `SatakeTheory.CoarseFunctor.Presentation.chartDerivation`: the derivations along a map.
* `SatakeTheory.CoarseFunctor.Presentation.constantDerivation`: the constant ones; they are a Lie
  algebra and a basis.
* `SatakeTheory.CoarseFunctor.Presentation.isBaseChange_constantDerivation`: versality.
-/

noncomputable section

open TensorProduct TrivSqZeroExt
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open LanglandsSpectral

universe u

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ} {Q : FrameScheme C c m a} {S : Type u} [CommRing S]
  [Algebra k S] {T : TwoChartTorsor H C S} {ψ : ChartRing Q →ₐ[k] S}

/-- A derivation along a map out of the chart is determined by its values on the frame and the
coordinates. -/
theorem chartDerivation_ext (hc : FDComod.IsComatrix (k := k) c) {h : Hom ψ (chartFamily Q) T}
    {x y : FamilyDerivation h}
    (hv : ∀ j, x.mapPair (chartFrame Q j) = y.mapPair (chartFrame Q j))
    (hy : ∀ i, x.base (PairingAlgebra.coord _ i) = y.base (PairingAlgebra.coord _ i)) : x = y := by
  have h₁ := exists_dualFamily T
  obtain ⟨E, s, r, -⟩ := h₁
  have hx := x.exists_isExpansion s
  obtain ⟨g, F, hF⟩ := hx
  have hx' := y.exists_isExpansion s
  obtain ⟨g', F', hF'⟩ := hx'
  have e₁ : ∀ j, F.mapPair (chartFrame Q j) = F'.mapPair (chartFrame Q j) := fun j ↦
    (hF.mapPair_eq _).trans ((congrArg (fun z ↦ s.mapPair (h.mapPair (chartFrame Q j)) +
      E.baseSMul c (inr 1) (s.mapPair z)) (hv j)).trans (hF'.mapPair_eq _).symm)
  have e₂ : ∀ i, g (PairingAlgebra.coord _ i) = g' (PairingAlgebra.coord _ i) := fun i ↦
    (hF.apply_eq _).trans ((congrArg (fun z ↦ inl (ψ (PairingAlgebra.coord _ i)) + inr z)
      (hy i)).trans (hF'.apply_eq _).symm)
  have h₂ := maps_chartFamily_eq hc F F' e₁ e₂
  exact hF.eq_of_maps_eq hF' h₂.1 h₂.2

/-- **The chart is versal**: the derivations along a map out of it take all values on the frame and
the coordinates. -/
theorem exists_chartDerivation (hc : FDComod.IsComatrix (k := k) c) (h : Hom ψ (chartFamily Q) T)
    (M : Matrix (Fin a) (Fin a) S) (ξ : Fin (Nat.card Q.ι) → S) :
    ∃ x : FamilyDerivation h,
      (∀ j, x.mapPair (chartFrame Q j) = T.twistFrame c M (h.mapPair ∘ chartFrame Q) j) ∧
        ∀ i, x.base (PairingAlgebra.coord _ i) = ξ i := by
  have h₁ := exists_dualFamily T
  obtain ⟨E, s, r, hrs⟩ := h₁
  have hT := h.surjective_cech hc (surjective_cech_chartFamily Q)
  have hw := h.isFrame hc (surjective_cech_mono (surjective_cech_chartFamily Q) (by omega))
    (isFrame_chartFrame Q)
  have hE := s.surjective_cech hc hT
  have hv : E.IsFrame c m (E.twistFrame c
      (1 + (inr 1 : TrivSqZeroExt S S) • M.map (inlAlgHom k S S))
        (s.mapPair ∘ h.mapPair ∘ chartFrame Q)) :=
    (s.isFrame hc (surjective_cech_mono hT (by omega)) hw).changeFrame
      (isUnit_one_add_epsilon M).unit
  have he := mapPair_twistFrame_epsilon hrs M (h.mapPair ∘ chartFrame Q)
  let y : Fin (Nat.card Q.ι) → TrivSqZeroExt S S := fun i ↦
    inl (ψ (PairingAlgebra.coord (partFunctions Q) i)) + inr (ξ i)
  have hy : ∀ i, fstHom k S S (y i) = ψ (PairingAlgebra.coord _ i) := fun i ↦ by simp [y]
  have h₂ := exists_extend_chartFamily hc (fstHom_surjective S) (ker_fstHom_le S) hE hv r h he hy
  obtain ⟨g, F, hF, hg, hgψ, hFh⟩ := h₂
  have h₃ := exists_isExpansion_of_hom hrs F hgψ hFh
  obtain ⟨x, hx⟩ := h₃
  refine ⟨x, fun j ↦ ?_, fun i ↦ ?_⟩
  · refine eq_of_baseSMul_epsilon s (add_left_cancel ((hx.mapPair_eq _).symm.trans
      ((congrFun hF j).trans (twistFrame_one_add_epsilon s M _ j))))
  · have h₄ := (hx.apply_eq _).symm.trans (hg i)
    simpa [y] using congrArg TrivSqZeroExt.snd h₄

/-- A derivation along a map out of the chart has a matrix on the frame. -/
theorem exists_matrix (hc : FDComod.IsComatrix (k := k) c) {h : Hom ψ (chartFamily Q) T}
    (x : FamilyDerivation h) : ∃ M : Matrix (Fin a) (Fin a) S,
      ∀ j, x.mapPair (chartFrame Q j) = T.twistFrame c M (h.mapPair ∘ chartFrame Q) j := by
  have hw := h.isFrame hc (surjective_cech_mono (surjective_cech_chartFamily Q) (by omega))
    (isFrame_chartFrame Q)
  have h₁ := fun j ↦
    (hw.existsUnique _ (x.mapPair_mem_sections ((isFrame_chartFrame Q).mem j))).exists
  choose M hM using h₁
  exact ⟨M, fun j ↦ (hM j).symm⟩

variable (hc : FDComod.IsComatrix (k := k) c) (h : Hom ψ (chartFamily Q) T)

/-- The derivation with a given matrix on the frame and given values on the coordinates. -/
def chartLift (M : Matrix (Fin a) (Fin a) S) (ξ : Fin (Nat.card Q.ι) → S) : FamilyDerivation h :=
  (exists_chartDerivation hc h M ξ).choose

/-- The matrix on the frame. -/
theorem chartLift_mapPair (M : Matrix (Fin a) (Fin a) S) (ξ : Fin (Nat.card Q.ι) → S) (j : Fin a) :
    (chartLift hc h M ξ).mapPair (chartFrame Q j) =
      T.twistFrame c M (h.mapPair ∘ chartFrame Q) j :=
  (exists_chartDerivation hc h M ξ).choose_spec.1 j

/-- The values on the coordinates. -/
theorem chartLift_base (M : Matrix (Fin a) (Fin a) S) (ξ : Fin (Nat.card Q.ι) → S)
    (i : Fin (Nat.card Q.ι)) :
    (chartLift hc h M ξ).base (PairingAlgebra.coord _ i) = ξ i :=
  (exists_chartDerivation hc h M ξ).choose_spec.2 i

/-- Sums of matrices and vectors. -/
theorem chartLift_add (M N : Matrix (Fin a) (Fin a) S) (ξ η : Fin (Nat.card Q.ι) → S) :
    chartLift hc h (M + N) (ξ + η) = chartLift hc h M ξ + chartLift hc h N η := by
  refine chartDerivation_ext hc (fun j ↦ ?_) fun i ↦ ?_
  · have h₁ := chartLift_mapPair hc h (M + N) (ξ + η) j
    have h₂ := chartLift_mapPair hc h M ξ j
    have h₃ := chartLift_mapPair hc h N η j
    have h₄ := LinearMap.congr_fun (FamilyDerivation.add_mapPair (chartLift hc h M ξ)
      (chartLift hc h N η)) (chartFrame Q j)
    have h₅ := congrFun (twistFrame_add M N (h.mapPair ∘ chartFrame Q)) j
    exact h₁.trans (h₅.trans ((congrArg₂ (· + ·) h₂.symm h₃.symm).trans h₄.symm))
  · have h₁ := chartLift_base hc h (M + N) (ξ + η) i
    have h₂ := chartLift_base hc h M ξ i
    have h₃ := chartLift_base hc h N η i
    exact h₁.trans (congrArg₂ (· + ·) h₂.symm h₃.symm)

/-- Multiples of matrices and vectors. -/
theorem chartLift_smul (r : S) (M : Matrix (Fin a) (Fin a) S) (ξ : Fin (Nat.card Q.ι) → S) :
    chartLift hc h (r • M) (r • ξ) = r • chartLift hc h M ξ := by
  refine chartDerivation_ext hc (fun j ↦ ?_) fun i ↦ ?_
  · have h₁ := chartLift_mapPair hc h (r • M) (r • ξ) j
    have h₂ := chartLift_mapPair hc h M ξ j
    have h₄ := FamilyDerivation.smul_mapPair r (chartLift hc h M ξ) (chartFrame Q j)
    have h₅ := congrFun (twistFrame_smul r M (h.mapPair ∘ chartFrame Q)) j
    exact h₁.trans (h₅.trans ((congrArg (T.baseSMul c r) h₂.symm).trans h₄.symm))
  · have h₁ := chartLift_base hc h (r • M) (r • ξ) i
    have h₂ := chartLift_base hc h M ξ i
    exact h₁.trans (congrArg (r * ·) h₂.symm)

/-- **Derivations along a map out of the chart as matrices and vectors**: the matrix on the frame
and the values on the coordinates. -/
def chartDerivation :
    (Matrix (Fin a) (Fin a) S × (Fin (Nat.card Q.ι) → S)) ≃ₗ[S] FamilyDerivation h :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ chartLift hc h p.1 p.2
      map_add' := fun p q ↦ by
        rw [Prod.fst_add, Prod.snd_add]
        exact chartLift_add hc h p.1 q.1 p.2 q.2
      map_smul' := fun r p ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        exact chartLift_smul hc h r p.1 p.2 } <| by
    constructor
    · intro p q hpq
      have hpq : chartLift hc h p.1 p.2 = chartLift hc h q.1 q.2 := hpq
      have hw := h.isFrame hc (surjective_cech_mono (surjective_cech_chartFamily Q) (by omega))
        (isFrame_chartFrame Q)
      refine Prod.ext (funext fun j ↦ (T.isFrame_iff.1 hw).1 ?_) (funext fun i ↦ ?_)
      · have h₁ := chartLift_mapPair hc h p.1 p.2 j
        have h₂ := chartLift_mapPair hc h q.1 q.2 j
        exact h₁.symm.trans ((congrArg (fun x ↦ x.mapPair (chartFrame Q j)) hpq).trans h₂)
      · have h₁ := chartLift_base hc h p.1 p.2 i
        have h₂ := chartLift_base hc h q.1 q.2 i
        exact h₁.symm.trans ((congrArg (fun x ↦ x.base (PairingAlgebra.coord _ i)) hpq).trans h₂)
    · intro x
      have h₁ := exists_matrix hc x
      obtain ⟨M, hM⟩ := h₁
      exact ⟨(M, fun i ↦ x.base (PairingAlgebra.coord _ i)), chartDerivation_ext hc
        (fun j ↦ (chartLift_mapPair hc h M _ j).trans (hM j).symm) (chartLift_base hc h M _)⟩

/-- The matrix on the frame. -/
theorem chartDerivation_mapPair (p : Matrix (Fin a) (Fin a) S × (Fin (Nat.card Q.ι) → S))
    (j : Fin a) :
    (chartDerivation hc h p).mapPair (chartFrame Q j) =
      T.twistFrame c p.1 (h.mapPair ∘ chartFrame Q) j :=
  chartLift_mapPair hc h p.1 p.2 j

/-- The values on the coordinates. -/
theorem chartDerivation_base (p : Matrix (Fin a) (Fin a) S × (Fin (Nat.card Q.ι) → S))
    (i : Fin (Nat.card Q.ι)) :
    (chartDerivation hc h p).base (PairingAlgebra.coord _ i) = p.2 i :=
  chartLift_base hc h p.1 p.2 i

/-- The derivations of matrices and vectors are natural in the target. -/
theorem postcomp_chartDerivation {S' : Type u} [CommRing S'] [Algebra k S'] {f : S →ₐ[k] S'}
    {T' : TwoChartTorsor H C S'} (h' : Hom f T T')
    (p : Matrix (Fin a) (Fin a) S × (Fin (Nat.card Q.ι) → S)) :
    (chartDerivation hc h p).postcomp h' =
      chartDerivation hc (h'.comp h) (p.1.map f, f ∘ p.2) := by
  refine chartDerivation_ext hc (fun j ↦ ?_) fun i ↦ ?_
  · have h₁ := chartDerivation_mapPair hc h p j
    have h₂ := chartDerivation_mapPair hc (h'.comp h) (p.1.map f, f ∘ p.2) j
    have h₃ := congrFun (h'.mapPair_twistFrame p.1 (h.mapPair ∘ chartFrame Q)) j
    exact (congrArg h'.mapPair h₁).trans (h₃.trans h₂.symm)
  · have h₁ := chartDerivation_base hc h p i
    have h₂ := chartDerivation_base hc (h'.comp h) (p.1.map f, f ∘ p.2) i
    exact (congrArg f h₁).trans h₂.symm

/-- The derivations `v j ↦ ∑ i, p.1 i j • v i` with a constant matrix on the frame and constant
values `p.2` on the coordinates. -/
def constantDerivation :
    Matrix (Fin a) (Fin a) k × (Fin (Nat.card Q.ι) → k) →ₗ[k] FamilyDerivation h :=
  (chartDerivation hc h).toLinearMap.restrictScalars k ∘ₗ
    ((Algebra.linearMap k S).mapMatrix ∘ₗ
        (Matrix.transposeLinearEquiv _ _ k k).toLinearMap).prodMap
      ((Algebra.linearMap k S).compLeft _)

/-- **The derivations along a map out of the chart are the extension of scalars of the constant
ones.** -/
theorem isBaseChange_constantDerivation : IsBaseChange S (constantDerivation hc h) := by
  have h₁ := IsBaseChange.linearMap k S
  have h₂ := IsBaseChange.comp_equiv (Matrix.transposeLinearEquiv (Fin a) (Fin a) k k) _
    ((h₁.finitePow (Fin a)).finitePow (Fin a))
  exact (h₂.prodMap _ _ (h₁.finitePow _)).comp (IsBaseChange.ofEquiv (chartDerivation hc h))

/-- The constant derivations are natural in the target. -/
theorem postcomp_constantDerivation {S' : Type u} [CommRing S'] [Algebra k S'] {f : S →ₐ[k] S'}
    {T' : TwoChartTorsor H C S'} (h' : Hom f T T')
    (p : Matrix (Fin a) (Fin a) k × (Fin (Nat.card Q.ι) → k)) :
    (constantDerivation hc h p).postcomp h' = constantDerivation hc (h'.comp h) p :=
  (postcomp_chartDerivation hc h h' _).trans (congrArg (chartDerivation hc (h'.comp h))
    (Prod.ext (Matrix.ext fun _ _ ↦ f.commutes _) (funext fun _ ↦ f.commutes _)))

/-- The constant derivations on the frame. -/
theorem constantDerivation_mapPair (p : Matrix (Fin a) (Fin a) k × (Fin (Nat.card Q.ι) → k)) :
    (constantDerivation hc h p).mapPair ∘ chartFrame Q =
      T.twistFrame c (p.1.transpose.map (algebraMap k S)) (h.mapPair ∘ chartFrame Q) :=
  funext (chartDerivation_mapPair hc h _)

/-- The constant derivations on the coordinates. -/
theorem constantDerivation_base (p : Matrix (Fin a) (Fin a) k × (Fin (Nat.card Q.ι) → k))
    (i : Fin (Nat.card Q.ι)) :
    (constantDerivation hc h p).base (PairingAlgebra.coord _ i) = algebraMap k S (p.2 i) :=
  chartDerivation_base hc h _ i

/-- **The constant derivations of the chart are a Lie algebra.** -/
theorem constantDerivation_lie (hc : FDComod.IsComatrix (k := k) c)
    (p q : Matrix (Fin a) (Fin a) k × (Fin (Nat.card Q.ι) → k)) :
    constantDerivation hc (Hom.id (chartFamily Q)) ⁅p, q⁆ =
      ⁅(constantDerivation hc (Hom.id (chartFamily Q)) p : Atiyah (chartFamily Q)),
        (constantDerivation hc (Hom.id (chartFamily Q)) q : Atiyah (chartFamily Q))⁆ := by
  have h₁ := fun p ↦ (constantDerivation_mapPair hc (Hom.id (chartFamily Q)) p).trans
    (congrArg ((chartFamily Q).twistFrame c (p.1.transpose.map (algebraMap k _)))
      (Hom.mapPair_id (chartFrame Q)))
  have h₂ := FamilyDerivation.lie_mapPair_frame (h₁ p) (h₁ q)
  have h₃ : ⁅p, q⁆.1.transpose =
      q.1.transpose * p.1.transpose - p.1.transpose * q.1.transpose := by
    simp [Ring.lie_def, Matrix.transpose_mul]
  refine chartDerivation_ext hc (fun j ↦ ?_) fun i ↦ ?_
  · exact congrFun ((h₁ ⁅p, q⁆).trans (congrArg (fun M : Matrix (Fin a) (Fin a) k ↦
      (chartFamily Q).twistFrame c (M.map (algebraMap k _)) (chartFrame Q)) h₃ |>.trans h₂.symm)) j
  · have h₄ := constantDerivation_base hc (Hom.id (chartFamily Q)) ⁅p, q⁆ i
    have h₅ : ⁅p, q⁆.2 i = 0 := by simp [Ring.lie_def, mul_comm]
    rw [h₅, map_zero] at h₄
    have h₆ := fun p q ↦ (congrArg (constantDerivation hc (Hom.id (chartFamily Q)) p).base
      (constantDerivation_base hc (Hom.id (chartFamily Q)) q i)).trans
        (FamilyDerivation.base_algebraMap _ _)
    exact h₄.trans ((congrArg₂ (· - ·) (h₆ p q) (h₆ q p)).trans (sub_zero 0)).symm

end SatakeTheory.CoarseFunctor.Presentation
