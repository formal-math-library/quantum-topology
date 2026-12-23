/-
Sections of hedgehog fibrations that are maps of complexes, for any gauge fixing.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.CriticalSection
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ResidualDifferential
import Canon.Lemmas.FieldTheoryResults.BVBFV.ShortLoop.EulerCharacteristic

/-!
# Hedgehog fibrations with an arbitrary gauge fixing

Let the residual fields of `W` be fibred over those of `W'` as a hedgehog, and let the free state go
to the free state under the fibre integral over a Lagrangian subspace `L` of the fibre, of any form.
The critical points of the action on the translates of `L` form a section that is a map of
complexes.  So if the fibration keeps the kinds of fields, the differential of `W'` has at most the
rank of that of `W` in each form degree.

## Main results

* `QuantisationTheory.BVBFV.exists_chainMap_of_isHedgehog`: the section.
* `QuantisationTheory.BVBFV.boundaryRank_le_of_chainMap`: the ranks.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] {W W' : ResidualSpace P}

/-- The form of the differential of a residual field with any vector is the action, up to sign. -/
theorem coordinatePairing_fieldDifferential {g : ℤ} (v : residualPart W ι g)
    (w : Bool × ι × W.Res → ℝ) :
    coordinatePairing n W.deg (fieldDifferential W ι g v).1 w =
      (-1) ^ (n + 1) * ((g.negOnePow : ℤ) : ℝ) * actionValue W v.1 w := by
  have h : pairingForm W.deg n (fieldDifferential W ι g v).1 =
      ((-1) ^ (n + 1) * ((g.negOnePow : ℤ) : ℝ)) • actionForm W v.1 :=
    (Pi.basisFun ℝ _).ext fun z => by
      rw [Pi.basisFun_apply]
      exact residualForm_fieldDifferential v ⟨_, single_mem_residualPart W ι z 1⟩
  exact congr($h w)

section Embedding

variable {M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ}

/-- The map of residual fields with given rows. -/
def rowMap (hM : ∀ x y, coordinateDegree W.deg y ≠ coordinateDegree W'.deg x → M x y = 0) (g : ℤ) :
    residualPart W' ι g →ₗ[ℝ] residualPart W ι g :=
  (Matrix.of M).vecMulLinear.restrict fun v hv y hy => Finset.sum_eq_zero fun x _ => by
    by_cases hx : coordinateDegree W'.deg x = g
    · exact mul_eq_zero_of_right _ (hM x y (hx ▸ hy))
    · exact mul_eq_zero_of_left (hv x hx) _

/-- A symplectic embedding on which the action is the smaller action, and which the action couples
with no vector orthogonal to it, is a map of complexes. -/
theorem rowMap_fieldDifferential (hM : IsSymplecticEmbedding n W.deg W'.deg M)
    (hcross : ∀ x v, (∀ y, coordinatePairing n W.deg (M y) v = 0) → actionValue W (M x) v = 0)
    (hS : ∀ x y, actionValue W (M x) (M y) = W'.actionCoefficient x y) (g : ℤ)
    (x : residualPart W' ι g) :
    fieldDifferential W ι g (rowMap hM.1 g x) =
      rowMap hM.1 (g - 1) (fieldDifferential W' ι g x) := by
  have hrow : ∀ (h : ℤ) (y : residualPart W' ι h), (rowMap hM.1 h y).1 = ∑ z, y.1 z • M z :=
    fun h y => Matrix.vecMul_eq_sum _ _
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_coordinatePairing_eq_zero (n := n) W.deg
    fun w => ?_))
  obtain ⟨y, hy⟩ : ∃ y : Bool × ι × W'.Res → ℝ,
      ∀ z, coordinatePairing n W.deg (M z) (w - ∑ z', y z' • M z') = 0 := by
    let Q := pairingMatrix (ι := ι) n W'.deg
    refine ⟨Q *ᵥ fun z => coordinatePairing n W.deg (M z) w, fun z => ?_⟩
    have h := congrFun (Matrix.mulVec_mulVec (fun z => coordinatePairing n W.deg (M z) w) Q Q) z
    rw [pairingMatrix_mul_self, Matrix.one_mulVec] at h
    rw [← pairingForm_apply, map_sub, map_sum, sub_eq_zero]
    refine h.symm.trans (Finset.sum_congr rfl fun z' _ => ?_)
    rw [map_smul, pairingForm_apply, coordinatePairing_rows hM, smul_eq_mul, mul_comm]
  have h₁ : ∀ v : Bool × ι × W'.Res → ℝ,
      pairingForm W.deg n (∑ z, v z • M z) (w - ∑ z', y z' • M z') = 0 ∧
        actionForm W (∑ z, v z • M z) (w - ∑ z', y z' • M z') = 0 := fun v => by
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact ⟨Finset.sum_eq_zero fun z _ => by rw [pairingForm_apply, hy, smul_zero],
      Finset.sum_eq_zero fun z _ => by rw [actionForm_apply, hcross _ _ hy, smul_zero]⟩
  have h₂ : pairingForm W.deg n (fieldDifferential W ι g (rowMap hM.1 g x)).1
      (w - ∑ z', y z' • M z') = 0 := by
    rw [pairingForm_apply, coordinatePairing_fieldDifferential, hrow]
    exact mul_eq_zero_of_right _ (h₁ _).2
  have h₃ := (h₁ (fieldDifferential W' ι g x).1).1
  have h₄ : pairingForm W.deg n (fieldDifferential W ι g (rowMap hM.1 g x)).1
      (∑ z', y z' • M z') =
        pairingForm W.deg n (∑ z, (fieldDifferential W' ι g x).1 z • M z) (∑ z', y z' • M z') := by
    refine (coordinatePairing_fieldDifferential _ _).trans (Eq.trans (congrArg _ ?_)
      ((coordinatePairing_fieldDifferential x y).symm.trans (hM.2 _ y).symm))
    rw [hrow, ← actionForm_apply]
    simp only [map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      actionForm_apply, hS, smul_eq_mul]
    simp only [actionValue, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [map_sub, sub_eq_zero] at h₂ h₃
  refine (LinearMap.map_sub₂ (pairingForm W.deg n) _ _ w).trans (sub_eq_zero.2 ?_)
  rw [hrow, h₂, h₃, h₄]

end Embedding

section Hedgehog

variable {π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g}
  {M : Bool × ι × W'.Res → Bool × ι × W.Res → ℝ}
  (hπ : IsHedgehog (residualForm W ι) (residualForm W' ι) π)
  (hs : ∀ g x, ∃ v, v.1 = x.1 ᵥ* Matrix.of M ∧ π g v = x ∧
    ∀ h u, π h u = 0 → residualForm W ι g h v u = 0)

include hπ hs

/-- The orthogonal section of a hedgehog fibration is a symplectic embedding. -/
theorem isSymplecticEmbedding_of_section : IsSymplecticEmbedding n W.deg W'.deg M := by
  have hrow : ∀ z, ∃ v : residualPart W ι (coordinateDegree W'.deg z), v.1 = M z ∧
      π _ v = ⟨_, single_mem_residualPart W' ι z 1⟩ ∧
        ∀ h u, π h u = 0 → residualForm W ι _ h v u = 0 := fun z => by
    obtain ⟨v, hv, h⟩ := hs _ ⟨_, single_mem_residualPart W' ι z 1⟩
    exact ⟨v, hv.trans (Matrix.single_one_vecMul _ _), h⟩
  refine isSymplecticEmbedding_of_rows (fun x y hy => ?_) fun x x' => ?_
  · obtain ⟨v, hv, -⟩ := hrow x
    rw [← hv]
    exact v.2 y hy
  · obtain ⟨v, hv, hx, h0⟩ := hrow x
    obtain ⟨v', hv', hx', -⟩ := hrow x'
    have h := apply_eq_of_orthogonal_fibres hπ isOddSymplectic_residualForm
      isOddSymplectic_residualForm h0 v'
    rw [hx, hx'] at h
    rw [← hv, ← hv']
    refine h.trans ((pairingMatrix_apply_pairing n W'.deg _ _).symm.trans ?_)
    simp [Pi.single_apply]

/-- **A hedgehog fibration with any gauge fixing has a section that is a map of complexes.** -/
theorem exists_chainMap_of_isHedgehog {L : Submodule ℝ (Bool × ι × W.Res → ℝ)}
    {κ : LaurentSeries ℂ} (hL : IsFibreIntegral n P.aPart W.deg W'.deg M L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing))
      (exp (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing)) κ) :
    ∃ Φ : ∀ g, residualPart W' ι g →ₗ[ℝ] residualPart W ι g, (∀ g x, π g (Φ g x) = x) ∧
      ∀ g x, fieldDifferential W ι g (Φ g x) = Φ (g - 1) (fieldDifferential W' ι g x) := by
  have hM := isSymplecticEmbedding_of_section hπ hs
  obtain ⟨M₁, hM₁, hcrit, hcross, hval⟩ := exists_criticalSection hM hL
  have hS : ∀ x y, actionValue W (M₁ x) (M₁ y) = W'.actionCoefficient x y := fun x y =>
    actionCoeff_injective ((hval x y).symm.trans (by
      have h := mul_exp_pair (A := W'.residualAction (ι := ι))
        (fun a => residualAction_eq_zero W' [a] (by simp)) one
        ⟨Sum.inl x, (1 : ℝ)⟩ ⟨Sum.inl y, (1 : ℝ)⟩
      rw [mul_one', residualAction_pair] at h
      simpa [one] using h))
  have hMM₁ : ∀ x z, coordinatePairing n W.deg (M x) (M₁ z) = pairingMatrix n W'.deg x z :=
    fun x z => by
    obtain ⟨m, de, e, f, σ, q, g, rfl, -, horth, -⟩ := hL
    have h := (Submodule.span_le (p := LinearMap.ker (pairingForm W.deg n (M x)))).2 (by
      rintro _ ⟨r, rfl⟩
      exact (coordinatePairing_symm W.deg _ _).trans (horth r x).1) ((hcrit z _).1 rfl).1
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.trans (coordinatePairing_rows hM x z)
  refine ⟨rowMap hM₁.1, fun g x => sub_eq_zero.1 (isOddSymplectic_residualForm.2.2.2.2 g _
    fun h y => ?_), rowMap_fieldDifferential hM₁ hcross hS⟩
  obtain ⟨v, hv, hy, h0⟩ := hs h y
  have h1 := apply_eq_of_orthogonal_fibres hπ isOddSymplectic_residualForm
    isOddSymplectic_residualForm h0 (rowMap hM₁.1 g x)
  rw [hy] at h1
  rw [isOddSymplectic_residualForm.2.2.2.1, map_sub, sub_eq_zero, ← h1]
  show coordinatePairing n W.deg v.1 (x.1 ᵥ* Matrix.of M₁) = _
  rw [hv, Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum]
  exact coordinatePairing_sum_smul hMM₁ y.1 x.1

end Hedgehog

section Ranks

/-- The residual field with given `A`-fields and no `B`-fields. -/
def fieldOfA (W : ResidualSpace P) (ι : Type) (q : ℕ) :
    (ι → W.homogeneousCoefficients q) →ₗ[ℝ] residualPart W ι (1 - q) where
  toFun a := ⟨fun y => if y.1 then (a y.2.1).1 y.2.2 else 0, fun ⟨k, i, r⟩ hy => by
    cases k
    · rfl
    · exact (a i).2 r fun h : W.deg r = q => hy (by simp [coordinateDegree, h])⟩
  map_add' a b := Subtype.ext (funext fun ⟨k, i, r⟩ => by cases k <;> simp)
  map_smul' c a := Subtype.ext (funext fun ⟨k, i, r⟩ => by cases k <;> simp)

/-- The `A`-fields of a residual field. -/
def coefficientsOfA (W : ResidualSpace P) (ι : Type) (q : ℕ) :
    residualPart W ι (1 - q) →ₗ[ℝ] (ι → W.homogeneousCoefficients q) where
  toFun v i := ⟨fun r => v.1 (true, i, r), fun r hr => v.2 _ fun h => hr (by
    simp only [coordinateDegree, if_true] at h
    omega)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The ranks of the differentials**: let a map of residual fields carry `B`-fields to `B`-fields
and have a section that is a map of complexes.  Then the differential has in each form degree at
most the rank on the base that it has above. -/
theorem boundaryRank_le_of_chainMap [Nonempty ι]
    {π : ∀ g, residualPart W ι g →ₗ[ℝ] residualPart W' ι g}
    {Φ : ∀ g, residualPart W' ι g →ₗ[ℝ] residualPart W ι g} (hΦ : ∀ g x, π g (Φ g x) = x)
    (hd : ∀ g x, fieldDifferential W ι g (Φ g x) = Φ (g - 1) (fieldDifferential W' ι g x))
    (hk : ∀ g v, (∀ i r, v.1 (true, i, r) = 0) → ∀ i t, (π g v).1 (true, i, t) = 0) (p : ℕ) :
    W'.boundaryRank p ≤ W.boundaryRank p := by
  cases p with
  | zero => exact le_rfl
  | succ q =>
    obtain ⟨τ, hτ⟩ := ((differentialA W').submoduleMap
      (W'.homogeneousCoefficients q)).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 (LinearMap.submoduleMap_surjective _ _))
    let G : (ι → W'.boundaries q) →ₗ[ℝ] (ι → W.boundaries q) :=
      ((differentialA W).submoduleMap (W.homogeneousCoefficients q)).compLeft ι ∘ₗ
        coefficientsOfA W ι q ∘ₗ Φ (1 - q) ∘ₗ fieldOfA W' ι q ∘ₗ τ.compLeft ι
    have hG : Function.Injective G := (injective_iff_map_eq_zero G).2 fun b hb => by
      have h1 : ∀ i r, (fieldDifferential W ι _ (Φ (1 - q) (fieldOfA W' ι q fun i => τ (b i)))).1
          (true, i, r) = 0 := fun i r => by
        rw [fieldDifferential_apply, if_pos rfl]
        exact mul_eq_zero_of_right _ (congrFun (congrArg Subtype.val (congrFun hb i)) r)
      funext i
      refine Subtype.ext (funext fun s => ?_)
      have h2 := hk _ _ h1 i s
      rw [hd, hΦ, fieldDifferential_apply, if_pos rfl] at h2
      have h3 := (mul_eq_zero.1 h2).resolve_left (by
        exact_mod_cast ((1 - q : ℤ).negOnePow).ne_zero)
      exact (congrFun (congrArg Subtype.val (congr($hτ (b i)))) s).symm.trans h3
    have h := LinearMap.finrank_le_finrank_of_injective hG
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul] at h
    exact Nat.le_of_mul_le_mul_left h (Finset.card_pos.2 Finset.univ_nonempty)

end Ranks

end QuantisationTheory.BVBFV
