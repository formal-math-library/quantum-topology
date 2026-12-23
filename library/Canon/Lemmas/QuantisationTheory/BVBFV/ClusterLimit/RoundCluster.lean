/-
Round forms of a seam cluster in linear coordinates integrate to zero.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.RoundWedge
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.LoopVanishing
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Round forms of a cluster in linear coordinates

A cluster has two horizontal coordinates for each free point and heights.  The product over its
edges of round two-forms, on a frame of a space with these linear coordinates, is the integrand
of a seam cluster, so it integrates to zero for any additive Haar measure when it has a cycle.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.integral_clusterForms_eq_zero`
* `QuantisationTheory.BVBFV.ClusterLimit.wedgeValue_eq_zero_of_kills`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Function BVBFV Matrix
open QuantisationTheory.BVBFV.SeamCluster

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

/-- The three terms of a round two-form at `v` with differentials `a`. -/
def roundTerms {K : Type*} (v : Fin 3 → ℝ) (a : Fin 3 → K → ℝ) :
    Fin 3 → ℝ × (K → ℝ) × (K → ℝ) :=
  ![(v 0, a 1, a 2), (-v 1, a 0, a 2), (v 2, a 0, a 1)]

theorem pairSumForm_roundTerms {K : Type*} [Fintype K] (v : Fin 3 → ℝ) (a : Fin 3 → K → ℝ)
    (u : Fin 2 → K → ℝ) :
    pairSumForm (roundTerms v a) u = Matrix.det (Matrix.of ![v,
      ![a 0 ⬝ᵥ u 0, a 1 ⬝ᵥ u 0, a 2 ⬝ᵥ u 0], ![a 0 ⬝ᵥ u 1, a 1 ⬝ᵥ u 1, a 2 ⬝ᵥ u 1]]) := by
  simp [pairSumForm, roundTerms, Fin.sum_univ_three, covectorPair_apply, coordCovector_apply,
    Matrix.det_fin_three]
  ring

/-- A product of multiples of two-forms. -/
theorem wedgeValue_map_smul_two {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {I : Type*} (L : List I) (s : I → ℝ) (f : I → W [⋀^Fin 2]→L[ℝ] ℝ) {M : ℕ}
    (w : Fin M → W) :
    wedgeValue (L.map fun i => (⟨2, s i • f i⟩ : HomForm W)) w =
      (L.map s).prod * wedgeValue (L.map fun i => (⟨2, f i⟩ : HomForm W)) w := by
  suffices h : ∀ pre : List (HomForm W),
      wedgeValue (pre ++ L.map fun i => (⟨2, s i • f i⟩ : HomForm W)) w =
        (L.map s).prod * wedgeValue (pre ++ L.map fun i => (⟨2, f i⟩ : HomForm W)) w from
    h []
  intro pre
  induction L generalizing pre with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, wedgeValue_smul,
      List.append_cons]
    refine (congrArg (s i * ·) (ih _)).trans ?_
    rw [List.append_assoc, mul_assoc]
    rfl

section Cluster

variable {m k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

/-- The linear coordinates of a cluster. -/
abbrev ClusterIndex (m : ℕ) (H : Type*) : Type _ :=
  (Fin 2 × Fin m) ⊕ H

/-- A horizontal differential of an edge. -/
def horizontalRow (B : Matrix (Fin (m + k)) (Fin m) ℝ) (c : Fin 2) (i : Fin (m + k)) :
    ClusterIndex m H → ℝ :=
  Sum.elim (fun p => if p.1 = c then B i p.2 else 0) 0

/-- A horizontal component of the points. -/
def horizontalPart (c : Fin 2) (x : ClusterIndex m H → ℝ) : Fin m → ℝ :=
  fun a => x (Sum.inl (c, a))

/-- The heights. -/
def heightPart (x : ClusterIndex m H → ℝ) : H → ℝ :=
  fun w => x (Sum.inr w)

/-- The normal differential of an edge between `p` and `q`. -/
def normalRow (p q : H) (T : ℝ × ℝ →L[ℝ] ℝ) : H → ℝ :=
  fun w => T (if p = w then 1 else 0, if q = w then 1 else 0)

omit [DecidableEq H] in
theorem horizontalRow_dotProduct (B : Matrix (Fin (m + k)) (Fin m) ℝ) (c : Fin 2)
    (i : Fin (m + k)) (x : ClusterIndex m H → ℝ) :
    horizontalRow B c i ⬝ᵥ x = (B *ᵥ horizontalPart c x) i := by
  simp only [horizontalRow, horizontalPart, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]
  simp

omit [Fintype H] in
theorem normalRow_dotProduct [Fintype H] (p q : H) (T : ℝ × ℝ →L[ℝ] ℝ)
    (x : ClusterIndex m H → ℝ) :
    (Sum.elim 0 (normalRow p q T) : ClusterIndex m H → ℝ) ⬝ᵥ x =
      T (heightPart x p, heightPart x q) := by
  have hsum : ((heightPart x p, heightPart x q) : ℝ × ℝ) = ∑ w : H,
      heightPart x w • ((if p = w then (1 : ℝ) else 0, if q = w then (1 : ℝ) else 0)) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [hsum, map_sum]
  simp only [normalRow, heightPart, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun w _ => mul_comm _ _

variable (B : Matrix (Fin (m + k)) (Fin m) ℝ) (p q : Fin (m + k) → H)
  (τ : Fin (m + k) → ℝ × ℝ → ℝ) (τ' : Fin (m + k) → ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)

/-- The normal functions of the edges. -/
def normalFunctions (t : H → ℝ) (i : Fin (m + k)) : ℝ :=
  τ i (t (p i), t (q i))

/-- Their differentials. -/
def normalRows (t : H → ℝ) (i : Fin (m + k)) : H → ℝ :=
  normalRow (p i) (q i) (τ' i (t (p i), t (q i)))

/-- The vector of an edge. -/
def clusterVector (x : ClusterIndex m H → ℝ) (i : Fin (m + k)) : Fin 3 → ℝ :=
  ![(B *ᵥ horizontalPart 0 x) i, (B *ᵥ horizontalPart 1 x) i,
    normalFunctions p q τ (heightPart x) i]

/-- The length of the vector. -/
def clusterLength (x : ClusterIndex m H → ℝ) (i : Fin (m + k)) : ℝ :=
  edgeLength B (horizontalPart 0 x) (horizontalPart 1 x) (normalFunctions p q τ (heightPart x)) i

/-- The terms of the round two-form of an edge. -/
def clusterTerms (x : ClusterIndex m H → ℝ) (i : Fin (m + k)) :
    Fin 3 → ℝ × (ClusterIndex m H → ℝ) × (ClusterIndex m H → ℝ) :=
  roundTerms (clusterVector B p q τ x i)
    ![horizontalRow B 0 i, horizontalRow B 1 i, Sum.elim 0 (normalRows p q τ' (heightPart x) i)]

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.IsAddHaarMeasure] {d : ℕ}

omit [FiniteDimensional ℝ Y] in
/-- **Round forms of a cluster with a cycle integrate to zero.** -/
theorem integral_clusterForms_eq_zero (hB : Injective B.mulVec) (hrow : ∀ i, ∃ a, B i a ≠ 0)
    (hk : 0 < k) (hτ : ∀ i, Measurable (τ i)) (c : Fin (m + k) → ℝ)
    (Θ : Y ≃L[ℝ] (ClusterIndex m H → ℝ)) (b : Basis (Fin d) ℝ Y) (Φ : Y → List (HomForm Y))
    (hΦ : ∀ y, Φ y = ((List.finRange (m + k)).map fun i => (⟨2,
      (c i * (clusterLength B p q τ (Θ y) i)⁻¹ ^ 3) •
        pairSumForm (clusterTerms B p q τ τ' (Θ y) i)⟩ :
          HomForm (ClusterIndex m H → ℝ))).map
        fun g : HomForm (ClusterIndex m H → ℝ) => g.comp (Θ : Y →L[ℝ] ClusterIndex m H → ℝ))
    (hint : Integrable (fun y => wedgeValue (Φ y) b) μ) :
    ∫ y, wedgeValue (Φ y) b ∂μ = 0 := by
  classical
  have hd : Fintype.card (ClusterIndex m H) = d := by
    rw [← finrank_fintype_fun_eq_card ℝ, ← Θ.toLinearEquiv.finrank_eq, finrank_eq_card_basis b,
      Fintype.card_fin]
  let q₀ : Fin d ≃ ClusterIndex m H := (Fintype.equivFinOfCardEq hd).symm
  let be : Basis (Fin d) ℝ Y :=
    ((Pi.basisFun ℝ (ClusterIndex m H)).reindex q₀.symm).map Θ.toLinearEquiv.symm
  let sum : ClusterIndex m H ⊕ Fin (m + k) ≃ Coordinate m k H := Equiv.sumAssoc _ _ _
  let qq := frontOrder q₀ (Equiv.refl (Fin (m + k))) sum
  let G : (H → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) → ℝ := fun z =>
    (∏ i, (edgeLength B z.2.1 z.2.2 (normalFunctions p q τ z.1) i)⁻¹ ^ 3) *
      topFunctional qq ((List.ofFn (parameterDiff (coordinateGen (normalRows p q τ' z.1)))).prod *
        (List.ofFn (twoForm B (coordinateGen (normalRows p q τ' z.1)) z.2.1 z.2.2
          (normalFunctions p q τ z.1))).prod)
  let e₂ : (ClusterIndex m H → ℝ) ≃L[ℝ] (H → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ)) :=
    LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (heightPart x, horizontalPart 0 x, horizontalPart 1 x)
      map_add' := fun x x' => rfl
      map_smul' := fun r x => rfl
      invFun := fun z => Sum.elim (fun i => ![z.2.1, z.2.2] i.1 i.2) z.1
      left_inv := fun x => funext fun i => by
        rcases i with ⟨i, a⟩ | w
        · fin_cases i <;> rfl
        · rfl
      right_inv := fun z => rfl }
  let coords := Θ.trans e₂
  have htop : ∀ y, wedgeValue (Φ y) b = be.det b * (∏ i, c i) * G (coords y) := fun y => by
    obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue (Φ y) d
    rw [← hΩ, Ω.eq_smul_basis_det be, AlternatingMap.smul_apply, hΩ, smul_eq_mul,
      mul_comm _ (be.det b), mul_assoc]
    refine congrArg _ ?_
    rw [hΦ, wedgeValue_map_comp,
      show ⇑(Θ : Y →L[ℝ] ClusterIndex m H → ℝ) ∘ ⇑be = fun j => Pi.single (q₀ j) 1 from
        funext fun j => by simp [be],
      wedgeValue_map_smul_two]
    have hb := wedgeValue_pairSums q₀ (clusterTerms B p q τ τ' (Θ y)) (List.finRange (m + k)) []
    simp only [List.map_nil, List.nil_append, List.prod_nil, one_mul] at hb
    rw [hb, ← topFunctional_front q₀ (Equiv.refl (Fin (m + k))) sum, ← List.ofFn_eq_map,
      List.prod_ofFn, Finset.prod_mul_distrib, mul_assoc]
    refine congrArg _ (congrArg _ (congrArg _ (congrArg₂ (· * ·) ?_ ?_)))
    · refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      rfl
    · rw [map_list_prod, List.map_map, List.ofFn_eq_map]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      have hh : ∀ r : Fin 2, extendCoords sum (horizontalRow B r i) =
          ∑ a, B i a • (Pi.single (Sum.inl (r, a)) 1 : Coordinate m k H → ℝ) := fun r => by
        ext (⟨r', a⟩ | w | j) <;>
          simp [extendCoords, sum, horizontalRow, Pi.single_apply, Finset.sum_apply, Prod.ext_iff]
        by_cases h : r' = r <;> simp [h]
      have hn : extendCoords sum
          (Sum.elim 0 (normalRows p q τ' (heightPart (Θ y)) i) : ClusterIndex m H → ℝ) =
          (Sum.elim 0 (Sum.elim (normalRows p q τ' (heightPart (Θ y)) i) 0) :
            Coordinate m k H → ℝ) := by
        ext (r | w | j) <;> simp [extendCoords, sum]
      simp [twoForm, edgeDiff, du, normalDiff, coordinateGen, pairSumElt, clusterTerms, roundTerms,
        clusterVector, Fin.sum_univ_three, hh, hn, sub_eq_add_neg, coords, e₂]
      rfl
  rcases eq_or_ne (be.det b * ∏ i, c i) 0 with h0 | h0
  · exact integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => by simp [htop, h0])
  simp only [htop] at hint ⊢
  rw [integral_const_mul, show ∫ y, G (coords y) ∂μ = ∫ z, G z ∂μ.map coords from
    (coords.toHomeomorph.measurableEmbedding.integral_map G).symm]
  have : (μ.map coords).IsAddHaarMeasure := coords.isAddHaarMeasure_map μ
  have hG : Integrable G (μ.map coords) :=
    coords.toHomeomorph.measurableEmbedding.integrable_map_iff.2
      ((hint.const_mul (be.det b * ∏ i, c i)⁻¹).congr (Filter.Eventually.of_forall fun y =>
        inv_mul_cancel_left₀ h0 _))
  let μ₂ : Measure ((H → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ))) :=
    (volume : Measure (H → ℝ)).prod (volume : Measure ((Fin m → ℝ) × (Fin m → ℝ)))
  have : (volume : Measure ((Fin m → ℝ) × (Fin m → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Fin m → ℝ))
      (volume : Measure (Fin m → ℝ))
  have : μ₂.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure (H → ℝ))
    (volume : Measure ((Fin m → ℝ) × (Fin m → ℝ)))
  have hGμ : Integrable G μ₂ := by
    rw [Measure.isAddLeftInvariant_eq_smul μ₂ (μ.map coords)]
    exact hG.smul_measure_nnreal
  rw [Measure.isAddLeftInvariant_eq_smul (μ.map coords) μ₂, integral_smul_nnreal_measure]
  refine mul_eq_zero_of_right _ (smul_eq_zero_of_right _ ?_)
  -- the cycles
  set K := LinearMap.ker (Bᵀ).mulVecLin
  have hK : finrank ℝ K = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Bᵀ).mulVecLin
    have h2 : finrank ℝ (LinearMap.range (Bᵀ).mulVecLin) = m := by
      rw [← Matrix.rank, Matrix.rank_transpose, Matrix.rank,
        LinearMap.finrank_range_of_inj (f := B.mulVecLin) hB, finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    rw [h2, finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
    exact Nat.add_left_cancel h1
  let bK : Basis (Fin k) ℝ K := Module.finBasisOfFinrankEq ℝ K hK
  let C : Matrix (Fin (m + k)) (Fin k) ℝ := fun i j => (bK j).1 i
  have hC : ∀ x, C *ᵥ x = (∑ j, x j • bK j).1 := fun x => by
    ext i
    simp [C, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  have hCinj : Injective C.mulVec := fun x x' h => by
    have h' : (∑ j, x j • bK j) = ∑ j, x' j • bK j := Subtype.ext (by rw [← hC, ← hC]; exact h)
    exact funext fun j => Fintype.linearIndependent_iffₛ.1 bK.linearIndependent x x' h' j
  have hBC : Bᵀ * C = 0 := by
    ext a j
    exact congrFun (bK j).2 a
  have hspan : ∀ y, Bᵀ *ᵥ y = 0 → ∃ x, C *ᵥ x = y := fun y hy =>
    ⟨bK.repr ⟨y, hy⟩, by rw [hC, bK.sum_repr]⟩
  have hτm : Measurable (normalFunctions p q τ) := measurable_pi_iff.2 fun i =>
    (hτ i).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  refine integral_topFunctional_eq_zero qq (normalRows p q τ') hB hCinj hBC hspan hk hτm ?_ hGμ
  rw [Filter.eventually_all]
  intro i
  obtain ⟨a, ha⟩ := hrow i
  let f : ((H → ℝ) × ((Fin m → ℝ) × (Fin m → ℝ))) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (B.mulVecLin.comp
      ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)))
  have hne : LinearMap.ker f ≠ ⊤ := fun h => by
    have h1 : f (0, Pi.single a 1, 0) = 0 := by
      rw [← LinearMap.mem_ker, h]
      exact Submodule.mem_top
    simp [f, ha] at h1
  refine Filter.eventually_of_mem (measure_eq_zero_iff_ae_notMem.1
    (Measure.addHaar_submodule μ₂ _ hne)) fun z hz h => hz ?_
  have h' := (Real.sqrt_eq_zero (by positivity)).1 h
  show (B *ᵥ z.2.1) i = 0
  nlinarith [sq_nonneg ((B *ᵥ z.2.1) i), sq_nonneg ((B *ᵥ z.2.2) i),
    sq_nonneg (normalFunctions p q τ z.1 i)]

end Cluster

/-- **A product all of whose factors kill one vector vanishes on a frame.** -/
theorem wedgeValue_eq_zero_of_kills {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {d : ℕ} (b : Basis (Fin d) ℝ Y) (π : Y →L[ℝ] Y) {y : Y} (hy : y ≠ 0)
    (hπ : π y = 0) (Φ : List (HomForm Y)) (hΦ : (Φ.map fun g : HomForm Y => g.comp π) = Φ) :
    wedgeValue Φ b = 0 := by
  have hdet : LinearMap.det π.toLinearMap = 0 :=
    LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h => by
      have hm : y ∈ LinearMap.ker π.toLinearMap := hπ
      rw [h, Submodule.mem_bot] at hm
      exact hy hm
  rw [← hΦ, wedgeValue_map_comp]
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_eq_wedgeValue Φ d
  rw [← hΩ, Ω.eq_smul_basis_det b, AlternatingMap.smul_apply,
    show ⇑π ∘ ⇑b = π.toLinearMap ∘ b from rfl, Basis.det_comp, hdet, zero_mul, smul_zero]

end QuantisationTheory.BVBFV.ClusterLimit

end
