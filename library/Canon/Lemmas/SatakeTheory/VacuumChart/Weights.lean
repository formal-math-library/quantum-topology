import Canon.Lemmas.Comodule.WeightDecomposition
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ComatrixRows
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Along
import Canon.Lemmas.SatakeTheory.VacuumChart.Exponential
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Weights of the rows of a torsor induced from a split torus

Let a torsor `T` of a group be induced from a torsor `U` of a split torus. The rows of `T` are sums
of rows of weights, and the vertical derivation of an adjoint row of weight not zero is locally
nilpotent.

## Main definitions

* `SatakeTheory.CoarseFunctor.weightPart`: the part of a weight of a vector of a comodule.
* `SatakeTheory.CoarseFunctor.weightRows`: the rows of a weight.

## Main results

* `SatakeTheory.CoarseFunctor.iSup_weightRows`
* `SatakeTheory.CoarseFunctor.adjointDerivation_mem_nilpotentDerivations`
-/

noncomputable section

open TensorProduct RightComodule Coalgebra
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsSpectral (HomAlong)

universe u

namespace SatakeTheory.CoarseFunctor

section Part

variable {k Λ V : Type u} [Field k] [AddCommGroup Λ] [AddCommGroup V] [Module k V]

variable (k) in
/-- The coefficient of a character. -/
def characterCoefficient (χ : Λ) : AddMonoidAlgebra k Λ →ₗ[k] k :=
  Finsupp.lapply χ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- The part of weight `χ` of a vector of a comodule of a split torus. -/
def weightPart (M : RightComodule k (AddMonoidAlgebra k Λ) V) (χ : Λ) : V →ₗ[k] V :=
  M.reynolds (characterCoefficient k χ)

omit [AddCommGroup Λ] in
open Classical in
/-- The coefficients of a multiple of a character. -/
theorem characterCoefficient_single (χ ψ : Λ) (r : k) :
    characterCoefficient k χ (AddMonoidAlgebra.single ψ r) = if ψ = χ then r else 0 := by
  simp [characterCoefficient, Finsupp.single_apply]

/-- Contracting the first leg of a comultiplication with the coefficient of a character. -/
theorem lid_rTensor_characterCoefficient (χ : Λ) (a : AddMonoidAlgebra k Λ) :
    TensorProduct.lid k _ ((characterCoefficient k χ).rTensor _ (comul (R := k) a)) =
      characterCoefficient k χ a • AddMonoidAlgebra.single χ 1 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_smul]
  | single ψ r =>
    by_cases h : ψ = χ
    · subst h
      simp [characterCoefficient_single]
    · simp [characterCoefficient_single, h]

/-- Contracting the second leg of a comultiplication with the coefficient of a character. -/
theorem rid_lTensor_characterCoefficient (χ : Λ) (a : AddMonoidAlgebra k Λ) :
    TensorProduct.rid k _ ((characterCoefficient k χ).lTensor _ (comul (R := k) a)) =
      characterCoefficient k χ a • AddMonoidAlgebra.single χ 1 := by
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_smul]
  | single ψ r =>
    by_cases h : ψ = χ
    · subst h
      simp [characterCoefficient_single]
    · simp [characterCoefficient_single, h]

variable (M : RightComodule k (AddMonoidAlgebra k Λ) V)

/-- The part of a weight has this weight. -/
theorem coact_weightPart (χ : Λ) (v : V) :
    M.coact (weightPart M χ v) = weightPart M χ v ⊗ₜ AddMonoidAlgebra.single χ 1 := by
  have h₁ : M.coact (weightPart M χ v) = TensorProduct.rid k _
      ((characterCoefficient k χ).lTensor _ (M.coact.rTensor _ (M.coact v))) :=
    (rid_lTensor_rTensor M.coact _ (M.coact v)).symm
  rw [h₁, rid_lTensor_tensor, assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply, weightPart,
    reynolds_apply]
  have h₃ : (((TensorProduct.rid k _).toLinearMap ∘ₗ (characterCoefficient k χ).lTensor _) ∘ₗ
      comul (R := k)) = (characterCoefficient k χ).smulRight (AddMonoidAlgebra.single χ 1) :=
    LinearMap.ext fun a ↦ rid_lTensor_characterCoefficient χ a
  rw [h₃]
  induction M.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul x c =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.smulRight_apply,
      TensorProduct.rid_tmul, tmul_smul, smul_tmul']
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- The projection to a weight commutes with the coaction. -/
theorem isEquivariant_weightPart (χ : Λ) : M.IsEquivariant M (weightPart M χ) := by
  refine LinearMap.ext fun v ↦ ?_
  have key (z : (V ⊗[k] AddMonoidAlgebra k Λ) ⊗[k] AddMonoidAlgebra k Λ) :
      ((TensorProduct.rid k V).toLinearMap ∘ₗ (characterCoefficient k χ).lTensor V).rTensor _ z =
        ((TensorProduct.lid k _).toLinearMap ∘ₗ (characterCoefficient k χ).rTensor _).lTensor V
          (TensorProduct.assoc k V _ _ z) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x c =>
      induction x with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
      | tmul x b => simp [smul_tmul']
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coact_weightPart]
  refine (LinearMap.rTensor_comp_apply _ ((TensorProduct.rid k V).toLinearMap ∘ₗ
    (characterCoefficient k χ).lTensor V) M.coact _).trans ((key _).trans ?_)
  rw [assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply, weightPart, reynolds_apply]
  have h₃ : (((TensorProduct.lid k _).toLinearMap ∘ₗ (characterCoefficient k χ).rTensor _) ∘ₗ
      comul (R := k)) = (characterCoefficient k χ).smulRight (AddMonoidAlgebra.single χ 1) :=
    LinearMap.ext fun a ↦ lid_rTensor_characterCoefficient χ a
  rw [h₃]
  induction M.coact v using TensorProduct.induction_on with
  | zero => simp
  | tmul x c =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.smulRight_apply,
      TensorProduct.rid_tmul, tmul_smul, smul_tmul']
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- A vector is the sum of its parts of weights. -/
theorem exists_sum_weightPart (v : V) :
    ∃ s : Finset Λ, ∀ t, s ⊆ t → ∑ χ ∈ t, weightPart M χ v = v := by
  classical
  have key (z : V ⊗[k] AddMonoidAlgebra k Λ) : ∃ s : Finset Λ, ∀ t, s ⊆ t →
      ∑ χ ∈ t, TensorProduct.rid k V ((characterCoefficient k χ).lTensor V z) =
        TensorProduct.rid k V ((counit (R := k)).lTensor V z) := by
    induction z with
    | zero => exact ⟨∅, fun t _ ↦ by simp⟩
    | add x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨s', hs'⟩ := hy
      exact ⟨s ∪ s', fun t ht ↦ by
        simp only [map_add, Finset.sum_add_distrib, hs t (Finset.union_subset_left ht),
          hs' t (Finset.union_subset_right ht)]⟩
    | tmul x a =>
      induction a using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨∅, fun t _ ↦ by simp⟩
      | add a b ha hb =>
        obtain ⟨s, hs⟩ := ha
        obtain ⟨s', hs'⟩ := hb
        exact ⟨s ∪ s', fun t ht ↦ by
          simp only [tmul_add, map_add, Finset.sum_add_distrib, hs t (Finset.union_subset_left ht),
            hs' t (Finset.union_subset_right ht)]⟩
      | single ψ r =>
        refine ⟨{ψ}, fun t ht ↦ ?_⟩
        rw [Finset.sum_eq_single_of_mem ψ (ht (Finset.mem_singleton_self ψ)) fun χ _ hχ ↦ by
          simp [characterCoefficient_single, hχ.symm]]
        simp [characterCoefficient_single]
  obtain ⟨s, hs⟩ := key (M.coact v)
  exact ⟨s, fun t ht ↦ (hs t ht).trans (M.rid_lTensor_counit_coact v)⟩

end Part

section Torus

variable {k Λ B : Type u} [Field k] [AddCommGroup Λ] [CommRing B] [Algebra k B]
  (U : AffineTorsor k (AddMonoidAlgebra k Λ) B)

/-- The functions of weight `χ` on a torsor of a split torus. -/
def torusWeight (χ : Λ) : Submodule B U where
  carrier := {u | U.coaction.coact u = u ⊗ₜ AddMonoidAlgebra.single χ 1}
  add_mem' {u v} (hu : _ = _) (hv : _ = _) := by
    rw [Set.mem_ofPred_eq, map_add, hu, hv, add_tmul]
  zero_mem' := by simp
  smul_mem' b u (hu : _ = _) := by
    have h := (U.isAlgebraCoaction.isEquivariant_mulLeft (U.isTorsor.isInvariantOver b)).apply u
    rw [Algebra.smul_def]
    exact h.symm.trans (by rw [hu]; rfl)

variable {U}

/-- The weights of products. -/
theorem mul_mem_torusWeight {χ ψ : Λ} {u v : U} (hu : u ∈ torusWeight U χ)
    (hv : v ∈ torusWeight U ψ) : u * v ∈ torusWeight U (χ + ψ) := by
  have h := map_mul U.isAlgebraCoaction.algHom u v
  refine h.trans ((congrArg₂ (· * ·) hu hv).trans ?_)
  rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, one_mul]

/-- The part of a weight of a function of this weight is the function. -/
theorem weightPart_eq_self {χ : Λ} {u : U} (hu : u ∈ torusWeight U χ) :
    weightPart U.coaction χ u = u := by
  refine (reynolds_apply _ _ _).trans ?_
  rw [show U.coaction.coact u = _ from hu]
  simp [characterCoefficient_single]

/-- The part of another weight of a function of a weight vanishes. -/
theorem weightPart_eq_zero {χ ψ : Λ} (h : ψ ≠ χ) {u : U} (hu : u ∈ torusWeight U ψ) :
    weightPart U.coaction χ u = 0 := by
  refine (reynolds_apply _ _ _).trans ?_
  rw [show U.coaction.coact u = _ from hu]
  simp [characterCoefficient_single, h]

end Torus

section Rows

variable {k H Λ B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ] [CommRing B]
  [Algebra k B] {π : H →ₐc[k] AddMonoidAlgebra k Λ} {T : AffineTorsor k H B}
  {U : AffineTorsor k (AddMonoidAlgebra k Λ) B} (r : HomAlong π (AlgHom.id k B) T U) {n : ℕ}
  (c : Fin n → Fin n → H)

/-- The rows of weight `χ` of a torsor induced from a torsor of a split torus. -/
def weightRows (χ : Λ) : Submodule B (T.rows c) where
  carrier := {v | ∀ j, r.toAlgHom ((v : Fin n → T) j) ∈ torusWeight U χ}
  add_mem' {v w} hv hw j := by
    simpa only [Submodule.coe_add, Pi.add_apply, map_add] using add_mem (hv j) (hw j)
  zero_mem' j := by simp
  smul_mem' b v hv j := by
    have h : r.toAlgHom (((b • v : T.rows c) : Fin n → T) j) =
        b • r.toAlgHom ((v : Fin n → T) j) := by
      simp [Algebra.smul_def, r.map_algebraMap]
    exact h ▸ Submodule.smul_mem _ b (hv j)

variable {c}

/-- The part of a weight of a row. -/
theorem exists_weightRows_part (hc : FDComod.IsComatrix (k := k) c) (v : T.rows c) (χ : Λ) :
    ∃ w ∈ weightRows r c χ, ∀ j, r.toAlgHom ((w : Fin n → T) j) =
      weightPart U.coaction χ (r.toAlgHom ((v : Fin n → T) j)) := by
  have hv := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.mapRows v).2
  obtain ⟨w, hw⟩ := (r.bijective_mapRows hc).2 ⟨fun j ↦ weightPart U.coaction χ
    ((r.mapRows v : Fin n → U) j), (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2
      fun j ↦ by
        rw [← (isEquivariant_weightPart U.coaction χ).apply, hv j, map_sum]
        rfl⟩
  have hw (j) : r.toAlgHom ((w : Fin n → T) j) =
      weightPart U.coaction χ (r.toAlgHom ((v : Fin n → T) j)) :=
    congrFun (congrArg Subtype.val hw) j
  exact ⟨w, fun j ↦ by rw [hw]; exact coact_weightPart _ _ _, hw⟩

/-- **Rows are sums of rows of weights.** -/
theorem iSup_weightRows (hc : FDComod.IsComatrix (k := k) c) : ⨆ χ, weightRows r c χ = ⊤ := by
  classical
  refine eq_top_iff.2 fun v _ ↦ ?_
  choose w hw hwv using exists_weightRows_part r hc v
  choose s hs using fun j ↦ exists_sum_weightPart U.coaction (r.toAlgHom ((v : Fin n → T) j))
  have : v = ∑ χ ∈ Finset.univ.biUnion s, w χ := (r.bijective_mapRows hc).1 <| by
    refine Subtype.ext (funext fun j ↦ ?_)
    rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    refine ((hs j _ (Finset.subset_biUnion_of_mem s (Finset.mem_univ j))).symm.trans ?_)
    exact Finset.sum_congr rfl fun χ _ ↦ (hwv χ j).symm
  rw [this]
  exact Submodule.sum_mem _ fun χ _ ↦ Submodule.mem_iSup_of_mem χ (hw χ)

/-- Finitely many weights occur in the rows of a matrix. -/
theorem exists_weightRows_eq_bot (hc : FDComod.IsComatrix (k := k) c) :
    ∃ s : Finset Λ, ∀ χ ∉ s, weightRows r c χ = ⊥ := by
  classical
  refine ⟨Finset.univ.biUnion fun p : Fin n × Fin n ↦
    (AddMonoidAlgebra.coeffLinearEquiv k (π (c p.1 p.2))).support, fun χ hχ ↦ ?_⟩
  refine eq_bot_iff.2 fun v hv ↦ (r.bijective_mapRows hc).1 ?_
  refine Subtype.ext (funext fun j ↦ ?_)
  have hrow := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (r.mapRows v).2 j
  refine (weightPart_eq_self (hv j)).symm.trans ((reynolds_apply _ _ _).trans ?_)
  rw [show U.coaction.coact (r.toAlgHom ((v : Fin n → T) j)) = _ from hrow, map_sum, map_sum,
    map_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h : characterCoefficient k χ (π (c i j)) = 0 := by
    by_contra h
    exact hχ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  rw [LinearMap.lTensor_tmul, h, tmul_zero, map_zero]

variable [Algebra.FiniteType k H] {m : ℕ} {b : Module.Basis (Fin m) k (PointDerivation k H)}
  {d : Fin m → Fin m → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

/-- The derivation of an adjoint row of a weight changes the weights of rows. -/
theorem mapRows_mem_weightRows {χ ψ : Λ} {v : T.rows fun i j ↦ antipode k (d j i)}
    (hv : v ∈ weightRows r _ χ) {w : T.rows c} (hw : w ∈ weightRows r c ψ) :
    (adjointDerivation T hd v).2.mapRows w ∈ weightRows r c (ψ + χ) := fun j ↦ by
  have h : r.toAlgHom ((adjointDerivation T hd v).1 ((w : Fin n → T) j)) =
      ∑ i, r.toAlgHom ((w : Fin n → T) i) *
        ∑ l, PointDerivation.toForm k H (b l) (c i j) • r.toAlgHom ((v : Fin m → T) l) := by
    rw [adjointDerivation_apply, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 w.2 j]
    simp [formOfRow_apply]
  refine h ▸ Submodule.sum_mem _ fun i _ ↦ mul_mem_torusWeight (hw i) ?_
  exact Submodule.sum_mem _ fun l _ ↦ by
    rw [← algebraMap_smul B]
    exact Submodule.smul_mem _ _ (hv l)

/-- **The derivation of an adjoint row of weight not zero is locally nilpotent.** -/
theorem adjointDerivation_mem_nilpotentDerivations [IsAddTorsionFree Λ] {χ : Λ} (hχ : χ ≠ 0)
    {v : T.rows fun i j ↦ antipode k (d j i)} (hv : v ∈ weightRows r _ χ) :
    (adjointDerivation T hd v).1 ∈ nilpotentDerivations T := by
  refine ⟨(adjointDerivation T hd v).2, fun a ↦ ?_⟩
  obtain ⟨n, c, w, hc, hw, -, ha⟩ := T.coaction.exists_equivariant_row (S := ⊤)
    (fun x _ ↦ LinearMap.rTensor_surjective H (fun x ↦ ⟨⟨x, trivial⟩, rfl⟩) _) (x := a) trivial
  obtain ⟨s, hs⟩ := exists_weightRows_eq_bot r hc
  set δ := (adjointDerivation T hd v).2.mapRows (c := c)
  have key (x : T.rows c) : ∃ m, (δ ^ m) x = 0 := by
    have hx : x ∈ ⨆ χ, weightRows r c χ := by rw [iSup_weightRows r hc]; trivial
    induction hx using Submodule.iSup_induction' with
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, by rw [map_add, Module.End.pow_map_zero_of_le (le_max_left _ _) hN,
        Module.End.pow_map_zero_of_le (le_max_right _ _) hM, add_zero]⟩
    | mem ψ x hx =>
      have hm (m : ℕ) : (δ ^ m) x ∈ weightRows r c (ψ + m • χ) := by
        induction m with
        | zero => simpa using hx
        | succ m ih =>
          rw [pow_succ', succ_nsmul, ← add_assoc]
          exact mapRows_mem_weightRows r hd hv ih
      have hinj : Function.Injective fun m : ℕ ↦ ψ + m • χ := fun m m' h ↦
        Nat.cast_injective (smul_left_injective ℤ hχ (by simpa using add_left_cancel h))
      obtain ⟨_, ⟨m, rfl⟩, hms⟩ := (Set.infinite_range_of_injective hinj).exists_notMem_finset s
      exact ⟨m, (Submodule.mem_bot B).1 (hs _ hms ▸ hm m)⟩
  have hpow (m : ℕ) (x : T.rows c) (j) :
      ((δ ^ m) x : Fin n → T) j = ((adjointDerivation T hd v).1 ^ m) ((x : Fin n → T) j) := by
    induction m generalizing x with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]; rfl
  obtain ⟨m, hm⟩ := key ⟨w, (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 hw⟩
  refine ⟨m, ?_⟩
  have : Submodule.span k (Set.range w) ≤ LinearMap.ker ((adjointDerivation T hd v).1 ^ m) :=
    Submodule.span_le.2 <| by
      rintro _ ⟨j, rfl⟩
      exact (hpow m _ j).symm.trans (congrFun (congrArg Subtype.val hm) j)
  exact this ha

end Rows

end SatakeTheory.CoarseFunctor
