import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.CanonicalSeries
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightMonomials
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Canonical series as morphisms of weight representations over a domain

Over a domain in which the parameter is no root of unity a canonical series acts on every tensor
product of weight representations; the action intertwines the coproduct with its conjugate by the
Cartan part, because it does so over the field of fractions. Followed by a bicharacter and the flip
it is an isomorphism of weight representations.

## Main definitions

* `Canon.WeightRepresentation.seriesOperator`: the value of a series on `V ⊗ W`.
* `Canon.WeightRepresentation.cartanOperator`: the Cartan part on `V ⊗ W`.
* `Canon.WeightRepresentation.cartanFlipHom`: the flip after the Cartan part and an operator.
* `Canon.WeightRepresentation.braidingHom`: the flip after the Cartan part and the series.

## Main results

* `Canon.WeightRepresentation.isSeriesMap_braidingHom`
* `Canon.WeightRepresentation.bijective_braidingHom`
-/

noncomputable section

open Finsupp TensorProduct
open CategoryTheory

namespace Canon.WeightRepresentation

open RootDatum.TriangularModel

universe u v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {S : Type u} [CommRing S] {q : Sˣ} (V W : WeightRepresentation R q)

/-! ### Monomials -/

lemma rootHom_wordDegree (a : List I) : R.rootHom (Pos.wordDegree a) = (a.map R.root).sum := by
  induction a with
  | nil => simp
  | cons i a ih => simp [ih]

/-- Only finitely many monomials in the `E i` are not zero on a weight representation. -/
lemma exists_monomialE_support (hinj : Function.Injective R.rootHom) :
    ∃ s : Finset (List I), ∀ a ∉ s, V.monomialE a = 0 := by
  classical
  obtain ⟨t, ht⟩ := V.exists_weights
  have hfin : (R.rootHom ⁻¹' ↑((t ×ˢ t).image fun p => p.2 - p.1)).Finite :=
    (Finset.finite_toSet _).preimage hinj.injOn
  let words : (I →₀ ℤ) → Finset (List I) := fun β =>
    if h : ∃ a : List I, Pos.wordDegree a = β then h.choose.permutations.toFinset else ∅
  refine ⟨hfin.toFinset.biUnion words, fun a ha => V.ext_weight fun μ v hv => ?_⟩
  by_contra hv0
  have hμ : μ ∈ t := by
    by_contra h
    rw [ht μ h, Submodule.mem_bot] at hv
    exact hv0 (by simp [hv])
  have hμ' : μ + R.rootHom (Pos.wordDegree a) ∈ t := by
    by_contra h
    have h₁ := V.monomialE_mem a hv
    rw [← rootHom_wordDegree, ht _ h, Submodule.mem_bot] at h₁
    exact hv0 (by simp [h₁])
  have hex : ∃ b : List I, Pos.wordDegree b = Pos.wordDegree a := ⟨a, rfl⟩
  refine ha (Finset.mem_biUnion.2 ⟨Pos.wordDegree a, ?_, ?_⟩)
  · exact hfin.mem_toFinset.2 (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(μ, μ + R.rootHom (Pos.wordDegree a)), Finset.mem_product.2 ⟨hμ, hμ'⟩, by simp⟩))
  · rw [show words _ = hex.choose.permutations.toFinset from dif_pos hex, List.mem_toFinset,
      List.mem_permutations]
    exact (wordDegree_eq_iff_perm.1 hex.choose_spec).symm

/-! ### The value of a series -/

variable (θ : List I → List I →₀ S)

/-- The value `∑ θ a b • (E_a ⊗ F_b)` of a series on `V ⊗ W`. -/
def seriesOperator : Module.End S (V.space ⊗[S] W.space) :=
  ∑ᶠ a, (θ a).sum fun b r => r • TensorProduct.map (V.monomialE a) (W.monomialF b)

/-- The series operator is a finite sum over any set of words outside which the monomials vanish. -/
lemma seriesOperator_eq_sum {s : Finset (List I)} (hs : ∀ a ∉ s, V.monomialE a = 0) :
    V.seriesOperator W θ = ∑ a ∈ s, (θ a).sum fun b r =>
      r • TensorProduct.map (V.monomialE a) (W.monomialF b) :=
  finsum_eq_sum_of_support_subset _ fun a ha => by
    by_contra h
    exact ha (by simp [hs a h])

/-- The series operator on a pure tensor. -/
lemma seriesOperator_tmul {s : Finset (List I)} (hs : ∀ a ∉ s, V.monomialE a = 0)
    (v : V.space) (w : W.space) :
    V.seriesOperator W θ (v ⊗ₜ w) = ∑ a ∈ s, (θ a).sum fun b r =>
      r • (V.monomialE a v ⊗ₜ[S] W.monomialF b w) := by
  rw [V.seriesOperator_eq_sum W θ hs, LinearMap.sum_apply]
  simp [Finsupp.sum, LinearMap.sum_apply]

/-! ### The field of fractions -/

section BaseChange

variable (K : Type u) [CommRing K] [Algebra S K]

/-- The map `V ⊗ W → (K ⊗ V) ⊗ (K ⊗ W)`. -/
def tensorInclusion : V.space ⊗[S] W.space →ₗ[S] (K ⊗[S] V.space) ⊗[K] (K ⊗[S] W.space) :=
  (AlgebraTensorModule.distribBaseChange S K V.space W.space).toLinearMap.restrictScalars S ∘ₗ
    TensorProduct.mk S K (V.space ⊗[S] W.space) 1

/-- The inclusion on a pure tensor. -/
@[simp] lemma tensorInclusion_tmul (v : V.space) (w : W.space) :
    V.tensorInclusion W K (v ⊗ₜ w) = (1 ⊗ₜ[S] v) ⊗ₜ[K] (1 ⊗ₜ[S] w) :=
  by simp [tensorInclusion]

/-- Into the fraction field the inclusion is injective. -/
lemma tensorInclusion_injective [IsDomain S] [IsFractionRing S K] :
    Function.Injective (V.tensorInclusion W K) := by
  refine (AlgebraTensorModule.distribBaseChange S K V.space W.space).injective.comp
    fun x y h => ?_
  let b := Module.Free.chooseBasis S (V.space ⊗[S] W.space)
  have h' := congrArg (Algebra.TensorProduct.basis K b).repr h
  simp only [TensorProduct.mk_apply, Algebra.TensorProduct.basis_repr_tmul, one_smul] at h'
  exact b.repr.injective
    (Finsupp.mapRange_injective _ (map_zero _) (IsFractionRing.injective S K) h')

/-- The inclusion commutes with tensor products of operators. -/
lemma tensorInclusion_map (f : Module.End S V.space) (g : Module.End S W.space) :
    (TensorProduct.map (f.baseChange K) (g.baseChange K)).restrictScalars S ∘ₗ
        V.tensorInclusion W K =
      V.tensorInclusion W K ∘ₗ TensorProduct.map f g :=
  TensorProduct.ext' fun v w => by simp

/-- Monomials in the `E i` commute with extension of scalars. -/
lemma monomialE_baseChange (a : List I) :
    (V.baseChange K).monomialE a = (V.monomialE a).baseChange K := by
  induction a with
  | nil => exact LinearMap.baseChange_id.symm
  | cons i a ih =>
    rw [monomialE_cons, monomialE_cons, ih, LinearMap.baseChange_mul]

/-- Monomials in the `F i` commute with extension of scalars. -/
lemma monomialF_baseChange (a : List I) :
    (V.baseChange K).monomialF a = (V.monomialF a).baseChange K := by
  induction a with
  | nil => exact LinearMap.baseChange_id.symm
  | cons i a ih =>
    rw [monomialF_cons, monomialF_cons, ih, LinearMap.baseChange_mul]

/-- `K i` commutes with extension of scalars. -/
lemma K_baseChange (i : I) : (V.baseChange K).K i = (V.K i).baseChange K :=
  (V.baseChange K).ext_weight fun μ x hx => by
    rw [(V.baseChange K).K_apply i hx]
    have h := V.mem_of_mem_baseChangeWeightSpace K (N := ⊥)
      ((V.K i).baseChange K - ((KValue R (baseParameter K q) i μ : Kˣ) : K) • LinearMap.id)
      (fun v hv => by
        rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.baseChange_tmul, V.K_apply i hv,
          TensorProduct.tmul_smul, ← algebraMap_smul K, LinearMap.smul_apply, LinearMap.id_apply,
          show ((KValue R (baseParameter K q) i μ : Kˣ) : K) = algebraMap S K (KValue R q i μ) by
            simp [KValue, ← map_pow, ← map_zpow]]
        exact sub_self _) hx
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at h
    exact h.symm

/-- `K i⁻¹` commutes with extension of scalars. -/
lemma Kinv_baseChange (i : I) : (V.baseChange K).Kinv i = (V.Kinv i).baseChange K := by
  have h := congrArg (fun f : Module.End K (V.baseChange K).space => f * (V.Kinv i).baseChange K)
    ((V.baseChange K).Kinv_mul_K i)
  rwa [one_mul, mul_assoc, K_baseChange, ← LinearMap.baseChange_mul, V.K_mul_Kinv i,
    LinearMap.baseChange_one, mul_one] at h

/-- The series operator commutes with extension to the field. -/
lemma tensorInclusion_seriesOperator (hinj : Function.Injective R.rootHom) :
    ((V.baseChange K).seriesOperator (W.baseChange K)
        fun a => (θ a).mapRange (algebraMap S K) (map_zero _)).restrictScalars S ∘ₗ
        V.tensorInclusion W K =
      V.tensorInclusion W K ∘ₗ V.seriesOperator W θ := by
  obtain ⟨s, hs⟩ := V.exists_monomialE_support hinj
  refine TensorProduct.ext' fun v w => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorInclusion_tmul,
    LinearMap.restrictScalars_apply, V.seriesOperator_tmul W θ hs, map_sum,
    (V.baseChange K).seriesOperator_tmul (W.baseChange K) _ (s := s) fun a ha => by
      rw [monomialE_baseChange, hs a ha, LinearMap.baseChange_zero]]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.sum_mapRange_index (fun b => by simp), map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  simp [monomialE_baseChange, monomialF_baseChange, map_smul, algebraMap_smul]

end BaseChange

variable {θ}

section Intertwine

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)

include hq in
/-- An injective ring map keeps the parameter away from the roots of unity. -/
lemma baseParameter_pow_ne_one {K : Type u} [CommRing K] [Algebra S K]
    (h : Function.Injective (algebraMap S K)) (n : ℕ) (hn : 0 < n) :
    baseParameter K q ^ n ≠ 1 := fun e => by
  refine hq n hn (Units.ext (h ?_))
  simpa using congrArg Units.val e

variable [IsDomain S] (hinj : Function.Injective R.rootHom) (hθ : D.IsCanonicalSeries q θ)

include hq hinj hθ

/-- A canonical series intertwines the coproduct of `E i` with its conjugate. -/
theorem seriesOperator_mul_E (i : I) :
    V.seriesOperator W θ *
        (TensorProduct.map (V.E i) (W.K i) + TensorProduct.map 1 (W.E i)) =
      (TensorProduct.map (V.E i) (W.Kinv i) + TensorProduct.map 1 (W.E i)) *
        V.seriesOperator W θ := by
  classical
  let K := FractionRing S
  have hqK := baseParameter_pow_ne_one (K := K) hq (IsFractionRing.injective S K)
  obtain ⟨s, hs⟩ := (V.baseChange K).exists_monomialE_support hinj
  have hΘ : (V.baseChange K).quasiOperator (W.baseChange K) =
      (V.baseChange K).seriesOperator (W.baseChange K)
        fun a => (θ a).mapRange (algebraMap S K) (map_zero _) := by
    rw [(hθ.map (algebraMap S K)).quasiOperator_eq hqK _ _ hs, seriesOperator_eq_sum _ _ _ hs]
  have e := (V.baseChange K).quasiOperator_mul_E (W.baseChange K) hqK hinj i
  rw [hΘ] at e
  refine LinearMap.ext fun z => V.tensorInclusion_injective W K ?_
  have hL : ∀ z, V.tensorInclusion W K (V.seriesOperator W θ z) = _ := fun z =>
    (LinearMap.congr_fun (V.tensorInclusion_seriesOperator W θ K hinj) z).symm
  have hM : ∀ (f : Module.End S V.space) (g : Module.End S W.space) (z),
      V.tensorInclusion W K (TensorProduct.map f g z) =
        TensorProduct.map (f.baseChange K) (g.baseChange K) (V.tensorInclusion W K z) :=
    fun f g z => (LinearMap.congr_fun (V.tensorInclusion_map W K f g) z).symm
  simp only [Module.End.mul_apply, LinearMap.add_apply, hL, hM, map_add,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearMap.baseChange_one]
  simpa [K_baseChange, Kinv_baseChange] using LinearMap.congr_fun e (V.tensorInclusion W K z)

/-- A canonical series intertwines the coproduct of `F i` with its conjugate. -/
theorem seriesOperator_mul_F (i : I) :
    V.seriesOperator W θ *
        (TensorProduct.map (V.Kinv i) (W.F i) + TensorProduct.map (V.F i) 1) =
      (TensorProduct.map (V.K i) (W.F i) + TensorProduct.map (V.F i) 1) *
        V.seriesOperator W θ := by
  classical
  let K := FractionRing S
  have hqK := baseParameter_pow_ne_one (K := K) hq (IsFractionRing.injective S K)
  obtain ⟨s, hs⟩ := (V.baseChange K).exists_monomialE_support hinj
  have hΘ : (V.baseChange K).quasiOperator (W.baseChange K) =
      (V.baseChange K).seriesOperator (W.baseChange K)
        fun a => (θ a).mapRange (algebraMap S K) (map_zero _) := by
    rw [(hθ.map (algebraMap S K)).quasiOperator_eq hqK _ _ hs, seriesOperator_eq_sum _ _ _ hs]
  have e := (V.baseChange K).quasiOperator_mul_F (W.baseChange K) hqK hinj i
  rw [hΘ] at e
  refine LinearMap.ext fun z => V.tensorInclusion_injective W K ?_
  have hL : ∀ z, V.tensorInclusion W K (V.seriesOperator W θ z) = _ := fun z =>
    (LinearMap.congr_fun (V.tensorInclusion_seriesOperator W θ K hinj) z).symm
  have hM : ∀ (f : Module.End S V.space) (g : Module.End S W.space) (z),
      V.tensorInclusion W K (TensorProduct.map f g z) =
        TensorProduct.map (f.baseChange K) (g.baseChange K) (V.tensorInclusion W K z) :=
    fun f g z => (LinearMap.congr_fun (V.tensorInclusion_map W K f g) z).symm
  simp only [Module.End.mul_apply, LinearMap.add_apply, hL, hM, map_add,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    LinearMap.baseChange_one]
  simpa [K_baseChange, Kinv_baseChange] using LinearMap.congr_fun e (V.tensorInclusion W K z)

end Intertwine

/-! ### The Cartan part -/

variable (κ : X → X → Sˣ)

/-- The operator which is `κ μ ν` on the tensors of weights `μ` and `ν`. -/
def cartanOperator : Module.End S (V.space ⊗[S] W.space) :=
  TensorProduct.lift (V.weightLift fun μ =>
    (LinearMap.lcomp S _ (W.weightScalar fun ν => (κ μ ν : S))).comp
      ((TensorProduct.mk S V.space W.space).comp (V.weightSpace μ).subtype))

/-- The Cartan operator on weight vectors. -/
lemma cartanOperator_tmul {μ ν : X} {v : V.space} {w : W.space} (hv : v ∈ V.weightSpace μ)
    (hw : w ∈ W.weightSpace ν) :
    V.cartanOperator W κ (v ⊗ₜ w) = (κ μ ν : S) • (v ⊗ₜ[S] w) := by
  simp [cartanOperator, V.weightLift_apply _ hv, W.weightScalar_apply _ hw]

/-- The Cartan operator keeps weights. -/
lemma cartanOperator_mem {l : X} {x : V.space ⊗[S] W.space}
    (hx : x ∈ V.tensorWeightSpace W l) : V.cartanOperator W κ x ∈ V.tensorWeightSpace W l :=
  V.tensorWeightSpace_le W (N := (V.tensorWeightSpace W l).comap (V.cartanOperator W κ))
    (fun μ ν h v hv w hw => by
      rw [Submodule.mem_comap, V.cartanOperator_tmul W κ hv hw, ← h]
      exact Submodule.smul_mem _ _ (V.tmul_mem_tensorWeightSpace W hv hw)) hx

/-- A series that pairs permuted words keeps weights. -/
lemma seriesOperator_mem (hinj : Function.Injective R.rootHom)
    (hperm : ∀ a, ∀ b ∈ (θ a).support, a.Perm b) {l : X} {x : V.space ⊗[S] W.space}
    (hx : x ∈ V.tensorWeightSpace W l) : V.seriesOperator W θ x ∈ V.tensorWeightSpace W l := by
  obtain ⟨s, hs⟩ := V.exists_monomialE_support hinj
  refine V.tensorWeightSpace_le W (N := (V.tensorWeightSpace W l).comap (V.seriesOperator W θ))
    (fun μ ν h v hv w hw => ?_) hx
  rw [Submodule.mem_comap, V.seriesOperator_tmul W θ hs]
  refine sum_mem fun a _ => sum_mem fun b hb => Submodule.smul_mem _ _ ?_
  have e := V.tmul_mem_tensorWeightSpace W (V.monomialE_mem a hv) (W.monomialF_mem b hw)
  rwa [((hperm a b hb).map R.root).sum_eq, add_add_sub_cancel, h] at e

variable {κ} (hκ : ∀ μ μ' ν, κ (μ + μ') ν = κ μ ν * κ μ' ν) (hsymm : ∀ μ ν, κ μ ν = κ ν μ)
  (hroot : ∀ i μ, κ (R.root i) μ = KValue R q i μ)

include hκ hroot in
/-- Adding a root in the first argument of the bicharacter. -/
lemma bichar_root_left (i : I) (μ ν : X) :
    κ (μ + R.root i) ν = κ μ ν * KValue R q i ν := by
  rw [hκ, hroot]

include hκ hsymm hroot in
/-- Adding a root in the second argument of the bicharacter. -/
lemma bichar_root_right (i : I) (μ ν : X) :
    κ μ (ν + R.root i) = κ μ ν * KValue R q i μ := by
  rw [hsymm, hκ, hroot, hsymm]

include hκ hsymm hroot

/-- The Cartan part carries the conjugated coproduct of `E i` to the opposite one. -/
lemma cartanOperator_mul_E (i : I) :
    V.cartanOperator W κ *
        (TensorProduct.map (V.E i) (W.Kinv i) + TensorProduct.map 1 (W.E i)) =
      (TensorProduct.map (V.K i) (W.E i) + TensorProduct.map (V.E i) 1) *
        V.cartanOperator W κ :=
  V.ext_tensor W fun μ ν v hv w hw => by
    simp only [Module.End.mul_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
      Module.End.one_apply, W.Kinv_apply i hw, V.cartanOperator_tmul W κ hv hw, map_smul,
      TensorProduct.tmul_smul, V.K_apply i hv, ← TensorProduct.smul_tmul', smul_smul,
      V.cartanOperator_tmul W κ (V.E_mem i μ v hv) hw,
      V.cartanOperator_tmul W κ hv (W.E_mem i ν w hw), bichar_root_left hκ hroot,
      bichar_root_right hκ hsymm hroot, Units.val_mul]
    rw [mul_comm ((KValue R q i ν)⁻¹ : Sˣ).val, mul_assoc, Units.mul_inv, mul_one]
    module

/-- The Cartan part carries the conjugated coproduct of `F i` to the opposite one. -/
lemma cartanOperator_mul_F (i : I) :
    V.cartanOperator W κ *
        (TensorProduct.map (V.K i) (W.F i) + TensorProduct.map (V.F i) 1) =
      (TensorProduct.map 1 (W.F i) + TensorProduct.map (V.F i) (W.Kinv i)) *
        V.cartanOperator W κ :=
  V.ext_tensor W fun μ ν v hv w hw => by
    have hr : κ μ ν = κ μ (ν - R.root i) * KValue R q i μ := by
      rw [← bichar_root_right hκ hsymm hroot, sub_add_cancel]
    have hl : κ μ ν = κ (μ - R.root i) ν * KValue R q i ν := by
      rw [← bichar_root_left hκ hroot, sub_add_cancel]
    simp only [Module.End.mul_apply, LinearMap.add_apply, TensorProduct.map_tmul, map_add,
      Module.End.one_apply, V.K_apply i hv, V.cartanOperator_tmul W κ hv hw, map_smul,
      W.Kinv_apply i hw, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
      V.cartanOperator_tmul W κ hv (W.F_mem i ν w hw),
      V.cartanOperator_tmul W κ (V.F_mem i μ v hv) hw]
    rw [hr, Units.val_mul]
    have hl' : (((KValue R q i ν)⁻¹ : Sˣ) : S) * (κ μ ν : S) = κ (μ - R.root i) ν := by
      rw [hl, ← Units.val_mul, mul_comm (κ _ ν), ← mul_assoc, inv_mul_cancel, one_mul]
    rw [← hl', hr, Units.val_mul]
    module

/-- The flip after the Cartan part and an operator `Θ` which preserves weights and intertwines
the coproduct with its conjugate. -/
def cartanFlipHom (Θ : Module.End S (V.space ⊗[S] W.space))
    (hmem : ∀ l, ∀ x ∈ V.tensorWeightSpace W l, Θ x ∈ V.tensorWeightSpace W l)
    (hE : ∀ i, Θ * (TensorProduct.map (V.E i) (W.K i) + TensorProduct.map 1 (W.E i)) =
      (TensorProduct.map (V.E i) (W.Kinv i) + TensorProduct.map 1 (W.E i)) * Θ)
    (hF : ∀ i, Θ * (TensorProduct.map (V.Kinv i) (W.F i) + TensorProduct.map (V.F i) 1) =
      (TensorProduct.map (V.K i) (W.F i) + TensorProduct.map (V.F i) 1) * Θ) :
    tensor V W ⟶ tensor W V where
  toLinearMap := (TensorProduct.comm S V.space W.space).toLinearMap ∘ₗ
    (V.cartanOperator W κ * Θ)
  map_mem l x hx := by
    have h := V.cartanOperator_mem W κ (hmem l x hx)
    refine V.tensorWeightSpace_le W
      (N := (W.tensorWeightSpace V l).comap (TensorProduct.comm S V.space W.space).toLinearMap)
      (fun μ ν e v hv w hw => ?_) h
    have := W.tmul_mem_tensorWeightSpace V hw hv
    rwa [add_comm, e] at this
  comm_E i x := by
    change (TensorProduct.comm S V.space W.space) (V.cartanOperator W κ (Θ
      (V.tensorE W i x))) = W.tensorE V i ((TensorProduct.comm S V.space W.space)
        (V.cartanOperator W κ (Θ x)))
    have h₁ : V.tensorE W i =
        TensorProduct.map (V.E i) (W.K i) + TensorProduct.map 1 (W.E i) :=
      TensorProduct.ext' fun v w => by simp [tensorE_tmul]
    have h₂ : ∀ z, (TensorProduct.comm S V.space W.space)
        ((TensorProduct.map (V.K i) (W.E i) + TensorProduct.map (V.E i) 1 :
          Module.End S (V.space ⊗[S] W.space)) z) =
          W.tensorE V i ((TensorProduct.comm S V.space W.space) z) :=
      LinearMap.congr_fun (f := (TensorProduct.comm S V.space W.space).toLinearMap ∘ₗ
        (TensorProduct.map (V.K i) (W.E i) + TensorProduct.map (V.E i) 1))
        (g := W.tensorE V i ∘ₗ (TensorProduct.comm S V.space W.space).toLinearMap)
        (TensorProduct.ext' fun v w => by simp [tensorE_tmul, add_comm])
    have e₁ := LinearMap.congr_fun (hE i) x
    have e₂ := LinearMap.congr_fun (V.cartanOperator_mul_E W hκ hsymm hroot i)
      (Θ x)
    simp only [Module.End.mul_apply] at e₁ e₂
    rw [h₁, e₁, e₂, h₂]
  comm_F i x := by
    change (TensorProduct.comm S V.space W.space) (V.cartanOperator W κ (Θ
      (V.tensorF W i x))) = W.tensorF V i ((TensorProduct.comm S V.space W.space)
        (V.cartanOperator W κ (Θ x)))
    have h₁ : V.tensorF W i =
        TensorProduct.map (V.Kinv i) (W.F i) + TensorProduct.map (V.F i) 1 :=
      TensorProduct.ext' fun v w => by simp [tensorF_tmul, add_comm]
    have h₂ : ∀ z, (TensorProduct.comm S V.space W.space)
        ((TensorProduct.map 1 (W.F i) + TensorProduct.map (V.F i) (W.Kinv i) :
          Module.End S (V.space ⊗[S] W.space)) z) =
          W.tensorF V i ((TensorProduct.comm S V.space W.space) z) :=
      LinearMap.congr_fun (f := (TensorProduct.comm S V.space W.space).toLinearMap ∘ₗ
        (TensorProduct.map 1 (W.F i) + TensorProduct.map (V.F i) (W.Kinv i)))
        (g := W.tensorF V i ∘ₗ (TensorProduct.comm S V.space W.space).toLinearMap)
        (TensorProduct.ext' fun v w => by simp [tensorF_tmul])
    have e₁ := LinearMap.congr_fun (hF i) x
    have e₂ := LinearMap.congr_fun (V.cartanOperator_mul_F W hκ hsymm hroot i)
      (Θ x)
    simp only [Module.End.mul_apply] at e₁ e₂
    rw [h₁, e₁, e₂, h₂]

variable [IsDomain S] (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
  (hinj : Function.Injective R.rootHom) (hθ : D.IsCanonicalSeries q θ)

include hq hinj hθ

/-- The flip after the Cartan part and the series. -/
def braidingHom : tensor V W ⟶ tensor W V :=
  V.cartanFlipHom W hκ hsymm hroot (V.seriesOperator W θ)
    (fun _ _ hx => V.seriesOperator_mem W hinj hθ.perm hx)
    (V.seriesOperator_mul_E W hq hinj hθ) (V.seriesOperator_mul_F W hq hinj hθ)

/-- The braiding is series, Cartan operator and exchange. -/
lemma braidingHom_apply (x : V.space ⊗[S] W.space) :
    (V.braidingHom W hκ hsymm hroot hq hinj hθ).toLinearMap x =
      TensorProduct.comm S V.space W.space (V.cartanOperator W κ (V.seriesOperator W θ x)) := rfl

/-- The braiding is given by the series. -/
theorem isSeriesMap_braidingHom :
    IsSeriesMap κ θ (V.braidingHom W hκ hsymm hroot hq hinj hθ) := by
  intro μ ν v hv w hw
  obtain ⟨s, hs⟩ := V.exists_monomialE_support hinj
  refine ⟨s, fun a ha => by simp [hs a ha], ?_⟩
  rw [braidingHom_apply, V.seriesOperator_tmul W θ hs, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [map_smul, map_smul, V.cartanOperator_tmul W κ (V.monomialE_mem a hv) (W.monomialF_mem b hw),
    map_smul, TensorProduct.comm_tmul, smul_smul, ((hθ.perm a b hb).map R.root).sum_eq]

/-- The braiding is bijective. -/
theorem bijective_braidingHom :
    Function.Bijective (V.braidingHom W hκ hsymm hroot hq hinj hθ).toLinearMap := by
  classical
  refine (TensorProduct.comm S V.space W.space).bijective.comp ?_
  rw [← Module.End.isUnit_iff]
  refine IsUnit.mul ?_ ?_
  · refine IsUnit.of_mul_eq_one (b := V.cartanOperator W fun μ ν => (κ μ ν)⁻¹)
      (V.ext_tensor W fun μ ν v hv w hw => ?_)
    simp [V.cartanOperator_tmul W _ hv hw, smul_smul]
  obtain ⟨s, hs⟩ := V.exists_monomialE_support hinj
  set t := insert ([] : List I) s with ht
  have hsplit : V.seriesOperator W θ = 1 + ∑ a ∈ t.erase [], (θ a).sum fun b r =>
      r • TensorProduct.map (V.monomialE a) (W.monomialF b) := by
    rw [V.seriesOperator_eq_sum W θ (s := t) fun a ha =>
      hs a fun h => ha (Finset.mem_insert_of_mem h),
      ← Finset.add_sum_erase t _ (Finset.mem_insert_self _ _), hθ.nil, Finsupp.sum_single_index
        (by simp), one_smul]
    rw [show V.monomialE [] = LinearMap.id from rfl, show W.monomialF [] = LinearMap.id from rfl,
      TensorProduct.map_id]
    rfl
  rw [hsplit]
  set N : Module.End S (V.space ⊗[S] W.space) := ∑ a ∈ t.erase [], (θ a).sum fun b r =>
      r • TensorProduct.map (V.monomialE a) (W.monomialF b) with hN
  refine IsNilpotent.isUnit_one_add ⟨t.sup List.length + 1, ?_⟩
  -- the powers of the part without constant term only involve long words
  let P : ℕ → Submodule S (Module.End S (V.space ⊗[S] W.space)) := fun m =>
    Submodule.span S {f | ∃ (a : List I) (g : Module.End S W.space),
      m ≤ a.length ∧ TensorProduct.map (V.monomialE a) g = f}
  have hP : ∀ m, N ^ m ∈ P m := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero]
      exact Submodule.subset_span ⟨[], 1, le_rfl, TensorProduct.map_id⟩
    | succ m ih =>
      rw [pow_succ]
      suffices ∀ f ∈ P m, f * N ∈ P (m + 1) from this _ ih
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨a, g, ha, rfl⟩ := hf
        rw [hN, Finset.mul_sum]
        refine sum_mem fun c hc => ?_
        rw [Finsupp.mul_sum]
        refine sum_mem fun b _ => ?_
        dsimp only
        rw [mul_smul_comm, ← TensorProduct.map_mul, ← monomialE_append]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a ++ c, _, ?_, rfl⟩)
        have := List.length_pos_iff.2 (Finset.ne_of_mem_erase hc)
        simp only [List.length_append]
        omega
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx
  refine (Submodule.mem_bot S).1 ((?_ : P (t.sup List.length + 1) ≤ ⊥) (hP _))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨a, g, ha, rfl⟩
  have : a ∉ s := fun h => by
    have := Finset.le_sup (f := List.length) (show a ∈ t from Finset.mem_insert_of_mem h)
    omega
  simp [hs a this]

/-- On a vector killed by every `E i` the braiding is the flip times `κ`. -/
theorem braidingHom_apply_singular {μ ν : X} {v : V.space} (hv : v ∈ V.weightSpace μ)
    (hE : ∀ i, V.E i v = 0) {w : W.space} (hw : w ∈ W.weightSpace ν) :
    (V.braidingHom W hκ hsymm hroot hq hinj hθ).toLinearMap (v ⊗ₜ w) =
      (κ μ ν : S) • (w ⊗ₜ[S] v) := by
  classical
  obtain ⟨s, hs⟩ := V.exists_monomialE_support hinj
  rw [braidingHom_apply, V.seriesOperator_tmul W θ (s := insert [] s) fun a ha =>
      hs a fun h => ha (Finset.mem_insert_of_mem h),
    Finset.sum_eq_single [] (fun a _ ha => ?_) (fun h => absurd (Finset.mem_insert_self _ _) h),
    hθ.nil, Finsupp.sum_single_index (by simp), one_smul]
  · rw [show V.monomialE [] v = v from rfl, show W.monomialF [] w = w from rfl,
      V.cartanOperator_tmul W κ hv hw, map_smul, TensorProduct.comm_tmul]
  · obtain ⟨l, i, rfl⟩ := (List.eq_nil_or_concat a).resolve_left ha
    simp [List.concat_eq_append, monomialE, hE i]

/-- On a vector killed by every `F i` in the second factor the braiding is the flip times `κ`. -/
theorem braidingHom_apply_cosingular {μ ν : X} {v : V.space} (hv : v ∈ V.weightSpace μ)
    {w : W.space} (hw : w ∈ W.weightSpace ν) (hF : ∀ i, W.F i w = 0) :
    (V.braidingHom W hκ hsymm hroot hq hinj hθ).toLinearMap (v ⊗ₜ w) =
      (κ μ ν : S) • (w ⊗ₜ[S] v) := by
  classical
  obtain ⟨s, hs⟩ := V.exists_monomialE_support hinj
  rw [braidingHom_apply, V.seriesOperator_tmul W θ (s := insert [] s) fun a ha =>
      hs a fun h => ha (Finset.mem_insert_of_mem h),
    Finset.sum_eq_single [] (fun a _ ha => ?_) (fun h => absurd (Finset.mem_insert_self _ _) h),
    hθ.nil, Finsupp.sum_single_index (by simp), one_smul]
  · rw [show V.monomialE [] v = v from rfl, show W.monomialF [] w = w from rfl,
      V.cartanOperator_tmul W κ hv hw, map_smul, TensorProduct.comm_tmul]
  · refine Finset.sum_eq_zero fun b hb => ?_
    obtain ⟨l, i, rfl⟩ := (List.eq_nil_or_concat b).resolve_left fun e => by
      subst e
      exact ha (List.perm_nil.1 (hθ.perm a [] hb))
    simp [monomialF, hF i]

end Canon.WeightRepresentation

end
