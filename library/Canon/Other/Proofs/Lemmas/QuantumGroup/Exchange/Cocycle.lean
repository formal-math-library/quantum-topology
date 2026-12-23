import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Fusion

/-!
# The cocycle of the fusion maps

Fusion maps are unique, natural in both factors, and satisfy the cocycle identity: composing the
leading coefficients of three steps does not depend on the bracketing.

## Main results

* `Canon.WeightRepresentation.IsFusion.eq`, `map_rTensor`, `map_lTensor`, `cocycle`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

/-- Weights of two factors add to a weight of the tensor product. -/
theorem tensor_weightSpace_ne_bot {U U' : WeightRepresentation D.weightLattice q} {μ ν : I → ℤ}
    (hμ : U.weightSpace μ ≠ ⊥) (hν : U'.weightSpace ν ≠ ⊥) :
    (U.tensor U').weightSpace (μ + ν) ≠ ⊥ := by
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hμ
  obtain ⟨b, hb, hb0⟩ := (Submodule.ne_bot_iff _).1 hν
  exact (Submodule.ne_bot_iff _).2
    ⟨a ⊗ₜ b, U.tmul_mem_tensorWeightSpace U' ha hb, fun e => by
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero k ha0
      obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero k hb0
      have := congrArg ((TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map f g) e
      simp [hf, hg] at this⟩

namespace IsFusion

variable {L U U' U'' W : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space}
  {φ : L.space →ₗ[k] k} (hD : D.IsFiniteType) (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
  (h : IsHighest L l v φ) (hl : IsFusible U U' l)
  {J : U.space ⊗[k] U'.space →ₗ[k] U.space ⊗[k] U'.space} (hJ : IsFusion L U U' l φ J)

include hD hq h hl hJ

/-- A fusion map is unique. -/
theorem eq {J₂ : U.space ⊗[k] U'.space →ₗ[k] U.space ⊗[k] U'.space}
    (hJ₂ : IsFusion L U U' l φ J₂) : J = J₂ :=
  U.ext_tensor U' fun μ ν a ha b hb => by
    by_cases hμ : U.weightSpace μ = ⊥
    · rw [hμ, Submodule.mem_bot] at ha
      simp [ha]
    obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
    obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 a ha
    obtain ⟨s, hs, rfl⟩ := h'.exists_singular hD (hl.isBig_snd μ hμ) hb
    rw [hJ μ ν L' v' φ' hμ h' f s hs, hJ₂ μ ν L' v' φ' hμ h' f s hs]

/-- Fusion is natural in the first factor. -/
theorem map_rTensor (g : U ⟶ W) (hlW : IsFusible W U' l)
    {JW : W.space ⊗[k] U'.space →ₗ[k] W.space ⊗[k] U'.space} (hJW : IsFusion L W U' l φ JW)
    (x : U.space ⊗[k] U'.space) :
    JW (g.toLinearMap.rTensor U'.space x) = g.toLinearMap.rTensor U'.space (J x) := by
  refine LinearMap.congr_fun (f := JW ∘ₗ g.toLinearMap.rTensor U'.space)
    (g := g.toLinearMap.rTensor U'.space ∘ₗ J) (U.ext_tensor U' fun μ ν a ha b hb => ?_) x
  by_cases hμ : U.weightSpace μ = ⊥
  · rw [hμ, Submodule.mem_bot] at ha
    simp [ha]
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
  obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 a ha
  obtain ⟨s, hs, rfl⟩ := h'.exists_singular hD (hl.isBig_snd μ hμ) hb
  let f' : L' ⟶ L.tensor W := f ≫ tensorHom (𝟙 L) g
  have hf' : slice W φ ∘ₗ f'.toLinearMap = g.toLinearMap ∘ₗ (slice U φ ∘ₗ f.toLinearMap) :=
    LinearMap.ext fun y => slice_lTensor φ g.toLinearMap _
  have hlead : g.toLinearMap (slice U φ (f.toLinearMap v')) = slice W φ (f'.toLinearMap v') :=
    (slice_lTensor φ g.toLinearMap _).symm
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, hJ μ ν L' v' φ' hμ h' f s hs]
  by_cases hμW : W.weightSpace μ = ⊥
  · have h0 : slice W φ (f'.toLinearMap v') = 0 := by
      have : slice W φ (f'.toLinearMap v') ∈ W.weightSpace μ :=
        h.lead_mem (f'.map_mem _ _ h'.mem)
      rwa [hμW, Submodule.mem_bot] at this
    have : f' = 0 := (h.bijective_lead hD hlW.isBig_fst h').1 (by
      change slice W φ (f'.toLinearMap v') = slice W φ ((0 : L' ⟶ L.tensor W).toLinearMap v')
      simp [h0])
    rw [hlead, h0, TensorProduct.zero_tmul, map_zero, ← LinearMap.rTensor_comp_apply, ← hf', this]
    simp
  rw [hlead, hJW μ ν L' v' φ' hμW h' f' s hs, hf', LinearMap.rTensor_comp_apply]

/-- Fusion is natural in the second factor. -/
theorem map_lTensor (g : U' ⟶ W) {JW : U.space ⊗[k] W.space →ₗ[k] U.space ⊗[k] W.space}
    (hJW : IsFusion L U W l φ JW) (x : U.space ⊗[k] U'.space) :
    JW (g.toLinearMap.lTensor U.space x) = g.toLinearMap.lTensor U.space (J x) := by
  refine LinearMap.congr_fun (f := JW ∘ₗ g.toLinearMap.lTensor U.space)
    (g := g.toLinearMap.lTensor U.space ∘ₗ J) (U.ext_tensor U' fun μ ν a ha b hb => ?_) x
  by_cases hμ : U.weightSpace μ = ⊥
  · rw [hμ, Submodule.mem_bot] at ha
    simp [ha]
  obtain ⟨L', v', φ', h'⟩ := exists_isHighest (q := q) hD hq (hl.isDominant μ hμ)
  obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 a ha
  obtain ⟨s, hs, rfl⟩ := h'.exists_singular hD (hl.isBig_snd μ hμ) hb
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, hJ μ ν L' v' φ' hμ h' f s hs]
  rw [← slice_lTensor φ' g.toLinearMap s]
  refine (hJW μ ν L' v' φ' hμ h' f _
    (map_singular (tensorHom (𝟙 L') g) hs)).trans ?_
  exact LinearMap.congr_fun ((LinearMap.rTensor_comp_lTensor ..).trans
    (LinearMap.lTensor_comp_rTensor ..).symm) s

/-- Fusing three leading coefficients does not depend on the bracketing. -/
theorem cocycle {μ : I → ℤ} {L' : WeightRepresentation D.weightLattice q} {v' : L'.space}
    {φ' : L'.space →ₗ[k] k} (hμ : U.weightSpace μ ≠ ⊥) (h' : IsHighest L' (l + μ) v' φ')
    (hl' : IsFusible U' U'' (l + μ))
    {J' : U'.space ⊗[k] U''.space →ₗ[k] U'.space ⊗[k] U''.space}
    (hJ' : IsFusion L' U' U'' (l + μ) φ' J')
    {Jl : (U.space ⊗[k] U'.space) ⊗[k] U''.space →ₗ[k] (U.space ⊗[k] U'.space) ⊗[k] U''.space}
    (hJl : IsFusion L (U.tensor U') U'' l φ Jl)
    {Jr : U.space ⊗[k] (U'.space ⊗[k] U''.space) →ₗ[k] U.space ⊗[k] (U'.space ⊗[k] U''.space)}
    (hJr : IsFusion L U (U'.tensor U'') l φ Jr) {u : U.space} (hu : u ∈ U.weightSpace μ)
    (z : U'.space ⊗[k] U''.space) :
    TensorProduct.assoc k U.space U'.space U''.space (Jl
        ((J ∘ₗ TensorProduct.mk k U.space U'.space u).rTensor U''.space z)) = Jr (u ⊗ₜ J' z) := by
  obtain ⟨f, rfl⟩ := (h.bijective_lead hD hl.isBig_fst h').2 u hu
  refine LinearMap.congr_fun
    (f := (TensorProduct.assoc k U.space U'.space U''.space).toLinearMap ∘ₗ Jl ∘ₗ
      (J ∘ₗ TensorProduct.mk k U.space U'.space _).rTensor U''.space)
    (g := Jr ∘ₗ TensorProduct.mk k U.space _ _ ∘ₗ J')
    (U'.ext_tensor U'' fun ν ρ b hb c hc => ?_) z
  by_cases hν : U'.weightSpace ν = ⊥
  · rw [hν, Submodule.mem_bot] at hb
    simp [hb]
  obtain ⟨L'', v'', φ'', h''⟩ := exists_isHighest (q := q) hD hq (hl'.isDominant ν hν)
  obtain ⟨f', rfl⟩ := (h'.bijective_lead hD hl'.isBig_fst h'').2 b hb
  obtain ⟨s, hs, rfl⟩ := h''.exists_singular hD (hl'.isBig_snd ν hν) hc
  set g := slice U φ ∘ₗ f.toLinearMap
  let F : L'' ⟶ L.tensor (U.tensor U') :=
    f' ≫ tensorHom f (𝟙 U') ≫ (associator L U U').hom
  have hF : slice (U.tensor U') φ ∘ₗ F.toLinearMap = g.rTensor U'.space ∘ₗ f'.toLinearMap :=
    LinearMap.ext fun y => slice_composite f _
  have hJu : J (slice U φ (f.toLinearMap v') ⊗ₜ slice U' φ' (f'.toLinearMap v'')) =
      slice (U.tensor U') φ (F.toLinearMap v'') := by
    rw [hJ μ ν L' v' φ' hμ h' f _ (mem_singular.2 ⟨f'.map_mem _ _ h''.mem, fun i =>
      (f'.comm_E i v'').symm.trans (by rw [h''.E_eq_zero, map_zero])⟩)]
    exact (LinearMap.congr_fun hF v'').symm
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, TensorProduct.mk_apply,
    LinearEquiv.coe_coe]
  rw [hJu, hJ' ν ρ L'' v'' φ'' hν h'' f' s hs]
  have h3 : IsHighest L'' (l + (μ + ν)) v'' φ'' := by rwa [← add_assoc]
  refine (congrArg _ (hJl (μ + ν) ρ L'' v'' φ'' (tensor_weightSpace_ne_bot hμ hν) h3 F s
    (by rwa [← add_assoc]))).trans ?_
  have hcomp : slice (U'.tensor U'') φ'
      ((tensorHom f' (𝟙 U'') ≫ (associator L' U' U'').hom).toLinearMap s) =
        (slice U' φ' ∘ₗ f'.toLinearMap).rTensor U''.space s := slice_composite f' s
  rw [← hcomp]
  refine Eq.trans ?_ (hJr μ (ν + ρ) L' v' φ' hμ h' f _
    (by rw [← add_assoc]; exact map_singular _ hs)).symm
  rw [hF, LinearMap.rTensor_comp_apply]
  change _ = g.rTensor _ (TensorProduct.assoc k L'.space U'.space U''.space
    (f'.toLinearMap.rTensor U''.space s))
  generalize f'.toLinearMap.rTensor U''.space s = y
  exact LinearMap.congr_fun
    (f := (TensorProduct.assoc k U.space U'.space U''.space).toLinearMap ∘ₗ
      (g.rTensor U'.space).rTensor U''.space)
    (g := g.rTensor _ ∘ₗ (TensorProduct.assoc k L'.space U'.space U''.space).toLinearMap)
    (TensorProduct.ext_threefold fun a b c => rfl) _

end IsFusion

end WeightRepresentation

end Canon
