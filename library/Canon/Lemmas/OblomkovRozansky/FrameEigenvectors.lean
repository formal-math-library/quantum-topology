/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FrameOperators

/-!
# Eigenvectors of the torus of the right copy

Over the product of a space and `GL n` with the right copy moving no point of the space, the
eigenvectors of the torus of that copy in a free module of rank one are tensors whose factors on
`GL n` are eigenfunctions of the right torus.  So in a given weight of the forms they have the
weights of the matrix units prescribed by one weight `ν`, and lie in the high levels of its degree.

## Main definitions

* `OblomkovRozansky.copyFormsTorus`: a torus element of one copy among the symmetries of forms.
* `OblomkovRozansky.levelImage`: the free module on coefficients in a subspace of functions on
  `GL n`.

## Main results

* `OblomkovRozansky.exists_weight_and_level`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace TensorProduct
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

variable {n ℓ : ℕ}

set_option synthInstance.maxHeartbeats 100000

/-- A torus element of the copy `b`, with trivial parity and counter. -/
def copyFormsTorus (b : Fin ℓ) (c : Fin n → ℂˣ) : FormsTorus n ℓ :=
  (((Function.update 1 b c, 1), 1), 1)

/-- The weights of the roots of the copy `b` in a monomial, as exponents. -/
def copyShift (b : Fin ℓ) (T : Finset (Root n ℓ)) : Fin n → ℤ :=
  ∑ a ∈ T, if a.copy = b then Pi.single a.row 1 - Pi.single a.col 1 else 0

theorem sum_copyShift (b : Fin ℓ) (T : Finset (Root n ℓ)) : ∑ i, copyShift b T i = 0 := by
  simp only [copyShift, Finset.sum_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a _ => by split_ifs <;> simp [Pi.single_apply]

theorem formWeight_intCast (b : Fin ℓ) (ν : Fin n → ℤ) (T : Finset (Root n ℓ)) (i : Fin n) :
    formWeight b (fun j => (ν j : ℂ)) T i = ((ν + copyShift b T) i : ℂ) := by
  simp only [formWeight, copyShift, Pi.add_apply, Finset.sum_apply, Int.cast_add, Int.cast_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  simp only [rootShift]
  split_ifs <;> simp [Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)]

theorem zpow_prod_add (c : Fin n → ℂˣ) (v w : Fin n → ℤ) :
    ∏ i, c i ^ (v + w) i = (∏ i, c i ^ v i) * ∏ i, c i ^ w i := by
  simp [zpow_add, Finset.prod_mul_distrib]

/-- The weight of a monomial on a torus element of the copy `b`. -/
theorem formWeight_copyFormsTorus_mul (b : Fin ℓ) (c : Fin n → ℂˣ) (ν : Fin n → ℤ)
    (T : Finset (Root n ℓ)) :
    MatrixFactorization.formWeight T (copyFormsTorus b c) * ∏ i, c i ^ (ν + copyShift b T) i =
      ∏ i, c i ^ ν i := by
  induction T using Finset.induction generalizing ν with
  | empty => simp [MatrixFactorization.formWeight, copyShift]
  | insert a T ha ih =>
    rw [formWeight_insert ha, copyShift, Finset.sum_insert ha, ← add_assoc, mul_assoc]
    rw [show ∑ a ∈ T, (if a.copy = b then Pi.single a.row 1 - Pi.single a.col 1 else 0 :
      Fin n → ℤ) = copyShift b T from rfl, ih, zpow_prod_add, mul_left_comm]
    refine mul_eq_left.2 ?_
    have hs : ∀ r, ∏ i, c i ^ (Pi.single r (1 : ℤ) : Fin n → ℤ) i = c r := fun r => by
      rw [Finset.prod_eq_single r (fun i _ hi => by simp [hi]) (by simp)]
      simp
    by_cases h : a.copy = b
    · simp only [if_pos h, Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, hs]
      simp [generatorWeight, rootScale, copyFormsTorus, h]
    · simp [generatorWeight, rootScale, copyFormsTorus, h]

/-- A tensor is a sum over a basis of the left factor whose coefficients are eigenvectors of every
operator of the right factor of which it is one. -/
theorem exists_eigen_repr {A U : Type*} [AddCommMonoid A] [Module ℂ A] [Module.Free ℂ A]
    [AddCommMonoid U]
    [Module ℂ U] (y : A ⊗[ℂ] U) :
    ∃ (s : Finset (Module.Free.ChooseBasisIndex ℂ A)) (u : _ → U),
      y = ∑ i ∈ s, Module.Free.chooseBasis ℂ A i ⊗ₜ u i ∧
      ∀ (L : Module.End ℂ U) (r : ℂ), LinearMap.lTensor A L y = r • y →
        ∀ i, L (u i) = r • u i := by
  classical
  let B := Module.Free.chooseBasis ℂ A
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := U) B
  refine ⟨(e y).support, fun i => e y i, ?_, fun L r h i => ?_⟩
  · conv_lhs => rw [← e.symm_apply_apply y]
    exact TensorProduct.equivFinsuppOfBasisLeft_symm_apply B (e y)
  · have key : ∀ z : A ⊗[ℂ] U, e (LinearMap.lTensor A L z) i = L (e z i) := fun z => by
      induction z with
      | zero => simp
      | tmul f w => simp [e]
      | add z z' hz hz' => simp only [map_add, Finsupp.add_apply, hz, hz']
    rw [← key, h, map_smul, Finsupp.smul_apply]

variable {S : BorelSpace Unit unitFunctions n ℓ} {a b : Fin ℓ} (C : RootCoefficients n ℓ)

/-- The free module on coefficients in a subspace of the functions on `GL n`. -/
def levelImage (S : BorelSpace Unit unitFunctions n ℓ) (a b : Fin ℓ)
    (U : Submodule ℂ (translationSpace n a b).ring) :
    Submodule ℂ ((S.prod (translationSpace n a b)).ring ⊗[ℂ] C.carrier) :=
  ((frameEquiv S (translationSpace n a b) C.carrier).toLinearMap ∘ₗ
    LinearMap.lTensor S.ring (LinearMap.rTensor C.carrier U.subtype)).range

variable {C}

theorem frameEquiv_tmul_mem_levelImage {U : Submodule ℂ (translationSpace n a b).ring} (f : S.ring)
    {g : (translationSpace n a b).ring} (hg : g ∈ U) (v : C.carrier) :
    frameEquiv S (translationSpace n a b) C.carrier (f ⊗ₜ (g ⊗ₜ v)) ∈ levelImage C S a b U :=
  ⟨f ⊗ₜ (⟨g, hg⟩ ⊗ₜ v), by simp⟩

/-- A torus element of a copy that moves no point of a space fixes its functions. -/
theorem ringRep_copyFormsTorus
    (hb : ∀ h : EquivGroup Unit n ℓ, (∀ k, k ≠ b → h.2.1 k = 1) → h.2.2 = 1 →
      ∀ z : S.Point, h • z = z) (c : Fin n → ℂˣ) (f : S.ring) :
    S.ringRep (torusIncl Unit n ℓ (copyFormsTorus b c).1.1) f = f := by
  refine Subtype.ext (funext fun z => ?_)
  rw [coe_ringRep]
  refine congrArg (f : S.Point → ℂ) (hb _ (fun k hk => ?_) ?_ z) <;>
    simp [torusIncl, strongIncl, copyFormsTorus, Function.update_of_ne, *]

/-- Coordinates of a vector of the free module of rank one over the product on which the torus,
fixing the functions of the space, acts by scalars. -/
theorem exists_frame_repr {T : BorelSpace Unit unitFunctions n ℓ} {ι : Type*}
    (x : ι → ScaledTorus n ℓ × ℤˣ) (hx : ∀ c f, S.ringRep (torusIncl Unit n ℓ (x c).1) f = f)
    {v : C.carrier} (τ : T.ring ≃ₗ[ℂ] T.ring ⊗[ℂ] C.carrier) (hτ : ∀ g, τ g = g ⊗ₜ v)
    {χ : ι → ℂ} (hχ : ∀ c, C.action (x c) v = χ c • v) (r θ : ι → ℂ)
    (m : (S.prod T).ring ⊗[ℂ] C.carrier)
    (hm : ∀ c, r c • C.freeAction (S.prod T) (x c) m = θ c • m) :
    ∃ (s : Finset (Module.Free.ChooseBasisIndex ℂ S.ring)) (g : _ → T.ring),
      (∀ i c, (r c * χ c) • T.ringRep (torusIncl Unit n ℓ (x c).1) (g i) = θ c • g i) ∧
      m = ∑ i ∈ s, frameEquiv S T C.carrier
        (Module.Free.chooseBasis ℂ S.ring i ⊗ₜ (g i ⊗ₜ v)) := by
  obtain ⟨y, rfl⟩ := (frameEquiv S T C.carrier).surjective m
  obtain ⟨s, u, hy, hu⟩ := exists_eigen_repr y
  refine ⟨s, fun i => τ.symm (u i), fun i c => τ.injective ?_, ?_⟩
  · have hact : ∀ y : S.ring ⊗[ℂ] (T.ring ⊗[ℂ] C.carrier),
        C.freeAction (S.prod T) (x c) (frameEquiv S T C.carrier y) =
          frameEquiv S T C.carrier (LinearMap.lTensor S.ring (C.freeAction T (x c)) y) :=
        fun y => by
      induction y with
      | zero => simp
      | tmul f w => rw [freeAction_frameEquiv, hx, LinearMap.lTensor_tmul]
      | add y y' hy hy' => simp only [map_add, hy, hy']
    have h := hm c
    rw [hact] at h
    have h₂ := hu (r c • C.freeAction T (x c)) (θ c) (by
      rw [LinearMap.lTensor_smul, LinearMap.smul_apply]
      exact (frameEquiv S T C.carrier).injective
        ((map_smul _ _ _).trans (h.trans (map_smul _ _ _).symm))) i
    rw [← τ.apply_symm_apply (u i), ← map_smul τ, hτ, hτ, LinearMap.smul_apply,
      C.freeAction_tmul, hχ, tmul_smul, smul_smul] at h₂
    rw [map_smul, map_smul, hτ, hτ]
    exact h₂.trans (smul_tmul' _ _ _).symm
  · rw [hy, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← hτ, τ.apply_symm_apply]

/-- One integral weight serves the eigenfunctions of all monomials. -/
theorem exists_common_weight (b : Fin ℓ) {χ θ : (Fin n → ℂˣ) → ℂ} (hχ : ∀ c, χ c ≠ 0) :
    ∃ ν : Fin n → ℤ, ∀ (T : Finset (Root n ℓ)) (g : regularFunctions (Fin n) ℂ),
      (∀ c z, (MatrixFactorization.formWeight T (copyFormsTorus b c) : ℂ) * χ c *
        g.1 (z * (borelDiag c : GL (Fin n) ℂ)) = θ c * g.1 z) →
      ∀ c z, g.1 (z * (borelDiag c : GL (Fin n) ℂ)) =
        (∏ i, (c i : ℂ) ^ (ν + copyShift b T) i) * g.1 z := by
  classical
  have hF : ∀ T c, (MatrixFactorization.formWeight T (copyFormsTorus b c) : ℂ) * χ c ≠ 0 :=
    fun T c => mul_ne_zero (Units.ne_zero _) (hχ c)
  by_cases h : ∃ (T₀ : Finset (Root n ℓ)) (g₀ : regularFunctions (Fin n) ℂ),
      (∀ c z, (MatrixFactorization.formWeight T₀ (copyFormsTorus b c) : ℂ) * χ c *
        g₀.1 (z * (borelDiag c : GL (Fin n) ℂ)) = θ c * g₀.1 z) ∧ g₀ ≠ 0
  · obtain ⟨T₀, g₀, hg₀, hne⟩ := h
    obtain ⟨ν₀, hν₀⟩ := exists_weight_of_eigenfunction (θ := fun c => θ c /
      ((MatrixFactorization.formWeight T₀ (copyFormsTorus b c) : ℂ) * χ c)) hne (fun c z => by
        rw [div_mul_eq_mul_div, eq_div_iff (hF T₀ c), ← hg₀ c z, mul_comm])
    refine ⟨ν₀ - copyShift b T₀, fun T g hg c z => ?_⟩
    have e₀ := congrArg Units.val (formWeight_copyFormsTorus_mul b c (ν₀ - copyShift b T₀) T₀)
    have e := congrArg Units.val (formWeight_copyFormsTorus_mul b c (ν₀ - copyShift b T₀) T)
    simp only [sub_add_cancel, Units.val_mul, Units.coe_prod, Units.val_zpow_eq_zpow_val] at e₀ e
    have hθ : θ c = (∏ i, (c i : ℂ) ^ ν₀ i) *
        ((MatrixFactorization.formWeight T₀ (copyFormsTorus b c) : ℂ) * χ c) := by
      rw [← hν₀ c, div_mul_cancel₀ _ (hF T₀ c)]
    refine mul_left_cancel₀ (hF T c) ?_
    rw [hg c z, hθ]
    linear_combination χ c * g.1 z * (e₀ - e)
  · push Not at h
    exact ⟨0, fun T g hg c z => by simp [h T g hg]⟩

/-- **Weights and levels.** In one weight of the forms on the product the values have the weights
of the matrix units given by one integral weight and lie in all high levels of its degree. -/
theorem exists_weight_and_level (hab : a ≠ b)
    (hb : ∀ h : EquivGroup Unit n ℓ, (∀ k, k ≠ b → h.2.1 k = 1) → h.2.2 = 1 →
      ∀ z : S.Point, h • z = z)
    (hC : Module.finrank ℂ C.carrier = 1) (θ : (Fin n → ℂˣ) → ℂ) :
    ∃ ν : Fin n → ℤ,
      ∀ m : Finset (Root n ℓ) → (S.prod (translationSpace n a b)).ring ⊗[ℂ] C.carrier,
        (∀ c T, (MatrixFactorization.formWeight T (copyFormsTorus b c) : ℂ) •
          C.freeAction (S.prod (translationSpace n a b)) (copyFormsTorus b c).1 (m T) = θ c • m T) →
        (∀ T i, frameUnit S C a b i i (m T) =
          formWeight b (fun j => (ν j : ℂ)) T i • m T) ∧
        ∀ T, ∃ K, ∀ k, K ≤ k → m T ∈ levelImage C S a b (levelPart (∑ i, ν i) k) := by
  classical
  let e : ℂ ≃ₗ[ℂ] C.carrier :=
    LinearEquiv.ofFinrankEq ℂ C.carrier (by rw [hC, Module.finrank_self])
  let τ : (translationSpace n a b).ring ≃ₗ[ℂ] (translationSpace n a b).ring ⊗[ℂ] C.carrier :=
    (TensorProduct.rid ℂ _).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl ℂ _) e
  have hscalar : ∀ y : ScaledTorus n ℓ × ℤˣ, ∃ r : ℂ, C.action y (e 1) = r • e 1 := fun y =>
    ⟨e.symm (C.action y (e 1)), e.symm.injective (by simp)⟩
  choose χ hχ using fun c => hscalar (copyFormsTorus b c).1
  have hχ₀ : ∀ c, χ c ≠ 0 := fun c h₀ => by
    have h := congrArg (C.action ((copyFormsTorus b c).1⁻¹)) (hχ c)
    rw [h₀, zero_smul, map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply, LinearEquiv.map_eq_zero_iff] at h
    exact one_ne_zero h
  obtain ⟨ν, hν⟩ := exists_common_weight b (θ := θ) hχ₀
  refine ⟨ν, fun m hm => ?_⟩
  have hdec : ∀ T, ∃ (s : Finset (Module.Free.ChooseBasisIndex ℂ S.ring))
      (g : _ → (translationSpace n a b).ring),
      (∀ i c z, (g i : GL (Fin n) ℂ → ℂ) (z * (borelDiag c : GL (Fin n) ℂ)) =
        (∏ j, (c j : ℂ) ^ (ν + copyShift b T) j) * (g i : GL (Fin n) ℂ → ℂ) z) ∧
      m T = ∑ i ∈ s, frameEquiv S (translationSpace n a b) C.carrier
        (Module.Free.chooseBasis ℂ S.ring i ⊗ₜ (g i ⊗ₜ e 1)) := fun T => by
    obtain ⟨s, g, hg, hm'⟩ := exists_frame_repr (fun c => (copyFormsTorus b c).1)
      (fun c f => ringRep_copyFormsTorus hb c f) τ (v := e 1) (fun g => by simp [τ]) hχ
      (fun c => (MatrixFactorization.formWeight T (copyFormsTorus b c) : ℂ)) θ (m T)
      (fun c => hm c T)
    refine ⟨s, g, fun i => hν T (g i) fun c z => ?_, hm'⟩
    have h := congrArg (fun f : (translationSpace n a b).ring => (f : GL (Fin n) ℂ → ℂ) z) (hg i c)
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at h
    refine (congrArg (fun w =>
      (MatrixFactorization.formWeight T (copyFormsTorus b c) : ℂ) * χ c * w) ?_).trans h
    show _ = (g i : GL (Fin n) ℂ → ℂ) (((torusIncl Unit n ℓ (copyFormsTorus b c).1.1)⁻¹.2.1 a :
      GL (Fin n) ℂ) * z * ((torusIncl Unit n ℓ (copyFormsTorus b c).1.1)⁻¹.2.1 b : GL (Fin n) ℂ)⁻¹)
    simp [torusIncl, strongIncl, copyFormsTorus, Function.update_of_ne hab]
  refine ⟨fun T i => ?_, fun T => ?_⟩ <;> obtain ⟨s, g, hg, hm'⟩ := hdec T
  · rw [hm', map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frameUnit, frameFactorHom_apply, LinearMap.lTensor_tmul, formWeight_intCast]
    show frameEquiv S (translationSpace n a b) C.carrier
      (_ ⊗ₜ (flagUnit i i (g j) ⊗ₜ e 1)) = _
    rw [(eventually_mem_levelPart (hg j)).2 i, ← smul_tmul', tmul_smul, map_smul]
  · choose K hK using fun j => (eventually_mem_levelPart (hg j)).1
    refine ⟨s.sup K, fun k hk => hm' ▸
      sum_mem fun j hj => frameEquiv_tmul_mem_levelImage _ ?_ (e 1)⟩
    have hN : ∑ i, (ν + copyShift b T) i = ∑ i, ν i := by
      simp [Finset.sum_add_distrib, sum_copyShift]
    exact hN ▸ hK j k ((Finset.le_sup hj).trans hk)

end OblomkovRozansky
