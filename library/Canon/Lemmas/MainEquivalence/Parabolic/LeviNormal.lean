import Canon.Lemmas.MainEquivalence.Parabolic.NormalMatrix
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.SatakeTheory.Parabolic.Levi

/-!
# The normal representation of a Levi subgroup

Let `M` be the centraliser of a cocharacter `l` of a torus in an affine group `G`.  The derivative
of `l` is a tangent vector of `M` that `M` fixes, and it is invertible on `Lie G / Lie M`.

## Main results

* `SatakeTheory.Parabolic.adjointCoact_torusLie`: the vector is fixed.
* `SatakeTheory.Parabolic.exists_isNormalMatrix_levi`: the representation.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra LanglandsSpectral
open scoped TensorProduct

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]

/-- Conjugation of one point by another one. -/
theorem map_conjugationAlgHom {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (α : H →ₐ[k] A) (β : H →ₐ[k] B) (f : H) :
    Algebra.TensorProduct.map α β (conjugationAlgHom k H f) =
      pointHom (Points.ofAlgHom k H (Algebra.TensorProduct.includeRight.comp β) *
        Points.ofAlgHom k H (Algebra.TensorProduct.includeLeft.comp α) *
          (Points.ofAlgHom k H (Algebra.TensorProduct.includeRight.comp β))⁻¹ :
            Points k H (A ⊗[k] B)) f := by
  have h := comp_conjugationAlgHom (Algebra.TensorProduct.map α β)
  rw [Algebra.TensorProduct.map_comp_includeRight, Algebra.TensorProduct.map_comp_includeLeft] at h
  rw [← h]
  rfl

/-- The conjugates of a tangent vector at a point, if it comes from a form on another algebra. -/
theorem map_conjugatedForm {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (α : H →ₐ[k] A) (β : H →ₐ[k] B) {ξ : PointDerivation k H} {D : A →ₗ[k] k}
    (h : ∀ a, D (α a) = PointDerivation.toForm k H ξ a) (f : H) : β (conjugatedForm ξ f) =
      TensorProduct.lid k B (D.rTensor B
        (Algebra.TensorProduct.map α β (conjugationAlgHom k H f))) := by
  rw [conjugatedForm_apply]
  induction conjugationAlgHom k H f with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul y z => simp [h]

variable (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- A point of a torus through another homomorphism. -/
theorem torusPoint_comp {R : Type u} [CommRing R] [Algebra k R] (ψ : AddMonoidAlgebra k X →ₐ[k] R) :
    torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) ((ψ : _ →* R).comp (AddMonoidAlgebra.of k X)) =
      Points.ofAlgHom k H (ψ.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)) := by
  rw [torusPoint]
  congr 2
  exact algHom_ext_single fun x => by simp

variable {φ}

/-- The conjugates of a tangent vector at the torus. -/
theorem apply_conjugatedForm (ξ : PointDerivation k H) {x : X} {f : H}
    (hf : f ∈ (innerAction φ).grading x) :
    φ (conjugatedForm ξ f) = AddMonoidAlgebra.single x (PointDerivation.toForm k H ξ f) := by
  let β : H →ₐ[k] AddMonoidAlgebra k X := φ
  let ψ : AddMonoidAlgebra k X →ₐ[k] H ⊗[k] AddMonoidAlgebra k X :=
    Algebra.TensorProduct.includeRight
  let t := (ψ : _ →* H ⊗[k] AddMonoidAlgebra k X).comp (AddMonoidAlgebra.of k X)
  let g : Points k H (H ⊗[k] AddMonoidAlgebra k X) := Points.ofAlgHom k H
    (Algebra.TensorProduct.includeLeft.comp (AlgHom.id k H))
  have h₀ : (innerAction φ).act t g = torusPoint β t * g * (torusPoint β t)⁻¹ := rfl
  have h : Algebra.TensorProduct.map (AlgHom.id k H) β (conjugationAlgHom k H f) =
      f ⊗ₜ AddMonoidAlgebra.single x 1 := by
    rw [map_conjugationAlgHom, ← torusPoint_comp, ← h₀, CharacterAction.pointHom_act_apply,
      (innerAction φ).mem_grading.1 hf, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    change (f ⊗ₜ 1 : H ⊗[k] AddMonoidAlgebra k X) * (1 ⊗ₜ AddMonoidAlgebra.single x 1) = _
    simp
  refine (map_conjugatedForm (AlgHom.id k H) β (fun _ => rfl) f).trans ?_
  rw [h]
  simp

variable (l : X →+ ℤ)

/-- **The centraliser of a cocharacter fixes its derivative.** -/
theorem mk_conjugatedForm_torusLie (f : H) :
    Ideal.Quotient.mkₐ k (fixedIdeal (innerAction φ) l)
        (conjugatedForm (torusLie φ ((Int.castAddHom k).comp l)) f) =
      algebraMap k _ (PointDerivation.toForm k H (torusLie φ ((Int.castAddHom k).comp l)) f) := by
  let π := Ideal.Quotient.mkₐ k (fixedIdeal (innerAction φ) l)
  let s : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k ℤ :=
    AddMonoidAlgebra.mapDomainAlgHom k k l
  have hs (x : X) (c : k) : s (AddMonoidAlgebra.single x c) = AddMonoidAlgebra.single (l x) c :=
    AddMonoidAlgebra.mapDomain_single ..
  let α : H →ₐ[k] AddMonoidAlgebra k ℤ := s.comp (φ : H →ₐ[k] AddMonoidAlgebra k X)
  have hα (a : H) : characterForm (Int.castAddHom k) (α a) =
      PointDerivation.toForm k H (torusLie φ ((Int.castAddHom k).comp l)) a := by
    rw [toForm_torusLie]
    change characterForm (Int.castAddHom k) (s (φ a)) = _
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | single x c =>
      rw [hs, characterForm_single, characterForm_single]
      rfl
  let R := AddMonoidAlgebra k ℤ ⊗[k] (H ⧸ fixedIdeal (innerAction φ) l)
  let ψ : AddMonoidAlgebra k X →ₐ[k] R := Algebra.TensorProduct.includeLeft.comp s
  let t := (ψ : _ →* R).comp (AddMonoidAlgebra.of k X)
  let g : Points k H R := Points.ofAlgHom k H (Algebra.TensorProduct.includeRight.comp π)
  let p : Points k H R := Points.ofAlgHom k H (Algebra.TensorProduct.includeLeft.comp α)
  have hp : torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t = p := torusPoint_comp φ ψ
  have h₀ : p * g * p⁻¹ = (innerAction φ).act t g := by
    rw [← hp]
    rfl
  have h : (innerAction φ).act t g = g := by
    refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => ?_))
    refine ((innerAction φ).pointHom_act_apply t g a).trans (Eq.trans ?_
      (congrArg (pointHom g) ((innerAction φ).sum_coaction a)))
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : l x = 0
    · have : t (Multiplicative.ofAdd x) = 1 := by
        change s (AddMonoidAlgebra.single x 1) ⊗ₜ[k] 1 = _
        rw [hs, hx]
        rfl
      rw [this, mul_one]
    · have hm : ((innerAction φ).coaction a).coeff x ∈ fixedIdeal (innerAction φ) l :=
        Ideal.subset_span ⟨x, hx, (innerAction φ).coeff_coaction_mem a x⟩
      have : pointHom g (((innerAction φ).coaction a).coeff x) = 0 :=
        (congrArg (1 ⊗ₜ[k] ·) (Ideal.Quotient.eq_zero_iff_mem.2 hm)).trans
          (TensorProduct.tmul_zero _ _)
      rw [this, zero_mul]
  have h₁ : g * p * g⁻¹ = p := by
    rw [mul_inv_eq_iff_eq_mul, eq_comm, ← mul_inv_eq_iff_eq_mul, h₀, h]
  refine (map_conjugatedForm α π hα f).trans ?_
  rw [map_conjugationAlgHom]
  change TensorProduct.lid k _ (LinearMap.rTensor _ _ (pointHom (g * p * g⁻¹) f)) = _
  rw [h₁]
  change TensorProduct.lid k _ (LinearMap.rTensor _ _ (α f ⊗ₜ 1)) = _
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hα, Algebra.algebraMap_eq_smul_one]

variable [Algebra.FiniteType k H]

/-- **The derivative of a cocharacter is fixed** by its centraliser. -/
theorem adjointCoact_torusLie :
    adjointCoact k (H ⧸ fixedIdeal (innerAction φ) l)
        (torusLie (leviTorus φ l) ((Int.castAddHom k).comp l)) =
      torusLie (leviTorus φ l) ((Int.castAddHom k).comp l) ⊗ₜ 1 := by
  let π : H →ₐc[k] H ⧸ fixedIdeal (innerAction φ) l := Bialgebra.Quotient.mkBialgHom _
  refine evalTensor_injective (LinearMap.ext fun f => ?_)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  rw [evalTensor_adjointCoact, evalTensor_tmul]
  refine (conjugatedForm_bialgHom_apply (π := π) _ f).trans ?_
  rw [map_torusLie_leviTorus]
  exact (mk_conjugatedForm_torusLie l f).trans (Algebra.algebraMap_eq_smul_one _)

omit l in
/-- The coefficients of the adjoint representation in a homogeneous basis, on the torus. -/
theorem apply_coeff {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {x : Fin n → X}
    (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (x j)) {c : Fin n → Fin n → H}
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) (i j : Fin n) :
    φ (c i j) = if i = j then AddMonoidAlgebra.single (x j) 1 else 0 := by
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  have h (f : H) : φ (conjugatedForm (b j) f) =
      AddMonoidAlgebra.single (x j) (PointDerivation.toForm k H (b j) f) := by
    refine LinearMap.congr_fun (linearMap_ext_grading (innerAction φ)
      (f := (φ : H →ₐ[k] AddMonoidAlgebra k X).toLinearMap ∘ₗ conjugatedForm (b j))
      (g := AddMonoidAlgebra.lsingle (x j) ∘ₗ PointDerivation.toForm k H (b j)) fun y f hf => ?_) f
    refine (apply_conjugatedForm (b j) hf).trans ?_
    by_cases hy : y = x j
    · rw [hy]
      rfl
    · change _ = AddMonoidAlgebra.single (x j) (PointDerivation.toForm k H (b j) f)
      rw [hb j y hy f hf, AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero]
  have h₁ := h (a i)
  rw [conjugatedForm_basis b hc, ha] at h₁
  simp only [ha, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h₁
  rw [h₁]
  by_cases h₂ : i = j
  · rw [if_pos h₂, if_pos h₂.symm]
  · rw [if_neg h₂, if_neg (Ne.symm h₂), AddMonoidAlgebra.single_zero]

/-- The derivative of a cocharacter on the coefficients of a homogeneous basis. -/
theorem toForm_torusLie_mk {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)}
    {x : Fin n → X} (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (x j)) {c : Fin n → Fin n → H}
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) (i j : Fin n) :
    PointDerivation.toForm k (H ⧸ fixedIdeal (innerAction φ) l)
        (torusLie (leviTorus φ l) ((Int.castAddHom k).comp l))
        (Ideal.Quotient.mk _ (antipode k (c i j))) = if i = j then -(l (x j) : k) else 0 := by
  have h : PointDerivation.toForm k H (torusLie φ ((Int.castAddHom k).comp l))
      (antipode k (c i j)) = if i = j then -(l (x j) : k) else 0 := by
    rw [PointDerivation.toForm_antipode, toForm_torusLie, apply_coeff hb hc]
    split_ifs
    · rw [characterForm_single, one_mul]
      rfl
    · rw [map_zero, neg_zero]
  exact h

/-- The coordinates of the derivative of a cocharacter are fixed by its centraliser. -/
theorem sum_smul_mk_adjointCoeff {r : ℕ} (e : Module.Basis (Fin r) k (adjointComodule k H))
    {v : Fin r → k} (hv : ∑ i, v i • e i = torusLie φ ((Int.castAddHom k).comp l)) (j : Fin r) :
    ∑ i, v i • Ideal.Quotient.mk (fixedIdeal (innerAction φ) l) (adjointCoeff e i j) =
      algebraMap k _ (v j) := by
  let b : Module.Basis (Fin r) k (PointDerivation k H) := e
  let c := FDComod.coeff (adjointComodule k H) e
  have hc (j) : adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j :=
    FDComod.coact_basis (adjointComodule k H) e j
  have hv' : ∑ i, v i • b i = torusLie φ ((Int.castAddHom k).comp l) := hv
  obtain ⟨a, ha⟩ := exists_dual_elements_fin b
  have h₁ : conjugatedForm (torusLie φ ((Int.castAddHom k).comp l)) (a j) = ∑ i, v i • c j i := by
    rw [← hv', map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, conjugatedForm_basis b hc]
    simp [ha]
  have h₂ : PointDerivation.toForm k H (torusLie φ ((Int.castAddHom k).comp l)) (a j) = v j := by
    rw [← hv', map_sum, LinearMap.sum_apply]
    simp [ha]
  have h₃ : ∑ i, v i • c j i - algebraMap k H (v j) ∈ fixedIdeal (innerAction φ) l := by
    have h := mk_conjugatedForm_torusLie l (φ := φ) (a j)
    rw [h₁, h₂] at h
    exact Ideal.Quotient.eq.1 h
  have h₄ := Ideal.IsHopfIdeal.antipode_mem (R := k) h₃
  rw [map_sub, map_sum, Algebra.algebraMap_eq_smul_one, map_smul, antipode_one,
    ← Algebra.algebraMap_eq_smul_one] at h₄
  simp only [map_smul] at h₄
  refine Eq.trans ?_ (Ideal.Quotient.eq.2 h₄)
  rw [map_sum]
  rfl

/-- **The normal representation of a Levi subgroup**, with a fixed vector of its Lie algebra that is
invertible on it. -/
theorem exists_isNormalMatrix_levi [CharZero k] {r : ℕ}
    (e : Module.Basis (Fin r) k (adjointComodule k H)) :
    let π : H →ₐc[k] H ⧸ fixedIdeal (innerAction φ) l := Bialgebra.Quotient.mkBialgHom _
    ∃ (n m : ℕ) (b : Module.Basis (Fin n) k (PointDerivation k H)) (a : Fin n → Fin n → H)
      (d : Fin m → Fin m → H ⧸ fixedIdeal (innerAction φ) l) (M : Matrix (Fin n) (Fin m) k)
      (ζ : PointDerivation k (H ⧸ fixedIdeal (innerAction φ) l)) (v : Fin r → k),
      IsNormalMatrix π b a d M ∧ adjointCoact k _ ζ = ζ ⊗ₜ 1 ∧
      IsUnit (Matrix.of fun i j ↦ PointDerivation.toForm k _ ζ (d i j)) ∧ (v = 0 → m = 0) ∧
      ∀ j, ∑ i, v i • π (adjointCoeff e i j) = algebraMap k _ (v j) := by
  classical
  obtain ⟨n, b, x, hb⟩ := exists_homogeneous_basis (innerAction φ)
  let c := FDComod.coeff (adjointComodule k H) b
  have hc (j) : adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j :=
    FDComod.coact_basis (adjointComodule k H) b j
  have hcm : FDComod.IsComatrix (k := k) c := FDComod.isComatrix_coeff (adjointComodule k H) b
  obtain ⟨m, s, hs, hr⟩ : ∃ (m : ℕ) (s : Fin m → Fin n), Function.Injective s ∧
      ∀ i, i ∈ Set.range s ↔ l (x i) ≠ 0 := by
    let S := {i // l (x i) ≠ 0}
    refine ⟨Fintype.card S, fun i => ((Fintype.equivFin S).symm i).1,
      Subtype.val_injective.comp (Equiv.injective _), fun i =>
        ⟨?_, fun h => ⟨Fintype.equivFin S ⟨i, h⟩, by simp⟩⟩⟩
    rintro ⟨j, rfl⟩
    exact ((Fintype.equivFin S).symm j).2
  have hl (j) : l (x (s j)) ≠ 0 := (hr _).1 ⟨j, rfl⟩
  have hl' {i} (hi : i ∉ Set.range s) : l (x i) = 0 := not_not.1 fun h => hi ((hr i).2 h)
  let ζ := torusLie φ ((Int.castAddHom k).comp l)
  have h₁ := isNormalMatrix_of_hopfIdeal (I := fixedIdeal (innerAction φ) l) hc hcm hs
    (fun i hi j => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨_, by
      rw [map_sub, hl' hi, sub_zero]
      exact hl j, antipode_mem_grading _ (mem_grading_sub hb hc (s j) i)⟩))
    fun i hi f hf => (mem_idealLie_fixedIdeal _ l).2
      (fun y hy a ha => hb i y (by rintro rfl; exact hy (hl' hi)) a ha) f hf
  refine ⟨n, m, b, c, _, _, _, e.repr ζ, h₁, adjointCoact_torusLie l, ?_, fun h => ?_,
    sum_smul_mk_adjointCoeff l e (e.sum_repr ζ)⟩
  · have h : (Matrix.of fun i j => PointDerivation.toForm k (H ⧸ fixedIdeal (innerAction φ) l)
        (torusLie (leviTorus φ l) ((Int.castAddHom k).comp l))
        (Ideal.Quotient.mk _ (antipode k (c (s j) (s i))))) =
        Matrix.diagonal fun i => -(l (x (s i)) : k) := Matrix.ext fun i j => by
      rw [Matrix.of_apply, toForm_torusLie_mk l hb hc, Matrix.diagonal_apply]
      exact if_congr (hs.eq_iff.trans eq_comm) rfl rfl
    rw [h, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ => neg_ne_zero.2 (Int.cast_ne_zero.2 (hl i))
  · have hζ : ζ = 0 := e.repr.map_eq_zero_iff.1 (DFunLike.coe_injective h)
    by_contra hm
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have h₂ : PointDerivation.toForm k H ζ (c (s j) (s j)) = (l (x (s j)) : k) := by
      rw [toForm_torusLie, apply_coeff hb hc, if_pos rfl, characterForm_single, one_mul]
      rfl
    rw [hζ, map_zero, LinearMap.zero_apply] at h₂
    exact hl j (Int.cast_eq_zero.1 h₂.symm)

end SatakeTheory.Parabolic
