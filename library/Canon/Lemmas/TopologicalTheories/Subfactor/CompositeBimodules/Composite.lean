import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.CompositePair
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.Overfactor

/-!
# The composite pair of an intermediate subalgebra

Let `N ≤ P ≤ Mm ≤ B` be the algebraic data of intermediate factors `N ≤ P ≤ M` with
`[M : P] = 2` and `[P : N] = δ + 1` inside the basic construction `B` of `N ⊆ M`. Then the even
bimodules of `P` in `B` with the right rank have a composite pair `g`, `τ` with
`Mm ≅ P ⊞ g` and `P ⊗_N P ≅ P ⊞ τ`.

## Main results

* `FarTopology.Subfactor.exists_isCompositePair`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite Module
open Subfactor ModuleCat.Algebra

universe v u

namespace FarTopology.Subfactor

section Complement

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- If the morphisms between the unit-like object `U` and `X` form lines, the projection on the
complement of `U` in `X` is the complement of the idempotent of the two lines. -/
theorem snd_comp_inr_eq_sub [HasBinaryBiproducts C] {X U R : C} (e : X ≅ U ⊞ R) (u : U ⟶ X)
    (v : X ⟶ U) {z : k} (hz : z ≠ 0) (huv : u ≫ v = z • 𝟙 U) (hU : 𝟙 U ≠ 0)
    (hu : finrank k (U ⟶ X) = 1) (hv : finrank k (X ⟶ U) = 1) :
    (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 X - z⁻¹ • (v ≫ u) := by
  have hne : z • 𝟙 U ≠ 0 := smul_ne_zero hz hU
  have hu0 : u ≠ 0 := fun h => hne (by rw [← huv, h, zero_comp])
  have hv0 : v ≠ 0 := fun h => hne (by rw [← huv, h, comp_zero])
  obtain ⟨w, hw⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).1 hu (biprod.inl ≫ e.inv)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' v hv0).1 hv (e.hom ≫ biprod.fst)
  have h1 : (biprod.inl ≫ e.inv) ≫ (e.hom ≫ biprod.fst) = 𝟙 U := by simp
  rw [← hw, ← ht, Linear.smul_comp, Linear.comp_smul, huv, smul_smul, smul_smul] at h1
  have h2 : t * w = z⁻¹ := by
    have h3 : (w * t * z - 1) • 𝟙 U = 0 := by rw [sub_smul, one_smul, h1, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · field_simp
      linear_combination h4
    · exact absurd h4 hU
  have htot : (e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv) +
      (e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv) = 𝟙 X := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc biprod.fst,
      ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total, Category.id_comp,
      e.hom_inv_id]
  rw [← hw, ← ht, Linear.smul_comp, Linear.comp_smul, smul_smul, h2] at htot
  rw [← htot, add_sub_cancel_left]

end Complement

variable {B : Type u} [Ring B] [Algebra ℂ B]

/-- The algebraic data of intermediate factors `N ≤ P ≤ M` inside the basic construction `B` of
`N ⊆ M`: the expectations `EM` of `B` on `Mm`, `F` of `B` on `P` and `E` of `P` on `N`, with
dual bases, the tracial functional and the projection `e`. -/
structure CompositeSetting (P Mm : Subalgebra ℂ B) (N : Subalgebra ℂ ↥P) (δ : ℝ) where
  /-- `P` lies in `Mm`. -/
  le : P ≤ Mm
  /-- The expectation on `Mm`. -/
  EM : B →ₗ[ℂ] B
  EM_mem : ∀ x, EM x ∈ Mm
  EM_mul_left : ∀ a ∈ Mm, ∀ x, EM (a * x) = a * EM x
  EM_mul_right : ∀ a ∈ Mm, ∀ x, EM (x * a) = EM x * a
  EM_apply_of_mem : ∀ x ∈ Mm, EM x = x
  /-- The expectation on `P`. -/
  F : B →ₗ[ℂ] B
  F_mem : ∀ x, F x ∈ P
  F_mul_left : ∀ a ∈ P, ∀ x, F (a * x) = a * F x
  F_mul_right : ∀ a ∈ P, ∀ x, F (x * a) = F x * a
  F_one : F 1 = 1
  F_EM : ∀ x, F (EM x) = F x
  /-- The tracial functional. -/
  tr : B →ₗ[ℂ] ℂ
  tr_mul_comm : ∀ x y, tr (x * y) = tr (y * x)
  tr_F : ∀ x, tr (F x) = tr x
  tr_one : tr 1 = 1
  /-- The size of the dual basis of `B` over `P`. -/
  nB : ℕ
  /-- The dual basis of `B` over `P`. -/
  b : Fin nB → B
  /-- Its dual. -/
  bs : Fin nB → B
  b_sum : ∀ x, ∑ j, b j * F (bs j * x) = x
  bs_sum : ∀ x, ∑ j, F (x * b j) * bs j = x
  /-- The size of the dual basis of `Mm` over `P`. -/
  nM : ℕ
  /-- The dual basis of `Mm` over `P`. -/
  m : Fin nM → ↥Mm
  /-- Its dual. -/
  ms : Fin nM → ↥Mm
  m_sum : ∀ x ∈ Mm, ∑ i, (m i : B) * F ((ms i : B) * x) = x
  m_index : ∑ i, (m i : B) * (ms i : B) = (2 : ℂ) • (1 : B)
  /-- The expectation of `P` on `N`. -/
  E : ↥P →ₗ[ℂ] ↥P
  E_mem : ∀ x, E x ∈ N
  E_mul_left : ∀ a ∈ N, ∀ x, E (a * x) = a * E x
  E_mul_right : ∀ a ∈ N, ∀ x, E (x * a) = E x * a
  E_one : E 1 = 1
  tr_E : ∀ x, tr (E x : B) = tr (x : B)
  /-- The size of the dual basis of `P` over `N`. -/
  nP : ℕ
  /-- The dual basis of `P` over `N`. -/
  c : Fin nP → ↥P
  /-- Its dual. -/
  cs : Fin nP → ↥P
  c_sum : ∀ x, ∑ j, c j * E (cs j * x) = x
  cs_sum : ∀ x, ∑ j, E (x * c j) * cs j = x
  c_index : ∑ j, c j * cs j = ((δ + 1 : ℝ) : ℂ) • (1 : ↥P)
  /-- The projection. -/
  e : B
  e_comm : ∀ n ∈ N, (n : B) * e = e * (n : B)
  e_mul_e : ∀ x : ↥P, e * (x : B) * e = (E x : B) * e
  /-- The index of `N` in `Mm`. -/
  q : ℂ
  q_ne_zero : q ≠ 0
  F_e : F e = q⁻¹ • (1 : B)
  irreducible_M : ∀ x ∈ Mm, (∀ a ∈ P, a * x = x * a) → ∃ w : ℂ, x = w • (1 : B)
  irreducible_N : ∀ x : ↥P, (∀ a ∈ N, a * x = x * a) → ∃ w : ℂ, x = w • 1
  span_eq : ∀ z : B, z ∈ Submodule.span ℂ {w : B | ∃ x ∈ Mm, ∃ y ∈ Mm, w = x * e * y}
  ranked : ∀ k : ℕ, IsRankedSemisimple P le_rfl (TensorPowerSucc.traceRestrict P tr)
    (TensorPowerSucc P k)
  schur : TensorPowerSucc.IsSchurSemisimple P P P

namespace CompositeSetting

variable {P Mm : Subalgebra ℂ B} {N : Subalgebra ℂ ↥P} {δ : ℝ} (S : CompositeSetting P Mm N δ)

/-- The unit map of `Mm`. -/
noncomputable def overUnit : regularBimod ℂ ↥P ⟶ (overBimod S.le).toModuleCat :=
  centralHom (overBimod.equiv S.le 1) fun a => by
    apply (overBimod.equiv S.le).symm.injective
    refine Subtype.ext ?_
    rw [overBimod.coe_equiv_symm_smul, overBimod.coe_equiv_symm_smul]
    simp

/-- The map from the unit bimodule to `Mm` is the inclusion of `P`. -/
theorem overUnit_apply (a : ↥P) :
    S.overUnit.hom (regularBimod.equiv ℂ ↥P a) = overBimod.equiv S.le ⟨(a : B), S.le a.2⟩ := by
  have h : regularBimod.equiv ℂ ↥P a =
      (a ⊗ₜ[ℂ] (1 : (↥P)ᵐᵒᵖ)) • regularBimod.equiv ℂ ↥P 1 := by
    rw [regularBimod.smul_equiv]
    simp
  rw [h, map_smul, overUnit, centralHom_one]
  apply (overBimod.equiv S.le).symm.injective
  refine Subtype.ext ?_
  rw [overBimod.coe_equiv_symm_smul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  simp

/-- The expectation of `Mm` on `P`. -/
noncomputable def overCounit : (overBimod S.le).toModuleCat ⟶ regularBimod ℂ ↥P :=
  bimodTensor.homOfPure (k := ℂ) (A := ↥P) (B := ↥P)
    (AddMonoidHom.mk'
      (fun x => regularBimod.equiv ℂ ↥P
        ⟨S.F ((overBimod.equiv S.le).symm x : ↥Mm), S.F_mem _⟩)
      fun x y => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (by simp)))
    fun a b x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [regularBimod.smul_equiv]
      refine congrArg _ (Subtype.ext ?_)
      show S.F (((overBimod.equiv S.le).symm _ : ↥Mm) : B) = _
      rw [overBimod.coe_equiv_symm_smul, S.F_mul_right _ b.unop.2, S.F_mul_left _ a.2]
      rfl

/-- The map from `Mm` to the unit bimodule is the restriction of `F`. -/
theorem overCounit_apply (x : ↥Mm) :
    S.overCounit.hom (overBimod.equiv S.le x) =
      regularBimod.equiv ℂ ↥P ⟨S.F x, S.F_mem _⟩ := by
  show regularBimod.equiv ℂ ↥P
    ⟨S.F ((overBimod.equiv S.le).symm (overBimod.equiv S.le x) : ↥Mm), _⟩ = _
  simp only [AddEquiv.symm_apply_apply]

/-- The inclusion of `P` in `Mm` followed by `F` is the identity. -/
theorem overUnit_comp_overCounit : S.overUnit ≫ S.overCounit = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
  obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ ↥P).surjective a
  show S.overCounit.hom (S.overUnit.hom _) = _
  rw [overUnit_apply, overCounit_apply]
  refine congrArg _ (Subtype.ext ?_)
  show S.F (a : B) = a
  rw [← mul_one (a : B), S.F_mul_left _ a.2, S.F_one]

/-- The retract of `B` onto `Mm`. -/
noncomputable def overRetract : Retract (overBimod S.le) (inclusionBimodule P) :=
  overBimod.retract S.le S.EM_mem S.EM_mul_left S.EM_mul_right S.EM_apply_of_mem

include S in
/-- The complement of `P` in `Mm` inherits the pairing of `B`. -/
theorem nonempty_exactPairing_g {R : BimodCatB ℂ ↥P} (s : Retract R (overBimod S.le))
    (hs : @ModuleCat.Hom.hom _ _ (overBimod S.le).toModuleCat (overBimod S.le).toModuleCat
        (s.r ≫ s.i) =
      (𝟙 (overBimod S.le).toModuleCat - S.overCounit ≫ S.overUnit).hom) :
    Nonempty (ExactPairing R R) := by
  let : ExactPairing (inclusionBimodule P) (inclusionBimodule P) :=
    subalgebraBimod.exactPairing P S.F_mem S.F_mul_left S.F_mul_right S.b S.bs S.b_sum S.bs_sum
  refine nonempty_exactPairing_of_retract (s.trans S.overRetract) ?_
  refine bimodTensor.hom_ext (A := ↥P) (B := ↥P) (C := ↥P) fun x y => ?_
  obtain ⟨x, rfl⟩ := (inclusionBimodule.equiv P).surjective x
  obtain ⟨y, rfl⟩ := (inclusionBimodule.equiv P).surjective y
  let ι : (overBimod S.le).toModuleCat ⟶ (inclusionBimodule P).toModuleCat := overBimod.incl S.le
  let π : (inclusionBimodule P).toModuleCat ⟶ (overBimod S.le).toModuleCat :=
    overBimod.proj S.le S.EM_mem S.EM_mul_left S.EM_mul_right
  let Q : (overBimod S.le).toModuleCat ⟶ (overBimod S.le).toModuleCat := s.r ≫ s.i
  let φ : (inclusionBimodule P).toModuleCat ⟶ (inclusionBimodule P).toModuleCat :=
    (s.trans S.overRetract).r ≫ (s.trans S.overRetract).i
  have hφ : ∀ z, φ.hom (inclusionBimodule.equiv P z) =
      inclusionBimodule.equiv P (S.EM z - S.F z) := fun z => by
    show ι.hom (Q.hom (π.hom (inclusionBimodule.equiv P z))) = _
    rw [overBimod.proj_equiv, show Q.hom = _ from hs]
    simp only [ModuleCat.hom_sub, ModuleCat.hom_id, ModuleCat.hom_comp, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, map_sub]
    rw [overCounit_apply, overUnit_apply, overBimod.incl_equiv, overBimod.incl_equiv]
    simp only [S.F_EM]
  show (subalgebraBimod.evaluation P S.F_mem S.F_mul_left S.F_mul_right).hom
      ((bimodTensor.map φ (𝟙 (inclusionBimodule P).toModuleCat)).hom (bimodTensor.tmul _ _)) =
    (subalgebraBimod.evaluation P S.F_mem S.F_mul_left S.F_mul_right).hom
      ((bimodTensor.map (𝟙 (inclusionBimodule P).toModuleCat) φ).hom (bimodTensor.tmul _ _))
  rw [bimodTensor.map_tmul, bimodTensor.map_tmul, hφ, hφ]
  refine (subalgebraBimod.evaluation_tmul P S.F_mem S.F_mul_left S.F_mul_right _ y).trans
    (Eq.trans ?_
      (subalgebraBimod.evaluation_tmul P S.F_mem S.F_mul_left S.F_mul_right x _).symm)
  refine congrArg _ (Subtype.ext ?_)
  show S.F ((S.EM x - S.F x) * y) = S.F (x * (S.EM y - S.F y))
  rw [sub_mul, mul_sub, map_sub, map_sub, S.F_mul_left _ (S.F_mem x),
    S.F_mul_right _ (S.F_mem y), ← S.F_EM (S.EM x * y), S.EM_mul_left _ (S.EM_mem x),
    ← S.EM_mul_right _ (S.EM_mem y), S.F_EM]

include S in
/-- The complement of `P` in `P ⊗_N P` inherits its pairing. -/
theorem nonempty_exactPairing_tau {R : BimodCatB ℂ ↥P} (s : Retract R (inducedBimod N))
    (hs : @ModuleCat.Hom.hom _ _ (inducedModule N) (inducedModule N) (s.r ≫ s.i) =
      (𝟙 (inducedModule N) - ((δ + 1 : ℝ) : ℂ)⁻¹ • (inducedBimod.toUnit ≫
        inducedBimod.ofUnit S.E_mem S.c S.cs S.c_sum S.cs_sum)).hom) :
    Nonempty (ExactPairing R R) := by
  let : ExactPairing (inducedBimod N) (inducedBimod N) :=
    inducedBimod.exactPairing S.E_mem S.E_mul_left S.E_mul_right S.c S.cs S.c_sum S.cs_sum
  refine nonempty_exactPairing_of_retract s ?_
  let ev := inducedBimod.evaluation (N := N) S.E_mul_left S.E_mul_right
  let ou := inducedBimod.ofUnit S.E_mem S.c S.cs S.c_sum S.cs_sum
  let ψ : inducedModule N ⟶ inducedModule N := inducedBimod.toUnit ≫ ou
  let Q : inducedModule N ⟶ inducedModule N := s.r ≫ s.i
  let X := inducedModule N
  have hψ : ∀ x y, ψ.hom (inducedBimod.tmul N x y) =
      ∑ j, inducedBimod.tmul N (x * y * S.c j) (S.cs j) := fun x y => by
    show ou.hom ((inducedBimod.toUnit (N := N)).hom _) = _
    rw [inducedBimod.toUnit_tmul]
    show ((regularBimod.equiv ℂ ↥P).symm (regularBimod.equiv ℂ ↥P (x * y)) ⊗ₜ[ℂ]
      (1 : (↥P)ᵐᵒᵖ)) • inducedBimod.omega (N := N) S.c S.cs = _
    rw [AddEquiv.symm_apply_apply, inducedBimod.omega, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inducedBimod.smul_tmul]
    simp
  have hev : bimodTensor.map ψ (𝟙 X) ≫ ev = bimodTensor.map (𝟙 X) ψ ≫ ev := by
    refine bimodTensor.hom_ext fun t t' => ?_
    show ev.hom ((bimodTensor.map ψ (𝟙 X)).hom (bimodTensor.tmul t t')) =
      ev.hom ((bimodTensor.map (𝟙 X) ψ).hom (bimodTensor.tmul t t'))
    induction t using inducedBimod.induction with
    | hadd s₁ s₂ h₁ h₂ => simp only [bimodTensor.add_tmul, map_add, h₁, h₂]
    | h x y =>
      induction t' using inducedBimod.induction with
      | hadd s₁ s₂ h₁ h₂ => simp only [bimodTensor.tmul_add, map_add, h₁, h₂]
      | h x' y' =>
        rw [bimodTensor.map_tmul, bimodTensor.map_tmul, hψ, ModuleCat.hom_id,
          LinearMap.id_apply, LinearMap.id_apply, hψ, bimodTensor.sum_tmul, bimodTensor.tmul_sum,
          map_sum, map_sum]
        simp only [ev, inducedBimod.evaluation_tmul, ← map_sum]
        congr 1
        calc ∑ j, x * y * S.c j * (S.E (S.cs j * x') * y')
            = x * y * (∑ j, S.c j * S.E (S.cs j * x')) * y' := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          _ = x * (y * x' * y') := by rw [S.c_sum]; simp only [mul_assoc]
          _ = ∑ j, x * (S.E (y * x' * y' * S.c j) * S.cs j) := by
              rw [← Finset.mul_sum, S.cs_sum]
          _ = _ := Finset.sum_congr rfl fun j _ => by simp only [mul_assoc]
  show bimodTensor.map Q (𝟙 X) ≫ ev = bimodTensor.map (𝟙 X) Q ≫ ev
  rw [show Q = 𝟙 X - ((δ + 1 : ℝ) : ℂ)⁻¹ • ψ from ModuleCat.hom_ext hs]
  refine bimodTensor.hom_ext fun t t' => ?_
  have h := congrArg (fun f : bimodTensor X X ⟶ regularBimod ℂ ↥P =>
    f.hom (bimodTensor.tmul t t')) hev
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply] at h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, bimodTensor.map_tmul, ModuleCat.hom_id,
    LinearMap.id_apply, ModuleCat.hom_sub, ModuleCat.hom_smul, LinearMap.sub_apply,
    LinearMap.smul_apply]
  let Φ := bimodTensor.tmulₗ X X
  show ev.hom (Φ (t - _ • ψ.hom t) t') = ev.hom (Φ t (t' - _ • ψ.hom t'))
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.map_smul_of_tower]
  exact congrArg (fun v => ev.hom (Φ t t') - ((δ + 1 : ℝ) : ℂ)⁻¹ • v) h

end CompositeSetting

variable {P Mm : Subalgebra ℂ B} {N : Subalgebra ℂ ↥P} {δ : ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **The composite pair.** -/
theorem exists_isCompositePair [Nontrivial B] (S : CompositeSetting P Mm N δ) (h1 : 1 < δ)
    (h2 : δ < 2) (hgold : δ * δ = δ + 1) :
    ∃ g τ : BimodCatB ℂ ↥P, IsCompositePair ℂ (IsEvenBimodule P)
      (rightRank (TensorPowerSucc.traceRestrict P S.tr)) δ (overBimod S.le) (inducedBimod N)
      g τ := by
  let K := IsEvenBimodule P
  let d := rightRank (TensorPowerSucc.traceRestrict P S.tr)
  have hc : ∀ z : ↥P, (∀ a : ↥P, a * z = z * a) → ∃ w : ℂ, z = w • (1 : ↥P) := fun z hz =>
    S.irreducible_N z fun a _ => hz a
  have hK : IsDimensionClass ℂ K d := isDimensionClass_isEvenBimodule S.F_mem S.F_mul_left
    S.F_mul_right S.b S.bs S.b_sum S.bs_sum S.tr S.tr_mul_comm S.tr_F S.tr_one hc S.ranked
    S.schur
  have hτ : ∀ a b : ↥P, TensorPowerSucc.traceRestrict P S.tr (a * b) =
      TensorPowerSucc.traceRestrict P S.tr (b * a) := fun a b => S.tr_mul_comm _ _
  have hBev : K (inclusionBimodule P) := isEvenBimodule_inclusionBimodule P
  -- the bimodule of Mm
  have hMev : K (overBimod S.le) := hBev.of_retract S.overRetract
  have hM : IsSelfAdjoint ℂ K (overBimod S.le) := isSelfAdjoint_of_exactPairing hMev
    (overBimod.nonempty_exactPairing S.le S.EM_mem S.EM_mul_left S.EM_mul_right
      S.EM_apply_of_mem S.F_mem S.F_mul_left S.F_mul_right S.F_EM S.b S.bs S.b_sum S.bs_sum)
  have hM1 : finrank ℂ (𝟙_ (BimodCatB ℂ ↥P) ⟶ overBimod S.le) = 1 :=
    overBimod.finrank_unit_hom S.le S.irreducible_M
  have hMd : d (overBimod S.le) = 2 := by
    have h := overBimod.hasRightRank S.le S.F_mem S.F_mul_right S.tr S.tr_F S.m S.ms S.m_sum
      S.m_index S.tr_mul_comm S.tr_one
    show rightRank (TensorPowerSucc.traceRestrict P S.tr) (overBimod S.le) = 2
    rw [rightRank_eq hτ h]
    norm_num
  -- the bimodule induced from N
  obtain ⟨rT⟩ := nonempty_inducedBimod_retract S.E_mem S.c S.cs S.c_sum S.cs_sum S.e_comm
    S.F_mem S.F_mul_left S.F_mul_right S.q_ne_zero S.F_e S.e_mul_e
  have hTev : K (inducedBimod N) := hBev.of_retract rT
  have hT : IsSelfAdjoint ℂ K (inducedBimod N) := isSelfAdjoint_of_exactPairing hTev
    ⟨inducedBimod.exactPairing S.E_mem S.E_mul_left S.E_mul_right S.c S.cs S.c_sum S.cs_sum⟩
  have hr0 : ((δ + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hT1 : finrank ℂ (𝟙_ (BimodCatB ℂ ↥P) ⟶ inducedBimod N) = 1 :=
    inducedBimod.finrank_unit_hom S.E_mem S.E_mul_left S.E_mul_right S.c S.cs S.c_sum S.cs_sum
      S.irreducible_N S.c_index hr0
  have hTd : d (inducedBimod N) = δ + 1 := by
    have hB : IsRightDualBasis (A := ↥P) P le_rfl (Y := inducedModule N)
        (fun j => inducedBimod.tmul N (S.c j) 1)
        (fun j => inducedBimod.coord S.E_mul_right (S.cs j)) :=
      ⟨fun j a t => inducedBimod.coord_smul_right S.E_mul_right _ a t,
        fun t => inducedBimod.sum_coord S.E_mem S.E_mul_right S.c S.cs S.c_sum t⟩
    have h := hB.hasRightRank (TensorPowerSucc.traceRestrict P S.tr)
    have e : ∑ j, TensorPowerSucc.traceRestrict P S.tr
        (inducedBimod.coord S.E_mul_right (S.cs j) (inducedBimod.tmul N (S.c j) 1)) =
        ((δ + 1 : ℝ) : ℂ) := by
      calc _ = ∑ j, S.tr ((S.c j * S.cs j : ↥P) : B) := Finset.sum_congr rfl fun j _ => by
            rw [inducedBimod.coord_tmul_one, TensorPowerSucc.traceRestrict_apply, S.tr_E,
              Subalgebra.coe_mul, Subalgebra.coe_mul, S.tr_mul_comm]
        _ = ((δ + 1 : ℝ) : ℂ) := by
            rw [← map_sum, ← AddSubmonoidClass.coe_finsetSum, S.c_index, Subalgebra.coe_smul,
              map_smul, OneMemClass.coe_one, S.tr_one, smul_eq_mul, mul_one]
    rw [e] at h
    show rightRank (TensorPowerSucc.traceRestrict P S.tr) (inducedBimod N) = δ + 1
    rw [rightRank_eq hτ h, Complex.ofReal_re]
  -- the complements
  obtain ⟨g, hg, ⟨eg⟩, hg1, hgd⟩ := hK.exists_complement hM hM1
  obtain ⟨τ, ht, ⟨et⟩, ht1, htd⟩ := hK.exists_complement hT hT1
  rw [hMd] at hgd
  rw [hTd] at htd
  have hgd' : d g = 1 := by rw [hgd]; norm_num
  have htd' : d τ = δ := by rw [htd]; ring
  have hU : 𝟙 (𝟙_ (BimodCatB ℂ ↥P)) ≠ 0 := fun h => by
    have : Subsingleton (𝟙_ (BimodCatB ℂ ↥P) ⟶ 𝟙_ (BimodCatB ℂ ↥P)) :=
      ⟨fun f f' => by rw [← Category.comp_id f, ← Category.comp_id f', h, comp_zero, comp_zero]⟩
    exact zero_ne_one ((finrank_zero_of_subsingleton (R := ℂ)).symm.trans hK.finrank_end_unit)
  let sg : Retract g (overBimod S.le) :=
    ⟨biprod.inr ≫ eg.inv, eg.hom ≫ biprod.snd, by simp⟩
  let st : Retract τ (inducedBimod N) :=
    ⟨biprod.inr ≫ et.inv, et.hom ≫ biprod.snd, by simp⟩
  let uM : 𝟙_ (BimodCatB ℂ ↥P) ⟶ overBimod S.le := S.overUnit
  let vM : overBimod S.le ⟶ 𝟙_ (BimodCatB ℂ ↥P) := S.overCounit
  have hsg : sg.r ≫ sg.i = 𝟙 _ - (1 : ℂ)⁻¹ • (vM ≫ uM) :=
    snd_comp_inr_eq_sub eg uM vM one_ne_zero
      (S.overUnit_comp_overCounit.trans (one_smul ℂ _).symm) hU hM1
      (by rw [hK.finrank_comm hMev hK.prop_unit]; exact hM1)
  rw [inv_one, one_smul] at hsg
  let uT : 𝟙_ (BimodCatB ℂ ↥P) ⟶ inducedBimod N :=
    inducedBimod.ofUnit S.E_mem S.c S.cs S.c_sum S.cs_sum
  let vT : inducedBimod N ⟶ 𝟙_ (BimodCatB ℂ ↥P) := inducedBimod.toUnit
  have huvT : uT ≫ vT = ((δ + 1 : ℝ) : ℂ) • 𝟙 _ := by
    let u' : regularBimod ℂ ↥P ⟶ inducedModule N :=
      inducedBimod.ofUnit S.E_mem S.c S.cs S.c_sum S.cs_sum
    let v' : inducedModule N ⟶ regularBimod ℂ ↥P := inducedBimod.toUnit
    show u' ≫ v' = ((δ + 1 : ℝ) : ℂ) • 𝟙 (regularBimod ℂ ↥P)
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ ↥P).surjective a
    have ha : regularBimod.equiv ℂ ↥P a =
        (a ⊗ₜ[ℂ] (1 : (↥P)ᵐᵒᵖ)) • regularBimod.equiv ℂ ↥P 1 := by
      rw [regularBimod.smul_equiv]
      simp
    have h1 : v'.hom (u'.hom (regularBimod.equiv ℂ ↥P 1)) =
        ((δ + 1 : ℝ) : ℂ) • regularBimod.equiv ℂ ↥P 1 := by
      rw [inducedBimod.ofUnit_one, inducedBimod.omega, map_sum]
      simp only [v', inducedBimod.toUnit_tmul]
      rw [← map_sum, S.c_index]
      apply (regularBimod.equiv ℂ ↥P).symm.injective
      rw [regularBimod.equiv_symm_base_smul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    show v'.hom (u'.hom _) = ((δ + 1 : ℝ) : ℂ) • regularBimod.equiv ℂ ↥P a
    rw [ha, map_smul, map_smul, h1, smul_comm]
  have hst : st.r ≫ st.i = 𝟙 _ - ((δ + 1 : ℝ) : ℂ)⁻¹ • (vT ≫ uT) :=
    snd_comp_inr_eq_sub et uT vT hr0 huvT hU hT1
      (by rw [hK.finrank_comm hTev hK.prop_unit]; exact hT1)
  have hgg := hK.nonempty_tensor_self_iso_unit hg hgd'
  have hmul : finrank ℂ (τ ⊗ τ ⟶ τ) ≠ 0 := by
    have hne := inducedBimod.exists_complement_mul S.E_mem S.E_mul_left S.E_mul_right S.c S.cs
      S.c_sum S.cs_sum S.E_one S.c_index hr0 (R := τ.toModuleCat)
      (by exact_mod_cast (by linarith : δ + 1 ≠ 1)) (by exact_mod_cast (by linarith : δ + 1 ≠ 2))
      st.i st.r hst
    intro h0
    have := hK.finite (hK.prop_tensor ht.prop ht.prop) ht.prop
    have hs : Subsingleton (τ ⊗ τ ⟶ τ) := finrank_zero_iff.1 h0
    exact hne (@Subsingleton.elim (τ ⊗ τ ⟶ τ) hs _ 0)
  refine ⟨g, τ,
    { hK with
      selfAdjoint_g := hg
      selfAdjoint_tau := ht
      exactPairing_g := S.nonempty_exactPairing_g sg (congrArg
        (fun f : overBimod S.le ⟶ overBimod S.le =>
          @ModuleCat.Hom.hom _ _ (overBimod S.le).toModuleCat (overBimod S.le).toModuleCat f) hsg)
      exactPairing_tau := S.nonempty_exactPairing_tau st (congrArg
        (fun f : inducedBimod N ⟶ inducedBimod N =>
          @ModuleCat.Hom.hom _ _ (inducedModule N) (inducedModule N) f) hst)
      iso_unit_g := ⟨eg⟩
      iso_unit_tau := ⟨et⟩
      g_tensor_g := hgg
      tau_tensor_tau := hK.nonempty_tensor_self_iso_unit_biprod ht (by linarith)
        (by linarith) (by rw [htd']; exact hgold) ht1 hmul
      dim_g := hgd'
      dim_tau := htd'
      finrank_end_g := hK.finrank_end_eq_one hg (hK.not_isZero hg.prop (by linarith))
        (by linarith)
      finrank_end_tau := hK.finrank_end_eq_one ht (hK.not_isZero ht.prop (by linarith))
        (by linarith)
      finrank_unit_hom_g := hg1
      finrank_unit_hom_tau := ht1
      generated := ?_ }⟩
  have h₁ := summandOfPowers_isMonoidal (g ⊞ τ)
  have h₂ := summandOfPowers_isClosedUnderFiniteProducts (g ⊞ τ)
  have h₃ := summandOfPowers_isStableUnderRetracts (g ⊞ τ)
  have hbi : ∀ {X Y : BimodCatB ℂ ↥P}, SummandOfPowers (g ⊞ τ) X → SummandOfPowers (g ⊞ τ) Y →
      SummandOfPowers (g ⊞ τ) (X ⊞ Y) := fun {X Y} hX hY =>
    (SummandOfPowers (g ⊞ τ)).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY
  have hone : SummandOfPowers (g ⊞ τ) (𝟙_ (BimodCatB ℂ ↥P)) := summandOfPowers_pow _ 0
  have hsg' : SummandOfPowers (g ⊞ τ) (overBimod S.le) :=
    h₃.of_retract (Retract.ofIso eg) (hbi hone (h₃.of_retract
      ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩ (summandOfPowers_self _)))
  have hst' : SummandOfPowers (g ⊞ τ) (inducedBimod N) :=
    h₃.of_retract (Retract.ofIso et) (hbi hone (h₃.of_retract
      ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩ (summandOfPowers_self _)))
  obtain ⟨rB⟩ := nonempty_inclusionBimodule_retract S.le S.e_comm S.span_eq
    (((hMev.tensor hTev).tensor hMev).isSemisimpleModule_of_tensorPowerSucc
      fun j => (S.schur j).1)
  intro X hX
  exact hX _ h₁ h₂ h₃
    (h₃.of_retract rB (summandOfPowers_tensor _ (summandOfPowers_tensor _ hsg' hst') hsg'))

end FarTopology.Subfactor
