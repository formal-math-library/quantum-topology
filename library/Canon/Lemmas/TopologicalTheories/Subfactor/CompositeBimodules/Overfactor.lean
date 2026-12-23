import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.DimensionClass
import Canon.Lemmas.TopologicalTheories.Subfactor.CompositeBimodules.Induced

/-!
# Two bimodules inside a basic construction

Let `P` be a subalgebra of a complex algebra `B` with a map `F : B → P` of bimodules over `P`.
A subalgebra `Mm ⊇ P` with a map `EM : B → Mm` through which `F` factors is a retract of the
bimodule `B` over `P` and its own dual. For a subalgebra `N` of `P` and an element `e` of `B`
that commutes with `N`, satisfies `e x e = E (x) e` on `P` and `F e = q⁻¹`, the bimodule
`P ⊗_N P` is a retract of `B` by `[x ⊗ y] ↦ x e y`. When the products `x e y` with `x`, `y` in
`Mm` span `B`, the bimodule `B` is a retract of `(Mm ⊗ (P ⊗_N P)) ⊗ Mm`.

## Main definitions

* `FarTopology.Subfactor.overBimod`: an algebra between `P` and `B` as a bimodule over `P`.

## Main results

* `FarTopology.Subfactor.nonempty_inducedBimod_retract`: the two retracts of `B`.
* `FarTopology.Subfactor.overBimod.nonempty_exactPairing`
* `FarTopology.Subfactor.nonempty_inclusionBimodule_retract`: generation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite Module
open Subfactor ModuleCat.Algebra

universe u

namespace FarTopology.Subfactor

variable {B : Type u} [Ring B] [Algebra ℂ B] {P Mm : Subalgebra ℂ B} (hPM : P ≤ Mm)

/-- An algebra `Mm` between `P` and `B` as a bimodule over `P`. -/
noncomputable abbrev overBimod : BimodCatB ℂ ↥P :=
  algBimod (Subalgebra.inclusion hPM) (Subalgebra.inclusion hPM)

namespace overBimod

/-- The identification of `Mm` with the bimodule. -/
noncomputable def equiv : ↥Mm ≃+ (overBimod hPM).toModuleCat :=
  algBimod.equiv (Subalgebra.inclusion hPM) (Subalgebra.inclusion hPM)

/-- The two actions of `P` on `Mm` are the products in `B`. -/
theorem coe_equiv_symm_smul (a : ↥P) (b : (↥P)ᵐᵒᵖ) (x : (overBimod hPM).toModuleCat) :
    ((((equiv hPM).symm ((a ⊗ₜ[ℂ] b) • x)) : ↥Mm) : B) =
      (a : B) * ((equiv hPM).symm x : ↥Mm) * ((b.unop : ↥P) : B) :=
  congrArg Subtype.val (algBimod.equiv_symm_smul _ _ a b x)

/-- The inclusion in `B`. -/
noncomputable def incl : (overBimod hPM).toModuleCat ⟶ (inclusionBimodule P).toModuleCat :=
  bimodTensor.homOfPure (k := ℂ) (A := ↥P) (B := ↥P)
    ((inclusionBimodule.equiv P).toAddMonoidHom.comp
      (Mm.subtype.toAddMonoidHom.comp (equiv hPM).symm.toAddMonoidHom))
    fun a b x => by
      show inclusionBimodule.equiv P ((((equiv hPM).symm ((a ⊗ₜ[ℂ] b) • x)) : ↥Mm) : B) =
        (a ⊗ₜ[ℂ] b) • inclusionBimodule.equiv P (((equiv hPM).symm x : ↥Mm) : B)
      rw [coe_equiv_symm_smul, inclusionBimodule.smul_equiv]

/-- The inclusion takes an element of `Mm` to itself in `B`. -/
theorem incl_equiv (x : ↥Mm) :
    (incl hPM).hom (equiv hPM x) = inclusionBimodule.equiv P (x : B) :=
  congrArg (fun z : ↥Mm => inclusionBimodule.equiv P (z : B)) ((equiv hPM).symm_apply_apply x)

variable {EM : B →ₗ[ℂ] B} (hEMM : ∀ x, EM x ∈ Mm) (hEMl : ∀ a ∈ Mm, ∀ x, EM (a * x) = a * EM x)
  (hEMr : ∀ a ∈ Mm, ∀ x, EM (x * a) = EM x * a)

include hPM hEMl hEMr in
/-- The projection on `Mm`. -/
noncomputable def proj : (inclusionBimodule P).toModuleCat ⟶ (overBimod hPM).toModuleCat :=
  bimodTensor.homOfPure (k := ℂ) (A := ↥P) (B := ↥P)
    (AddMonoidHom.mk'
      (fun x => equiv hPM ⟨EM ((inclusionBimodule.equiv P).symm x), hEMM _⟩)
      fun x y => by
        rw [← map_add]
        exact congrArg _ (Subtype.ext (by simp)))
    fun a b x => by
      apply (equiv hPM).symm.injective
      refine Subtype.ext ?_
      show ((((equiv hPM).symm (equiv hPM _)) : ↥Mm) : B) =
        (((equiv hPM).symm ((a ⊗ₜ[ℂ] b) • equiv hPM _) : ↥Mm) : B)
      rw [AddEquiv.symm_apply_apply, coe_equiv_symm_smul, AddEquiv.symm_apply_apply]
      show EM _ = _ * EM _ * _
      rw [inclusionBimodule.equiv_symm_smul, hEMr _ (hPM b.unop.2), hEMl _ (hPM a.2)]

/-- The projection takes `z` to `EM z`. -/
theorem proj_equiv (z : B) :
    (proj hPM hEMM hEMl hEMr).hom (inclusionBimodule.equiv P z) = equiv hPM ⟨EM z, hEMM z⟩ := by
  show equiv hPM ⟨EM ((inclusionBimodule.equiv P).symm (inclusionBimodule.equiv P z)), hEMM _⟩ = _
  simp only [AddEquiv.symm_apply_apply]

variable (hEM1 : ∀ x ∈ Mm, EM x = x)

include hEMM hEMl hEMr hEM1 in
/-- The bimodule `Mm` is a retract of `B`. -/
noncomputable def retract : Retract (overBimod hPM) (inclusionBimodule P) where
  i := incl hPM
  r := proj hPM hEMM hEMl hEMr
  retract := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := (equiv hPM).surjective x
    show (proj hPM hEMM hEMl hEMr).hom ((incl hPM).hom (equiv hPM x)) = equiv hPM x
    rw [incl_equiv, proj_equiv]
    exact congrArg _ (Subtype.ext (hEM1 _ x.2)))

variable {F : B →ₗ[ℂ] B} (hFP : ∀ x, F x ∈ P) (hFl : ∀ a ∈ P, ∀ x, F (a * x) = a * F x)
  (hFr : ∀ a ∈ P, ∀ x, F (x * a) = F x * a) (hFM : ∀ x, F (EM x) = F x)
  {ι : Type*} [Fintype ι] (b bs : ι → B) (hb : ∀ x, ∑ j, b j * F (bs j * x) = x)
  (hbs : ∀ x, ∑ j, F (x * b j) * bs j = x)

include hEMM hEMl hEMr hEM1 hFP hFl hFr hFM hb hbs in
/-- The bimodule `Mm` is its own dual. -/
theorem nonempty_exactPairing : Nonempty (ExactPairing (overBimod hPM) (overBimod hPM)) := by
  let : ExactPairing (inclusionBimodule P) (inclusionBimodule P) :=
    subalgebraBimod.exactPairing P hFP hFl hFr b bs hb hbs
  refine nonempty_exactPairing_of_retract (retract hPM hEMM hEMl hEMr hEM1) ?_
  refine bimodTensor.hom_ext (A := ↥P) (B := ↥P) (C := ↥P) fun x y => ?_
  obtain ⟨x, rfl⟩ := (inclusionBimodule.equiv P).surjective x
  obtain ⟨y, rfl⟩ := (inclusionBimodule.equiv P).surjective y
  let φ : (inclusionBimodule P).toModuleCat ⟶ (inclusionBimodule P).toModuleCat :=
    proj hPM hEMM hEMl hEMr ≫ incl hPM
  have hφ : ∀ z, φ.hom (inclusionBimodule.equiv P z) = inclusionBimodule.equiv P (EM z) :=
    fun z => (congrArg (incl hPM).hom (proj_equiv hPM hEMM hEMl hEMr z)).trans (incl_equiv hPM _)
  show (subalgebraBimod.evaluation P hFP hFl hFr).hom
      ((bimodTensor.map φ (𝟙 (inclusionBimodule P).toModuleCat)).hom (bimodTensor.tmul _ _)) =
    (subalgebraBimod.evaluation P hFP hFl hFr).hom
      ((bimodTensor.map (𝟙 (inclusionBimodule P).toModuleCat) φ).hom (bimodTensor.tmul _ _))
  rw [bimodTensor.map_tmul, bimodTensor.map_tmul, hφ, hφ]
  refine (subalgebraBimod.evaluation_tmul P hFP hFl hFr (EM x) y).trans
    (Eq.trans ?_ (subalgebraBimod.evaluation_tmul P hFP hFl hFr x (EM y)).symm)
  refine congrArg _ (Subtype.ext ?_)
  show F (EM x * y) = F (x * EM y)
  rw [← hFM (EM x * y), hEMl _ (hEMM x), ← hEMr _ (hEMM y), hFM]

variable (tr : B →ₗ[ℂ] ℂ) (htrF : ∀ x, tr (F x) = tr x) {κ : Type*} [Fintype κ] (m ms : κ → ↥Mm)
  (hm : ∀ x ∈ Mm, ∑ k, (m k : B) * F ((ms k : B) * x) = x) {s : ℂ}
  (hms : ∑ k, (m k : B) * (ms k : B) = s • (1 : B)) (htr : ∀ x y, tr (x * y) = tr (y * x))
  (htr1 : tr 1 = 1)

include hFP hFr htrF hm hms htr htr1 in
/-- The rank of `Mm` is the index of `P` in it. -/
theorem hasRightRank : HasRightRank (A := ↥P) P le_rfl (TensorPowerSucc.traceRestrict P tr)
    (overBimod hPM).toModuleCat s := by
  let φ : κ → (overBimod hPM).toModuleCat →+ ↥P := fun k => AddMonoidHom.mk'
    (fun x => (⟨F ((ms k : B) * ((equiv hPM).symm x : ↥Mm)), hFP _⟩ : ↥P))
    fun x y => Subtype.ext (by simp [mul_add])
  have hB : IsRightDualBasis (A := ↥P) P le_rfl (fun k => equiv hPM (m k)) φ := by
    refine ⟨fun k a x => Subtype.ext ?_, fun x => ?_⟩
    · show F ((ms k : B) * (((equiv hPM).symm (_ • x) : ↥Mm) : B)) = F _ * (a : B)
      rw [coe_equiv_symm_smul, OneMemClass.coe_one, one_mul, unop_op, ← mul_assoc]
      exact hFr _ a.2 _
    · obtain ⟨x, rfl⟩ := (equiv hPM).surjective x
      apply (equiv hPM).symm.injective
      refine Subtype.ext ?_
      rw [map_sum, AddSubmonoidClass.coe_finsetSum, AddEquiv.symm_apply_apply]
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hm x x.2)
      rw [coe_equiv_symm_smul, OneMemClass.coe_one, one_mul, unop_op, AddEquiv.symm_apply_apply]
      show (m k : B) * F ((ms k : B) * (((equiv hPM).symm (equiv hPM x) : ↥Mm) : B)) = _
      rw [AddEquiv.symm_apply_apply]
  have h := hB.hasRightRank (TensorPowerSucc.traceRestrict P tr)
  have e : ∑ k, TensorPowerSucc.traceRestrict P tr (φ k (equiv hPM (m k))) = s := by
    calc _ = ∑ k, tr ((m k : B) * (ms k : B)) := Finset.sum_congr rfl fun k _ => by
          rw [TensorPowerSucc.traceRestrict_apply]
          show tr (F ((ms k : B) * (((equiv hPM).symm (equiv hPM (m k)) : ↥Mm) : B))) = _
          rw [AddEquiv.symm_apply_apply, htrF, htr]
      _ = s := by rw [← map_sum, hms, map_smul, htr1, smul_eq_mul, mul_one]
  rwa [e] at h

variable (hirr : ∀ x ∈ Mm, (∀ a ∈ P, a * x = x * a) → ∃ w : ℂ, x = w • (1 : B))

include hirr in
/-- The maps from the unit bimodule to `Mm` form a line. -/
theorem finrank_unit_hom [Nontrivial B] :
    finrank ℂ (𝟙_ (BimodCatB ℂ ↥P) ⟶ overBimod hPM) = 1 := by
  have h1 : ∀ a : ↥P, (a ⊗ₜ[ℂ] (1 : (↥P)ᵐᵒᵖ)) • equiv hPM 1 =
      ((1 : ↥P) ⊗ₜ[ℂ] op a) • equiv hPM 1 := fun a => by
    apply (equiv hPM).symm.injective
    refine Subtype.ext ?_
    rw [coe_equiv_symm_smul, coe_equiv_symm_smul]
    simp
  let u : regularBimod ℂ ↥P ⟶ (overBimod hPM).toModuleCat := centralHom (equiv hPM 1) h1
  have hu : u.hom (regularBimod.equiv ℂ ↥P 1) = equiv hPM 1 := centralHom_one _ _
  refine (finrank_eq_one_iff_of_nonzero' u fun h => ?_).2 fun f => ?_
  · have h2 : equiv hPM 1 = 0 := hu.symm.trans (congrArg
      (fun g : regularBimod ℂ ↥P ⟶ (overBimod hPM).toModuleCat =>
        g.hom (regularBimod.equiv ℂ ↥P 1)) h)
    rw [AddEquiv.map_eq_zero_iff] at h2
    exact one_ne_zero (congrArg Subtype.val h2)
  · let f' : regularBimod ℂ ↥P ⟶ (overBimod hPM).toModuleCat := f
    let z : ↥Mm := (equiv hPM).symm (f'.hom (regularBimod.equiv ℂ ↥P 1))
    obtain ⟨w, hw⟩ := hirr z z.2 fun a ha => by
      have h2 : (((⟨a, ha⟩ : ↥P) ⊗ₜ[ℂ] (1 : (↥P)ᵐᵒᵖ)) •
          f'.hom (regularBimod.equiv ℂ ↥P 1)) = ((1 : ↥P) ⊗ₜ[ℂ] op (⟨a, ha⟩ : ↥P)) •
          f'.hom (regularBimod.equiv ℂ ↥P 1) := by
        rw [← map_smul f'.hom, ← map_smul f'.hom, regularBimod.smul_equiv,
          regularBimod.smul_equiv]
        simp
      have h3 := congrArg (fun v => (((equiv hPM).symm v : ↥Mm) : B)) h2
      simp only [coe_equiv_symm_smul] at h3
      simpa [z] using h3
    refine ⟨w, ?_⟩
    have hz : f'.hom (regularBimod.equiv ℂ ↥P 1) = w • equiv hPM 1 := by
      rw [← AddEquiv.apply_symm_apply (equiv hPM) (f'.hom (regularBimod.equiv ℂ ↥P 1))]
      exact (congrArg (equiv hPM) (show z = w • 1 from Subtype.ext hw)).trans
        (algBimod.equiv_base_smul _ _ w 1)
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    obtain ⟨a, rfl⟩ := (regularBimod.equiv ℂ ↥P).surjective a
    show w • u.hom (regularBimod.equiv ℂ ↥P a) = f'.hom (regularBimod.equiv ℂ ↥P a)
    rw [show regularBimod.equiv ℂ ↥P a = (a ⊗ₜ[ℂ] (1 : (↥P)ᵐᵒᵖ)) • regularBimod.equiv ℂ ↥P 1 by
      rw [regularBimod.smul_equiv]; simp, map_smul, map_smul, hz, hu, smul_comm]

end overBimod

section Induced

variable {N : Subalgebra ℂ ↥P} {E : ↥P →ₗ[ℂ] ↥P} (hEN : ∀ x, E x ∈ N)
  {ι : Type*} [Fintype ι] (c cs : ι → ↥P) (hb : ∀ x, ∑ j, c j * E (cs j * x) = x)
  (hbs : ∀ x, ∑ j, E (x * c j) * cs j = x) {e : B}
  (heN : ∀ n ∈ N, (n : B) * e = e * (n : B))

/-- The biadditive map `(x, y) ↦ x e y`. -/
noncomputable def inducedInclAux (e : B) :
    ↥P →+ ↥P →+ (inclusionBimodule P).toModuleCat :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
      (fun y : ↥P => inclusionBimodule.equiv P ((x : B) * e * (y : B)))
      fun y y' => by rw [Subalgebra.coe_add, mul_add, map_add])
    fun x x' => AddMonoidHom.ext fun y => by simp [add_mul]

/-- The value of `inducedInclAux` on a pair. -/
theorem inducedInclAux_apply (x y : ↥P) :
    inducedInclAux e x y = inclusionBimodule.equiv P ((x : B) * e * (y : B)) := rfl

include heN in
/-- The map `(x, y) ↦ x e y` is balanced over `N`, as `e` commutes with `N`. -/
theorem inducedInclAux_balanced (x n : ↥P) (hn : n ∈ N) (y : ↥P) :
    inducedInclAux e (x * n) y = inducedInclAux e x (n * y) := by
  rw [inducedInclAux_apply, inducedInclAux_apply, Subalgebra.coe_mul, Subalgebra.coe_mul,
    mul_assoc (x : B), heN n hn]
  simp only [mul_assoc]

include heN in
/-- The lift of `(x, y) ↦ x e y` commutes with the two actions of `P`. -/
theorem inducedInclAux_linear (a : ↥P) (b : (↥P)ᵐᵒᵖ) (t : inducedModule N) :
    inducedBimod.lift N (inducedInclAux e) (inducedInclAux_balanced heN) ((a ⊗ₜ[ℂ] b) • t) =
      (a ⊗ₜ[ℂ] b) • inducedBimod.lift N (inducedInclAux e) (inducedInclAux_balanced heN) t := by
  induction t using inducedBimod.induction with
  | h x y =>
    rw [inducedBimod.smul_tmul, inducedBimod.lift_tmul, inducedBimod.lift_tmul,
      inducedInclAux_apply, inducedInclAux_apply, inclusionBimodule.smul_equiv]
    simp [mul_assoc]
  | hadd s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

/-- The map `[x ⊗ y] ↦ x e y`. -/
noncomputable def inducedIncl :
    inducedModule N ⟶ (inclusionBimodule P).toModuleCat :=
  bimodTensor.homOfPure (k := ℂ) (A := ↥P) (B := ↥P) (X := inducedModule N)
    (Z := (inclusionBimodule P).toModuleCat)
    (inducedBimod.lift N (inducedInclAux e) (inducedInclAux_balanced heN))
    (inducedInclAux_linear heN)

/-- `inducedIncl` takes `[x ⊗ y]` to `x e y`. -/
theorem inducedIncl_tmul (x y : ↥P) :
    (inducedIncl heN).hom (inducedBimod.tmul N x y) =
      inclusionBimodule.equiv P ((x : B) * e * (y : B)) :=
  inducedBimod.lift_tmul N _ (inducedInclAux_balanced heN) x y

variable {F : B →ₗ[ℂ] B} (hFP : ∀ x, F x ∈ P) (hFl : ∀ a ∈ P, ∀ x, F (a * x) = a * F x)
  (hFr : ∀ a ∈ P, ∀ x, F (x * a) = F x * a) {q : ℂ} (hq : q ≠ 0) (hFe : F e = q⁻¹ • (1 : B))
  (hexe : ∀ x : ↥P, e * (x : B) * e = (E x : B) * e)

include hEN hb hbs heN hFP hFl hFr hq hFe hexe in
/-- The bimodule `P ⊗_N P` is a retract of `B`. -/
theorem nonempty_inducedBimod_retract :
    Nonempty (Retract (inducedBimod N) (inclusionBimodule P)) := by
  let G : ι → B → ↥P := fun k z => q • ⟨F (e * ((cs k : B) * z)), hFP _⟩
  have hG : ∀ k z, (G k z : B) = q • F (e * ((cs k : B) * z)) := fun k z => rfl
  have hGl : ∀ (a : ↥P) (z : B), ∑ k, inducedBimod.tmul N (c k) (G k ((a : B) * z)) =
      ∑ l, inducedBimod.tmul N (a * c l) (G l z) := fun a z => by
    have h1 : ∀ k, G k ((a : B) * z) = ∑ l, E (cs k * (a * c l)) * G l z := fun k => by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum, hG]
      simp only [Subalgebra.coe_mul, hG, mul_smul_comm, ← Finset.smul_sum]
      congr 1
      have h2 : (cs k : B) * ((a : B) * z) =
          ∑ l, (E (cs k * (a * c l)) : B) * ((cs l : B) * z) := by
        have h3 := congrArg (fun v : ↥P => (v : B) * z) (hbs (cs k * a))
        simp only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul] at h3
        rw [← mul_assoc, ← h3]
        exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc (cs k) a, mul_assoc]
      rw [h2, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_assoc, ← heN _ (hEN _), mul_assoc, hFl _ (E _).2]
    simp only [h1, inducedBimod.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_congr rfl fun k _ => inducedBimod.tmul_mul_mem N (c k) (G l z) (hEN _),
      ← inducedBimod.sum_tmul, hb]
  have hGr : ∀ k (z : B) (a : ↥P), G k (z * (a : B)) = G k z * a := fun k z a => by
    refine Subtype.ext ?_
    rw [Subalgebra.coe_mul, hG, hG, ← mul_assoc (cs k : B), ← mul_assoc, hFr _ a.2,
      smul_mul_assoc]
  let u : (inclusionBimodule P).toModuleCat ⟶ inducedModule N :=
    bimodTensor.homOfPure (k := ℂ) (A := ↥P) (B := ↥P)
      (AddMonoidHom.mk'
        (fun v => ∑ k, inducedBimod.tmul N (c k) (G k ((inclusionBimodule.equiv P).symm v)))
        fun v v' => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← inducedBimod.tmul_add]
          refine congrArg _ (Subtype.ext ?_)
          simp only [Subalgebra.coe_add, hG, map_add, mul_add, smul_add])
      fun a b v => by
        simp only [AddMonoidHom.mk'_apply]
        rw [inclusionBimodule.equiv_symm_smul, Finset.smul_sum]
        simp only [hGr, inducedBimod.smul_tmul]
        have h4 := congrArg (fun t => ((1 : ↥P) ⊗ₜ[ℂ] op b.unop) • t)
          (hGl a ((inclusionBimodule.equiv P).symm v))
        simp only [Finset.smul_sum, inducedBimod.smul_tmul, one_mul, unop_op] at h4
        exact h4
  refine ⟨⟨inducedIncl heN, u, ModuleCat.hom_ext (LinearMap.ext fun t => ?_)⟩⟩
  show u.hom ((inducedIncl heN).hom t) = t
  induction t using inducedBimod.induction with
  | h x y =>
    rw [inducedIncl_tmul]
    show ∑ k, inducedBimod.tmul N (c k)
      (G k ((inclusionBimodule.equiv P).symm (inclusionBimodule.equiv P _))) = _
    conv_rhs => rw [← hb x, inducedBimod.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inducedBimod.tmul_mul_mem N _ _ (hEN _)]
    refine congrArg _ (Subtype.ext ?_)
    have h5 : e * ((cs k : B) * ((x : B) * e * (y : B))) = (E (cs k * x) : B) * (e * (y : B)) := by
      rw [← mul_assoc ((E (cs k * x)) : B), ← hexe, Subalgebra.coe_mul]
      simp only [mul_assoc]
    rw [AddEquiv.symm_apply_apply, hG, h5, hFl _ (E _).2, hFr _ y.2, hFe, Subalgebra.coe_mul,
      smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, mul_inv_cancel₀ hq, one_smul]
  | hadd s t hs ht => rw [map_add, map_add, hs, ht]

end Induced

section Generation

variable {N : Subalgebra ℂ ↥P} {e : B} (heN : ∀ n ∈ N, (n : B) * e = e * (n : B))

/-- An epimorphism out of a semisimple bimodule has a section. -/
theorem nonempty_retract_of_surjective {R : Type u} [Ring R] {Z W : ModuleCat.{u} R}
    [IsSemisimpleModule R Z] (f : Z ⟶ W) (hf : Function.Surjective f.hom) :
    Nonempty (Retract W Z) := by
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker f.hom)
  let g : W →ₗ[R] Z := C.subtype ∘ₗ (Submodule.quotientEquivOfIsCompl _ C hC).toLinearMap ∘ₗ
    (f.hom.quotKerEquivOfSurjective hf).symm.toLinearMap
  refine ⟨⟨ModuleCat.ofHom g, f, ModuleCat.hom_ext (LinearMap.ext fun w => ?_)⟩⟩
  show f.hom (g w) = w
  obtain ⟨v, rfl⟩ := (f.hom.quotKerEquivOfSurjective hf).surjective w
  obtain ⟨x, rfl⟩ := (Submodule.quotientEquivOfIsCompl _ C hC).symm.surjective v
  simp [g]

include heN in
/-- **Generation.** When the products `x e y` with `x`, `y` in `Mm` span `B` and
`(Mm ⊗ (P ⊗_N P)) ⊗ Mm` is semisimple, the bimodule `B` is a retract of it. -/
theorem nonempty_inclusionBimodule_retract
    (hspan : ∀ z : B, z ∈ Submodule.span ℂ {w : B | ∃ x ∈ Mm, ∃ y ∈ Mm, w = x * e * y})
    (hss : IsSemisimpleModule (↥P ⊗[ℂ] (↥P)ᵐᵒᵖ)
      ((overBimod hPM ⊗ inducedBimod N) ⊗ overBimod hPM).toModuleCat) :
    Nonempty (Retract (inclusionBimodule P)
      ((overBimod hPM ⊗ inducedBimod N) ⊗ overBimod hPM)) := by
  let X₀ := (overBimod hPM).toModuleCat
  let T₁ := bimodTensor (A := ↥P) (B := ↥P) (C := ↥P) X₀ (inducedModule N)
  let T := bimodTensor (A := ↥P) (B := ↥P) (C := ↥P) T₁ X₀
  let BB := (inclusionBimodule P).toModuleCat
  let μ : bimodTensor (A := ↥P) (B := ↥P) (C := ↥P) BB BB ⟶ BB := inclusionBimodule.mul P
  have hμ : ∀ x y : B, μ.hom (bimodTensor.tmul (inclusionBimodule.equiv P x)
      (inclusionBimodule.equiv P y)) = inclusionBimodule.equiv P (x * y) :=
    fun x y => inclusionBimodule.mul_tmul P x y
  let Ψ : T ⟶ BB := bimodTensor.map
    (bimodTensor.map (overBimod.incl hPM) (inducedIncl heN) ≫ μ) (overBimod.incl hPM) ≫ μ
  have hgen : ∀ x ∈ Mm, ∀ y ∈ Mm,
      inclusionBimodule.equiv P (x * e * y) ∈ Set.range Ψ.hom := fun x hx y hy => by
    refine ⟨bimodTensor.tmul (bimodTensor.tmul (overBimod.equiv hPM ⟨x, hx⟩)
      (inducedBimod.tmul N 1 1)) (overBimod.equiv hPM ⟨y, hy⟩), ?_⟩
    have h1 : (bimodTensor.map (overBimod.incl hPM) (inducedIncl heN) ≫ μ).hom
        (bimodTensor.tmul (overBimod.equiv hPM ⟨x, hx⟩) (inducedBimod.tmul N 1 1)) =
        inclusionBimodule.equiv P (x * e) := by
      refine (congrArg μ.hom (bimodTensor.map_tmul _ _ _ _)).trans ?_
      rw [overBimod.incl_equiv, inducedIncl_tmul, hμ]
      simp
    refine (congrArg μ.hom (bimodTensor.map_tmul _ _ _ _)).trans ?_
    rw [h1, overBimod.incl_equiv, hμ]
  have hall : ∀ z : B, inclusionBimodule.equiv P z ∈ Set.range Ψ.hom := fun z => by
    induction hspan z using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      exact hgen x hx y hy
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add v w _ _ hv hw =>
      obtain ⟨v', hv'⟩ := hv
      obtain ⟨w', hw'⟩ := hw
      exact ⟨v' + w', by rw [map_add, map_add, hv', hw']⟩
    | smul a v _ hv =>
      obtain ⟨v', hv'⟩ := hv
      exact ⟨a • v', by
        rw [LinearMap.map_smul_of_tower, hv', inclusionBimodule.base_smul_equiv]⟩
  have hsurj : Function.Surjective Ψ.hom := fun v => by
    obtain ⟨z, rfl⟩ := (inclusionBimodule.equiv P).surjective v
    exact hall z
  have : IsSemisimpleModule (↥P ⊗[ℂ] (↥P)ᵐᵒᵖ) T := hss
  obtain ⟨r⟩ := nonempty_retract_of_surjective Ψ hsurj
  exact ⟨⟨r.i, r.r, r.retract⟩⟩

end Generation

end FarTopology.Subfactor
