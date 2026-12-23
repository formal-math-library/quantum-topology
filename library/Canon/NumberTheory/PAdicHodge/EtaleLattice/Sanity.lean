import Canon.Lemmas.ComplementaryLemmas.PAdicHodge.ConstantExtension
import Canon.Lemmas.ComplementaryLemmas.PAdicHodge.TameTower
import Canon.NumberTheory.PAdicHodge.EtaleLattice
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite

universe w w' u v

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace EtaleLatticeSanity

variable (p : ℕ) [Fact p.Prime]

/-- `p` is a nonzero non-unit of `ℤ_p`. -/
theorem padicInt_p_ne_zero_not_isUnit : (p : ℤ_[p]) ≠ 0 ∧ ¬IsUnit (p : ℤ_[p]) := by
  refine ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero, fun h => ?_⟩
  rw [PadicInt.isUnit_iff, PadicInt.norm_p, inv_eq_one] at h
  exact (Fact.out : p.Prime).one_lt.ne' (by exact_mod_cast h)

/-- The point site: `X_ét` for `X` a point. -/
abbrev Pt : Type := Discrete PUnit.{1}

instance : HasExt.{1} (Sheaf (⊥ : GrothendieckTopology Pt) (ModuleCat.{0} ℤ_[p])) :=
  HasExt.standard _

/-- Degenerate level: `ℤ_p/p^0 = 0`. -/
theorem subsingleton_modPowSystem_zero :
    Subsingleton ((PadicInt.modPowSystem.{w} p).obj (op 0)) := by
  have : Subsingleton (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 0}) :=
    Ideal.Quotient.subsingleton_iff.mpr (by simp)
  change Subsingleton (ULift.{w} (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 0}))
  infer_instance

/-- Level `k + 1` is `ℤ/p^{k+1}`: `p^k` does not kill the class of `1`. -/
theorem pow_smul_one_ne_zero (k : ℕ) :
    (p : ℤ_[p]) ^ k • (ULift.up (Submodule.Quotient.mk (1 : ℤ_[p])) :
      (PadicInt.modPowSystem.{w} p).obj (op (k + 1))) ≠ 0 := by
  intro h
  have h2 : (p : ℤ_[p]) ^ k • (Submodule.Quotient.mk (1 : ℤ_[p]) :
      ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (k + 1)}) = 0 := congrArg ULift.down h
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
    Ideal.mem_span_singleton] at h2
  have := (pow_dvd_pow_iff (padicInt_p_ne_zero_not_isUnit p).1
    (padicInt_p_ne_zero_not_isUnit p).2).mp h2
  omega

section Site

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J (ModuleCat.{w} ℤ_[p])] [HasExt.{w'} (Sheaf J (ModuleCat.{w} ℤ_[p]))]

/-- The reduction `ℤ_p → ℤ/p^n`. -/
def reduction (n : ℕ) :
    ModuleCat.of ℤ_[p] (ULift.{w} ℤ_[p]) ⟶ (PadicInt.modPowSystem.{w} p).obj (op n) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    (Ideal.span {(p : ℤ_[p]) ^ n}).mkQ ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- The class of `1` in `H^0(X_ét, ℤ/p^n)`. -/
def unitClass (n : ℕ) :
    Ext ((constantSheaf J (ModuleCat.{w} ℤ_[p])).obj (ModuleCat.of ℤ_[p] (ULift.{w} ℤ_[p])))
      ((constantSheaf J _).obj ((PadicInt.modPowSystem.{w} p).obj (op n))) 0 :=
  Ext.mk₀ ((constantSheaf J _).map (reduction p n))

/-- Elements of `H^i(X_ét, ℤ_p)` are compatible families: `x_{n+1} ↦ x_n` under
`ℤ/p^{n+1} → ℤ/p^n`. -/
theorem comp_transition_of_mem (i : ℕ) {x} (hx : x ∈ Sheaf.padicCohomology J p i) (n : ℕ) :
    (x (n + 1)).comp (Ext.mk₀ ((constantSheaf J _).map
      ((PadicInt.modPowSystem.{w} p).map (homOfLE (Nat.le_add_right n 1)).op))) (add_zero i) =
      x n := by
  rw [Sheaf.padicCohomology, Submodule.mem_iInf] at hx
  exact hx n

/-- On every site the unit class `(1 mod p^n)_n` lies in `H^0(X_ét, ℤ_p)`. -/
theorem unitClass_mem : unitClass p J ∈ Sheaf.padicCohomology J p 0 := by
  have key : ∀ n : ℕ, reduction p (n + 1) ≫
      (PadicInt.modPowSystem.{w} p).map (homOfLE (Nat.le_add_right n 1)).op = reduction p n :=
    fun n => ModuleCat.hom_ext (LinearMap.ext fun ⟨x⟩ => congrArg ULift.up (Submodule.factor_mk
      (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (p : ℤ_[p]) (Nat.le_add_right n 1)))
      x))
  rw [Sheaf.padicCohomology, Submodule.mem_iInf]
  intro n
  rw [LinearMap.mem_eqLocus]
  change (unitClass p J (n + 1)).comp _ (add_zero 0) = unitClass p J n
  rw [unitClass, unitClass, Ext.mk₀_comp_mk₀, ← Functor.map_comp, key]

end Site

/-- On the point, the unit class of `H^0(pt, ℤ_p)` is not torsion: `a • 1 ≠ 0` for `a ≠ 0`. -/
theorem smul_unitClass_ne_zero (a : ℤ_[p]) (ha : a ≠ 0) :
    a • (⟨unitClass p (⊥ : GrothendieckTopology Pt), unitClass_mem p _⟩ :
      Sheaf.padicCohomology (⊥ : GrothendieckTopology Pt) p 0) ≠ 0 := by
  intro h
  have hn := congrArg
    (fun x : Sheaf.padicCohomology (⊥ : GrothendieckTopology Pt) p 0 => x.1 (a.valuation + 1)) h
  simp only [Submodule.coe_smul, Pi.smul_apply, Submodule.coe_zero, Pi.zero_apply] at hn
  rw [unitClass, Ext.smul_eq_comp_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff, Linear.comp_smul,
    Category.comp_id] at hn
  set g := (Functor.const Ptᵒᵖ).map (reduction.{0} p (a.valuation + 1)) with hg
  have h3 : a • sheafifyMap (⊥ : GrothendieckTopology Pt) g = 0 := by
    have := congrArg (fun f => f.hom) hn
    exact this
  have := isIso_toSheafify (⊥ : GrothendieckTopology Pt)
    (Presheaf.isSheaf_bot ((Functor.const Ptᵒᵖ).obj
      ((PadicInt.modPowSystem.{0} p).obj (op (a.valuation + 1)))))
  have h4 : (a • g) ≫ toSheafify (⊥ : GrothendieckTopology Pt) _ = 0 ≫ toSheafify _ _ := by
    rw [Linear.smul_comp, toSheafify_naturality, ← Linear.comp_smul, h3, comp_zero, zero_comp]
  have h5 : a • g = 0 := (cancel_mono _).mp h4
  have h6 : a • reduction.{0} p (a.valuation + 1) = 0 := by
    have := NatTrans.congr_app h5 (op (Discrete.mk PUnit.unit))
    simpa only [Functor.const_obj_obj, hg, NatTrans.app_smul, Functor.const_map_app,
      zero_app] using this
  have h7 : a • (Submodule.Quotient.mk (1 : ℤ_[p]) :
      ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ (a.valuation + 1)}) = 0 := by
    have := congrArg ULift.down
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h6) (ULift.up (1 : ℤ_[p])))
    exact this
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero,
    PadicInt.mem_span_pow_iff_le_valuation a ha] at h7
  omega

/-- `T = H^i(X_ét, ℤ_p)/(torsion)` is torsion-free, on every site and in every degree. -/
theorem isTorsionFree_padicCohomologyModTorsion {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J (ModuleCat.{w} ℤ_[p])]
    [HasExt.{w'} (Sheaf J (ModuleCat.{w} ℤ_[p]))] (i : ℕ) :
    Module.IsTorsionFree ℤ_[p] (Sheaf.padicCohomologyModTorsion J p i) :=
  inferInstance

/-- For `X` a point, `T = H^0(pt, ℤ_p)/(torsion)` is nonzero: the unit class survives. -/
theorem mk_unitClass_ne_zero :
    (Submodule.Quotient.mk ⟨unitClass p (⊥ : GrothendieckTopology Pt), unitClass_mem p _⟩ :
      Sheaf.padicCohomologyModTorsion (⊥ : GrothendieckTopology Pt) p 0) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  rintro ⟨⟨a, ha⟩, h⟩
  exact smul_unitClass_ne_zero p a (nonZeroDivisors.ne_zero ha) h

section APF

open IntermediateField

variable (A : Type*) {K L : Type*} [CommRing A] [IsLocalRing A] [Field K] [Field L] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L]

/-- Every finite extension is arithmetically profinite (no infinite ramification is required). -/
theorem isArithmeticallyProfinite_of_finiteDimensional (E : IntermediateField K L)
    [FiniteDimensional K E] [IsNormalClosure K E (normalClosure K E L)] :
    E.IsArithmeticallyProfinite A :=
  fun _ => isOpen_discrete _

/-- The trivial extension `ℚ_p/ℚ_p` (`A = ℤ_p`) is arithmetically profinite. -/
theorem isArithmeticallyProfinite_bot_padic :
    (⊥ : IntermediateField ℚ_[p] ℚ_[p]).IsArithmeticallyProfinite ℤ_[p] :=
  isArithmeticallyProfinite_of_finiteDimensional _ _

private theorem isOpen_sup_iff_of_eq {E M : IntermediateField K L} (h : M = E) (hE : E ≤ M)
    (v : ℝ) : IsOpen ((InfiniteGalois.upperRamificationGroup A K M v ⊔
      (restrict hE).fixingSubgroup : Subgroup Gal(M/K)) : Set Gal(M/K)) ↔
        IsOpen (InfiniteGalois.upperRamificationGroup A K E v : Set Gal(E/K)) := by
  subst h
  have hr : restrict hE = ⊤ := eq_top_iff.mpr fun x _ => (mem_restrict hE x).mpr x.2
  rw [hr, fixingSubgroup_top, sup_bot_eq]

/-- A Galois extension `E/K` is arithmetically profinite when its upper ramification groups are
open. -/
theorem isArithmeticallyProfinite_iff_of_normal (E : IntermediateField K L) [Normal K E]
    [IsNormalClosure K E (normalClosure K E L)] :
    E.IsArithmeticallyProfinite A ↔
      ∀ v : ℝ, IsOpen (InfiniteGalois.upperRamificationGroup A K E v : Set Gal(E/K)) :=
  forall_congr' fun v => isOpen_sup_iff_of_eq A (normalClosure_of_normal E) _ v

/-- The extension of `ℚ(t)` by all `t ^ q`, `q ∈ ℚ`, is arithmetically profinite, although the upper
ramification groups of its Galois closure are not open: the closure contains all roots of unity. -/
theorem isArithmeticallyProfinite_rootField :
    ComplementaryLemmas.ConstantExtension.rootField.IsArithmeticallyProfinite ℚ :=
  ComplementaryLemmas.ConstantExtension.isOpen_sup

/-- Non-instance: if some upper ramification group of the Galois closure of `E` fixes `E`, and `E/K`
is infinite, then `E/K` is not arithmetically profinite. -/
theorem not_isArithmeticallyProfinite_of_le [IsGalois K L] (E : IntermediateField K L) (v : ℝ)
    (hv : InfiniteGalois.upperRamificationGroup A K (normalClosure K E L) v ≤
      (restrict E.le_normalClosure).fixingSubgroup)
    (hE : ¬FiniteDimensional K E) : ¬E.IsArithmeticallyProfinite A := by
  intro h
  have ho := h v
  rw [sup_eq_right.mpr hv] at ho
  have := (InfiniteGalois.isOpen_iff_finite _).mp ho
  exact hE (LinearEquiv.finiteDimensional (restrictAlgEquiv E.le_normalClosure).symm.toLinearEquiv)

/-- Non-instance: if `Gal(M/K)` is infinite (`M` the Galois closure of `E`) and some upper
ramification group is trivial, `E/K` is not arithmetically profinite. -/
theorem not_isArithmeticallyProfinite_of_eq_bot [IsGalois K L] (E : IntermediateField K L) (v : ℝ)
    (hv : InfiniteGalois.upperRamificationGroup A K (normalClosure K E L) v = ⊥)
    [Infinite (normalClosure K E L ≃ₐ[K] normalClosure K E L)] :
    ¬E.IsArithmeticallyProfinite A :=
  not_isArithmeticallyProfinite_of_le A E v (hv.trans_le bot_le) fun _ =>
    not_finite (normalClosure K E L ≃ₐ[K] normalClosure K E L)

/-- The infinite tamely ramified extension `ℚ_2(2 ^ (1/3), 2 ^ (1/9), …)` of `ℚ_2` is not
arithmetically profinite. -/
theorem not_isArithmeticallyProfinite_tameTower :
    ¬ComplementaryLemmas.TameTower.rootField.IsArithmeticallyProfinite ℤ_[2] :=
  not_isArithmeticallyProfinite_of_le _ _ 1 ComplementaryLemmas.TameTower.upperRamificationGroup_le
    ComplementaryLemmas.TameTower.not_finiteDimensional

end APF

end EtaleLatticeSanity
