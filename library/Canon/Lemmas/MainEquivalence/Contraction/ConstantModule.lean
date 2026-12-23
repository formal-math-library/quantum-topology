import Canon.Lemmas.LanglandsStatement.Semipurity.FrameExt
import Canon.Lemmas.MainEquivalence.Contraction.PositiveCoordinates
import Canon.Lemmas.MainEquivalence.Contraction.TopClass

/-!
# The constant module along some directions of a frame

Let `D` be a ring with a differential frame. The quotient of `D` by the left ideal of the lifts of
some directions is the module of functions that are constant along these directions, with
coefficients in the operators in the others. Its extensions by `D` are the quotient of `D` by the
right ideal of the same lifts, in one degree.

## Main definitions

* `DifferentialFrame.constantModule`: the quotient by the left ideal.

## Main results

* `DifferentialFrame.isRegularFamily_mkQ`: the lifts are a regular family.
* `DifferentialFrame.exists_ext_constantModule`: the extensions.
-/

noncomputable section

open CategoryTheory Limits Abelian CochainComplex MvPolynomial Semipurity

open scoped ModuleCat

universe w t u

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {N : ℕ} (Φ : DifferentialFrame R D N)

/-- Right multiplications by lifts of distinct directions are a regular family. -/
theorem rightMul_regular {ι : Type*} (σ : ι ↪ Fin N) (s : Set ι) {j : ι} (hj : j ∉ s) {a : D}
    (ha : (rightMul Φ (σ j)).hom a ∈ ⨆ i : s, LinearMap.range (rightMul Φ (σ i)).hom) :
    a ∈ ⨆ i : s, LinearMap.range (rightMul Φ (σ i)).hom := by
  obtain ⟨p, rfl⟩ := Φ.nf.surjective a
  rw [rightMul_apply, ← Φ.nf_mul_X, mem_iSup_range_rightMul Φ (fun i : s => σ i),
    mem_ideal_span_X_image] at ha
  rw [mem_iSup_range_rightMul Φ (fun i : s => σ i), mem_ideal_span_X_image]
  intro α hα
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := ha (α + Finsupp.single (σ j) 1) (by
    rw [mem_support_iff, coeff_mul_X]
    exact mem_support_iff.1 hα)
  refine ⟨_, ⟨i, rfl⟩, ?_⟩
  have hij : σ i ≠ σ j := fun h => hj (σ.injective h ▸ i.2)
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, add_zero] at hi

theorem isRegularFamily_mkQ {n : ℕ} (σ : Fin n ↪ Fin N) :
    IsRegularFamily (fun i => (rightMul Φ (σ i)).hom)
      (⨆ i, LinearMap.range (rightMul Φ (σ i)).hom).mkQ :=
  ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _, fun j _ ha =>
    Φ.rightMul_regular σ {i | i < j} (lt_irrefl j) ha⟩

variable (k : Type t) [Field k] [Algebra k D] [HasExt.{u} (ModuleCat.{u} D)]

/-- In terms of the values of extensions of degree `0`, precompositions with right multiplications
are right multiplications for the transposed frame. -/
theorem mem_iSup_range_extPrecomp {ι : Type*} (σ : ι → Fin N)
    {γ : Ext.{u} (ModuleCat.of D D) (ModuleCat.of D D) 0} :
    γ ∈ (⨆ i, LinearMap.range (extPrecomp k (rightMul Φ (σ i)) (ModuleCat.of D D) 0)) ↔
      MulOpposite.op (extOperatorsEquiv k (ModuleCat.of D D) γ) ∈
        ⨆ i, LinearMap.range (rightMul Φ.transpose (σ i)).hom := by
  constructor
  · intro h
    induction h using Submodule.iSup_induction' with
    | mem i γ h =>
      obtain ⟨β, rfl⟩ := h
      rw [extOperatorsEquiv_rightMul]
      exact Submodule.mem_iSup_of_mem i ⟨MulOpposite.op (-extOperatorsEquiv k _ β),
        congrArg MulOpposite.op (neg_mul_neg _ _)⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  · suffices ∀ a : Dᵐᵒᵖ, a ∈ (⨆ i, LinearMap.range (rightMul Φ.transpose (σ i)).hom) →
        (extOperatorsEquiv k (ModuleCat.of D D)).symm a.unop ∈
          ⨆ i, LinearMap.range (extPrecomp k (rightMul Φ (σ i)) (ModuleCat.of D D) 0) from
      fun h => by simpa using this _ h
    intro a h
    induction h using Submodule.iSup_induction' with
    | mem i a h =>
      obtain ⟨b, rfl⟩ := h
      refine Submodule.mem_iSup_of_mem i ⟨(extOperatorsEquiv k _).symm (-b.unop), ?_⟩
      rw [LinearEquiv.eq_symm_apply, extOperatorsEquiv_rightMul, LinearEquiv.apply_symm_apply]
      exact (neg_mul_comm _ _).symm
    | zero => rw [MulOpposite.unop_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [MulOpposite.unop_add, map_add]; exact add_mem ha hb

/-- Right multiplications by lifts act regularly on the maps into the operators. -/
theorem isRegularFamily_extPrecomp {n : ℕ} (σ : Fin n ↪ Fin N) :
    IsRegularFamily (fun i => extPrecomp k (rightMul Φ (σ i)) (ModuleCat.of D D) 0)
      (⨆ i, LinearMap.range (extPrecomp k (rightMul Φ (σ i)) (ModuleCat.of D D) 0)).mkQ :=
  ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _, fun j γ h => by
    rw [Φ.mem_iSup_range_extPrecomp k (fun i : {i // i < j} => σ i)] at h ⊢
    rw [extOperatorsEquiv_rightMul] at h
    refine Φ.transpose.rightMul_regular σ {i | i < j} (lt_irrefl j) (neg_mem_iff.1 ?_)
    rwa [show -(rightMul Φ.transpose (σ j)).hom
      (MulOpposite.op (extOperatorsEquiv k (ModuleCat.of D D) γ)) =
        MulOpposite.op (Φ.op (σ j) • extOperatorsEquiv k (ModuleCat.of D D) γ) from
      congrArg MulOpposite.op ((congrArg Neg.neg (neg_mul _ _)).trans (neg_neg _))]⟩

/-- The module of operators modulo the lifts of some directions. -/
abbrev constantModule {n : ℕ} (σ : Fin n ↪ Fin N) : ModuleCat.{u} D :=
  ModuleCat.of D (D ⧸ ⨆ i, LinearMap.range (rightMul Φ (σ i)).hom)

include k in
/-- Extensions of the constant module by the operators are classes of operators modulo the right
ideal of the lifts. -/
theorem exists_ext_constantModule {n : ℕ} (σ : Fin n ↪ Fin N) :
    ∃ Λ : D →+ Ext.{u} (Φ.constantModule σ) (ModuleCat.of D D) n, Function.Surjective Λ ∧
      (∀ j b, Λ (Φ.op (σ j) * b) = 0) ∧
      (∀ a b, (Λ a).comp (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op b))) (add_zero n) =
        Λ (a * b)) ∧
      ∀ i, i ≠ n → Subsingleton (Ext.{u} (Φ.constantModule σ) (ModuleCat.of D D) i) := by
  have : Projective (ModuleCat.of D D) :=
    (IsProjective.iff_projective (R := D) D).1 inferInstance
  obtain ⟨ω, hω₀, hω⟩ := exists_topClass k n (fun i => rightMul Φ (σ i))
    (fun i l => rightMul_comm Φ _ _) (ModuleCat.ofHom (Submodule.mkQ _)) (Φ.isRegularFamily_mkQ σ)
  obtain ⟨h₁, h₂⟩ := hω (ModuleCat.of D D) 0 (fun i hi => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      exact subsingleton_of_forall_eq 0 Ext.eq_zero_of_projective) _
    (Φ.isRegularFamily_extPrecomp k σ) n (add_zero n)
  have hc (α β : D) : (ω.comp (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op α)))
      (add_zero n)).comp (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op β))) (add_zero n) =
        ω.comp (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op (α * β)))) (add_zero n) := by
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, MulOpposite.op_mul,
      FilteredAlgebra.rightScalar_mul]
  refine ⟨AddMonoidHom.mk' (fun a => ω.comp
    (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op a))) (add_zero n)) fun a b => ?_,
    fun γ => ?_, fun j b => ?_, hc, h₁⟩
  · rw [MulOpposite.op_add, FilteredAlgebra.rightScalar_add, Ext.mk₀_add, Ext.comp_add]
  · obtain ⟨β, hβ⟩ := h₂ γ
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 β
    refine ⟨f.hom (1 : D), (congrArg (fun g => ω.comp (Ext.mk₀ g) (add_zero n)) ?_).trans hβ⟩
    exact ModuleCat.hom_ext (LinearMap.ext_ring (one_mul _))
  · refine (hc _ _).symm.trans ((congrArg (fun e => Ext.comp e _ (add_zero n)) (hω₀ j)).trans ?_)
    exact Ext.zero_comp _ _ _ _ _

end DifferentialFrame

end
