import Canon.Lemmas.ComplementaryLemmas.Clifford.ParityExamples
import Canon.Lemmas.ComplementaryLemmas.Clifford.SpinModule
import Canon.Lemmas.ComplementaryLemmas.Clifford.TateParity
import Canon.LinearAlgebra.TateVectorSpace.LagrangianTriple
import Canon.LinearAlgebra.TateVectorSpace.Orthogonal.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

open Module TensorProduct CliffordAlgebra QuadraticForm

namespace LagrangianTripleSanity

instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `ℂ` is an automorphic base field. -/
theorem isAutomorphicBaseField_complex : IsAutomorphicBaseField ℂ :=
  Or.inr ⟨RingEquiv.refl ℂ⟩

/-- The algebraic closure of `𝔽₂` is an automorphic base field. -/
theorem isAutomorphicBaseField_algebraicClosure :
    IsAutomorphicBaseField (AlgebraicClosure (ZMod 2)) :=
  Or.inl ⟨ZMod 2, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `ℚ` is not an automorphic base field (it is not algebraically closed). -/
theorem not_isAutomorphicBaseField_rat : ¬ IsAutomorphicBaseField ℚ := by
  have key : ¬ IsAlgClosed ℚ := fun h => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℚ)
    nlinarith [mul_self_nonneg z]
  intro h
  rcases h with ⟨K, _, _, _, h⟩ | h
  · exact key h.isAlgClosed
  · obtain ⟨e⟩ := h
    exact key (IsAlgClosed.of_ringEquiv ℂ ℚ e.symm)

/-- `det ℚ` is odd: its odd part is everything. -/
theorem detGrading_rat_one : Module.detGrading ℚ ℚ 1 = ⊤ := by
  unfold Module.detGrading
  rw [if_pos (by rw [Module.finrank_self]; decide)]

/-- `det ℚ` is odd: its even part is zero. -/
theorem detGrading_rat_zero : Module.detGrading ℚ ℚ 0 = ⊥ := by
  unfold Module.detGrading
  rw [if_neg (by rw [Module.finrank_self]; decide)]

/-- `det ℚ²` is even. -/
theorem detGrading_rat_prod_zero : Module.detGrading ℚ (ℚ × ℚ) 0 = ⊤ := by
  unfold Module.detGrading
  rw [if_pos (by rw [Module.finrank_prod, Module.finrank_self]; decide)]

/-- For `(w, w') = 3 w w'` on `ℚ`, `detPairing (1 ⊗ 1) = det((1, 1)) = 3`. -/
theorem detPairing_rat :
    (3 • LinearMap.mul ℚ ℚ : LinearMap.BilinForm ℚ ℚ).detPairing
      (exteriorPower.ιMulti ℚ (finrank ℚ ℚ) (fun _ => 1) ⊗ₜ
        exteriorPower.ιMulti ℚ (finrank ℚ ℚ) (fun _ => 1)) = 3 := by
  have : Subsingleton (Fin (finrank ℚ ℚ)) := by rw [Module.finrank_self]; infer_instance
  simp only [LinearMap.BilinForm.detPairing, TensorProduct.lift.tmul, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
  rw [Matrix.det_eq_elem_of_subsingleton _ ⟨0, by simp⟩]
  simp only [Matrix.of_apply, Function.comp_apply, LinearMap.smul_apply, LinearMap.mul_apply']
  norm_num

/-- The hyperbolic symmetric form `(v, w) = v₁ w₂ + v₂ w₁` on `ℚ²`. -/
noncomputable def hypB : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) +
    (LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ)

/-- `detPairing` on `(e ∧ f) ⊗ (e ∧ f)` for the hyperbolic form is `det !![0, 1; 1, 0] = -1`. -/
theorem detPairing_hyperbolic (v : Fin (finrank ℚ (ℚ × ℚ)) → ℚ × ℚ)
    (hv : ∀ i, v i = if (i : ℕ) = 0 then ((1 : ℚ), (0 : ℚ)) else ((0 : ℚ), (1 : ℚ))) :
    hypB.detPairing (exteriorPower.ιMulti ℚ _ v ⊗ₜ exteriorPower.ιMulti ℚ _ v) = -1 := by
  have h2 : 2 = finrank ℚ (ℚ × ℚ) := by rw [Module.finrank_prod, Module.finrank_self]
  simp only [LinearMap.BilinForm.detPairing, TensorProduct.lift.tmul, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.pairingDual_ιMulti_ιMulti]
  rw [← Matrix.det_submatrix_equiv_self (finCongr h2), Matrix.det_fin_two]
  simp [hv, hypB]

/-- The hyperbolic plane `hyp (x, y) = x y`. -/
noncomputable def hyp : QuadraticForm ℚ (ℚ × ℚ) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))

theorem hyp_apply (v : ℚ × ℚ) : hyp v = v.1 * v.2 := rfl

theorem hyp_polar (v w : ℚ × ℚ) : QuadraticMap.polar hyp v w = v.1 * w.2 + w.1 * v.2 := by
  simp only [QuadraticMap.polar, hyp_apply, Prod.fst_add, Prod.snd_add]; ring

/-- `ρ(x, y) = !![0, x; y, 0]`. -/
noncomputable def rhoLin : ℚ × ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun v := !![0, v.1; v.2, 0]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c v := by ext i j; fin_cases i <;> fin_cases j <;> simp

theorem rhoLin_sq (v : ℚ × ℚ) : rhoLin v * rhoLin v = algebraMap ℚ _ (hyp v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoLin, hyp_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply,
      mul_comm]

/-- The representation `ρ : Cl(hyp) → M₂(ℚ)`. -/
noncomputable def rho : CliffordAlgebra hyp →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  CliffordAlgebra.lift hyp ⟨rhoLin, rhoLin_sq⟩

theorem rho_ι (v : ℚ × ℚ) : rho (ι hyp v) = !![0, v.1; v.2, 0] :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- The line `ℚ e`. -/
abbrev Le : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {((1 : ℚ), (0 : ℚ))}

/-- The line `ℚ f`. -/
abbrev Lf : Submodule ℚ (ℚ × ℚ) := Submodule.span ℚ {((0 : ℚ), (1 : ℚ))}

theorem mem_Le {x : ℚ × ℚ} : x ∈ Le ↔ x.2 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨x.1, by ext <;> simp [h]⟩

theorem mem_Lf {x : ℚ × ℚ} : x ∈ Lf ↔ x.1 = 0 := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · intro h; exact ⟨x.2, by ext <;> simp [h]⟩

/-- The axis `ℚ e` is Lagrangian in the hyperbolic plane. -/
theorem isLagrangian_Le : hyp.IsLagrangian Le := by
  refine And.intro (fun x hx => by rw [hyp_apply, mem_Le.1 hx, mul_zero]) ?_
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_Le]
  constructor
  · intro h
    have h' : QuadraticMap.polar hyp ((1 : ℚ), (0 : ℚ)) x = 0 :=
      h _ (Submodule.mem_span_singleton_self _)
    rw [hyp_polar] at h'
    simpa using h'
  · intro hx n hn
    show QuadraticMap.polar hyp n x = 0
    rw [hyp_polar, hx, mem_Le.1 hn]; ring

/-- The axis `ℚ f` is Lagrangian in the hyperbolic plane. -/
theorem isLagrangian_Lf : hyp.IsLagrangian Lf := by
  refine And.intro (fun x hx => by rw [hyp_apply, mem_Lf.1 hx, zero_mul]) ?_
  ext x
  rw [LinearMap.BilinForm.mem_orthogonal_iff, mem_Lf]
  constructor
  · intro h
    have h' : QuadraticMap.polar hyp ((0 : ℚ), (1 : ℚ)) x = 0 :=
      h _ (Submodule.mem_span_singleton_self _)
    rw [hyp_polar] at h'
    simpa using h'
  · intro hx n hn
    show QuadraticMap.polar hyp n x = 0
    rw [hyp_polar, hx, mem_Lf.1 hn]; ring

/-- The zero subspace is isotropic but not Lagrangian (not maximal). -/
theorem not_isLagrangian_bot : ¬ hyp.IsLagrangian ⊥ := by
  intro h
  have hm : ((1 : ℚ), (0 : ℚ)) ∈ LinearMap.BilinForm.orthogonal hyp.polarBilin ⊥ :=
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => by
      rw [(Submodule.mem_bot ℚ).1 hn]; show hyp.polarBilin 0 _ = 0; simp
  rw [h.2, Submodule.mem_bot] at hm
  simp at hm

/-- The diagonal `ℚ (1, 1)` is not Lagrangian (not isotropic). -/
theorem not_isLagrangian_diagonal :
    ¬ hyp.IsLagrangian (Submodule.span ℚ {((1 : ℚ), (1 : ℚ))}) := by
  intro h
  have := h.1 _ (Submodule.mem_span_singleton_self _)
  rw [hyp_apply] at this
  norm_num at this

theorem hyp_nondegenerate : hyp.polarBilin.Nondegenerate := by
  show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h1 := hx ((1 : ℚ), (0 : ℚ))
    have h2 := hx ((0 : ℚ), (1 : ℚ))
    simp only [QuadraticMap.polarBilin_apply_apply, hyp_polar] at h1 h2
    exact Prod.ext (by simpa using h2) (by simpa using h1)
  · have h1 := hy ((1 : ℚ), (0 : ℚ))
    have h2 := hy ((0 : ℚ), (1 : ℚ))
    simp only [QuadraticMap.polarBilin_apply_apply, hyp_polar] at h1 h2
    exact Prod.ext (by simpa using h2) (by simpa using h1)

/-- The coordinate axes of the hyperbolic plane form a Lagrangian triple. -/
theorem exists_hyperbolic_triple :
    ∃ T : LagrangianTriple ℚ (ℚ × ℚ), T.form = hyp ∧ T.plus = Le ∧ T.minus = Lf :=
  ⟨⟨hyp, hyp_nondegenerate, Le, Lf, isLagrangian_Le, isLagrangian_Lf⟩, rfl, rfl, rfl⟩

/-- A Lagrangian triple on `ℚ²` never has the zero form (non-degeneracy is required). -/
theorem form_ne_zero (T : LagrangianTriple ℚ (ℚ × ℚ)) : T.form ≠ 0 := by
  intro h
  obtain ⟨hl, -⟩ := T.nondegenerate
  have := hl ((1 : ℚ), (0 : ℚ)) fun y => by rw [h]; simp [QuadraticMap.polar]
  simp at this

/-- The transversal hyperbolic triple `(ℚ²; ℚ e, ℚ f)`. -/
noncomputable abbrev Ttr : LagrangianTriple ℚ (ℚ × ℚ) :=
  ⟨hyp, hyp_nondegenerate, Le, Lf, isLagrangian_Le, isLagrangian_Lf⟩

/-- The coincident hyperbolic triple `(ℚ²; ℚ e, ℚ e)`. -/
noncomputable abbrev Tco : LagrangianTriple ℚ (ℚ × ℚ) :=
  ⟨hyp, hyp_nondegenerate, Le, Le, isLagrangian_Le, isLagrangian_Le⟩

/-- The zero triple. -/
noncomputable def Tzero : LagrangianTriple ℚ PUnit.{1} where
  form := 0
  nondegenerate := by
    show LinearMap.SeparatingLeft _ ∧ LinearMap.SeparatingRight _
    exact ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  plus := ⊥
  minus := ⊥
  isLagrangian_plus := And.intro (fun _ _ => by simp)
    (eq_bot_iff.2 fun _ _ => (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _))
  isLagrangian_minus := And.intro (fun _ _ => by simp)
    (eq_bot_iff.2 fun _ _ => (Submodule.mem_bot ℚ).2 (Subsingleton.elim _ _))

theorem mem_orthogonal_bot {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) (x : V) : x ∈ LinearMap.BilinForm.orthogonal Q.polarBilin ⊥ :=
  LinearMap.BilinForm.mem_orthogonal_iff.2 fun n hn => by
    rw [(Submodule.mem_bot k).1 hn]; show Q.polarBilin 0 x = 0; simp

/-- The subquotient of the transversal triple at `Λ = L₊` is zero (`L₊^⊥ = L₊`). -/
theorem subquotientSpace_transversal_subsingleton : Subsingleton (Ttr.SubquotientSpace Le) := by
  refine ⟨fun x y => Submodule.Quotient.induction_on _ x fun a =>
    Submodule.Quotient.induction_on _ y fun b => ?_⟩
  rw [Submodule.Quotient.eq]
  exact Submodule.sub_mem _ (isLagrangian_Le.2.le a.2) (isLagrangian_Le.2.le b.2)

/-- At `Λ = 0` the induced form is the form itself: `Q̃[e + f] = 1`. -/
theorem subquotientForm_bot :
    Ttr.subquotientForm ⊥ bot_le
      (Submodule.Quotient.mk ⟨((1 : ℚ), (1 : ℚ)), mem_orthogonal_bot hyp _⟩) = 1 := by
  show hyp ((1 : ℚ), (1 : ℚ)) = 1
  rw [hyp_apply]; norm_num

/-- `L₊/L₊ = 0`: the subquotient of `L₊` at `Λ = L₊` vanishes. -/
theorem subquotientOf_plus_plus {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (T : LagrangianTriple ℚ V) : T.subquotientOf T.plus T.plus = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hx

/-- At `Λ = 0`, the image of `L₊` is non-zero. -/
theorem subquotientOf_bot_plus_ne_bot : Ttr.subquotientOf ⊥ Ttr.plus ≠ ⊥ := by
  intro hb
  have hm : Submodule.mkQ _ (⟨((1 : ℚ), (0 : ℚ)), mem_orthogonal_bot hyp _⟩ :
      ↥(LinearMap.BilinForm.orthogonal Ttr.form.polarBilin ⊥)) ∈ Ttr.subquotientOf ⊥ Ttr.plus :=
    Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
  rw [hb, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.mem_bot] at hm
  simp at hm

/-- Every Lagrangian triple has an identity morphism in `𝒯` (at `Λ = 0`). -/
theorem exists_subquotientHom_self {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (T : LagrangianTriple ℚ V) :
    ∃ f : T.SubquotientHom T, f.lattice = ⊥ := by
  have htop : LinearMap.BilinForm.orthogonal T.form.polarBilin ⊥ = ⊤ :=
    eq_top_iff.2 fun x _ => mem_orthogonal_bot T.form x
  have hbot : (⊥ : Submodule ℚ V).comap
      (LinearMap.BilinForm.orthogonal T.form.polarBilin ⊥).subtype = ⊥ := by
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  let e : V ≃ₗ[ℚ] T.SubquotientSpace ⊥ :=
    (LinearEquiv.ofTop _ htop).symm.trans (Submodule.quotEquivOfEqBot _ hbot).symm
  refine ⟨⟨⊥, bot_le, by simp, e, fun x => rfl, ?_, ?_⟩, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Submodule.mem_map.2 ⟨(LinearEquiv.ofTop _ htop).symm x, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact Submodule.mem_map.2 ⟨z, hz, rfl⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Submodule.mem_map.2 ⟨(LinearEquiv.ofTop _ htop).symm x, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact Submodule.mem_map.2 ⟨z, hz, rfl⟩

/-- The bundled hyperbolic plane has an endomorphism in `𝒯` (the identity at `Λ = 0`). -/
theorem nonempty_hom_bundled_transversal :
    Nonempty (LagrangianTripleCat.mk (ℚ × ℚ) Ttr ⟶ LagrangianTripleCat.mk (ℚ × ℚ) Ttr) :=
  ⟨(exists_subquotientHom_self Ttr).choose⟩

/-- There is no morphism from the hyperbolic plane to the zero triple. -/
theorem isEmpty_subquotientHom_zero : IsEmpty (Ttr.SubquotientHom Tzero) := by
  refine ⟨fun f => ?_⟩
  have hs : ∀ x y : Tzero.SubquotientSpace f.lattice, x = y := fun x y =>
    Submodule.Quotient.induction_on _ x fun a => Submodule.Quotient.induction_on _ y fun b =>
      congrArg Submodule.Quotient.mk (Subtype.ext (Subsingleton.elim _ _))
  have := f.equiv.injective (hs (f.equiv ((1 : ℚ), (0 : ℚ))) (f.equiv 0))
  simp at this

/-- The hyperbolic plane `(ℚ²; ℚ e, ℚ f)`, bundled as an object of the category `𝒯`.
See more: Beilinson–Drinfeld, Hitchin's integrable system, 4.2.11, unnumbered (p. 140). -/
noncomputable def hypObj : LagrangianTripleCat ℚ := ⟨ℚ × ℚ, Ttr⟩

/-- The object `hypObj` has a two-dimensional space. -/
theorem finrank_hypObj : finrank ℚ hypObj.carrier = 2 :=
  Module.finrank_prod.trans (by simp)

/-- The object `hypObj` has an endomorphism in `𝒯` (the identity at `Λ = 0`). -/
theorem nonempty_hom_hypObj : Nonempty (hypObj ⟶ hypObj) :=
  nonempty_hom_bundled_transversal

/-- `det(V; L₊, L₋)` is a line. -/
theorem finrank_det {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (T : LagrangianTriple ℚ V) : finrank ℚ T.Det = 1 := by
  simp [Module.finrank_tensorProduct, exteriorPower.finrank_eq]

/-- The frame `(e, f)` of `ℚ²`. -/
def frameEF (i : Fin (finrank ℚ (ℚ × ℚ))) : ℚ × ℚ :=
  if (i : ℕ) = 0 then ((1 : ℚ), (0 : ℚ)) else ((0 : ℚ), (1 : ℚ))

/-- The volume functional `e^* ∧ f^*` on `⋀² ℚ²`, an element of `(det V)^*`. -/
noncomputable def volDual : Dual ℚ (⋀[ℚ]^(finrank ℚ (ℚ × ℚ)) (ℚ × ℚ)) :=
  exteriorPower.pairingDual ℚ (ℚ × ℚ) _ (exteriorPower.ιMulti ℚ _
    fun i => if (i : ℕ) = 0 then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ)

theorem volDual_frameEF : volDual (exteriorPower.ιMulti ℚ _ frameEF) = 1 := by
  have h2 : 2 = finrank ℚ (ℚ × ℚ) := by rw [Module.finrank_prod, Module.finrank_self]
  rw [volDual, exteriorPower.pairingDual_ιMulti_ιMulti,
    ← Matrix.det_submatrix_equiv_self (finCongr h2), Matrix.det_fin_two]
  simp [frameEF]

/-- `e^*` on `det L₊ = ⋀¹ ℚ e`. -/
noncomputable def eStar : ⋀[ℚ]^(finrank ℚ Le) Le →ₗ[ℚ] ℚ :=
  exteriorPower.pairingDual ℚ Le _
    (exteriorPower.ιMulti ℚ _ fun _ => (LinearMap.fst ℚ ℚ ℚ).comp Le.subtype)

/-- `f^*` on `det L₋ = ⋀¹ ℚ f`. -/
noncomputable def fStar : ⋀[ℚ]^(finrank ℚ Lf) Lf →ₗ[ℚ] ℚ :=
  exteriorPower.pairingDual ℚ Lf _
    (exteriorPower.ιMulti ℚ _ fun _ => (LinearMap.snd ℚ ℚ ℚ).comp Lf.subtype)

/-- Evaluation on `det(ℚ²; ℚ e, ℚ f)`: `a ⊗ b ⊗ φ ↦ e^*(a) f^*(b) φ(e ∧ f)`, which reads the dual
factor `(det V)^*` at `e ∧ f`. -/
noncomputable def detEval : Ttr.Det →ₗ[ℚ] ℚ :=
  (TensorProduct.lid ℚ ℚ : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ) ∘ₗ TensorProduct.map
    ((TensorProduct.lid ℚ ℚ : ℚ ⊗[ℚ] ℚ →ₗ[ℚ] ℚ) ∘ₗ TensorProduct.map eStar fStar)
    (Module.Dual.eval ℚ _ (exteriorPower.ιMulti ℚ _ frameEF))

/-- The element `e ⊗ f ⊗ (e^* ∧ f^*)` of `det(ℚ²; ℚ e, ℚ f)` pairs to `1` with `e ⊗ f ⊗ (e ∧ f)`:
the dual factor is `(det V)^*`, evaluated at `e ∧ f`. -/
theorem detEval_tmul :
    detEval ((exteriorPower.ιMulti ℚ (finrank ℚ Le)
        (fun _ => (⟨((1 : ℚ), (0 : ℚ)), Submodule.mem_span_singleton_self _⟩ : Le)) ⊗ₜ
      exteriorPower.ιMulti ℚ (finrank ℚ Lf)
        (fun _ => (⟨((0 : ℚ), (1 : ℚ)), Submodule.mem_span_singleton_self _⟩ : Lf))) ⊗ₜ
        volDual) = 1 := by
  have : Unique (Fin (finrank ℚ Le)) := by rw [finrank_span_singleton (by simp)]; infer_instance
  have : Unique (Fin (finrank ℚ Lf)) := by rw [finrank_span_singleton (by simp)]; infer_instance
  simp only [detEval, LinearMap.comp_apply, TensorProduct.map_tmul, Module.Dual.eval_apply,
    volDual_frameEF, eStar, fStar, exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_unique]
  simp

/-- The vacuum of the Fock module is killed by `L`. -/
theorem fockModule_ι_smul_vacuum {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (Q : QuadraticForm k V) (L : Submodule k V) (v : V) (hv : v ∈ L) :
    ι Q v • (Submodule.Quotient.mk 1 : CliffordAlgebra.FockModule Q L) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (Set.mem_image_of_mem (ι Q) hv)

/-- The left ideal of those `c` with `ρ(c)` killing the first basis vector. -/
def killsVac : Submodule (CliffordAlgebra hyp) (CliffordAlgebra hyp) where
  carrier := {x | rho x 0 0 = 0 ∧ rho x 1 0 = 0}
  add_mem' := by rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩; simp [h1, h2, h3, h4]
  zero_mem' := by simp
  smul_mem' := by rintro c x ⟨h1, h2⟩; simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- The vacuum of the Fock module of `ℚ e` is non-zero. -/
theorem fockModule_vacuum_ne_zero :
    (Submodule.Quotient.mk 1 : CliffordAlgebra.FockModule hyp Le) ≠ 0 := by
  intro h
  rw [Submodule.Quotient.mk_eq_zero] at h
  have hle : Submodule.span (CliffordAlgebra hyp) (ι hyp '' Le) ≤ killsVac := by
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have hv' := mem_Le.1 hv
    show rho (ι hyp v) 0 0 = 0 ∧ rho (ι hyp v) 1 0 = 0
    simp [rho_ι, hv']
  obtain ⟨h0, -⟩ := hle h
  simp at h0

section SpinModule

variable {k g : Type*} [Field k] [AddCommGroup g] [Module k g] [TopologicalSpace g]
  [IsTopologicalAddGroup g] (L : {L : Submodule k g // L.IsTateLattice})

/-- The operator of a vector of `g ⊕ g^*`. -/
abbrev operator (x : g × Module.topDual k g) :
    CliffordAlgebra (M := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g) :=
  ι (M := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g) x

/-- **The spin representation is a fermionic Fock space**: irreducible, and each vector is killed by
an open subspace of `g ⊕ g^*`. -/
theorem isFermionicFockSpace_spinModule : IsFermionicFockSpace k g (SpinModule k L) :=
  ComplementaryLemmas.isFermionicFockSpace_spinModule L

/-- In `Spin(g)` at the lattice `L` the annihilation operators of `L` kill the vacuum, and so do the
creation operators of `L^⊥`. -/
theorem spinModule_annihilation {x : g} (hx : x ∈ L.1) {φ : Module.topDual k g}
    (hφ : φ ∈ L.1.topDualAnnihilator) :
    operator (x, φ) • (Submodule.Quotient.mk 1 : SpinModule k L) = 0 :=
  fockModule_ι_smul_vacuum (V := g × Module.topDual k g) _ _ _ ⟨hx, hφ⟩

/-- Creation operators have charge `1`. -/
theorem operator_inr_mem_dualProdCharge (φ : Module.topDual k g) :
    operator (0, φ) ∈ dualProdCharge k g 1 := by
  refine Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem 0
    (Submodule.mem_iSup_of_mem (by norm_num) ?_))
  rw [pow_one, pow_zero, Submodule.mul_one]
  exact LinearMap.mem_range.2 ⟨φ, rfl⟩

/-- Annihilation operators have charge `-1`. -/
theorem operator_inl_mem_dualProdCharge (x : g) : operator (x, 0) ∈ dualProdCharge k g (-1) := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 1
    (Submodule.mem_iSup_of_mem (by norm_num) ?_))
  rw [pow_one, pow_zero, Submodule.one_mul]
  exact LinearMap.mem_range.2 ⟨x, rfl⟩

/-- The vacuum of `Spin(g)` is non-zero and has charge `0`. -/
theorem spinModule_vacuum_charge :
    (Submodule.Quotient.mk 1 : SpinModule k L) ∈ spinModuleCharge k L 0 ∧
      (Submodule.Quotient.mk 1 : SpinModule k L) ≠ 0 := by
  refine ⟨Submodule.mem_map_of_mem (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem 0
    (Submodule.mem_iSup_of_mem (by norm_num) ?_))), ComplementaryLemmas.vacuum_ne_zero
      (ComplementaryLemmas.isLagrangian_prod_topDualAnnihilator L.2.1).1⟩
  rw [pow_zero, pow_zero, Submodule.one_mul]
  exact Submodule.mem_one.2 ⟨1, map_one _⟩

/-- A functional on `g` that is not zero on `L` creates a non-zero vector of charge `1`. -/
theorem spinModule_creation_charge {φ : Module.topDual k g} (hφ : φ ∉ L.1.topDualAnnihilator) :
    operator (0, φ) • (Submodule.Quotient.mk 1 : SpinModule k L) ∈ spinModuleCharge k L 1 ∧
      operator (0, φ) • (Submodule.Quotient.mk 1 : SpinModule k L) ≠ 0 := by
  refine ⟨⟨operator (0, φ), operator_inr_mem_dualProdCharge φ, ?_⟩, fun h => hφ ?_⟩
  · exact congrArg _ (mul_one _).symm
  · exact (ComplementaryLemmas.mem_of_ι_smul_vacuum (V := g × Module.topDual k g)
      (ComplementaryLemmas.isLagrangian_prod_topDualAnnihilator L.2.1) h).2

/-- For a discrete space `g` of any dimension and the lattice `0`, the operators that kill the
vacuum are the creation operators. -/
theorem ι_smul_vacuum_eq_zero_iff [DiscreteTopology g] (x : g × Module.topDual k g) :
    ι (M := g × Module.topDual k g) (Module.topDual.hyperbolicForm k g) x •
      (Submodule.Quotient.mk 1 :
        SpinModule k ⟨(⊥ : Submodule k g), isOpen_discrete _, fun _ _ => ⟨∅, bot_le⟩⟩) = 0 ↔
          x.1 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (ComplementaryLemmas.mem_of_ι_smul_vacuum (V := g × Module.topDual k g)
      (ComplementaryLemmas.isLagrangian_prod_topDualAnnihilator (isOpen_discrete _)) h).1
  · exact spinModule_annihilation _ h ((Submodule.mem_dualAnnihilator x.2.1).2 fun y hy => by
      rw [(Submodule.mem_bot k).1 hy, map_zero])

/-- Different charges of `Spin(g)` have only `0` in common. -/
theorem disjoint_spinModuleCharge [CharZero k] {m n : ℤ} (h : m ≠ n) :
    Disjoint (spinModuleCharge k L m) (spinModuleCharge k L n) :=
  ComplementaryLemmas.disjoint_spinModuleCharge L h

end SpinModule

/-- For the transversal triple, `1` is not a relation of `Pf^*`. -/
theorem one_not_mem_pfaffianRelations_transversal :
    (1 : CliffordAlgebra hyp) ∉ Ttr.pfaffianRelations := by
  intro h1
  have key : Ttr.pfaffianRelations ≤ LinearMap.ker
      ((Matrix.entryLinearMap ℚ ℚ (0 : Fin 2) (0 : Fin 2)).comp rho.toLinearMap) := by
    refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
    · rintro _ ⟨v, hv, rfl⟩ n -
      have hv' := mem_Lf.1 hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, rho_ι,
        Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hv']
    · rintro m - _ ⟨v, hv, rfl⟩
      have hv' := mem_Le.1 hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, rho_ι,
        Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hv']
  have := key h1
  simp at this

/-- The transversal triple (`L₊ ∩ L₋ = 0`, even) has `Pf^*` with non-zero even part. -/
theorem pfaffianDualGrading_transversal : Ttr.pfaffianDualGrading 0 ≠ ⊥ := by
  intro h
  have h1 : Submodule.mkQ Ttr.pfaffianRelations 1 ∈ Ttr.pfaffianDualGrading 0 :=
    Submodule.mem_map_of_mem (Submodule.one_le.1 (one_le_evenOdd_zero _))
  rw [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
  exact one_not_mem_pfaffianRelations_transversal h1

/-- The coincident triple (`L₊ ∩ L₋ = ℚ e`, odd): `1 ↦ 0` in `Pf^*`, whose odd part is non-zero. -/
theorem pfaffianDual_coincident :
    Submodule.mkQ Tco.pfaffianRelations 1 = 0 ∧ Tco.pfaffianDualGrading 1 ≠ ⊥ := by
  constructor
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have h1 : (1 : CliffordAlgebra hyp) = ι hyp ((1 : ℚ), (0 : ℚ)) * ι hyp ((0 : ℚ), (1 : ℚ)) +
        ι hyp ((0 : ℚ), (1 : ℚ)) * ι hyp ((1 : ℚ), (0 : ℚ)) := by
      rw [ι_mul_ι_add_swap, hyp_polar]; simp
    rw [h1]
    exact add_mem (Submodule.mem_sup_left (Submodule.mul_mem_mul
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)) Submodule.mem_top))
      (Submodule.mem_sup_right (Submodule.mul_mem_mul Submodule.mem_top
      (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _))))
  · intro h
    have h1 : Submodule.mkQ Tco.pfaffianRelations (ι hyp ((0 : ℚ), (1 : ℚ))) ∈
        Tco.pfaffianDualGrading 1 :=
      Submodule.mem_map_of_mem (ι_mem_evenOdd_one _ _)
    rw [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    have key : Tco.pfaffianRelations ≤ LinearMap.ker
        ((Matrix.entryLinearMap ℚ ℚ (1 : Fin 2) (0 : Fin 2)).comp rho.toLinearMap) := by
      refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
      · rintro _ ⟨v, hv, rfl⟩ n -
        have hv' := mem_Le.1 hv
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
          rho_ι, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
        simp [hv']
      · rintro m - _ ⟨v, hv, rfl⟩
        have hv' := mem_Le.1 hv
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
          rho_ι, Matrix.entryLinearMap_apply, Matrix.mul_apply, Fin.sum_univ_two]
        simp [hv']
    have := key h1
    simp [rho_ι] at this

/-- `e = ι (1, 0)` in `Cl(hyp)`. -/
noncomputable abbrev eCl : CliffordAlgebra hyp := ι hyp ((1 : ℚ), (0 : ℚ))

/-- `f = ι (0, 1)` in `Cl(hyp)`. -/
noncomputable abbrev fCl : CliffordAlgebra hyp := ι hyp ((0 : ℚ), (1 : ℚ))

theorem eCl_sq : eCl * eCl = 0 := by rw [ι_sq_scalar, hyp_apply]; simp

theorem fCl_sq : fCl * fCl = 0 := by rw [ι_sq_scalar, hyp_apply]; simp

theorem eCl_fCl_add : eCl * fCl + fCl * eCl = 1 := by
  rw [ι_mul_ι_add_swap, hyp_polar]; simp

theorem ι_hyp_eq (v : ℚ × ℚ) : ι hyp v = v.1 • eCl + v.2 • fCl := by
  rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp

theorem ι_mul_ι_hyp (a b : ℚ × ℚ) :
    ι hyp a * ι hyp b = (a.1 * b.2) • (eCl * fCl) + (a.2 * b.1) • (fCl * eCl) := by
  rw [ι_hyp_eq a, ι_hyp_eq b]
  simp only [add_mul, mul_add, smul_mul_smul_comm, eCl_sq, fCl_sq, smul_zero, zero_add, add_zero]
  exact add_comm _ _

theorem ι_mul_ι_mul_fCl_mul (a b : ℚ × ℚ) (n : CliffordAlgebra hyp) :
    ι hyp a * ι hyp b * (fCl * n) = (a.2 * b.1) • (fCl * (eCl * fCl * n)) := by
  rw [ι_mul_ι_hyp, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc eCl fCl,
    ← mul_assoc fCl fCl, fCl_sq, zero_mul, mul_zero, smul_zero, zero_add]
  simp only [mul_assoc]

theorem ι_mul_ι_mul_eCl_mul (a b : ℚ × ℚ) (n : CliffordAlgebra hyp) :
    ι hyp a * ι hyp b * (eCl * n) = (a.1 * b.2) • (eCl * (fCl * eCl * n)) := by
  rw [ι_mul_ι_hyp, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc fCl eCl,
    ← mul_assoc eCl eCl, eCl_sq, zero_mul, mul_zero, smul_zero, add_zero]
  simp only [mul_assoc]

theorem ι_of_fst_eq_zero {v : ℚ × ℚ} (h : v.1 = 0) : ι hyp v = v.2 • fCl := by
  rw [ι_hyp_eq, h, zero_smul, zero_add]

theorem ι_of_snd_eq_zero {v : ℚ × ℚ} (h : v.2 = 0) : ι hyp v = v.1 • eCl := by
  rw [ι_hyp_eq, h, zero_smul, add_zero]

theorem fCl_mul_mem_transversal (n : CliffordAlgebra hyp) :
    fCl * n ∈ Ttr.pfaffianRelations :=
  Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)) Submodule.mem_top)

theorem mul_eCl_mem_transversal (n : CliffordAlgebra hyp) :
    n * eCl ∈ Ttr.pfaffianRelations :=
  Submodule.mem_sup_right (Submodule.mul_mem_mul Submodule.mem_top
    (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)))

theorem eCl_mul_mem_coincident (n : CliffordAlgebra hyp) :
    eCl * n ∈ Tco.pfaffianRelations :=
  Submodule.mem_sup_left (Submodule.mul_mem_mul
    (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)) Submodule.mem_top)

theorem mul_eCl_mem_coincident (n : CliffordAlgebra hyp) :
    n * eCl ∈ Tco.pfaffianRelations :=
  Submodule.mem_sup_right (Submodule.mul_mem_mul Submodule.mem_top
    (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)))

/-- The relations of the transversal triple are stable under `ι a ι b · _`. -/
theorem ι_mul_ι_mul_mem_transversal (a b : ℚ × ℚ) {r : CliffordAlgebra hyp}
    (hr : r ∈ Ttr.pfaffianRelations) : ι hyp a * ι hyp b * r ∈ Ttr.pfaffianRelations := by
  suffices h : Ttr.pfaffianRelations ≤
      Ttr.pfaffianRelations.comap (LinearMap.mulLeft ℚ (ι hyp a * ι hyp b)) from h hr
  refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
  · rintro _ ⟨v, hv, rfl⟩ n -
    show ι hyp a * ι hyp b * (ι hyp v * n) ∈ Ttr.pfaffianRelations
    rw [ι_of_fst_eq_zero (mem_Lf.1 hv), smul_mul_assoc, mul_smul_comm, ι_mul_ι_mul_fCl_mul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (fCl_mul_mem_transversal _))
  · rintro m - _ ⟨v, hv, rfl⟩
    show ι hyp a * ι hyp b * (m * ι hyp v) ∈ Ttr.pfaffianRelations
    rw [ι_of_snd_eq_zero (mem_Le.1 hv), mul_smul_comm, mul_smul_comm, ← mul_assoc]
    exact Submodule.smul_mem _ _ (mul_eCl_mem_transversal _)

/-- The relations of the coincident triple are stable under `ι a ι b · _`. -/
theorem ι_mul_ι_mul_mem_coincident (a b : ℚ × ℚ) {r : CliffordAlgebra hyp}
    (hr : r ∈ Tco.pfaffianRelations) : ι hyp a * ι hyp b * r ∈ Tco.pfaffianRelations := by
  suffices h : Tco.pfaffianRelations ≤
      Tco.pfaffianRelations.comap (LinearMap.mulLeft ℚ (ι hyp a * ι hyp b)) from h hr
  refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
  · rintro _ ⟨v, hv, rfl⟩ n -
    show ι hyp a * ι hyp b * (ι hyp v * n) ∈ Tco.pfaffianRelations
    rw [ι_of_snd_eq_zero (mem_Le.1 hv), smul_mul_assoc, mul_smul_comm, ι_mul_ι_mul_eCl_mul]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (eCl_mul_mem_coincident _))
  · rintro m - _ ⟨v, hv, rfl⟩
    show ι hyp a * ι hyp b * (m * ι hyp v) ∈ Tco.pfaffianRelations
    rw [ι_of_snd_eq_zero (mem_Le.1 hv), mul_smul_comm, mul_smul_comm, ← mul_assoc]
    exact Submodule.smul_mem _ _ (mul_eCl_mem_coincident _)

/-- Every odd element of `Cl(hyp)` is a relation of the transversal triple. -/
theorem odd_mem_transversal {x : CliffordAlgebra hyp} (hx : x ∈ evenOdd hyp 1) :
    x ∈ Ttr.pfaffianRelations := by
  induction x, hx using odd_induction with
  | ι v =>
    rw [ι_hyp_eq]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · simpa only [one_mul] using mul_eCl_mem_transversal 1
    · simpa only [mul_one] using fCl_mul_mem_transversal 1
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx => exact ι_mul_ι_mul_mem_transversal _ _ hx

theorem one_mem_pfaffianRelations_coincident :
    (1 : CliffordAlgebra hyp) ∈ Tco.pfaffianRelations := by
  rw [← eCl_fCl_add]; exact add_mem (eCl_mul_mem_coincident _) (mul_eCl_mem_coincident _)

/-- Every even element of `Cl(hyp)` is a relation of the coincident triple. -/
theorem even_mem_coincident {x : CliffordAlgebra hyp} (hx : x ∈ evenOdd hyp 0) :
    x ∈ Tco.pfaffianRelations := by
  induction x, hx using even_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ one_mem_pfaffianRelations_coincident
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx => exact ι_mul_ι_mul_mem_coincident _ _ hx

/-- Every even element of `Cl(hyp)` is a multiple of `1` modulo the transversal relations. -/
theorem even_mem_transversal {x : CliffordAlgebra hyp} (hx : x ∈ evenOdd hyp 0) :
    x ∈ Ttr.pfaffianRelations ⊔ ℚ ∙ 1 := by
  induction x, hx using even_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  | add x y _ _ hx hy => exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
    rw [mul_add]
    refine add_mem (Submodule.mem_sup_left (ι_mul_ι_mul_mem_transversal _ _ hr)) ?_
    rw [mul_smul_comm, mul_one]
    refine Submodule.smul_mem _ _ ?_
    rw [ι_mul_ι_hyp, show eCl * fCl = 1 - fCl * eCl from eq_sub_of_add_eq eCl_fCl_add]
    refine add_mem (Submodule.smul_mem _ _ (sub_mem
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (fCl_mul_mem_transversal _))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (fCl_mul_mem_transversal _)))

theorem mem_evenOdd_sup (c : CliffordAlgebra hyp) : c ∈ evenOdd hyp 0 ⊔ evenOdd hyp 1 := by
  rw [(evenOdd_isCompl hyp).sup_eq_top]; exact Submodule.mem_top

/-- The transversal triple is even: the odd part of `Pf^*` vanishes. -/
theorem pfaffianDualGrading_transversal_one : Ttr.pfaffianDualGrading 1 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact odd_mem_transversal hx

/-- The coincident triple is odd: the even part of `Pf^*` vanishes. -/
theorem pfaffianDualGrading_coincident_zero : Tco.pfaffianDualGrading 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨x, hx, rfl⟩
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact even_mem_coincident hx

/-- `Pf(ℚ²; ℚ e, ℚ f)` is a line. -/
theorem finrank_pfaffian_transversal : finrank ℚ Ttr.Pfaffian = 1 := by
  rw [Subspace.dual_finrank_eq]
  have hspan : (ℚ ∙ Submodule.mkQ Ttr.pfaffianRelations 1) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨c₀, h₀, c₁, h₁, rfl⟩ := Submodule.mem_sup.1 (mem_evenOdd_sup c)
    obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.1 (even_mem_transversal h₀)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hs
    have hr' : Submodule.mkQ Ttr.pfaffianRelations r = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hr
    have h₁' : Submodule.mkQ Ttr.pfaffianRelations c₁ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact odd_mem_transversal h₁
    rw [map_add, map_add, map_smul, hr', h₁', zero_add, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [← finrank_top ℚ Ttr.PfaffianDual, ← hspan, finrank_span_singleton]
  rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact one_not_mem_pfaffianRelations_transversal

/-- The isometry `e ↦ 2 e`, `f ↦ f / 2` of the hyperbolic plane (it preserves `ℚ e`). -/
noncomputable def scaleHyp : hyp.IsometryEquiv hyp where
  toFun v := (2 * v.1, v.2 / 2)
  invFun v := (v.1 / 2, 2 * v.2)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring
  left_inv v := by ext <;> simp; ring
  right_inv v := by ext <;> simp; ring
  map_app' v := by rw [hyp_apply, hyp_apply]; dsimp only; ring

theorem scaleHyp_symm_apply (v : ℚ × ℚ) : scaleHyp.symm.toIsometry v = (v.1 / 2, 2 * v.2) := rfl

theorem map_scaleHyp_Le :
    Le.map (scaleHyp.toLinearEquiv : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) = Le := by
  ext x
  simp only [Submodule.mem_map, mem_Le]
  constructor
  · rintro ⟨y, hy, rfl⟩
    show y.2 / 2 = 0
    rw [hy, zero_div]
  · intro hx
    refine ⟨(x.1 / 2, 0), rfl, Prod.ext ?_ ?_⟩
    · show 2 * (x.1 / 2) = x.1
      ring
    · show (0 : ℚ) / 2 = x.2
      rw [hx, zero_div]

/-- `Cl(g⁻¹)` fixes `ι a ι b`: it scales `e f` and `f e` by `1`. -/
theorem map_scaleHyp_symm_ι_mul_ι (a b : ℚ × ℚ) :
    CliffordAlgebra.map scaleHyp.symm.toIsometry (ι hyp a * ι hyp b) = ι hyp a * ι hyp b := by
  rw [map_mul, map_apply_ι, map_apply_ι, scaleHyp_symm_apply, scaleHyp_symm_apply,
    ι_mul_ι_hyp (a.1 / 2, 2 * a.2) (b.1 / 2, 2 * b.2), ι_mul_ι_hyp a b]
  congr 2 <;> dsimp only <;> ring

theorem map_scaleHyp_symm_even {x : CliffordAlgebra hyp} (hx : x ∈ evenOdd hyp 0) :
    CliffordAlgebra.map scaleHyp.symm.toIsometry x = x := by
  induction x, hx using even_induction with
  | algebraMap r => exact AlgHom.commutes _ r
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | ι_mul_ι_mul m₁ m₂ x _ hx => rw [map_mul, map_scaleHyp_symm_ι_mul_ι, hx]

theorem map_scaleHyp_symm_odd {x : CliffordAlgebra hyp} (hx : x ∈ evenOdd hyp 1) :
    CliffordAlgebra.map scaleHyp.symm.toIsometry x - (2 : ℚ) • x ∈ Tco.pfaffianRelations := by
  induction x, hx using odd_induction with
  | ι v =>
    rw [map_apply_ι, scaleHyp_symm_apply, ι_hyp_eq, ι_hyp_eq]
    have h : (v.1 / 2, 2 * v.2).1 • eCl + (v.1 / 2, 2 * v.2).2 • fCl - (2 : ℚ) • (v.1 • eCl +
        v.2 • fCl) = (v.1 / 2 - 2 * v.1) • eCl := by
      dsimp only
      rw [smul_add, smul_smul, smul_smul, sub_smul]
      abel
    rw [h]
    exact Submodule.smul_mem _ _ (by simpa only [one_mul] using mul_eCl_mem_coincident 1)
  | add x y _ _ hx hy =>
    rw [map_add, smul_add, add_sub_add_comm]
    exact add_mem hx hy
  | ι_mul_ι_mul m₁ m₂ x _ hx =>
    rw [map_mul, map_scaleHyp_symm_ι_mul_ι, ← mul_smul_comm, ← mul_sub]
    exact ι_mul_ι_mul_mem_coincident _ _ hx

/-- On the coincident triple, `e ↦ 2 e`, `f ↦ f / 2` acts on `Pf = (Pf^*)^*` by `2` (on
`Pf^* = ℚ [f]` it acts by `1/2`): `Pf` is contragredient to `Pf^*`. -/
theorem pfaffianMap_scaleHyp :
    Tco.pfaffianMap Tco scaleHyp map_scaleHyp_Le map_scaleHyp_Le = (2 : ℚ) • LinearMap.id := by
  have key : ∀ hp hm (y : Tco.PfaffianDual),
      Tco.pfaffianDualMap Tco scaleHyp.symm hp hm y = (2 : ℚ) • y := by
    intro hp hm y
    obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨c₀, h₀, c₁, h₁, rfl⟩ := Submodule.mem_sup.1 (mem_evenOdd_sup c)
    change (Submodule.Quotient.mk (CliffordAlgebra.map scaleHyp.symm.toIsometry (c₀ + c₁)) :
      Tco.PfaffianDual) = (2 : ℚ) • Submodule.Quotient.mk (c₀ + c₁)
    rw [← Submodule.Quotient.mk_smul, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      Submodule.Quotient.mk_eq_zero]
    rw [map_add, map_scaleHyp_symm_even h₀,
      show c₀ + CliffordAlgebra.map scaleHyp.symm.toIsometry c₁ - (2 : ℚ) • (c₀ + c₁) =
        (CliffordAlgebra.map scaleHyp.symm.toIsometry c₁ - (2 : ℚ) • c₁) - c₀ by
          rw [smul_add, two_smul]; abel]
    exact sub_mem (map_scaleHyp_symm_odd h₁) (even_mem_coincident h₀)
  refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
  refine (congrArg φ (key _ _ y)).trans ?_
  rw [map_smul]
  rfl

/-- `-1` on the hyperbolic plane. -/
noncomputable def negHyp : hyp.IsometryEquiv hyp :=
  ⟨LinearEquiv.neg ℚ, fun v => QuadraticMap.map_neg hyp v⟩

/-- The swap `(x, y) ↦ (y, x)`, a reflection of the hyperbolic plane. -/
noncomputable def hypSwap : hyp.IsometryEquiv hyp where
  toLinearEquiv := LinearEquiv.prodComm ℚ ℚ ℚ
  map_app' v := by
    show hyp (v.2, v.1) = hyp v
    rw [hyp_apply, hyp_apply, mul_comm]

theorem hypSwap_apply (v : ℚ × ℚ) : hypSwap v = (v.2, v.1) := rfl

end LagrangianTripleSanity

/-! ### The parity of an automorphism of a Tate space -/

namespace ComplementaryLemmas.ParitySanity

open QuadraticMap LagrangianTripleSanity TateOrthogonalSanity

universe u v

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]
  {Q : QuadraticForm k V} {L : Submodule k V}

/-- The parity may be read off any automorphism that implements the isometry on the Fock module of
any Lagrangian c-lattice. -/
theorem parity_eq_of_isImplementer (hL : L.IsTateLattice) (hQ : Q.IsLagrangian L)
    {g : Q.IsometryEquiv Q} {i : ZMod 2} {φ : FockModule Q L ≃ₗ[k] FockModule Q L}
    (h : IsImplementer g i φ) : g.parity = i := by
  rw [QuadraticMap.IsometryEquiv.parity]
  split_ifs with h'
  · obtain ⟨L', ψ, hL', hQ', hψ⟩ := h'
    have := finiteDimensional_quotient hL'.2 hL.1
    obtain ⟨χ, hχ⟩ := hψ.exists_of_isLagrangian hQ' hQ
    exact hχ.unique hQ h
  · by_contra hi
    have h1 : ∀ i : ZMod 2, ¬ 0 = i → i = 1 := by decide
    exact h' ⟨L, φ, hL, hQ, h1 i hi ▸ h⟩

/-- An automorphism of `V` is implemented on the Fock module of every Lagrangian c-lattice `L`, with
the parity of the dimension of `L / (L ∩ g L)`. -/
theorem exists_isImplementer_of_continuous (hL : L.IsTateLattice) (hQ : Q.IsLagrangian L)
    (g : Q.IsometryEquiv Q) (hg : Continuous g.symm) :
    ∃ φ : FockModule Q L ≃ₗ[k] FockModule Q L, IsImplementer g
      (finrank k (L ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype) : ZMod 2) φ := by
  have ho : IsOpen (L.map (g.toLinearEquiv : V →ₗ[k] V) : Set V) := by
    rw [Submodule.map_coe]
    exact (Equiv.image_eq_preimage_symm g.toEquiv (L : Set V)).symm ▸ hL.1.preimage hg
  have := finiteDimensional_quotient hL.2 ho
  exact exists_isImplementer hQ g

/-- The parity of an automorphism `g` of `V` is that of the dimension of `L / (L ∩ g L)`, for every
Lagrangian c-lattice `L`. -/
theorem parity_eq_finrank (hL : L.IsTateLattice) (hQ : Q.IsLagrangian L) (g : Q.IsometryEquiv Q)
    (hg : Continuous g.symm) :
    g.parity = finrank k (L ⧸ (L.map (g.toLinearEquiv : V →ₗ[k] V)).comap L.subtype) := by
  obtain ⟨φ, hφ⟩ := exists_isImplementer_of_continuous hL hQ g hg
  exact parity_eq_of_isImplementer hL hQ hφ

/-- Parities add up under composition. -/
theorem parity_trans (hL : L.IsTateLattice) (hQ : Q.IsLagrangian L) (g g' : Q.IsometryEquiv Q)
    (hg : Continuous g.symm) (hg' : Continuous g'.symm) :
    (g.trans g').parity = g.parity + g'.parity := by
  obtain ⟨φ, hφ⟩ := exists_isImplementer_of_continuous hL hQ g hg
  obtain ⟨φ', hφ'⟩ := exists_isImplementer_of_continuous hL hQ g' hg'
  rw [parity_eq_of_isImplementer hL hQ hφ, parity_eq_of_isImplementer hL hQ hφ',
    parity_eq_of_isImplementer hL hQ (hφ.trans hφ')]

/-- The parity is a homomorphism from the orthogonal group of a Tate space with a Lagrangian lattice
to `ℤ/2`. -/
theorem exists_monoidHom_parity [IsTopologicalAddGroup V] [Invertible (2 : k)]
    (B : TateOrthogonalForm k V) (hL : B.IsLagrangianLattice L) :
    ∃ χ : B.orthogonalGroup →* Multiplicative (ZMod 2),
      ∀ g, (χ g).toAdd = (orthogonalIsometry g).parity := by
  have hQ := isLagrangian_toQuadraticMap hL.2
  refine ⟨MonoidHom.mk' (fun g => Multiplicative.ofAdd (orthogonalIsometry g).parity)
    fun g g' => ?_, fun _ => rfl⟩
  rw [← ofAdd_add, add_comm]
  exact congrArg Multiplicative.ofAdd
    (parity_trans hL.1 hQ (orthogonalIsometry g') (orthogonalIsometry g) g'.1.symm.continuous
      g.1.symm.continuous)

/-- An isometry that preserves every subspace is even. -/
theorem parity_eq_zero_of_map_eq (g : Q.IsometryEquiv Q)
    (hg : ∀ L : Submodule k V, L.map (g.toLinearEquiv : V →ₗ[k] V) = L) : g.parity = 0 := by
  rw [QuadraticMap.IsometryEquiv.parity, if_neg]
  rintro ⟨L, φ, -, hQ, hφ⟩
  obtain ⟨ψ, hψ⟩ := exists_isImplementer_of_map_eq hQ g (hg L)
  exact one_ne_zero (hφ.unique hQ hψ)

/-- The identity is even. -/
theorem parity_refl : (QuadraticMap.IsometryEquiv.refl Q).parity = 0 :=
  parity_eq_zero_of_map_eq _ fun L => L.map_id

/-- The map `-1` is even, in any dimension. -/
theorem parity_neg (g : Q.IsometryEquiv Q) (hg : ∀ v, g v = -v) : g.parity = 0 := by
  refine parity_eq_zero_of_map_eq _ fun L => ?_
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (hg w).symm ▸ L.neg_mem hw
  · intro hv
    exact ⟨-v, L.neg_mem hv, (hg (-v)).trans (neg_neg v)⟩

/-- Reflections are odd. -/
theorem parity_reflection (hL : L.IsTateLattice) (hQ : Q.IsLagrangian L) {a : V} (ha : Q a ≠ 0)
    (g : Q.IsometryEquiv Q) (hg : ∀ v, g v = v - ((Q a)⁻¹ * polar Q a v) • a) : g.parity = 1 := by
  obtain ⟨φ, hφ⟩ := exists_isImplementer_reflection hQ ha g hg
  exact parity_eq_of_isImplementer hL hQ hφ

/-- On the hyperbolic plane the swap `(x, y) ↦ (y, x)` is odd. -/
theorem parity_hypSwap :
    QuadraticMap.IsometryEquiv.parity (V := DiscretePlane ℚ) hypSwap = 1 := by
  refine parity_reflection (V := DiscretePlane ℚ) (isTateLattice_discretePlane ℚ Le)
    isLagrangian_Le (a := ((1 : ℚ), (-1 : ℚ))) (by norm_num [hyp_apply]) hypSwap fun v => ?_
  rw [hypSwap_apply, hyp_apply, hyp_polar]
  ext <;> simp

section Reflection

variable {k : Type u} [Field k] [Invertible (2 : k)] {V : Type v} [AddCommGroup V] [Module k V]
  [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- The reflection of a Tate space in a vector `a` with `(a, a) = 2`. -/
noncomputable def tateReflection (B : TateOrthogonalForm k V) {a : V} (ha : B.form a a = 2) :
    B.orthogonalGroup := by
  have hc : Continuous (Module.reflection ha) := by
    let _ : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    have h1 : Continuous (fun v : V => B.form a v) :=
      B.isTateNondegenerate.continuous.comp (continuous_const.prodMk continuous_id)
    have h2 : Continuous (fun c : k => c • a) := continuous_of_discreteTopology
    exact continuous_id.sub (h2.comp h1)
  refine ⟨⟨Module.reflection ha, hc, hc⟩, fun v w => ?_⟩
  show B.form (v - B.form a v • a) (w - B.form a w • a) = B.form v w
  have h1 := B.isSymm.eq v a
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ha, h1]
  ring

/-- Reflections of a Tate space with a Lagrangian lattice are odd. -/
theorem parity_tateReflection (B : TateOrthogonalForm k V) {L : Submodule k V}
    (hL : B.IsLagrangianLattice L) {a : V} (ha : B.form a a = 2) :
    (orthogonalIsometry (tateReflection B ha)).parity = 1 := by
  have h2 : (2 : k) ≠ 0 := (isUnit_of_invertible 2).ne_zero
  have hQ : LinearMap.BilinMap.toQuadraticMap B.form a = 2 := ha
  refine parity_reflection hL.1 (isLagrangian_toQuadraticMap hL.2) (hQ.trans_ne h2) _ fun v => ?_
  rw [hQ, polar_toQuadraticMap, inv_mul_cancel_left₀ h2]
  rfl

/-- On the Laurent series `k((t))` with the form `Res(f g dt)` the reflection in `1 + t⁻¹`, which
takes `1` to `-t⁻¹`, is odd. -/
theorem exists_parity_laurent : ∃ g : (laurentTateForm k).orthogonalGroup,
    g.1 (single 0) = -single (-1) ∧ (orthogonalIsometry g).parity = 1 := by
  have h : ∀ i j, res (single (k := k) i) (single j) = if i + j = -1 then 1 else 0 := fun i j => by
    rw [res_single, coeff_single, Pi.single_apply]
    exact if_congr (by omega) rfl rfl
  have ha : (laurentTateForm k).form (single 0 + single (-1)) (single 0 + single (-1)) = 2 := by
    show res _ _ = _
    simp only [res_add_left, res_add_right, h]
    norm_num
  refine ⟨tateReflection _ ha, ?_, parity_tateReflection _ (isLagrangianLattice_tPow_zero k) ha⟩
  have h1 : (laurentTateForm k).form (single 0 + single (-1)) (single 0) = 1 := by
    show res _ _ = _
    rw [res_add_left, h, h]
    norm_num
  refine (Module.reflection_apply _ ha).trans ?_
  rw [h1, one_smul, sub_add_cancel_left]

end Reflection

end ComplementaryLemmas.ParitySanity
