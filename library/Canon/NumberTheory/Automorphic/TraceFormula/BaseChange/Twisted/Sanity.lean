import Canon.NumberTheory.Automorphic.TraceFormula.BaseChange.Twisted
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Instances.ZMod

open scoped ContDiff Manifold

noncomputable section

open scoped TensorProduct Pointwise
open TraceFormula

namespace BaseChangeTwistedSanity

/-- `S₃`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- `A₃ ⊆ S₃`. -/
abbrev A3 : Subgroup S3 := alternatingGroup (Fin 3)

/-- The transposition `(0 1)`. -/
abbrev τ01 : S3 := Equiv.swap 0 1

/-- The 3-cycle `(0 1 2)`. -/
abbrev c3 : S3 := finRotate 3

/-- `Multiplicative ℤ`. -/
abbrev Zm : Type := Multiplicative ℤ

/-- `Multiplicative (ZMod 2)`. -/
abbrev C2 : Type := Multiplicative (ZMod 2)

/-- The point evaluation `f ↦ f(x)` on all functions on `A = univ ⊆ S₃`. -/
def evalAt (x : S3) : Module.Dual ℂ (⊤ : Submodule ℂ (↥(Set.univ : Set S3) → ℂ)) :=
  (LinearMap.proj ⟨x, Set.mem_univ x⟩).comp (⊤ : Submodule ℂ (↥(Set.univ : Set S3) → ℂ)).subtype

/-- The indicator of the odd permutations (the component `τ01 A₃`). -/
def fOdd : S3 → ℂ := fun x => if Equiv.Perm.sign (τ01⁻¹ * x) = 1 then 1 else 0

/-- The scalar `1 × 1` matrix `z ⊗ 1` over `ℂ ⊗_ℝ ℝ`, `z ≠ 0`. -/
def gs (z : ℂ) (hz : z ≠ 0) : GL (Fin 1) (ℂ ⊗[ℝ] ℝ) :=
  Units.map ((Matrix.scalar (Fin 1)).comp
    (Algebra.TensorProduct.includeLeft : ℂ →ₐ[ℝ] ℂ ⊗[ℝ] ℝ).toRingHom).toMonoidHom (Units.mk0 z hz)

/-- The scalar `1 × 1` matrix `2 ∈ GL_1(ℝ)`. -/
def g2 : GL (Fin 1) ℝ :=
  Units.map (Matrix.scalar (Fin 1) : ℝ →+* Matrix (Fin 1) (Fin 1) ℝ).toMonoidHom
    (Units.mk0 2 two_ne_zero)

/-- `ℝ_{>0} ≅ ℝ` in its multiplicative guise: the archimedean factor `G(ℝ)` of the smooth model. -/
abbrev Rm : Type := Multiplicative ℝ

/-- The bump function of `ℝ` equal to `1` on `[-1, 1]` and supported in `(-2, 2)`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `f(x, y) = bump(log x)` on `Rm × C2`, `x` read additively: smooth and compactly supported, but
not supported on `G(𝔸)¹ = {x = 1}`. -/
def fBump : Rm × C2 → ℂ := fun p => ((bump (Multiplicative.toAdd p.1) : ℝ) : ℂ)

/-- `G(𝔸)¹` of the smooth model: `G = (1, ofAdd 1) ker snd`, `H_G = fst`. -/
abbrev Urm : Set (Rm × C2) :=
  twistedUnitSet (MonoidHom.snd Rm C2).ker (1, Multiplicative.ofAdd 1) (MonoidHom.fst Rm C2)

/-- `Rm` is charted by `ℝ` through the identity. -/
instance : ChartedSpace ℝ Rm := chartedSpaceSelf ℝ

/-- The entries of `gs z` are `z ⊗ 1`. -/
theorem gs_apply (z : ℂ) (hz : z ≠ 0) (i j : Fin 1) :
    ((gs z hz : GL (Fin 1) (ℂ ⊗[ℝ] ℝ)) : Matrix (Fin 1) (Fin 1) (ℂ ⊗[ℝ] ℝ)) i j = z ⊗ₜ 1 := by
  fin_cases i; fin_cases j
  simp only [gs, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, Fin.zero_eta, Fin.isValue,
    Units.coe_map, Units.val_mk0, MonoidHom.coe_coe, RingHom.coe_comp, RingHom.coe_coe,
    Function.comp_apply, Algebra.TensorProduct.includeLeft_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq]

/-- Complex conjugation is not the identity of `ℂ` over `ℝ`. -/
theorem conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h => by
  have := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => σ Complex.I) h
  simp only [Complex.conjAe_coe, Complex.conj_I, AlgEquiv.one_apply, Complex.ext_iff,
    Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im, Complex.I_im, true_and] at this
  norm_num at this

/-- Complex conjugation has order `2` in `Aut_ℝ(ℂ)`. -/
theorem orderOf_conjAe : orderOf (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) = 2 :=
  orderOf_eq_prime (AlgEquiv.ext fun z => by
    simp only [pow_two, AlgEquiv.mul_apply, Complex.conjAe_coe, RingHomCompTriple.comp_apply,
      RingHom.id_apply, AlgEquiv.one_apply]) conjAe_ne_one

/-- `fBump ∈ C_c^∞(Rm × C2)` (`adelicSmoothCompactSupport` for `G(ℝ) = Rm`, `G(𝔸_fin) = C2`). -/
theorem fBump_mem : fBump ∈ adelicSmoothCompactSupport 𝓘(ℝ, ℝ) Rm C2 := by
  refine ⟨?_, fun _ => ?_, Set.univ, Filter.univ_mem, fun _ _ _ _ => rfl⟩
  · refine HasCompactSupport.intro (K := (Metric.closedBall (0 : ℝ) 2 ×ˢ Set.univ : Set (ℝ × C2)))
      ((isCompact_closedBall (0 : ℝ) 2).prod isCompact_univ) fun p hp => ?_
    have h2 : bump.rOut ≤ dist (Multiplicative.toAdd p.1) 0 :=
      le_of_lt (not_le.1 (fun h => hp ⟨Metric.mem_closedBall.2 h, Set.mem_univ _⟩))
    simp only [fBump, bump.zero_of_le_dist h2, Complex.ofReal_zero]
  · exact contMDiff_iff_contDiff.2 (Complex.ofRealCLM.contDiff.comp bump.contDiff)

/-- The component `τ01 A₃` of `S₃` is the odd permutations: it contains `(1 2)`, not `1`. -/
theorem twistedComponent_S3 :
    (Equiv.swap 1 2 : S3) ∈ twistedComponent A3 τ01 ∧ (1 : S3) ∉ twistedComponent A3 τ01 := by
  simp only [twistedComponent, mem_leftCoset_iff, SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  decide

/-- Untwisted case: the component through `δ = 1` is `G⁰` itself. -/
theorem twistedComponent_one {Gp : Type*} [Group Gp] (G0 : Subgroup Gp) :
    twistedComponent G0 1 = G0 := one_smul _ _

/-- `δ ∈ G = δG⁰`. -/
theorem mem_twistedComponent_self {Gp : Type*} [Group Gp] (G0 : Subgroup Gp) (δ : Gp) :
    δ ∈ twistedComponent G0 δ :=
  (mem_leftCoset_iff δ).2 (by rw [inv_mul_cancel]; exact G0.one_mem)

/-- `G⁰ ⊆ G⁺`: `g = δ⁻¹ (δ g)` with `δ, δg ∈ G`. -/
theorem le_twistedEnvelope {Gp : Type*} [Group Gp] (G0 : Subgroup Gp) (δ : Gp) :
    G0 ≤ twistedEnvelope G0 δ := fun g hg => by
  have h2 : δ * g ∈ twistedComponent G0 δ := (mem_leftCoset_iff δ).2 (by rwa [inv_mul_cancel_left])
  have := mul_mem (inv_mem (Subgroup.subset_closure (mem_twistedComponent_self G0 δ)))
    (Subgroup.subset_closure h2)
  rwa [inv_mul_cancel_left] at this

/-- `G⁺ = S₃` for `(S₃, A₃, τ01)`. -/
theorem twistedEnvelope_S3_eq_top : twistedEnvelope A3 τ01 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  by_cases h : Equiv.Perm.sign (τ01⁻¹ * x) = 1
  · exact Subgroup.subset_closure ((mem_leftCoset_iff τ01).2 (Equiv.Perm.mem_alternatingGroup.2 h))
  · refine le_twistedEnvelope A3 τ01 (Equiv.Perm.mem_alternatingGroup.2 ?_)
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Equiv.Perm.sign_swap (by decide)] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hx | hx
    · exact hx
    · rw [hx] at h
      exact (h (by decide)).elim

/-- `G⁺` for `(S₃, A₃, τ01)` is the group generated by the transpositions of `S₃`. -/
theorem twistedEnvelope_S3 :
    twistedEnvelope A3 τ01 = Subgroup.closure {x : S3 | x.IsSwap} := by
  rw [twistedEnvelope_S3_eq_top, Equiv.Perm.closure_isSwap]

/-- Untwisted case: `G⁺ = G⁰` when `δ = 1`. -/
theorem twistedEnvelope_one {Gp : Type*} [Group Gp] (G0 : Subgroup Gp) :
    twistedEnvelope G0 1 = G0 := by
  rw [twistedEnvelope, twistedComponent_one, Subgroup.closure_eq]

/-- `(0 1) ∼ (1 2)` under `A₃`-conjugation: `c3 (0 1) c3⁻¹ = (1 2)`. -/
theorem twistedConjSetoid_S3 :
    Quotient.mk (twistedConjSetoid A3 τ01) ⟨τ01, mem_twistedComponent_self A3 τ01⟩ =
      Quotient.mk (twistedConjSetoid A3 τ01) ⟨Equiv.swap 1 2, twistedComponent_S3.1⟩ :=
  Quotient.sound ⟨c3, by rw [Equiv.Perm.mem_alternatingGroup]; decide, by decide⟩

/-- `Γ(G)` for `(S₃, A₃, 1)`: `c3` and `c3⁻¹` are distinct `A₃`-classes (they are
`S₃`-conjugate). -/
theorem twistedClasses_S3 :
    (Quotient.mk _ ⟨c3, by rw [twistedComponent_one, SetLike.mem_coe,
      Equiv.Perm.mem_alternatingGroup]; decide⟩ : TwistedClasses A3 1) ≠
      Quotient.mk _ ⟨c3⁻¹, by rw [twistedComponent_one, SetLike.mem_coe,
        Equiv.Perm.mem_alternatingGroup]; decide⟩ := by
  intro h
  obtain ⟨g, hg, hc⟩ := Quotient.exact h
  rw [Equiv.Perm.mem_alternatingGroup] at hg
  revert g
  decide

/-- `G(𝔸)¹` for `(Zm × C2, ker snd, (1, ofAdd 1), fst)` contains `(1, ofAdd 1)` but neither
`(ofAdd 1, ofAdd 1)` (`H_G ≠ 0`) nor `1` (not in the component). -/
theorem twistedUnitSet_test :
    ((1 : Zm), Multiplicative.ofAdd (1 : ZMod 2)) ∈ twistedUnitSet (MonoidHom.snd Zm C2).ker
        (1, Multiplicative.ofAdd 1) (MonoidHom.fst Zm C2) ∧
      (Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (1 : ZMod 2)) ∉ twistedUnitSet
        (MonoidHom.snd Zm C2).ker (1, Multiplicative.ofAdd 1) (MonoidHom.fst Zm C2) ∧
      (1 : Zm × C2) ∉ twistedUnitSet (MonoidHom.snd Zm C2).ker (1, Multiplicative.ofAdd 1)
        (MonoidHom.fst Zm C2) := by
  simp only [twistedUnitSet, twistedComponent, Set.mem_inter_iff, mem_leftCoset_iff,
    SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.coe_snd, MonoidHom.coe_fst, Prod.snd_mul,
    Prod.snd_inv, Prod.snd_one, Prod.fst_one]
  decide

/-- `H(G)` for `(S₃, A₃, τ01)`, `H_G = 1`, `H` the constants: `H(G)` is the RESTRICTIONS of `H` to
the odd permutations, so the restriction of `fOdd ∉ H` lies in it (it is the restriction of `1`),
while the indicator of `τ01` on the odd permutations does not. -/
theorem twistedHeckeSpace_test :
    (fun x : twistedUnitSet A3 τ01 (1 : S3 →* Multiplicative ℤ) => fOdd x) ∈
        twistedHeckeSpace A3 τ01 (ℂ ∙ fun _ => 1) (1 : S3 →* Multiplicative ℤ) ∧
      (fun x : twistedUnitSet A3 τ01 (1 : S3 →* Multiplicative ℤ) =>
        if (x : S3) = τ01 then (1 : ℂ) else 0) ∉
        twistedHeckeSpace A3 τ01 (ℂ ∙ fun _ => 1) (1 : S3 →* Multiplicative ℤ) := by
  have hU : ∀ x : S3, x ∈ twistedUnitSet A3 τ01 (1 : S3 →* Multiplicative ℤ) ↔
      Equiv.Perm.sign (τ01⁻¹ * x) = 1 := fun x => by
    simp only [twistedUnitSet, twistedComponent, Set.mem_inter_iff, mem_leftCoset_iff,
      SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.one_apply, and_true,
      Equiv.Perm.mem_alternatingGroup]
  refine ⟨Submodule.mem_map.2 ⟨fun _ => 1, Submodule.mem_span_singleton_self _,
    funext fun x => ?_⟩, fun h => ?_⟩
  · simp only [LinearMap.funLeft_apply, fOdd, if_pos ((hU x).1 x.2)]
  · obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    have h1 := congrFun hfx ⟨τ01, (hU _).2 (by decide)⟩
    have h2 := congrFun hfx ⟨Equiv.swap 1 2, (hU _).2 (by decide)⟩
    simp only [LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul, mul_one, ↓reduceIte] at h1 h2
    rw [h1, if_neg (show Equiv.swap (1 : Fin 3) 2 ≠ τ01 by decide)] at h2
    exact one_ne_zero h2

/-- `H(G) ≠ 0` for the smooth ambient `H = C_c^∞(Rm × C2)` and `H_G = fst`, which varies in the
archimedean variable (the case in which the functions of `H` supported on `G(𝔸)¹` are all `0`): the
restriction of `fBump` to `G(𝔸)¹` lies in `H(G)` and is nonzero (it is `1` at `(1, ofAdd 1)`). -/
theorem twistedHeckeSpace_smooth_ne_zero :
    (fun x : Urm => fBump x) ∈ twistedHeckeSpace (MonoidHom.snd Rm C2).ker
        (1, Multiplicative.ofAdd 1) (adelicSmoothCompactSupport 𝓘(ℝ, ℝ) Rm C2)
        (MonoidHom.fst Rm C2) ∧
      (fun x : Urm => fBump x) ≠ 0 := by
  refine ⟨Submodule.mem_map.2 ⟨fBump, fBump_mem, rfl⟩, fun h => ?_⟩
  have hx : ((1 : Rm), Multiplicative.ofAdd (1 : ZMod 2)) ∈ Urm := by
    simp only [Urm, twistedUnitSet, twistedComponent, Set.mem_inter_iff, mem_leftCoset_iff,
      SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.coe_snd, MonoidHom.coe_fst, Prod.snd_one,
      inv_mul_cancel, and_true]
  have h1 := congrFun h ⟨_, hx⟩
  change ((bump (Multiplicative.toAdd (1 : Rm)) : ℝ) : ℂ) = 0 at h1
  rw [toAdd_one, bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le),
    Complex.ofReal_one] at h1
  exact one_ne_zero h1

/-- `H(G)` is the image of `H` under restriction to `G(𝔸)¹` (Mathlib's `Submodule.map`). -/
theorem twistedHeckeSpace_eq_map {Gp : Type*} [Group Gp] (G0 : Subgroup Gp) (δ : Gp)
    {𝔞 : Type*} [AddGroup 𝔞] (H : Submodule ℂ (Gp → ℂ)) (HG : Gp →* Multiplicative 𝔞) :
    twistedHeckeSpace G0 δ H HG =
      Submodule.map (LinearMap.funLeft ℂ ℂ ((↑) : twistedUnitSet G0 δ HG → Gp)) H := rfl

/-- Evaluation at `1` is `A₃`-conjugation invariant; evaluation at `(0 1)` is not. -/
theorem isTwistedInvariant_S3 :
    IsTwistedInvariant A3 (evalAt 1) ∧ ¬ IsTwistedInvariant A3 (evalAt τ01) := by
  refine ⟨fun _ _ _ _ h => h _ _ (by rw [mul_one, inv_mul_cancel]), fun h => ?_⟩
  have hc : c3 ∈ A3 := by rw [Equiv.Perm.mem_alternatingGroup]; decide
  have hne : c3⁻¹ * τ01 * c3 ≠ τ01 := by decide
  have := h c3 hc ⟨fun x => if (x : S3) = τ01 then 1 else 0, Submodule.mem_top⟩
    ⟨fun x => if c3⁻¹ * (x : S3) * c3 = τ01 then 1 else 0, Submodule.mem_top⟩
    fun x y hy => by simp only [hy]
  simp only [evalAt, LinearMap.coe_comp, LinearMap.coe_proj, Submodule.coe_subtype,
    Function.comp_apply, Function.eval, hne, ↓reduceIte, zero_ne_one] at this

/-- `θ_σ` applies `σ ⊗ id` to the entries. -/
theorem baseChangeAction_apply {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k]
    [Algebra F k] {n : ℕ} (σ : E ≃ₐ[F] E) (g : GL (Fin n) (E ⊗[F] k)) (i j : Fin n) :
    ((baseChangeAction F E k n σ g : GL (Fin n) (E ⊗[F] k)) :
      Matrix (Fin n) (Fin n) (E ⊗[F] k)) i j = Algebra.TensorProduct.congr σ AlgEquiv.refl
        ((g : Matrix (Fin n) (Fin n) (E ⊗[F] k)) i j) := rfl

/-- Complex conjugation acts on `GL_1(ℂ ⊗_ℝ ℝ)` by `i ⊗ 1 ↦ -i ⊗ 1`. -/
theorem baseChangeAction_conj :
    ((baseChangeAction ℝ ℂ ℝ 1 Complex.conjAe (gs Complex.I Complex.I_ne_zero) :
      GL (Fin 1) (ℂ ⊗[ℝ] ℝ)) : Matrix (Fin 1) (Fin 1) (ℂ ⊗[ℝ] ℝ)) 0 0 = (-Complex.I) ⊗ₜ 1 := by
  rw [baseChangeAction_apply, gs_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul]
  simp only [AlgEquiv.coe_toAlgHom, Complex.conjAe_coe, Complex.conj_I, AlgEquiv.refl_toAlgHom,
    AlgHom.coe_id, id_eq]

/-- In `G⁺(ℝ) = GL_1(ℂ ⊗ ℝ) ⋊ Aut_ℝ(ℂ)`, `σ (i ⊗ 1) σ⁻¹ = -i ⊗ 1`: the product is twisted. -/
theorem baseChangeGroup_conj_inl :
    ((SemidirectProduct.inr Complex.conjAe * SemidirectProduct.inl (gs Complex.I Complex.I_ne_zero)
      * (SemidirectProduct.inr Complex.conjAe)⁻¹ : BaseChangeGroup ℝ ℂ ℝ 1).left :
        Matrix (Fin 1) (Fin 1) (ℂ ⊗[ℝ] ℝ)) 0 0 = (-Complex.I) ⊗ₜ 1 := by
  rw [← map_inv (SemidirectProduct.inr : (ℂ ≃ₐ[ℝ] ℂ) →* BaseChangeGroup ℝ ℂ ℝ 1),
    ← SemidirectProduct.inl_aut, SemidirectProduct.left_inl, baseChangeAction_conj]

/-- `G(k) = G⁰(k)σ` is the set of `x` with `x.right = σ`. -/
theorem mem_baseChangeComponent {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k]
    [Algebra F k] {n : ℕ} (σ : E ≃ₐ[F] E) (x : BaseChangeGroup F E k n) :
    x ∈ baseChangeComponent F E k n σ ↔ x.right = σ := by
  rw [baseChangeComponent, twistedComponent, mem_leftCoset_iff, SetLike.mem_coe,
    SemidirectProduct.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    SemidirectProduct.rightHom_eq_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
    SemidirectProduct.right_inr, inv_mul_eq_one, eq_comm]

/-- For `ℂ/ℝ`, `σ = conj`: `σ ∈ G(ℝ)`, `1 ∉ G(ℝ)`. -/
theorem baseChangeComponent_conj :
    (SemidirectProduct.inr Complex.conjAe : BaseChangeGroup ℝ ℂ ℝ 1) ∈
        baseChangeComponent ℝ ℂ ℝ 1 Complex.conjAe ∧
      (1 : BaseChangeGroup ℝ ℂ ℝ 1) ∉ baseChangeComponent ℝ ℂ ℝ 1 Complex.conjAe := by
  rw [mem_baseChangeComponent, mem_baseChangeComponent, SemidirectProduct.right_inr,
    SemidirectProduct.one_right]
  exact ⟨rfl, fun h => conjAe_ne_one h.symm⟩

/-- `G'(k) → G⁰(k)` is Mathlib's `GL_n(k) → GL_n(E ⊗ k)` along `k → E ⊗ k`. -/
theorem baseChangeInclusion_eq_map {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k]
    [Algebra F k] {n : ℕ} : baseChangeInclusion F E k n =
      Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.includeRight : k →ₐ[F] E ⊗[F] k) := rfl

/-- `g ↦ 1 ⊗ g` on the entries. -/
theorem baseChangeInclusion_apply {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k]
    [Algebra F k] {n : ℕ} (g : GL (Fin n) k) (i j : Fin n) :
    ((baseChangeInclusion F E k n g : GL (Fin n) (E ⊗[F] k)) :
      Matrix (Fin n) (Fin n) (E ⊗[F] k)) i j = (1 : E) ⊗ₜ[F] ((g : Matrix (Fin n) (Fin n) k) i j) :=
  rfl

/-- `G'(k) ⊆ G⁰(k)^θ`: `θ_σ` fixes the image of `GL_n(k)`. -/
theorem baseChangeAction_inclusion {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k]
    [Algebra F k] {n : ℕ} (σ : E ≃ₐ[F] E) (g : GL (Fin n) k) :
    baseChangeAction F E k n σ (baseChangeInclusion F E k n g) = baseChangeInclusion F E k n g :=
  Units.ext <| Matrix.ext fun i j => by
    rw [baseChangeAction_apply, baseChangeInclusion_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul]
    simp only [map_one, AlgEquiv.refl_toAlgHom, AlgHom.coe_id, id_eq]

/-- `G'(k) → G⁰(k)` is injective (`k → E ⊗_F k` is: `k` is flat over the field `F`). -/
theorem baseChangeInclusion_injective {F E k : Type*} [Field F] [Field E] [Algebra F E]
    [CommRing k] [Algebra F k] {n : ℕ} : Function.Injective (baseChangeInclusion F E k n) :=
  fun _ _ hgh => Units.ext <| Matrix.ext fun i j => Algebra.TensorProduct.includeRight_injective
    (algebraMap F E).injective (congrArg (fun x : GL (Fin n) (E ⊗[F] k) =>
      (x : Matrix (Fin n) (Fin n) (E ⊗[F] k)) i j) hgh)

/-- For `ℂ/ℝ`: `ι(2) = 1 ⊗ 2 ∈ GL_1(ℂ ⊗_ℝ ℝ)`, and `ι(2) ≠ 1`. -/
theorem baseChangeInclusion_two :
    ((baseChangeInclusion ℝ ℂ ℝ 1 g2 : GL (Fin 1) (ℂ ⊗[ℝ] ℝ)) :
        Matrix (Fin 1) (Fin 1) (ℂ ⊗[ℝ] ℝ)) 0 0 = (1 : ℂ) ⊗ₜ 2 ∧
      baseChangeInclusion ℝ ℂ ℝ 1 g2 ≠ 1 := by
  have hg : (g2 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 2 := by
    simp only [g2, RingHom.toMonoidHom_eq_coe, Fin.isValue, Units.coe_map, Units.val_mk0,
      MonoidHom.coe_coe, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  refine ⟨by rw [baseChangeInclusion_apply, hg], fun h => ?_⟩
  have h1 := congrArg (fun x : GL (Fin 1) ℝ => (x : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
    (baseChangeInclusion_injective (h.trans (map_one _).symm))
  simp only [hg, Units.val_one, Matrix.one_apply_eq] at h1
  norm_num at h1

/-- For `σ` of order `2`: `N(yσ) = y σ(y)`. -/
theorem baseChangeNorm_of_orderOf_eq_two {F E k : Type*} [Field F] [Field E] [Algebra F E]
    [CommRing k] [Algebra F k] {n : ℕ} (σ : E ≃ₐ[F] E) (hσ : orderOf σ = 2)
    (y : GL (Fin n) (E ⊗[F] k)) :
    baseChangeNorm F E k n (SemidirectProduct.inl y * SemidirectProduct.inr σ) =
      y * baseChangeAction F E k n σ y := by
  have hr : (SemidirectProduct.inl y * SemidirectProduct.inr σ : BaseChangeGroup F E k n).right =
      σ := by
    simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul]
  rw [baseChangeNorm, hr, hσ, pow_two]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    map_one, SemidirectProduct.left_inr, mul_one, SemidirectProduct.mul_right,
    SemidirectProduct.right_inr, one_mul]

/-- For `ℂ/ℝ`, `N((2i)σ) = 2i · conj(2i) = 4`. -/
theorem baseChangeNorm_conj :
    ((baseChangeNorm ℝ ℂ ℝ 1 (SemidirectProduct.inl (gs (2 * Complex.I) (by
      simp only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.I_ne_zero, or_self,
        not_false_eq_true])) *
      SemidirectProduct.inr Complex.conjAe) : GL (Fin 1) (ℂ ⊗[ℝ] ℝ)) :
        Matrix (Fin 1) (Fin 1) (ℂ ⊗[ℝ] ℝ)) 0 0 = (4 : ℂ) ⊗ₜ 1 := by
  rw [baseChangeNorm_of_orderOf_eq_two _ orderOf_conjAe, Units.val_mul, Matrix.mul_apply,
    Fin.sum_univ_one, baseChangeAction_apply, gs_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  congr 1
  · simp only [AlgEquiv.coe_toAlgHom, Complex.conjAe_coe, map_mul, Complex.conj_I, mul_neg,
      Complex.ext_iff, Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.I_re, mul_zero,
      Complex.im_ofNat, Complex.I_im, mul_one, sub_self, Complex.conj_re, Complex.conj_im,
      neg_zero, Complex.mul_im, add_zero, zero_sub, neg_neg, Complex.neg_im, zero_mul, and_true]
    norm_num
  · simp only [AlgEquiv.refl_toAlgHom, AlgHom.coe_id, id_eq, mul_one]

/-- Degenerate case `σ = 1` (`E = F`): `N(y) = y`. -/
theorem baseChangeNorm_inl {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k]
    [Algebra F k] {n : ℕ} (y : GL (Fin n) (E ⊗[F] k)) :
    baseChangeNorm F E k n (SemidirectProduct.inl y) = y := by
  rw [baseChangeNorm, SemidirectProduct.right_inl, orderOf_one, pow_one, SemidirectProduct.left_inl]

/-- The norm class of the class of `x` is the class of `N(x)`. -/
theorem baseChangeNormClass_mk {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k]
    [Algebra F k] {n : ℕ} (σ : E ≃ₐ[F] E) (x : baseChangeComponent F E k n σ) :
    baseChangeNormClass F E k n σ (Quotient.mk _ x) = ConjClasses.mk (baseChangeNorm F E k n x.1) :=
  rfl

/-- For `σ` of order `2` the norm class of `yσ` is the class of `σ(y) y` (conjugate to `yσ(y)`). -/
theorem baseChangeNormClass_of_orderOf_eq_two {F E k : Type*} [Field F] [Field E] [Algebra F E]
    [CommRing k] [Algebra F k] {n : ℕ} (σ : E ≃ₐ[F] E) (hσ : orderOf σ = 2)
    (y : GL (Fin n) (E ⊗[F] k))
    (hy : SemidirectProduct.inl y * SemidirectProduct.inr σ ∈ baseChangeComponent F E k n σ) :
    baseChangeNormClass F E k n σ (Quotient.mk _ ⟨_, hy⟩) =
      ConjClasses.mk (baseChangeAction F E k n σ y * y) := by
  show ConjClasses.mk
    (baseChangeNorm F E k n (SemidirectProduct.inl y * SemidirectProduct.inr σ)) = _
  rw [baseChangeNorm_of_orderOf_eq_two σ hσ, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨y⁻¹, by group⟩

variable {F E k : Type*} [Field F] [Field E] [Algebra F E] [CommRing k] [Algebra F k] {n : ℕ}
  (σ : E ≃ₐ[F] E) (hinj : Function.Injective (ConjClasses.map (baseChangeInclusion F E k n)))
  (hN : ∀ c, baseChangeNormClass F E k n σ c ∈
    Set.range (ConjClasses.map (baseChangeInclusion F E k n)))

/-- The image of `γ'` in `G⁰(k)` is the class of `N(γ)`. -/
theorem map_baseChangeNormMap (c) :
    ConjClasses.map (baseChangeInclusion F E k n) (baseChangeNormMap F E k n σ hinj hN c) =
      baseChangeNormClass F E k n σ c :=
  Equiv.apply_ofInjective_symm hinj _

/-- `γ'` is the unique class of `G'(k)` whose image is the class of `N(γ)`. -/
theorem existsUnique_baseChangeNormMap
    (hinj : Function.Injective (ConjClasses.map (baseChangeInclusion F E k n)))
    (hN : ∀ c, baseChangeNormClass F E k n σ c ∈
      Set.range (ConjClasses.map (baseChangeInclusion F E k n))) (c) :
    ∃! γ', ConjClasses.map (baseChangeInclusion F E k n) γ' = baseChangeNormClass F E k n σ c :=
  ⟨_, map_baseChangeNormMap σ hinj hN c, fun _ h =>
    hinj (h.trans (map_baseChangeNormMap σ hinj hN c).symm)⟩

/-- The norm map is the inverse of `ConjClasses.map ι` on its range. -/
theorem baseChangeNormMap_eq (c) :
    baseChangeNormMap F E k n σ hinj hN c = (Equiv.ofInjective _ hinj).symm ⟨_, hN c⟩ := rfl

/-- Degenerate case `σ = 1`: the class of `ι(g) ∈ G⁰(k)` maps to the class of `g`. -/
theorem baseChangeNormMap_inl
    (hinj : Function.Injective (ConjClasses.map (baseChangeInclusion F E k n)))
    (hN : ∀ c, baseChangeNormClass F E k n 1 c ∈
      Set.range (ConjClasses.map (baseChangeInclusion F E k n)))
    (g : GL (Fin n) k)
    (h : SemidirectProduct.inl (baseChangeInclusion F E k n g) ∈ baseChangeComponent F E k n 1) :
    baseChangeNormMap F E k n 1 hinj hN (Quotient.mk _ ⟨_, h⟩) = ConjClasses.mk g := by
  apply hinj
  rw [map_baseChangeNormMap]
  show ConjClasses.mk
      (baseChangeNorm F E k n (SemidirectProduct.inl (baseChangeInclusion F E k n g))) =
    ConjClasses.mk (baseChangeInclusion F E k n g)
  rw [baseChangeNorm_inl]

/-- `f'(γ') = 0` off the norms. -/
theorem baseChangeTransfer_of_not_mem (fG) (γ' : ConjClasses (GL (Fin n) k))
    (h : γ' ∉ Set.range (baseChangeNormMap F E k n σ hinj hN)) :
    baseChangeTransfer F E k n σ hinj hN fG γ' = 0 := by
  have : IsEmpty {c // baseChangeNormMap F E k n σ hinj hN c = γ'} := ⟨fun c => h ⟨c.1, c.2⟩⟩
  exact tsum_empty

/-- `f'(Nγ) = f_G(γ)` when the norm map is injective (as on regular classes). -/
theorem baseChangeTransfer_norm (fG)
    (hinjN : Function.Injective (baseChangeNormMap F E k n σ hinj hN)) (c) :
    baseChangeTransfer F E k n σ hinj hN fG (baseChangeNormMap F E k n σ hinj hN c) = fG c :=
  tsum_eq_single (f := fun c' : {c' // baseChangeNormMap F E k n σ hinj hN c' =
      baseChangeNormMap F E k n σ hinj hN c} => fG c'.1) ⟨c, rfl⟩ fun b hb =>
    absurd (Subtype.ext (hinjN b.2)) hb

end BaseChangeTwistedSanity

