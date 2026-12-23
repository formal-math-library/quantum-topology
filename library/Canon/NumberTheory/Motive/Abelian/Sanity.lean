import Canon.NumberTheory.Motive.Abelian
import Canon.NT.Witnesses.AlgebraicGeometry.HodgeStructure.Basic
import Canon.NT.Witnesses.NumberTheory.Motive.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

noncomputable section

open CategoryTheory TensorProduct DirectSum HodgeStructure HodgeStructure.BasicSanity
  NT.Witnesses.AlgebraicGeometry.HodgeStructure.Basic

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace AbelianMotive.AbelianSanity

/-- `ι(w) ∈ ⋀^1 W`. -/
theorem ι_mem_one {W : Type*} [AddCommGroup W] [Module ℚ W] (w : W) :
    ExteriorAlgebra.ι ℚ w ∈ (fun n : ℕ => ⋀[ℚ]^n W) 1 := by
  simpa only [pow_one] using LinearMap.mem_range_self _ w

/-- `v ↦ 1 ⊗ v` is injective (`ℂ` is flat over `ℚ`). -/
theorem one_tmul_injective {W : Type*} [AddCommGroup W] [Module ℚ W] :
    Function.Injective fun v : W => (1 : ℂ) ⊗ₜ[ℚ] v := by
  intro v w hvw
  apply (TensorProduct.lid ℚ W).symm.injective
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := W) (Algebra.linearMap ℚ ℂ)
    (algebraMap ℚ ℂ).injective
  simpa only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply,
    eq_ratCast, Rat.cast_one] using hvw

/-- The degree-`0` coefficient kills `ι(w) z`. -/
theorem algebraMapInv_ι_mul {W : Type*} [AddCommGroup W] [Module ℚ W] (w : W)
    (z : ExteriorAlgebra ℚ W) : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℚ w * z) = 0 := by
  rw [map_mul]
  simp only [ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply,
    zero_mul]

/-- The complexified degree-`0` coefficient kills `ι_ℂ(x) y`. -/
theorem algebraMapInv_baseChange_ι_mul {W : Type*} [AddCommGroup W] [Module ℚ W]
    (x : ℂ ⊗[ℚ] W) (y : ℂ ⊗[ℚ] ExteriorAlgebra ℚ W) :
    (ExteriorAlgebra.algebraMapInv (R := ℚ) (M := W)).toLinearMap.baseChange ℂ
      ((ExteriorAlgebra.ι ℚ).baseChange ℂ x * y) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero]
  | add x x' hx hx' => rw [map_add, add_mul, map_add, hx, hx', add_zero]
  | tmul a w =>
    induction y using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero]
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', add_zero]
    | tmul b z =>
      rw [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.baseChange_tmul, AlgHom.toLinearMap_apply, algebraMapInv_ι_mul,
        TensorProduct.tmul_zero]

/-- `ι⁻¹` kills `1`. -/
theorem ιInv_one {W : Type*} [AddCommGroup W] [Module ℚ W] :
    ExteriorAlgebra.ιInv (1 : ExteriorAlgebra ℚ W) = 0 := by
  rw [← map_one (algebraMap ℚ (ExteriorAlgebra ℚ W))]
  simp only [ExteriorAlgebra.ιInv, LinearMap.coe_comp, AlgHom.coe_toLinearMap, Function.comp_apply,
    TrivSqZeroExt.sndHom_apply, AlgHom.commutes]
  rfl

/-- `ι⁻¹` kills `ι(w) ι(w') z`. -/
theorem ιInv_ι_mul_ι_mul {W : Type*} [AddCommGroup W] [Module ℚ W] (w w' : W)
    (z : ExteriorAlgebra ℚ W) :
    ExteriorAlgebra.ιInv (ExteriorAlgebra.ι ℚ w * (ExteriorAlgebra.ι ℚ w' * z)) = 0 := by
  simp only [ExteriorAlgebra.ιInv, ← mul_assoc, LinearMap.coe_comp, AlgHom.coe_toLinearMap,
    Function.comp_apply, map_mul, ExteriorAlgebra.toTrivSqZeroExt_ι, TrivSqZeroExt.inr_mul_inr,
    TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_zero, zero_smul,
    TrivSqZeroExt.snd_zero, smul_zero, add_zero]

/-- The complexified `ι⁻¹` kills `ι_ℂ(x) ι_ℂ(x') y`. -/
theorem ιInv_baseChange_ι_mul_ι_mul {W : Type*} [AddCommGroup W] [Module ℚ W]
    (x x' : ℂ ⊗[ℚ] W) (y : ℂ ⊗[ℚ] ExteriorAlgebra ℚ W) :
    (ExteriorAlgebra.ιInv (R := ℚ) (M := W)).baseChange ℂ ((ExteriorAlgebra.ι ℚ).baseChange ℂ x *
      ((ExteriorAlgebra.ι ℚ).baseChange ℂ x' * y)) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, map_zero]
  | add x₁ x₂ h₁ h₂ => rw [map_add, add_mul, map_add, h₁, h₂, add_zero]
  | tmul a w =>
    induction x' using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_mul, mul_zero, map_zero]
    | add x₁ x₂ h₁ h₂ => rw [map_add, add_mul, mul_add, map_add, h₁, h₂, add_zero]
    | tmul b w' =>
      induction y using TensorProduct.induction_on with
      | zero => rw [mul_zero, mul_zero, map_zero]
      | add y₁ y₂ h₁ h₂ => rw [mul_add, mul_add, map_add, h₁, h₂, add_zero]
      | tmul d z =>
        rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          LinearMap.baseChange_tmul, ιInv_ι_mul_ι_mul, TensorProduct.tmul_zero]

/-- The complexified `ι⁻¹ ∘ ι` is the identity. -/
theorem ιInv_baseChange_ι {W : Type*} [AddCommGroup W] [Module ℚ W] (y : ℂ ⊗[ℚ] W) :
    (ExteriorAlgebra.ιInv (R := ℚ) (M := W)).baseChange ℂ ((ExteriorAlgebra.ι ℚ).baseChange ℂ y) =
      y := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, show ExteriorAlgebra.ιInv ∘ₗ
    ExteriorAlgebra.ι ℚ = LinearMap.id from LinearMap.ext ExteriorAlgebra.ι_leftInverse,
    LinearMap.baseChange_id, LinearMap.id_apply]

/-- `(p, q) + (0, 0) = (p, q)`. -/
theorem add_zero_zero (pq : ℤ × ℤ) : pq + ((0 : ℤ), (0 : ℤ)) = pq :=
  Prod.ext (add_zero pq.1) (add_zero pq.2)

/-- `component ∘ lof = id`. -/
theorem component_comp_lof {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℚ (M i)] (i : ι) :
    DirectSum.component ℚ ι M i ∘ₗ DirectSum.lof ℚ ι M i = LinearMap.id :=
  LinearMap.ext fun b => by
    rw [LinearMap.comp_apply, DirectSum.component.lof_self, LinearMap.id_apply]

/-- The complexified `component ∘ lof` is the identity. -/
theorem component_baseChange_lof {ι : Type*} [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] (i : ι) (y : ℂ ⊗[ℚ] M i) :
    (DirectSum.component ℚ ι M i).baseChange ℂ ((DirectSum.lof ℚ ι M i).baseChange ℂ y) = y := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, component_comp_lof,
    LinearMap.baseChange_id, LinearMap.id_apply]

/-- The unit `⋀^0 = ℚ`: every element of degree `0` is a scalar. -/
theorem exists_algebraMap_eq_of_mem_zero {W : Type*} [AddCommGroup W] [Module ℚ W]
    {w : ExteriorAlgebra ℚ W} (hw : w ∈ ⋀[ℚ]^0 W) : ∃ r : ℚ, algebraMap ℚ _ r = w := by
  have hw' : w ∈ (1 : Submodule ℚ (ExteriorAlgebra ℚ W)) := by simpa only [pow_zero] using hw
  exact Submodule.mem_one.1 hw'

/-- `ε : H*(V) → ℚ` (one component), the coefficient of the unit class. -/
def counit (c : AbelianVarietyCohomology.{0} Unit) :
    (⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj) →ₗ[ℚ] ℚ :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    DirectSum.component ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) ()

/-- `η : ℚ → H*(V)` (one component), the unit class. -/
def unit (c : AbelianVarietyCohomology.{0} Unit) :
    ℚ →ₗ[ℚ] ⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj :=
  DirectSum.lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
    Algebra.linearMap ℚ _

/-- `ε ∘ η = id`. -/
theorem counit_unit (c : AbelianVarietyCohomology.{0} Unit) (r : ℚ) : counit c (unit c r) = r := by
  simp only [counit, unit, LinearMap.comp_apply, DirectSum.component.lof_self,
    Algebra.linearMap_apply, AlgHom.toLinearMap_apply]
  exact ExteriorAlgebra.algebraMap_leftInverse _ r

/-- `ε(1) = 1`. -/
theorem counit_lof_one (c : AbelianVarietyCohomology.{0} Unit) :
    counit c (lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () 1) = 1 := by
  rw [counit, LinearMap.comp_apply, DirectSum.component.lof_self, AlgHom.toLinearMap_apply,
    map_one]

/-- `η(1) = 1`. -/
theorem unit_one (c : AbelianVarietyCohomology.{0} Unit) :
    unit c 1 = lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () 1 := by
  rw [unit, LinearMap.comp_apply, Algebra.linearMap_apply, map_one]

/-- The complexified `ε` kills `H*(V)^{p,q}` for `(p, q) ≠ (0, 0)`. -/
theorem counit_baseChange_eq_zero (c : AbelianVarietyCohomology.{0} Unit) {pq : ℤ × ℤ}
    (hpq : pq ≠ (0, 0)) {x : ℂ ⊗[ℚ] (⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj)}
    (hx : x ∈ c.hodge.component pq) : (counit c).baseChange ℂ x = 0 := by
  rw [c.component_eq] at hx
  refine (Submodule.span_le (p := LinearMap.ker ((counit c).baseChange ℂ))).2 ?_ hx
  rintro _ ⟨i, l, -, hsum, rfl⟩
  cases i
  cases l with
  | nil => exact absurd hsum.symm hpq
  | cons a l =>
    rw [SetLike.mem_coe, LinearMap.mem_ker, counit, LinearMap.baseChange_comp,
      LinearMap.comp_apply, component_baseChange_lof, List.map_cons, List.prod_cons,
      algebraMapInv_baseChange_ι_mul]

/-- The unit class `1 ⊗ 1` has type `(0, 0)`. -/
theorem one_tmul_lof_one_mem (c : AbelianVarietyCohomology.{0} Unit) :
    (1 : ℂ) ⊗ₜ[ℚ] lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () 1 ∈
      c.hodge.component (0, 0) := by
  rw [c.component_eq]
  refine Submodule.subset_span ⟨(), [], List.forall_mem_nil _, rfl, ?_⟩
  rw [List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul]

/-- A trivial action is carried to a trivial action by an isomorphism of representations. -/
theorem ρ_eq_one_of_iso {G : Type} [Monoid G] {V W : FDRep ℚ G} (i : V ≅ W) (γ : G)
    (h : V.ρ γ = 1) : W.ρ γ = 1 := by
  rw [FDRep.Iso.conj_ρ i γ, h]
  exact LinearEquiv.conj_id _

/-- `h¹(E)` for the elliptic curve `E = ℂ/ℤ[i]`. -/
def hOneElliptic : AbelianMotive.{0} := ofDegree ellipticCohomology 1

/-- The Tate motive `(pt, id, k)`, whose realization is `ℚ(k)`. -/
def tateMotive (k : ℤ) : AbelianMotive.{0} where
  index := Unit
  cohomology := pointCohomology
  e := HodgeStructure.Hom.id _
  isIdempotentElem := LinearMap.id_comp _
  m := k

/-- The motive `(E, id, 0)` of `E = ℂ/ℤ[i]`, all of `H*(E, ℚ)`. -/
def ellipticMotive : AbelianMotive.{0} where
  index := Unit
  cohomology := ellipticCohomology
  e := HodgeStructure.Hom.id _
  isIdempotentElem := LinearMap.id_comp _
  m := 0

/-- The inclusion `h¹(E) → (E, id, 0)` of the summand `H¹(E, ℚ) ⊆ H*(E, ℚ)`, `g = e₁`: a morphism
between two distinct non-unit motives, with `g ∘ e₁ = e₁ ∘ e₁ = g` and `id ∘ g = g`. -/
def hOneInclElliptic : AbelianMotive.Hom hOneElliptic ellipticMotive where
  hom := ⟨(ofDegree ellipticCohomology 1).e.toLinearMap, fun pq x hx =>
    (ofDegree ellipticCohomology 1).e.map_component (pq + (0, 0)) x hx⟩
  comp_e := (ofDegree ellipticCohomology 1).isIdempotentElem
  e_comp := LinearMap.id_comp _

/-- (Degenerate) `(V, 0, m)` is a zero object: every morphism into it is zero.
Catalogue: nt-def-abelian-motive. -/
theorem hom_eq_zero_of_e_eq_zero {M N : AbelianMotive.{0}} (f : M ⟶ N)
    (h : N.e.toLinearMap = 0) : f.hom.toLinearMap = 0 := by
  rw [← f.e_comp, h, LinearMap.zero_comp]

/-- `H*(pt ⊔ pt, ℚ) = ℚ ⊕ ℚ` is pure of type `(0, 0)`: both summands count.
Catalogue: nt-def-abelian-motive. -/
theorem sum_pointCohomology_component_zero :
    (pointCohomology.sum pointCohomology).hodge.component (0, 0) = ⊤ := by
  show _ ⊓ _ = _
  rw [pointCohomology_hodge, pureOfType_component, if_pos rfl, Submodule.comap_top,
    Submodule.comap_top]
  exact top_inf_eq _

/-- The direct sum `(pt, id, 0) ⊕ (pt, id, 0) = (pt ⊔ pt, id + id, 0)`: its cohomology
`H*(pt ⊔ pt, ℚ)` is pure of type `(0, 0)`.
Catalogue: nt-def-abelian-motive. -/
theorem sum_tateMotive_zero_component :
    (sum (tateMotive 0) (tateMotive 0) rfl).cohomology.hodge.component (0, 0) = ⊤ :=
  sum_pointCohomology_component_zero

section SumSummands

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  (c : AbelianVarietyCohomology ι) (c' : AbelianVarietyCohomology ι')

/-- (Characterisation) `H*(V) → H*(V ⊔ V')` sends the class of `Vᵢ` to that of `Sum.inl i`.
Catalogue: nt-def-abelian-motive. -/
theorem sumInl_lof (i : ι) (y : ExteriorAlgebra ℚ (c.cohomologyOne i).obj) :
    c.sumInl c' (lof ℚ ι (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i y) =
      lof ℚ (ι ⊕ ι')
        (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
          (Sum.inl i) y :=
  toModule_lof ℚ (M := fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i y

/-- (Characterisation) `H*(V') → H*(V ⊔ V')` sends the class of `V'ⱼ` to that of `Sum.inr j`.
Catalogue: nt-def-abelian-motive. -/
theorem sumInr_lof (j : ι') (y : ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) :
    c.sumInr c' (lof ℚ ι' (fun j => ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) j y) =
      lof ℚ (ι ⊕ ι')
        (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
          (Sum.inr j) y :=
  toModule_lof ℚ (M := fun j => ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) j y

/-- (Characterisation) Restriction to `V` keeps the classes of `V`.
Catalogue: nt-def-abelian-motive. -/
theorem sumFst_lof_inl (i : ι) (y : ExteriorAlgebra ℚ (c.cohomologyOne i).obj) :
    c.sumFst c' (lof ℚ (ι ⊕ ι')
        (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
          (Sum.inl i) y) =
      lof ℚ ι (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) i y :=
  toModule_lof ℚ
    (M := fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
      (Sum.inl i) y

/-- (Characterisation) Restriction to `V` kills the classes of `V'`.
Catalogue: nt-def-abelian-motive. -/
theorem sumFst_lof_inr (j : ι') (y : ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) :
    c.sumFst c' (lof ℚ (ι ⊕ ι')
        (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
          (Sum.inr j) y) = 0 :=
  toModule_lof ℚ
    (M := fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
      (Sum.inr j) y

/-- (Characterisation) Restriction to `V'` kills the classes of `V`.
Catalogue: nt-def-abelian-motive. -/
theorem sumSnd_lof_inl (i : ι) (y : ExteriorAlgebra ℚ (c.cohomologyOne i).obj) :
    c.sumSnd c' (lof ℚ (ι ⊕ ι')
        (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
          (Sum.inl i) y) = 0 :=
  toModule_lof ℚ
    (M := fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
      (Sum.inl i) y

/-- (Characterisation) Restriction to `V'` keeps the classes of `V'`.
Catalogue: nt-def-abelian-motive. -/
theorem sumSnd_lof_inr (j : ι') (y : ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) :
    c.sumSnd c' (lof ℚ (ι ⊕ ι')
        (fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
          (Sum.inr j) y) =
      lof ℚ ι' (fun j => ExteriorAlgebra ℚ (c'.cohomologyOne j).obj) j y :=
  toModule_lof ℚ
    (M := fun k => ExteriorAlgebra ℚ (Sum.elim c.cohomologyOne c'.cohomologyOne k).obj)
      (Sum.inr j) y

end SumSummands

/-- For `pt ⊔ pt`, the summand maps at the unit classes: `inl 1 = 1_{inl}`,
`inr 1 = 1_{inr}`, `fst 1_{inl} = 1`, `snd 1_{inr} = 1` (none of them the zero map).
Catalogue: nt-def-abelian-motive. -/
theorem sum_pointCohomology_summands :
    pointCohomology.sumInl pointCohomology
        (lof ℚ Unit (fun i => ExteriorAlgebra ℚ (pointCohomology.cohomologyOne i).obj) () 1) =
      lof ℚ (Unit ⊕ Unit) (fun k => ExteriorAlgebra ℚ
        (Sum.elim pointCohomology.cohomologyOne pointCohomology.cohomologyOne k).obj)
          (Sum.inl ()) 1 ∧
    pointCohomology.sumInr pointCohomology
        (lof ℚ Unit (fun i => ExteriorAlgebra ℚ (pointCohomology.cohomologyOne i).obj) () 1) =
      lof ℚ (Unit ⊕ Unit) (fun k => ExteriorAlgebra ℚ
        (Sum.elim pointCohomology.cohomologyOne pointCohomology.cohomologyOne k).obj)
          (Sum.inr ()) 1 ∧
    pointCohomology.sumFst pointCohomology (lof ℚ (Unit ⊕ Unit) (fun k => ExteriorAlgebra ℚ
        (Sum.elim pointCohomology.cohomologyOne pointCohomology.cohomologyOne k).obj)
          (Sum.inl ()) 1) =
      lof ℚ Unit (fun i => ExteriorAlgebra ℚ (pointCohomology.cohomologyOne i).obj) () 1 ∧
    pointCohomology.sumSnd pointCohomology (lof ℚ (Unit ⊕ Unit) (fun k => ExteriorAlgebra ℚ
        (Sum.elim pointCohomology.cohomologyOne pointCohomology.cohomologyOne k).obj)
          (Sum.inr ()) 1) =
      lof ℚ Unit (fun i => ExteriorAlgebra ℚ (pointCohomology.cohomologyOne i).obj) () 1 :=
  ⟨sumInl_lof _ _ () 1, sumInr_lof _ _ () 1, sumFst_lof_inl _ _ () 1,
    sumSnd_lof_inr _ _ () 1⟩

/-- (Characterisation) The idempotent `e + e'` of `(V, e, m) ⊕ (V', e', m)` is `e` on the summand
`H*(V)` and `e'` on the summand `H*(V')`.
Catalogue: nt-def-abelian-motive. -/
theorem sum_e_lof (M N : AbelianMotive.{0}) (h : M.m = N.m) :
    (∀ (i : M.index) (y : ExteriorAlgebra ℚ (M.cohomology.cohomologyOne i).obj),
      (sum M N h).e.toLinearMap (lof ℚ (M.index ⊕ N.index) (fun k => ExteriorAlgebra ℚ
        (Sum.elim M.cohomology.cohomologyOne N.cohomology.cohomologyOne k).obj) (Sum.inl i) y) =
      M.cohomology.sumInl N.cohomology (M.e.toLinearMap (lof ℚ M.index
        (fun i => ExteriorAlgebra ℚ (M.cohomology.cohomologyOne i).obj) i y))) ∧
    (∀ (j : N.index) (y : ExteriorAlgebra ℚ (N.cohomology.cohomologyOne j).obj),
      (sum M N h).e.toLinearMap (lof ℚ (M.index ⊕ N.index) (fun k => ExteriorAlgebra ℚ
        (Sum.elim M.cohomology.cohomologyOne N.cohomology.cohomologyOne k).obj) (Sum.inr j) y) =
      M.cohomology.sumInr N.cohomology (N.e.toLinearMap (lof ℚ N.index
        (fun j => ExteriorAlgebra ℚ (N.cohomology.cohomologyOne j).obj) j y))) := by
  have he : ∀ x, (sum M N h).e.toLinearMap x =
      M.cohomology.sumInl N.cohomology (M.e.toLinearMap (M.cohomology.sumFst N.cohomology x)) +
        M.cohomology.sumInr N.cohomology (N.e.toLinearMap (M.cohomology.sumSnd N.cohomology x)) :=
    fun _ => rfl
  refine ⟨fun i y => (he _).trans ?_, fun j y => (he _).trans ?_⟩
  · rw [sumFst_lof_inl, sumSnd_lof_inl, map_zero, map_zero, add_zero]
  · rw [sumFst_lof_inr, sumSnd_lof_inr, map_zero, map_zero, zero_add]

/-- (Characterisation) `e₁` fixes the classes of `H¹(Vⱼ) ⊆ H*(V)`.
Catalogue: nt-con-motive-h-i-a-of-an-abelian-variety. -/
theorem ofDegree_one_lof_ι {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : AbelianVarietyCohomology ι) (j : ι) (x : (c.cohomologyOne j).obj) :
    (ofDegree c 1).e.toLinearMap (lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j
      (ExteriorAlgebra.ι ℚ x)) = lof ℚ ι _ j (ExteriorAlgebra.ι ℚ x) := by
  show DirectSum.lmap (fun j => GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj)
    1) (lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j (ExteriorAlgebra.ι ℚ x)) =
    lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j (ExteriorAlgebra.ι ℚ x)
  rw [DirectSum.lmap_lof, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same
    (ℳ := fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) (hx := ι_mem_one x)]

/-- For `E = ℂ/ℤ[i]`, `h¹(E)` carries `H¹(E, ℚ)`: `e₁` fixes its classes.
Catalogue: nt-con-motive-h-i-a-of-an-abelian-variety. -/
theorem ofDegree_elliptic_one_lof_ι (x : (ellipticCohomology.cohomologyOne ()).obj) :
    (ofDegree ellipticCohomology 1).e.toLinearMap (lof ℚ Unit
      (fun j => ExteriorAlgebra ℚ (ellipticCohomology.cohomologyOne j).obj) ()
        (ExteriorAlgebra.ι ℚ x)) = lof ℚ Unit
          (fun j => ExteriorAlgebra ℚ (ellipticCohomology.cohomologyOne j).obj) ()
            (ExteriorAlgebra.ι ℚ x) :=
  ofDegree_one_lof_ι ellipticCohomology () x

/-- (Characterisation) `e₀` kills `H¹`: `h⁰` is not `h¹`.
Catalogue: nt-con-motive-h-i-a-of-an-abelian-variety. -/
theorem ofDegree_zero_lof_ι {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : AbelianVarietyCohomology ι) (j : ι) (x : (c.cohomologyOne j).obj) :
    (ofDegree c 0).e.toLinearMap (lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j
      (ExteriorAlgebra.ι ℚ x)) = 0 := by
  show DirectSum.lmap (fun j => GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj)
    0) (lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j (ExteriorAlgebra.ι ℚ x)) = 0
  rw [DirectSum.lmap_lof, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne
    (ℳ := fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) (hx := ι_mem_one x) (hij := one_ne_zero),
    map_zero]

/-- `h⁰(V)` contains the unit class (the trivial motive), `h¹(V)` does not.
Catalogue: nt-con-motive-h-i-a-of-an-abelian-variety. -/
theorem ofDegree_lof_one {ι : Type} [Fintype ι] [DecidableEq ι]
    (c : AbelianVarietyCohomology ι) (j : ι) :
    (ofDegree c 0).e.toLinearMap (lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j 1)
      = lof ℚ ι _ j 1 ∧ (ofDegree c 1).e.toLinearMap (lof ℚ ι _ j 1) = 0 := by
  constructor
  · show DirectSum.lmap (fun j => GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj)
    0) (lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j 1) =
      lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j 1
    rw [DirectSum.lmap_lof, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same
      (ℳ := fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) (hx := SetLike.one_mem_graded _)]
  · show DirectSum.lmap (fun j => GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj)
    1) (lof ℚ ι (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) j 1) = 0
    rw [DirectSum.lmap_lof, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_ne
      (ℳ := fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) (hx := SetLike.one_mem_graded _)
      (hij := zero_ne_one), map_zero]

/-- On `(pt, id, 0) ⊕ h¹(E)`, `E = ℂ/ℤ[i]`, the idempotent `id + e₁` fixes the unit class
of the first summand, kills the unit class of the second (`e₁` kills `H⁰(E)`), and fixes the
classes of `H¹(E)` in the second: both summands are read, and `e + e'` is not the identity.
Catalogue: nt-def-abelian-motive. -/
theorem sum_tateMotive_hOneElliptic_e (x : (ellipticCohomology.cohomologyOne ()).obj) :
    (sum (tateMotive 0) hOneElliptic rfl).e.toLinearMap (lof ℚ (Unit ⊕ Unit)
        (fun k => ExteriorAlgebra ℚ
          (Sum.elim pointCohomology.cohomologyOne ellipticCohomology.cohomologyOne k).obj)
        (Sum.inl ()) (1 : ExteriorAlgebra ℚ (pointCohomology.cohomologyOne ()).obj)) =
      lof ℚ (Unit ⊕ Unit) (fun k => ExteriorAlgebra ℚ
          (Sum.elim pointCohomology.cohomologyOne ellipticCohomology.cohomologyOne k).obj)
        (Sum.inl ()) (1 : ExteriorAlgebra ℚ (pointCohomology.cohomologyOne ()).obj) ∧
    (sum (tateMotive 0) hOneElliptic rfl).e.toLinearMap (lof ℚ (Unit ⊕ Unit)
        (fun k => ExteriorAlgebra ℚ
          (Sum.elim pointCohomology.cohomologyOne ellipticCohomology.cohomologyOne k).obj)
        (Sum.inr ()) (1 : ExteriorAlgebra ℚ (ellipticCohomology.cohomologyOne ()).obj)) = 0 ∧
    (sum (tateMotive 0) hOneElliptic rfl).e.toLinearMap (lof ℚ (Unit ⊕ Unit)
        (fun k => ExteriorAlgebra ℚ
          (Sum.elim pointCohomology.cohomologyOne ellipticCohomology.cohomologyOne k).obj)
        (Sum.inr ()) (ExteriorAlgebra.ι ℚ x)) =
      lof ℚ (Unit ⊕ Unit) (fun k => ExteriorAlgebra ℚ
          (Sum.elim pointCohomology.cohomologyOne ellipticCohomology.cohomologyOne k).obj)
        (Sum.inr ()) (ExteriorAlgebra.ι ℚ x) := by
  obtain ⟨hl, hr⟩ := sum_e_lof (tateMotive 0) hOneElliptic rfl
  refine ⟨(hl () 1).trans (sumInl_lof _ _ () 1), (hr () 1).trans ?_, (hr () _).trans ?_⟩
  · exact (congrArg (pointCohomology.sumInr ellipticCohomology)
      (ofDegree_lof_one ellipticCohomology ()).2).trans (map_zero _)
  · exact (congrArg (pointCohomology.sumInr ellipticCohomology)
      (ofDegree_elliptic_one_lof_ι x)).trans (sumInr_lof _ _ () _)

/-- `H(pt, id, 1) = ℚ(1)` is of type `(-1, -1)`.
Catalogue: nt-con-hodge-realization-h-v-e-m-of-an-abelian-motive. -/
theorem realization_tateMotive_one : (tateMotive 1).realization.component (-1, -1) = ⊤ := by
  change Submodule.comap _ (pointCohomology.hodge.component ((-1, -1) + (1, 1))) = ⊤
  rw [pointCohomology_hodge, pureOfType_component,
    if_pos (by ext <;> simp only [Prod.fst_add, Prod.snd_add, neg_add_cancel])]
  exact Submodule.comap_top _

/-- `H(pt, id, -1) = ℚ(-1)` is of type `(1, 1)` (a negative Tate twist).
Catalogue: nt-con-hodge-realization-h-v-e-m-of-an-abelian-motive. -/
theorem realization_tateMotive_neg_one : (tateMotive (-1)).realization.component (1, 1) = ⊤ := by
  change Submodule.comap _ (pointCohomology.hodge.component ((1, 1) + (-1, -1))) = ⊤
  rw [pointCohomology_hodge, pureOfType_component,
    if_pos (by ext <;> simp only [Prod.fst_add, Prod.snd_add, add_neg_cancel])]
  exact Submodule.comap_top _

/-- (Characterisation) `H` preserves identities.
Catalogue: nt-con-hodge-realization-h-v-e-m-of-an-abelian-motive. -/
theorem realizationMap_id (M : AbelianMotive.{0}) :
    (realizationMap (𝟙 M)).toLinearMap = LinearMap.id :=
  LinearMap.ext fun ⟨_, z, hz⟩ => Subtype.ext (by
    subst hz
    exact (LinearMap.congr_fun M.isIdempotentElem _).trans
      (LinearMap.congr_fun M.isIdempotentElem z))

/-- (Characterisation) `H` preserves composition.
Catalogue: nt-con-hodge-realization-h-v-e-m-of-an-abelian-motive. -/
theorem realizationMap_comp {M N P : AbelianMotive.{0}} (f : M ⟶ N) (g : N ⟶ P) :
    (realizationMap (f ≫ g)).toLinearMap =
      (realizationMap g).toLinearMap ∘ₗ (realizationMap f).toLinearMap :=
  LinearMap.ext fun _ => Subtype.ext
    (congrArg P.e.toLinearMap (LinearMap.congr_fun g.comp_e _).symm)

/-- For `σ_* = -1` on `V_f = 𝔸_f`, `σ` acts on `H¹ = Hom(⋀¹ V_f, 𝔸_f)` through
`⋀¹(σ_*⁻¹)`: `(σf)(ι 1) = f(ι(-1))`.
Catalogue: nt-con-natural-isomorphism-on-a-f-cohomology-of-an-abelian-variety. -/
theorem dualExteriorPowerCongr_neg (f : Module.Dual 𝔸f (⋀[𝔸f]^1 𝔸f)) :
    LinearEquiv.dualExteriorPowerCongr 1 (LinearEquiv.neg 𝔸f : 𝔸f ≃ₗ[𝔸f] 𝔸f) f
      (exteriorPower.ιMulti 𝔸f 1 fun _ => 1) = f (exteriorPower.ιMulti 𝔸f 1 fun _ => -1) := by
  change f (exteriorPower.map 1 (LinearEquiv.neg 𝔸f : 𝔸f ≃ₗ[𝔸f] 𝔸f).symm.toLinearMap
    (exteriorPower.ιMulti 𝔸f 1 fun _ => 1)) = _
  rw [exteriorPower.map_apply_ιMulti]
  rfl

/-- (Agreement) For `σ_* = id`, `σ` is Mathlib's transpose `LinearEquiv.dualMap` of the identity.
Catalogue: nt-con-natural-isomorphism-on-a-f-cohomology-of-an-abelian-variety. -/
theorem dualExteriorPowerCongr_refl (n : ℕ) :
    LinearEquiv.dualExteriorPowerCongr n (LinearEquiv.refl 𝔸f 𝔸f) =
      LinearEquiv.dualMap (LinearEquiv.refl 𝔸f (⋀[𝔸f]^n 𝔸f)) :=
  LinearEquiv.ext fun f => LinearMap.ext fun x => by
    change f (exteriorPower.map n (LinearEquiv.refl 𝔸f 𝔸f).symm.toLinearMap x) = f x
    rw [LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, exteriorPower.map_id,
      LinearMap.id_apply]

/-- `(𝟭, λ)` for `ᴸG = Gal(F̃/F)`, `Mot(F) = Rep(Gal(F̃/F)) = ModuleCat ℚ` (the trivial case). -/
def trivialPair : MotivicLanglandsPair (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ)) where
  T := 𝟭 _
  κ := Functor.leftUnitor _

/-- (Characterisation) For trivial `Ĝ` (`ᴸG/Ĝ = ᴸG`, inflation the identity) there is exactly one
motivic Langlands parameter: `(T, κ) ≅ (T', κ')` through `κ'⁻¹ ∘ κ`.
Catalogue: nt-def-motivic-langlands-parameter. -/
theorem subsingleton_motivicLanglandsParameter {C D : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [Preadditive C] [Linear ℚ C] [Category D] [MonoidalCategory D]
    [BraidedCategory D] [Preadditive D] [Linear ℚ D] (A : C ⥤ D) [A.Braided] :
    Subsingleton (MotivicLanglandsParameter (𝟭 C) A) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨P, rfl⟩ := Quot.exists_rep x
  obtain ⟨Q, rfl⟩ := Quot.exists_rep y
  refine Quot.sound ⟨P.T.leftUnitor.symm ≪≫ P.κ ≪≫ Q.κ.symm ≪≫ Q.T.leftUnitor, ?_, ?_⟩
  · simp only [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  · ext X
    simp only [Functor.comp_obj, Functor.id_obj, Functor.isoWhiskerLeft_trans, Iso.trans_assoc,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.leftUnitor_inv_app, Functor.leftUnitor_hom_app,
      Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]

/-- Over `ModuleCat ℚ` with trivial `Ĝ`, every parameter is the class of `(𝟭, λ)`.
Catalogue: nt-def-motivic-langlands-parameter. -/
theorem motivicLanglandsParameter_moduleCat_eq
    (x : MotivicLanglandsParameter (𝟭 (ModuleCat.{0} ℚ)) (𝟭 (ModuleCat.{0} ℚ))) :
    x = Quot.mk _ trivialPair :=
  @Subsingleton.elim _ (subsingleton_motivicLanglandsParameter _) _ _

/-- `e_k` as an endomorphism of `H*(V)`. -/
def eDeg (c : AbelianVarietyCohomology.{0} Unit) (k : ℕ) :
    (⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj) →ₗ[ℚ]
      ⨁ i, ExteriorAlgebra ℚ (c.cohomologyOne i).obj :=
  (ofDegree c k).e.toLinearMap

/-- `e_k` is idempotent. -/
theorem eDeg_comp_eDeg (c : AbelianVarietyCohomology.{0} Unit) (k : ℕ) :
    eDeg c k ∘ₗ eDeg c k = eDeg c k :=
  (ofDegree c k).isIdempotentElem

/-- `e_k` on a class of the (one) component: its degree-`k` part. -/
theorem ofDegree_e_lof (c : AbelianVarietyCohomology.{0} Unit) (k : ℕ)
    (w : ExteriorAlgebra ℚ (c.cohomologyOne ()).obj) :
    (ofDegree c k).e.toLinearMap (lof ℚ Unit (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj)
      () w) = lof ℚ Unit (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) ()
        (GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne ()).obj) k w) := by
  show DirectSum.lmap (fun j => GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj)
    k) (lof ℚ Unit (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) () w) = _
  rw [DirectSum.lmap_lof]

/-- `e₀` fixes the unit classes. -/
theorem ofDegree_zero_e_unit (c : AbelianVarietyCohomology.{0} Unit) (r : ℚ) :
    eDeg c 0 (unit c r) = unit c r := by
  show DirectSum.lmap (fun j => GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj)
    0) (lof ℚ Unit (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) () (algebraMap ℚ _ r)) =
    lof ℚ Unit (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) () (algebraMap ℚ _ r)
  rw [DirectSum.lmap_lof, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same
    (ℳ := fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne ()).obj) (hx := SetLike.algebraMap_mem_graded _ r)]

/-- `e₀ = η ∘ ε` on `H*(V)`. -/
theorem ofDegree_zero_e_eq (c : AbelianVarietyCohomology.{0} Unit) :
    unit c ∘ₗ counit c ∘ₗ eDeg c 0 = eDeg c 0 := by
  refine DirectSum.linearMap_ext (R := ℚ) fun j =>
    LinearMap.ext fun (w : ExteriorAlgebra ℚ (c.cohomologyOne j).obj) => ?_
  cases j
  obtain ⟨r, hr⟩ := exists_algebraMap_eq_of_mem_zero
    (DirectSum.decompose (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne ()).obj) w 0).2
  have he : (ofDegree c 0).e.toLinearMap
      (lof ℚ Unit (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) () w) = unit c r := by
    show DirectSum.lmap (fun j => GradedAlgebra.proj
      (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne j).obj) 0) _ = _
    rw [DirectSum.lmap_lof, GradedAlgebra.proj_apply, ← hr]
    rfl
  change unit c (counit c ((ofDegree c 0).e.toLinearMap (lof ℚ Unit
    (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) () w))) = (ofDegree c 0).e.toLinearMap
      (lof ℚ Unit (fun j => ExteriorAlgebra ℚ (c.cohomologyOne j).obj) () w)
  rw [he, counit_unit]

/-- `h⁰(V) → (pt, id, 0)`: the coefficient of the unit class. -/
def hZeroCounit (c : AbelianVarietyCohomology.{0} Unit) : ofDegree c 0 ⟶ tateMotive 0 where
  hom := ⟨unit pointCohomology ∘ₗ counit c ∘ₗ eDeg c 0, fun pq x hx => by
    have he : (eDeg c 0).baseChange ℂ x ∈ c.hodge.component (pq + (0, 0)) :=
      (ofDegree c 0).e.map_component (pq + (0, 0)) x hx
    show (unit pointCohomology ∘ₗ counit c ∘ₗ eDeg c 0).baseChange ℂ x ∈
      (pureOfType ℚ _ 0).component (pq + (0, 0))
    rw [pureOfType_component]
    split_ifs with h0
    · exact Submodule.mem_top
    · rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
      show (unit pointCohomology).baseChange ℂ ((counit c).baseChange ℂ
        ((eDeg c 0).baseChange ℂ x)) ∈ _
      rw [counit_baseChange_eq_zero c h0 he, map_zero]
      exact zero_mem _⟩
  comp_e := by
    show (unit pointCohomology ∘ₗ counit c ∘ₗ eDeg c 0) ∘ₗ eDeg c 0 =
      unit pointCohomology ∘ₗ counit c ∘ₗ eDeg c 0
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, eDeg_comp_eDeg]
  e_comp := LinearMap.id_comp _

/-- `(pt, id, 0) → h⁰(V)`: the unit inclusion. -/
def hZeroUnit (c : AbelianVarietyCohomology.{0} Unit) : tateMotive 0 ⟶ ofDegree c 0 where
  hom := ⟨unit c ∘ₗ counit pointCohomology, fun pq x hx => by
    change x ∈ (pureOfType ℚ _ 0).component (pq + (0, 0)) at hx
    show (unit c ∘ₗ counit pointCohomology).baseChange ℂ x ∈ c.hodge.component (pq + (0, 0))
    rw [pureOfType_component] at hx
    split_ifs at hx with h0
    · rw [h0]
      obtain ⟨a, rfl⟩ := tensor_directSum_unit_eq x
      erw [map_smul, LinearMap.baseChange_tmul, LinearMap.comp_apply, counit_lof_one, unit_one]
      exact Submodule.smul_mem _ a (one_tmul_lof_one_mem c)
    · erw [(Submodule.mem_bot ℂ).1 hx, map_zero]
      exact zero_mem _⟩
  comp_e := LinearMap.comp_id _
  e_comp := LinearMap.ext fun x => ofDegree_zero_e_unit c (counit pointCohomology x)

/-- `η ∘ ε ∘ e₀ = e₀` through `(pt, id, 0)`. -/
theorem hZero_hom_inv (c : AbelianVarietyCohomology.{0} Unit) :
    (unit c ∘ₗ counit pointCohomology) ∘ₗ
      (unit pointCohomology ∘ₗ counit c ∘ₗ eDeg c 0) = eDeg c 0 :=
  LinearMap.ext fun x => by
    show unit c (counit pointCohomology (unit pointCohomology (counit c (eDeg c 0 x)))) =
      eDeg c 0 x
    rw [counit_unit]
    exact LinearMap.congr_fun (ofDegree_zero_e_eq c) x

/-- `(pt, id, 0) → h⁰(V) → (pt, id, 0)` is the identity. -/
theorem hZero_inv_hom (c : AbelianVarietyCohomology.{0} Unit) :
    (unit pointCohomology ∘ₗ counit c ∘ₗ eDeg c 0) ∘ₗ
      (unit c ∘ₗ counit pointCohomology) = LinearMap.id :=
  LinearMap.ext fun x => by
    obtain ⟨r, rfl⟩ := directSum_unit_eq x
    show unit pointCohomology (counit c (eDeg c 0 (unit c (counit pointCohomology
      (r • lof ℚ Unit (fun i => ExteriorAlgebra ℚ (pointCohomology.cohomologyOne i).obj) () 1))))) =
        r • lof ℚ Unit (fun i => ExteriorAlgebra ℚ (pointCohomology.cohomologyOne i).obj) () 1
    rw [map_smul, counit_lof_one, map_smul, map_smul, ofDegree_zero_e_unit, map_smul, counit_unit,
      map_smul, unit_one]

/-- `h⁰(V) ≅ (pt, id, 0)` in `AM`. -/
def hZeroIso (c : AbelianVarietyCohomology.{0} Unit) : ofDegree c 0 ≅ tateMotive 0 where
  hom := hZeroCounit c
  inv := hZeroUnit c
  hom_inv_id := Hom.ext (HodgeStructure.Hom.ext (hZero_hom_inv c))
  inv_hom_id := Hom.ext (HodgeStructure.Hom.ext (hZero_inv_hom c))

/-- The unit inclusion `(pt, id, 0) → h⁰(E)` for `E = ℂ/ℤ[i]`: a morphism of abelian motives
between distinct objects, not an identity. -/
def unitHZeroElliptic : AbelianMotive.Hom (tateMotive 0) (ofDegree ellipticCohomology 0) :=
  hZeroUnit ellipticCohomology

/-- `H¹(V) → e₁H*(V)`, `w ↦ ι(w)`. -/
def hOneIncl (c : AbelianVarietyCohomology.{0} Unit) :
    (c.cohomologyOne ()).obj →ₗ[ℚ] LinearMap.range (ofDegree c 1).e.toLinearMap :=
  (lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
    ExteriorAlgebra.ι ℚ).codRestrict _ fun w => ⟨_, ofDegree_one_lof_ι c () w⟩

/-- `e₁H*(V) → H¹(V)`, `ι⁻¹` of the component. -/
def hOneProj (c : AbelianVarietyCohomology.{0} Unit) :
    LinearMap.range (ofDegree c 1).e.toLinearMap →ₗ[ℚ] (c.cohomologyOne ()).obj :=
  ExteriorAlgebra.ιInv ∘ₗ
    DirectSum.component ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
      (LinearMap.range (ofDegree c 1).e.toLinearMap).subtype

/-- `H¹(V, ℚ) → H(h¹(V))`: a class of `H¹(V) ⊆ H*(V)`. -/
def hOneRealizationInv (c : AbelianVarietyCohomology.{0} Unit) :
    HodgeStructure.Hom (c.cohomologyOne ()).obj.hodge (ofDegree c 1).realization where
  toLinearMap := hOneIncl c
  map_component pq x hx := by
    show (LinearMap.range (ofDegree c 1).e.toLinearMap).subtype.baseChange ℂ
      ((hOneIncl c).baseChange ℂ x) ∈ c.hodge.component (pq + (0, 0))
    have hsc : (LinearMap.range (ofDegree c 1).e.toLinearMap).subtype ∘ₗ hOneIncl c =
        lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
          ExteriorAlgebra.ι ℚ := LinearMap.ext fun _ => rfl
    have e1 : (lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
        ExteriorAlgebra.ι ℚ).baseChange ℂ x = (lof ℚ Unit
          (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) ()).baseChange ℂ
            ((ExteriorAlgebra.ι ℚ).baseChange ℂ x) :=
      LinearMap.congr_fun (LinearMap.baseChange_comp _ _) x
    rw [add_zero_zero, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hsc]
    refine (congrArg (· ∈ c.hodge.component pq) e1).mpr ?_
    rw [c.component_eq]
    refine Submodule.subset_span ⟨(), [(pq, x)], ?_, ?_, ?_⟩
    · simpa only [List.mem_singleton, forall_eq] using hx
    · rw [List.map_singleton, List.sum_singleton]
    · rw [List.map_singleton, List.prod_singleton]

/-- `H(h¹(V)) → H¹(V, ℚ)`: `ι⁻¹` of the component. -/
def hOneRealization (c : AbelianVarietyCohomology.{0} Unit) :
    HodgeStructure.Hom (ofDegree c 1).realization (c.cohomologyOne ()).obj.hodge where
  toLinearMap := hOneProj c
  map_component pq x hx := by
    change (LinearMap.range _).subtype.baseChange ℂ x ∈ c.hodge.component (pq + (0, 0)) at hx
    rw [add_zero_zero, c.component_eq] at hx
    have e2 : (hOneProj c).baseChange ℂ x = ExteriorAlgebra.ιInv.baseChange ℂ
        ((DirectSum.component ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
          (LinearMap.range (ofDegree c 1).e.toLinearMap).subtype).baseChange ℂ x) :=
      LinearMap.congr_fun (LinearMap.baseChange_comp _ _) x
    have e3 : (DirectSum.component ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
        (LinearMap.range (ofDegree c 1).e.toLinearMap).subtype).baseChange ℂ x =
          (DirectSum.component ℚ Unit
            (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) ()).baseChange ℂ
              ((LinearMap.range (ofDegree c 1).e.toLinearMap).subtype.baseChange ℂ x) :=
      LinearMap.congr_fun (LinearMap.baseChange_comp _ _) x
    show (hOneProj c).baseChange ℂ x ∈ (c.cohomologyOne ()).obj.hodge.component pq
    rw [e2, e3]
    show (LinearMap.range (ofDegree c 1).e.toLinearMap).subtype.baseChange ℂ x ∈
      ((c.cohomologyOne ()).obj.hodge.component pq).comap
        (ExteriorAlgebra.ιInv.baseChange ℂ ∘ₗ (DirectSum.component ℚ Unit
          (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) ()).baseChange ℂ)
    refine (Submodule.span_le (p := ((c.cohomologyOne ()).obj.hodge.component pq).comap
      (ExteriorAlgebra.ιInv.baseChange ℂ ∘ₗ (DirectSum.component ℚ Unit
        (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) ()).baseChange ℂ))).2 ?_ hx
    rintro _ ⟨i, l, hl, hsum, rfl⟩
    cases i
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, component_baseChange_lof]
    match l, hl, hsum with
    | [], _, _ =>
      rw [List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul,
        ιInv_one, TensorProduct.tmul_zero]
      exact zero_mem _
    | [a], hl, hsum =>
      rw [List.map_singleton, List.prod_singleton, ιInv_baseChange_ι]
      rw [List.map_singleton, List.sum_singleton] at hsum
      exact hsum ▸ hl a (List.mem_singleton_self a)
    | a :: b :: l, _, _ =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
        ιInv_baseChange_ι_mul_ι_mul]
      exact zero_mem _

/-- `H¹(V) → H(h¹(V)) → H¹(V)` is the identity. -/
theorem hOneRealization_comp_inv (c : AbelianVarietyCohomology.{0} Unit) :
    (hOneRealization c).toLinearMap ∘ₗ (hOneRealizationInv c).toLinearMap = LinearMap.id :=
  LinearMap.ext fun w => by
    change ExteriorAlgebra.ιInv (DirectSum.component ℚ Unit
      (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () (lof ℚ Unit
        (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () (ExteriorAlgebra.ι ℚ w))) = w
    rw [DirectSum.component.lof_self, ExteriorAlgebra.ι_leftInverse]

/-- `H(h¹(V)) → H¹(V) → H(h¹(V))` is the identity. -/
theorem hOneRealizationInv_comp (c : AbelianVarietyCohomology.{0} Unit) :
    (hOneRealizationInv c).toLinearMap ∘ₗ (hOneRealization c).toLinearMap = LinearMap.id := by
  have key : (lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
      ExteriorAlgebra.ι ℚ) ∘ₗ ExteriorAlgebra.ιInv ∘ₗ
        DirectSum.component ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () ∘ₗ
          (ofDegree c 1).e.toLinearMap = (ofDegree c 1).e.toLinearMap := by
    refine DirectSum.linearMap_ext (R := ℚ) fun j =>
      LinearMap.ext fun (w : ExteriorAlgebra ℚ (c.cohomologyOne j).obj) => ?_
    cases j
    obtain ⟨m, hm⟩ : (GradedAlgebra.proj (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne ()).obj) 1 w) ∈
        LinearMap.range (ExteriorAlgebra.ι ℚ) := by
      simpa only [GradedAlgebra.proj_apply, pow_one] using
        (DirectSum.decompose (fun n : ℕ => ⋀[ℚ]^n (c.cohomologyOne ()).obj) w 1).2
    change lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) ()
      (ExteriorAlgebra.ι ℚ (ExteriorAlgebra.ιInv (DirectSum.component ℚ Unit
        (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) ()
          ((ofDegree c 1).e.toLinearMap (lof ℚ Unit
            (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () w))))) =
              (ofDegree c 1).e.toLinearMap
                (lof ℚ Unit (fun i => ExteriorAlgebra ℚ (c.cohomologyOne i).obj) () w)
    rw [ofDegree_e_lof, ← hm, DirectSum.component.lof_self, ExteriorAlgebra.ι_leftInverse]
  refine LinearMap.ext fun ⟨_, z, hz⟩ => Subtype.ext ?_
  subst hz
  exact LinearMap.congr_fun key z

/-- (Characterisation) `AM` is `ℚ`-linear and not trivially so: `2 • 𝟙 ≠ 𝟙` on `h¹(E)`.
Catalogue: nt-def-abelian-motive. -/
theorem two_smul_id_hOneElliptic_ne : (2 : ℚ) • 𝟙 hOneElliptic ≠ 𝟙 hOneElliptic := by
  intro h
  have h2 := LinearMap.congr_fun (congrArg (fun f : hOneElliptic ⟶ hOneElliptic =>
    f.hom.toLinearMap) h) (lof ℚ Unit _ ()
      (ExteriorAlgebra.ι ℚ (e0 : (ellipticCohomology.cohomologyOne ()).obj)))
  change (2 : ℚ) • (ofDegree ellipticCohomology 1).e.toLinearMap (lof ℚ Unit
    (fun j => ExteriorAlgebra ℚ (ellipticCohomology.cohomologyOne j).obj) ()
      (ExteriorAlgebra.ι ℚ (e0 : (ellipticCohomology.cohomologyOne ()).obj))) =
        (ofDegree ellipticCohomology 1).e.toLinearMap (lof ℚ Unit
        (fun j => ExteriorAlgebra ℚ (ellipticCohomology.cohomologyOne j).obj) ()
          (ExteriorAlgebra.ι ℚ (e0 : (ellipticCohomology.cohomologyOne ()).obj))) at h2
  erw [ofDegree_elliptic_one_lof_ι] at h2
  erw [two_smul, add_eq_right] at h2
  have h3 := congrArg (fun y => ExteriorAlgebra.ιInv (DirectSum.component ℚ Unit
    (fun j => ExteriorAlgebra ℚ (ellipticCohomology.cohomologyOne j).obj) () y)) h2
  simp only [DirectSum.component.lof_self] at h3
  erw [ExteriorAlgebra.ι_leftInverse, map_zero] at h3
  exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin 2 => ℚ) 0 1).symm.trans
    (congrFun h3 0))

/-- (Characterisation) `(pt, id, -1)` is an abelian motive: twists may be negative.
Catalogue: nt-def-abelian-motive. -/
theorem exists_m_eq_neg_one : ∃ M : AbelianMotive.{0}, M.m = -1 :=
  ⟨{ index := Unit, cohomology := pointCohomology, e := HodgeStructure.Hom.id _,
     isIdempotentElem := LinearMap.id_comp _, m := -1 }, rfl⟩

/-- (Characterisation) `Hom` respects twists: every morphism `(pt, id, 0) → (pt, id, 1)` is zero
(`ℚ(0) → ℚ(1)` has no nonzero Hodge map).
Catalogue: nt-def-abelian-motive. -/
theorem hom_tateMotive_zero_one_eq_zero (f : tateMotive 0 ⟶ tateMotive 1) :
    f.hom.toLinearMap = 0 := by
  refine LinearMap.ext fun v => one_tmul_injective ?_
  have h := f.hom.map_component (0, 0) ((1 : ℂ) ⊗ₜ v) (by
    change _ ∈ (pureOfType ℚ _ 0).component ((0, 0) + (0, 0))
    rw [pureOfType_component, if_pos (add_zero_zero _)]
    exact Submodule.mem_top)
  change _ ∈ (pureOfType ℚ _ 0).component ((0, 0) + (1, 1)) at h
  rw [pureOfType_component, if_neg (by decide)] at h
  erw [Submodule.mem_bot ℂ, LinearMap.baseChange_tmul] at h
  beta_reduce
  rw [LinearMap.zero_apply, TensorProduct.tmul_zero]
  exact h

/-- For `E = ℂ/ℤ[i]`, `h⁰(E) ≅ (pt, id, 0)` in `AM`: the unit inclusion and the
coefficient of the unit class are mutually inverse morphisms of abelian motives.
Catalogue: nt-con-motive-h-i-a-of-an-abelian-variety. -/
theorem hZeroUnit_elliptic_comp :
    hZeroUnit ellipticCohomology ≫ hZeroCounit ellipticCohomology = 𝟙 (tateMotive 0) ∧
      hZeroCounit ellipticCohomology ≫ hZeroUnit ellipticCohomology =
        𝟙 (ofDegree ellipticCohomology 0) :=
  ⟨(hZeroIso ellipticCohomology).inv_hom_id, (hZeroIso ellipticCohomology).hom_inv_id⟩

/-- For `E = ℂ/ℤ[i]`, `H(h¹(E)) ≅ H¹(E, ℚ)` as Hodge structures: the Hodge morphisms
`hOneRealization` and `hOneRealizationInv` are mutually inverse.
Catalogue: nt-con-hodge-realization-h-v-e-m-of-an-abelian-motive. -/
theorem realization_hOneElliptic_iso :
    (hOneRealization ellipticCohomology).toLinearMap ∘ₗ
        (hOneRealizationInv ellipticCohomology).toLinearMap = LinearMap.id ∧
      (hOneRealizationInv ellipticCohomology).toLinearMap ∘ₗ
        (hOneRealization ellipticCohomology).toLinearMap = LinearMap.id :=
  ⟨hOneRealization_comp_inv _, hOneRealizationInv_comp _⟩

/-- The unit `2` of `𝔸_f`. -/
def twoUnit : 𝔸fˣ := Units.map (algebraMap ℚ 𝔸f).toMonoidHom (Units.mk0 2 two_ne_zero)

/-- For `σ_* = 2` on `V_f = 𝔸_f`, `σ` acts on `H¹ = Hom(⋀¹ V_f, 𝔸_f)` through
`⋀¹(σ_*⁻¹)`: `(σf)(ι 1) = f(ι(1/2))` (transport by `⋀¹ σ_*` would give `f(ι 2)`).
Catalogue: nt-con-natural-isomorphism-on-a-f-cohomology-of-an-abelian-variety. -/
theorem dualExteriorPowerCongr_two (f : Module.Dual 𝔸f (⋀[𝔸f]^1 𝔸f)) :
    LinearEquiv.dualExteriorPowerCongr 1 (LinearEquiv.smulOfUnit twoUnit) f
      (exteriorPower.ιMulti 𝔸f 1 fun _ => 1) =
        f (exteriorPower.ιMulti 𝔸f 1 fun _ => algebraMap ℚ 𝔸f (1 / 2)) := by
  change f (exteriorPower.map 1 (LinearEquiv.smulOfUnit twoUnit).symm.toLinearMap
    (exteriorPower.ιMulti 𝔸f 1 fun _ => 1)) = _
  rw [exteriorPower.map_apply_ιMulti]
  congr 2
  funext
  simp only [Function.comp_apply, LinearEquiv.coe_coe, twoUnit, LinearEquiv.smulOfUnit,
    RingHom.toMonoidHom_eq_coe, DistribMulAction.toLinearEquiv_symm_apply]
  rw [Units.smul_def, smul_eq_mul, mul_one, Units.coe_map_inv, Units.val_inv_eq_inv_val,
    Units.val_mk0, one_div]
  rfl

section Chi4

open NT.Witnesses.NumberTheory.Motive.Abelian MonoidalCategory

/-- The motivic Langlands parameter of the Dirichlet character `χ₄` for `G = GL₁` over `F = ℚ`:
`T : Rep_ℚ(ℚˣ × Gal(ℚ(i)/ℚ)) → Rep_ℚ(Gal(ℚ(i)/ℚ))` (Artin motives over `ℚ` split by `ℚ(i)`) is
restriction along `γ ↦ (χ₄(γ), γ)`; it sends the standard character of `Ĝ = GL₁` to the Artin
motive of `χ₄`. `κ` is `pr₂ ∘ (χ₄, id) = id`.
See more: Lafforgue, *Chtoucas pour les groupes réductifs*, §12.2.4, p. 155 (the definition); (the source gives no example). -/
def chi4Pair : MotivicLanglandsPair
    (Action.res (FGModuleCat ℚ) (MonoidHom.snd ℚˣ (K ≃ₐ[ℚ] K))) (𝟭 (FDRep ℚ (K ≃ₐ[ℚ] K))) where
  T := Action.res (FGModuleCat ℚ) parameterSection
  κ := quadraticκ

/-- `γ ↦ (1, γ)`, the section `Gal(K/ℚ) → ᴸGL₁` of the trivial character. -/
def trivialSection : (K ≃ₐ[ℚ] K) →* ℚˣ × (K ≃ₐ[ℚ] K) :=
  (1 : (K ≃ₐ[ℚ] K) →* ℚˣ).prod (MonoidHom.id _)

/-- `κ : infl ⋙ T ≅ 𝟭` for the trivial character, from `pr₂ ∘ (1, id) = id`. -/
def trivialκ : Action.res (FGModuleCat ℚ) (MonoidHom.snd ℚˣ (K ≃ₐ[ℚ] K)) ⋙
    Action.res (FGModuleCat ℚ) trivialSection ≅ 𝟭 (FDRep ℚ (K ≃ₐ[ℚ] K)) :=
  NatIso.ofComponents (fun X => Action.mkIso (Iso.refl X.V) fun _ => rfl) fun _ => by
    apply Action.Hom.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm

instance : NatTrans.IsMonoidal trivialκ.hom where
  unit := by
    apply Action.Hom.ext
    rfl
  tensor X Y := by
    apply Action.Hom.ext
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 (MonoidalCategory.tensorObj X.V Y.V) = (𝟙 X.V ⊗ₘ 𝟙 Y.V) ≫ 𝟙 _
    simp only [Category.comp_id, tensorHom_id, id_whiskerRight]

/-- The pair of the trivial character of `Gal(ℚ(i)/ℚ)`, for `G = GL₁` over `ℚ`. -/
def trivialCharPair : MotivicLanglandsPair
    (Action.res (FGModuleCat ℚ) (MonoidHom.snd ℚˣ (K ≃ₐ[ℚ] K))) (𝟭 (FDRep ℚ (K ≃ₐ[ℚ] K))) where
  T := Action.res (FGModuleCat ℚ) trivialSection
  κ := trivialκ

/-- The standard character of `Ĝ = GL₁`: `(a, γ) ∈ ℚˣ × Gal(K/ℚ)` acts on `ℚ` by `a`. -/
def stdChar : Representation ℚ (ℚˣ × (K ≃ₐ[ℚ] K)) ℚ where
  toFun g := (g.1 : ℚ) • LinearMap.id
  map_one' := by rw [Prod.fst_one, Units.val_one, one_smul]; rfl
  map_mul' g h := LinearMap.ext fun v => by
    simp only [Prod.fst_mul, Units.val_mul, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul, mul_assoc]

/-- The standard representation of `ᴸGL₁`. -/
def stdRep : FDRep ℚ (ℚˣ × (K ≃ₐ[ℚ] K)) := FDRep.of stdChar

/-- Whether `Gal(K/ℚ)` acts trivially on `T(std)`: an invariant of the class of `(T, κ)`. -/
def galTrivialOnStd : MotivicLanglandsParameter
    (Action.res (FGModuleCat ℚ) (MonoidHom.snd ℚˣ (K ≃ₐ[ℚ] K))) (𝟭 (FDRep ℚ (K ≃ₐ[ℚ] K))) →
      Prop :=
  Quot.lift (fun P => ∀ γ, (P.T.obj stdRep).ρ γ = 1) fun _ _ ⟨α, _, _⟩ => propext
    ⟨fun h γ => ρ_eq_one_of_iso (α.app stdRep) γ (h γ),
      fun h γ => ρ_eq_one_of_iso (α.app stdRep).symm γ (h γ)⟩

/-- (Non-degeneracy) The motivic Langlands parameter of `χ₄` is not that of the trivial
character: `Gal(ℚ(i)/ℚ)` acts on `T(std)` through `χ₄` for the one, trivially for the other.
A relation identifying all pairs fails this.
Catalogue: nt-def-motivic-langlands-parameter. -/
theorem chi4_ne_trivialCharacter :
    (Quot.mk _ chi4Pair : MotivicLanglandsParameter _ _) ≠ Quot.mk _ trivialCharPair := by
  intro h
  have htriv : galTrivialOnStd (Quot.mk _ trivialCharPair) := fun γ =>
    LinearMap.ext fun v => by
      change ((1 : ℚˣ) : ℚ) • v = v
      rw [Units.val_one, one_smul]
  have hc := LinearMap.congr_fun ((congrArg galTrivialOnStd h).mpr htriv (galEquiv.symm (-1)))
    (1 : ℚ)
  change ((quadraticCharacter (galEquiv.symm (-1)) : ℚˣ) : ℚ) • (1 : ℚ) = 1 at hc
  rw [quadraticCharacter_conj, Units.val_neg, Units.val_one, smul_eq_mul, mul_one] at hc
  exact absurd hc (by norm_num)

end Chi4

end AbelianMotive.AbelianSanity
