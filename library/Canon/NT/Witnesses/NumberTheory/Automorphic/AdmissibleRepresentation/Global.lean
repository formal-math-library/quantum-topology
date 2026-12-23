import Canon.NumberTheory.Automorphic.AdmissibleRepresentation.Global
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.FiniteSupport.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

open Filter RestrictedTensorProduct GlobalHeckeAlgebra

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.AdmissibleRepresentation.Global

section Generic

variable {V : Type*} {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))]
  (χ : ∀ v, H v →ₙₐ[ℂ] ℂ) (hχ : ∀ᶠ v in cofinite, χ v (ε v) = 1)

include hχ

omit [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)]
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))] in
/-- `v ↦ χ_v(x_v)` is `1` for almost all `v`. -/
theorem hasFiniteMulSupport (x : Tuple ε) : Function.HasFiniteMulSupport fun v => χ v (x.1 v) :=
  (Filter.eventually_cofinite.1 (x.2.and hχ)).subset fun v hv =>
    Set.mem_ofPred.2 fun h => Function.mem_mulSupport.1 hv (by simp only [h.1, h.2])

omit [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)]
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))] in
/-- `∏ χ_v(x_v)` is linear in each place. -/
theorem finprod_relation (x y z : Tuple ε) (μ : V) (a b : ℂ)
    (h : ∀ i ≠ μ, x.1 i = y.1 i ∧ x.1 i = z.1 i) (hμ : x.1 μ = a • y.1 μ + b • z.1 μ) :
    ∏ᶠ v, χ v (x.1 v) = a • ∏ᶠ v, χ v (y.1 v) + b • ∏ᶠ v, χ v (z.1 v) := by
  rw [← mul_finprod_cond_ne μ (hasFiniteMulSupport χ hχ x),
    ← mul_finprod_cond_ne μ (hasFiniteMulSupport χ hχ y),
    ← mul_finprod_cond_ne μ (hasFiniteMulSupport χ hχ z)]
  have hy : ∏ᶠ (i) (_ : i ≠ μ), χ i (y.1 i) = ∏ᶠ (i) (_ : i ≠ μ), χ i (x.1 i) :=
    finprod_congr fun i => finprod_congr fun hi => by rw [(h i hi).1]
  have hz : ∏ᶠ (i) (_ : i ≠ μ), χ i (z.1 i) = ∏ᶠ (i) (_ : i ≠ μ), χ i (x.1 i) :=
    finprod_congr fun i => finprod_congr fun hi => by rw [(h i hi).2]
  rw [hy, hz, hμ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  ring

/-- `⊗χ_v` as a linear map, `⊗x_v ↦ ∏ χ_v(x_v)`. -/
def charTensorₗ : GlobalHeckeAlgebra H ε →ₗ[ℂ] ℂ :=
  lift ⟨fun x => ∏ᶠ v, χ v (x.1 v), finprod_relation χ hχ⟩

theorem charTensorₗ_tprod (x : Tuple ε) :
    charTensorₗ χ hχ (tprod ℂ ε x) = ∏ᶠ v, χ v (x.1 v) :=
  lift_tprod _ _

/-- The global character `⊗χ_v` of `⊗_{ε_v} H_v`. -/
def charTensor : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] ℂ where
  toFun := charTensorₗ χ hχ
  map_smul' := map_smul _
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' a b := by
    have h : (lmul ℂ ε).compr₂ (charTensorₗ χ hχ) =
        (LinearMap.mul ℂ ℂ).compl₁₂ (charTensorₗ χ hχ) (charTensorₗ χ hχ) :=
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <|
      Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
        change charTensorₗ χ hχ (lmul ℂ ε (tprod ℂ ε x) (tprod ℂ ε y)) =
          charTensorₗ χ hχ (tprod ℂ ε x) * charTensorₗ χ hχ (tprod ℂ ε y)
        simp only [lmul, RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
          lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply',
          charTensorₗ_tprod, map_mul]
        exact finprod_mul_distrib (hasFiniteMulSupport χ hχ x) (hasFiniteMulSupport χ hχ y)
    exact LinearMap.congr_fun₂ h a b

theorem charTensor_tprod (x : Tuple ε) : charTensor χ hχ (tprod ℂ ε x) = ∏ᶠ v, χ v (x.1 v) :=
  charTensorₗ_tprod χ hχ x

/-- The one-dimensional representation `f ↦ (⊗χ_v)(f) • id` on `ℂ`. -/
def charRep : GlobalHeckeAlgebra H ε →ₙₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toNonUnitalAlgHom.comp (charTensor χ hχ)

theorem charRep_apply (f : GlobalHeckeAlgebra H ε) (w : ℂ) :
    charRep χ hχ f w = charTensor χ hχ f * w := rfl

end Generic

/-- `ε_v = (1, 0)`, the averaging idempotent of `ℤ/2` in the Fourier basis. -/
abbrev εW : ℕ → ℂ × ℂ := fun _ => (1, 0)

/-- `ε_v` is idempotent. -/
instance : Fact (∀ᶠ v in cofinite, IsIdempotentElem (εW v)) :=
  ⟨Eventually.of_forall fun _ => by
    change ((1 : ℂ) * 1, (0 : ℂ) * 0) = ((1 : ℂ), (0 : ℂ))
    simp⟩

/-- The global Hecke algebra `⊗_{ε_v} (ℂ × ℂ)` over the places `ℕ`. -/
abbrev HW : Type := GlobalHeckeAlgebra (fun _ : ℕ => ℂ × ℂ) εW

/-- The local characters: the sign character `snd` at `v = 1`, the trivial `fst` elsewhere. -/
def χW (v : ℕ) : ℂ × ℂ →ₙₐ[ℂ] ℂ :=
  if v = 1 then NonUnitalAlgHom.snd ℂ ℂ ℂ else NonUnitalAlgHom.fst ℂ ℂ ℂ

theorem χW_of_ne {v : ℕ} (hv : v ≠ 1) (c : ℂ × ℂ) : χW v c = c.1 := by
  simp [χW, hv]

theorem χW_one (c : ℂ × ℂ) : χW 1 c = c.2 := by
  simp [χW]

/-- `χ_v` is unramified (`χ_v(ε_v) = 1`) away from `v = 1`. -/
theorem hχW : ∀ᶠ v in cofinite, χW v (εW v) = 1 :=
  (eventually_cofinite_ne 1).mono fun v hv => by rw [χW_of_ne hv]

/-- The one-dimensional representation `⊗χ_v` of `⊗_{ε_v} (ℂ × ℂ)` on `ℂ`. -/
abbrev πW : HW →ₙₐ[ℂ] Module.End ℂ ℂ := charRep χW hχW

/-- The tuple `(1, 0)` off `v = 1`, `(0, 1)` at `v = 1`. -/
def xW : Tuple εW :=
  ⟨fun v => if v = 1 then (0, 1) else (1, 0), (eventually_cofinite_ne 1).mono fun _ h => if_neg h⟩

theorem charTensor_xW : charTensor χW hχW (tprod ℂ εW xW) = 1 := by
  rw [charTensor_tprod]
  refine finprod_eq_one_of_forall_eq_one fun v => ?_
  by_cases hv : v = 1
  · subst hv; simp [xW, χW_one]
  · simp [xW, hv, χW_of_ne hv]

/-- The one-dimensional representation `⊗χ_v` of the global Hecke algebra `⊗_{ε_v} (ℂ × ℂ)` over
the places `ℕ` (local characters trivial away from the ramified place `1`, the sign character
there; `0` archimedean, elementary idempotents the idempotent tuples, `H_1 = H`) is admissible.
Catalogue: nt-def-admissible-representation-7. -/
theorem isAdmissible_charRep :
    IsAdmissible (fun _ : ℕ => (IsIdempotentElem : ℂ × ℂ → Prop)) (fun _ => ⊤) {0} πW where
  span_functionPart w := Submodule.subset_span ⟨tprod ℂ εW xW,
    Submodule.subset_span ⟨xW, fun _ => trivial, rfl⟩, w,
    by rw [charRep_apply, charTensor_xW, one_mul]⟩
  finiteDimensional_range _ _ := inferInstance
  continuous_arch v₀ hv₀ x _ w φ := by
    obtain rfl : v₀ = 0 := hv₀
    have hφ : ∀ y : ℂ, φ y = y * φ 1 := fun y => by
      conv_lhs => rw [← mul_one y, ← smul_eq_mul, map_smul, smul_eq_mul]
    have hQ : ∀ c : ℂ × ℂ, ∏ᶠ (i) (_ : i ≠ 0), χW i (Function.update x.1 0 c i) =
        ∏ᶠ (i) (_ : i ≠ 0), χW i (x.1 i) := fun c =>
      finprod_congr fun i => finprod_congr fun hi => by rw [Function.update_of_ne hi]
    refine Continuous.congr (f := fun f : {f : ℂ × ℂ // x.1 0 * f * x.1 0 = f} =>
      f.1.1 * (∏ᶠ (v) (_ : v ≠ 0), χW v (x.1 v)) * w * φ 1)
      ((((continuous_fst.comp continuous_subtype_val).mul continuous_const).mul
        continuous_const).mul continuous_const) fun f => ?_
    conv_rhs => rw [hφ, charRep_apply, charTensor_tprod, ← mul_finprod_cond_ne 0
      (hasFiniteMulSupport χW hχW _)]
    simp only [Function.update_self, χW_of_ne zero_ne_one, hQ]

/-- The local representation `π_v = χ_v • id` of `ℂ × ℂ` on `ℂ`. -/
def repW (v : ℕ) : ℂ × ℂ →ₙₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.lsmul ℂ ℂ ℂ : ℂ →ₐ[ℂ] Module.End ℂ ℂ).toNonUnitalAlgHom.comp (χW v)

/-- The local data `(π_v, e_v = 1)` over the places `ℕ`: `π_v(ε_v) e_v = e_v` and
`dim π_v(ε_v) ℂ = 1` for `v ≠ 1`, while `π_1(ε_1) = 0` at the ramified place.
Catalogue: nt-con-restricted-tensor-product-of-local-representations. -/
def localRepDataW : LocalRepData (H := fun _ : ℕ => ℂ × ℂ) εW (fun _ : ℕ => ℂ) where
  rep := repW
  vec _ := 1
  rep_vec := hχW.mono fun v h => by
    change χW v (εW v) * 1 = 1
    rw [h, one_mul]
  vec_ne_zero := Eventually.of_forall fun _ => one_ne_zero
  finrank_range := hχW.mono fun v h => by
    have hid : repW v (εW v) = LinearMap.id := LinearMap.ext fun w => by
      change χW v (εW v) * w = w
      rw [h, one_mul]
    rw [hid, LinearMap.range_id, finrank_top, Module.finrank_self]

/-- At the ramified place the local condition fails: `π_1(ε_1) e_1 = 0 ≠ e_1`.
Catalogue: nt-con-restricted-tensor-product-of-local-representations. -/
theorem localRepDataW_rep_vec_one : localRepDataW.rep 1 (εW 1) (localRepDataW.vec 1) = 0 := by
  change χW 1 (εW 1) * 1 = 0
  rw [χW_one, mul_one]

end NT.Witnesses.NumberTheory.Automorphic.AdmissibleRepresentation.Global

end
