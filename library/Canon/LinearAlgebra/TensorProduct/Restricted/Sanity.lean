import Canon.LinearAlgebra.TensorProduct.Restricted
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Complex.Basic

namespace RestrictedTensorProductSanity

open RestrictedTensorProduct Filter

/-- The product `x ↦ ∏ᶠ i, x i` on restricted tuples of `ℚ` over `ℕ` with `e_i = 1`: a genuine
restricted multilinear map on infinitely many factors (it sends `⊗ 1` to `1`, so is non-zero).
Jacquet–Langlands, *Automorphic Forms on GL(2)*, §9, p. 153 (the test objects of the universal
property). -/
noncomputable def prodFun : RestrictedMultilinearMap ℚ (fun _ : ℕ => (1 : ℚ)) ℚ where
  toFun x := ∏ᶠ i, x.1 i
  map_relation' x y z μ a b h hμ := by
    have fin : ∀ t : Tuple (fun _ : ℕ => (1 : ℚ)), Function.HasFiniteMulSupport t.1 := fun t =>
      Filter.eventually_cofinite.1 t.2
    rw [← mul_finprod_cond_ne μ (fin x), ← mul_finprod_cond_ne μ (fin y),
      ← mul_finprod_cond_ne μ (fin z)]
    have hy : (∏ᶠ (i) (_ : i ≠ μ), x.1 i) = ∏ᶠ (i) (_ : i ≠ μ), y.1 i :=
      finprod_congr fun i => finprod_congr fun hi => (h i hi).1
    have hz : (∏ᶠ (i) (_ : i ≠ μ), x.1 i) = ∏ᶠ (i) (_ : i ≠ μ), z.1 i :=
      finprod_congr fun i => finprod_congr fun hi => (h i hi).2
    rw [hμ, ← hy, ← hz, smul_eq_mul, smul_eq_mul]
    ring

/-- The product `x ↦ ∏ᶠ λ, x λ` on restricted tuples of `ℂ` over `ℕ` with `e_λ = 1`, at the
source's generality (complex `V_λ = ℂ`): a genuine restricted multilinear map on infinitely many
factors (`prodFunComplex_one`: it sends `⊗ 1` to `1`). Jacquet–Langlands, *Automorphic Forms on
GL(2)*, §9, p. 153. -/
noncomputable def prodFunComplex : RestrictedMultilinearMap ℂ (fun _ : ℕ => (1 : ℂ)) ℂ where
  toFun x := ∏ᶠ i, x.1 i
  map_relation' x y z μ a b h hμ := by
    have fin : ∀ t : Tuple (fun _ : ℕ => (1 : ℂ)), Function.HasFiniteMulSupport t.1 := fun t =>
      Filter.eventually_cofinite.1 t.2
    rw [← mul_finprod_cond_ne μ (fin x), ← mul_finprod_cond_ne μ (fin y),
      ← mul_finprod_cond_ne μ (fin z)]
    have hy : (∏ᶠ (i) (_ : i ≠ μ), x.1 i) = ∏ᶠ (i) (_ : i ≠ μ), y.1 i :=
      finprod_congr fun i => finprod_congr fun hi => (h i hi).1
    have hz : (∏ᶠ (i) (_ : i ≠ μ), x.1 i) = ∏ᶠ (i) (_ : i ≠ μ), z.1 i :=
      finprod_congr fun i => finprod_congr fun hi => (h i hi).2
    rw [hμ, ← hy, ← hz, smul_eq_mul, smul_eq_mul]
    ring

/-- `prodFunComplex` sends the distinguished tuple `(1, 1, …)` to `1`, so it is non-zero. -/
theorem prodFunComplex_one :
    prodFunComplex ⟨fun _ => 1, Eventually.of_forall fun _ => rfl⟩ = 1 := by
  simp [prodFunComplex]

/-- `⊗_{1} ℚ → ℚ`, `⊗ x_i ↦ ∏ x_i`: the universal property applied to the product. -/
theorem lift_prodFun_tprod (x : Tuple (fun _ : ℕ => (1 : ℚ))) :
    lift prodFun (tprod ℚ (fun _ : ℕ => (1 : ℚ)) x) = ∏ᶠ i, x.1 i := by
  simp [prodFun]

/-- The pure tensor `⊗ 1` of `⊗_{1} ℚ` over `ℕ` is not zero. -/
theorem tprod_one_ne_zero :
    tprod ℚ (fun _ : ℕ => (1 : ℚ)) ⟨fun _ => 1, Eventually.of_forall fun _ => rfl⟩ ≠ 0 := by
  intro h
  have := congrArg (lift prodFun) h
  rw [lift_prodFun_tprod, map_zero, finprod_one] at this
  exact one_ne_zero this

/-- With `e_i = 0` for infinitely many `i`, the restricted tensor product is zero. -/
theorem subsingleton_of_zero : Subsingleton (RestrictedTensorProduct ℚ (fun _ : ℕ => ℚ) 0) := by
  have hid : (LinearMap.id : RestrictedTensorProduct ℚ (fun _ : ℕ => ℚ) 0 →ₗ[ℚ] _) = 0 :=
    Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      change (tprod ℚ (0 : ℕ → ℚ)).toFun x = 0
      obtain ⟨μ, hμ⟩ := x.2.exists
      have := (tprod ℚ (0 : ℕ → ℚ)).map_relation' x x x μ 0 0 (fun i _ => ⟨rfl, rfl⟩)
        (by simp [hμ])
      simpa using this
  exact ⟨fun v w => (LinearMap.congr_fun hid v).trans (LinearMap.congr_fun hid w).symm⟩

section General

variable {ι : Type*} {R : Type*} [CommRing R] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module R (V i)] (e : ∀ i, V i)

/-- `φ_T ∘ φ_{S,T} = φ_S` on pure tensors. -/
theorem ofFinset_finsetMap_tprod [DecidableEq ι] {S T : Finset ι} (hST : S ⊆ T)
    (x : ∀ i : S, V i) :
    ofFinset R e T (finsetMap R e hST (PiTensorProduct.tprod R x)) =
      ofFinset R e S (PiTensorProduct.tprod R x) := by
  simp only [finsetMap, ofFinset, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  simp only [extend]
  split_ifs <;> first | rfl | exact absurd (hST ‹i ∈ S›) ‹i ∉ T›

/-- `φ_∅` sends the empty pure tensor to `⊗ e_i`. -/
theorem ofFinset_empty_tprod [DecidableEq ι] (x : ∀ i : (∅ : Finset ι), V i) :
    ofFinset R e ∅ (PiTensorProduct.tprod R x) =
      tprod R e ⟨e, Eventually.of_forall fun _ => rfl⟩ := by
  simp only [ofFinset, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
  congr 1

variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] {e}

/-- `(⊗ B_i)(⊗ x_i) = ⊗ B_i x_i`. -/
theorem map_tprod {e' : ∀ i, W i} (B : ∀ i, V i →ₗ[R] W i)
    (hB : ∀ᶠ i in cofinite, B i (e i) = e' i) (x : Tuple e) :
    map B hB (tprod R e x) = tprod R e'
      ⟨fun i => B i (x.1 i), (hB.and x.2).mono fun i h => by simp only [h.2, h.1]⟩ := by
  simp only [RestrictedTensorProduct.map, lift_tprod, RestrictedMultilinearMap.coe_mk]

/-- `⊗ id = id`. -/
theorem map_id : map (fun i => (LinearMap.id : V i →ₗ[R] V i)) (Eventually.of_forall fun _ => rfl) =
    (LinearMap.id : RestrictedTensorProduct R V e →ₗ[R] _) :=
  Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    change map (fun i => (LinearMap.id : V i →ₗ[R] V i)) (Eventually.of_forall fun _ => rfl)
      (tprod R e x) = tprod R e x
    simp only [RestrictedTensorProduct.map, lift_tprod, RestrictedMultilinearMap.coe_mk,
      LinearMap.id_apply]
    try rfl

variable {A : ι → Type*} [∀ i, NonUnitalSemiring (A i)] [∀ i, Module R (A i)]
  [∀ i, IsScalarTower R (A i) (A i)] [∀ i, SMulCommClass R (A i) (A i)]
  {ξ : ∀ i, A i} [hξ : Fact (∀ᶠ i in cofinite, IsIdempotentElem (ξ i))]

/-- `(⊗ a_i)(⊗ b_i) = ⊗ a_i b_i`. -/
theorem tprod_mul_tprod (x y : Tuple ξ) :
    tprod R ξ x * tprod R ξ y = tprod R ξ ⟨fun i => x.1 i * y.1 i,
      (hξ.out.and (x.2.and y.2)).mono fun i h => by simp only [h.2.1, h.2.2, h.1.eq]⟩ := by
  simp only [mul_def, lmul, map₂, map₂Aux, lift_tprod, RestrictedMultilinearMap.coe_mk,
    LinearMap.mul_apply']

/-- `(⊗ a_i)(⊗ x_i) = ⊗ a_i x_i`. -/
theorem action_tprod (ρ : ∀ i, A i →ₙₐ[R] Module.End R (V i))
    (hρ : ∀ᶠ i in cofinite, ρ i (ξ i) (e i) = e i) (a : Tuple ξ) (v : Tuple e) :
    action ρ hρ (tprod R ξ a) (tprod R e v) = tprod R e
      ⟨fun i => ρ i (a.1 i) (v.1 i), (hρ.and (a.2.and v.2)).mono fun i h => by
        simp only [h.2.1, h.2.2, h.1]⟩ := by
  change actionₗ ρ hρ (tprod R ξ a) (tprod R e v) = _
  simp only [actionₗ, map₂, map₂Aux, lift_tprod, RestrictedMultilinearMap.coe_mk,
    LinearMap.coe_coe]

/-- `⊗ ξ_i` fixes `⊗ e_i` when `ξ_i e_i = e_i` for every `i`. -/
theorem action_tprod_xi (ρ : ∀ i, A i →ₙₐ[R] Module.End R (V i))
    (hall : ∀ i, ρ i (ξ i) (e i) = e i) :
    action ρ (Eventually.of_forall hall) (tprod R ξ ⟨ξ, Eventually.of_forall fun _ => rfl⟩)
      (tprod R e ⟨e, Eventually.of_forall fun _ => rfl⟩) =
        tprod R e ⟨e, Eventually.of_forall fun _ => rfl⟩ := by
  rw [action_tprod]
  congr 1
  exact Subtype.ext (funext hall)

end General

/-- `ξ_i = 1` in `ℚ` is idempotent. -/
instance : Fact (∀ᶠ i in cofinite, IsIdempotentElem ((fun _ : ℕ => (1 : ℚ)) i)) :=
  ⟨Eventually.of_forall fun _ => IsIdempotentElem.one⟩

/-- The product functional of `⊗_{1} ℚ` is multiplicative on pure tensors. -/
theorem lift_prodFun_mul (x y : Tuple (fun _ : ℕ => (1 : ℚ))) :
    lift prodFun (tprod ℚ (fun _ : ℕ => (1 : ℚ)) x * tprod ℚ (fun _ : ℕ => (1 : ℚ)) y) =
      lift prodFun (tprod ℚ (fun _ : ℕ => (1 : ℚ)) x) *
        lift prodFun (tprod ℚ (fun _ : ℕ => (1 : ℚ)) y) := by
  rw [tprod_mul_tprod, lift_prodFun_tprod, lift_prodFun_tprod, lift_prodFun_tprod]
  exact finprod_mul_distrib (Filter.eventually_cofinite.1 x.2) (Filter.eventually_cofinite.1 y.2)

end RestrictedTensorProductSanity
