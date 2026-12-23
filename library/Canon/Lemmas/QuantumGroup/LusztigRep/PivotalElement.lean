/-
The pivotal element `K_{2ρ}` on the objects of `Rep_q(G)`.
-/
import Canon.Lemmas.QuantumGroup.AntipodeSquare
import Canon.Lemmas.QuantumGroup.LusztigRep.Dual
import Canon.Lemmas.QuantumGroup.RepFd.InternalSum
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The pivotal element on the objects of `Rep_q(G)`

Let `G` be a connected reductive group with weight lattice `Λ`.  The coweight
`G.twoRhoCoweight = ∑ i, c_i d_i α_i^∨`, where `2ρ = ∑ i, c_i α_i` is the sum of the positive
roots, pairs with every simple root `α_j` to `(α_j, α_j) = 2 d_j`, so that the square of the
antipode of the integral form of the quantum group is the conjugation by the element
`K_{2ρ}` of this coweight, over every commutative ring (`RestrictedUq.antipodeHom_antipodeHom`).

On an object `V` of `Rep_q(G)` the element `K_{2ρ}` multiplies the vectors of degree `x` by
`q ^ ⟨x, 2ρ⟩`.  More generally a homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots
gives the operator `V.pivot φ` that multiplies the vectors of degree `x` by
`(-1) ^ φ x * q ^ ⟨x, 2ρ⟩`; followed by the evaluation map `V → V**` it is a map
`V.pivotMap φ` that commutes with the action of the quantum group, the double dual carrying the
contragredient of the contragredient action (`LusztigRep.pivotMap_comp_rho`).

* `LusztigRep.scale V c`: the operator that multiplies the vectors of degree `x` by `c x`;
* `ReductiveDatum.twoRhoCoweight`, `ReductiveDatum.twoRhoCoweight_root`;
* `ReductiveDatum.pivotUnit G q φ x = (-1) ^ φ x * q ^ ⟨x, 2ρ⟩`;
* `LusztigRep.pivot`, `LusztigRep.pivotMap` and their properties.
-/

universe u

namespace QuantumGroup

open TensorProduct

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The square of the antipode of the restricted quantum group over any commutative ring is the
conjugation by `K_μ`, for every `μ` whose pairing with each simple root `α_i` is
`(α_i, α_i) = 2 d_i`. -/
theorem antipodeHom_antipodeHom (μ : Λ) (hμ : ∀ i, R.pairing i μ = 2 * (C.d i : ℤ))
    (x : RestrictedUq R B ζ) :
    antipodeHom R B ζ (antipodeHom R B ζ x).unop =
      MulOpposite.op (K R B ζ μ * x * K R B ζ (-μ)) := by
  let _ := specializationAlgebra B ζ
  have hq := val_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hq' := val_inv_mem_range_algebraMap_laurentSubalgebra ℤ ℚ
  have hzero : antipodeHom R B ζ (antipodeHom R B ζ (0 : RestrictedUq R B ζ)).unop =
      MulOpposite.op (K R B ζ μ * 0 * K R B ζ (-μ)) := by
    rw [map_zero, MulOpposite.unop_zero, map_zero, mul_zero, zero_mul, MulOpposite.op_zero]
  have hadd : ∀ y z : RestrictedUq R B ζ,
      antipodeHom R B ζ (antipodeHom R B ζ y).unop =
        MulOpposite.op (K R B ζ μ * y * K R B ζ (-μ)) →
      antipodeHom R B ζ (antipodeHom R B ζ z).unop =
        MulOpposite.op (K R B ζ μ * z * K R B ζ (-μ)) →
      antipodeHom R B ζ (antipodeHom R B ζ (y + z)).unop =
        MulOpposite.op (K R B ζ μ * (y + z) * K R B ζ (-μ)) := by
    intro y z hy hz
    rw [map_add, MulOpposite.unop_add, map_add, hy, hz, mul_add, add_mul, MulOpposite.op_add]
  refine TensorProduct.induction_on (motive := fun y : RestrictedUq R B ζ =>
    antipodeHom R B ζ (antipodeHom R B ζ y).unop =
      MulOpposite.op (K R B ζ μ * y * K R B ζ (-μ))) x hzero (fun b y => ?_) hadd
  have h1 := antipodeHom_tmul R B ζ b y ⟨_, Uq.antipode_mem_lusztigForm hq hq' y⟩ rfl
  have h2 := antipodeHom_tmul R B ζ b ⟨_, Uq.antipode_mem_lusztigForm hq hq' y⟩
    (⟨Uq.K _ _ R μ, Uq.K_mem_lusztigForm μ⟩ * y * ⟨Uq.K _ _ R (-μ), Uq.K_mem_lusztigForm _⟩)
    (Uq.antipode_antipode_eq_conj μ hμ y.1)
  refine ((congrArg (fun z => antipodeHom R B ζ z.unop) h1).trans h2).trans
    (congrArg MulOpposite.op ?_)
  refine Eq.trans ?_ (congrArg (· * K R B ζ (-μ)) ((Algebra.TensorProduct.tmul_mul_tmul
    (R := laurentSubalgebra ℤ ℚ) (1 : B) b
    (⟨Uq.K _ _ R μ, Uq.K_mem_lusztigForm μ⟩ : Uq.lusztigForm ℤ ℚ R) y).trans
      (by rw [one_mul])).symm)
  refine Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul
    (R := laurentSubalgebra ℤ ℚ) b (1 : B) _ _).symm
  rw [mul_one]

end RestrictedUq

section WeightSign

variable {Λ : Type*} [AddCommGroup Λ] {k : Type*} [CommRing k] (φ : Λ →+ ZMod 2)

/-- The sign `(-1) ^ φ x` of a weight `x`, for a homomorphism `φ : Λ → ℤ/2`, as a unit of
`k`. -/
def weightSign (x : Λ) : kˣ :=
  (-1) ^ (φ x).val

/-- The sign of a sum of weights is the product of the signs. -/
theorem weightSign_add (x y : Λ) :
    weightSign (k := k) φ (x + y) = weightSign φ x * weightSign φ y := by
  rw [weightSign, weightSign, weightSign, map_add, ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ (neg_one_sq : (-1 : kˣ) ^ 2 = 1)).symm

/-- The sign is not changed by adding a weight on which `φ` vanishes. -/
theorem weightSign_add_of_eq_zero (x : Λ) {y : Λ} (hy : φ y = 0) :
    weightSign (k := k) φ (x + y) = weightSign φ x := by
  rw [weightSign, weightSign, map_add, hy, add_zero]

end WeightSign

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- The coweight of the pivotal element `K_{2ρ}` of the quantum group of `G`: the sum
`∑ i, c_i d_i α_i^∨`, where `2ρ = ∑ i, c_i α_i` is the sum of the positive roots.  The pairing
of a weight `x` with it is `(x, 2ρ)` for the invariant form with
`(x, α_i) = d_i ⟨x, α_i^∨⟩`. -/
noncomputable def twoRhoCoweight : Λ →+ ℤ :=
  ∑ i, G.cartan.twoRho i • G.latticeDatum.root i

/-- The pairing of a weight `x` with the coweight of `K_{2ρ}` is
`∑ i, c_i d_i ⟨x, α_i^∨⟩`. -/
theorem twoRhoCoweight_apply (x : Λ) :
    G.twoRhoCoweight x = ∑ i, G.cartan.twoRho i * ((G.cartan.d i : ℤ) * G.coroot i x) := by
  simp [twoRhoCoweight]

/-- The coweight of `K_{2ρ}` pairs with the simple root `α_j` to `(α_j, α_j) = 2 d_j`. -/
theorem twoRhoCoweight_root (j : I) :
    G.twoRhoCoweight (G.root j) = 2 * (G.cartan.d j : ℤ) := by
  classical
  rw [← G.isFiniteType.form_twoRho_simpleRoot j, twoRhoCoweight_apply, CartanDatum.form]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [G.coroot_root, CartanDatum.simpleRoot]

variable {k : Type*} [CommRing k] (q : kˣ) (φ : Λ →+ ZMod 2)

/-- The scalar by which the pivotal element of `Rep_q(G)` attached to `φ : Λ → ℤ/2` multiplies
the vectors of degree `x`: the unit `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩`, where `⟨x, 2ρ⟩` is the pairing
with the coweight of `K_{2ρ}`. -/
noncomputable def pivotUnit (x : Λ) : kˣ :=
  weightSign φ x * q ^ G.twoRhoCoweight x

/-- The scalar of the pivotal element in degree `0` is `1`. -/
theorem pivotUnit_zero : G.pivotUnit q φ 0 = 1 := by
  simp [pivotUnit, weightSign]

/-- The scalars of the pivotal element are multiplicative in the degree. -/
theorem pivotUnit_add (x y : Λ) :
    G.pivotUnit q φ (x + y) = G.pivotUnit q φ x * G.pivotUnit q φ y := by
  rw [pivotUnit, pivotUnit, pivotUnit, weightSign_add, map_add, zpow_add, mul_mul_mul_comm]

end ReductiveDatum

namespace LusztigRep

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}
  (V : LusztigRep G k q)

/-- An object of `Rep_q(G)` is the internal direct sum of its graded pieces. -/
theorem isInternal [DecidableEq Λ] : DirectSum.IsInternal V.weight :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨V.iSupIndep_weight, V.iSup_weight⟩

open Classical in
/-- The endomorphism of an object of `Rep_q(G)` that multiplies the vectors of degree `x` by
`c x`. -/
noncomputable def scale (c : Λ → k) : Module.End k V.V :=
  V.isInternal.diag c

/-- The operator `V.scale c` multiplies the vectors of degree `x` by `c x`. -/
theorem scale_apply_of_mem (c : Λ → k) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.scale c v = c x • v := by
  classical exact DirectSum.IsInternal.diag_apply_of_mem _ c hv

/-- The operator `V.scale c` preserves the graded pieces. -/
theorem scale_mem (c : Λ → k) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.scale c v ∈ V.weight x := by
  rw [V.scale_apply_of_mem c hv]
  exact (V.weight x).smul_mem _ hv

/-- The operators `V.scale c` multiply pointwise. -/
theorem scale_comp_scale (c c' : Λ → k) :
    V.scale c ∘ₗ V.scale c' = V.scale fun x => c x * c' x :=
  V.linearMap_ext fun x v hv => by
    rw [LinearMap.comp_apply, V.scale_apply_of_mem c' hv, map_smul, V.scale_apply_of_mem c hv,
      V.scale_apply_of_mem _ hv, smul_smul, mul_comm]

/-- The operator `V.scale` of the constant `1` is the identity. -/
theorem scale_one : V.scale (fun _ => (1 : k)) = LinearMap.id :=
  V.linearMap_ext fun x v hv => by rw [V.scale_apply_of_mem _ hv, one_smul, LinearMap.id_apply]

/-- A linear map between objects of `Rep_q(G)` that preserves the degree commutes with the
operators `scale c`. -/
theorem comp_scale {W : LusztigRep G k q} {f : V.V →ₗ[k] W.V}
    (hf : ∀ x, ∀ v ∈ V.weight x, f v ∈ W.weight x) (c : Λ → k) :
    f ∘ₗ V.scale c = W.scale c ∘ₗ f :=
  V.linearMap_ext fun x v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, V.scale_apply_of_mem c hv, map_smul,
      W.scale_apply_of_mem c (hf x v hv)]

/-- A linear map between objects of `Rep_q(G)` that preserves the degree commutes with the
projections onto the graded pieces. -/
theorem comp_proj {W : LusztigRep G k q} {f : V.V →ₗ[k] W.V}
    (hf : ∀ x, ∀ v ∈ V.weight x, f v ∈ W.weight x) (z : Λ) :
    f ∘ₗ V.proj z = W.proj z ∘ₗ f :=
  V.linearMap_ext fun x v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    by_cases hx : x = z
    · subst hx
      rw [V.proj_of_mem hv, W.proj_of_mem (hf x v hv)]
    · rw [V.proj_of_mem_of_ne hv hx, map_zero, W.proj_of_mem_of_ne (hf x v hv) hx]

/-- The inverse of a linear equivalence between objects of `Rep_q(G)` that preserves the degree
preserves the degree. -/
theorem symm_mem_weight {W : LusztigRep G k q} (e : V.V ≃ₗ[k] W.V)
    (he : ∀ x, ∀ v ∈ V.weight x, e v ∈ W.weight x) {x : Λ} {w : W.V} (hw : w ∈ W.weight x) :
    e.symm w ∈ V.weight x := by
  have h : e (V.proj x (e.symm w)) = W.proj x (e (e.symm w)) :=
    LinearMap.congr_fun (V.comp_proj (f := e.toLinearMap) he x) (e.symm w)
  rw [e.apply_symm_apply, W.proj_of_mem hw] at h
  rw [← e.injective (h.trans (e.apply_symm_apply w).symm)]
  exact V.proj_mem x _

/-- On an object of `Rep_q(G)` the element `K_μ` acts as the operator that multiplies the
vectors of degree `x` by `q ^ ⟨x, μ⟩`. -/
theorem rho_K_eq_scale (μ : Λ →+ ℤ) :
    V.ρ (RestrictedUq.K G.latticeDatum k q μ) = V.scale fun x => ((q ^ μ x : kˣ) : k) :=
  V.linearMap_ext fun x v hv => by rw [V.K_apply μ x v hv, V.scale_apply_of_mem _ hv]

/-- The operator `V.scale c` commutes with the action of the quantum group when `c` is constant
on the cosets of the root lattice. -/
theorem scale_comp_rho {c : Λ → k} (hc : ∀ x i, c (x + G.root i) = c x)
    (a : RestrictedUq G.latticeDatum k q) : V.scale c ∘ₗ V.ρ a = V.ρ a ∘ₗ V.scale c := by
  have hcn : ∀ (i : I) (n : ℕ) (x : Λ), c (x + n • G.root i) = c x := by
    intro i n
    induction n with
    | zero => intro x; rw [zero_smul, add_zero]
    | succ n ih => intro x; rw [succ_nsmul, ← add_assoc, hc, ih]
  have hS : Algebra.adjoin k
      (Set.range (fun p : I × ℕ => RestrictedUq.E G.latticeDatum k q p.1 p.2) ∪
        Set.range (fun p : I × ℕ => RestrictedUq.F G.latticeDatum k q p.1 p.2) ∪
        Set.range (RestrictedUq.K G.latticeDatum k q)) ≤
      (Subalgebra.centralizer k {V.scale c}).comap V.ρ := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      refine V.linearMap_ext fun x v hv => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply,
        V.scale_apply_of_mem c (V.E_mem p.1 p.2 x v hv), hcn, V.scale_apply_of_mem c hv,
        map_smul]
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      refine V.linearMap_ext fun x v hv => ?_
      have hx : c (x - p.2 • G.root p.1) = c x := by
        rw [← hcn p.1 p.2 (x - p.2 • G.root p.1), sub_add_cancel]
      rw [Module.End.mul_apply, Module.End.mul_apply,
        V.scale_apply_of_mem c (V.F_mem p.1 p.2 x v hv), hx, V.scale_apply_of_mem c hv,
        map_smul]
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff]
      rintro g rfl
      rw [V.rho_K_eq_scale, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        V.scale_comp_scale, V.scale_comp_scale]
      exact congrArg V.scale (funext fun x => mul_comm _ _)
  rw [RestrictedUq.adjoin_generators] at hS
  have h := hS (Algebra.mem_top (x := a))
  rw [Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff] at h
  exact h _ rfl

variable (φ : Λ →+ ZMod 2)

/-- The pivotal operator of an object `V` of `Rep_q(G)` attached to `φ : Λ → ℤ/2`: it
multiplies the vectors of degree `x` by `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩`.  It is the action of
`K_{2ρ}` followed by the sign `(-1) ^ φ`. -/
noncomputable def pivot : Module.End k V.V :=
  V.scale fun x => ((G.pivotUnit q φ x : kˣ) : k)

/-- The pivotal operator multiplies the vectors of degree `x` by
`(-1) ^ φ x * q ^ ⟨x, 2ρ⟩`. -/
theorem pivot_apply_of_mem {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    V.pivot φ v = ((G.pivotUnit q φ x : kˣ) : k) • v :=
  V.scale_apply_of_mem _ hv

/-- The pivotal operator is the action of `K_{2ρ}` followed by the sign `(-1) ^ φ`. -/
theorem pivot_eq_rho_K_comp_scale :
    V.pivot φ = V.ρ (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight) ∘ₗ
      V.scale fun x => ((weightSign φ x : kˣ) : k) := by
  rw [V.rho_K_eq_scale, V.scale_comp_scale, pivot]
  refine congrArg V.scale (funext fun x => ?_)
  rw [ReductiveDatum.pivotUnit, Units.val_mul, mul_comm]

/-- The pivotal operator conjugates the action of `a` into the action of `K_{2ρ} a K_{2ρ}⁻¹`,
the square of the antipode of `a`, when `φ` vanishes on the simple roots. -/
theorem pivot_comp_rho (hφ : ∀ i, φ (G.root i) = 0) (a : RestrictedUq G.latticeDatum k q) :
    V.pivot φ ∘ₗ V.ρ a =
      V.ρ (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight * a *
        RestrictedUq.K G.latticeDatum k q (-G.twoRhoCoweight)) ∘ₗ V.pivot φ := by
  have hs := V.scale_comp_rho (c := fun x => ((weightSign φ x : kˣ) : k))
    (fun x i => by rw [weightSign_add_of_eq_zero φ x (hφ i)]) a
  have hKK : V.ρ (RestrictedUq.K G.latticeDatum k q (-G.twoRhoCoweight)) ∘ₗ
      V.ρ (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, RestrictedUq.K_mul_K, neg_add_cancel,
      RestrictedUq.K_zero, map_one]
    rfl
  refine LinearMap.ext fun v => ?_
  rw [map_mul, map_mul, V.pivot_eq_rho_K_comp_scale φ]
  simp only [LinearMap.comp_apply, Module.End.mul_apply]
  have hKK' : ∀ u, V.ρ (RestrictedUq.K G.latticeDatum k q (-G.twoRhoCoweight))
      (V.ρ (RestrictedUq.K G.latticeDatum k q G.twoRhoCoweight) u) = u :=
    fun u => LinearMap.congr_fun hKK u
  rw [hKK']
  exact congrArg _ (LinearMap.congr_fun hs v)

/-- The pivotal map of an object `V` of `Rep_q(G)` attached to `φ : Λ → ℤ/2`, from `V` to its
double dual module: the pivotal operator followed by the evaluation, so that a vector `v` of
degree `x` goes to the linear form `f ↦ (-1) ^ φ x * q ^ ⟨x, 2ρ⟩ * f v` on the dual. -/
noncomputable def pivotMap : V.V →ₗ[k] Module.Dual k (Module.Dual k V.V) :=
  Module.Dual.eval k V.V ∘ₗ V.pivot φ

/-- The pivotal map of `v`, at a linear form `f`, is the value of `f` at the image of `v` under
the pivotal operator. -/
theorem pivotMap_apply_apply (v : V.V) (f : Module.Dual k V.V) :
    V.pivotMap φ v f = f (V.pivot φ v) :=
  rfl

/-- The pivotal map of a vector `v` of degree `x` is the evaluation at `v` times
`(-1) ^ φ x * q ^ ⟨x, 2ρ⟩`. -/
theorem pivotMap_apply_of_mem {x : Λ} {v : V.V} (hv : v ∈ V.weight x) (f : Module.Dual k V.V) :
    V.pivotMap φ v f = ((G.pivotUnit q φ x : kˣ) : k) * f v := by
  rw [pivotMap_apply_apply, V.pivot_apply_of_mem φ hv, map_smul, smul_eq_mul]

/-- The pivotal map commutes with the action of the quantum group, which acts on the double dual
by the contragredient of the contragredient action, when `φ` vanishes on the simple roots. -/
theorem pivotMap_comp_rho (hφ : ∀ i, φ (G.root i) = 0) (a : RestrictedUq G.latticeDatum k q) :
    V.pivotMap φ ∘ₗ V.ρ a =
      RestrictedUq.contragredient (RestrictedUq.contragredient V.ρ) a ∘ₗ V.pivotMap φ := by
  refine LinearMap.ext fun v => LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, RestrictedUq.contragredient_apply_apply,
    pivotMap_apply_apply, pivotMap_apply_apply, RestrictedUq.contragredient_apply_apply,
    RestrictedUq.antipodeHom_antipodeHom _ _ _ G.twoRhoCoweight G.twoRhoCoweight_root,
    MulOpposite.unop_op, ← LinearMap.comp_apply (V.pivot φ), V.pivot_comp_rho φ hφ a,
    LinearMap.comp_apply]

/-- The pivotal map preserves the degree: the image of a vector of degree `x` vanishes on the
linear forms of every degree other than `-x`. -/
theorem pivotMap_apply_eq_zero {x y : Λ} (hxy : y ≠ -x) {v : V.V} (hv : v ∈ V.weight x)
    {f : Module.Dual k V.V} (hf : f ∈ V.dualWeight y) : V.pivotMap φ v f = 0 := by
  rw [V.pivotMap_apply_of_mem φ hv,
    hf x (fun h => hxy (by rw [h, neg_neg])) v hv, mul_zero]

/-- The pivotal operator, as a linear equivalence: its inverse multiplies the vectors of degree
`x` by the inverse of `(-1) ^ φ x * q ^ ⟨x, 2ρ⟩`. -/
noncomputable def pivotEquiv : V.V ≃ₗ[k] V.V :=
  LinearEquiv.ofLinearMap (V.pivot φ) (V.scale fun x => (((G.pivotUnit q φ x)⁻¹ : kˣ) : k))
    (by
      rw [pivot, V.scale_comp_scale]
      simp only [Units.mul_inv]
      exact V.scale_one)
    (by
      rw [pivot, V.scale_comp_scale]
      simp only [Units.inv_mul]
      exact V.scale_one)

/-- The linear equivalence `pivotEquiv` is the pivotal operator. -/
theorem pivotEquiv_apply (v : V.V) : V.pivotEquiv φ v = V.pivot φ v :=
  rfl

end LusztigRep

end QuantumGroup
