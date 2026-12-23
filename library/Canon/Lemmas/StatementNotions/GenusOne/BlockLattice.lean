/-
The lattice of a block of a quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BlockVector
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.RingTheory.IsTensorProduct

/-!
# The lattice of a block

Lemmas only.  The cokernel of a matrix `X - χ` on columns over a left ideal is a module over each
algebra that acts on the columns by matrices that commute with `X`.  If the invariant functions act
on it by their values at a point `c b` of the torus, up to torsion, its image in its generic fibre
is a module over the block of `c b`.

## Main results

* `StatementNotions.GenusOne.exists_module_range`: the lattice of a module, over a quotient of the
  algebra.
* `StatementNotions.GenusOne.exists_module_coker`: the cokernel as a module.
* `StatementNotions.GenusOne.exists_module_block`: the action of the block.
* `StatementNotions.GenusOne.exists_blockLattice`
-/

open Module TensorProduct
open scoped Matrix Matrix.Module

namespace StatementNotions.GenusOne

/-- **The lattice of a module** in its generic fibre, as a module over a quotient `A` of the algebra
`B` that acts on it. -/
theorem exists_module_range {R H L B A M V : Type*} [CommRing R] [CommRing H] [Algebra R H]
    [Field L] [Algebra R L] [Algebra H L] [IsScalarTower R H L] [FaithfulSMul H L] [Ring B]
    [Algebra R B] [Ring A] [Algebra R A] {p : B →ₐ[R] A} (hp : Function.Surjective p)
    [AddCommGroup M] [Module R M] [Module H M] [IsScalarTower R H M] [Module B M]
    [IsScalarTower R B M] [SMulCommClass B H M] [AddCommGroup V] [Module R V] [Module H V]
    [Module L V] [IsScalarTower R L V] [IsScalarTower H L V] [IsScalarTower R H V]
    {j : M →ₗ[H] V} (hj : IsBaseChange L j)
    (hpM : ∀ b, p b = 0 → ∀ m : M, ∃ c : H, c ≠ 0 ∧ c • b • m = 0) :
    ∃ (_ : Module A V) (_ : IsScalarTower R A V) (_ : SMulCommClass L A V)
      (_ : Module A (LinearMap.range j)) (_ : IsScalarTower R A (LinearMap.range j)),
      (∀ b m, p b • j m = j (b • m)) ∧
        ∀ (a : A) (q : LinearMap.range j), ((a • q : LinearMap.range j) : V) = a • (q : V) := by
  let φ (b : B) : M →ₗ[H] V := j ∘ₗ toModuleEnd H M b
  let ρ : B →+* End L V :=
    { toFun b := hj.lift (φ b)
      map_one' := hj.algHom_ext _ _ fun m => by
        rw [hj.lift_eq]
        exact congrArg j (one_smul B m)
      map_mul' b b' := hj.algHom_ext _ _ fun m => by
        rw [hj.lift_eq, End.mul_apply, hj.lift_eq]
        exact (congrArg j (mul_smul b b' m)).trans (hj.lift_eq (φ b) (b' • m)).symm
      map_zero' := hj.algHom_ext _ _ fun m => by
        rw [hj.lift_eq]
        exact (congrArg j (zero_smul B m)).trans (map_zero j)
      map_add' b b' := hj.algHom_ext _ _ fun m => by
        rw [hj.lift_eq, LinearMap.add_apply, hj.lift_eq, hj.lift_eq]
        exact (congrArg j (add_smul b b' m)).trans (map_add j _ _) }
  have hρ (b : B) (m : M) : ρ b (j m) = j (b • m) := hj.lift_eq (φ b) m
  have hker : RingHom.ker (p : B →+* A) ≤ RingHom.ker ρ := fun b hb =>
    hj.algHom_ext _ _ fun m => by
      obtain ⟨c, hc, h⟩ := hpM b hb m
      have h1 : algebraMap H L c • j (b • m) = 0 := by
        rw [algebraMap_smul, ← map_smul, h, map_zero]
      exact (hρ b m).trans ((smul_eq_zero.1 h1).resolve_left
        ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective H L)).2 hc))
  let σ : A →+* End L V := (p : B →+* A).liftOfSurjective hp ⟨ρ, hker⟩
  have hσ (b : B) : σ (p b) = ρ b := (p : B →+* A).liftOfSurjective_comp_apply hp ⟨ρ, hker⟩ b
  let _ : Module A V := Module.compHom V σ
  have hA (a : A) (v : V) : a • v = σ a v := rfl
  let Q := LinearMap.range j
  have hQ (a : A) (q : Q) : a • (q : V) ∈ Q := by
    obtain ⟨b, rfl⟩ := hp a
    obtain ⟨_, m, rfl⟩ := q
    exact ⟨b • m, by rw [hA, hσ, hρ]⟩
  let _ : SMul A Q := ⟨fun a q => ⟨a • (q : V), hQ a q⟩⟩
  let _ : Module A Q := Q.subtype_injective.module A Q.subtype.toAddMonoidHom fun _ _ => rfl
  have h1 (r : R) (v : V) : algebraMap R A r • v = r • v := by
    have h : σ (algebraMap R A r) = algebraMap R L r • 1 := hj.algHom_ext _ _ fun m => by
      rw [← p.commutes, hσ, hρ, algebraMap_smul, LinearMap.smul_apply, End.one_apply,
        algebraMap_smul, ← algebraMap_smul H r m, map_smul, algebraMap_smul]
    rw [hA, h, LinearMap.smul_apply, End.one_apply, algebraMap_smul]
  exact ⟨inferInstance, .of_algebraMap_smul h1, ⟨fun c a v => (map_smul (σ a) c v).symm⟩,
    inferInstance, .of_algebraMap_smul fun r q => Subtype.ext (h1 r q),
    fun b m => by rw [hA, hσ, hρ], fun _ _ => rfl⟩

/-- The cokernel of `X - χ` on columns over a module is a module over each algebra that acts on the
columns by matrices that commute with `X`. -/
theorem exists_module_coker {R H B D Q M ι : Type*} [CommRing R] [CommRing H] [Algebra R H]
    [Ring B] [Algebra R B] [Ring D] [Algebra R D] [Algebra H D] [IsScalarTower R H D]
    [AddCommGroup Q] [Module H Q] [Module D Q] [IsScalarTower H D Q] [AddCommGroup M] [Module R M]
    [Module H M] [IsScalarTower R H M] [Fintype ι] [DecidableEq ι] {X : Matrix ι ι D} {χ : H}
    {p : (ι → Q) →ₗ[H] M} (hp : Function.Surjective p)
    (hp0 : ∀ w, p w = 0 ↔ ∃ u : ι → Q, w = X • u - χ • u) {δ : B →ₐ[R] Matrix ι ι D}
    (hX : ∀ b, δ b * X = X * δ b) :
    ∃ (_ : Module B M) (_ : IsScalarTower R B M) (_ : SMulCommClass B H M),
      ∀ b w, b • p w = p (δ b • w) := by
  have hcomm (T : Matrix ι ι D) (c : H) (u : ι → Q) : T • c • u = c • T • u := by
    ext i
    simp only [Matrix.Module.smul_apply, Pi.smul_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_algebra_smul_comm _ _ _
  have h (b : B) (w : ι → Q) (hw : p w = 0) : p (δ b • w) = 0 := by
    obtain ⟨u, rfl⟩ := (hp0 w).1 hw
    exact (hp0 _).2 ⟨δ b • u, by rw [smul_sub, smul_smul, hX, mul_smul, hcomm]⟩
  let _ : Module B (ι → Q) := Module.compHom _ (δ : B →+* Matrix ι ι D)
  let _ : SMul B M := ⟨fun b m => p (δ b • Function.surjInv hp m)⟩
  have hsmul (b : B) (w : ι → Q) : p (δ b • w) = b • p w := by
    rw [← sub_eq_zero]
    refine ((map_sub p _ _).symm.trans (congrArg p (smul_sub _ _ _).symm)).trans (h b _ ?_)
    rw [map_sub, sub_eq_zero]
    exact (Function.surjInv_eq hp (p w)).symm
  let _ : Module B M := hp.module B p.toAddMonoidHom hsmul
  refine ⟨inferInstance, .of_algebraMap_smul fun r m => ?_, ⟨fun b c m => ?_⟩,
    fun b w => (hsmul b w).symm⟩
  · obtain ⟨w, rfl⟩ := hp m
    rw [← hsmul, δ.commutes, ← algebraMap_smul H r (p w), ← map_smul]
    refine congrArg p (funext fun i => ?_)
    rw [Matrix.Module.smul_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · rw [Matrix.algebraMap_matrix_apply, if_pos rfl, Pi.smul_apply,
        IsScalarTower.algebraMap_apply R H D, algebraMap_smul]
    · rw [Matrix.algebraMap_matrix_apply, if_neg hj.symm, zero_smul]
  · obtain ⟨w, rfl⟩ := hp m
    rw [← map_smul, ← hsmul, ← hsmul, hcomm, map_smul]

variable {k Λ : Type*} [Field k] [CharZero k] [IsAlgClosed k] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {W : Subgroup (Λ ≃ₗ[ℤ] Λ)} [Finite W] {s : Multiplicative Λ →* kˣ} {l m : ℕ}
  (hl : l ≠ 0) (hm : m ≠ 0) {κ : Type*} {c : κ → Multiplicative Λ →* kˣ} (hc : ∀ i, c i ^ l = s)
  (hinj : ∀ i j, ∀ w ∈ W, movePoint w (c i) = c j → i = j)
  (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ W, movePoint w (c i) = d) {B L : Type*} [Ring B] [Field L]

include hl hm hinj hsurj

/-- **The block of a module**: if the invariant functions act by their values at one of the points
over `s`, so do the germs on all blocks. -/
theorem smul_eq_smul_of_expandInvariants {V : Type*} [AddCommGroup V] [Module B V] [Module L V]
    [SMulCommClass L B V] (γ : (∀ i, stableGerms W (c i)) →+* B) (j : torusGerm k Λ →+* L)
    (hψ : ∀ (y : stableGerms W s) (v : V),
      γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) • v = j y • v) {b : κ}
    (hh : ∀ f (v : V), γ (fun i => expandInvariants W (c i) m f) • v =
      j (expandInvariants W (c b) m f) • v) (z : ∀ i, stableGerms W (c i)) (v : V) :
    γ z • v = j (z b) • v := by
  cases subsingleton_or_nontrivial V
  · exact Subsingleton.elim _ _
  have : SMulCommClass B L V := .symm _ _ _
  obtain ⟨φ, hφ⟩ := exists_ringHom_smul_eq hl hm hc hinj hsurj (v := (1 : End L V))
    (fun a h => (smul_eq_zero.1 h).resolve_right one_ne_zero) γ
    (fun y => ⟨j y, LinearMap.ext fun v => hψ y v⟩) fun f => ⟨_, LinearMap.ext fun v => hh f v⟩
  have h {a b : L} (h : ∀ v : V, a • v = b • v) : a = b := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact smul_left_injective L hv (h v)
  have hφ' (z) (v : V) : γ z • v = φ z • v := LinearMap.congr_fun (hφ z) v
  let e : (∀ i, stableGerms W (c i)) →+* L :=
    (j.comp (stableGerms W (c b)).val.toRingHom).comp (Pi.evalRingHom _ b)
  have h1 := existsUnique_ringHom_pi hl hm hc hinj hsurj (j.comp (stableGerms W s).val.toRingHom)
    (e.comp (RingHom.pi fun i => (expandInvariants W (c i) m).toRingHom)) fun f => congrArg j <| by
      change torusGerm.expand s (l * m) f.1 = torusGerm.expand (c b) m (torusPower k Λ l f.1)
      rw [torusGerm.expand_torusPower, hc]
  rw [hφ', show φ = e from h1.unique ⟨fun y => h fun v => (hφ' _ v).symm.trans (hψ y v),
    fun f => h fun v => (hφ' _ v).symm.trans (hh f v)⟩ ⟨fun y => rfl, fun f => rfl⟩]
  rfl

variable [DecidableEq κ] {R A : Type*} [CommRing R] [Algebra R B]
  {γ : (∀ i, stableGerms W (c i)) →+* B} {b : κ} [Ring A] [Algebra R A]
  [Algebra (stableGerms W (c b)) A] {p : B →ₐ[R] A} (hp : Function.Surjective p)
  (hpγ : ∀ a, p a = 0 ↔ γ (Pi.single b 1) * a = 0) (hγ : ∀ z, p (γ z) = algebraMap _ A (z b))
  {H M V : Type*} [CommRing H] [Algebra R H] [Algebra (torusGerm k Λ) H] [Algebra R L]
  [Algebra (torusGerm k Λ) L] [Algebra H L] [IsScalarTower R H L]
  [IsScalarTower (torusGerm k Λ) H L] [IsFractionRing H L] [AddCommGroup M] [Module R M]
  [Module H M] [IsScalarTower R H M] [AddCommGroup V] [Module R V] [Module H V] [Module L V]
  [IsScalarTower R L V] [IsScalarTower H L V] [IsScalarTower R H V] {j : M →ₗ[H] V}
  (hj : IsBaseChange L j)

include hp hpγ hγ hj

/-- **The lattice of a module over a block**: if the invariant functions act on a module by their
values at the point `c b`, up to torsion, then its lattice is a module over the block of `c b`. -/
theorem exists_module_block [Module B M] [IsScalarTower R B M] [SMulCommClass B H M]
    (hψ : ∀ (y : stableGerms W s) (m : M),
      γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) • m =
        algebraMap (torusGerm k Λ) H y • m)
    (hh : ∀ f (v : M), ∃ r : H, r ≠ 0 ∧ r • (γ (fun i => expandInvariants W (c i) m f) • v -
      algebraMap (torusGerm k Λ) H (expandInvariants W (c b) m f) • v) = 0) :
    ∃ (_ : Module A V) (_ : IsScalarTower R A V) (_ : SMulCommClass L A V)
      (_ : Module A (LinearMap.range j)) (_ : IsScalarTower R A (LinearMap.range j)),
      (∀ a m, p a • j m = j (a • m)) ∧
      (∀ (a : A) (n : LinearMap.range j), ((a • n : LinearMap.range j) : V) = a • (n : V)) ∧
      ∀ (z : stableGerms W (c b)) (v : V),
        algebraMap _ A z • v = algebraMap (torusGerm k Λ) L z • v := by
  have : IsDomain H := (IsFractionRing.injective H L).isDomain
  have : IsLocalizedModule (nonZeroDivisors H) j := (isLocalizedModule_iff_isBaseChange _ L j).2 hj
  have h0 (v : M) : j v = 0 ↔ ∃ r : H, r ≠ 0 ∧ r • v = 0 :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors H) j).trans
      ⟨fun ⟨r, hr⟩ => ⟨r, nonZeroDivisors.ne_zero r.2, hr⟩,
        fun ⟨r, hr, h⟩ => ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, h⟩⟩
  have hK (y : torusGerm k Λ) (v : M) :
      j (algebraMap _ H y • v) = algebraMap (torusGerm k Λ) L y • j v := by
    rw [map_smul, ← algebraMap_smul L, ← IsScalarTower.algebraMap_apply]
  obtain ⟨_, _, _, -, -, h1, -⟩ := exists_module_range (p := AlgHom.id R B) Function.surjective_id
    hj fun a ha m => ⟨1, one_ne_zero, by rw [show a = 0 from ha, zero_smul, smul_zero]⟩
  have : SMulCommClass B L V := .symm _ _ _
  have hB {x : B} {a : L} (h : ∀ v, j (x • v) = a • j v) (v : V) : x • v = a • v :=
    LinearMap.congr_fun (hj.algHom_ext (toModuleEnd L V x) (a • 1) fun v =>
      (h1 x v).trans (h v)) v
  have key (z : ∀ i, stableGerms W (c i)) (v : V) :
      γ z • v = algebraMap (torusGerm k Λ) L (z b) • v :=
    smul_eq_smul_of_expandInvariants hl hm hc hinj hsurj γ (algebraMap _ L)
      (fun y => hB fun v => (congrArg j (hψ y v)).trans (hK _ v))
      (fun f => hB fun v => (sub_eq_zero.1 ((map_sub j _ _).symm.trans
        ((h0 _).2 (hh f v)))).trans (hK _ v)) z v
  obtain ⟨_, _, _, _, _, h2, h3⟩ := exists_module_range hp hj fun a ha v => (h0 _).1 <| by
    have h := key (Pi.single b 1) (j (a • v))
    rw [Pi.single_eq_same, OneMemClass.coe_one, map_one, one_smul] at h
    rw [← h, ← show a • j v = _ from h1 a v, smul_smul, (hpγ a).1 ha, zero_smul]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, h2, h3,
    fun z v => ?_⟩
  have : SMulCommClass A L V := .symm _ _ _
  refine LinearMap.congr_fun (hj.algHom_ext (toModuleEnd L V (algebraMap _ A z))
    (algebraMap (torusGerm k Λ) L z • 1) fun v => ?_) v
  have h := key (Pi.single b z) (j v)
  rw [Pi.single_eq_same] at h
  have h4 : algebraMap _ A z = p (γ (Pi.single b z)) := by rw [hγ, Pi.single_eq_same]
  exact (congrArg (· • j v) h4).trans ((h2 _ v).trans ((h1 _ v).symm.trans h))

/-- **The lattice of a block**: the image in its generic fibre of the cokernel of `X - χ` on the
columns over the left ideal of `e`. -/
theorem exists_blockLattice {ψ : stableGerms W s →+* R}
    (hψ : ∀ y, γ (fun i => Subalgebra.inclusion (stableGerms_le W (hc i)) y) = algebraMap R B (ψ y))
    (hψH : ∀ y, algebraMap R H (ψ y) = algebraMap (torusGerm k Λ) H y) [Algebra.IsIntegral R H]
    [FaithfulSMul R L] {D ι : Type*} [Ring D] [Algebra R D] [Algebra H D] [IsScalarTower R H D]
    [Fintype ι] [DecidableEq ι] {δ : B →ₐ[R] Matrix ι ι D} {X : Matrix ι ι D}
    (hX : ∀ a, δ a * X = X * δ a) {χ : H} {e : D} {q : (ι → Ideal.span {e}) →ₗ[H] M}
    (hq : Function.Surjective q)
    (hq0 : ∀ w, q w = 0 ↔ ∃ u : ι → Ideal.span {e}, w = X • u - χ • u)
    (hh : ∀ f (w : ι → Ideal.span {e}), ∃ r : H, r ≠ 0 ∧
      r • (q (δ (γ fun i => expandInvariants W (c i) m f) • w) -
        algebraMap (torusGerm k Λ) H (expandInvariants W (c b) m f) • q w) = 0) :
    ∃ (_ : Module A V) (_ : IsScalarTower R A V) (_ : SMulCommClass L A V)
      (_ : Module A (LinearMap.range j)) (_ : IsScalarTower R A (LinearMap.range j))
      (π : (ι → D) →ₗ[R] LinearMap.range j),
      (∀ (a : A) (n : LinearMap.range j), ((a • n : LinearMap.range j) : V) = a • (n : V)) ∧
      (∀ (z : stableGerms W (c b)) (v : V),
        algebraMap _ A z • v = algebraMap (torusGerm k Λ) L z • v) ∧
      Function.Surjective π ∧ (∀ a w, π (δ a *ᵥ w) = p a • π w) ∧
      (∀ (a : H) w, π (a • w) = a • π w) ∧
      ∀ w, π w = 0 ↔ ∃ r : R, r ≠ 0 ∧ ∃ u : ι → D, ∀ i,
        r • (w i * e) = ((X *ᵥ u) i - χ • u i) * e := by
  obtain ⟨_, _, _, h1⟩ := exists_module_coker hq hq0 hX
  obtain ⟨_, _, _, _, _, h2, h3, h4⟩ := exists_module_block hl hm hc hinj hsurj hp hpγ hγ hj
    (fun y n => by rw [hψ, algebraMap_smul, ← algebraMap_smul H, hψH]) fun f n => by
      obtain ⟨w, rfl⟩ := hq n
      obtain ⟨r, hr, h⟩ := hh f w
      exact ⟨r, hr, by rw [h1, h]⟩
  let ε : (ι → D) →ₗ[H] ι → Ideal.span {e} :=
    { toFun w i := ⟨w i * e, Ideal.mem_span_singleton'.2 ⟨_, rfl⟩⟩
      map_add' w w' := funext fun i => Subtype.ext (add_mul _ _ _)
      map_smul' a w := funext fun i => Subtype.ext (smul_mul_assoc _ _ _) }
  have hε (T : Matrix ι ι D) (w : ι → D) : ε (T *ᵥ w) = T • ε w :=
    funext fun i => Subtype.ext <| by
      rw [Matrix.Module.smul_apply, Submodule.coe_sum]
      exact (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)
  have hεs : Function.Surjective ε := fun w => by
    choose u hu using fun i => Ideal.mem_span_singleton'.1 (w i).2
    exact ⟨u, funext fun i => Subtype.ext (hu i)⟩
  let π := j.rangeRestrict ∘ₗ q ∘ₗ ε
  have hπ (w : ι → D) : (π w : V) = j (q (ε w)) := rfl
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    π.restrictScalars R, h3, h4, j.surjective_rangeRestrict.comp (hq.comp hεs),
    fun a w => Subtype.ext ?_, map_smul π, fun w => ?_⟩
  · change (π _ : V) = ((p a • π w : LinearMap.range j) : V)
    rw [hπ, hε, ← h1, ← h2, h3, hπ]
  have : IsDomain H := (IsFractionRing.injective H L).isDomain
  have : Nontrivial R := (algebraMap R L).domain_nontrivial
  have : IsLocalizedModule (nonZeroDivisors H) j := (isLocalizedModule_iff_isBaseChange _ L j).2 hj
  have h5 (r : R) : algebraMap R H r • q (ε w) = 0 ↔ ∃ u : ι → D, ∀ i,
      r • (w i * e) = ((X *ᵥ u) i - χ • u i) * e := by
    rw [← map_smul, hq0, hεs.exists]
    refine exists_congr fun u => ?_
    rw [← hε, ← map_smul, ← map_smul, ← map_sub, funext_iff]
    refine forall_congr' fun i => Subtype.ext_iff.trans ?_
    change (algebraMap R H r • w i) * e = _ ↔ _
    rw [algebraMap_smul, smul_mul_assoc]
    rfl
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero]
  refine (IsLocalizedModule.eq_zero_iff (nonZeroDivisors H) j).trans ⟨fun ⟨r, hr⟩ => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb⟩ :=
      (Algebra.IsIntegral.isIntegral (R := R) r.1).isAlgebraic.exists_nonzero_dvd r.2
    refine ⟨a, ha, (h5 a).1 ?_⟩
    rw [hb, mul_comm, mul_smul, show r.1 • q (ε w) = 0 from hr, smul_zero]
  · rintro ⟨r, hr, h⟩
    refine ⟨⟨algebraMap R H r, mem_nonZeroDivisors_of_ne_zero fun h => hr ?_⟩, (h5 r).2 h⟩
    exact FaithfulSMul.algebraMap_injective R L (by
      rw [IsScalarTower.algebraMap_apply R H L, h, map_zero, map_zero])

end StatementNotions.GenusOne
