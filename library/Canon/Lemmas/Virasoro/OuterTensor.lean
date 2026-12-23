import Canon.Algebra.Vertex.Virasoro.Basic
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.Algebra.Lie.TensorProduct

/-!
# Outer tensor products of representations of the Virasoro algebra

For modules `M`, `Mbar` of the Virasoro algebra the tensor product `M ⊗ Mbar` is a module of two
commuting copies of the Virasoro algebra, the first acting on `M` and the second on `Mbar`.  On
a direct sum of such outer tensor products the first copy acts on the left factors of the
summands and the second copy on the right factors.

## Main definitions and results

* `VirasoroAlgebra.OuterTensor M Mbar`: the tensor product as a module of
  `VirasoroAlgebra × VirasoroAlgebra`, with `VirasoroAlgebra.OuterTensor.lie_tmul`.
* `VirasoroAlgebra.outerSumEquiv M Mbar`: the identity, from the direct sum of the tensor
  products to the direct sum of the outer tensor products, with
  `VirasoroAlgebra.lie_left_outerSumEquiv` and `VirasoroAlgebra.lie_right_outerSumEquiv`.
* `VirasoroAlgebra.ZeroAction W`: a vector space with the zero action of the Virasoro algebra,
  and `VirasoroAlgebra.TrivialModule`, the one-dimensional one, which is irreducible.
* `VirasoroAlgebra.exists_dual_eq_one`, `VirasoroAlgebra.tmul_ne_zero`: linear algebra of pure
  tensors over the complex numbers.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace VirasoroAlgebra

/-! ### Pure tensors -/

section PureTensor

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A nonzero vector has the value one under some linear functional. -/
theorem exists_dual_eq_one {w : W} (hw : w ≠ 0) : ∃ φ : W →ₗ[ℂ] ℂ, φ w = 1 := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℂ W w) (LinearMap.ker_toSpanSingleton ℂ hw)
  exact ⟨φ, by simpa using LinearMap.congr_fun hφ 1⟩

/-- Contraction of the second factor of a tensor product with a linear functional. -/
def contractRight (φ : W →ₗ[ℂ] ℂ) : V ⊗[ℂ] W →ₗ[ℂ] V :=
  (TensorProduct.rid ℂ V).toLinearMap ∘ₗ φ.lTensor V

/-- The contraction of a pure tensor with a functional on the second factor. -/
theorem contractRight_tmul (φ : W →ₗ[ℂ] ℂ) (v : V) (w : W) :
    contractRight φ (v ⊗ₜ[ℂ] w) = φ w • v := by
  simp [contractRight]

/-- Contraction of the first factor of a tensor product with a linear functional. -/
def contractLeft (φ : V →ₗ[ℂ] ℂ) : V ⊗[ℂ] W →ₗ[ℂ] W :=
  (TensorProduct.lid ℂ W).toLinearMap ∘ₗ φ.rTensor W

/-- The contraction of a pure tensor with a functional on the first factor. -/
theorem contractLeft_tmul (φ : V →ₗ[ℂ] ℂ) (v : V) (w : W) :
    contractLeft φ (v ⊗ₜ[ℂ] w) = φ v • w := by
  simp [contractLeft]

/-- Tensoring with a nonzero vector on the right is injective. -/
theorem tmul_left_injective {w : W} (hw : w ≠ 0) :
    Function.Injective fun v : V => v ⊗ₜ[ℂ] w := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one hw
  intro v v' h
  simpa [contractRight_tmul, hφ] using congrArg (contractRight φ) h

/-- Tensoring with a nonzero vector on the left is injective. -/
theorem tmul_right_injective {v : V} (hv : v ≠ 0) :
    Function.Injective fun w : W => v ⊗ₜ[ℂ] w := by
  obtain ⟨φ, hφ⟩ := exists_dual_eq_one hv
  intro w w' h
  simpa [contractLeft_tmul, hφ] using congrArg (contractLeft φ) h

/-- A tensor product of nonzero vectors is nonzero. -/
theorem tmul_ne_zero {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[ℂ] w ≠ 0 :=
  fun h => hv (tmul_left_injective hw (h.trans (TensorProduct.zero_tmul V w).symm))

end PureTensor

/-! ### The outer tensor product -/

/-- The tensor product `M ⊗ Mbar` of two modules of the Virasoro algebra, as a module of two
copies of the Virasoro algebra: the first copy acts on `M` and the second on `Mbar`. -/
def OuterTensor (M Mbar : Type*) [AddCommGroup M] [Module ℂ M] [AddCommGroup Mbar]
    [Module ℂ Mbar] : Type _ :=
  M ⊗[ℂ] Mbar

namespace OuterTensor

variable {M Mbar : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup Mbar] [Module ℂ Mbar]

instance : AddCommGroup (OuterTensor M Mbar) := inferInstanceAs (AddCommGroup (M ⊗[ℂ] Mbar))

instance : Module ℂ (OuterTensor M Mbar) := inferInstanceAs (Module ℂ (M ⊗[ℂ] Mbar))

/-- The pure tensor `m ⊗ n` as a vector of the outer tensor product. -/
def tmul (m : M) (n : Mbar) : OuterTensor M Mbar := m ⊗ₜ[ℂ] n

/-- A pure tensor with second factor zero vanishes. -/
theorem tmul_zero (m : M) : tmul m (0 : Mbar) = 0 :=
  TensorProduct.tmul_zero Mbar m

/-- A pure tensor with first factor zero vanishes. -/
theorem zero_tmul (n : Mbar) : tmul (0 : M) n = 0 :=
  TensorProduct.zero_tmul M n

variable [LieRingModule VirasoroAlgebra M] [LieModule ℂ VirasoroAlgebra M]
  [LieRingModule VirasoroAlgebra Mbar] [LieModule ℂ VirasoroAlgebra Mbar]

instance : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (OuterTensor M Mbar) :=
  letI : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) M :=
    LieRingModule.compLieHom M (LieHom.fst ℂ VirasoroAlgebra VirasoroAlgebra)
  letI : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) M :=
    LieModule.compLieHom M (LieHom.fst ℂ VirasoroAlgebra VirasoroAlgebra)
  letI : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) Mbar :=
    LieRingModule.compLieHom Mbar (LieHom.snd ℂ VirasoroAlgebra VirasoroAlgebra)
  letI : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) Mbar :=
    LieModule.compLieHom Mbar (LieHom.snd ℂ VirasoroAlgebra VirasoroAlgebra)
  inferInstanceAs (LieRingModule (VirasoroAlgebra × VirasoroAlgebra) (M ⊗[ℂ] Mbar))

instance : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (OuterTensor M Mbar) :=
  letI : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) M :=
    LieRingModule.compLieHom M (LieHom.fst ℂ VirasoroAlgebra VirasoroAlgebra)
  letI : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) M :=
    LieModule.compLieHom M (LieHom.fst ℂ VirasoroAlgebra VirasoroAlgebra)
  letI : LieRingModule (VirasoroAlgebra × VirasoroAlgebra) Mbar :=
    LieRingModule.compLieHom Mbar (LieHom.snd ℂ VirasoroAlgebra VirasoroAlgebra)
  letI : LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) Mbar :=
    LieModule.compLieHom Mbar (LieHom.snd ℂ VirasoroAlgebra VirasoroAlgebra)
  inferInstanceAs (LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) (M ⊗[ℂ] Mbar))

/-- The two copies of the Virasoro algebra act on the factors of a pure tensor. -/
theorem lie_tmul (x y : VirasoroAlgebra) (m : M) (n : Mbar) :
    ⁅((x, y) : VirasoroAlgebra × VirasoroAlgebra), tmul m n⁆ =
      tmul ⁅x, m⁆ n + tmul m ⁅y, n⁆ :=
  rfl

end OuterTensor

section OuterSum

variable {ι : Type*} (M Mbar : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  [∀ i, AddCommGroup (Mbar i)] [∀ i, Module ℂ (Mbar i)]

/-- The identity map from the direct sum of the tensor products `M i ⊗ Mbar i` to the direct sum
of the outer tensor products, which is a module of two copies of the Virasoro algebra. -/
def outerSumEquiv :
    (⨁ i, M i ⊗[ℂ] Mbar i) ≃ₗ[ℂ] ⨁ i, OuterTensor (M i) (Mbar i) :=
  LinearEquiv.refl ℂ _

variable [DecidableEq ι]

/-- The identity map sends a pure tensor of a summand to the same pure tensor. -/
theorem outerSumEquiv_lof_tmul (i : ι) (m : M i) (n : Mbar i) :
    outerSumEquiv M Mbar (DirectSum.lof ℂ ι (fun i => M i ⊗[ℂ] Mbar i) i (m ⊗ₜ[ℂ] n)) =
      DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m n) :=
  rfl

variable [∀ i, LieRingModule VirasoroAlgebra (M i)] [∀ i, LieModule ℂ VirasoroAlgebra (M i)]
  [∀ i, LieRingModule VirasoroAlgebra (Mbar i)] [∀ i, LieModule ℂ VirasoroAlgebra (Mbar i)]

/-- The two copies of the Virasoro algebra act on the factors of a pure tensor of a summand. -/
theorem lie_lof_tmul (x y : VirasoroAlgebra) (i : ι) (m : M i) (n : Mbar i) :
    ⁅((x, y) : VirasoroAlgebra × VirasoroAlgebra),
        DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m n)⁆ =
      DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul ⁅x, m⁆ n) +
        DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i
          (OuterTensor.tmul m ⁅y, n⁆) := by
  have h := (DirectSum.lieModuleOf ℂ ι (VirasoroAlgebra × VirasoroAlgebra)
    (fun i => OuterTensor (M i) (Mbar i)) i).map_lie (x, y) (OuterTensor.tmul m n)
  rw [OuterTensor.lie_tmul, map_add] at h
  exact h.symm

/-- The first copy of the Virasoro algebra acts on the left factors of the summands. -/
theorem lie_left_outerSumEquiv (i : ι) (x : VirasoroAlgebra) (m : M i) (n : Mbar i) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra),
        outerSumEquiv M Mbar (DirectSum.lof ℂ ι (fun i => M i ⊗[ℂ] Mbar i) i (m ⊗ₜ[ℂ] n))⁆ =
      outerSumEquiv M Mbar (DirectSum.lof ℂ ι (fun i => M i ⊗[ℂ] Mbar i) i (⁅x, m⁆ ⊗ₜ[ℂ] n)) := by
  rw [outerSumEquiv_lof_tmul, outerSumEquiv_lof_tmul, lie_lof_tmul, zero_lie,
    OuterTensor.tmul_zero, map_zero, add_zero]

/-- The second copy of the Virasoro algebra acts on the right factors of the summands. -/
theorem lie_right_outerSumEquiv (i : ι) (x : VirasoroAlgebra) (m : M i) (n : Mbar i) :
    ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra),
        outerSumEquiv M Mbar (DirectSum.lof ℂ ι (fun i => M i ⊗[ℂ] Mbar i) i (m ⊗ₜ[ℂ] n))⁆ =
      outerSumEquiv M Mbar (DirectSum.lof ℂ ι (fun i => M i ⊗[ℂ] Mbar i) i (m ⊗ₜ[ℂ] ⁅x, n⁆)) := by
  rw [outerSumEquiv_lof_tmul, outerSumEquiv_lof_tmul, lie_lof_tmul, zero_lie,
    OuterTensor.zero_tmul, map_zero, zero_add]

end OuterSum

/-! ### Descendants and the span of the lowering modes -/

section Descendant

variable {V : Type*} [AddCommGroup V] [LieRingModule VirasoroAlgebra V]

/-- The descendant of a vector for the empty list is the vector. -/
theorem descendant_nil (v : V) : descendant v [] = v :=
  rfl

/-- A descendant for a list `n :: l` is `L_{-n-1}` applied to the descendant for `l`. -/
theorem descendant_cons (v : V) (n : ℕ) (l : List ℕ) :
    descendant v (n :: l) = ⁅L (-((n : ℤ) + 1)), descendant v l⁆ :=
  rfl

/-- The descendants of the zero vector vanish. -/
theorem descendant_zero (l : List ℕ) : descendant (0 : V) l = 0 := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [descendant_cons, ih, lie_zero]

variable [Module ℂ V]

/-- The lowering modes generate nothing from the zero vector. -/
theorem vacuumModule_zero : vacuumModule (0 : V) = ⊥ := by
  rw [vacuumModule, Submodule.span_eq_bot]
  rintro _ ⟨l, rfl⟩
  exact descendant_zero l

/-- In the zero module the descendants of the zero vector span everything. -/
theorem vacuumModule_eq_top_of_subsingleton [Subsingleton V] (v : V) : vacuumModule v = ⊤ :=
  eq_top_iff.mpr fun x _ => by
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _

/-- A vector whose lowering descendants span a nonzero module is nonzero. -/
theorem ne_zero_of_vacuumModule_eq_top [Nontrivial V] {v : V} (hv : vacuumModule v = ⊤) :
    v ≠ 0 := by
  rintro rfl
  rw [vacuumModule_zero] at hv
  exact bot_ne_top hv

/-- In an irreducible module every nonzero vector generates the module. -/
theorem lieSpan_singleton_eq_top [LieModule.IsIrreducible ℂ VirasoroAlgebra V] {v : V}
    (hv : v ≠ 0) : LieSubmodule.lieSpan ℂ VirasoroAlgebra {v} = ⊤ := by
  refine (eq_bot_or_eq_top (LieSubmodule.lieSpan ℂ VirasoroAlgebra {v})).resolve_left
    fun h => hv ?_
  exact (LieSubmodule.lieSpan_eq_bot_iff ℂ VirasoroAlgebra V).mp h v rfl

variable [LieModule ℂ VirasoroAlgebra V]

/-- The descendants of a multiple of a vector are the multiples of its descendants. -/
theorem descendant_smul (c : ℂ) (v : V) (l : List ℕ) :
    descendant (c • v) l = c • descendant v l := by
  induction l with
  | nil => rfl
  | cons n l ih => rw [descendant_cons, ih, lie_smul, descendant_cons]

/-- Rescaling a vector by a nonzero number does not change the span of its descendants. -/
theorem vacuumModule_smul {c : ℂ} (hc : c ≠ 0) (v : V) :
    vacuumModule (c • v) = vacuumModule v := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨l, rfl⟩
    rw [descendant_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · rintro _ ⟨l, rfl⟩
    have h : descendant v l = c⁻¹ • descendant (c • v) l := by
      rw [descendant_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

end Descendant

/-! ### Modules with the zero action -/

/-- A complex vector space `W` as a module of the Virasoro algebra on which every element acts
by zero. -/
def ZeroAction (W : Type*) : Type _ := W

namespace ZeroAction

variable {W : Type*} [AddCommGroup W]

instance : AddCommGroup (ZeroAction W) := inferInstanceAs (AddCommGroup W)

instance [Subsingleton W] : Subsingleton (ZeroAction W) := inferInstanceAs (Subsingleton W)

instance : LieRingModule VirasoroAlgebra (ZeroAction W) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero 0).symm
  lie_add _ _ _ := (add_zero 0).symm
  leibniz_lie _ _ _ := (add_zero 0).symm

/-- Every element of the Virasoro algebra acts by zero. -/
theorem lie_eq_zero (x : VirasoroAlgebra) (m : ZeroAction W) : ⁅x, m⁆ = 0 :=
  rfl

variable [Module ℂ W]

instance : Module ℂ (ZeroAction W) := inferInstanceAs (Module ℂ W)

instance : LieModule ℂ VirasoroAlgebra (ZeroAction W) where
  smul_lie _ _ _ := (smul_zero _).symm
  lie_smul _ _ _ := (smul_zero _).symm

/-- The identity of `W`, to the module with the zero action. -/
def of : W ≃ₗ[ℂ] ZeroAction W := LinearEquiv.refl ℂ W

/-- For the zero action the highest weight vectors are the nonzero vectors, of weight `0`. -/
theorem isHighestWeightVector_iff {v : ZeroAction W} {h : ℂ} :
    IsHighestWeightVector v h ↔ v ≠ 0 ∧ h = 0 := by
  refine ⟨fun hv => ⟨hv.1, ?_⟩, ?_⟩
  · have h0 : h • v = 0 := hv.2.1.symm
    exact (smul_eq_zero.mp h0).resolve_right hv.1
  · rintro ⟨hv, rfl⟩
    exact ⟨hv, (zero_smul ℂ v).symm, fun n _ => rfl⟩

end ZeroAction

/-! ### The trivial module -/

/-- The trivial representation of the Virasoro algebra: the complex numbers, on which every
element acts by zero. -/
abbrev TrivialModule : Type := ZeroAction ℂ

namespace TrivialModule

/-- The vector `1` of the trivial module. -/
def one : TrivialModule := ZeroAction.of 1

/-- The vector `1` of the trivial module is not zero. -/
theorem one_ne_zero : one ≠ 0 :=
  (LinearEquiv.map_ne_zero_iff ZeroAction.of).mpr (_root_.one_ne_zero : (1 : ℂ) ≠ 0)

/-- Every vector of the trivial module is a multiple of `1`. -/
theorem eq_smul_one (m : TrivialModule) : ∃ c : ℂ, m = c • one :=
  ⟨ZeroAction.of.symm m, ZeroAction.of.symm.injective <| by
    rw [map_smul, one, LinearEquiv.symm_apply_apply, smul_eq_mul, mul_one]⟩

instance : Nontrivial TrivialModule := ⟨⟨one, 0, one_ne_zero⟩⟩

/-- The trivial module is irreducible. -/
theorem isIrreducible : LieModule.IsIrreducible ℂ VirasoroAlgebra TrivialModule := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  obtain ⟨m, hm, hm0⟩ : ∃ m ∈ N, m ≠ 0 := by
    by_contra hcon
    exact hN ((LieSubmodule.eq_bot_iff N).mpr fun m hm =>
      by_contra fun hm0 => hcon ⟨m, hm, hm0⟩)
  obtain ⟨c, rfl⟩ := eq_smul_one m
  have hc : c ≠ 0 := by
    rintro rfl
    exact hm0 (zero_smul ℂ one)
  refine eq_top_iff.mpr fun m' _ => ?_
  obtain ⟨c', rfl⟩ := eq_smul_one m'
  have h : c' • one = (c' * c⁻¹) • c • one := by
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [h]
  exact N.smul_mem _ hm

/-- In the trivial module the descendants of a vector span the module exactly when the vector
is nonzero. -/
theorem vacuumModule_eq_top_iff {v : TrivialModule} : vacuumModule v = ⊤ ↔ v ≠ 0 := by
  refine ⟨ne_zero_of_vacuumModule_eq_top, fun hv => ?_⟩
  obtain ⟨c, rfl⟩ := eq_smul_one v
  have hc : c ≠ 0 := by
    rintro rfl
    exact hv (zero_smul ℂ one)
  refine eq_top_iff.mpr fun m _ => ?_
  obtain ⟨c', rfl⟩ := eq_smul_one m
  have h : c' • one = (c' * c⁻¹) • descendant (c • one) [] := by
    rw [descendant_nil, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)

end TrivialModule

end VirasoroAlgebra
