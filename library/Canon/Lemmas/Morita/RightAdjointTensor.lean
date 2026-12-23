/-
Tensoring with a bimodule is a right adjoint exactly for the finitely generated projective ones.
-/
import Canon.Lemmas.Morita.BimoduleLinear
import Canon.Lemmas.Morita.TensorHom
import Canon.Morita.Bicategory
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Algebra.Module.Projective

/-!
# Right adjoints among the tensor functors

For an `(S, R)`-bimodule `M` the functor `M ⊗_R (-)` from left `R`-modules to left `S`-modules,
both read as bimodules with the base ring on the right, is a right adjoint if and only if the
right `R`-module `M` is finitely generated and projective.  In one direction the unit at `S` of
an adjunction gives a finite dual basis of `M`; in the other the functor `N ⊗_S (-)` of the right
dual `N` of `M` is left adjoint, with the dual basis as unit and evaluation as counit.

* `Morita.BimoduleCat.tensorLeft`: the functor `M ⊗_R (-)`.
* `Morita.BimoduleCat.isRightAdjoint_tensorLeft_iff`: the criterion by a finite dual basis.
* `Morita.BimoduleCat.isRightAdjoint_tensorLeft_iff_finite_projective`: the criterion by finite
  generation and projectivity.
-/

noncomputable section

universe u

open CategoryTheory MulOpposite

namespace Morita.BimoduleCat

open Bimodule

variable {k : Type u} [CommRing k] {S R : Type u} [Ring S] [Algebra k S] [Ring R] [Algebra k R]

/-- The functor `M ⊗_R (-)` from left `R`-modules to left `S`-modules: precomposition with `M` in
the Morita bicategory. -/
abbrev tensorLeft (M : BimoduleCat k S R) : BimoduleCat k R k ⥤ BimoduleCat k S k :=
  Bicategory.precomp (a := Alg2.of k S) (b := Alg2.of k R) (Alg2.of k k) M

variable (M : BimoduleCat k S R) {T : Type u} [Ring T] [Algebra k T]

/-- The right dual of `M`: the maps of right `R`-modules from `M` to `R`. -/
def rightDual : Submodule k (M.carrier →ₗ[k] R) where
  carrier := {φ | ∀ (r : R) m, φ (M.str.rsmul (op r) m) = φ m * r}
  zero_mem' r m := by simp
  add_mem' hf hg r m := by simp [hf r m, hg r m, add_mul]
  smul_mem' c φ hf r m := by simp [hf r m]

/-- The right dual of `M` as an `(R, S)`-bimodule, `(r · φ · s) m = r * φ (s · m)`. -/
abbrev rightDualObj : BimoduleCat k R S :=
  of (X := rightDual M)
    { lsmul := AlgHom.ofLinearMap
        { toFun := fun r =>
            { toFun := fun φ => ⟨LinearMap.mulLeft k r ∘ₗ φ.1, fun r' m => by
                simp [φ.2 r' m, mul_assoc]⟩
              map_add' := fun φ ψ => Subtype.ext (LinearMap.comp_add _ _ _)
              map_smul' := fun c φ => Subtype.ext (LinearMap.comp_smul _ _ _) }
          map_add' := fun r r' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp [add_mul])
          map_smul' := fun c r => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp) }
        (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by simp))
        (fun r r' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
          simp))
      rsmul := AlgHom.ofLinearMap
        { toFun := fun s =>
            { toFun := fun φ => ⟨φ.1 ∘ₗ M.str.lsmul s.unop, fun r m => by
                simp only [LinearMap.comp_apply, M.str.lsmul_rsmul, φ.2 r]⟩
              map_add' := fun φ ψ => Subtype.ext (LinearMap.add_comp _ _ _)
              map_smul' := fun c φ => Subtype.ext (LinearMap.smul_comp _ _ _) }
          map_add' := fun s s' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp)
          map_smul' := fun c s => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by
            simp) }
        (LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by simp))
        (fun s s' => LinearMap.ext fun φ => Subtype.ext (LinearMap.ext fun m => by simp))
      lsmul_rsmul := fun _ _ _ => rfl }

variable (k) in
/-- An algebra as a left module over itself, read as a bimodule with `k` on the right. -/
abbrev leftRegular (A : Type u) [Ring A] [Algebra k A] : BimoduleCat k A k :=
  of (X := A)
    { lsmul := Algebra.lsmul k k A
      rsmul := (Algebra.lsmul k k A).comp (AlgHom.op (Algebra.ofId k A))
      lsmul_rsmul := fun a c x => smul_comm a (AlgHom.op (Algebra.ofId k A) c) x }

/-- A finite dual basis of the right `R`-module `M`. -/
structure DualBasis where
  /-- The number of elements. -/
  n : ℕ
  /-- The elements. -/
  x : Fin n → M.carrier
  /-- The coordinates. -/
  f : Fin n → rightDual M
  /-- Every element is the sum of the elements times its coordinates. -/
  sum_eq : ∀ m, ∑ i, M.str.rsmul (op ((f i).1 m)) (x i) = m

/-- An adjunction with `M ⊗_R (-)` on the right gives a dual basis: the unit at `S`. -/
theorem nonempty_dualBasis_of_isRightAdjoint (h : (tensorLeft M).IsRightAdjoint) :
    Nonempty (DualBasis M) := by
  have adj := Adjunction.ofIsRightAdjoint (tensorLeft M)
  set G := (tensorLeft M).leftAdjoint
  let S₀ : BimoduleCat k S k := leftRegular k S
  let R₀ : BimoduleCat k R k := leftRegular k R
  -- an element of an `(S, k)`-bimodule is a map out of `S`
  have elem : ∀ {Y : BimoduleCat k S k} (y : Y.carrier),
      ∃ g : S₀ ⟶ Y, g (1 : S) = y := fun {Y} y => by
    refine ⟨Hom.mk' (Y.str.lsmul.toLinearMap.flip y) ⟨fun s (t : S) => ?_, fun c (t : S) => ?_⟩,
      ?_⟩
    · show Y.str.lsmul (s * t) y = Y.str.lsmul s (Y.str.lsmul t y)
      rw [map_mul, Module.End.mul_apply]
    · show Y.str.lsmul (t * algebraMap k S c.unop) y = Y.str.rsmul c (Y.str.lsmul t y)
      rw [map_mul, Module.End.mul_apply, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]
      exact (LinearMap.congr_fun (Y.str.rsmul.commutes c.unop) _).symm
    · show Y.str.lsmul 1 y = y
      rw [map_one, Module.End.one_apply]
  -- the unit at `S` is a finite sum of pure tensors
  obtain ⟨n, x, w, hu⟩ : ∃ (n : ℕ) (x : Fin n → M.carrier) (w : Fin n → (G.obj S₀).carrier),
      adj.unit.app S₀ (1 : S) = ∑ i, tmul M.str (G.obj S₀).str (x i) (w i) := by
    generalize (adj.unit.app S₀ (1 : S) : Tensor M.str (G.obj S₀).str) = z
    induction z using Tensor.induction_on with
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, (Finset.sum_empty).symm⟩
    | tmul m v => exact ⟨1, fun _ => m, fun _ => v, (Fin.sum_univ_one fun _ => tmul M.str (G.obj S₀).str m v).symm⟩
    | add z z' hz hz' =>
      obtain ⟨n, x, w, rfl⟩ := hz
      obtain ⟨n', x', w', rfl⟩ := hz'
      refine ⟨n + n', Fin.append x x', Fin.append w w', ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rfl
  -- so a map out of the left adjoint is determined by, and takes, any value on the unit
  have univ : ∀ z : Tensor M.str R₀.str, ∃ φ : G.obj S₀ ⟶ R₀,
      ∑ i, tmul M.str R₀.str (x i) (φ (w i)) = z ∧
      ∀ ψ : G.obj S₀ ⟶ R₀, ∑ i, tmul M.str R₀.str (x i) (ψ (w i)) = z → ψ = φ := by
    have hval : ∀ ψ : G.obj S₀ ⟶ R₀, adj.homEquiv S₀ R₀ ψ (1 : S) =
        ∑ i, tmul M.str R₀.str (x i) (ψ (w i)) := fun ψ => by
      rw [Adjunction.homEquiv_unit]
      refine (congrArg (whiskerLeft M ψ) hu).trans ?_
      exact (map_sum (whiskerLeft M ψ).toLinearMap _ _).trans rfl
    intro z
    obtain ⟨g, hg⟩ := elem (Y := (tensorLeft M).obj R₀) z
    refine ⟨(adj.homEquiv S₀ R₀).symm g, by rw [← hval, Equiv.apply_symm_apply, hg],
      fun ψ hψ => (adj.homEquiv S₀ R₀).injective ?_⟩
    rw [Equiv.apply_symm_apply]
    refine Hom.ext (LinearMap.ext fun (t : S) => ?_)
    have hl : ∀ f : S₀ ⟶ (tensorLeft M).obj R₀,
        f t = ((tensorLeft M).obj R₀).str.lsmul t (f (1 : S)) := fun f =>
      (congrArg (fun s : S => f s) (mul_one t)).symm.trans (Hom.map_lsmul f t (1 : S))
    refine (hl _).trans (Eq.trans ?_ (hl g).symm)
    exact congrArg (((tensorLeft M).obj R₀).str.lsmul t) ((hval ψ).trans (hψ.trans hg.symm))
  choose φ hφ huniq using fun m : M.carrier => univ (tmul M.str R₀.str m (1 : R))
  have hadd : ∀ m m', φ (m + m') = φ m + φ m' := fun m m' => (huniq _ _ (by
    simp only [add_apply, map_add, Finset.sum_add_distrib, hφ, LinearMap.add_apply])).symm
  have hsmul : ∀ (c : k) m, φ (c • m) = c • φ m := fun c m => (huniq _ _ (by
    simp only [smul_apply, map_smul, ← Finset.smul_sum, hφ, LinearMap.smul_apply])).symm
  -- multiplication on the right by an element of `R`
  have hrsmul : ∀ (r : R) m i, φ (M.str.rsmul (op r) m) (w i) = (φ m (w i) : R) * r := by
    intro r m
    let ρ : R₀ ⟶ R₀ := Hom.mk' (LinearMap.mulRight k r) ⟨fun a (b : R) => mul_assoc a b r,
      fun c (b : R) => by
        show b * algebraMap k R c.unop * r = b * r * algebraMap k R c.unop
        rw [mul_assoc, Algebra.commutes, mul_assoc]⟩
    have e : φ (M.str.rsmul (op r) m) = φ m ≫ ρ := (huniq _ _ (by
      have h := congrArg (whiskerLeft M ρ).toLinearMap (hφ m)
      rw [map_sum] at h
      refine h.trans ?_
      show tmul M.str R₀.str m ((1 : R) * r) = _
      rw [one_mul, tmul_rsmul]
      exact congrArg (tmul M.str R₀.str m) (mul_one r).symm)).symm
    intro i
    rw [e]
    rfl
  refine ⟨⟨n, x, fun i =>
    ⟨{ toFun := fun m => φ m (w i)
       map_add' := fun m m' => ?_
       map_smul' := fun c m => ?_ }, fun r m => hrsmul r m i⟩, fun m => ?_⟩⟩
  · rw [hadd, add_apply]
  · rw [hsmul, smul_apply]; rfl
  · let ev : Tensor M.str R₀.str →ₗ[k] M.carrier :=
      Tensor.lift M.str.rsmulBilinear fun b m (t : R) => by
        show M.str.rsmul (op t) (M.str.rsmul (op b) m) = M.str.rsmul (op (b * t)) m
        rw [op_mul, map_mul, Module.End.mul_apply]
    have h := congrArg ev (hφ m)
    rw [map_sum] at h
    refine h.trans ?_
    show M.str.rsmul (op 1) m = m
    rw [op_one, map_one, Module.End.one_apply]

/-- Evaluation `N ⊗_S (M ⊗_R A) → A` of the right dual `N` of `M`. -/
def evalHom (A : BimoduleCat k R T) : tensorObj (rightDualObj M) (tensorObj M A) ⟶ A :=
  Hom.mk'
    (Tensor.lift (s := (rightDualObj M).str) (t := M.str.tensor A.str)
      (LinearMap.mk₂ k (fun (φ : rightDual M) z => Tensor.lift
          (A.str.lsmul.toLinearMap ∘ₗ φ.1) (fun r m a => by
            show A.str.lsmul (φ.1 (M.str.rsmul (op r) m)) a =
              A.str.lsmul (φ.1 m) (A.str.lsmul r a)
            rw [φ.2, map_mul, Module.End.mul_apply]) z)
        (fun φ ψ z => by
          induction z using Tensor.induction_on with
          | zero => simp only [map_zero, add_zero]
          | tmul m a => simp
          | add z w hz hw => simp only [map_add, hz, hw]; abel)
        (fun c φ z => by
          induction z using Tensor.induction_on with
          | zero => simp only [map_zero, smul_zero]
          | tmul m a => simp
          | add z w hz hw => simp only [map_add, hz, hw, smul_add])
        (fun φ z w => map_add _ z w) (fun c φ z => map_smul _ c z))
      fun s φ z => by
        induction z using Tensor.induction_on with
        | zero => simp only [map_zero]
        | tmul m a => rfl
        | add z w hz hw => simp only [map_add, hz, hw])
    (Tensor.isHom_of_tmul
      (fun r φ z => by
        induction z using Tensor.induction_on with
        | zero => simp only [map_zero]
        | tmul m a =>
          show A.str.lsmul (r * φ.1 m) a = A.str.lsmul r (A.str.lsmul (φ.1 m) a)
          rw [map_mul, Module.End.mul_apply]
        | add z w hz hw => simp only [map_add, hz, hw])
      fun c φ z => by
        induction z using Tensor.induction_on with
        | zero => simp only [map_zero]
        | tmul m a => exact A.str.lsmul_rsmul _ c a
        | add z w hz hw => simp only [map_add, hz, hw])

/-- Evaluation sends `φ ⊗ (m ⊗ a)` to `φ m · a`. -/
theorem evalHom_tmul (A : BimoduleCat k R T) (φ : rightDual M) (m : M.carrier) (a : A.carrier) :
    evalHom M A (tmul (rightDualObj M).str (M.str.tensor A.str) φ (tmul M.str A.str m a)) =
      A.str.lsmul (φ.1 m) a :=
  rfl

variable {M}

/-- Applying a coordinate-wise sum: every element of the right dual is the sum of the coordinates
times its values on the elements of a dual basis. -/
theorem DualBasis.sum_lsmul_eq (b : DualBasis M) (φ : rightDual M) :
    ∑ i, (rightDualObj M).str.lsmul (φ.1 (b.x i)) (b.f i) = φ := by
  refine Subtype.ext (LinearMap.ext fun m => ?_)
  conv_rhs => rw [← b.sum_eq m, map_sum]
  refine ((congrArg (fun g : M.carrier →ₗ[k] R => g m) (Submodule.coe_sum _ _ _)).trans
    (LinearMap.sum_apply _ _ _)).trans ?_
  exact Finset.sum_congr rfl fun i _ => (φ.2 _ _).symm

/-- The unit `Y → M ⊗_R (N ⊗_S Y)` of a dual basis, `y ↦ ∑ xᵢ ⊗ (fᵢ ⊗ y)`. -/
def DualBasis.unitHom (b : DualBasis M) (Y : BimoduleCat k S T) :
    Y ⟶ tensorObj M (tensorObj (rightDualObj M) Y) :=
  Hom.mk'
    (∑ j, tmul M.str ((rightDualObj M).str.tensor Y.str) (b.x j) ∘ₗ
      tmul (rightDualObj M).str Y.str (b.f j))
    ⟨fun s y => by
      have hφ := fun j => b.sum_lsmul_eq ((rightDualObj M).str.rsmul (op s) (b.f j))
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, tensor_lsmul_tmul]
      calc ∑ j, tmul M.str ((rightDualObj M).str.tensor Y.str) (b.x j)
            (tmul (rightDualObj M).str Y.str (b.f j) (Y.str.lsmul s y))
          = ∑ j, ∑ i, tmul M.str ((rightDualObj M).str.tensor Y.str)
              (M.str.rsmul (op ((b.f j).1 (M.str.lsmul s (b.x i)))) (b.x j))
              (tmul (rightDualObj M).str Y.str (b.f i) y) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← tmul_rsmul, ← hφ j, map_sum, LinearMap.sum_apply, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← tensor_lsmul_tmul, ← tmul_rsmul]
            rfl
        _ = ∑ i, tmul M.str ((rightDualObj M).str.tensor Y.str) (M.str.lsmul s (b.x i))
              (tmul (rightDualObj M).str Y.str (b.f i) y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← LinearMap.sum_apply, ← map_sum, b.sum_eq],
    fun c y => by
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum, tensor_rsmul_tmul]⟩

/-- The unit sends `y` to `∑ xᵢ ⊗ (fᵢ ⊗ y)`. -/
theorem DualBasis.unitHom_apply (b : DualBasis M) (Y : BimoduleCat k S T) (y : Y.carrier) :
    b.unitHom Y y = ∑ j, tmul M.str ((rightDualObj M).str.tensor Y.str) (b.x j)
      (tmul (rightDualObj M).str Y.str (b.f j) y) :=
  LinearMap.sum_apply _ _ _

/-- The unit is natural. -/
theorem DualBasis.unitHom_naturality (b : DualBasis M) {Y Y' : BimoduleCat k S T} (g : Y ⟶ Y') :
    g ≫ b.unitHom Y' = b.unitHom Y ≫ whiskerLeft M (whiskerLeft (rightDualObj M) g) :=
  Hom.ext (LinearMap.ext fun y => by
    show b.unitHom Y' (g y) = (whiskerLeft M (whiskerLeft (rightDualObj M) g)).toLinearMap
      (b.unitHom Y y)
    rw [b.unitHom_apply, b.unitHom_apply, map_sum]
    rfl)

/-- Evaluation is natural. -/
theorem evalHom_naturality {A A' : BimoduleCat k R T} (g : A ⟶ A') :
    whiskerLeft (rightDualObj M) (whiskerLeft M g) ≫ evalHom M A' = evalHom M A ≫ g :=
  Hom.ext (Tensor.ext (LinearMap.ext fun (φ : rightDual M) => Tensor.ext
    (LinearMap.ext₂ fun m a => (Hom.map_lsmul g (φ.1 m) a).symm)))

/-- The triangle identity on `N ⊗_S (-)`. -/
theorem DualBasis.left_triangle (b : DualBasis M) (Y : BimoduleCat k S T) :
    whiskerLeft (rightDualObj M) (b.unitHom Y) ≫ evalHom M (tensorObj (rightDualObj M) Y) =
      𝟙 (tensorObj (rightDualObj M) Y) :=
  Hom.ext (Tensor.ext (LinearMap.ext₂ fun (φ : rightDual M) y => by
    show evalHom M _ (tmul (rightDualObj M).str (M.str.tensor _) φ (b.unitHom Y y)) =
      tmul (rightDualObj M).str Y.str φ y
    rw [b.unitHom_apply, map_sum, ← Hom.toLinearMap_apply, map_sum]
    conv_rhs => rw [← b.sum_lsmul_eq φ, map_sum, LinearMap.sum_apply]
    rfl))

/-- The triangle identity on `M ⊗_R (-)`. -/
theorem DualBasis.right_triangle (b : DualBasis M) (A : BimoduleCat k R T) :
    b.unitHom (tensorObj M A) ≫ whiskerLeft M (evalHom M A) = 𝟙 (tensorObj M A) :=
  Hom.ext (Tensor.ext (LinearMap.ext₂ fun m a => by
    show (whiskerLeft M (evalHom M A)).toLinearMap (b.unitHom _ (tmul M.str A.str m a)) =
      tmul M.str A.str m a
    rw [b.unitHom_apply, map_sum]
    conv_rhs => rw [← b.sum_eq m, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (tmul_rsmul ((b.f i).1 m) (b.x i) a).symm))

/-- The functor `N ⊗_S (-)` of the right dual `N` is left adjoint to `M ⊗_R (-)` when `M` has a
finite dual basis. -/
def DualBasis.adjunction (b : DualBasis M) : tensorLeft (rightDualObj M) ⊣ tensorLeft M :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun Y => b.unitHom Y, naturality := fun _ _ g => b.unitHom_naturality g }
      counit := { app := fun A => evalHom M A, naturality := fun _ _ g => evalHom_naturality g }
      left_triangle := NatTrans.ext (funext fun Y =>
        ((congrArg _ (Category.id_comp _)).trans (b.left_triangle Y)))
      right_triangle := NatTrans.ext (funext fun A =>
        ((congrArg _ (Category.id_comp _)).trans (b.right_triangle A))) }

variable (M)

/-- `M ⊗_R (-)` is a right adjoint if and only if the right `R`-module `M` has a finite dual
basis. -/
theorem isRightAdjoint_tensorLeft_iff :
    (tensorLeft M).IsRightAdjoint ↔ Nonempty (DualBasis M) :=
  ⟨nonempty_dualBasis_of_isRightAdjoint M, fun ⟨b⟩ => b.adjunction.isRightAdjoint⟩

/-- **Lemma 3.60.** `M ⊗_R (-)` is a right adjoint if and only if the right `R`-module `M` is
finitely generated and projective. -/
theorem isRightAdjoint_tensorLeft_iff_finite_projective :
    (tensorLeft M).IsRightAdjoint ↔
      @Module.Finite Rᵐᵒᵖ M.carrier _ _ (Module.compHom M.carrier M.str.rsmul.toRingHom) ∧
      @Module.Projective Rᵐᵒᵖ _ M.carrier _ (Module.compHom M.carrier M.str.rsmul.toRingHom) := by
  let _ : Module Rᵐᵒᵖ M.carrier := Module.compHom M.carrier M.str.rsmul.toRingHom
  rw [isRightAdjoint_tensorLeft_iff]
  constructor
  · rintro ⟨b⟩
    let p : (Fin b.n → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] M.carrier := Fintype.linearCombination Rᵐᵒᵖ b.x
    let f : M.carrier →ₗ[Rᵐᵒᵖ] (Fin b.n → Rᵐᵒᵖ) :=
      { toFun := fun m i => op ((b.f i).1 m)
        map_add' := fun m m' => funext fun i => by simp
        map_smul' := fun r m => funext fun i => by
          show op ((b.f i).1 (M.str.rsmul r m)) = r * op ((b.f i).1 m)
          rw [← op_unop r, (b.f i).2, op_mul] }
    have hpf : p.comp f = LinearMap.id := LinearMap.ext fun m => by
      show Fintype.linearCombination Rᵐᵒᵖ b.x _ = m
      rw [Fintype.linearCombination_apply]
      exact b.sum_eq m
    exact ⟨Module.Finite.of_surjective p fun m => ⟨f m, LinearMap.congr_fun hpf m⟩,
      Module.Projective.of_split f p hpf⟩
  · rintro ⟨_, _⟩
    obtain ⟨n, p, f, -, -, hpf⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective Rᵐᵒᵖ M.carrier
    refine ⟨⟨n, fun i => p (Pi.single i 1), fun i =>
      ⟨{ toFun := fun m => (f m i).unop
         map_add' := fun m m' => by simp
         map_smul' := fun c m => ?_ }, fun r m => ?_⟩, fun m => ?_⟩⟩
    · have e : c • m = (algebraMap k Rᵐᵒᵖ c) • m := by
        show _ = M.str.rsmul (algebraMap k Rᵐᵒᵖ c) m
        rw [AlgHom.commutes]; rfl
      simp [e, Algebra.smul_def, Algebra.commutes]
    · show (f (op r • m) i).unop = _
      simp
    · conv_rhs => rw [← LinearMap.id_apply (R := Rᵐᵒᵖ) m, ← hpf, LinearMap.comp_apply,
        pi_eq_sum_univ' (f m), map_sum]
      simp only [map_smul]
      rfl

end Morita.BimoduleCat

end
