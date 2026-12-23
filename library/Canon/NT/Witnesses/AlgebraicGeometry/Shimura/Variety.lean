import Canon.AlgebraicGeometry.Shimura.Variety
import Canon.AlgebraicGeometry.Shimura.Variety.Sanity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

noncomputable section

open CategoryTheory TensorProduct Module.Free LinearMap.GeneralLinearGroup HodgeStructure
open LinearMap (GeneralLinearGroup)
open ShimuraDatum ShimuraDatum.Sanity

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace NT.Witnesses.AlgebraicGeometry.Shimura.Variety

section Block

variable {R M₁ M₂ : Type} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂]

/-- The first diagonal block of `u : GL(M₁ × M₂)` with vanishing off-diagonal blocks. -/
def block₁ (u : GeneralLinearGroup R (M₁ × M₂))
    (hl : ∀ x, ((u : Module.End R (M₁ × M₂)) (x, 0)).2 = 0)
    (hr : ∀ x, ((u : Module.End R (M₁ × M₂)) (0, x)).1 = 0) : GeneralLinearGroup R M₁ where
  val := LinearMap.fst R M₁ M₂ ∘ₗ (u : Module.End R (M₁ × M₂)) ∘ₗ LinearMap.inl R M₁ M₂
  inv := LinearMap.fst R M₁ M₂ ∘ₗ (↑u⁻¹ : Module.End R (M₁ × M₂)) ∘ₗ LinearMap.inl R M₁ M₂
  val_inv := LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
      LinearMap.fst_apply, Module.End.one_apply]
    set y := (↑u⁻¹ : Module.End R (M₁ × M₂)) (x, 0)
    have hy : (u : Module.End R (M₁ × M₂)) y = (x, 0) := by
      simp only [y, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
    have hs : ((y.1, 0) : M₁ × M₂) = y - (0, y.2) := by ext <;> simp
    rw [hs, map_sub, Prod.fst_sub, hr, sub_zero, hy]
  inv_val := LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
      LinearMap.fst_apply, Module.End.one_apply]
    have hx : (((u : Module.End R (M₁ × M₂)) (x, 0)).1, (0 : M₂)) =
        (u : Module.End R (M₁ × M₂)) (x, 0) := by ext <;> simp [hl]
    rw [hx, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

/-- The second diagonal block of `u : GL(M₁ × M₂)` with vanishing off-diagonal blocks. -/
def block₂ (u : GeneralLinearGroup R (M₁ × M₂))
    (hl : ∀ x, ((u : Module.End R (M₁ × M₂)) (x, 0)).2 = 0)
    (hr : ∀ x, ((u : Module.End R (M₁ × M₂)) (0, x)).1 = 0) : GeneralLinearGroup R M₂ where
  val := LinearMap.snd R M₁ M₂ ∘ₗ (u : Module.End R (M₁ × M₂)) ∘ₗ LinearMap.inr R M₁ M₂
  inv := LinearMap.snd R M₁ M₂ ∘ₗ (↑u⁻¹ : Module.End R (M₁ × M₂)) ∘ₗ LinearMap.inr R M₁ M₂
  val_inv := LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply,
      LinearMap.snd_apply, Module.End.one_apply]
    set y := (↑u⁻¹ : Module.End R (M₁ × M₂)) (0, x)
    have hy : (u : Module.End R (M₁ × M₂)) y = (0, x) := by
      simp only [y, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
    have hs : ((0, y.2) : M₁ × M₂) = y - (y.1, 0) := by ext <;> simp
    rw [hs, map_sub, Prod.snd_sub, hl, sub_zero, hy]
  inv_val := LinearMap.ext fun x => by
    simp only [Module.End.mul_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inr_apply,
      LinearMap.snd_apply, Module.End.one_apply]
    have hx : ((0 : M₁), ((u : Module.End R (M₁ × M₂)) (0, x)).2) =
        (u : Module.End R (M₁ × M₂)) (0, x) := by ext <;> simp [hr]
    rw [hx, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]

/-- `u` with vanishing off-diagonal blocks is `block₁ u × block₂ u`. -/
theorem eq_prodCongr_blocks (u : GeneralLinearGroup R (M₁ × M₂))
    (hl : ∀ x, ((u : Module.End R (M₁ × M₂)) (x, 0)).2 = 0)
    (hr : ∀ x, ((u : Module.End R (M₁ × M₂)) (0, x)).1 = 0) :
    u = ofLinearEquiv ((toLinearEquiv (block₁ u hl hr)).prodCongr
      (toLinearEquiv (block₂ u hl hr))) := by
  refine Units.ext (LinearMap.ext fun x => ?_)
  have hs : x = (x.1, 0) + (0, x.2) := by ext <;> simp
  conv_lhs => rw [hs, map_add]
  ext
  · simp [block₁, hr]
  · simp [block₂, hl]

end Block

section Product

variable (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]

/-- `A ⊗ (V₁ × V₂) ≅ (A ⊗ V₁) × (A ⊗ V₂)`. -/
abbrev split (A : Type) [CommRing A] [Algebra ℚ A] :
    A ⊗[ℚ] (V₁ × V₂) ≃ₗ[A] (A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂) :=
  TensorProduct.prodRight ℚ A A V₁ V₂

variable {V₁ V₂} in
/-- `g ∈ GL(A ⊗ (V₁ × V₂))` preserves `A ⊗ V₁` and `A ⊗ V₂`. -/
def IsBlockDiag {A : Type} [CommRing A] [Algebra ℚ A]
    (g : GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂))) : Prop :=
  (∀ x : A ⊗[ℚ] V₁, ((congrLinearEquiv (split V₁ V₂ A) g :
      Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (x, 0)).2 = 0) ∧
    ∀ x : A ⊗[ℚ] V₂, ((congrLinearEquiv (split V₁ V₂ A) g :
      Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂))) (0, x)).1 = 0

omit [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] in
theorem isBlockDiag_iff {A : Type} [CommRing A] [Algebra ℚ A]
    (g : GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂))) :
    IsBlockDiag g ↔ g ∈ (prodGL (V₁ := V₁) (V₂ := V₂) A).range := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨(block₁ _ hl hr, block₂ _ hl hr), ?_⟩
    apply (congrLinearEquiv (split V₁ V₂ A)).injective
    refine Eq.trans ?_ (eq_prodCongr_blocks _ hl hr).symm
    refine Units.ext (LinearMap.ext fun x => ?_)
    simp [prodGL]
  · rintro ⟨⟨g₁, g₂⟩, rfl⟩
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> simp [prodGL]

end Product

section Equations

variable {W : Type} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

/-- `φ_A : A ⊗ W → A`, the `A`-linear extension of `φ : W → ℚ`. -/
def extend (A : Type) [CommRing A] [Algebra ℚ A] (φ : W →ₗ[ℚ] ℚ) : A ⊗[ℚ] W →ₗ[A] A :=
  (TensorProduct.AlgebraTensorModule.rid ℚ A A).toLinearMap ∘ₗ φ.baseChange A

omit [FiniteDimensional ℚ W] in
theorem extend_tmul (A : Type) [CommRing A] [Algebra ℚ A] (φ : W →ₗ[ℚ] ℚ) (a : A) (w : W) :
    extend A φ (a ⊗ₜ w) = algebraMap ℚ A (φ w) * a := by
  simp [extend, Algebra.smul_def]

/-- The polynomial `Σ_{m,k} φ(b_m) w_k X_{mk}` in the matrix entries (chosen basis `b` of `W`),
whose value at `g` is `φ_A(g(1 ⊗ w))`. -/
def poly (φ : W →ₗ[ℚ] ℚ) (w : W) : MvPolynomial (ChooseBasisIndex ℚ W × ChooseBasisIndex ℚ W) ℚ :=
  ∑ m, ∑ k, MvPolynomial.C (φ (chooseBasis ℚ W m) * (chooseBasis ℚ W).repr w k) *
    MvPolynomial.X (m, k)

theorem aeval_poly (A : Type) [CommRing A] [Algebra ℚ A] (φ : W →ₗ[ℚ] ℚ) (w : W)
    (g : GeneralLinearGroup A (A ⊗[ℚ] W)) :
    MvPolynomial.aeval (coord A g) (poly φ w) = extend A φ ((g : Module.End A _) (1 ⊗ₜ w)) := by
  let B := Algebra.TensorProduct.basis A (chooseBasis ℚ W)
  have h1 : (1 : A) ⊗ₜ[ℚ] w = ∑ k, algebraMap ℚ A ((chooseBasis ℚ W).repr w k) • B k := by
    calc (1 : A) ⊗ₜ[ℚ] w = 1 ⊗ₜ (∑ k, (chooseBasis ℚ W).repr w k • chooseBasis ℚ W k) := by
          rw [(chooseBasis ℚ W).sum_repr w]
      _ = _ := by
          simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul, B,
            Algebra.TensorProduct.basis_apply]
  have h2 : ∀ k, (g : Module.End A (A ⊗[ℚ] W)) (B k) = ∑ m, coord A g (m, k) • B m := fun k =>
    (B.sum_repr _).symm
  rw [h1, map_sum]
  have h3 : ∀ k, (g : Module.End A (A ⊗[ℚ] W))
      (algebraMap ℚ A ((chooseBasis ℚ W).repr w k) • B k) =
      algebraMap ℚ A ((chooseBasis ℚ W).repr w k) • ∑ m, coord A g (m, k) • B m := fun k => by
    rw [← h2]; exact LinearMap.map_smul _ _ _
  rw [Finset.sum_congr rfl fun k _ => h3 k]
  simp only [Finset.smul_sum, map_sum, poly, map_mul, MvPolynomial.aeval_C, map_smul,
    MvPolynomial.aeval_X, B, Algebra.TensorProduct.basis_apply, extend_tmul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  ring

omit [FiniteDimensional ℚ W] in
/-- `φ_A` of the coordinate functional `b_j^*` is the `j`-th coordinate in the basis `1 ⊗ b`. -/
theorem extend_coord (A : Type) [CommRing A] [Algebra ℚ A] {ι : Type} (b : Module.Basis ι ℚ W)
    (j : ι) (y : A ⊗[ℚ] W) :
    extend A (b.coord j) y = (Algebra.TensorProduct.basis A b).repr y j := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [extend_tmul, Algebra.TensorProduct.basis_repr_tmul, mul_comm]
  | add x y hx hy => simp [hx, hy]

end Equations

section ProductGroup

variable (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℚ V₁] [FiniteDimensional ℚ V₁]
  [AddCommGroup V₂] [Module ℚ V₂] [FiniteDimensional ℚ V₂]

omit [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] in
theorem extend_snd (A : Type) [CommRing A] [Algebra ℚ A] (ψ : V₂ →ₗ[ℚ] ℚ)
    (y : A ⊗[ℚ] (V₁ × V₂)) :
    extend A (ψ ∘ₗ LinearMap.snd ℚ V₁ V₂) y = extend A ψ (split V₁ V₂ A y).2 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [extend_tmul]
  | add x y hx hy => simp [hx, hy]

omit [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] in
theorem extend_fst (A : Type) [CommRing A] [Algebra ℚ A] (ψ : V₁ →ₗ[ℚ] ℚ)
    (y : A ⊗[ℚ] (V₁ × V₂)) :
    extend A (ψ ∘ₗ LinearMap.fst ℚ V₁ V₂) y = extend A ψ (split V₁ V₂ A y).1 := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a v => simp [extend_tmul]
  | add x y hx hy => simp [hx, hy]

/-- The equations of `GL(V₁) × GL(V₂) ⊆ GL(V₁ × V₂)`: `b_j^*(g(1 ⊗ (c_i, 0))) = 0` for the
chosen bases `c` of `V₁` and `b` of `V₂`, and symmetrically. -/
def prodEquations : Set (MvPolynomial
    (ChooseBasisIndex ℚ (V₁ × V₂) × ChooseBasisIndex ℚ (V₁ × V₂)) ℚ) :=
  Set.range (fun p : ChooseBasisIndex ℚ V₁ × ChooseBasisIndex ℚ V₂ =>
      poly ((chooseBasis ℚ V₂).coord p.2 ∘ₗ LinearMap.snd ℚ V₁ V₂) (chooseBasis ℚ V₁ p.1, 0)) ∪
    Set.range (fun p : ChooseBasisIndex ℚ V₁ × ChooseBasisIndex ℚ V₂ =>
      poly ((chooseBasis ℚ V₁).coord p.1 ∘ₗ LinearMap.fst ℚ V₁ V₂) (0, chooseBasis ℚ V₂ p.2))

theorem mem_zeroLocus_iff (A : Type) [CommRing A] [Algebra ℚ A]
    (g : GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂))) :
    g ∈ zeroLocus (V₁ × V₂) (prodEquations V₁ V₂) A ↔ IsBlockDiag g := by
  set C := (congrLinearEquiv (split V₁ V₂ A) g : Module.End A ((A ⊗[ℚ] V₁) × (A ⊗[ℚ] V₂)))
  have hC : ∀ x, C x = split V₁ V₂ A ((g : Module.End A _) ((split V₁ V₂ A).symm x)) :=
    fun _ => rfl
  have hl : ∀ v : V₁, (split V₁ V₂ A).symm ((1 : A) ⊗ₜ v, 0) = 1 ⊗ₜ (v, 0) := fun v =>
    (split V₁ V₂ A).symm_apply_eq.2 (by simp)
  have hr : ∀ v : V₂, (split V₁ V₂ A).symm (0, (1 : A) ⊗ₜ v) = 1 ⊗ₜ (0, v) := fun v =>
    (split V₁ V₂ A).symm_apply_eq.2 (by simp)
  let B₁ := Algebra.TensorProduct.basis A (chooseBasis ℚ V₁)
  let B₂ := Algebra.TensorProduct.basis A (chooseBasis ℚ V₂)
  have e₁ : ∀ i j, MvPolynomial.aeval (coord A g)
      (poly ((chooseBasis ℚ V₂).coord j ∘ₗ LinearMap.snd ℚ V₁ V₂) (chooseBasis ℚ V₁ i, 0)) =
      B₂.repr (C (B₁ i, 0)).2 j := fun i j => by
    rw [aeval_poly, extend_snd, extend_coord, hC, Algebra.TensorProduct.basis_apply, hl]
  have e₂ : ∀ i j, MvPolynomial.aeval (coord A g)
      (poly ((chooseBasis ℚ V₁).coord i ∘ₗ LinearMap.fst ℚ V₁ V₂) (0, chooseBasis ℚ V₂ j)) =
      B₁.repr (C (0, B₂ j)).1 i := fun i j => by
    rw [aeval_poly, extend_fst, extend_coord, hC, Algebra.TensorProduct.basis_apply, hr]
  have z₁ : (∀ x, (C (x, 0)).2 = 0) ↔ ∀ i j, B₂.repr (C (B₁ i, 0)).2 j = 0 := by
    refine ⟨fun h i j => by rw [h]; simp, fun h => ?_⟩
    have hL : LinearMap.snd A _ _ ∘ₗ C ∘ₗ LinearMap.inl A _ _ = 0 :=
      B₁.ext fun i => B₂.repr.injective (Finsupp.ext fun j => by simpa using h i j)
    exact fun x => LinearMap.congr_fun hL x
  have z₂ : (∀ x, (C (0, x)).1 = 0) ↔ ∀ i j, B₁.repr (C (0, B₂ j)).1 i = 0 := by
    refine ⟨fun h i j => by rw [h]; simp, fun h => ?_⟩
    have hL : LinearMap.fst A _ _ ∘ₗ C ∘ₗ LinearMap.inr A _ _ = 0 :=
      B₂.ext fun j => B₁.repr.injective (Finsupp.ext fun i => by simpa using h i j)
    exact fun x => LinearMap.congr_fun hL x
  simp only [zeroLocus, Set.mem_ofPred_eq, prodEquations, Set.mem_union, or_imp, forall_and,
    Set.forall_mem_range, Prod.forall, e₁, e₂, IsBlockDiag]
  rw [z₁, z₂]

theorem mem_zeroLocus_iff_mem_range (A : Type) [CommRing A] [Algebra ℚ A]
    (g : GeneralLinearGroup A (A ⊗[ℚ] (V₁ × V₂))) :
    g ∈ zeroLocus (V₁ × V₂) (prodEquations V₁ V₂) A ↔
      g ∈ (prodGL (V₁ := V₁) (V₂ := V₂) A).range :=
  (mem_zeroLocus_iff V₁ V₂ A g).trans (isBlockDiag_iff V₁ V₂ g)

/-- `GL(V₁) × GL(V₂) ⊆ GL(V₁ × V₂)`, the block-diagonal automorphisms. -/
def prodGroup : AlgebraicSubgroup ℚ (V₁ × V₂) where
  equations := prodEquations V₁ V₂
  one_mem A _ _ := (mem_zeroLocus_iff_mem_range V₁ V₂ A 1).2 (one_mem _)
  mul_mem A _ _ _ _ hg hg' := (mem_zeroLocus_iff_mem_range V₁ V₂ A _).2
    (mul_mem ((mem_zeroLocus_iff_mem_range V₁ V₂ A _).1 hg)
      ((mem_zeroLocus_iff_mem_range V₁ V₂ A _).1 hg'))
  inv_mem A _ _ _ hg := (mem_zeroLocus_iff_mem_range V₁ V₂ A _).2
    (inv_mem ((mem_zeroLocus_iff_mem_range V₁ V₂ A _).1 hg))

theorem prodGroup_points (A : Type) [CommRing A] [Algebra ℚ A] :
    (prodGroup V₁ V₂).points A =
      (((glGroup V₁).points A).prod ((glGroup V₂).points A)).map (prodGL A) := by
  ext g
  refine (mem_zeroLocus_iff_mem_range V₁ V₂ A g).trans
    ⟨fun ⟨p, hp⟩ => ?_, fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩
  exact ⟨p, ⟨mem_glGroup A _, mem_glGroup A _⟩, hp⟩

omit [FiniteDimensional ℚ V₁] [FiniteDimensional ℚ V₂] in
/-- For `h₁, h₂` pure of the same type `(k, k)`, `h_ℂ = h₁,ℂ × h₂,ℂ` for `h` pure of type `(k, k)`
on `V₁ × V₂`. -/
theorem pure_hodgeActionC_prod (k : ℤ) (z : ℂˣ × ℂˣ) :
    (pureOfType ℚ (V₁ × V₂) k).hodgeActionC z =
      prodGL ℂ ((pureOfType ℚ V₁ k).hodgeActionC z, (pureOfType ℚ V₂ k).hodgeActionC z) := by
  refine Units.ext (LinearMap.ext fun x => ?_)
  apply (split V₁ V₂ ℂ).injective
  ext <;> simp [prodGL, pure_apply]

/-- The product datum `(GL(V₁) × GL(V₂), (h₁, h₂))` of two data `(GL(V_i), h_i)` with `h_i` pure of
type `(k, k)`. -/
def productDatumPure (k : ℤ) :
    ProductDatum (glGroup V₁) (pureOfType ℚ V₁ k) (glGroup V₂) (pureOfType ℚ V₂ k) where
  group := prodGroup V₁ V₂
  points_eq A _ _ := prodGroup_points V₁ V₂ A
  hodge := pureOfType ℚ (V₁ × V₂) k
  hodgeActionC_eq := pure_hodgeActionC_prod V₁ V₂ k

end ProductGroup

/-- The product `(𝔾_m × 𝔾_m, (N, N))` of two copies of the datum `(𝔾_m, N)` (`N` the norm
character `z ↦ z z̄`, Hodge type `(-1, -1)`): `G = GL(ℚ) × GL(ℚ)` block-diagonal in `GL(ℚ²)`, and
`X = X₁ × X₂` a point. Deligne, *Travaux de Shimura*, 1.13. -/
def gmProduct :
    ProductDatum (glGroup ℚ) (pureOfType ℚ ℚ (-1)) (glGroup ℚ) (pureOfType ℚ ℚ (-1)) :=
  productDatumPure ℚ ℚ (-1)

section Object

variable (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- `K₁ = GL(Ẑ) ⊆ GL(V ⊗ 𝔸_f)`: the automorphisms whose matrix in the chosen basis has entries and
inverse entries in `Ẑ = ∏_p ℤ_p` (the stabiliser of the lattice `Ẑ ⊗ L`, `L` spanned by the
basis). -/
def levelOne : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)) :=
  (Matrix.GeneralLinearGroup.map
    (IsDedekindDomain.FiniteAdeleRing.structureRingHom ℤ ℚ)).range.comap
      (toMatrixGL (V := V) 𝔸f).toMonoidHom

/-- The object `(V, [id], h, K · id)` of type `(GL(V), h, K)` for `h` pure of type `(k, k)`: the
`GL(V)`-structure of the identity, the Hodge structure `h` itself, and the level class of the
identity. -/
def objectPure (k : ℤ) (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))) :
    ObjectOfType (glGroup V) (pureOfType ℚ V k) K where
  space := ModuleCat.of ℚ V
  gStructure := AlgebraicSubgroup.HStructure.ofIso (glGroup V) (LinearEquiv.refl ℚ V)
  hodge := pureOfType ℚ V k
  conj_mem t _ := by
    rw [shimuraDomain_pure]
    refine MonoidHom.ext fun z => Units.ext (LinearMap.ext fun x => ?_)
    simp [pure_apply]
  level := {κ' | ∃ g ∈ K, κ' = (LinearEquiv.refl 𝔸f (𝔸f ⊗[ℚ] V)).trans (toLinearEquiv g)}
  level_eq := ⟨LinearEquiv.refl _ _, fun _ _ => mem_glGroup 𝔸f _, rfl⟩

end Object

/-- The Tate object `(ℚ, [id], ℚ(1), K₁ · id)` of type `(𝔾_m, N, K₁)`, `K₁ = GL₁(Ẑ) = Ẑˣ`: the
Hodge structure `ℚ(1)` (type `(-1, -1)`) on `H_ℚ = ℚ` with its `𝔾_m`-structure and level class.
Deligne, *Travaux de Shimura*, 1.10. -/
def tateObject : ObjectOfType (glGroup ℚ) (pureOfType ℚ ℚ (-1)) (levelOne ℚ) :=
  objectPure ℚ (-1) (levelOne ℚ)

section ModularCurve

open Filter Set TopologicalSpace ComplexManifold ComplexConjugate UpperHalfPlane
open scoped Manifold Topology ContDiff

section Arithmetic

/-- `SL₂ ⊆ GL₂` cut out by `X₀₀ X₁₁ - X₀₁ X₁₀ - 1`. -/
def slTwoEquation : MvPolynomial (Fin 2 × Fin 2) ℚ :=
  MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) - MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) - 1

theorem mem_zeroLocus_slTwo_iff (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin 2) A) :
    g ∈ Matrix.GeneralLinearGroup.zeroLocus {slTwoEquation} A ↔
      (g : Matrix (Fin 2) (Fin 2) A).det = 1 := by
  simp [Matrix.GeneralLinearGroup.zeroLocus, slTwoEquation, Matrix.det_fin_two, sub_eq_zero]

/-- The algebraic group `SL₂` over `ℚ`, embedded in `GL₂`. -/
def slTwo : Matrix.GeneralLinearGroup.AlgebraicSubgroup 2 where
  equations := {slTwoEquation}
  one_mem A _ _ := (mem_zeroLocus_slTwo_iff A 1).2 (by simp)
  mul_mem A _ _ g h hg hh := by
    rw [mem_zeroLocus_slTwo_iff] at *
    rw [Units.val_mul, Matrix.det_mul, hg, hh, one_mul]
  inv_mem A _ _ g hg := by
    rw [mem_zeroLocus_slTwo_iff] at *
    have h := congrArg Matrix.det (Units.inv_mul g)
    rw [Matrix.det_mul, hg, mul_one, Matrix.det_one] at h
    exact h

theorem mem_slTwo_points (A : Type) [CommRing A] [Algebra ℚ A] (g : GL (Fin 2) A) :
    g ∈ slTwo.points A ↔ (g : Matrix (Fin 2) (Fin 2) A).det = 1 :=
  mem_zeroLocus_slTwo_iff A g

theorem glMap_injective {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) :
    Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) f) := fun _ _ h =>
  Units.ext (Matrix.map_injective hf (congrArg Units.val h))

/-- `Γ(3) ⊆ SL₂(ℚ)`. -/
abbrev gammaThree : Subgroup (GL (Fin 2) ℚ) := slTwo.principalCongruenceSubgroup 3

theorem isArithmetic_gammaThree :
    Matrix.GeneralLinearGroup.IsArithmeticSubgroup (slTwo.points ℚ) gammaThree := by
  have hΛI : Matrix.GeneralLinearGroup.principalCongruenceSubgroup 2 3 ≤
      Matrix.GeneralLinearGroup.integralSubgroup 2 := by
    rintro _ ⟨y, -, rfl⟩
    exact ⟨y, rfl⟩
  refine ⟨inf_le_left, ?_, ?_⟩
  · have he : gammaThree = Matrix.GeneralLinearGroup.principalCongruenceSubgroup 2 3 ⊓
        (slTwo.points ℚ ⊓ Matrix.GeneralLinearGroup.integralSubgroup 2) := by
      ext x
      simp only [gammaThree,
        Matrix.GeneralLinearGroup.AlgebraicSubgroup.principalCongruenceSubgroup,
        Subgroup.mem_inf]
      exact ⟨fun h => ⟨h.2, h.1, hΛI h.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
    rw [he, Subgroup.inf_relIndex_right]
    refine mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_right) ?_
    rw [Matrix.GeneralLinearGroup.principalCongruenceSubgroup,
      Matrix.GeneralLinearGroup.integralSubgroup, MonoidHom.range_eq_map,
      Subgroup.relIndex_map_map_of_injective _ _ (glMap_injective Int.cast_injective),
      Subgroup.relIndex_top_right, Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · exact Subgroup.relIndex_eq_one.2 (inf_le_inf_left _ hΛI) ▸ one_ne_zero

/-- The trace recursion `u₀ = 0`, `u₁ = 1`, `u_{n+2} = t u_{n+1} - u_n`. -/
def traceSeq (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => t * traceSeq t (n + 1) - traceSeq t n

theorem abs_traceSeq_succ {t : ℤ} (ht : 2 ≤ |t|) (n : ℕ) :
    |traceSeq t n| + 1 ≤ |traceSeq t (n + 1)| := by
  induction n with
  | zero => simp [traceSeq]
  | succ n ih =>
    have h1 : |t * traceSeq t (n + 1)| - |traceSeq t n| ≤ |traceSeq t (n + 2)| := by
      rw [traceSeq]; exact abs_sub_abs_le_abs_sub _ _
    rw [abs_mul] at h1
    nlinarith [abs_nonneg (traceSeq t (n + 1)), abs_nonneg (traceSeq t n)]

theorem traceSeq_ne_zero {t : ℤ} (ht : 2 ≤ |t|) {m : ℕ} (hm : 0 < m) : traceSeq t m ≠ 0 := by
  have key : ∀ n : ℕ, (n : ℤ) ≤ |traceSeq t n| := by
    intro n
    induction n with
    | zero => simp [traceSeq]
    | succ n ih => have := abs_traceSeq_succ ht n; push_cast; linarith
  have := key m
  intro h
  rw [h, abs_zero] at this
  omega

/-- Cayley–Hamilton in rank two, and the powers of `M` through the trace recursion. -/
theorem pow_succ_eq_traceSeq (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) (n : ℕ) :
    M ^ (n + 1) = traceSeq M.trace (n + 1) • M - traceSeq M.trace n • 1 := by
  have hsq : M * M = M.trace • M - 1 := by
    rw [Matrix.det_fin_two] at hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.trace_fin_two, smul_eq_mul] <;> simp <;> first | ring1 | linear_combination -hdet
  induction n with
  | zero => simp [traceSeq]
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, hsq, smul_mul_assoc, one_mul]
    simp only [traceSeq]
    module

/-- A unimodular integer matrix `≡ 1 mod 3` of finite order is `1` (`Γ(3)` is torsion-free). -/
theorem eq_one_of_pow_eq_one (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1)
    (h00 : (3 : ℤ) ∣ M 0 0 - 1) (h01 : (3 : ℤ) ∣ M 0 1) (h10 : (3 : ℤ) ∣ M 1 0)
    (h11 : (3 : ℤ) ∣ M 1 1 - 1) {m : ℕ} (hm : 0 < m) (hpow : M ^ m = 1) : M = 1 := by
  have ht : 2 ≤ |M.trace| := by
    rw [Matrix.trace_fin_two]
    obtain ⟨a, ha⟩ := h00; obtain ⟨b, hb⟩ := h01; obtain ⟨c, hc⟩ := h10; obtain ⟨d, hd⟩ := h11
    rw [Matrix.det_fin_two] at hdet
    by_contra hlt
    have hne : M 0 0 + M 1 1 ≠ -1 := by
      intro he
      have h9 : 9 * (a * d - b * c) = 3 := by
        rw [sub_eq_iff_eq_add] at ha hd
        rw [ha, hd, hb, hc] at hdet
        rw [ha, hd] at he
        linear_combination hdet - he
      omega
    rw [not_le, abs_lt] at hlt
    omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hu := traceSeq_ne_zero ht hm
  rw [pow_succ_eq_traceSeq M hdet] at hpow
  have e : ∀ i j, traceSeq M.trace (k + 1) * M i j - traceSeq M.trace k * (1 : Matrix _ _ ℤ) i j =
      (1 : Matrix _ _ ℤ) i j := fun i j => by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      congrFun (congrFun hpow i) j
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp at e00 e01 e10 e11
  rcases e01 with e01 | e01
  · exact absurd e01 hu
  rcases e10 with e10 | e10
  · exact absurd e10 hu
  have had : M 0 0 = M 1 1 := mul_left_cancel₀ hu (by linarith)
  rw [Matrix.det_fin_two, e01, e10, ← had, mul_zero, sub_zero] at hdet
  have ha : M 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with h | h
    · exact h
    · omega
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, e01, e10, ← had]

end Arithmetic

section Disc

/-- The open unit disc as an open subset of `ℂ`. -/
abbrev disc : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- A permutation of an open `U ⊆ ℂ` given, with its inverse, by holomorphic functions
on `U` lies in `Hol(U)`. -/
lemma perm_mem_hol (U : Opens ℂ) (p : Equiv.Perm U) (F G : ℂ → ℂ)
    (hF : ∀ z : U, (p z : ℂ) = F z) (hG : ∀ z : U, (p.symm z : ℂ) = G z)
    (hdF : ∀ z ∈ U, ContDiffAt ℂ ∞ F z) (hdG : ∀ z ∈ U, ContDiffAt ℂ ∞ G z) :
    p ∈ holomorphicAutomorphismGroup ℂ U := by
  have key (q : Equiv.Perm U) (H : ℂ → ℂ) (hH : ∀ z : U, (q z : ℂ) = H z)
      (hdH : ∀ z ∈ U, ContDiffAt ℂ ∞ H z) : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) q := by
    have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ q := by
      rw [← ContMDiff.subtypeVal_comp_iff]
      have e : (Subtype.val ∘ q) = fun z : U => H z := funext hH
      rw [e]
      intro z
      exact (contMDiffAt_subtype_iff (U := U) (f := H) (x := z)
        (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := ∞)).mpr
        (contMDiffAt_iff_contDiffAt.mpr (hdH z z.2))
    exact hc.mdifferentiable (by simp)
  exact ⟨key p F hF hdF, key p.symm G hG hdG⟩

/-- The Cayley transform `w ↦ (w - i)/(w + i)` on `ℂ`. -/
def cayley (w : ℂ) : ℂ := (w - Complex.I) / (w + Complex.I)

/-- Its inverse `w ↦ i(1 + w)/(1 - w)`. -/
def cayleyInv (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

lemma normSq_lt_one_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : Complex.normSq z < 1 := by
  rw [mem_ball_zero_iff] at hz
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

lemma add_I_ne_zero {w : ℂ} (hw : 0 < w.im) : w + Complex.I ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  simp at this
  linarith

lemma one_sub_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - w ≠ 0 := fun h ↦ by
  rw [sub_eq_zero] at h
  subst h
  simp at hw

lemma cayley_mem {w : ℂ} (hw : 0 < w.im) : cayley w ∈ Metric.ball (0 : ℂ) 1 := by
  have hd := add_I_ne_zero hw
  have hpos : 0 < Complex.normSq (w + Complex.I) := Complex.normSq_pos.mpr hd
  have key : Complex.normSq (cayley w) < 1 := by
    rw [cayley, map_div₀, div_lt_one hpos]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (cayley w), Complex.sq_norm (cayley w)]

lemma cayleyInv_im_pos {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 0 < (cayleyInv w).im := by
  have hd := one_sub_ne_zero hw
  have hn := normSq_lt_one_of_mem hw
  have hpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hd
  rw [cayleyInv, Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply] at hn
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at hpos ⊢
  rw [← sub_div]
  apply div_pos _ hpos
  nlinarith

lemma cayleyInv_cayley {w : ℂ} (hw : 0 < w.im) : cayleyInv (cayley w) = w := by
  have hd := add_I_ne_zero hw
  have h2 : 1 - cayley w = 2 * Complex.I / (w + Complex.I) := by
    rw [cayley, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  have h3 : 1 + cayley w = 2 * w / (w + Complex.I) := by
    rw [cayley, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  rw [cayleyInv, h2, h3]
  field_simp

lemma cayley_cayleyInv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : cayley (cayleyInv w) = w := by
  have hd := one_sub_ne_zero hw
  have h1 : cayleyInv w - Complex.I = 2 * Complex.I * w / (1 - w) := by
    rw [cayleyInv, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  have h2 : cayleyInv w + Complex.I = 2 * Complex.I / (1 - w) := by
    rw [cayleyInv, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  rw [cayley, h1, h2]
  field_simp

/-- The Cayley transform as a bijection `ℍ ≃ D`. -/
def cayleyEquiv : ℍ ≃ disc where
  toFun z := ⟨cayley z, cayley_mem z.im_pos⟩
  invFun w := UpperHalfPlane.mk (cayleyInv w) (cayleyInv_im_pos w.2)
  left_inv z := UpperHalfPlane.coe_injective (cayleyInv_cayley z.im_pos)
  right_inv w := Subtype.ext (cayley_cayleyInv w.2)

/-- `GL₂(ℝ)` acting on `D` through the Cayley transform: `g ↦ c ∘ (g ·) ∘ c⁻¹`. -/
def discAction : GL (Fin 2) ℝ →* Equiv.Perm disc :=
  (Equiv.permCongrHom cayleyEquiv).toMonoidHom.comp (MulAction.toPermHom (GL (Fin 2) ℝ) ℍ)

/-- The Möbius map of `g`, read on `D`. -/
def discMap (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ := cayley (num g (cayleyInv z) / denom g (cayleyInv z))

lemma discAction_apply {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) (z : disc) :
    (discAction g z : ℂ) = discMap g z := by
  show cayley ↑(g • UpperHalfPlane.mk (cayleyInv z) (cayleyInv_im_pos z.2)) = _
  rw [coe_smul_of_det_pos hg]
  rfl

lemma contDiffAt_discMap {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {z : ℂ} (hz : z ∈ disc) :
    ContDiffAt ℂ ∞ (discMap g) z := by
  have hw : 0 < (cayleyInv z).im := cayleyInv_im_pos hz
  have h1 : ContDiffAt ℂ ∞ cayleyInv z :=
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (one_sub_ne_zero hz)
  have h2 : ContDiffAt ℂ ∞ (fun u => num g u / denom g u) (cayleyInv z) :=
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const).div
      ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
      (denom_ne_zero_of_im g hw.ne')
  have him : 0 < (num g (cayleyInv z) / denom g (cayleyInv z)).im := by
    have := (g • UpperHalfPlane.mk (cayleyInv z) hw).im_pos
    rwa [UpperHalfPlane.im, coe_smul_of_det_pos hg] at this
  have h3 : ContDiffAt ℂ ∞ cayley (num g (cayleyInv z) / denom g (cayleyInv z)) :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
      (add_I_ne_zero him)
  exact h3.comp z (h2.comp z h1)

lemma discAction_mem_hol {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) :
    discAction g ∈ holomorphicAutomorphismGroup ℂ disc := by
  have hg' : 0 < (g⁻¹).det.val := by
    rw [map_inv, Units.val_inv_eq_inv_val]; exact inv_pos.2 hg
  refine perm_mem_hol disc _ (discMap g) (discMap g⁻¹) (discAction_apply hg) (fun z => ?_)
    (fun z hz => contDiffAt_discMap hg hz) (fun z hz => contDiffAt_discMap hg' hz)
  rw [← discAction_apply hg', map_inv]
  rfl

lemma eq_one_or_neg_one_of_discAction {g : GL (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (h : discAction g = 1) : g = 1 ∨ g = -1 := by
  have hpos : 0 < g.det.val := by rw [Matrix.GeneralLinearGroup.val_det_apply, hg]; exact one_pos
  have fix : ∀ w : ℍ, num g w = w * denom g w := fun w => by
    have h1 := congrArg (fun p => p (cayleyEquiv w)) h
    have h2 : g • w = w := cayleyEquiv.injective (by
      simpa [discAction, Equiv.permCongr_apply] using h1)
    have h3 := congrArg ((↑) : ℍ → ℂ) h2
    rw [coe_smul_of_det_pos hpos, div_eq_iff (denom_ne_zero_of_im g w.im_ne_zero)] at h3
    exact h3
  have hI := fix UpperHalfPlane.I
  have h2I := fix (UpperHalfPlane.mk (2 * Complex.I) (by simp))
  simp only [num, denom, UpperHalfPlane.coe_I, Complex.ext_iff,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at hI h2I
  norm_num at hI h2I
  rw [Matrix.det_fin_two] at hg
  have hc : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by linarith [hI.1, h2I.1]
  have hb : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by linarith [hI.1, h2I.1]
  have had : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
    linarith [hI.2]
  rw [hb, hc, had, mul_zero, sub_zero] at hg
  rcases mul_self_eq_one_iff.mp hg with ha | ha
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, had]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, had]

/-- The involution of an open `U ⊆ ℂ` given by `g` with `g ∘ g = id` on `U`. -/
def involPerm (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U) (hg : ∀ z ∈ U, g (g z) = z) :
    Equiv.Perm U where
  toFun z := ⟨g z, hU z z.2⟩
  invFun z := ⟨g z, hU z z.2⟩
  left_inv z := Subtype.ext (hg z z.2)
  right_inv z := Subtype.ext (hg z z.2)

lemma involPerm_mem (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U)
    (hg : ∀ z ∈ U, g (g z) = z) (hd : ∀ z ∈ U, ContDiffAt ℂ ∞ g z) :
    involPerm U g hU hg ∈ holomorphicAutomorphismGroup ℂ U := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (involPerm U g hU hg) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro z
    have := (contMDiffAt_subtype_iff (U := U) (f := g) (x := z)
      (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := ∞)).mpr
      (contMDiffAt_iff_contDiffAt.mpr (hd z z.2))
    exact this
  have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (involPerm U g hU hg) := hc.mdifferentiable (by simp)
  exact ⟨h, h⟩

/-- `z ↦ -z` is a holomorphic symmetry at `0` of a `(-1)`-stable open `U ∋ 0`. -/
lemma neg_isHolomorphicSymmetryAt (U : Opens ℂ) (hU : ∀ z ∈ U, -z ∈ U) (h0 : (0 : ℂ) ∈ U) :
    IsHolomorphicSymmetryAt ℂ (⟨0, h0⟩ : U)
      (involPerm U (fun z ↦ -z) hU fun z _ ↦ neg_neg z) := by
  refine ⟨involPerm_mem _ _ _ _ fun z _ ↦ contDiff_neg.contDiffAt,
    Equiv.ext fun z ↦ Subtype.ext ?_, Subtype.ext neg_zero,
    Eventually.of_forall fun z hz ↦ Subtype.ext ?_⟩
  · show -(-(z : ℂ)) = z
    exact neg_neg _
  · have := congrArg Subtype.val hz
    change -(z : ℂ) = z at this
    change (z : ℂ) = 0
    linear_combination -this / 2

/-- The Möbius involution `z ↦ (a - z) / (1 - ā z)` of the unit disc, swapping `a, 0`. -/
noncomputable def mobius (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

lemma normSq_one_sub_conj_mul (a z : ℂ) : Complex.normSq (1 - conj a * z) =
    Complex.normSq (a - z) + (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma mobius_den_ne_zero {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have := normSq_one_sub_conj_mul a z
  rw [h, map_zero] at this
  nlinarith [Complex.normSq_nonneg (a - z), normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]

lemma mobius_mem {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mobius a z ∈ Metric.ball (0 : ℂ) 1 := by
  have hpos : 0 < Complex.normSq (1 - conj a * z) :=
    Complex.normSq_pos.mpr (mobius_den_ne_zero ha hz)
  have key : Complex.normSq (mobius a z) < 1 := by
    rw [mobius, map_div₀, div_lt_one hpos, normSq_one_sub_conj_mul]
    nlinarith [normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (mobius a z), Complex.sq_norm (mobius a z)]

lemma mobius_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : mobius a (mobius a z) = z := by
  have hd := mobius_den_ne_zero ha hz
  have h1 := mobius_den_ne_zero ha ha
  have e1 : 1 - conj a * mobius a z = (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  have e2 : a - mobius a z = z * (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  show (a - mobius a z) / (1 - conj a * mobius a z) = z
  rw [e1, e2, div_eq_iff (div_ne_zero h1 hd), mul_div_assoc]

lemma contDiffAt_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ContDiffAt ℂ ∞ (mobius a) z := by
  show ContDiffAt ℂ ∞ (fun w ↦ (a - w) / (1 - conj a * w)) z
  exact (contDiffAt_const.sub contDiffAt_id).div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (mobius_den_ne_zero ha hz)

/-- The open unit disc is a bounded symmetric domain (`Hol` is transitive through the
Möbius involutions, and `z ↦ -z` is a symmetry at `0`). -/
theorem isBoundedSymmetricDomain_ball : IsBoundedSymmetricDomain (Metric.ball (0 : ℂ) 1) := by
  let U : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m (a : U) : Equiv.Perm U := involPerm U (mobius a) (fun z hz ↦ mobius_mem a.2 hz)
    (fun z hz ↦ mobius_mobius a.2 hz)
  have hm (a : U) : m a ∈ holomorphicAutomorphismGroup ℂ U :=
    involPerm_mem _ _ _ _ fun z hz ↦ contDiffAt_mobius a.2 hz
  refine ⟨⟨Metric.isOpen_ball, Metric.isConnected_ball one_pos, fun x y ↦ ⟨m y * m x,
    mul_mem (hm y) (hm x), Subtype.ext ?_⟩, ⟨⟨0, Metric.mem_ball_self one_pos⟩, _,
    neg_isHolomorphicSymmetryAt U (fun z hz ↦ ?_) (Metric.mem_ball_self one_pos)⟩⟩,
    Metric.isBounded_ball⟩
  · show mobius y (mobius x x) = y
    simp [mobius]
  · show -z ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hz

end Disc

section Assembly

/-- `SL₂(ℝ)°`, the identity component of `SL₂(ℝ)`. -/
abbrev slTwoRealPlus : Subgroup (slTwo.points ℝ) :=
  Subgroup.connectedComponentOfOne (slTwo.points ℝ)

/-- `φ : SL₂(ℝ)° → Hol(D)`, Möbius transformations read through the Cayley transform. -/
def slTwoAction : slTwoRealPlus →* Equiv.Perm disc :=
  discAction.comp ((slTwo.points ℝ).subtype.comp slTwoRealPlus.subtype)

/-- The elements of `SL₂(ℝ)°` coming from `Γ(3)`. -/
def gammaThreeReal : Subgroup slTwoRealPlus :=
  (gammaThree.map (Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ))).comap
    ((slTwo.points ℝ).subtype.comp slTwoRealPlus.subtype)

/-- `Γ(3)`, acting on the disc `D` (the image of `Γ(3)` in `Hol(D)`). -/
def gammaThreeDisc : Subgroup (Equiv.Perm disc) := gammaThreeReal.map slTwoAction

lemma slTwoAction_apply (g : slTwoRealPlus) :
    slTwoAction g = discAction ((g : slTwo.points ℝ) : GL (Fin 2) ℝ) := rfl

lemma det_eq_one (g : slTwoRealPlus) :
    (((g : slTwo.points ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = 1 :=
  (mem_slTwo_points ℝ _).1 (g : slTwo.points ℝ).2

lemma slTwoAction_mem_hol (g : slTwoRealPlus) :
    slTwoAction g ∈ holomorphicAutomorphismGroup ℂ disc :=
  discAction_mem_hol (by
    rw [Matrix.GeneralLinearGroup.val_det_apply]
    change 0 < (((g : slTwo.points ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det
    rw [det_eq_one]; exact one_pos)

lemma isCompact_ker : IsCompact (slTwoAction.ker : Set slTwoRealPlus) := by
  let ι : slTwoRealPlus → GL (Fin 2) ℝ := fun g => ((g : slTwo.points ℝ) : GL (Fin 2) ℝ)
  have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.ext h)
  have hfin : (ι ⁻¹' {1, -1}).Finite := Set.Finite.preimage hι.injOn (by simp)
  refine (hfin.subset fun g hg => ?_).isCompact
  rw [SetLike.mem_coe, MonoidHom.mem_ker, slTwoAction_apply] at hg
  rcases eq_one_or_neg_one_of_discAction (det_eq_one g) hg with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma gammaThreeDisc_torsionFree (γ : Equiv.Perm disc) (hγ : γ ∈ gammaThreeDisc)
    (hfin : IsOfFinOrder γ) : γ = 1 := by
  obtain ⟨g, ⟨q, hq, hqg⟩, rfl⟩ := hγ
  obtain ⟨hqS, y, hy, rfl⟩ := hq
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  rw [← map_pow, slTwoAction_apply] at hpow
  change _ = ((g : slTwo.points ℝ) : GL (Fin 2) ℝ) at hqg
  have hval : ∀ n : ℕ, (((g ^ n : slTwoRealPlus) : slTwo.points ℝ) : GL (Fin 2) ℝ) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (y ^ n) := fun n => by
    have : (((g ^ n : slTwoRealPlus) : slTwo.points ℝ) : GL (Fin 2) ℝ) =
        (((g : slTwoRealPlus) : slTwo.points ℝ) : GL (Fin 2) ℝ) ^ n := by simp
    rw [this, ← hqg, ← map_pow, ← map_pow]
    ext i j
    simp
  have hinj := glMap_injective (f := Int.castRingHom ℝ) Int.cast_injective
  have hyred : ∀ n : ℕ, Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) (y ^ n) = 1 :=
    fun n => by rw [map_pow, MonoidHom.mem_ker.1 hy, one_pow]
  have hym : y ^ m = 1 := by
    rcases eq_one_or_neg_one_of_discAction (det_eq_one (g ^ m)) hpow with h | h
    · apply hinj
      rw [map_one, ← hval m, h]
    · have h' : y ^ m = -1 := by
        apply hinj
        rw [← hval m, h]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      have h3 := congrArg (fun u : GL (Fin 2) (ZMod 3) => (u : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 0)
        (hyred m)
      rw [h'] at h3
      have h4 : (-1 : ZMod 3) = 1 := by simpa using h3
      exact absurd h4 (by decide)
  have hdet : (y : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    have := (mem_slTwo_points ℚ _).1 hqS
    have h2 : ((y : Matrix (Fin 2) (Fin 2) ℤ).det : ℚ) = 1 := by
      rw [← this]
      exact (RingHom.map_det (Int.castRingHom ℚ) _)
    exact_mod_cast h2
  have hc : ∀ i j, ((y : Matrix (Fin 2) (Fin 2) ℤ) i j : ZMod 3) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j := fun i j => by
    have := congrArg (fun u : GL (Fin 2) (ZMod 3) => (u : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j)
      (hyred 1)
    simpa using this
  have h00 : ((y : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ZMod 3) = 1 := by simpa using hc 0 0
  have h01 : ((y : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ZMod 3) = 0 := by simpa using hc 0 1
  have h10 : ((y : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod 3) = 0 := by simpa using hc 1 0
  have h11 : ((y : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ZMod 3) = 1 := by simpa using hc 1 1
  have dvd (a : ℤ) (ha : (a : ZMod 3) = 0) : (3 : ℤ) ∣ a := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha
  have hy1 : y = 1 := by
    apply Units.ext
    refine eq_one_of_pow_eq_one _ hdet (dvd _ (by push_cast; rw [h00, sub_self])) (dvd _ h01)
      (dvd _ h10) (dvd _ (by push_cast; rw [h11, sub_self])) hm ?_
    rw [← Units.val_pow_eq_pow_val, hym, Units.val_one]
  have hg1 : g = 1 := by
    have := hval 1
    rw [pow_one, hy1, one_pow, map_one] at this
    exact Subtype.ext (Subtype.ext this)
  rw [hg1, map_one]

section Classification

/-- The centre `0` of `D`. -/
abbrev discZero : disc := ⟨0, Metric.mem_ball_self one_pos⟩

open scoped Classical in
/-- A retraction `ℂ → D`, the identity on `D`. -/
def discIncl (z : ℂ) : disc := if hz : z ∈ disc then ⟨z, hz⟩ else discZero

lemma discIncl_val (z : disc) : discIncl z = z := by
  rw [discIncl, dif_pos z.2]

lemma discIncl_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : (discIncl z : ℂ) = z := by
  rw [discIncl, dif_pos (show z ∈ disc from hz)]

lemma contMDiffAt_discIncl {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ discIncl z := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  refine contMDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact discIncl_of_mem hw

/-- A holomorphic self-map of `D`, read on `ℂ` through `discIncl`, is holomorphic on `D`. -/
lemma differentiableOn_of_mdifferentiable (f : disc → disc)
    (hf : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f) :
    DifferentiableOn ℂ (fun z => (f (discIncl z) : ℂ)) (Metric.ball 0 1) := fun z hz => by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (Subtype.val ∘ f ∘ discIncl) z :=
    ((contMDiff_subtype_val (n := ∞) (U := disc) _).mdifferentiableAt (by simp)).comp z
      ((hf _).comp z ((contMDiffAt_discIncl hz).mdifferentiableAt (by simp)))
  exact (mdifferentiableAt_iff_differentiableAt.1 h1).differentiableWithinAt

lemma mapsTo_discIncl (f : disc → disc) :
    MapsTo (fun z => (f (discIncl z) : ℂ)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
  fun z _ => Metric.ball_subset_closedBall (f (discIncl z)).2

/-- **Schwarz lemma**: an element of `Hol(D)` fixing `0` is a rotation `z ↦ c z`, `|c| = 1`. -/
theorem exists_rotation (f : Equiv.Perm disc) (hf : f ∈ holomorphicAutomorphismGroup ℂ disc)
    (h0 : f discZero = discZero) : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z : disc, (f z : ℂ) = c * z := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℂ → ℂ, F = fun z => (f (discIncl z) : ℂ) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℂ → ℂ, G = fun z => (f.symm (discIncl z) : ℂ) := ⟨_, rfl⟩
  have hz0 : discIncl 0 = discZero := discIncl_val discZero
  have hF0 : F 0 = 0 := by rw [hFdef]; simp only [hz0, h0]
  have hG0 : G 0 = 0 := by rw [hGdef]; simp only [hz0, f.symm_apply_eq.2 h0.symm]
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hFdef ▸ differentiableOn_of_mdifferentiable f hf.1
  have hGd : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    hGdef ▸ differentiableOn_of_mdifferentiable f.symm hf.2
  have hFm : MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) := hFdef ▸ mapsTo_discIncl f
  have hGm : MapsTo G (Metric.ball 0 1) (Metric.closedBall 0 1) := hGdef ▸ mapsTo_discIncl f.symm
  have hF : ∀ z : disc, F z = f z := fun z => by subst hFdef; simp only [discIncl_val]
  have hG : ∀ z : disc, G z = f.symm z := fun z => by subst hGdef; simp only [discIncl_val]
  have hnorm : ∀ z : disc, ‖(f z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => by
    refine le_antisymm ?_ ?_
    · have := Complex.norm_le_norm_of_mapsTo_ball hFd hFm hF0 (mem_ball_zero_iff.1 z.2)
      rwa [hF] at this
    · have := Complex.norm_le_norm_of_mapsTo_ball hGd hGm hG0 (mem_ball_zero_iff.1 (f z).2)
      rwa [hG, Equiv.symm_apply_apply] at this
  have hz₀ : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have hslope : ‖dslope F 0 (1 / 2)‖ = 1 / 1 := by
    rw [dslope_of_ne F (show (1 / 2 : ℂ) ≠ 0 by norm_num), slope_def_field, hF0, sub_zero,
      sub_zero, norm_div, show F (1 / 2) = f ⟨1 / 2, hz₀⟩ from hF ⟨1 / 2, hz₀⟩, hnorm]
    change ‖(1 / 2 : ℂ)‖ / ‖(1 / 2 : ℂ)‖ = 1 / 1
    rw [div_one]
    exact div_self (norm_ne_zero_iff.2 (show (1 / 2 : ℂ) ≠ 0 by norm_num))
  have heq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hFd
    (by rw [hF0]; exact hFm) hz₀ hslope
  refine ⟨dslope F 0 (1 / 2), by rw [hslope, div_one], fun z => ?_⟩
  have := heq z.2
  simp only [hF0, sub_zero, zero_add, smul_eq_mul] at this
  rw [← hF, this, mul_comm]

/-- The matrix `!![a, b; c, d]` of determinant `1`, in `GL₂(ℝ)`. -/
def glTwo (a b c d : ℝ) (h : a * d - b * c = 1) : GL (Fin 2) ℝ where
  val := !![a, b; c, d]
  inv := !![d, -b; -c, a]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

lemma glTwo_mem {a b c d : ℝ} (h : a * d - b * c = 1) : glTwo a b c d h ∈ slTwo.points ℝ := by
  rw [mem_slTwo_points]
  simpa [glTwo, Matrix.det_fin_two_of] using h

/-- The end of a continuous path of `SL₂(ℝ)` starting at `1` lies in `SL₂(ℝ)°`. -/
lemma glTwo_mem_plus (a b c d : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (h : ∀ t, a t * d t - b t * c t = 1)
    (h0 : a 0 = 1 ∧ b 0 = 0 ∧ c 0 = 0 ∧ d 0 = 1) :
    (⟨glTwo (a 1) (b 1) (c 1) (d 1) (h 1), glTwo_mem (h 1)⟩ : slTwo.points ℝ) ∈
      slTwoRealPlus := by
  let γ : ℝ → slTwo.points ℝ := fun t => ⟨glTwo (a t) (b t) (c t) (d t) (h t), glTwo_mem (h t)⟩
  have hγ : Continuous γ := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · change Continuous fun t => (!![a t, b t; c t, d t] : Matrix (Fin 2) (Fin 2) ℝ)
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simpa
    · change Continuous fun t => (!![d t, -b t; -c t, a t] : Matrix (Fin 2) (Fin 2) ℝ)
      refine continuous_pi fun i => continuous_pi fun j => ?_
      fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have h1 : γ 0 = 1 := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h0
    refine Subtype.ext (Units.ext ?_)
    ext i j; fin_cases i <;> fin_cases j <;> simp [γ, glTwo, h₁, h₂, h₃, h₄]
  exact (isPreconnected_range hγ).subset_connectedComponent ⟨0, h1⟩ ⟨1, rfl⟩

/-- `!![e^σ, u; 0, e^{-σ}] ∈ SL₂(ℝ)°`. -/
def upperPlus (σ u : ℝ) : slTwoRealPlus :=
  ⟨_, glTwo_mem_plus (fun t => Real.exp (t * σ)) (fun t => t * u) (fun _ => 0)
    (fun t => Real.exp (-(t * σ))) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun t => by simp [← Real.exp_add]) (by simp)⟩

/-- The rotation `!![cos φ, -sin φ; sin φ, cos φ] ∈ SL₂(ℝ)°`. -/
def rotPlus (φ : ℝ) : slTwoRealPlus :=
  ⟨_, glTwo_mem_plus (fun t => Real.cos (t * φ)) (fun t => -Real.sin (t * φ))
    (fun t => Real.sin (t * φ)) (fun t => Real.cos (t * φ)) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (fun t => by nlinarith [Real.sin_sq_add_cos_sq (t * φ)])
    (by simp)⟩

lemma det_pos (g : slTwoRealPlus) : 0 < (((g : slTwo.points ℝ) : GL (Fin 2) ℝ)).det.val := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_eq_one]; exact one_pos

lemma slTwoAction_val (g : slTwoRealPlus) (z : disc) :
    (slTwoAction g z : ℂ) = discMap ((g : slTwo.points ℝ) : GL (Fin 2) ℝ) z :=
  discAction_apply (det_pos g) z

lemma im_div_pos {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val) {w : ℂ} (hw : 0 < w.im) :
    0 < (num g w / denom g w).im := by
  have := (g • UpperHalfPlane.mk w hw).im_pos
  rwa [UpperHalfPlane.im, coe_smul_of_det_pos hg] at this

lemma cayleyInv_zero : cayleyInv 0 = Complex.I := by simp [cayleyInv]

/-- `SL₂(ℝ)°` moves `0 ∈ D` to any point `c(w)`, `w ∈ ℍ`. -/
lemma exists_upper (w : ℂ) (hw : 0 < w.im) :
    ∃ g : slTwoRealPlus, (slTwoAction g discZero : ℂ) = cayley w := by
  set σ := Real.log w.im / 2
  have hσ : Real.exp σ * Real.exp σ = w.im := by
    rw [← Real.exp_add, show σ + σ = Real.log w.im by ring, Real.exp_log hw]
  refine ⟨upperPlus σ (w.re * Real.exp (-σ)), ?_⟩
  rw [slTwoAction_val, discMap]
  congr 1
  have hne : ((Real.exp (-σ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  simp only [upperPlus, glTwo, num, denom, cayleyInv_zero]
  simp only [one_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ofReal_zero, zero_mul, zero_add]
  rw [div_eq_iff hne]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;>
    rw [Real.exp_neg] <;> field_simp <;> nlinarith [hσ]

/-- `c ∘ (w ↦ (cw - s)/(sw + c)) ∘ c⁻¹` is multiplication by `(c - is)²` when
`c² + s² = 1`. -/
lemma cayley_rot (c s w : ℂ) (hcs : c ^ 2 + s ^ 2 = 1) (hd : s * w + c ≠ 0) :
    cayley ((c * w - s) / (s * w + c)) = (c - s * Complex.I) ^ 2 * cayley w := by
  have e1 : (c * w - s) / (s * w + c) - Complex.I =
      (c - s * Complex.I) * (w - Complex.I) / (s * w + c) := by
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    linear_combination (-s) * Complex.I_sq
  have e2 : (c * w - s) / (s * w + c) + Complex.I =
      (c + s * Complex.I) * (w + Complex.I) / (s * w + c) := by
    rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
    linear_combination (-s) * Complex.I_sq
  have hcs' : (c + s * Complex.I) * (c - s * Complex.I) = 1 := by
    linear_combination hcs - s ^ 2 * Complex.I_sq
  have hc : c + s * Complex.I ≠ 0 := left_ne_zero_of_mul_eq_one hcs'
  unfold cayley
  rw [e1, e2, div_div_div_cancel_right₀ hd, mul_div_mul_comm]
  congr 1
  rw [div_eq_iff hc]
  linear_combination -(c - s * Complex.I) * hcs'

/-- The rotation `rotPlus φ` acts on `D` by `z ↦ (cos φ - i sin φ)² z`. -/
lemma rotPlus_apply (φ : ℝ) (z : disc) :
    (slTwoAction (rotPlus φ) z : ℂ) = ((Real.cos φ : ℂ) - Real.sin φ * Complex.I) ^ 2 * z := by
  rw [slTwoAction_val, discMap]
  set g := (((rotPlus φ : slTwoRealPlus) : slTwo.points ℝ) : GL (Fin 2) ℝ)
  have hw : 0 < (cayleyInv z).im := cayleyInv_im_pos z.2
  have hd : denom g (cayleyInv z) ≠ 0 := denom_ne_zero_of_im g hw.ne'
  have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  have hnum : num g (cayleyInv z) = Real.cos φ * cayleyInv z - Real.sin φ := by
    simp [g, rotPlus, glTwo, num]; ring
  have hden : denom g (cayleyInv z) = Real.sin φ * cayleyInv z + Real.cos φ := by
    simp [g, rotPlus, glTwo, denom]
  rw [hnum, hden, cayley_rot _ _ _ hcs (hden ▸ hd), cayley_cayleyInv z.2]

/-- Every rotation `z ↦ c z`, `|c| = 1`, of `D` is the action of some `rotPlus φ`. -/
lemma exists_rotPlus (c : ℂ) (hc : ‖c‖ = 1) :
    ∃ φ : ℝ, ((Real.cos φ : ℂ) - Real.sin φ * Complex.I) ^ 2 = c := by
  refine ⟨-(Complex.arg c / 2), ?_⟩
  have e : ((Real.cos (-(Complex.arg c / 2)) : ℂ) - Real.sin (-(Complex.arg c / 2)) * Complex.I) =
      Complex.exp ((Complex.arg c / 2 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  rw [e, ← Complex.exp_nat_mul]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I c, hc, Complex.ofReal_one, one_mul]
  congr 1
  push_cast; ring

/-- **`Hol(D) = φ(SL₂(ℝ)°)`**: every holomorphic automorphism of the disc is a Möbius
transformation. `SL₂(ℝ)°` is transitive on `D`, and the stabiliser of `0` in `Hol(D)` consists of
rotations (Schwarz lemma), which are images of `SO(2)`. -/
theorem hol_le_range : holomorphicAutomorphismGroup ℂ disc ≤ slTwoAction.range := by
  intro f hf
  obtain ⟨g₁, hg₁⟩ := exists_upper (cayleyInv (f discZero)) (cayleyInv_im_pos (f discZero).2)
  rw [cayley_cayleyInv (f discZero).2] at hg₁
  set f' := (slTwoAction g₁)⁻¹ * f with hf'def
  have hf' : f' ∈ holomorphicAutomorphismGroup ℂ disc :=
    mul_mem (inv_mem (slTwoAction_mem_hol g₁)) hf
  have h0 : f' discZero = discZero := by
    rw [hf'def, Equiv.Perm.mul_apply, ← Subtype.ext hg₁, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  obtain ⟨c, hc, hrot⟩ := exists_rotation f' hf' h0
  obtain ⟨φ, hφ⟩ := exists_rotPlus c hc
  have hg₂ : slTwoAction (rotPlus φ) = f' :=
    Equiv.ext fun z => Subtype.ext (by rw [rotPlus_apply, hrot, hφ])
  refine ⟨g₁ * rotPlus φ, ?_⟩
  rw [map_mul, hg₂, hf'def, mul_inv_cancel_left]

/-- `SL₂(ℝ)°` acts continuously on `D`. -/
theorem continuous_slTwoAction :
    Continuous fun p : slTwoRealPlus × disc => slTwoAction p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ fun p : slTwoRealPlus × disc => slTwoAction p.1 p.2) =
      fun p => discMap ((p.1 : slTwo.points ℝ) : GL (Fin 2) ℝ) p.2 :=
    funext fun p => slTwoAction_val p.1 p.2
  rw [e]
  have hg : Continuous fun p : slTwoRealPlus × disc => ((p.1 : slTwo.points ℝ) : GL (Fin 2) ℝ) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hent : ∀ i j, Continuous fun p : slTwoRealPlus × disc =>
      (((((p.1 : slTwo.points ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j : ℝ) : ℂ) :=
    fun i j => Complex.continuous_ofReal.comp
      ((Units.continuous_val.comp hg : Continuous fun p : slTwoRealPlus × disc =>
        (((p.1 : slTwo.points ℝ) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).matrix_elem i j)
  have hz : Continuous fun p : slTwoRealPlus × disc => (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hw : Continuous fun p : slTwoRealPlus × disc => cayleyInv p.2 :=
    (continuous_const.mul (continuous_const.add hz)).div (continuous_const.sub hz)
      fun p => one_sub_ne_zero p.2.2
  have hv : Continuous fun p : slTwoRealPlus × disc =>
      num ((p.1 : slTwo.points ℝ) : GL (Fin 2) ℝ) (cayleyInv p.2) /
        denom ((p.1 : slTwo.points ℝ) : GL (Fin 2) ℝ) (cayleyInv p.2) :=
    (((hent 0 0).mul hw).add (hent 0 1)).div (((hent 1 0).mul hw).add (hent 1 1))
      fun p => denom_ne_zero_of_im _ (cayleyInv_im_pos p.2.2).ne'
  exact (hv.sub continuous_const).div (hv.add continuous_const)
    fun p => add_I_ne_zero (im_div_pos (det_pos p.1) (cayleyInv_im_pos p.2.2))

end Classification

/-- **The modular curve `Y(3) = Γ(3)\D`**, a locally symmetric variety (Milne, *Introduction to
Shimura varieties*, p. 39): `D` the unit disc (the Cayley image of `ℍ`), `H = SL₂ ⊆ GL₂`,
`φ : SL₂(ℝ)° → Hol(D)` the Möbius action through the Cayley transform (kernel `±1`, image all of
`Hol(D)`), and `Γ` the image of the principal congruence subgroup `Γ(3)` (torsion-free). -/
def modularCurveThree : LocallySymmetricVariety ℂ where
  domain := Metric.ball 0 1
  isBounded := isBoundedSymmetricDomain_ball
  group := gammaThreeDisc
  le_hol := by
    rintro _ ⟨g, -, rfl⟩
    exact slTwoAction_mem_hol g
  torsionFree := gammaThreeDisc_torsionFree
  arithmetic := ⟨2, slTwo, slTwoAction, by rintro _ ⟨g, rfl⟩; exact slTwoAction_mem_hol g,
    Subgroup.relIndex_eq_one.2 hol_le_range ▸ one_ne_zero, continuous_slTwoAction,
    isCompact_ker, gammaThree, isArithmetic_gammaThree, fun γ => ⟨fun ⟨g, ⟨q, hq, hqg⟩, hγ⟩ =>
      ⟨g, hγ, q, hq, hqg⟩, fun ⟨g, hγ, q, hq, hqg⟩ => ⟨g, ⟨q, hq, hqg⟩, hγ⟩⟩⟩

end Assembly

end ModularCurve

end NT.Witnesses.AlgebraicGeometry.Shimura.Variety
