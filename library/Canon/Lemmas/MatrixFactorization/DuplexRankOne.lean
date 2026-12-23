import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Tensor products of a duplex with `R → 0 → R` and with a rank-one factorization

For an `(R, w)`-duplex `M`, the tensor product of `M` with the Koszul factorization of the empty
pair is `M`, and the tensor product of `M` with the Koszul factorization `{a, b}` of one pair is
`M⁰ ⊕ M¹ → M⁰ ⊕ M¹ → M⁰ ⊕ M¹` with the maps `(x, y) ↦ (a x + d y, d x - b y)` and
`(x, y) ↦ (b x + d y, d x - a y)`. The tensor product of a duplex `R → 0 → R` with a duplex `K`
is `K`. This file proves these descriptions in the form that is needed to compute cohomology:
the kernel of one map of the tensor product lies in the image of the other exactly when the
same holds for the maps of the description.
-/

namespace Duplex

universe u

open TensorProduct

variable {R : Type u} [CommRing R]

/-- Linear equivalences that intertwine two pairs of maps `f`, `g` and `f'`, `g'` carry the
condition "the kernel of `f` lies in the image of `g`" from one pair to the other. -/
theorem ker_le_range_iff_of_linearEquiv {A B A' B' : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
    (f : A →ₗ[R] B) (g : B →ₗ[R] A) (f' : A' →ₗ[R] B') (g' : B' →ₗ[R] A')
    (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') (hf : ∀ x, eB (f x) = f' (eA x))
    (hg : ∀ y, eA (g y) = g' (eB y)) :
    LinearMap.ker f ≤ LinearMap.range g ↔ LinearMap.ker f' ≤ LinearMap.range g' := by
  constructor
  · intro h x hx
    have h1 : eA.symm x ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker] at hx ⊢
      apply eB.injective
      rw [hf, LinearEquiv.apply_symm_apply, hx, map_zero]
    obtain ⟨y, hy⟩ := h h1
    exact ⟨eB y, by rw [← hg, hy, LinearEquiv.apply_symm_apply]⟩
  · intro h x hx
    have h1 : eA x ∈ LinearMap.ker f' := by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← hf, hx, map_zero]
    obtain ⟨y, hy⟩ := h h1
    refine ⟨eB.symm y, eA.injective ?_⟩
    rw [hg, LinearEquiv.apply_symm_apply, hy]

variable {w : R} (M : Duplex.{u} R w)

/-- The map `(x, y) ↦ (a x + d y, d x - b y)` on the sum `M⁰ ⊕ M¹` of the two modules of a
duplex `M`. -/
def rankOneMap (a b : R) : M.X₀ × M.X₁ →ₗ[R] M.X₀ × M.X₁ :=
  ((a • LinearMap.id).coprod M.d₁).prod (M.d₀.coprod (-(b • LinearMap.id)))

/-- The map `rankOneMap M a b` sends `(x, y)` to `(a • x + M.d₁ y, M.d₀ x - b • y)`. -/
theorem rankOneMap_apply (a b : R) (x : M.X₀) (y : M.X₁) :
    rankOneMap M a b (x, y) = (a • x + M.d₁ y, M.d₀ x - b • y) := by
  simp [rankOneMap, sub_eq_add_neg]

/-- The kernel of `(x, y) ↦ (a x + d y, d x - b y)` lies in the image of
`(x, y) ↦ (b x + d y, d x - a y)`, in terms of elements. -/
theorem ker_rankOneMap_le_range_iff (a b : R) :
    LinearMap.ker (rankOneMap M a b) ≤ LinearMap.range (rankOneMap M b a) ↔
      ∀ (x : M.X₀) (y : M.X₁), a • x + M.d₁ y = 0 → M.d₀ x - b • y = 0 →
        ∃ (x' : M.X₀) (y' : M.X₁), b • x' + M.d₁ y' = x ∧ M.d₀ x' - a • y' = y := by
  constructor
  · intro h x y h1 h2
    obtain ⟨⟨x', y'⟩, hz⟩ := h (show (x, y) ∈ LinearMap.ker (rankOneMap M a b) by
      rw [LinearMap.mem_ker, rankOneMap_apply, h1, h2]; rfl)
    rw [rankOneMap_apply] at hz
    exact ⟨x', y', congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  · rintro h ⟨x, y⟩ hxy
    rw [LinearMap.mem_ker, rankOneMap_apply] at hxy
    obtain ⟨x', y', h1, h2⟩ := h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
    exact ⟨(x', y'), by rw [rankOneMap_apply, h1, h2]⟩

/-- The formula for the maps of the tensor product of a duplex with a rank-one factorization,
after the identification of `X ⊗ R` with `X`. -/
theorem prodCongr_rid_comp (a b : R) :
    ((TensorProduct.rid R M.X₀).prodCongr (TensorProduct.rid R M.X₁)).toLinearMap ∘ₗ
        (((map (LinearMap.id : M.X₀ →ₗ[R] M.X₀) (a • LinearMap.id : R →ₗ[R] R)).coprod
          (map M.d₁ (LinearMap.id : R →ₗ[R] R))).prod
            ((map M.d₀ (LinearMap.id : R →ₗ[R] R)).coprod
              (-map (LinearMap.id : M.X₁ →ₗ[R] M.X₁) (b • LinearMap.id : R →ₗ[R] R)))) =
      rankOneMap M a b ∘ₗ
        ((TensorProduct.rid R M.X₀).prodCongr (TensorProduct.rid R M.X₁)).toLinearMap := by
  refine LinearMap.prod_ext (TensorProduct.ext' fun x r => ?_) (TensorProduct.ext' fun y s => ?_)
  · apply Prod.ext <;> simp [rankOneMap, smul_smul, mul_comm]
  · apply Prod.ext <;> simp [rankOneMap, smul_smul, mul_comm]

/-- The tensor product of a duplex `M` with the rank-one factorization `{a, b}`: its two
modules are `M⁰ ⊕ M¹`, and its two maps are `(x, y) ↦ (a x + d y, d x - b y)` and
`(x, y) ↦ (b x + d y, d x - a y)`. -/
theorem exists_linearEquiv_tensorProduct_rankOne (a b w' : R) (hab : a * b = w')
    (h : w + w' = 0) :
    ∃ e₀ : (M.tensorProduct (rankOne a b hab) h).X₀ ≃ₗ[R] M.X₀ × M.X₁,
      ∃ e₁ : (M.tensorProduct (rankOne a b hab) h).X₁ ≃ₗ[R] M.X₀ × M.X₁,
        (∀ z, e₁ ((M.tensorProduct (rankOne a b hab) h).d₀ z) = rankOneMap M a b (e₀ z)) ∧
          ∀ z, e₀ ((M.tensorProduct (rankOne a b hab) h).d₁ z) = rankOneMap M b a (e₁ z) :=
  ⟨(TensorProduct.rid R M.X₀).prodCongr (TensorProduct.rid R M.X₁),
    (TensorProduct.rid R M.X₀).prodCongr (TensorProduct.rid R M.X₁),
    fun z => LinearMap.congr_fun (prodCongr_rid_comp M a b) z,
    fun z => LinearMap.congr_fun (prodCongr_rid_comp M b a) z⟩

/-- `H⁰(M ⊗ {a, b}) = 0` for one pair `(a, b)`, in terms of elements: every `(x, y)` in
`M⁰ ⊕ M¹` with `a x + d y = 0` and `d x = b y` is of the form `(b x' + d y', d x' - a y')`. -/
theorem ker_d₀_le_range_d₁_tensorProduct_one_iff (a b : Fin 1 → R)
    (h : w + ∑ i, a i * b i = 0) :
    LinearMap.ker (M.tensorProduct (koszulFactorization 1 a b) h).d₀ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization 1 a b) h).d₁ ↔
      ∀ (x : M.X₀) (y : M.X₁), a 0 • x + M.d₁ y = 0 → M.d₀ x - b 0 • y = 0 →
        ∃ (x' : M.X₀) (y' : M.X₁), b 0 • x' + M.d₁ y' = x ∧ M.d₀ x' - a 0 • y' = y := by
  obtain ⟨e₀, e₁, h₀, h₁⟩ := exists_linearEquiv_tensorProduct_rankOne M (a 0) (b 0) _
    (Fin.sum_univ_one fun i => a i * b i).symm h
  rw [← ker_rankOneMap_le_range_iff]
  exact ker_le_range_iff_of_linearEquiv _ _ _ _ e₀ e₁ h₀ h₁

/-- `H¹(M ⊗ {a, b}) = 0` for one pair `(a, b)`, in terms of elements: every `(x, y)` in
`M⁰ ⊕ M¹` with `b x + d y = 0` and `d x = a y` is of the form `(a x' + d y', d x' - b y')`. -/
theorem ker_d₁_le_range_d₀_tensorProduct_one_iff (a b : Fin 1 → R)
    (h : w + ∑ i, a i * b i = 0) :
    LinearMap.ker (M.tensorProduct (koszulFactorization 1 a b) h).d₁ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization 1 a b) h).d₀ ↔
      ∀ (x : M.X₀) (y : M.X₁), b 0 • x + M.d₁ y = 0 → M.d₀ x - a 0 • y = 0 →
        ∃ (x' : M.X₀) (y' : M.X₁), a 0 • x' + M.d₁ y' = x ∧ M.d₀ x' - b 0 • y' = y := by
  obtain ⟨e₀, e₁, h₀, h₁⟩ := exists_linearEquiv_tensorProduct_rankOne M (a 0) (b 0) _
    (Fin.sum_univ_one fun i => a i * b i).symm h
  rw [← ker_rankOneMap_le_range_iff]
  exact ker_le_range_iff_of_linearEquiv _ _ _ _ e₁ e₀ h₁ h₀

/-- The formula for the first map of the tensor product of a duplex with `R → 0 → R`, after
the identification of `X ⊗ R` with `X`. -/
theorem rid_comp_unit₀ :
    ((LinearEquiv.uniqueProd (R := R) (M := M.X₁ ⊗[R] R) (M₂ := M.X₀ ⊗[R] PUnit.{u + 1})).trans
        (TensorProduct.rid R M.X₁)).toLinearMap ∘ₗ
        (((map (LinearMap.id : M.X₀ →ₗ[R] M.X₀) (0 : R →ₗ[R] PUnit.{u + 1})).coprod
          (map M.d₁ (LinearMap.id : PUnit.{u + 1} →ₗ[R] PUnit.{u + 1}))).prod
            ((map M.d₀ (LinearMap.id : R →ₗ[R] R)).coprod
              (-map (LinearMap.id : M.X₁ →ₗ[R] M.X₁) (0 : PUnit.{u + 1} →ₗ[R] R)))) =
      M.d₀ ∘ₗ ((LinearEquiv.prodUnique (R := R) (M := M.X₀ ⊗[R] R)
        (M₂ := M.X₁ ⊗[R] PUnit.{u + 1})).trans (TensorProduct.rid R M.X₀)).toLinearMap := by
  refine LinearMap.prod_ext (TensorProduct.ext' fun x r => ?_) (TensorProduct.ext' fun y s => ?_)
  · simp
  · simp

/-- The formula for the second map of the tensor product of a duplex with `R → 0 → R`, after
the identification of `X ⊗ R` with `X`. -/
theorem rid_comp_unit₁ :
    ((LinearEquiv.prodUnique (R := R) (M := M.X₀ ⊗[R] R) (M₂ := M.X₁ ⊗[R] PUnit.{u + 1})).trans
        (TensorProduct.rid R M.X₀)).toLinearMap ∘ₗ
        (((map (LinearMap.id : M.X₀ →ₗ[R] M.X₀) (0 : PUnit.{u + 1} →ₗ[R] R)).coprod
          (map M.d₁ (LinearMap.id : R →ₗ[R] R))).prod
            ((map M.d₀ (LinearMap.id : PUnit.{u + 1} →ₗ[R] PUnit.{u + 1})).coprod
              (-map (LinearMap.id : M.X₁ →ₗ[R] M.X₁) (0 : R →ₗ[R] PUnit.{u + 1})))) =
      M.d₁ ∘ₗ ((LinearEquiv.uniqueProd (R := R) (M := M.X₁ ⊗[R] R)
        (M₂ := M.X₀ ⊗[R] PUnit.{u + 1})).trans (TensorProduct.rid R M.X₁)).toLinearMap := by
  refine LinearMap.prod_ext (TensorProduct.ext' fun x r => ?_) (TensorProduct.ext' fun y s => ?_)
  · simp
  · simp

/-- The tensor product of a duplex `M` with the Koszul factorization `R → 0 → R` of the empty
pair is `M`. -/
theorem exists_linearEquiv_tensorProduct_zero (a b : Fin 0 → R) (h : w + ∑ i, a i * b i = 0) :
    ∃ e₀ : (M.tensorProduct (koszulFactorization 0 a b) h).X₀ ≃ₗ[R] M.X₀,
      ∃ e₁ : (M.tensorProduct (koszulFactorization 0 a b) h).X₁ ≃ₗ[R] M.X₁,
        (∀ z, e₁ ((M.tensorProduct (koszulFactorization 0 a b) h).d₀ z) = M.d₀ (e₀ z)) ∧
          ∀ z, e₀ ((M.tensorProduct (koszulFactorization 0 a b) h).d₁ z) = M.d₁ (e₁ z) :=
  ⟨(LinearEquiv.prodUnique (R := R) (M := M.X₀ ⊗[R] R) (M₂ := M.X₁ ⊗[R] PUnit.{u + 1})).trans
      (TensorProduct.rid R M.X₀),
    (LinearEquiv.uniqueProd (R := R) (M := M.X₁ ⊗[R] R) (M₂ := M.X₀ ⊗[R] PUnit.{u + 1})).trans
      (TensorProduct.rid R M.X₁),
    fun z => LinearMap.congr_fun (rid_comp_unit₀ M) z,
    fun z => LinearMap.congr_fun (rid_comp_unit₁ M) z⟩

/-- `H⁰(M ⊗ {a, b}) = 0` for the empty pair exactly when `H⁰(M) = 0`. -/
theorem ker_d₀_le_range_d₁_tensorProduct_zero_iff (a b : Fin 0 → R)
    (h : w + ∑ i, a i * b i = 0) :
    LinearMap.ker (M.tensorProduct (koszulFactorization 0 a b) h).d₀ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization 0 a b) h).d₁ ↔
      LinearMap.ker M.d₀ ≤ LinearMap.range M.d₁ := by
  obtain ⟨e₀, e₁, h₀, h₁⟩ := exists_linearEquiv_tensorProduct_zero M a b h
  exact ker_le_range_iff_of_linearEquiv _ _ _ _ e₀ e₁ h₀ h₁

/-- `H¹(M ⊗ {a, b}) = 0` for the empty pair exactly when `H¹(M) = 0`. -/
theorem ker_d₁_le_range_d₀_tensorProduct_zero_iff (a b : Fin 0 → R)
    (h : w + ∑ i, a i * b i = 0) :
    LinearMap.ker (M.tensorProduct (koszulFactorization 0 a b) h).d₁ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization 0 a b) h).d₀ ↔
      LinearMap.ker M.d₁ ≤ LinearMap.range M.d₀ := by
  obtain ⟨e₀, e₁, h₀, h₁⟩ := exists_linearEquiv_tensorProduct_zero M a b h
  exact ker_le_range_iff_of_linearEquiv _ _ _ _ e₁ e₀ h₁ h₀

/-- For a duplex `M` with `M¹ = 0` and one pair `(a, b)`: `H⁰(M ⊗ {a, b}) = 0` exactly when
every element of `M⁰` killed by `a` is a multiple of `b`. -/
theorem ker_d₀_le_range_d₁_tensorProduct_one_iff_of_subsingleton [Subsingleton M.X₁]
    (a b : Fin 1 → R) (h : w + ∑ i, a i * b i = 0) :
    LinearMap.ker (M.tensorProduct (koszulFactorization 1 a b) h).d₀ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization 1 a b) h).d₁ ↔
      ∀ x : M.X₀, a 0 • x = 0 → ∃ y : M.X₀, b 0 • y = x := by
  rw [ker_d₀_le_range_d₁_tensorProduct_one_iff]
  have h1 (y : M.X₁) : M.d₁ y = 0 := by rw [Subsingleton.elim y 0, map_zero]
  constructor
  · intro h x hx
    obtain ⟨x', y', h2, -⟩ := h x 0 (by rw [h1, add_zero, hx]) (Subsingleton.elim _ _)
    rw [h1, add_zero] at h2
    exact ⟨x', h2⟩
  · intro h x y hx _
    rw [h1, add_zero] at hx
    obtain ⟨z, hz⟩ := h x hx
    exact ⟨z, 0, by rw [h1, add_zero, hz], Subsingleton.elim _ _⟩

/-- For a duplex `M` with `M¹ = 0` and one pair `(a, b)`: `H¹(M ⊗ {a, b}) = 0` exactly when
every element of `M⁰` killed by `b` is a multiple of `a`. -/
theorem ker_d₁_le_range_d₀_tensorProduct_one_iff_of_subsingleton [Subsingleton M.X₁]
    (a b : Fin 1 → R) (h : w + ∑ i, a i * b i = 0) :
    LinearMap.ker (M.tensorProduct (koszulFactorization 1 a b) h).d₁ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization 1 a b) h).d₀ ↔
      ∀ x : M.X₀, b 0 • x = 0 → ∃ y : M.X₀, a 0 • y = x := by
  rw [ker_d₁_le_range_d₀_tensorProduct_one_iff]
  have h1 (y : M.X₁) : M.d₁ y = 0 := by rw [Subsingleton.elim y 0, map_zero]
  constructor
  · intro h x hx
    obtain ⟨x', y', h2, -⟩ := h x 0 (by rw [h1, add_zero, hx]) (Subsingleton.elim _ _)
    rw [h1, add_zero] at h2
    exact ⟨x', h2⟩
  · intro h x y hx _
    rw [h1, add_zero] at hx
    obtain ⟨z, hz⟩ := h x hx
    exact ⟨z, 0, by rw [h1, add_zero, hz], Subsingleton.elim _ _⟩

/-- The formula for the first map of the tensor product of a duplex `M` with `M¹ = 0` and
`M⁰ = R` with a duplex `K`, after the identification of `R ⊗ X` with `X`. -/
theorem lid_comp_unit₀ {A A₁ X Y : Type u} [AddCommGroup A] [Module R A] [AddCommGroup A₁]
    [Module R A₁] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [Subsingleton A₁]
    (e : A ≃ₗ[R] R) (f₀ : A →ₗ[R] A₁) (f₁ : A₁ →ₗ[R] A) (d₀ : X →ₗ[R] Y) (d₁ : Y →ₗ[R] X) :
    ((LinearEquiv.prodUnique (R := R) (M := A ⊗[R] Y) (M₂ := A₁ ⊗[R] X)).trans
        ((TensorProduct.congr e (LinearEquiv.refl R Y)).trans
          (TensorProduct.lid R Y))).toLinearMap ∘ₗ
        (((map (LinearMap.id : A →ₗ[R] A) d₀).coprod (map f₁ (LinearMap.id : Y →ₗ[R] Y))).prod
            ((map f₀ (LinearMap.id : X →ₗ[R] X)).coprod
              (-map (LinearMap.id : A₁ →ₗ[R] A₁) d₁))) =
      d₀ ∘ₗ ((LinearEquiv.prodUnique (R := R) (M := A ⊗[R] X) (M₂ := A₁ ⊗[R] Y)).trans
        ((TensorProduct.congr e (LinearEquiv.refl R X)).trans
          (TensorProduct.lid R X))).toLinearMap := by
  refine LinearMap.prod_ext (TensorProduct.ext' fun x r => ?_) (TensorProduct.ext' fun y s => ?_)
  · simp
  · simp [Subsingleton.elim y 0]

/-- The tensor product of a duplex `M` with `M¹ = 0` and `M⁰ = R` with a duplex `K` is `K`. -/
theorem exists_linearEquiv_tensorProduct_of_subsingleton {w₁ w₂ w : R} (M : Duplex.{u} R w₁)
    (K : Duplex.{u} R w₂) (h : w₁ + w₂ = w) [Subsingleton M.X₁] (e : M.X₀ ≃ₗ[R] R) :
    ∃ e₀ : (M.tensorProduct K h).X₀ ≃ₗ[R] K.X₀,
      ∃ e₁ : (M.tensorProduct K h).X₁ ≃ₗ[R] K.X₁,
        (∀ z, e₁ ((M.tensorProduct K h).d₀ z) = K.d₀ (e₀ z)) ∧
          ∀ z, e₀ ((M.tensorProduct K h).d₁ z) = K.d₁ (e₁ z) :=
  ⟨(LinearEquiv.prodUnique (R := R) (M := M.X₀ ⊗[R] K.X₀) (M₂ := M.X₁ ⊗[R] K.X₁)).trans
      ((TensorProduct.congr e (LinearEquiv.refl R K.X₀)).trans (TensorProduct.lid R K.X₀)),
    (LinearEquiv.prodUnique (R := R) (M := M.X₀ ⊗[R] K.X₁) (M₂ := M.X₁ ⊗[R] K.X₀)).trans
      ((TensorProduct.congr e (LinearEquiv.refl R K.X₁)).trans (TensorProduct.lid R K.X₁)),
    fun z => LinearMap.congr_fun (lid_comp_unit₀ e M.d₀ M.d₁ K.d₀ K.d₁) z,
    fun z => LinearMap.congr_fun (lid_comp_unit₀ e M.d₀ M.d₁ K.d₁ K.d₀) z⟩

/-- For a duplex `M` with `M¹ = 0` and `M⁰ = R`: `H⁰(M ⊗ K) = 0` exactly when `H⁰(K) = 0`. -/
theorem ker_d₀_le_range_d₁_tensorProduct_iff_of_subsingleton {w₁ w₂ w : R} (M : Duplex.{u} R w₁)
    (K : Duplex.{u} R w₂) (h : w₁ + w₂ = w) [Subsingleton M.X₁] (e : M.X₀ ≃ₗ[R] R) :
    LinearMap.ker (M.tensorProduct K h).d₀ ≤ LinearMap.range (M.tensorProduct K h).d₁ ↔
      LinearMap.ker K.d₀ ≤ LinearMap.range K.d₁ := by
  obtain ⟨e₀, e₁, h₀, h₁⟩ := exists_linearEquiv_tensorProduct_of_subsingleton M K h e
  exact ker_le_range_iff_of_linearEquiv _ _ _ _ e₀ e₁ h₀ h₁

/-- For a duplex `M` with `M¹ = 0` and `M⁰ = R`: `H¹(M ⊗ K) = 0` exactly when `H¹(K) = 0`. -/
theorem ker_d₁_le_range_d₀_tensorProduct_iff_of_subsingleton {w₁ w₂ w : R} (M : Duplex.{u} R w₁)
    (K : Duplex.{u} R w₂) (h : w₁ + w₂ = w) [Subsingleton M.X₁] (e : M.X₀ ≃ₗ[R] R) :
    LinearMap.ker (M.tensorProduct K h).d₁ ≤ LinearMap.range (M.tensorProduct K h).d₀ ↔
      LinearMap.ker K.d₁ ≤ LinearMap.range K.d₀ := by
  obtain ⟨e₀, e₁, h₀, h₁⟩ := exists_linearEquiv_tensorProduct_of_subsingleton M K h e
  exact ker_le_range_iff_of_linearEquiv _ _ _ _ e₁ e₀ h₁ h₀

end Duplex
