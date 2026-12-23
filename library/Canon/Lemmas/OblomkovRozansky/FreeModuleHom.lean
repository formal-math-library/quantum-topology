import Canon.Lemmas.OblomkovRozansky.EquivariantHom
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Maps out of free factorisations over a differential graded algebra

An equivariant factorisation is a free module `Ω ⊗ W` over the algebra `Ω` of forms with a
semilinear operator of square `F`, and maps out of it into any module `N` with such an operator
are the linear maps `W → N`. We express the differential of this complex of maps in these terms,
show that a grading of `N` respected by the scalars turns exactness of the lowest component of
the operator of `N` into exactness of the complex of equivariant maps, and record the Yoneda
argument that compares two free factorisations through a module to which both map.
-/

namespace OblomkovRozansky

open MatrixFactorization.Perturbation TensorProduct

variable {K : Type*} [Field K] {Ω : Type*} [Ring Ω] [Algebra K Ω]

/-- An operator on a module over `Ω` that is semilinear for the derivation `d`, twisted by the
parity `σ`, and has square the scalar `F`. -/
structure IsSemilinearFactor (σ : Ω →ₐ[K] Ω) (d : Ω →ₗ[K] Ω) (F : Ω) {N : Type*} [AddCommGroup N]
    [Module K N] [Module Ω N] (D : Module.End K N) : Prop where
  map_smul : ∀ (ω : Ω) x, D (ω • x) = d ω • x + σ ω • D x
  sq : ∀ x, D (D x) = F • x

section Maps

variable {W N : Type*} [AddCommGroup W] [Module K W] [AddCommGroup N] [Module K N] [Module Ω N]
  [IsScalarTower K Ω N]

/-- The map on the free module given on generators by `h`, twisted on scalars by `τ`. -/
noncomputable def extend (τ : Ω →ₐ[K] Ω) (h : W →ₗ[K] N) : Ω ⊗[K] W →ₗ[K] N :=
  TensorProduct.lift <| LinearMap.mk₂ K (fun ω w => τ ω • h w)
    (fun ω ω' w => by rw [map_add, add_smul]) (fun c ω w => by rw [map_smul, smul_assoc])
    (fun ω w w' => by rw [map_add, smul_add])
    (fun c ω w => by
      rw [map_smul, ← algebraMap_smul Ω c (h w), ← algebraMap_smul Ω c (τ ω • h w), smul_smul,
        smul_smul, Algebra.commutes])

@[simp]
theorem extend_tmul (τ : Ω →ₐ[K] Ω) (h : W →ₗ[K] N) (ω : Ω) (w : W) :
    extend τ h (ω ⊗ₜ w) = τ ω • h w :=
  rfl

theorem extend_smul (τ : Ω →ₐ[K] Ω) (h : W →ₗ[K] N) (ω : Ω) (x : Ω ⊗[K] W) :
    extend τ h (ω • x) = τ ω • extend τ h x := by
  induction x with
  | zero => simp
  | tmul ω' w => rw [smul_tmul', smul_eq_mul, extend_tmul, extend_tmul, map_mul, mul_smul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

theorem extend_add (τ : Ω →ₐ[K] Ω) (h h' : W →ₗ[K] N) :
    extend τ (h + h') = extend τ h + extend τ h' :=
  TensorProduct.ext' fun ω w => by simp

/-- Maps semilinear for `τ` are determined by their values on generators. -/
theorem eq_extend_of_smul (τ : Ω →ₐ[K] Ω) (g : Ω ⊗[K] W →ₗ[K] N)
    (hg : ∀ (ω : Ω) x, g (ω • x) = τ ω • g x) :
    g = extend τ (g ∘ₗ TensorProduct.mk K Ω W 1) :=
  TensorProduct.ext' fun ω w => by
    rw [extend_tmul, LinearMap.comp_apply, TensorProduct.mk_apply, ← hg, smul_tmul', smul_eq_mul,
      mul_one]

variable (D : Module.End K N) (DX : Module.End K (Ω ⊗[K] W))

/-- The differential on maps twisted by `τ`, with sign `s`: `h ↦ D h + s • h DX` on generators. -/
noncomputable def homDifferential (τ : Ω →ₐ[K] Ω) (s : K) : (W →ₗ[K] N) →+ (W →ₗ[K] N) where
  toFun h := D ∘ₗ h + s • (extend τ h ∘ₗ DX ∘ₗ TensorProduct.mk K Ω W 1)
  map_zero' := by
    have : extend τ (0 : W →ₗ[K] N) = 0 := TensorProduct.ext' fun ω w => by simp
    simp [this]
  map_add' h h' := by
    rw [LinearMap.comp_add, extend_add, LinearMap.add_comp, smul_add]
    abel

theorem homDifferential_apply (τ : Ω →ₐ[K] Ω) (s : K) (h : W →ₗ[K] N) (w : W) :
    homDifferential D DX τ s h w = D (h w) + s • extend τ h (DX (1 ⊗ₜ w)) :=
  rfl

variable {σ : Ω →ₐ[K] Ω} {d : Ω →ₗ[K] Ω} {F : Ω} {D DX}

/-- The differential of an even map is the commutator of its extension with the operators. -/
theorem extend_homDifferential_even (hN : IsSemilinearFactor σ d F D)
    (hX : IsSemilinearFactor σ d F DX) (h : W →ₗ[K] N) :
    extend σ (homDifferential D DX (AlgHom.id K Ω) (-1) h) =
      D ∘ₗ extend (AlgHom.id K Ω) h - extend (AlgHom.id K Ω) h ∘ₗ DX :=
  TensorProduct.ext' fun ω w => by
    have h1 : DX (ω ⊗ₜ w) = d ω ⊗ₜ w + σ ω • DX (1 ⊗ₜ w) := by
      have := hX.map_smul ω (1 ⊗ₜ w)
      rwa [smul_tmul', smul_eq_mul, mul_one, smul_tmul', smul_eq_mul, mul_one] at this
    simp only [extend_tmul, homDifferential_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      AlgHom.id_apply, hN.map_smul, h1, map_add, extend_smul, neg_smul, one_smul, smul_add,
      smul_neg]
    abel

/-- The differential of an odd map is the anticommutator of its extension with the operators. -/
theorem extend_homDifferential_odd (hN : IsSemilinearFactor σ d F D)
    (hX : IsSemilinearFactor σ d F DX) (hσσ : ∀ ω, σ (σ ω) = ω)
    (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (h : W →ₗ[K] N) :
    extend (AlgHom.id K Ω) (homDifferential D DX σ 1 h) =
      D ∘ₗ extend σ h + extend σ h ∘ₗ DX :=
  TensorProduct.ext' fun ω w => by
    have h1 : DX (ω ⊗ₜ w) = d ω ⊗ₜ w + σ ω • DX (1 ⊗ₜ w) := by
      have := hX.map_smul ω (1 ⊗ₜ w)
      rwa [smul_tmul', smul_eq_mul, mul_one, smul_tmul', smul_eq_mul, mul_one] at this
    simp only [extend_tmul, homDifferential_apply, LinearMap.add_apply, LinearMap.comp_apply,
      AlgHom.id_apply, hN.map_smul, h1, map_add, extend_smul, one_smul, smul_add, hσσ, hσd,
      neg_smul]
    abel

/-- The differential of maps squares to zero: odd after even. -/
theorem homDifferential_odd_even (hN : IsSemilinearFactor σ d F D)
    (hX : IsSemilinearFactor σ d F DX) (h : W →ₗ[K] N) :
    homDifferential D DX σ 1 (homDifferential D DX (AlgHom.id K Ω) (-1) h) = 0 := by
  ext w
  rw [homDifferential_apply, extend_homDifferential_even hN hX, homDifferential_apply]
  simp only [one_smul, neg_smul, map_add, map_neg, LinearMap.sub_apply, LinearMap.comp_apply,
    hN.sq, hX.sq, extend_smul, extend_tmul, AlgHom.id_apply, LinearMap.zero_apply]
  abel

/-- The differential of maps squares to zero: even after odd. -/
theorem homDifferential_even_odd (hN : IsSemilinearFactor σ d F D)
    (hX : IsSemilinearFactor σ d F DX) (hσσ : ∀ ω, σ (σ ω) = ω)
    (hσd : ∀ ω, σ (d ω) = -d (σ ω)) (hσF : σ F = F) (h : W →ₗ[K] N) :
    homDifferential D DX (AlgHom.id K Ω) (-1) (homDifferential D DX σ 1 h) = 0 := by
  ext w
  rw [homDifferential_apply, extend_homDifferential_odd hN hX hσσ hσd, homDifferential_apply]
  simp only [one_smul, neg_smul, map_add, LinearMap.add_apply, LinearMap.comp_apply, hN.sq,
    hX.sq, extend_smul, extend_tmul, hσF, map_one, LinearMap.zero_apply]
  abel

/-- A grading of `N` respected by the scalars is respected by extensions. -/
theorem extend_component_eq_zero (G : FiniteGrading N)
    (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hΩ : ∀ (ω : Ω) i j, j < i → ∀ x, G.π j (ω • G.π i x) = 0) (τ : Ω →ₐ[K] Ω) (h : W →ₗ[K] N)
    {i j : ℤ} (hij : j < i) (x : Ω ⊗[K] W) :
    G.π j (extend τ ((homGrading G hlin).π i h) x) = 0 := by
  induction x with
  | zero => simp
  | tmul ω w => rw [extend_tmul, homGrading_apply]; exact hΩ _ i j hij _
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- If the scalars do not lower the grading of `N` and the lowest component of its operator, of
negative degree, is exact, then every fixed cycle in the complex of maps out of a free
factorisation is the boundary of a fixed map. -/
theorem exists_fixed_homotopy_of_leading (G : FiniteGrading N)
    (hlin : ∀ i (r : K) x, G.π i (r • x) = r • G.π i x)
    (hΩ : ∀ (ω : Ω) i j, j < i → ∀ x, G.π j (ω • G.π i x) = 0) {t : ℤ} (ht : t < 0)
    (hD : ∀ i j, j < i + t → ∀ x, G.π j (D (G.π i x)) = 0)
    (hex : ∀ i x, G.π i x = x → G.π (i + t) (D x) = 0 → ∃ y, G.π i (D (G.π (i - t) y)) = x)
    {τ τ' : Ω →ₐ[K] Ω} {s s' : K}
    (hδδ : ∀ h, homDifferential D DX τ' s' (homDifferential D DX τ s h) = 0)
    {p q : (W →ₗ[K] N) →+ (W →ₗ[K] N)}
    (hδp : ∀ h, homDifferential D DX τ s (p h) = q (homDifferential D DX τ s h))
    (hpp : ∀ h, p (p h) = p h)
    (hpπ : ∀ i h, p ((homGrading G hlin).π i h) = (homGrading G hlin).π i (p h))
    (hqπ : ∀ i h, q ((homGrading G hlin).π i h) = (homGrading G hlin).π i (q h))
    {h : W →ₗ[K] N} (hqh : q h = h) (hh : homDifferential D DX τ' s' h = 0) :
    ∃ k, p k = k ∧ homDifferential D DX τ s k = h := by
  let Λ : (Ω →ₐ[K] Ω) → K → (W →ₗ[K] N) →+ (W →ₗ[K] N) := fun τ s =>
    homDifferential 0 DX τ s
  have hΛ : ∀ τ s i j, j < i →
      ∀ g, (homGrading G hlin).π j (Λ τ s ((homGrading G hlin).π i g)) = 0 :=
    fun τ s i j hij g => by
      ext w
      simp [Λ, homDifferential_apply, hlin, extend_component_eq_zero G hlin hΩ τ g hij]
  exact exists_homotopy_fixed G hlin D ht hD hex
    (δ₁ := homDifferential D DX τ s) (δ₀ := homDifferential D DX τ' s') (Λ₁ := Λ τ s)
    (Λ₀ := Λ τ' s') (fun g => by ext w; simp [Λ, homDifferential_apply])
    (fun g => by ext w; simp [Λ, homDifferential_apply]) hδδ (hΛ τ s) (hΛ τ' s') hδp hpp hpπ hqπ
    hqh hh

end Maps

section Yoneda

open CategoryTheory Opposite

end Yoneda

end OblomkovRozansky
