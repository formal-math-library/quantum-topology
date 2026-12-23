/-
The algebra of functions on a finite group in its representations.
-/
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RepresentationTheory.FDRep

/-!
# The algebra of functions on a finite group

For a finite group `K` the functions `K → k` with pointwise product form an algebra in the
representations of `K` under translation. It is commutative, separable, and the free module on a
representation `V` decomposes into copies of it, one for each vector of a basis of `V`.

* `TensorCat.GroupTheoretical.funRep`: the algebra.
* `TensorCat.GroupTheoretical.funRep_comm`, `TensorCat.GroupTheoretical.exists_funRep_section`:
  it is commutative and separable.
* `TensorCat.GroupTheoretical.exists_funRep_decomposition`: the decomposition of free modules.
-/

open CategoryTheory MonoidalCategory TensorProduct MonObj

universe w

noncomputable section

namespace TensorCat.GroupTheoretical

variable (k : Type w) [Field k] (K : Type w) [Group K] [Finite K]

/-- Translation of functions, `(g f) h = f (g⁻¹ h)`. -/
def funTranslation : Representation k K (K → k) where
  toFun g := LinearMap.funLeft k k (g⁻¹ * ·)
  map_one' := LinearMap.ext fun f => funext fun h => by simp
  map_mul' a b := LinearMap.ext fun f => funext fun h => by
    change f ((a * b)⁻¹ * h) = f (b⁻¹ * (a⁻¹ * h))
    rw [mul_inv_rev, _root_.mul_assoc]

/-- The functions on `K`, as a representation. -/
abbrev funRep : FDRep k K := FDRep.of (funTranslation k K)

variable {k K}

/-- A morphism of representations from an equivariant linear map. -/
def repHom {V W : FDRep k K} (f : V →ₗ[k] W)
    (hf : ∀ (g : K) (v : V), f (V.ρ g v) = W.ρ g (f v)) : V ⟶ W where
  hom := FGModuleCat.ofHom f
  comm g := by
    ext v
    exact hf g v

omit [Finite K] in
/-- Morphisms of representations that agree on vectors are equal. -/
theorem repHom_ext {V W : FDRep k K} {f g : V ⟶ W}
    (h : ∀ v : V, f.hom.hom.hom v = g.hom.hom.hom v) : f = g := by
  ext : 2
  exact LinearMap.ext h

omit [Finite K] in
/-- Morphisms out of a tensor product that agree on pure tensors are equal. -/
theorem repHom_ext_tmul {V V' W : FDRep k K} {f g : V ⊗ V' ⟶ W}
    (h : ∀ (x : V) (y : V'), f.hom.hom.hom (x ⊗ₜ y) = g.hom.hom.hom (x ⊗ₜ y)) : f = g := by
  ext : 2
  exact TensorProduct.ext' h

variable (k K)

/-- Pointwise product. -/
def funMul : funRep k K ⊗ funRep k K ⟶ funRep k K :=
  repHom (LinearMap.mul' k (K → k)) fun g v => by
    refine LinearMap.congr_fun (?_ : LinearMap.mul' k (K → k) ∘ₗ
      TensorProduct.map (funTranslation k K g) (funTranslation k K g) =
        funTranslation k K g ∘ₗ LinearMap.mul' k (K → k)) v
    exact TensorProduct.ext' fun _ _ => rfl

/-- The constant functions. -/
def funOne : 𝟙_ (FDRep k K) ⟶ funRep k K :=
  repHom (Algebra.linearMap k (K → k)) fun _ _ => rfl

instance : MonObj (funRep k K) where
  one := funOne k K
  mul := funMul k K
  one_mul := repHom_ext_tmul fun _ _ => funext fun _ => rfl
  mul_one := repHom_ext_tmul fun _ _ => funext fun _ => _root_.mul_comm _ _
  mul_assoc := by
    ext : 2
    exact TensorProduct.ext_threefold fun _ _ _ => funext fun _ => _root_.mul_assoc _ _ _

/-- The product of functions is commutative. -/
theorem funRep_comm : (β_ (funRep k K) (funRep k K)).hom ≫ μ = μ :=
  repHom_ext_tmul fun _ _ => funext fun _ => _root_.mul_comm _ _

variable {k K}

open Classical in
/-- The function equal to `1` at `h` and to `0` elsewhere. -/
abbrev delta (h : K) : K → k := Pi.single h 1

omit [Finite K] in
/-- Translating a point function. -/
theorem funTranslation_delta (g h : K) :
    funTranslation k K g (delta h) = (delta (g * h) : K → k) := by
  classical
  funext x
  change delta h (g⁻¹ * x) = delta (g * h) x
  simp [delta, Pi.single_apply, inv_mul_eq_iff_eq_mul]

variable (k K)

/-- The algebra of functions is separable, by `δ_h ↦ δ_h ⊗ δ_h`. -/
theorem exists_funRep_section :
    ∃ s : funRep k K ⟶ funRep k K ⊗ funRep k K,
      s ≫ μ[funRep k K] = 𝟙 _ ∧
        funRep k K ◁ s ≫ (α_ _ _ _).inv ≫ μ[funRep k K] ▷ funRep k K = μ[funRep k K] ≫ s ∧
        s ▷ funRep k K ≫ (α_ _ _ _).hom ≫ funRep k K ◁ μ[funRep k K] = μ[funRep k K] ≫ s := by
  classical
  cases nonempty_fintype K
  let S : (K → k) →ₗ[k] (K → k) ⊗[k] (K → k) :=
    ∑ h : K, (LinearMap.proj h).smulRight (delta h ⊗ₜ[k] delta h)
  have hS : ∀ f, S f = ∑ h : K, f h • (delta h ⊗ₜ[k] delta h) := fun f => by
    simp [S]
  have hmul : ∀ (f : K → k) (h : K), f * delta h = f h • (delta h : K → k) := fun f h => by
    funext x
    by_cases hx : x = h
    · subst hx; simp [delta]
    · simp [delta, hx]
  refine ⟨repHom S fun g f => ?_, repHom_ext fun f => ?_, repHom_ext_tmul fun a b => ?_,
    repHom_ext_tmul fun a b => ?_⟩
  · change S (funTranslation k K g f) =
      TensorProduct.map (funTranslation k K g) (funTranslation k K g) (S f)
    simp only [hS, map_sum, map_smul, TensorProduct.map_tmul, funTranslation_delta]
    refine (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_).symm
    change f h • _ = f (g⁻¹ * (g * h)) • _
    rw [inv_mul_cancel_left]
    rfl
  · change LinearMap.mul' k (K → k) (S f) = f
    simp only [hS, map_sum, map_smul, LinearMap.mul'_apply, hmul, Pi.single_eq_same, one_smul]
    funext x
    simp [delta, Pi.single_apply]
  · have key : ∀ L : (K → k) ⊗[k] ((K → k) ⊗[k] (K → k)) →ₗ[k] (K → k) ⊗[k] (K → k),
        (∀ x y z, L (x ⊗ₜ (y ⊗ₜ z)) = (x * y) ⊗ₜ z) → L (a ⊗ₜ S b) = S (a * b) := fun L hL => by
      simp only [hS, tmul_sum, tmul_smul, map_sum, map_smul, hL, hmul, ← smul_tmul', smul_smul]
      exact Finset.sum_congr rfl fun h _ => by rw [_root_.mul_comm]; rfl
    exact key ((μ[funRep k K] ▷ funRep k K).hom.hom.hom ∘ₗ
      (α_ (funRep k K) (funRep k K) (funRep k K)).inv.hom.hom.hom) fun _ _ _ => rfl
  · have key : ∀ L : ((K → k) ⊗[k] (K → k)) ⊗[k] (K → k) →ₗ[k] (K → k) ⊗[k] (K → k),
        (∀ x y z, L ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y * z)) → L (S a ⊗ₜ b) = S (a * b) := fun L hL => by
      simp only [hS, sum_tmul, ← smul_tmul', map_sum, map_smul, hL, _root_.mul_comm (delta _) b,
        hmul, tmul_smul, smul_smul]
      rfl
    exact key ((funRep k K ◁ μ[funRep k K]).hom.hom.hom ∘ₗ
      (α_ (funRep k K) (funRep k K) (funRep k K)).hom.hom.hom.hom) fun _ _ _ => rfl

/-- The free module on a representation decomposes into copies of the algebra of functions, one
for each vector of a basis. -/
theorem exists_funRep_decomposition (V : FDRep k K) :
    ∃ (n : ℕ) (p : Fin n → (V ⟶ funRep k K))
      (q : Fin n → (𝟙_ (FDRep k K) ⟶ V ⊗ funRep k K)),
      ∑ i, p i ≫ (λ_ _).inv ≫ q i ▷ funRep k K ≫ (α_ _ _ _).hom ≫ V ◁ μ[funRep k K] =
        (ρ_ V).inv ≫ V ◁ η[funRep k K] := by
  classical
  cases nonempty_fintype K
  let b := Module.finBasis k V
  let P : Fin (Module.finrank k V) → (V →ₗ[k] (K → k)) := fun i =>
    LinearMap.pi fun h : K => b.coord i ∘ₗ V.ρ h⁻¹
  let w : Fin (Module.finrank k V) → V ⊗[k] (K → k) := fun i =>
    ∑ h : K, V.ρ h (b i) ⊗ₜ[k] delta h
  have hw : ∀ i g, TensorProduct.map (V.ρ g) (funTranslation k K g) (w i) = w i := fun i g => by
    simp only [w, map_sum, TensorProduct.map_tmul, funTranslation_delta]
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    simp
  let p : Fin (Module.finrank k V) → (V ⟶ funRep k K) := fun i => repHom (P i) fun g v =>
    funext fun h => by
      change b.coord i (V.ρ h⁻¹ (V.ρ g v)) = b.coord i (V.ρ (g⁻¹ * h)⁻¹ v)
      simp
  let q : Fin (Module.finrank k V) → (𝟙_ (FDRep k K) ⟶ V ⊗ funRep k K) := fun i =>
    repHom (LinearMap.toSpanSingleton k _ (w i)) fun g c => by
      change c • w i = TensorProduct.map (V.ρ g) (funTranslation k K g) (c • w i)
      rw [map_smul, hw]
  refine ⟨_, p, q, repHom_ext fun v => ?_⟩
  let φ : (V ⟶ V ⊗ funRep k K) →+ V ⊗[k] (K → k) :=
    AddMonoidHom.mk' (fun f => f.hom.hom.hom v) fun _ _ => rfl
  refine (map_sum φ _ Finset.univ).trans ?_
  have key : ∀ L : (V ⊗[k] (K → k)) ⊗[k] (K → k) →ₗ[k] V ⊗[k] (K → k),
      (∀ x y z, L ((x ⊗ₜ y) ⊗ₜ z) = x ⊗ₜ (y * z)) →
      ∑ i, L (((1 : k) • w i) ⊗ₜ P i v) = v ⊗ₜ (1 : K → k) := by
    intro L hL
    simp only [w, one_smul, sum_tmul, map_sum, hL]
    rw [Finset.sum_comm]
    have hPi : ∀ i h,
        delta h * P i v = b.coord i (V.ρ h⁻¹ v) • (delta h : K → k) := fun i h => by
      funext x
      by_cases hx : x = h
      · subst hx; simp [delta, P]
      · simp [delta, hx]
    calc ∑ h : K, ∑ i, V.ρ h (b i) ⊗ₜ[k] (delta h * P i v)
        = ∑ h : K, V.ρ h (∑ i, b.coord i (V.ρ h⁻¹ v) • b i) ⊗ₜ[k] delta h := by
          simp only [hPi, tmul_smul, map_sum, map_smul, sum_tmul, ← smul_tmul']
      _ = ∑ h : K, v ⊗ₜ[k] delta h := by
          refine Finset.sum_congr rfl fun h _ => ?_
          simp [Module.Basis.coord_apply, b.sum_repr]
      _ = _ := by
          rw [← tmul_sum]
          refine congrArg _ (funext fun x => ?_)
          simp [delta, Pi.single_apply]
  refine Eq.trans ?_ ((key ((V ◁ μ[funRep k K]).hom.hom.hom ∘ₗ
    (α_ V (funRep k K) (funRep k K)).hom.hom.hom.hom) fun _ _ _ => rfl).trans ?_)
  · rfl
  · change v ⊗ₜ[k] (1 : K → k) = v ⊗ₜ[k] algebraMap k (K → k) 1
    rw [map_one]

end TensorCat.GroupTheoretical
