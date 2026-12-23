/-
The twisted chains for the trivial representation as a retract of the twisted chains for the
cosets of the kernel of the class.
-/
import Canon.Lemmas.TwistedAlexander.TwistedRational
import Canon.Lemmas.TwistedAlexander.Group

/-!
# The untwisted Alexander module and the cosets of the kernel

Let `φ : π → ℤ` be a homomorphism, `R` a commutative ring and `L` a simplicial set with an
action of `π`.  The module `R[t^{±1}]`, on which `g` acts as multiplication by `t^{φ(g)}`, is
the coefficient module of the untwisted Alexander modules; `R[π/ker φ][t^{±1}]` is the
coefficient module that Shapiro's lemma turns into constant coefficients on the covering of the
kernel of `φ`.  This file shows that the chains of `L` twisted by the first are a retract of the
chains twisted by the second, so that the first are exact wherever the second are
(`TwistedAlexanderB.isZero_homology_twistedChains_trivial`).

The retraction is the augmentation `R[π/ker φ][t^{±1}] → R[t^{±1}]`.  Its section
`t^n ↦ t^n ⊗ θ(n)`, for a map `θ : ℤ → π/ker φ` with `θ(n + φ(g)) = g • θ(n)`
(`MonoidHom.exists_map_quotient_ker_smul`), commutes with the actions of `π` but is linear only
over `R`.  Therefore the twisted chains are compared over two rings:

* `Representation.Coinvariants.bijective_mapₛₗ`, `Rep.bijective_twistedChainsMapₛₗ`: a bijection
  of coefficient modules, semilinear over a homomorphism of rings and compatible with the
  actions, induces bijections of twisted chains; so the chains twisted by `R[t^{±1}]` are the
  chains twisted by the free `R`-module on `ℤ` with `π` acting by translations.
* `Rep.twistedChainsMapₛₗ_twistedChainsMapₛₗ`: the maps of twisted chains compose.
* `HomologicalComplex.isZero_homology_of_retract`: exactness passes to a retract by additive
  maps.
* `TwistedAlexanderB.laurentFamilyMap`: the `R`-linear map `R[ℤ] → W[t^{±1}]`, `n ↦ t^n ⊗ w(n)`,
  of a family `w` in an `R`-module `W`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite TensorProduct

namespace Representation.Coinvariants

variable {k k' G V V' : Type*} [CommRing k] [CommRing k'] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k' V'] {ι : k →+* k'} (ρ : Representation k G V)
  (ρ' : Representation k' G V') (F : V →ₛₗ[ι] V') (hF : ∀ g v, F (ρ g v) = ρ' g (F v))

include hF in
/-- A surjective semilinear map that commutes with the actions maps the relations of the
coinvariants onto the relations: every scalar multiple of a relation of the target is the image
of a relation. -/
theorem exists_mem_ker_eq_smul (hs : Function.Surjective F) {y : V'} (hy : y ∈ ker ρ')
    (c : k') : ∃ x ∈ ker ρ, F x = c • y := by
  induction hy using Submodule.span_induction generalizing c with
  | mem y hy =>
    obtain ⟨⟨g, w⟩, rfl⟩ := hy
    obtain ⟨x, hx⟩ := hs (c • w)
    refine ⟨ρ g x - x, sub_mem_ker g x, ?_⟩
    change F (ρ g x - x) = c • (ρ' g w - w)
    rw [map_sub, hF, hx, map_smul, smul_sub]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨x₁, hx₁, e₁⟩ := h₁ c
    obtain ⟨x₂, hx₂, e₂⟩ := h₂ c
    exact ⟨x₁ + x₂, add_mem hx₁ hx₂, by rw [map_add, e₁, e₂, smul_add]⟩
  | smul d y _ h =>
    obtain ⟨x, hx, e⟩ := h (c * d)
    exact ⟨x, hx, by rw [e, mul_smul]⟩

/-- A bijective semilinear map, over two rings, that commutes with the actions induces a
bijection on coinvariants. -/
theorem bijective_mapₛₗ (hb : Function.Bijective F) :
    Function.Bijective (mapₛₗ ρ ρ' F hF) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨v, rfl⟩ := mk_surjective ρ x
    rw [mapₛₗ_mk, mk_eq_zero] at hx
    obtain ⟨x, hx', e⟩ := exists_mem_ker_eq_smul ρ ρ' F hF hb.2 hx 1
    rw [one_smul] at e
    rw [mk_eq_zero, ← hb.1 e]
    exact hx'
  · intro y
    obtain ⟨w, rfl⟩ := mk_surjective ρ' y
    obtain ⟨v, rfl⟩ := hb.2 w
    exact ⟨mk ρ v, mapₛₗ_mk ρ ρ' F hF v⟩

end Representation.Coinvariants

namespace Rep

variable {G : Type u} [Group G] {k k' : Type u} [CommRing k] [CommRing k'] {ι : k →+* k'}
  (A : Rep.{u} k G) (A' : Rep.{u} k' G) (f : A →ₛₗ[ι] A')
  (hf : ∀ (g : G) (a : A), f (A.ρ g a) = A'.ρ g (f a))

/-- If `f` is bijective, so is `a ⊗ s ↦ f a ⊗ s`. -/
theorem bijective_tensorLinearizationMapₛₗ (hb : Function.Bijective f) (S : Type u) :
    Function.Bijective (tensorLinearizationMapₛₗ A A' f S) := by
  have h : ⇑(tensorLinearizationMapₛₗ A A' f S) =
      (tensorLinearizationEquiv A' S).symm ∘ Finsupp.mapRange f (map_zero f) ∘
        tensorLinearizationEquiv A S := rfl
  rw [h]
  have hm : Function.Bijective (Finsupp.mapRange f (map_zero f) : (S →₀ A.V) → (S →₀ A'.V)) :=
    ⟨Finsupp.mapRange_injective f (map_zero f) hb.1,
      Finsupp.mapRange_surjective f (map_zero f) hb.2⟩
  exact (tensorLinearizationEquiv A' S).symm.bijective.comp
    (hm.comp (tensorLinearizationEquiv A S).bijective)

variable (L : SimplicialObject (Action (Type u) G))

/-- **Twisted chains under a bijective change of coefficients.**  If `f` is a bijection from
`A` to `A'`, semilinear over a homomorphism of the rings of scalars and compatible with the
actions, then the maps `twistedChainsMapₛₗ` are bijective: the twisted chains do not depend on
the ring over which the coefficients are considered. -/
theorem bijective_twistedChainsMapₛₗ (hb : Function.Bijective f) (n : ℕ) :
    Function.Bijective (twistedChainsMapₛₗ A A' f hf L n) :=
  Representation.Coinvariants.bijective_mapₛₗ _ _
    (tensorLinearizationMapₛₗ A A' f (L.obj (op ⦋n⦌)).V)
    (tensorLinearizationMapₛₗ_tprod A A' f hf (L.obj (op ⦋n⦌)))
    (bijective_tensorLinearizationMapₛₗ A A' f hb _)

/-- The maps `coinvariantsTensorLinearizationMapₛₗ` compose: a semilinear change of coefficients
followed by a linear one. -/
theorem coinvariantsTensorLinearizationMapₛₗ_comp (A'' : Rep.{u} k' G) (r : A' →ₗ[k'] A'')
    (hr : ∀ (g : G) (a : A'), r (A'.ρ g a) = A''.ρ g (r a)) (f'' : A →ₛₗ[ι] A'')
    (hf'' : ∀ (g : G) (a : A), f'' (A.ρ g a) = A''.ρ g (f'' a)) (h : ∀ a, r (f a) = f'' a)
    (S : Action (Type u) G) (x : (A.ρ.tprod (Representation.linearize k G S)).Coinvariants) :
    coinvariantsTensorLinearizationMapₛₗ A' A'' r hr S
        (coinvariantsTensorLinearizationMapₛₗ A A' f hf S x) =
      coinvariantsTensorLinearizationMapₛₗ A A'' f'' hf'' S x := by
  have key : (coinvariantsTensorLinearizationMapₛₗ A' A'' r hr S).toAddMonoidHom.comp
        (coinvariantsTensorLinearizationMapₛₗ A A' f hf S).toAddMonoidHom =
      (coinvariantsTensorLinearizationMapₛₗ A A'' f'' hf'' S).toAddMonoidHom := by
    refine coinvariantsTensorLinearization_addHom_ext A S (fun a s => ?_)
    rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
      LinearMap.toAddMonoidHom_coe, coinvariantsTensorLinearizationMapₛₗ_mk,
      coinvariantsTensorLinearizationMapₛₗ_mk, coinvariantsTensorLinearizationMapₛₗ_mk, h]
  exact DFunLike.congr_fun key x

/-- The maps `twistedChainsMapₛₗ` compose: a semilinear change of coefficients followed by a
linear one. -/
theorem twistedChainsMapₛₗ_twistedChainsMapₛₗ (A'' : Rep.{u} k' G) (r : A' →ₗ[k'] A'')
    (hr : ∀ (g : G) (a : A'), r (A'.ρ g a) = A''.ρ g (r a)) (f'' : A →ₛₗ[ι] A'')
    (hf'' : ∀ (g : G) (a : A), f'' (A.ρ g a) = A''.ρ g (f'' a)) (h : ∀ a, r (f a) = f'' a)
    (n : ℕ) (x : (twistedChains A L).X n) :
    twistedChainsMapₛₗ A' A'' r hr L n (twistedChainsMapₛₗ A A' f hf L n x) =
      twistedChainsMapₛₗ A A'' f'' hf'' L n x :=
  coinvariantsTensorLinearizationMapₛₗ_comp A A' f hf A'' r hr f'' hf'' h (L.obj (op ⦋n⦌)) x

end Rep

namespace HomologicalComplex

variable {R₀ R₁ R₂ : Type*} [Ring R₀] [Ring R₁] [Ring R₂] {ι : Type*} {c : ComplexShape ι}

/-- **Exactness passes to a retract.**  Let `K₀`, `K` and `K'` be complexes of modules, over
three rings, with additive maps `J : K₀ → K`, `I : K₀ → K'` and `v : K' → K` in every degree
that commute with the differentials.  If the maps `J` are bijective and `v ∘ I = J`, so that
`K` is a retract of `K'`, then `K` is exact in every degree in which `K'` is exact. -/
theorem isZero_homology_of_retract (K₀ : HomologicalComplex (ModuleCat R₀) c)
    (K : HomologicalComplex (ModuleCat R₁) c) (K' : HomologicalComplex (ModuleCat R₂) c)
    (J : ∀ n, K₀.X n →+ K.X n) (I : ∀ n, K₀.X n →+ K'.X n) (v : ∀ n, K'.X n →+ K.X n)
    (hJ : ∀ n, Function.Bijective (J n))
    (hJd : ∀ i j x, J j ((K₀.d i j).hom x) = (K.d i j).hom (J i x))
    (hId : ∀ i j x, I j ((K₀.d i j).hom x) = (K'.d i j).hom (I i x))
    (hvd : ∀ i j x, v j ((K'.d i j).hom x) = (K.d i j).hom (v i x))
    (hvI : ∀ n x, v n (I n x) = J n x) (i : ι) (h : IsZero (K'.homology i)) :
    IsZero (K.homology i) := by
  rw [← exactAt_iff_isZero_homology, ExactAt, ShortComplex.moduleCat_exact_iff_ker_sub_range]
    at h ⊢
  intro x hx
  obtain ⟨x₀, rfl⟩ := (hJ i).2 x
  have hx' : (K.d i (c.next i)).hom (J i x₀) = 0 := hx
  have h0 : (K₀.d i (c.next i)).hom x₀ = 0 :=
    (hJ _).1 (by rw [hJd, hx', map_zero])
  have h1 : (K'.d i (c.next i)).hom (I i x₀) = 0 := by rw [← hId, h0, map_zero]
  obtain ⟨y', hy'⟩ := h h1
  have hy'' : (K'.d (c.prev i) i).hom y' = I i x₀ := hy'
  exact ⟨v _ y', ((hvd _ _ y').symm.trans (congrArg (v i) hy'')).trans (hvI i x₀)⟩

end HomologicalComplex

open scoped LaurentPolynomial
open LaurentPolynomial

/-- An `R`-linear map into a module over an `R`-algebra `S`, as a map that is semilinear over
the structure homomorphism `R → S`. -/
def LinearMap.toAlgebraMapSemilinear {R S M N : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) : M →ₛₗ[algebraMap R S] N where
  toFun := f
  map_add' := f.map_add
  map_smul' c x := by rw [f.map_smul, algebraMap_smul]

/-- The semilinear map of a linear map is the same function. -/
@[simp]
theorem LinearMap.toAlgebraMapSemilinear_apply {R S M N : Type*} [CommSemiring R] [Semiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module S N]
    [IsScalarTower R S N] (f : M →ₗ[R] N) (x : M) :
    (f.toAlgebraMapSemilinear : M →ₛₗ[algebraMap R S] N) x = f x :=
  rfl

/-- For a homomorphism of groups `φ : π → M` there is a map `θ` from `M` to the cosets of the
kernel of `φ` that commutes with the actions of `π`: `θ (φ(g) m) = g • θ(m)`. -/
theorem MonoidHom.exists_map_quotient_ker_smul {π M : Type*} [Group π] [Group M] (φ : π →* M) :
    ∃ θ : M → π ⧸ φ.ker, ∀ (g : π) (m : M), θ (φ g * m) = g • θ m := by
  let rep : M → M := fun m => (Quotient.mk'' m : Quotient (QuotientGroup.rightRel φ.range)).out
  have hrep : ∀ m, ∃ g, φ g = m * (rep m)⁻¹ := fun m =>
    MonoidHom.mem_range.1 (QuotientGroup.rightRel_apply.1 (Quotient.exact' (Quotient.out_eq' _)))
  have hrep' : ∀ g m, rep (φ g * m) = rep m := fun g m => by
    have h : (Quotient.mk'' (φ g * m) : Quotient (QuotientGroup.rightRel φ.range)) =
        Quotient.mk'' m := by
      refine Quotient.sound' (QuotientGroup.rightRel_apply.2 (MonoidHom.mem_range.2 ⟨g⁻¹, ?_⟩))
      rw [map_inv, mul_inv_rev, mul_inv_cancel_left]
    change (Quotient.mk'' (φ g * m) : Quotient (QuotientGroup.rightRel φ.range)).out = _
    rw [h]
  choose G hG using hrep
  refine ⟨fun m => (G m : π ⧸ φ.ker), fun g m => ?_⟩
  change (G (φ g * m) : π ⧸ φ.ker) = ((g * G m : π) : π ⧸ φ.ker)
  rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, map_mul, hG, hG, hrep']
  group

namespace TwistedAlexanderB

variable {π R : Type} [Group π] [CommRing R] (φ : π →* Multiplicative ℤ)

section Family

variable {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']

/-- For a family `w` of elements of an `R`-module `W` indexed by the integers, the `R`-linear map
`R[ℤ] → W[t^{±1}]` that sends the integer `n` to `t^n ⊗ w(n)`. -/
noncomputable def laurentFamilyMap (w : Multiplicative ℤ → W) :
    MonoidAlgebra R (Multiplicative ℤ) →ₗ[R] R[T;T⁻¹] ⊗[R] W :=
  Finsupp.linearCombination R (fun m : Multiplicative ℤ => (T m.toAdd : R[T;T⁻¹]) ⊗ₜ[R] w m) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The map `laurentFamilyMap w` sends `r · n` to `r • (t^n ⊗ w(n))`. -/
theorem laurentFamilyMap_single (w : Multiplicative ℤ → W) (m : Multiplicative ℤ) (r : R) :
    laurentFamilyMap w (MonoidAlgebra.single m r) = r • ((T m.toAdd : R[T;T⁻¹]) ⊗ₜ[R] w m) := by
  simp [laurentFamilyMap]

/-- If the family `w` is compatible with the translations of the integers through `φ` and a
representation `α` on `W`, then `laurentFamilyMap w` commutes with the action of `π` on `R[ℤ]`
through `φ` and the action on `W[t^{±1}]`. -/
theorem laurentFamilyMap_leftRegular_comp (α : Representation R π W) (w : Multiplicative ℤ → W)
    (hw : ∀ g m, α g (w m) = w (φ g * m)) (g : π) (a : MonoidAlgebra R (Multiplicative ℤ)) :
    laurentFamilyMap w (((Representation.leftRegular R (Multiplicative ℤ)).comp φ) g a) =
      coefficientRep φ α g (laurentFamilyMap w a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single m r =>
    rw [MonoidHom.comp_apply, Representation.ofMulAction_single, laurentFamilyMap_single,
      laurentFamilyMap_single, smul_eq_mul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      coefficientRep_apply_tmul, hw, toAdd_mul, T_add, mul_smul_comm]

/-- A linear map `ℓ : W → W'` carries `laurentFamilyMap w` to `laurentFamilyMap (ℓ ∘ w)`. -/
theorem baseChange_laurentFamilyMap (ℓ : W →ₗ[R] W') (w : Multiplicative ℤ → W)
    (a : MonoidAlgebra R (Multiplicative ℤ)) :
    ℓ.baseChange R[T;T⁻¹] (laurentFamilyMap w a) = laurentFamilyMap (fun m => ℓ (w m)) a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single m r =>
    rw [laurentFamilyMap_single, laurentFamilyMap_single, TensorProduct.smul_tmul',
      TensorProduct.smul_tmul', LinearMap.baseChange_tmul]

/-- A linear map `ℓ : W → W'` that commutes with representations `α` and `α'` of `π` induces a
map `W[t^{±1}] → W'[t^{±1}]` that commutes with the representations twisted by `φ`. -/
theorem baseChange_coefficientRep (α : Representation R π W) (α' : Representation R π W')
    (ℓ : W →ₗ[R] W') (hℓ : ∀ g v, ℓ (α g v) = α' g (ℓ v)) (g : π) (x : R[T;T⁻¹] ⊗[R] W) :
    ℓ.baseChange R[T;T⁻¹] (coefficientRep φ α g x) =
      coefficientRep φ α' g (ℓ.baseChange R[T;T⁻¹] x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul p v =>
    rw [coefficientRep_apply_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      coefficientRep_apply_tmul, hℓ]

end Family

/-- The `R`-linear map `R[ℤ] → R[t^{±1}] ⊗ R`, `n ↦ t^n ⊗ 1`, is bijective. -/
theorem bijective_laurentFamilyMap_one :
    Function.Bijective (laurentFamilyMap (R := R) (fun _ => (1 : R))) := by
  let E : R[T;T⁻¹] ⊗[R] R ≃ₗ[R] MonoidAlgebra R (Multiplicative ℤ) :=
    ((TensorProduct.rid R R[T;T⁻¹]).trans (AddMonoidAlgebra.coeffLinearEquiv R)).trans
      ((Finsupp.domLCongr Multiplicative.ofAdd).trans (MonoidAlgebra.coeffLinearEquiv R).symm)
  have hE : ∀ a, E (laurentFamilyMap (fun _ => (1 : R)) a) = a := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single m r =>
      have hT : (T (Multiplicative.toAdd m) : R[T;T⁻¹]).coeff =
          Finsupp.single (Multiplicative.toAdd m) 1 := rfl
      rw [laurentFamilyMap_single, map_smul]
      simp [E, hT]
  exact ⟨fun a b h => by rw [← hE a, ← hE b, h],
    fun y => ⟨E y, E.injective (hE (E y))⟩⟩

/-- The augmentation `R[X] → R` of the free module on a set `X`: the sum of the coefficients. -/
noncomputable def augmentation (X : Type) : MonoidAlgebra R X →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ : X => (1 : R)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The augmentation of `r · x` is `r`. -/
theorem augmentation_single (X : Type) (x : X) (r : R) :
    augmentation X (MonoidAlgebra.single x r) = r := by
  simp [augmentation]

/-- The augmentation is invariant under the permutation representation of a group acting on
`X`. -/
theorem augmentation_ofMulAction (X : Type) [MulAction π X] (g : π) (v : MonoidAlgebra R X) :
    augmentation X (Representation.ofMulAction R π X g v) =
      Representation.trivial R π R g (augmentation X v) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single x r =>
    rw [Representation.ofMulAction_single, augmentation_single, augmentation_single,
      Representation.trivial_apply]

open CategoryTheory Limits in
/-- **The untwisted complex is a retract of the complex of the cosets of the kernel.**  Let
`φ : π → ℤ` be a homomorphism and `L` a simplicial set with an action of `π`.  If the chains of
`L` twisted by `R[π/ker φ][t^{±1}]` are exact in degree `i`, then so are the chains twisted by
`R[t^{±1}]`, on which `π` acts through the powers `t^{φ(g)}`: over `R`, the module `R[t^{±1}]`
is the free module on the integers with `π` acting by translations through `φ`, and the
augmentation `R[π/ker φ][t^{±1}] → R[t^{±1}]` has a section that commutes with the actions,
`t^n ↦ t^n ⊗ θ(n)` for a map `θ : ℤ → π/ker φ` with `θ(n + φ(g)) = g • θ(n)`. -/
theorem isZero_homology_twistedChains_trivial (L : SimplicialObject (Action Type π)) (i : ℕ)
    (h : IsZero ((Rep.twistedChains (Rep.of (coefficientRep φ
      (Representation.ofMulAction R π (π ⧸ φ.ker)))) L).homology i)) :
    IsZero ((Rep.twistedChains (Rep.of (coefficientRep φ
      (Representation.trivial R π R))) L).homology i) := by
  obtain ⟨θ, hθ⟩ := φ.exists_map_quotient_ker_smul
  let Z : Rep.{0} R π := Rep.of ((Representation.leftRegular R (Multiplicative ℤ)).comp φ)
  let A : Rep.{0} R[T;T⁻¹] π := Rep.of (coefficientRep φ (Representation.trivial R π R))
  let B : Rep.{0} R[T;T⁻¹] π :=
    Rep.of (coefficientRep φ (Representation.ofMulAction R π (π ⧸ φ.ker)))
  let j : Z →ₛₗ[algebraMap R R[T;T⁻¹]] A :=
    (laurentFamilyMap (fun _ => (1 : R))).toAlgebraMapSemilinear
  let i' : Z →ₛₗ[algebraMap R R[T;T⁻¹]] B :=
    (laurentFamilyMap (fun m => MonoidAlgebra.single (θ m) (1 : R))).toAlgebraMapSemilinear
  let r : B →ₗ[R[T;T⁻¹]] A := (augmentation (π ⧸ φ.ker)).baseChange R[T;T⁻¹]
  have hj : ∀ (g : π) (a : Z), j (Z.ρ g a) = A.ρ g (j a) := fun g a =>
    laurentFamilyMap_leftRegular_comp φ (Representation.trivial R π R) _ (fun _ _ => rfl) g a
  have hi : ∀ (g : π) (a : Z), i' (Z.ρ g a) = B.ρ g (i' a) := fun g a =>
    laurentFamilyMap_leftRegular_comp φ (Representation.ofMulAction R π (π ⧸ φ.ker)) _
      (fun g m => by rw [Representation.ofMulAction_single, hθ]) g a
  have hr : ∀ (g : π) (b : B), r (B.ρ g b) = A.ρ g (r b) := fun g b =>
    baseChange_coefficientRep φ (Representation.ofMulAction R π (π ⧸ φ.ker))
      (Representation.trivial R π R) (augmentation (π ⧸ φ.ker))
      (augmentation_ofMulAction (π ⧸ φ.ker)) g b
  have hri : ∀ a : Z, r (i' a) = j a := fun a => by
    show (augmentation (π ⧸ φ.ker)).baseChange R[T;T⁻¹]
        (laurentFamilyMap (fun m => MonoidAlgebra.single (θ m) (1 : R)) a) =
      laurentFamilyMap (fun _ => (1 : R)) a
    rw [baseChange_laurentFamilyMap]
    simp only [augmentation_single]
  exact HomologicalComplex.isZero_homology_of_retract (Rep.twistedChains Z L)
    (Rep.twistedChains A L) (Rep.twistedChains B L)
    (fun n => (Rep.twistedChainsMapₛₗ Z A j hj L n).toAddMonoidHom)
    (fun n => (Rep.twistedChainsMapₛₗ Z B i' hi L n).toAddMonoidHom)
    (fun n => (Rep.twistedChainsMapₛₗ B A r hr L n).toAddMonoidHom)
    (fun n => Rep.bijective_twistedChainsMapₛₗ Z A j hj L bijective_laurentFamilyMap_one n)
    (fun a b x => Rep.twistedChainsMapₛₗ_d Z A j hj L a b x)
    (fun a b x => Rep.twistedChainsMapₛₗ_d Z B i' hi L a b x)
    (fun a b x => Rep.twistedChainsMapₛₗ_d B A r hr L a b x)
    (fun n x => Rep.twistedChainsMapₛₗ_twistedChainsMapₛₗ Z B i' hi L A r hr j hj hri n x) i h

end TwistedAlexanderB
