/-
Twisted chains of a simplicial set with a group action under a semilinear change of the
coefficients, and the rationalisation of the twisted Alexander modules of a space.
-/
import Canon.Lemmas.TwistedAlexander.Rational
import Canon.Lemmas.TwistedAlexander.TrivialGroup

/-!
# Twisted homology of a space with rational coefficients

Let `ι : k → k'` be a homomorphism of commutative rings, `A` and `A'` representations of a group
`G` over `k` and over `k'`, and `f : A → A'` a map, semilinear over `ι`, that commutes with the
actions.  For a simplicial `G`-set `L` the maps `⟦a ⊗ x⟧ ↦ ⟦f a ⊗ x⟧` form a map from the
chains of `L` twisted by `A` to the chains twisted by `A'` (`Rep.twistedChainsMapₛₗ`), and so
induce maps on homology (`Rep.twistedHomologyMapₛₗ`).

If `ι` and `f` are *rationalisations* (onto up to non-zero integer factors, with kernels
consisting of elements killed by a non-zero integer), then so is the map on homology
(`Rep.exists_zsmul_eq_twistedHomologyMapₛₗ`,
`Rep.exists_zsmul_eq_zero_of_twistedHomologyMapₛₗ_eq_zero`).

For the lifted singular simplices of a pointed space `(N, x₀)`, the inclusion of `ℤ[t^{±1}]`
into `ℚ[t^{±1}]` and a rationalisation `V → V'` of the coefficients, this is the statement that
the twisted Alexander modules of `N` over `ℚ[t^{±1}]` are the rationalisations of those over
`ℤ[t^{±1}]`, in every degree (`TwistedAlexanderB.exists_semilinearMap_module_space`); the
permutation modules `ℤ[X] → ℚ[X]` of a set `X` with an action of the fundamental group are an
instance (`TwistedAlexanderB.exists_semilinearMap_module_space_ofMulAction`).  The same
statements for the homology of a group are in `Canon.Lemmas.TwistedAlexander.Rational`.
-/

universe u

open CategoryTheory Simplicial Opposite TensorProduct

namespace Representation.Coinvariants

variable {k k' G V V' : Type*} [CommRing k] [CommRing k'] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup V'] [Module k' V'] {ι : k →+* k'} (ρ : Representation k G V)
  (ρ' : Representation k' G V') (F : V →ₛₗ[ι] V') (hF : ∀ g v, F (ρ g v) = ρ' g (F v))

include hF in
/-- A semilinear map that commutes with the actions sends the relations of the coinvariants to
relations. -/
theorem ker_le_comap : ker ρ ≤ (ker ρ').comap F := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨g, v⟩, rfl⟩
  change F (ρ g v - v) ∈ ker ρ'
  rw [map_sub, hF]
  exact sub_mem_ker g (F v)

/-- The map on coinvariants induced by a semilinear map, over two rings, that commutes with the
actions. -/
noncomputable def mapₛₗ : ρ.Coinvariants →ₛₗ[ι] ρ'.Coinvariants :=
  Submodule.mapQ (ker ρ) (ker ρ') F (ker_le_comap ρ ρ' F hF)

/-- The map `mapₛₗ` sends the class of `v` to the class of its image. -/
theorem mapₛₗ_mk (v : V) : mapₛₗ ρ ρ' F hF (mk ρ v) = mk ρ' (F v) :=
  rfl

/-- If a semilinear map is onto up to non-zero integer factors, so is the induced map on
coinvariants. -/
theorem exists_zsmul_eq_mapₛₗ (hs : ∀ y : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ x : V, n • y = F x)
    (y : ρ'.Coinvariants) : ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = mapₛₗ ρ ρ' F hF x := by
  obtain ⟨y, rfl⟩ := mk_surjective ρ' y
  obtain ⟨n, hn, x, hx⟩ := hs y
  exact ⟨n, hn, mk ρ x, by rw [mapₛₗ_mk, ← hx, map_zsmul]⟩

include hF in
/-- If a semilinear map over `ι` is onto up to non-zero integer factors and so is `ι`, then
every relation of the coinvariants of the target has a non-zero integer multiple that is the
image of a relation. -/
theorem exists_zsmul_eq_of_mem_ker (hι : ∀ c' : k', ∃ n : ℤ, n ≠ 0 ∧ ∃ c : k, n • c' = ι c)
    (hs : ∀ y : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ x : V, n • y = F x) {y : V'} (hy : y ∈ ker ρ') :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x ∈ ker ρ, n • y = F x := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨g, w⟩, rfl⟩ := hy
    obtain ⟨n, hn, x, hx⟩ := hs w
    refine ⟨n, hn, ρ g x - x, sub_mem_ker g x, ?_⟩
    change n • (ρ' g w - w) = F (ρ g x - x)
    rw [map_sub, hF, ← hx, smul_sub, map_zsmul]
  | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨n₁, hn₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨n₂, hn₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨n₁ * n₂, mul_ne_zero hn₁ hn₂, n₂ • x₁ + n₁ • x₂,
      add_mem (zsmul_mem hx₁ _) (zsmul_mem hx₂ _), ?_⟩
    rw [map_add, map_zsmul, map_zsmul, ← e₁, ← e₂, smul_add, smul_smul, smul_smul,
      mul_comm n₂ n₁]
  | smul c' y _ h =>
    obtain ⟨n, hn, x, hx, e⟩ := h
    obtain ⟨m, hm, c, hc⟩ := hι c'
    refine ⟨m * n, mul_ne_zero hm hn, c • x, Submodule.smul_mem _ c hx, ?_⟩
    rw [F.map_smulₛₗ, ← e, ← hc, mul_smul, smul_assoc, smul_comm n c' y]

/-- If a semilinear map over `ι` is onto up to non-zero integer factors, so is `ι`, and the
kernel of the map consists of elements killed by a non-zero integer, then so does the kernel of
the induced map on coinvariants. -/
theorem exists_zsmul_eq_zero_of_mapₛₗ_eq_zero
    (hι : ∀ c' : k', ∃ n : ℤ, n ≠ 0 ∧ ∃ c : k, n • c' = ι c)
    (hs : ∀ y : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ x : V, n • y = F x)
    (hk : ∀ x : V, F x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0) (x : ρ.Coinvariants)
    (hx : mapₛₗ ρ ρ' F hF x = 0) : ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective ρ x
  rw [mapₛₗ_mk, mk_eq_zero] at hx
  obtain ⟨n, hn, y, hy, e⟩ := exists_zsmul_eq_of_mem_ker ρ ρ' F hF hι hs hx
  have h0 : F (n • x - y) = 0 := by rw [map_sub, map_zsmul, e, sub_self]
  obtain ⟨m, hm, hm0⟩ := hk _ h0
  refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
  rw [smul_sub, sub_eq_zero, smul_smul] at hm0
  rw [← map_zsmul, mk_eq_zero, hm0]
  exact zsmul_mem hy m

end Representation.Coinvariants

namespace Rep

variable {G : Type u} [Group G] {k k' : Type u} [CommRing k] [CommRing k'] {ι : k →+* k'}
  (A : Rep.{u} k G) (A' : Rep.{u} k' G) (f : A →ₛₗ[ι] A')
  (hf : ∀ (g : G) (a : A), f (A.ρ g a) = A'.ρ g (f a))

open Classical in
/-- The module `A ⊗ k[S]` as the module of finitely supported families in `A` indexed by `S`:
`a ⊗ s` is the family with the value `a` at `s`. -/
noncomputable def tensorLinearizationEquiv (S : Type u) :
    A.V ⊗[k] MonoidAlgebra k S ≃ₗ[k] (S →₀ A.V) :=
  (TensorProduct.congr (LinearEquiv.refl k A.V) (MonoidAlgebra.coeffLinearEquiv k)).trans
    (TensorProduct.finsuppScalarRight k k A.V S)

open Classical in
/-- In coordinates, `a ⊗ r s` is the family with the value `r • a` at `s`. -/
theorem tensorLinearizationEquiv_tmul_single (S : Type u) (a : A.V) (s : S) (r : k) :
    tensorLinearizationEquiv A S (a ⊗ₜ[k] MonoidAlgebra.single s r) = Finsupp.single s (r • a) := by
  unfold tensorLinearizationEquiv
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  change TensorProduct.finsuppScalarRight k k A.V S (a ⊗ₜ[k] Finsupp.single s r) = _
  rw [TensorProduct.finsuppScalarRight_apply_tmul, Finsupp.sum_single_index (by simp)]

/-- The map `A ⊗ k[S] → A' ⊗ k'[S]`, `a ⊗ s ↦ f a ⊗ s`, induced by a semilinear map `f` from
`A` to `A'`. -/
noncomputable def tensorLinearizationMapₛₗ (S : Type u) :
    A.V ⊗[k] MonoidAlgebra k S →ₛₗ[ι] A'.V ⊗[k'] MonoidAlgebra k' S :=
  ((tensorLinearizationEquiv A' S).symm.toLinearMap.comp (Finsupp.mapRange.linearMap f)).comp
    (tensorLinearizationEquiv A S).toLinearMap

/-- In coordinates, the map `tensorLinearizationMapₛₗ` applies `f` to every coefficient. -/
theorem tensorLinearizationEquiv_tensorLinearizationMapₛₗ (S : Type u)
    (x : A.V ⊗[k] MonoidAlgebra k S) :
    tensorLinearizationEquiv A' S (tensorLinearizationMapₛₗ A A' f S x) =
      Finsupp.mapRange.linearMap f (tensorLinearizationEquiv A S x) :=
  (tensorLinearizationEquiv A' S).apply_symm_apply _

/-- The map `tensorLinearizationMapₛₗ` sends `a ⊗ s` to `f a ⊗ s`. -/
theorem tensorLinearizationMapₛₗ_tmul_single (S : Type u) (a : A.V) (s : S) (r : k) :
    tensorLinearizationMapₛₗ A A' f S (a ⊗ₜ[k] MonoidAlgebra.single s r) =
      f a ⊗ₜ[k'] MonoidAlgebra.single s (ι r) := by
  apply (tensorLinearizationEquiv A' S).injective
  rw [tensorLinearizationEquiv_tensorLinearizationMapₛₗ, tensorLinearizationEquiv_tmul_single,
    tensorLinearizationEquiv_tmul_single, Finsupp.mapRange.linearMap_apply,
    Finsupp.mapRange_single, f.map_smulₛₗ]

include hf in
/-- The map `tensorLinearizationMapₛₗ` commutes with the diagonal actions. -/
theorem tensorLinearizationMapₛₗ_tprod (S : Action (Type u) G) (g : G)
    (x : A.V ⊗[k] MonoidAlgebra k S.V) :
    tensorLinearizationMapₛₗ A A' f S.V ((A.ρ.tprod (Representation.linearize k G S)) g x) =
      (A'.ρ.tprod (Representation.linearize k' G S)) g
        (tensorLinearizationMapₛₗ A A' f S.V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul a b =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, hx, hy, map_add, map_add]
    | single s r =>
      have h1 : Representation.linearize k G S g (MonoidAlgebra.single s r) =
          MonoidAlgebra.single (S.ρ g s) r := MonoidAlgebra.mapDomainLinearMap_single ..
      have h2 : Representation.linearize k' G S g (MonoidAlgebra.single s (ι r)) =
          MonoidAlgebra.single (S.ρ g s) (ι r) := MonoidAlgebra.mapDomainLinearMap_single ..
      change tensorLinearizationMapₛₗ A A' f S.V (A.ρ g a ⊗ₜ[k]
          Representation.linearize k G S g (MonoidAlgebra.single s r)) =
        (A'.ρ.tprod (Representation.linearize k' G S)) g
          (tensorLinearizationMapₛₗ A A' f S.V (a ⊗ₜ[k] MonoidAlgebra.single s r))
      rw [h1, tensorLinearizationMapₛₗ_tmul_single, tensorLinearizationMapₛₗ_tmul_single, hf]
      change _ = A'.ρ g (f a) ⊗ₜ[k']
        Representation.linearize k' G S g (MonoidAlgebra.single s (ι r))
      rw [h2]

/-- If `f` is onto up to non-zero integer factors, so is `a ⊗ s ↦ f a ⊗ s`. -/
theorem exists_zsmul_eq_tensorLinearizationMapₛₗ
    (hs : ∀ b : A', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a) (S : Type u)
    (y : A'.V ⊗[k'] MonoidAlgebra k' S) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = tensorLinearizationMapₛₗ A A' f S x := by
  obtain ⟨n, hn, u, hu⟩ := Finsupp.exists_zsmul_eq_mapRange f hs (tensorLinearizationEquiv A' S y)
  refine ⟨n, hn, (tensorLinearizationEquiv A S).symm u,
    (tensorLinearizationEquiv A' S).injective ?_⟩
  rw [map_zsmul, hu, tensorLinearizationEquiv_tensorLinearizationMapₛₗ,
    LinearEquiv.apply_symm_apply]
  rfl

/-- If the kernel of `f` consists of elements killed by a non-zero integer, so does the kernel
of `a ⊗ s ↦ f a ⊗ s`. -/
theorem exists_zsmul_eq_zero_of_tensorLinearizationMapₛₗ_eq_zero
    (hk : ∀ a : A, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (S : Type u)
    (x : A.V ⊗[k] MonoidAlgebra k S) (hx : tensorLinearizationMapₛₗ A A' f S x = 0) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  have h1 := tensorLinearizationEquiv_tensorLinearizationMapₛₗ A A' f S x
  rw [hx, map_zero] at h1
  obtain ⟨n, hn, h⟩ := Finsupp.exists_zsmul_eq_zero_of_mapRange_eq_zero f hk _ h1.symm
  refine ⟨n, hn, (tensorLinearizationEquiv A S).injective ?_⟩
  rw [map_zsmul, h, map_zero]

/-- The map `(A ⊗ k[S])_G → (A' ⊗ k'[S])_G`, `⟦a ⊗ s⟧ ↦ ⟦f a ⊗ s⟧`, induced by a semilinear map
`f` from `A` to `A'` that commutes with the actions. -/
noncomputable def coinvariantsTensorLinearizationMapₛₗ (S : Action (Type u) G) :
    (A.ρ.tprod (Representation.linearize k G S)).Coinvariants →ₛₗ[ι]
      (A'.ρ.tprod (Representation.linearize k' G S)).Coinvariants :=
  Representation.Coinvariants.mapₛₗ _ _ (tensorLinearizationMapₛₗ A A' f S.V)
    (tensorLinearizationMapₛₗ_tprod A A' f hf S)

/-- The map `coinvariantsTensorLinearizationMapₛₗ` on the class of `a ⊗ s`. -/
theorem coinvariantsTensorLinearizationMapₛₗ_mk (S : Action (Type u) G) (a : A.V) (s : S.V) :
    coinvariantsTensorLinearizationMapₛₗ A A' f hf S
        (Representation.Coinvariants.mk _ (a ⊗ₜ[k] MonoidAlgebra.single s 1)) =
      Representation.Coinvariants.mk _ (f a ⊗ₜ[k'] MonoidAlgebra.single s 1) := by
  unfold coinvariantsTensorLinearizationMapₛₗ
  rw [Representation.Coinvariants.mapₛₗ_mk, tensorLinearizationMapₛₗ_tmul_single, map_one]

/-- Additive maps out of `(A ⊗ k[S])_G` are equal when they agree on the classes of the
`a ⊗ s`. -/
theorem coinvariantsTensorLinearization_addHom_ext (S : Action (Type u) G) {M : Type*}
    [AddCommGroup M] {P Q : (A.ρ.tprod (Representation.linearize k G S)).Coinvariants →+ M}
    (h : ∀ (a : A.V) (s : S.V),
      P (Representation.Coinvariants.mk _ (a ⊗ₜ[k] MonoidAlgebra.single s (1 : k))) =
        Q (Representation.Coinvariants.mk _ (a ⊗ₜ[k] MonoidAlgebra.single s (1 : k)))) :
    P = Q := by
  ext x
  obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ x
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | tmul a b =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
    | add b c hb hc => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hb, hc]
    | single s r =>
      have e : a ⊗ₜ[k] MonoidAlgebra.single s r =
          (r • a) ⊗ₜ[k] MonoidAlgebra.single s (1 : k) := by
        rw [TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact h (r • a) s

variable (L : SimplicialObject (Action (Type u) G))

/-- The component in degree `n` of the map from the chains of `L` twisted by `A` to the chains
twisted by `A'` induced by a semilinear map `f` from `A` to `A'` that commutes with the
actions. -/
noncomputable def twistedChainsMapₛₗ (n : ℕ) :
    (twistedChains A L).X n →ₛₗ[ι] (twistedChains A' L).X n :=
  coinvariantsTensorLinearizationMapₛₗ A A' f hf (L.obj (op ⦋n⦌))

/-- On the class of `a ⊗ x` the map `twistedChainsMapₛₗ` is `⟦a ⊗ x⟧ ↦ ⟦f a ⊗ x⟧`. -/
theorem twistedChainsMapₛₗ_ι (n : ℕ) (x : (L.obj (op ⦋n⦌)).V) (a : A.V) :
    twistedChainsMapₛₗ A A' f hf L n ((twistedChainsι A L n x).hom a) =
      (twistedChainsι A' L n x).hom (f a) :=
  coinvariantsTensorLinearizationMapₛₗ_mk A A' f hf (L.obj (op ⦋n⦌)) a x

/-- The maps `twistedChainsMapₛₗ` commute with the differentials. -/
theorem twistedChainsMapₛₗ_d (i j : ℕ) (x : (twistedChains A L).X i) :
    twistedChainsMapₛₗ A A' f hf L j (((twistedChains A L).d i j).hom x) =
      ((twistedChains A' L).d i j).hom (twistedChainsMapₛₗ A A' f hf L i x) := by
  by_cases h : i = j + 1
  · subst h
    have key : ((twistedChainsMapₛₗ A A' f hf L j).toAddMonoidHom.comp
          ((twistedChains A L).d (j + 1) j).hom.toAddMonoidHom :
          (A.ρ.tprod (Representation.linearize k G (L.obj (op ⦋j + 1⦌)))).Coinvariants →+ _) =
        ((twistedChains A' L).d (j + 1) j).hom.toAddMonoidHom.comp
          (twistedChainsMapₛₗ A A' f hf L (j + 1)).toAddMonoidHom := by
      refine coinvariantsTensorLinearization_addHom_ext A (L.obj (op ⦋j + 1⦌)) (fun a s => ?_)
      have h1 := congrArg (fun m : ModuleCat.of k A.V ⟶ (twistedChains A L).X j => m.hom a)
        (twistedChainsι_d A L j s)
      have h2 := congrArg (fun m : ModuleCat.of k' A'.V ⟶ (twistedChains A' L).X j =>
        m.hom (f a)) (twistedChainsι_d A' L j s)
      change twistedChainsMapₛₗ A A' f hf L j
          ((twistedChainsι A L (j + 1) s ≫ (twistedChains A L).d (j + 1) j).hom a) =
        ((twistedChains A' L).d (j + 1) j).hom
          (twistedChainsMapₛₗ A A' f hf L (j + 1) ((twistedChainsι A L (j + 1) s).hom a))
      rw [twistedChainsMapₛₗ_ι]
      change _ = (twistedChainsι A' L (j + 1) s ≫ (twistedChains A' L).d (j + 1) j).hom (f a)
      rw [h1, h2]
      simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
        LinearMap.smul_apply, map_sum, map_zsmul]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (twistedChainsMapₛₗ_ι A A' f hf L j _ a)
    exact DFunLike.congr_fun key x
  · rw [(twistedChains A L).shape i j (fun h' => h h'.symm),
      (twistedChains A' L).shape i j (fun h' => h h'.symm)]
    simp

/-- If `f` is onto up to non-zero integer factors, so is `twistedChainsMapₛₗ` in every
degree. -/
theorem exists_zsmul_eq_twistedChainsMapₛₗ
    (hs : ∀ b : A', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a) (n : ℕ)
    (y : (twistedChains A' L).X n) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ x, m • y = twistedChainsMapₛₗ A A' f hf L n x :=
  Representation.Coinvariants.exists_zsmul_eq_mapₛₗ _ _
    (tensorLinearizationMapₛₗ A A' f (L.obj (op ⦋n⦌)).V)
    (tensorLinearizationMapₛₗ_tprod A A' f hf (L.obj (op ⦋n⦌)))
    (exists_zsmul_eq_tensorLinearizationMapₛₗ A A' f hs _) y

/-- If `ι` and `f` are onto up to non-zero integer factors and the kernel of `f` consists of
elements killed by a non-zero integer, then so does the kernel of `twistedChainsMapₛₗ` in every
degree. -/
theorem exists_zsmul_eq_zero_of_twistedChainsMapₛₗ_eq_zero
    (hι : ∀ c' : k', ∃ n : ℤ, n ≠ 0 ∧ ∃ c : k, n • c' = ι c)
    (hs : ∀ b : A', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a)
    (hk : ∀ a : A, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (n : ℕ)
    (x : (twistedChains A L).X n) (hx : twistedChainsMapₛₗ A A' f hf L n x = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x = 0 :=
  Representation.Coinvariants.exists_zsmul_eq_zero_of_mapₛₗ_eq_zero _ _
    (tensorLinearizationMapₛₗ A A' f (L.obj (op ⦋n⦌)).V)
    (tensorLinearizationMapₛₗ_tprod A A' f hf (L.obj (op ⦋n⦌))) hι
    (exists_zsmul_eq_tensorLinearizationMapₛₗ A A' f hs _)
    (exists_zsmul_eq_zero_of_tensorLinearizationMapₛₗ_eq_zero A A' f hk _) x hx

/-- The map on the homology of the twisted chains of `L` induced by a semilinear map `f` of the
coefficients, over two rings, that commutes with the actions. -/
noncomputable def twistedHomologyMapₛₗ (n : ℕ) :
    (twistedChains A L).homology n →ₛₗ[ι] (twistedChains A' L).homology n :=
  ShortComplex.moduleCatHomologyMapₛₗ ((twistedChains A L).sc n) ((twistedChains A' L).sc n)
    (twistedChainsMapₛₗ A A' f hf L _) (twistedChainsMapₛₗ A A' f hf L _)
    (twistedChainsMapₛₗ A A' f hf L _) (twistedChainsMapₛₗ_d A A' f hf L _ _)
    (twistedChainsMapₛₗ_d A A' f hf L _ _)

/-- **Twisted homology commutes with rationalisation, surjectivity.** If `ι` and `f` are onto up
to non-zero integer factors and the kernel of `f` consists of elements killed by a non-zero
integer, then every class in the homology twisted by `A'` has a non-zero integer multiple that
comes from the homology twisted by `A`. -/
theorem exists_zsmul_eq_twistedHomologyMapₛₗ
    (hι : ∀ c' : k', ∃ n : ℤ, n ≠ 0 ∧ ∃ c : k, n • c' = ι c)
    (hs : ∀ b : A', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a)
    (hk : ∀ a : A, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (n : ℕ)
    (y : (twistedChains A' L).homology n) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ x, m • y = twistedHomologyMapₛₗ A A' f hf L n x :=
  ShortComplex.exists_zsmul_eq_moduleCatHomologyMapₛₗ _ _ _ _ _ _ _
    (exists_zsmul_eq_twistedChainsMapₛₗ A A' f hf L hs _)
    (exists_zsmul_eq_zero_of_twistedChainsMapₛₗ_eq_zero A A' f hf L hι hs hk _) y

/-- **Twisted homology commutes with rationalisation, injectivity.** Under the same hypotheses,
a class in the homology twisted by `A` that dies in the homology twisted by `A'` is killed by a
non-zero integer. -/
theorem exists_zsmul_eq_zero_of_twistedHomologyMapₛₗ_eq_zero
    (hι : ∀ c' : k', ∃ n : ℤ, n ≠ 0 ∧ ∃ c : k, n • c' = ι c)
    (hs : ∀ b : A', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, n • b = f a)
    (hk : ∀ a : A, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (n : ℕ)
    (x : (twistedChains A L).homology n) (hx : twistedHomologyMapₛₗ A A' f hf L n x = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x = 0 :=
  ShortComplex.exists_zsmul_eq_zero_of_moduleCatHomologyMapₛₗ_eq_zero _ _ _ _ _ _ _
    (exists_zsmul_eq_twistedChainsMapₛₗ A A' f hf L hs _)
    (exists_zsmul_eq_zero_of_twistedChainsMapₛₗ_eq_zero A A' f hf L hι hs hk _) x hx

end Rep

open scoped LaurentPolynomial

namespace LaurentPolynomial

/-- Every rational Laurent polynomial has a non-zero integer multiple that is integral. -/
theorem exists_zsmul_eq_mapRingHom (a : ℚ[T;T⁻¹]) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ x : ℤ[T;T⁻¹],
      n • a = AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) x := by
  obtain ⟨n, hn, x, hx⟩ := exists_int_mul_eq_mapRingHom a
  refine ⟨n, hn, x, ?_⟩
  have hC : (C (n : ℚ) : ℚ[T;T⁻¹]) = (n : ℚ[T;T⁻¹]) := by simp
  rw [← hx, hC, zsmul_eq_mul]

end LaurentPolynomial

namespace TwistedAlexanderB

variable {N : Type} [TopologicalSpace N] {x₀ : N} {V V' : Type} [AddCommGroup V]
  [AddCommGroup V'] [Module ℚ V'] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
  (ρ : Representation ℤ (FundamentalGroup N x₀) V)
  (ρ' : Representation ℚ (FundamentalGroup N x₀) V') (f : V →+ V')

/-- The case of `TwistedAlexanderB.exists_semilinearMap_module_space` in which the abelian group
`V` carries its own structure of a module over the integers. -/
theorem exists_semilinearMap_module_space_aux
    (hf : ∀ (g : FundamentalGroup N x₀) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, n • b = f a)
    (hk : ∀ a : V, f a = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • a = 0) (i : ℕ) :
    ∃ j : TwistedAlexanderB.module φ ρ i →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)]
        TwistedAlexanderB.module φ ρ' i,
      (∀ y, ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = j x) ∧ ∀ x, j x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 :=
  ⟨Rep.twistedHomologyMapₛₗ (Rep.of (coefficientRep φ ρ)) (Rep.of (coefficientRep φ ρ'))
      (rationalTensorMap f) (rationalTensorMap_coefficientRep φ ρ ρ' f hf)
      (AlgebraicTopology.liftedSimplicesAction N x₀) i,
    Rep.exists_zsmul_eq_twistedHomologyMapₛₗ _ _ _ _ _
      LaurentPolynomial.exists_zsmul_eq_mapRingHom (exists_zsmul_eq_rationalTensorMap f hs)
      (exists_zsmul_eq_zero_of_rationalTensorMap_eq_zero f hk) i,
    Rep.exists_zsmul_eq_zero_of_twistedHomologyMapₛₗ_eq_zero _ _ _ _ _
      LaurentPolynomial.exists_zsmul_eq_mapRingHom (exists_zsmul_eq_rationalTensorMap f hs)
      (exists_zsmul_eq_zero_of_rationalTensorMap_eq_zero f hk) i⟩

/-- **Twisted homology of a space commutes with rationalisation.**  Let `ρ` be a representation
of the fundamental group of `N` on an abelian group `V`, `ρ'` a representation on a rational
vector space `V'`, and `f : V → V'` an additive map that commutes with the actions, is onto up
to non-zero integer factors and whose kernel consists of elements of finite order (so `V'` is
`V ⊗ ℚ`).  Then in every degree there is a map from the twisted Alexander module of
`(N, φ, ρ)` to that of `(N, φ, ρ')`, semilinear over the inclusion of `ℤ[t^{±1}]` into
`ℚ[t^{±1}]`, onto up to non-zero integer factors and with kernel consisting of elements killed
by a non-zero integer. -/
theorem exists_semilinearMap_module_space {N : Type} [TopologicalSpace N] {x₀ : N}
    {V V' : Type} [AddCommGroup V] [Module ℤ V] [AddCommGroup V'] [Module ℚ V']
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (ρ : Representation ℤ (FundamentalGroup N x₀) V)
    (ρ' : Representation ℚ (FundamentalGroup N x₀) V') (f : V →+ V')
    (hf : ∀ (g : FundamentalGroup N x₀) (v : V), f (ρ g v) = ρ' g (f v))
    (hs : ∀ b : V', ∃ n : ℤ, n ≠ 0 ∧ ∃ a : V, (n : ℚ) • b = f a)
    (hk : ∀ a : V, f a = 0 → IsOfFinAddOrder a) (i : ℕ) :
    ∃ j : TwistedAlexanderB.module φ ρ i →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)]
        TwistedAlexanderB.module φ ρ' i,
      (∀ y, ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = j x) ∧ ∀ x, j x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 := by
  obtain rfl : ‹Module ℤ V› = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  refine exists_semilinearMap_module_space_aux φ ρ ρ' f hf (fun b => ?_) (fun a ha => ?_) i
  · obtain ⟨n, hn, a, ha⟩ := hs b
    exact ⟨n, hn, a, by rw [← ha, Int.cast_smul_eq_zsmul]⟩
  · obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hk a ha)
    exact ⟨n, Int.natCast_ne_zero.mpr hn.ne', by rw [natCast_zsmul, h]⟩

/-- The map `ℤ[X] → ℚ[X]` commutes with the permutation representations of a group acting on
`X`. -/
theorem map_intCast_ofMulAction {π : Type*} [Group π] (X : Type*) [MulAction π X] (g : π)
    (v : MonoidAlgebra ℤ X) :
    MonoidAlgebra.map (Int.castAddHom ℚ) (Representation.ofMulAction ℤ π X g v) =
      Representation.ofMulAction ℚ π X g (MonoidAlgebra.map (Int.castAddHom ℚ) v) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, MonoidAlgebra.map_add, hx, hy, MonoidAlgebra.map_add, map_add]
  | single x r =>
    rw [Representation.ofMulAction_single, MonoidAlgebra.map_single, MonoidAlgebra.map_single,
      Representation.ofMulAction_single]

/-- Every element of `ℚ[X]` has a non-zero integer multiple with integer coefficients. -/
theorem exists_intCast_smul_eq_map_intCast (X : Type*) (b : MonoidAlgebra ℚ X) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ a : MonoidAlgebra ℤ X,
      (n : ℚ) • b = MonoidAlgebra.map (Int.castAddHom ℚ) a := by
  obtain ⟨n, hn, u, hu⟩ := Finsupp.exists_zsmul_eq_mapRange (Int.castAddHom ℚ)
    (fun q : ℚ => ⟨q.den, Int.natCast_ne_zero.mpr q.den_ne_zero, q.num, by
      rw [zsmul_eq_mul, Int.coe_castAddHom, Int.cast_natCast, mul_comm, Rat.mul_den_eq_num]⟩)
    b.coeff
  refine ⟨n, hn, MonoidAlgebra.ofCoeff u, MonoidAlgebra.coeff_injective ?_⟩
  rw [Int.cast_smul_eq_zsmul]
  exact hu

/-- **Permutation modules, for spaces.**  For a set `X` with an action of the fundamental group
of `N`, the twisted Alexander modules of `N` with coefficients in `ℚ[X]` are the
rationalisations of those with coefficients in `ℤ[X]`: in every degree there is a map between
them, semilinear over the inclusion of `ℤ[t^{±1}]` into `ℚ[t^{±1}]`, onto up to non-zero integer
factors and with kernel consisting of elements killed by a non-zero integer. -/
theorem exists_semilinearMap_module_space_ofMulAction {N : Type} [TopologicalSpace N] {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (X : Type)
    [MulAction (FundamentalGroup N x₀) X] (i : ℕ) :
    ∃ j : TwistedAlexanderB.module φ (Representation.ofMulAction ℤ (FundamentalGroup N x₀) X) i
        →ₛₗ[AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)]
        TwistedAlexanderB.module φ (Representation.ofMulAction ℚ (FundamentalGroup N x₀) X) i,
      (∀ y, ∃ n : ℤ, n ≠ 0 ∧ ∃ x, n • y = j x) ∧ ∀ x, j x = 0 → ∃ n : ℤ, n ≠ 0 ∧ n • x = 0 :=
  exists_semilinearMap_module_space φ _ _
    (AddMonoidHom.mk' (MonoidAlgebra.map (Int.castAddHom ℚ)) (MonoidAlgebra.map_add _))
    (map_intCast_ofMulAction X) (exists_intCast_smul_eq_map_intCast X)
    (fun a ha => by
      rw [MonoidAlgebra.map_injective (Int.castAddHom ℚ) Int.cast_injective
        (ha.trans (MonoidAlgebra.map_zero _).symm)]
      exact IsOfFinAddOrder.zero) i

end TwistedAlexanderB
