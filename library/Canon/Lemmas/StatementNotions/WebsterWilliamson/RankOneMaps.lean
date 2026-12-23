import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologyExact
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RankOneSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.AdicMaps

/-!
# Maps from constant Weil sheaves of rank one

The maps from a constant Weil sheaf of rank one to the shifts of a complex have exact sequences with
the hypercohomology groups of the complex over the algebraic closure.

## Main result

* `WebsterWilliamson.Weil.exists_exact_rankOneSheaf`
-/

open CategoryTheory Idempotents TensorProduct

noncomputable section

namespace WebsterWilliamson.Weil

theorem baseChange_sub_smul {R A V : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup V]
    [Module R V] (φ : Module.End R V) (u : R) :
    LinearMap.baseChange A (φ - u • 1) =
      LinearMap.baseChange A φ - algebraMap R A u • (1 : Module.End A (A ⊗[R] V)) :=
  AlgebraTensorModule.ext fun a v ↦ (tmul_sub a (φ v) (u • v)).trans
    (congrArg (a ⊗ₜ[R] φ v - ·) ((tmul_smul u a v).trans (algebraMap_smul A u (a ⊗ₜ[R] v)).symm))

theorem sub_smul_comp {A V W : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W]
    [Module A W] {φ : Module.End A V} {ψ : Module.End A W} {e : V →ₗ[A] W}
    (h : ψ ∘ₗ e = e ∘ₗ φ) (u : A) : (ψ - u • 1) ∘ₗ e = e ∘ₗ (φ - u • 1) :=
  LinearMap.ext fun x ↦ (congrArg₂ (· - ·) congr($h x) (map_smul e u x).symm).trans
    (map_sub e _ _).symm

/-- Exact sequences with endomorphisms remain exact after a flat extension of scalars. -/
theorem exists_exact_of_flat {R A H M H' V N V' : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [AddCommGroup H] [Module R H] [AddCommGroup M] [Module R M] [AddCommGroup H']
    [Module R H'] [AddCommGroup V] [Module A V] [AddCommGroup N] [Module A N] [AddCommGroup V']
    [Module A V'] {φ : Module.End R H} {ψ : Module.End R H'} {φ' : Module.End A V}
    {ψ' : Module.End A V'} (h : ∃ (δ : H →ₗ[R] M) (ε : M →ₗ[R] H'),
      Function.Exact φ δ ∧ Function.Exact δ ε ∧ Function.Exact ε ψ)
    (e₀ : ∃ e : V ≃ₗ[A] A ⊗[R] H, LinearMap.baseChange A φ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ φ')
    (e₁ : Nonempty (N ≃ₗ[A] A ⊗[R] M))
    (e₂ : ∃ e : V' ≃ₗ[A] A ⊗[R] H',
      LinearMap.baseChange A ψ ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ ψ') :
    ∃ (δ : V →ₗ[A] N) (ε : N →ₗ[A] V'),
      Function.Exact φ' δ ∧ Function.Exact δ ε ∧ Function.Exact ε ψ' := by
  obtain ⟨δ, ε, h₁, h₂, h₃⟩ := h
  obtain ⟨e₀, he₀⟩ := e₀
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂, he₂⟩ := e₂
  let δ' := e₁.symm.toLinearMap ∘ₗ LinearMap.baseChange A δ ∘ₗ e₀.toLinearMap
  let ε' := e₂.symm.toLinearMap ∘ₗ LinearMap.baseChange A ε ∘ₗ e₁.toLinearMap
  have hδ : LinearMap.baseChange A δ ∘ₗ e₀.toLinearMap = e₁.toLinearMap ∘ₗ δ' :=
    LinearMap.ext fun _ ↦ (e₁.apply_symm_apply _).symm
  have hε : LinearMap.baseChange A ε ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ ε' :=
    LinearMap.ext fun _ ↦ (e₂.apply_symm_apply _).symm
  exact ⟨δ', ε',
    (Function.Exact.iff_of_ladder_linearEquiv he₀ hδ).1 (Module.Flat.lTensor_exact A h₁),
    (Function.Exact.iff_of_ladder_linearEquiv hδ hε).1 (Module.Flat.lTensor_exact A h₂),
      (Function.Exact.iff_of_ladder_linearEquiv hε he₂).1 (Module.Flat.lTensor_exact A h₃)⟩

/-- Let a space `M` lie in an exact sequence between two neighbours in a sequence `H` of spaces with
endomorphisms. If the nonzero spaces have dimension one and are no neighbours, then `M` has
dimension at most one. -/
theorem rank_of_exact {K M ι : Type*} {H : ℤ → Type*} [Field K] [AddCommGroup M] [Module K M]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] {φ : ∀ i, Module.End K (H i)} {j : ℤ}
    (h : ∃ (δ : H (j - 1) →ₗ[K] M) (ε : M →ₗ[K] H j),
      Function.Exact (φ (j - 1)) δ ∧ Function.Exact δ ε ∧ Function.Exact ε (φ j))
    {d : ι → ℤ} (hd : ∀ a b, d a ≠ d b + 1) {c : ι → K}
    (e : ∀ a, ∃ e : H (d a) ≃ₗ[K] K, ∀ x, e (φ (d a) x) = c a * e x)
    (hH : ∀ i, (∀ a, i ≠ d a) → Subsingleton (H i))
    [Decidable (∃ a, c a = 0 ∧ (j = d a ∨ j = d a + 1))] :
    Module.rank K M = if ∃ a, c a = 0 ∧ (j = d a ∨ j = d a + 1) then 1 else 0 := by
  obtain ⟨δ, ε, h₁, h₂, h₃⟩ := h
  have e {i : ℤ} {a : ι} (hi : i = d a) : ∃ e : H i ≃ₗ[K] K, ∀ x, e (φ i x) = c a * e x := by
    subst hi
    exact e a
  split_ifs with h
  · obtain ⟨a, ha, h⟩ := h
    have hφ {i : ℤ} (hi : i = d a) : φ i = 0 := by
      obtain ⟨e, he⟩ := e hi
      exact LinearMap.ext fun x ↦ e.map_eq_zero_iff.1 ((he x).trans (by rw [ha, zero_mul]))
    have : Nonempty (M ≃ₗ[K] K) := by
      obtain h | h := h
      · rw [hφ h] at h₃
        have := hH (j - 1) fun b hb ↦ hd a b (by lia)
        refine ⟨(LinearEquiv.ofBijective ε ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_,
          (LinearMap.exact_zero_iff_surjective _ _).1 h₃⟩).trans (e h).choose⟩
        obtain ⟨y, rfl⟩ := (h₂ x).1 hx
        exact (congrArg δ (Subsingleton.elim y 0)).trans (map_zero δ)
      · rw [hφ (by lia)] at h₁
        have := hH j fun b hb ↦ hd b a (by lia)
        exact ⟨(LinearEquiv.ofBijective δ ⟨(LinearMap.exact_zero_iff_injective _ _).1 h₁,
          fun x ↦ (h₂ x).1 (Subsingleton.elim _ _)⟩).symm.trans (e (a := a) (by lia)).choose⟩
    exact Module.rank_eq_one_iff_finrank_eq_one.2
      (this.some.finrank_eq.trans (Module.finrank_self _))
  · have hφ {i : ℤ} (h : ∀ a, c a = 0 → i ≠ d a) : Function.Bijective (φ i) := by
      by_cases hi : ∃ a, i = d a
      · obtain ⟨a, hi⟩ := hi
        obtain ⟨e, he⟩ := e hi
        exact (e.comp_bijective _).1 ((funext he : e ∘ _ = _) ▸
          (mulLeft_bijective₀ (c a) fun ha ↦ h a ha hi).comp e.bijective)
      · have := hH i (not_exists.1 hi)
        exact ⟨Function.injective_of_subsingleton _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    refine @rank_subsingleton' _ _ _ _ _ _ (subsingleton_of_forall_eq 0 fun f ↦ ?_)
    obtain ⟨x, rfl⟩ := (h₂ f).1 ((hφ fun a ha hj ↦ h ⟨a, ha, .inl hj⟩).1
      (((h₃ _).2 ⟨f, rfl⟩).trans (map_zero _).symm))
    exact (h₁ x).2 ((hφ fun a ha hj ↦ h ⟨a, ha, .inr (sub_eq_iff_eq_add.1 hj)⟩).2 x)

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

theorem nonempty_shift_equiv (K L : (constructibleComplex S F E).FullSubcategory) (j : ℤ) :
    Nonempty (((ofConstructible S F E).obj K ⟶ ((ofConstructible S F E).obj L)⟦j⟧)
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] ⊗[IntegerRing E] (K.obj ⟶ L.obj⟦j⟧)) := by
  let e₁ := Linear.homCongr (AlgebraicClosure ℚ_[ℓ]) (Iso.refl ((ofConstructible S F E).obj K))
    (((ofConstructible S F E).commShiftIso j).symm.app L)
  let e₂ : ((ofConstructible S F E).obj K ⟶ (ofConstructible S F E).obj (L⟦j⟧))
      ≃ₗ[AlgebraicClosure ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ] ⊗[IntegerRing E] (K ⟶ L⟦j⟧) :=
    { toFun f := f.f
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f := (toKaroubi _).map f
      left_inv _ := Karoubi.hom_ext _ _ rfl
      right_inv _ := rfl }
  have h : Function.Bijective ((constructibleComplex S F E).ι.map : (K ⟶ L⟦j⟧) → _) :=
    ⟨Functor.map_injective _, Functor.map_surjective _⟩
  obtain ⟨e₃, -⟩ := exists_map_shift_equiv (R := IntegerRing E) _ h
  exact ⟨e₁.trans (e₂.trans (e₃.baseChange _ _ _ _))⟩

variable (K : (constructibleComplex S F E).FullSubcategory) (u : (IntegerRing E)ˣ) (j : ℤ)

theorem exists_hypercohomology_equiv :
    ∃ e : (hypercohomology S F E j).obj ((ofConstructible S F E).obj K) ≃ₗ[AlgebraicClosure ℚ_[ℓ]]
        AlgebraicClosure ℚ_[ℓ] ⊗[IntegerRing E] (adicPushforward S F _ j).obj K.obj,
      LinearMap.baseChange _ (frobeniusSub ((adicPushforward S F _ j).obj K.obj) u) ∘ₗ
        e.toLinearMap = e.toLinearMap ∘ₗ frobeniusSub _ (algebraMap (IntegerRing E) _ u) := by
  let f := Representation.equivOfIso ((hypercohomologyConstructibleIso S F E j).app K)
  exact ⟨f.toLinearEquiv, (congrArg (· ∘ₗ f.toLinearEquiv.toLinearMap)
    (baseChange_sub_smul _ _)).trans (sub_smul_comp (f.isIntertwining' (.ofAdd 1)).symm _)⟩

/-- The maps from a constant Weil sheaf of rank one to the shifts of a complex have exact sequences
with the hypercohomology groups. -/
theorem exists_exact_rankOneSheaf :
    ∃ (δ : (hypercohomology S F E (j - 1)).obj ((ofConstructible S F E).obj K)
        →ₗ[AlgebraicClosure ℚ_[ℓ]] (rankOneSheaf S F u ⟶ ((ofConstructible S F E).obj K)⟦j⟧))
      (ε : (rankOneSheaf S F u ⟶ ((ofConstructible S F E).obj K)⟦j⟧) →ₗ[AlgebraicClosure ℚ_[ℓ]]
        (hypercohomology S F E j).obj ((ofConstructible S F E).obj K)),
      Function.Exact (frobeniusSub _ (algebraMap (IntegerRing E) _ u)) δ ∧ Function.Exact δ ε ∧
        Function.Exact ε (frobeniusSub _ (algebraMap (IntegerRing E) _ u)) := by
  have := flat_algebraicClosure (E := E)
  exact exists_exact_of_flat (exists_exact_adicPushforward u K.property (sub_add_cancel j 1))
    (exists_hypercohomology_equiv K u (j - 1)) (nonempty_shift_equiv
      ((constructibleOfLattice S F E).obj ⟨_, latticeComplex_rankOne S F u⟩) K j)
        (exists_hypercohomology_equiv K u j)

end WebsterWilliamson.Weil
