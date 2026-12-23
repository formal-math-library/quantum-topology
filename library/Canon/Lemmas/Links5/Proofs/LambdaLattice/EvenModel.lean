import Canon.Lemmas.Links5.Proofs.LambdaLattice.Parity
import Canon.Lemmas.Links5.Proofs.LambdaLattice.Rows

/-!
# The λ-lattice of an object of a module category, by parity
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C]

/-- Maps `ψ n` and `ψ' n` from the endomorphisms of the products of `2 n` and of `2 n + 1` factors
to the union of a λ-lattice, that match its algebras, for the evaluation `ev` of `X̄ ⊗ X`. -/
structure IsRowModel (L : LambdaLattice 𝔄) (ev : conj.obj X ⊙ₗ X ⟶ X)
    (ψ : ∀ n, End (evenObj C X conj n) →ₐ[ℂ] 𝔄)
    (ψ' : ∀ n, End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄) : Prop where
  injective (n : ℕ) : Function.Injective (ψ n)
  injective' (n : ℕ) : Function.Injective (ψ' n)
  map_action (n : ℕ) (f : evenObj C X conj n ⟶ evenObj C X conj n) : ψ' n (f ⊵ₗ X) = ψ n f
  map_conj (n : ℕ) (f : evenObj C X conj n ⊙ₗ X ⟶ evenObj C X conj n ⊙ₗ X) :
    ψ (n + 1) (conj.map f) = ψ' n f
  mem_alg_zero (n : ℕ) (x : 𝔄) : x ∈ L.alg 0 (2 * n) ↔ ∃ f, ψ n f = x
  mem_alg_zero' (n : ℕ) (x : 𝔄) : x ∈ L.alg 0 (2 * n + 1) ↔ ∃ f, ψ' n f = x
  mem_alg_one (n : ℕ) (f : evenObj C X conj (n + 1) ⟶ evenObj C X conj (n + 1)) :
    ψ (n + 1) f ∈ L.alg 1 (2 * n + 2) ↔ conj.obj X ◁ f ≫ evenAct ev n = evenAct ev n ≫ f
  mem_alg_add_two (i n : ℕ) (x : 𝔄) : x ∈ L.alg (i + 2) (2 * n + 2) ↔
    ∃ f : evenObj C X conj n ⟶ evenObj C X conj n, ψ n f ∈ L.alg i (2 * n) ∧
      ψ (n + 1) ((evenLeft C X conj n).hom ≫ conj.obj X ◁ f ≫ (evenLeft C X conj n).inv) = x

/-- The clauses of `LambdaLattice.IsAssociated`, for maps `ψ n` and `ψ' n` on the endomorphisms of
the products of `2 n` and of `2 n + 1` factors. -/
structure IsEvenModel (L : LambdaLattice 𝔄) (rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X))
    (r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X) (ψ : ∀ n, End (evenObj C X conj n) →ₐ[ℂ] 𝔄)
    (ψ' : ∀ n, End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄) : Prop
    extends IsRowModel L (dagger (r X)) ψ ψ' where
  map_dagger (n : ℕ) (f : evenObj C X conj n ⟶ evenObj C X conj n) :
    ψ n (dagger f) = star (ψ n f)
  map_dagger' (n : ℕ) (f : evenObj C X conj n ⊙ₗ X ⟶ evenObj C X conj n ⊙ₗ X) :
    ψ' n (dagger f) = star (ψ' n f)
  e_odd (n : ℕ) : L.e (2 * n + 1) = (L.modulus : ℂ)⁻¹ •
    ψ (n + 1) (dagger (rbar (evenObj C X conj n)) ≫ rbar (evenObj C X conj n))
  e_even (n : ℕ) : L.e (2 * n + 2) = (L.modulus : ℂ)⁻¹ •
    ψ' (n + 1) (dagger (r (evenObj C X conj n ⊙ₗ X)) ≫ r (evenObj C X conj n ⊙ₗ X))

/-- The maps that make a λ-lattice the one associated with `X`, by parity. -/
theorem exists_isEvenModel [ActionLinear ℂ C M] {U : Canon.UnitaryModuleStructure C M}
    (hU : HasDaggers U) {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj}
    {r : 𝟭 M ⟶ conj ⋙ actionRight C X} (h : L.IsAssociated X conj rbar r) :
    ∃ (ψ : ∀ n, End (evenObj C X conj n) →ₐ[ℂ] 𝔄)
      (ψ' : ∀ n, End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄),
      IsEvenModel L (fun c => rbar.app c) (fun m => r.app m) ψ ψ' := by
  have hs := (isSolution h.1 h.id_tensorUnit_ne_zero).isSplitPair hU L.modulus_pos.ne'
  obtain ⟨-, φ, hinj, hdag, hincl, halg, -, hproj⟩ := h
  have hzero : ∀ (j : ℕ) (x : 𝔄), x ∈ L.alg 0 j ↔ ∃ f, φ j f = x := by
    intro j x
    have h0 := halg 0 j
    rw [altTailEnd_zero, Set.image_univ] at h0
    rw [← Nat.zero_add j]
    exact Set.ext_iff.1 h0 x
  refine ⟨fun n => (φ (2 * n)).comp (evenEquiv rbar r n).toAlgHom,
    fun n => (φ (2 * n + 1)).comp (oddEquiv rbar r n).toAlgHom, ?_⟩
  exact {
    injective := fun n => (hinj _).comp (evenEquiv rbar r n).injective
    injective' := fun n => (hinj _).comp (oddEquiv rbar r n).injective
    map_dagger := fun n f =>
      (congrArg (φ (2 * n)) (evenEquiv_dagger rbar r n f)).trans (hdag _ _)
    map_dagger' := fun n f =>
      (congrArg (φ (2 * n + 1)) (oddEquiv_dagger rbar r n f)).trans (hdag _ _)
    map_action := fun n f =>
      (congrArg (φ (2 * n + 1)) (oddEquiv_action rbar r n f)).trans (hincl _ _)
    map_conj := fun n f =>
      (congrArg (φ (2 * n + 2)) (evenEquiv_map rbar r n f)).trans (hincl _ _)
    mem_alg_zero := fun n x => (hzero _ x).trans
      ⟨fun ⟨f, hf⟩ => ⟨(evenEquiv rbar r n).symm f,
        (congrArg (φ (2 * n)) ((evenEquiv rbar r n).apply_symm_apply f)).trans hf⟩,
        fun ⟨f, hf⟩ => ⟨_, hf⟩⟩
    mem_alg_zero' := fun n x => (hzero _ x).trans
      ⟨fun ⟨f, hf⟩ => ⟨(oddEquiv rbar r n).symm f,
        (congrArg (φ (2 * n + 1)) ((oddEquiv rbar r n).apply_symm_apply f)).trans hf⟩,
        fun ⟨f, hf⟩ => ⟨_, hf⟩⟩
    mem_alg_one := fun n f =>
      (mem_alg_one_iff hinj halg hs (2 * n + 1) (evenEquiv rbar r (n + 1) f)).trans
        (evenEquiv_act rbar r (dagger (r.app X)) n f)
    mem_alg_add_two := fun i n x => (mem_alg_add_two_iff hinj halg i (2 * n) x).trans
      ⟨fun ⟨f, hf, hx⟩ => by
        obtain ⟨f, rfl⟩ := (evenEquiv rbar r n).surjective f
        exact ⟨f, hf, (congrArg (φ (2 * n + 2)) (evenEquiv_left rbar r n f)).trans hx⟩,
      fun ⟨f, hf, hx⟩ => ⟨_, hf, hx ▸
        (congrArg (φ (2 * n + 2)) (evenEquiv_left rbar r n f)).symm⟩⟩
    e_odd := fun n => (hproj (2 * n)).trans ((map_smul (φ (2 * n + 2)) _ _).trans
      (congrArg (fun f => (L.modulus : ℂ)⁻¹ • φ (2 * n + 2) f) (evenEquiv_cup rbar r n).symm))
    e_even := fun n => (hproj (2 * n + 1)).trans ((map_smul (φ (2 * n + 3)) _ _).trans
      (congrArg (fun f => (L.modulus : ℂ)⁻¹ • φ (2 * n + 3) f) (oddEquiv_cup rbar r n).symm)) }

end Links5
