/-
Existence of sums of highest weight modules in matrix form.
-/
import Canon.Lemmas.QuantumInvariant.BlockRep
import Canon.Lemmas.QuantumInvariant.Sl2Sums
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.RootSystem.Alcove

/-!
# Existence of sums of highest weight modules

Let `C` be a Cartan datum of finite type and `s` a unit of a field `K` such that the parameter
`s ^ C.index` of the quantum group is not a root of unity.  For every finite set of dominant
weights there is a module of the quantum group, in matrix form, that is the sum of the
irreducible modules of these highest weights, each once.

The irreducible module of a dominant highest weight `μ` is the simple quotient of the Verma
module, which has finite dimension; a basis of it gives the matrices.  The sum is formed by
block diagonal matrices.

## Main results

* `QuantumInvariant.exists_isHighestWeightSum_const`: the irreducible module of a dominant
  highest weight, in matrix form.
* `QuantumInvariant.blockSum`, `QuantumInvariant.isHighestWeightSum_blockSum`: the block
  diagonal sum of modules in matrix form; the sum of irreducible modules of different highest
  weights is a sum of highest weight modules.
* `QuantumInvariant.exists_isHighestWeightSum`: a sum of highest weight modules whose colours
  are exactly the weights of a given finite set of dominant weights.
* `QuantumInvariant.exists_isHighestWeightSum_of_isDominant`: a sum of highest weight modules
  in which all the weights of a family of dominant weights occur.
-/

namespace QuantumInvariant

open QuantumGroup IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ)

/-- The irreducible module of a dominant highest weight `μ`, in matrix form: the simple quotient
of the Verma module of `μ` has finite dimension, and its matrices in a basis form a sum of
highest weight modules with the single colour `μ`. -/
theorem exists_isHighestWeightSum_const (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {μ : I → ℤ} (hμ : C.IsDominant μ) :
    ∃ (N : ℕ)
      (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K),
      0 < N ∧ IsHighestWeightSum C s ρ fun _ => μ := by
  classical
  have hsep := Uq.serreDatum_wt_ne_one (k := K) hq (LatticeDatum.separates_rootLattice C hC)
  have hfin : FiniteDimensional K
      (SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ)) :=
    finiteDimensional_simpleModule hC hq hμ
  have hsimple : IsSimpleModule (Uq K (s ^ C.index) (RootDatum.rootLattice C))
      (SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ)) :=
    isSimpleModule_simpleModule hsep
  let b := Module.finBasis K (SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ))
  let ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix _ _ K :=
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      (Algebra.lsmul K K (SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ)))
  have hρ : ∀ u x, (ρ u).mulVec (b.equivFun x) = b.equivFun (u • x) := fun u x =>
    LinearMap.toMatrix_mulVec_repr b b _ x
  have hvac : b.equivFun (simpleVac (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ)) ≠ 0 :=
    fun h => simpleVac_ne_zero (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ)
      (b.equivFun.map_eq_zero_iff.mp h)
  have hN : 0 < Module.finrank K
      (SimpleModule (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ)) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨_, simpleVac_ne_zero (s ^ C.index) (RootDatum.rootLattice C) (C.weight μ)⟩
  refine ⟨_, ρ, hN, fun u a b hab => absurd rfl hab, fun _ =>
    ⟨⟨_, hvac, fun b hb => absurd rfl hb, fun i => ?_, fun i => ?_⟩, fun y hy _ t _ => ?_⟩⟩
  · rw [hρ, K_smul_simpleVac, map_smul, CartanDatum.weight_single, one_mul]
  · rw [hρ, E_smul_simpleVac, map_zero]
  · have hy' : b.equivFun.symm y ≠ 0 := fun h => hy (by
      rw [← b.equivFun.apply_symm_apply y, h, map_zero])
    have hspan : Submodule.span (Uq K (s ^ C.index) (RootDatum.rootLattice C))
        {b.equivFun.symm y} = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left fun h => hy' (Submodule.span_singleton_eq_bot.mp h)
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_top : b.equivFun.symm t ∈ _)
    refine ⟨u, ?_⟩
    have h1 := hρ u (b.equivFun.symm y)
    rwa [hu, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h1

section BlockSum

variable {A : Type*} [Semiring A] [Algebra K A] {o : Type*} [Fintype o] [DecidableEq o]
  {n : o → ℕ}

/-- The sum of finitely many modules in matrix form: an element acts by the block diagonal
matrix of its matrices on the summands, and the basis vector `⟨j, i⟩` is the basis vector `i` of
the summand `j`. -/
noncomputable def blockSum (ρ : ∀ j, A →ₐ[K] Matrix (Fin (n j)) (Fin (n j)) K) :
    A →ₐ[K] Matrix (Σ j, Fin (n j)) (Σ j, Fin (n j)) K :=
  { (Matrix.blockDiagonal'RingHom (fun j => Fin (n j)) K).comp
      (RingHom.pi fun j => (ρ j : A →+* Matrix (Fin (n j)) (Fin (n j)) K)) with
    commutes' := fun r => by
      show Matrix.blockDiagonal' (fun j => ρ j (algebraMap K _ r)) = _
      simp only [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      rw [Matrix.blockDiagonal'_diagonal]
      rfl }

/-- An element acts on the sum of modules by the block diagonal matrix of its matrices on the
summands. -/
theorem blockSum_apply (ρ : ∀ j, A →ₐ[K] Matrix (Fin (n j)) (Fin (n j)) K) (u : A) :
    blockSum ρ u = Matrix.blockDiagonal' fun j => ρ j u :=
  rfl

variable (ρ : ∀ j, Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
  Matrix (Fin (n j)) (Fin (n j)) K)

/-- The sum of irreducible modules with different highest weights `μ j`, in matrix form, is a
sum of highest weight modules, with the colour `μ j` on the summand `j`. -/
theorem isHighestWeightSum_blockSum {μ : o → I → ℤ} (hμ : Function.Injective μ)
    (h : ∀ j, IsHighestWeightSum C s (ρ j) fun _ => μ j) :
    IsHighestWeightSum C s (blockSum ρ) fun a => μ a.1 := by
  have hblock : ∀ u, blockSum ρ u ∈ blockSubring fun a : Σ j, Fin (n j) => μ a.1 := by
    rintro u ⟨j, i⟩ ⟨j', i'⟩ hab
    rw [blockSum_apply]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ fun h => hab (congrArg μ h)
  refine ⟨fun u a b hab => hblock u a b hab, fun a => ?_⟩
  obtain ⟨j, i⟩ := a
  set e : Fin (n j) → Σ j, Fin (n j) := fun i => ⟨j, i⟩ with he_def
  have he : Function.Injective e := fun a b hab => eq_of_heq (Sigma.mk.inj hab).2
  have hrange : ∀ a : Σ j, Fin (n j), a ∈ Set.range e ↔ μ a.1 = μ j := by
    rintro ⟨j', i'⟩
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨b, hb⟩
      rw [← hb]
    · obtain rfl : j' = j := hμ h
      exact ⟨i', rfl⟩
  have hρ' : ∀ u, ρ j u = (blockSum ρ u).submatrix e e := fun u => by
    ext p q
    exact (Matrix.blockDiagonal'_apply_eq (fun j => ρ j u) j p q).symm
  have hsupp : ∀ x : Fin (n j) → K, ∀ a : Σ j, Fin (n j), μ a.1 ≠ μ j →
      Function.extend e x 0 a = 0 := fun x a ha =>
    Function.extend_apply' _ _ _ fun h => ha ((hrange a).1 h)
  have hext : ∀ y : (Σ j, Fin (n j)) → K, (∀ a, μ a.1 ≠ μ j → y a = 0) →
      y = Function.extend e (y ∘ e) 0 := fun y hy => by
    funext a
    by_cases ha : a ∈ Set.range e
    · obtain ⟨b, rfl⟩ := ha
      rw [he.extend_apply, Function.comp_apply]
    · rw [Function.extend_apply' _ _ _ ha, Pi.zero_apply, hy a fun h => ha ((hrange a).2 h)]
  obtain ⟨⟨z, hz0, -, hzw, hzs⟩, hirr⟩ := (h j).2 i
  refine ⟨⟨Function.extend e z 0, fun h0 => hz0 (extend_zero_injective he
      (h0.trans (extend_zero_zero _).symm)), hsupp z, ?_, ?_⟩, fun y hy hyc t htc => ?_⟩
  · exact (isWeightVector_extend_iff C s (blockSum ρ) (ρ j) he hrange hblock hρ' (μ j) z).mpr hzw
  · exact (isSingular_extend_iff C s (blockSum ρ) (ρ j) he hrange hblock hρ' z).mpr hzs
  · have hy' := hext y hyc
    have ht' := hext t htc
    obtain ⟨u, hu⟩ := hirr (y ∘ e)
      (fun h0 => hy (by rw [hy', h0, extend_zero_zero]))
      (fun b hb => absurd rfl hb) (t ∘ e) fun b hb => absurd rfl hb
    refine ⟨u, ?_⟩
    rw [hy', mulVec_extend he hrange (hblock u), ← hρ', hu, ← ht']

end BlockSum

/-- For every finite set `S` of dominant weights there is a sum of highest weight modules of the
quantum group, with its basis numbered by `Fin N`, whose colours are exactly the weights of
`S`: the sum of the irreducible modules of these highest weights. -/
theorem exists_isHighestWeightSum (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (S : Finset (I → ℤ))
    (hS : ∀ μ ∈ S, C.IsDominant μ) :
    ∃ (N : ℕ) (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
      (col : Fin N → I → ℤ),
      IsHighestWeightSum C s ρ col ∧ ∀ μ, μ ∈ S ↔ ∃ a, col a = μ := by
  classical
  choose n ρ hn hρ using fun μ : S => exists_isHighestWeightSum_const C s hC hq (hS μ.1 μ.2)
  let e : (Σ μ : S, Fin (n μ)) ≃ Fin (Fintype.card (Σ μ : S, Fin (n μ))) := Fintype.equivFin _
  refine ⟨_, (Matrix.reindexAlgEquiv K K e : _ →ₐ[K] _).comp (blockSum ρ),
    (fun a : Σ μ : S, Fin (n μ) => (a.1 : I → ℤ)) ∘ e.symm,
    (isHighestWeightSum_blockSum C s ρ Subtype.val_injective hρ).reindex e,
    fun μ => ⟨fun hμ => ⟨e ⟨⟨μ, hμ⟩, ⟨0, hn _⟩⟩, by simp⟩, ?_⟩⟩
  rintro ⟨a, rfl⟩
  exact (e.symm a).1.2

/-- For every family of dominant weights there is a sum of highest weight modules of the
quantum group, with its basis numbered by `Fin N`, in which every weight of the family occurs
as a colour. -/
theorem exists_isHighestWeightSum_of_isDominant (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {m : ℕ} (wt : Fin m → I → ℤ)
    (hwt : ∀ c, C.IsDominant (wt c)) :
    ∃ (N : ℕ) (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix (Fin N) (Fin N) K)
      (col : Fin N → I → ℤ), IsHighestWeightSum C s ρ col ∧ ∀ c, ∃ a, col a = wt c := by
  classical
  obtain ⟨N, ρ, col, hρ, hcol⟩ := exists_isHighestWeightSum C s hC hq (Finset.univ.image wt)
    fun μ hμ => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hμ
      exact hwt c
  exact ⟨N, ρ, col, hρ, fun c => (hcol _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ c))⟩

end QuantumInvariant
