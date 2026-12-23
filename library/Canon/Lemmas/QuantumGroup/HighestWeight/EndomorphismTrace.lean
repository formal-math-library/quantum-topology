/-
The trace of an endomorphism of a module of a quantum group on each weight space.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Mathlib.LinearAlgebra.Trace

/-!
# Traces of endomorphisms on weight spaces

Let `C` be a Cartan datum of finite type, `q` not a root of unity and `V` a finite-dimensional
semisimple module of type 1 of `U_q(𝔤)`.  An endomorphism `g` of `V` maps each weight space into
itself, and also each space of highest weight vectors of a given weight.  Its trace on the weight
space of weight `c` is the sum over the dominant weights `μ` of its trace on the highest weight
vectors of weight `μ` times the multiplicity of `c` in the simple module of highest weight `μ`
(`QuantumGroup.exists_trace_weightSpace_eq_sum`).

## Main definitions

* `QuantumGroup.highestSpace q R V wt`: the vectors of weight `wt` killed by every `E i`.
* `QuantumGroup.traceOn g S`: the trace of a linear map on a subspace that it maps into itself.
-/

namespace LinearMap

/-- The trace of an endomorphism of a finite product is the sum of the traces of its diagonal
blocks. -/
theorem trace_pi_eq_sum_diagonal {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : ι → Type*} [∀ c, AddCommGroup (N c)] [∀ c, Module R (N c)]
    [∀ c, Module.Free R (N c)] [∀ c, Module.Finite R (N c)] (F : Module.End R (∀ c, N c)) :
    LinearMap.trace R (∀ c, N c) F =
      ∑ c, LinearMap.trace R (N c) (LinearMap.proj c ∘ₗ F ∘ₗ LinearMap.single R N c) := by
  have hF : F = ∑ c, (F ∘ₗ LinearMap.single R N c) ∘ₗ LinearMap.proj c := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    rw [← map_sum, Finset.univ_sum_single]
  conv_lhs => rw [hF, map_sum]
  exact Finset.sum_congr rfl fun c _ =>
    LinearMap.trace_comp_comm' (LinearMap.proj c) (F ∘ₗ LinearMap.single R N c)

end LinearMap

namespace QuantumGroup

open Triangular
open RootDatum (rootLattice)

section Defs

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ)
variable (V : Type*) [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The vectors of weight `wt` of a module that are killed by every `E i`: the highest weight
vectors of weight `wt`, together with `0`. -/
noncomputable def highestSpace (wt : Λ →+ ℤ) : Submodule k V :=
  weightSpace q R V wt ⊓ ⨅ i, LinearMap.ker (Algebra.lsmul k k V (Uq.E k q R i))

variable {q R V}

/-- The trace of a linear map on a subspace that it maps into itself, and `0` on other
subspaces. -/
noncomputable def traceOn (g : V →ₗ[k] V) (S : Submodule k V) : k :=
  open Classical in
  if h : ∀ v ∈ S, g v ∈ S then LinearMap.trace k S (g.restrict h) else 0

/-- Membership in the space of highest weight vectors. -/
theorem mem_highestSpace {wt : Λ →+ ℤ} {v : V} :
    v ∈ highestSpace q R V wt ↔
      v ∈ weightSpace q R V wt ∧ ∀ i, Uq.E k q R i • v = 0 := by
  rw [highestSpace, Submodule.mem_inf, Submodule.mem_iInf]
  exact and_congr_right fun _ => forall_congr' fun i => LinearMap.mem_ker

end Defs

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

/-- A non-zero highest weight vector of the simple module of highest weight `y` has weight `y`
and is a multiple of the canonical generator. -/
theorem eq_of_mem_highestSpace_simpleModule (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y)
    {v : SimpleModule q (rootLattice C) (C.weight y)}
    (hv : v ∈ highestSpace q (rootLattice C) (SimpleModule q (rootLattice C) (C.weight y))
      (C.weight x)) (hv0 : v ≠ 0) :
    x = y ∧ v ∈ Submodule.span k {simpleVac q (rootLattice C) (C.weight y)} := by
  classical
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hC)
  have := isSimpleModule_simpleModule (q := q) (R := (rootLattice C)) (wt := C.weight y) hsep
  have := finiteDimensional_simpleModule (k := k) hC hq hy
  obtain ⟨h1, h2⟩ := mem_highestSpace.1 hv
  obtain ⟨z, -, hz⟩ := existsUnique_dominant_equiv_simpleModule
    (V := SimpleModule q (rootLattice C) (C.weight y)) hC hq (isTypeOne_simpleModule y)
  have e1 : x = z := hz x ⟨hx, nonempty_equiv_simpleModule hsep ⟨hv0, h1, h2⟩⟩
  have e2 : y = z := hz y ⟨hy, ⟨LinearEquiv.refl _ _⟩⟩
  refine ⟨e1.trans e2.symm, ?_⟩
  rw [e1.trans e2.symm] at h1
  rwa [Uq.weightSpace_highest_eq_span hC hq (K_smul_simpleVac q (rootLattice C) _)
    (E_smul_simpleVac q (rootLattice C) _) (span_simpleVac q (rootLattice C) _)] at h1

/-- An endomorphism of the simple module of a dominant highest weight is a scalar. -/
theorem exists_smul_of_linearMap_simpleModule (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} (hx : C.IsDominant x)
    (g : SimpleModule q (rootLattice C) (C.weight x) →ₗ[Uq k q (rootLattice C)]
      SimpleModule q (rootLattice C) (C.weight x)) :
    ∃ a : k, ∀ v, g v = a • v := by
  have hmem : g (simpleVac q (rootLattice C) (C.weight x)) ∈
      highestSpace q (rootLattice C) (SimpleModule q (rootLattice C) (C.weight x)) (C.weight x) :=
    mem_highestSpace.2 ⟨map_mem_weightSpace g (K_smul_simpleVac q (rootLattice C) _), fun i => by
      rw [← map_smul, E_smul_simpleVac, map_zero]⟩
  obtain ⟨a, ha⟩ : ∃ a : k, a • simpleVac q (rootLattice C) (C.weight x) =
      g (simpleVac q (rootLattice C) (C.weight x)) := by
    by_cases h0 : g (simpleVac q (rootLattice C) (C.weight x)) = 0
    · exact ⟨0, by rw [zero_smul, h0]⟩
    · exact Submodule.mem_span_singleton.1
        (eq_of_mem_highestSpace_simpleModule hC hq hx hx hmem h0).2
  refine ⟨a, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
    ((span_simpleVac q (rootLattice C) (C.weight x)).ge (Submodule.mem_top (x := v)))
  rw [map_smul, ← ha, smul_comm]

/-- The space of highest weight vectors of weight `x` of the simple module of highest weight `y`
is a line if `x = y` and zero otherwise. -/
theorem finrank_highestSpace_simpleModule (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x y : I → ℤ} (hx : C.IsDominant x) (hy : C.IsDominant y)
    [Decidable (x = y)] :
    Module.finrank k (highestSpace q (rootLattice C) (SimpleModule q (rootLattice C) (C.weight y))
        (C.weight x)) = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h
    have h1 : highestSpace q (rootLattice C) (SimpleModule q (rootLattice C) (C.weight x))
        (C.weight x) =
        Submodule.span k {simpleVac q (rootLattice C) (C.weight x)} := by
      refine le_antisymm (fun v hv => ?_) ?_
      · by_cases hv0 : v = 0
        · rw [hv0]
          exact Submodule.zero_mem _
        · exact (eq_of_mem_highestSpace_simpleModule hC hq hx hy hv hv0).2
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact mem_highestSpace.2
            ⟨K_smul_simpleVac q (rootLattice C) _, E_smul_simpleVac q (rootLattice C) _⟩
    rw [h1]
    exact finrank_span_singleton (simpleVac_ne_zero _ _ _)
  · have h1 : highestSpace q (rootLattice C) (SimpleModule q (rootLattice C) (C.weight y))
        (C.weight x) = ⊥ := eq_bot_iff.2 fun v hv => by
      rw [Submodule.mem_bot]
      by_contra hv0
      exact h (eq_of_mem_highestSpace_simpleModule hC hq hx hy hv hv0).1
    rw [h1, finrank_bot]

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q (rootLattice C)) V]
  [IsScalarTower k (Uq k q (rootLattice C)) V] [FiniteDimensional k V]

omit [FiniteDimensional k V] in
/-- An endomorphism of a module decomposed into simple summands with diagonal blocks `a j` has,
on a subspace cut out summand by summand, the trace `∑ j, a j * dim (S j)`. -/
theorem traceOn_eq_sum_of_blocks {n : ℕ} {W : Fin n → Type*} [∀ j, AddCommGroup (W j)]
    [∀ j, Module k (W j)] [∀ j, FiniteDimensional k (W j)] (e : V ≃ₗ[k] ((j : Fin n) → W j))
    (g : V →ₗ[k] V) (a : Fin n → k) (ha : ∀ j w, e (g (e.symm (Pi.single j w))) j = a j • w)
    (S : Submodule k V) (T : (j : Fin n) → Submodule k (W j))
    (hST : ∀ v, v ∈ S ↔ ∀ j, e v j ∈ T j) (hg : ∀ v ∈ S, g v ∈ S) :
    traceOn g S = ∑ j, a j * (Module.finrank k (T j) : k) := by
  classical
  let φ : S ≃ₗ[k] ((j : Fin n) → T j) :=
    { toFun := fun v j => ⟨e v.1 j, (hST v.1).1 v.2 j⟩
      invFun := fun w => ⟨e.symm fun j => (w j).1, (hST _).2 fun j => by
        rw [e.apply_symm_apply]
        exact (w j).2⟩
      map_add' := fun v w => funext fun j => Subtype.ext (by simp)
      map_smul' := fun c v => funext fun j => Subtype.ext (by simp)
      left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
      right_inv := fun w => funext fun j => Subtype.ext
        (congrFun (e.apply_symm_apply fun j => (w j).1) j) }
  rw [traceOn, dif_pos hg, ← LinearMap.trace_conj' (g.restrict hg) φ,
    LinearMap.trace_pi_eq_sum_diagonal]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : LinearMap.proj j ∘ₗ φ.conj (g.restrict hg) ∘ₗ
      LinearMap.single k (fun j => T j) j = a j • LinearMap.id := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    have h1 : (fun i => ((Pi.single j w : (i : Fin n) → T i) i : W i)) = Pi.single j (w : W j) :=
      funext fun i => Pi.apply_single (fun i (x : T i) => (x : W i)) (fun _ => rfl) j w i
    change e (g (e.symm fun i => ((Pi.single j w : (i : Fin n) → T i) i : W i))) j =
      a j • (w : W j)
    rw [h1, ha]
  rw [h, map_smul, LinearMap.trace_id, smul_eq_mul]

/-- **The trace on a weight space.**  In a finite-dimensional semisimple module of type 1 there
is a finite set of dominant weights, outside of which there are no non-zero highest weight
vectors of dominant weight, such that every endomorphism has on every weight space of weight `c`
the trace `∑ μ, t μ * m μ c`, where `t μ` is its trace on the highest weight vectors of weight
`μ` and `m μ c` the multiplicity of `c` in the simple module of highest weight `μ`. -/
theorem exists_trace_weightSpace_eq_sum [IsSemisimpleModule (Uq k q (rootLattice C)) V]
    (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hV : IsTypeOne q (rootLattice C) V) :
    ∃ s : Finset (I → ℤ), (∀ μ ∈ s, C.IsDominant μ) ∧
      (∀ μ, C.IsDominant μ → μ ∉ s → highestSpace q (rootLattice C) V (C.weight μ) = ⊥) ∧
      ∀ (g : V →ₗ[Uq k q (rootLattice C)] V) (c : (I →₀ ℤ) →+ ℤ),
        traceOn (g.restrictScalars k) (weightSpace q (rootLattice C) V c) =
          ∑ μ ∈ s, traceOn (g.restrictScalars k) (highestSpace q (rootLattice C) V (C.weight μ)) *
            (Module.finrank k (weightSpace q (rootLattice C)
                (SimpleModule q (rootLattice C) (C.weight μ)) c) : k) := by
  classical
  obtain ⟨n, x, hx, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hC hq hV
  have hfin : ∀ j, FiniteDimensional k (SimpleModule q (rootLattice C) (C.weight (x j))) :=
    fun j => finiteDimensional_simpleModule hC hq (hx j)
  have hwt : ∀ c v, v ∈ weightSpace q (rootLattice C) V c ↔
      ∀ j, e v j ∈ weightSpace q (rootLattice C)
        (SimpleModule q (rootLattice C) (C.weight (x j))) c := by
    refine fun c v => ⟨fun h j => map_mem_weightSpace
      ((LinearMap.proj j).comp e.toLinearMap) h, fun h μ => e.injective (funext fun j => ?_)⟩
    rw [map_smul, ← LinearEquiv.coe_toLinearMap, LinearMap.map_smul_of_tower e.toLinearMap]
    exact h j μ
  have hhw : ∀ c v, v ∈ highestSpace q (rootLattice C) V c ↔
      ∀ j, e v j ∈ highestSpace q (rootLattice C)
        (SimpleModule q (rootLattice C) (C.weight (x j))) c := by
    intro c v
    simp only [mem_highestSpace, hwt c v, forall_and]
    refine and_congr_right fun _ => ⟨fun h j i => ?_, fun h i => e.injective ?_⟩
    · rw [← Pi.smul_apply, ← map_smul, h i, map_zero, Pi.zero_apply]
    · rw [map_smul, map_zero]
      exact funext fun j => h j i
  refine ⟨Finset.univ.image x, fun μ hμ => ?_, fun μ hμd hμ => eq_bot_iff.2 fun v hv => ?_,
    fun g c => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
    exact hx j
  · rw [Submodule.mem_bot]
    refine e.injective (funext fun j => ?_)
    rw [map_zero, Pi.zero_apply]
    by_contra h0
    exact hμ (Finset.mem_image.2 ⟨j, Finset.mem_univ j,
      (eq_of_mem_highestSpace_simpleModule hC hq hμd (hx j) ((hhw _ v).1 hv j) h0).1.symm⟩)
  -- the diagonal blocks of the endomorphism are scalars
  have hblock : ∀ j, ∃ a : k, ∀ w, e (g (e.symm (Pi.single j w))) j = a • w := fun j =>
    exists_smul_of_linearMap_simpleModule hC hq (hx j)
      ((LinearMap.proj j).comp (e.toLinearMap.comp (g.comp (e.symm.toLinearMap.comp
        (LinearMap.single (Uq k q (rootLattice C))
            (fun j => SimpleModule q (rootLattice C) (C.weight (x j))) j)))))
  choose a ha using hblock
  have hgwt : ∀ c v, v ∈ weightSpace q (rootLattice C) V c →
      g v ∈ weightSpace q (rootLattice C) V c :=
    fun c v hv => map_mem_weightSpace g hv
  have hghw : ∀ c v, v ∈ highestSpace q (rootLattice C) V c →
      g v ∈ highestSpace q (rootLattice C) V c := fun c v hv =>
    mem_highestSpace.2 ⟨hgwt c v (mem_highestSpace.1 hv).1, fun i => by
      rw [← map_smul, (mem_highestSpace.1 hv).2 i, map_zero]⟩
  rw [traceOn_eq_sum_of_blocks (e.restrictScalars k) (g.restrictScalars k) a ha _ _ (hwt c)
    (hgwt c), ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (g := x) fun j hj => Finset.mem_image_of_mem x hj]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.1 hμ
  rw [traceOn_eq_sum_of_blocks (e.restrictScalars k) (g.restrictScalars k) a ha _ _
    (hhw (C.weight (x j₀))) (hghw _), Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finrank_highestSpace_simpleModule hC hq (hx j₀) (hx j)]
  by_cases h : x j = x j₀
  · rw [if_pos h, if_pos h.symm, h]
    simp
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    simp

end QuantumGroup
