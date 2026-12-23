/-
Excision for relative singular cohomology.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# Excision

Let `ι : U → X` be an embedding and `V` a subset of `X` such that the interiors of the image of
`ι` and of `V` cover `X`.  Then `ι` induces a bijection `H^n(X, V; A) → H^n(U, ι⁻¹(V); A)`.

The proof uses the homotopy operator `D` of the theorem on small simplices: it vanishes on the
singular simplices lying in the image of `ι` or in `V`, and `1 - ∂ D - D ∂` takes values in the
chains of such simplices.  Composing cochains with `D` turns a cocycle which vanishes on these
simplices into a coboundary.

## Main results

* `AlgebraicTopology.exists_excision_operator`: the operator `D` for two subsets.
* `AlgebraicTopology.relativeCohomology.bijective_map_excision`: excision.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- The value of the coboundary of a cochain on a chain is the value of the cochain on the
boundary of the chain, the boundary being the alternating sum of the faces. -/
theorem linearCombination_singularCoboundary_eq_intBoundary (n : ℕ)
    (φ : singularCochain X A n) (w : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ (singularCoboundary R X A n φ) w =
      Finsupp.linearCombination ℤ φ
        (SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) n w) := by
  rw [linearCombination_singularCoboundary_eq, singularChainBoundary_succ_eq_intBoundary]

/-- The faces of a singular simplex lying in `S` lie in `S`: the boundary of a chain carried by
`S` is carried by `S`. -/
theorem intBoundary_mem_singularChainsIn {S : Set X} {n : ℕ} {c : singularChain X (n + 1)}
    (hc : c ∈ singularChainsIn X S (n + 1)) :
    SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) n c ∈
      singularChainsIn X S n := by
  have h := singularChainBoundary_mem_singularChainsIn hc
  rw [singularChainBoundary_succ_eq_intBoundary] at h
  exact h

/-- **The homotopy operator of the theorem on small simplices, for two subsets.**  If the
interiors of `U` and `V` cover `X`, there are operators `D n` from integral singular `n`-chains
to `(n + 1)`-chains which vanish on the chains carried by `U` and on the chains carried by `V`,
and for which `σ - ∂ D σ - D ∂ σ` is the sum of a chain carried by `U` and a chain carried by
`V`, for every singular simplex `σ` of positive dimension. -/
theorem exists_excision_operator {U V : Set X} (hUV : interior U ∪ interior V = Set.univ) :
    ∃ D : ∀ n, singularChain X n →ₗ[ℤ] singularChain X (n + 1),
      (∀ (n : ℕ) (c : singularChain X n), c ∈ singularChainsIn X U n → D n c = 0) ∧
      (∀ (n : ℕ) (c : singularChain X n), c ∈ singularChainsIn X V n → D n c = 0) ∧
      ∀ (n : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌),
        Finsupp.single σ 1 -
            SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) (n + 1)
              (D (n + 1) (Finsupp.single σ 1)) -
            D n (SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) n
              (Finsupp.single σ 1)) ∈
          singularChainsIn X U (n + 1) ⊔ singularChainsIn X V (n + 1) := by
  classical
  have h𝒰 : ⋃ W ∈ ({U, V} : Set (Set X)), interior W = Set.univ := by
    rw [Set.biUnion_pair]
    exact hUV
  obtain ⟨D, hD0, -, hD2⟩ :=
    SingularSubdivision.exists_homotopy_operator (X := TopCat.of X) (𝒰 := {U, V}) h𝒰
  have hkill : ∀ W ∈ ({U, V} : Set (Set X)), ∀ (n : ℕ) (c : singularChain X n),
      c ∈ singularChainsIn X W n → D n c = 0 := by
    intro W hW n c hc
    rw [mem_singularChainsIn_iff] at hc
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun σ hσ => ?_
    rw [← Finsupp.smul_single_one, map_smul,
      hD0 n σ ⟨W, hW, Set.range_subset_iff.2 (hc σ hσ)⟩, smul_zero]
  refine ⟨D, hkill U (Set.mem_insert _ _), hkill V (Set.mem_insert_of_mem _ rfl),
    fun n σ => ?_⟩
  set c : singularChain X (n + 1) :=
    Finsupp.single σ 1 -
      SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) (n + 1)
        (D (n + 1) (Finsupp.single σ 1)) -
      D n (SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) n
        (Finsupp.single σ 1)) with hc
  have hsupp : ∀ τ ∈ c.support,
      (∀ s, SingularSimplex.toMap τ s ∈ U) ∨ ∀ s, SingularSimplex.toMap τ s ∈ V := by
    intro τ hτ
    obtain ⟨W, hW, hτW⟩ := hD2 n σ τ hτ
    rcases hW with rfl | rfl
    · exact Or.inl fun s => hτW ⟨s, rfl⟩
    · exact Or.inr fun s => hτW ⟨s, rfl⟩
  rw [← Finsupp.sum_single c]
  refine Submodule.sum_mem _ fun τ hτ => ?_
  rcases hsupp τ hτ with h | h
  · exact Submodule.mem_sup_left (single_mem_singularChainsIn_of_forall_mem τ h _)
  · exact Submodule.mem_sup_right (single_mem_singularChainsIn_of_forall_mem τ h _)

/-- A cochain of `X` whose pull-back along an embedding `ι` vanishes is a relative cochain of
`X` relative to the image of `ι`. -/
theorem mem_relativeCochains_range_of_singularCochainMap_eq_zero {W : Type u}
    [TopologicalSpace W] {ι : C(W, X)} (hι : Topology.IsEmbedding ι) {n : ℕ}
    {θ : singularCochain X A n} (h : singularCochainMap R A n ι θ = 0) :
    θ ∈ relativeCochains R X A (Set.range ι) n := by
  refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
  obtain ⟨c', hc'⟩ := exists_singularChainPush_eq_of_isEmbedding hι
    (single_mem_singularChainsIn_of_forall_mem σ hσ 1)
  have h1 : θ σ = Finsupp.linearCombination ℤ θ (Finsupp.single σ 1) := by
    rw [Finsupp.linearCombination_single, one_smul]
  rw [h1, ← hc', linearCombination_singularChainPush]
  have h2 : θ ∘ singularSimplexMap n ι = singularCochainMap R A n ι θ := rfl
  rw [h2, h]
  simp

/-- The relation between a cochain and the homotopy operator of small simplices: a cochain
`θ` of positive degree which vanishes on the singular simplices lying in `U` and on those lying
in `V` takes on a simplex `σ` the value of its coboundary on `D σ` plus its value on `D ∂ σ`. -/
theorem apply_eq_of_excision_operator {U V : Set X} {k : ℕ}
    (D : ∀ n, singularChain X n →ₗ[ℤ] singularChain X (n + 1))
    (hD : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌,
      Finsupp.single σ 1 -
          SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) (k + 1)
            (D (k + 1) (Finsupp.single σ 1)) -
          D k (SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) k
            (Finsupp.single σ 1)) ∈
        singularChainsIn X U (k + 1) ⊔ singularChainsIn X V (k + 1))
    {θ : singularCochain X A (k + 1)} (hU : θ ∈ relativeCochains R X A U (k + 1))
    (hV : θ ∈ relativeCochains R X A V (k + 1))
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) :
    θ σ = Finsupp.linearCombination ℤ (singularCoboundary R X A (k + 1) θ)
        (D (k + 1) (Finsupp.single σ 1)) +
      Finsupp.linearCombination ℤ θ
        (D k (SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) k
          (Finsupp.single σ 1))) := by
  obtain ⟨cU, hcU, cV, hcV, hsum⟩ := Submodule.mem_sup.1 (hD σ)
  have hzero : Finsupp.linearCombination ℤ θ (cU + cV) = 0 := by
    rw [map_add, linearCombination_eq_zero_of_mem_relativeCochains hU hcU,
      linearCombination_eq_zero_of_mem_relativeCochains hV hcV, add_zero]
  rw [hsum, map_sub, map_sub, Finsupp.linearCombination_single, one_smul,
    ← linearCombination_singularCoboundary_eq_intBoundary (R := R), sub_sub, sub_eq_zero]
    at hzero
  exact hzero

/-- A cocycle of positive degree which vanishes on the singular simplices lying in `U` and on
those lying in `V` is the coboundary of its composite with the homotopy operator of small
simplices. -/
theorem eq_singularCoboundary_of_excision_operator {U V : Set X} {k : ℕ}
    (D : ∀ n, singularChain X n →ₗ[ℤ] singularChain X (n + 1))
    (hD : ∀ σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌,
      Finsupp.single σ 1 -
          SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) (k + 1)
            (D (k + 1) (Finsupp.single σ 1)) -
          D k (SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of X)) k
            (Finsupp.single σ 1)) ∈
        singularChainsIn X U (k + 1) ⊔ singularChainsIn X V (k + 1))
    {θ : singularCochain X A (k + 1)} (hU : θ ∈ relativeCochains R X A U (k + 1))
    (hV : θ ∈ relativeCochains R X A V (k + 1))
    (hθ : singularCoboundary R X A (k + 1) θ = 0) :
    θ = singularCoboundary R X A k
      (fun τ => Finsupp.linearCombination ℤ θ (D k (Finsupp.single τ 1))) := by
  funext σ
  have h1 : ∀ ψ : singularCochain X A (k + 1),
      ψ σ = Finsupp.linearCombination ℤ ψ (Finsupp.single σ 1) := fun ψ => by
    rw [Finsupp.linearCombination_single, one_smul]
  rw [h1 (singularCoboundary R X A k _), linearCombination_singularCoboundary_eq_intBoundary,
    linearCombination_linearCombination_single,
    apply_eq_of_excision_operator (R := R) D hD hU hV σ, hθ]
  simp

variable (R A)

/-- **Excision.**  Let `ι : W → X` be an embedding and `V` a subset of `X` such that the
interiors of the image of `ι` and of `V` cover `X`.  Then `ι` induces a bijection
`H^n(X, V; A) → H^n(W, ι⁻¹(V); A)`.  For `W` a subspace of `X` this is excision of the
complement of `W`, whose closure lies in the interior of `V`. -/
theorem relativeCohomology.bijective_map_excision {W : Type u} [TopologicalSpace W]
    (ι : C(W, X)) (hι : Topology.IsEmbedding ι) (V : Set X)
    (hUV : interior (Set.range ι) ∪ interior V = Set.univ) (n : ℕ)
    (hm : Set.MapsTo ι (ι ⁻¹' V) V) :
    Function.Bijective (relativeCohomology.map R A n ι hm) := by
  obtain ⟨D, hDU, hDV, hD⟩ := exists_excision_operator hUV
  have hιinj : Function.Injective ι := hι.injective
  -- a cochain composed with `D` vanishes on the simplices in `V` and on those in the image
  have hcompV : ∀ (k : ℕ) (θ : singularCochain X A (k + 1)),
      (fun τ => Finsupp.linearCombination ℤ θ (D k (Finsupp.single τ 1))) ∈
        relativeCochains R X A V k := by
    intro k θ
    refine mem_relativeCochains_iff_forall.2 fun τ hτ => ?_
    rw [hDV k _ (single_mem_singularChainsIn_of_forall_mem τ hτ 1), map_zero]
  have hcompU : ∀ (k : ℕ) (θ : singularCochain X A (k + 1)),
      singularCochainMap R A k ι
        (fun τ => Finsupp.linearCombination ℤ θ (D k (Finsupp.single τ 1))) = 0 := by
    intro k θ
    funext τ
    rw [singularCochainMap_apply]
    have hτ : ∀ s, SingularSimplex.toMap
        ((TopCat.toSSet.map (TopCat.ofHom ι)).app (op ⦋k⦌) τ) s ∈ Set.range ι :=
      fun s => ⟨SingularSimplex.toMap τ s, (toMap_toSSet_map ι τ s).symm⟩
    rw [hDU k _ (single_mem_singularChainsIn_of_forall_mem _ hτ 1), map_zero]
    rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff] at hc
    rw [relativeCohomology.mk_eq_zero_iff]
    change singularCochainMap R A n ι (φ : singularCochain X A n) ∈
      relativeCoboundaries R W A (ι ⁻¹' V) n at hc
    have hφV : (φ : singularCochain X A n) ∈ relativeCochains R X A V n := φ.2.1
    have hφc : singularCoboundary R X A n (φ : singularCochain X A n) = 0 := φ.2.2
    cases n with
    | zero =>
      rw [mem_relativeCoboundaries_zero_iff] at hc ⊢
      have hφU := mem_relativeCochains_range_of_singularCochainMap_eq_zero hι hc
      funext σ
      obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
      have ha : a ∈ interior (Set.range ι) ∪ interior V := hUV ▸ Set.mem_univ a
      rcases ha with ha | ha
      · exact relativeCochains_zero_vertexAt hφU (interior_subset ha)
      · exact relativeCochains_zero_vertexAt hφV (interior_subset ha)
    | succ k =>
      obtain ⟨η, hη, hηφ⟩ := mem_relativeCoboundaries_succ_iff.1 hc
      have hηV : singularCochainExtend R A k ι η ∈ relativeCochains R X A V k :=
        singularCochainExtend_mem_relativeCochains k ι hιinj subset_rfl hη
      -- the cocycle minus the coboundary of the extension vanishes on small simplices
      have hV : (φ : singularCochain X A (k + 1)) -
          singularCoboundary R X A k (singularCochainExtend R A k ι η) ∈
          relativeCochains R X A V (k + 1) :=
        Submodule.sub_mem _ hφV (singularCoboundary_mem_relativeCochains_of_mem hηV)
      have hU : (φ : singularCochain X A (k + 1)) -
          singularCoboundary R X A k (singularCochainExtend R A k ι η) ∈
          relativeCochains R X A (Set.range ι) (k + 1) := by
        refine mem_relativeCochains_range_of_singularCochainMap_eq_zero hι ?_
        rw [map_sub, singularCochainMap_singularCoboundary,
          singularCochainMap_singularCochainExtend k ι hιinj, hηφ, sub_self]
      have hc' : singularCoboundary R X A (k + 1) ((φ : singularCochain X A (k + 1)) -
          singularCoboundary R X A k (singularCochainExtend R A k ι η)) = 0 := by
        rw [map_sub, hφc, singularCoboundary_sq_apply, sub_zero]
      have key := eq_singularCoboundary_of_excision_operator D (hD k) hU hV hc'
      refine mem_relativeCoboundaries_succ_iff.2 ⟨singularCochainExtend R A k ι η +
        (fun τ => Finsupp.linearCombination ℤ ((φ : singularCochain X A (k + 1)) -
          singularCoboundary R X A k (singularCochainExtend R A k ι η))
            (D k (Finsupp.single τ 1))), Submodule.add_mem _ hηV (hcompV k _), ?_⟩
      rw [map_add, ← key, add_sub_cancel]
  · intro c
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hψV : singularCochainExtend R A n ι (ψ : singularCochain W A n) ∈
        relativeCochains R X A V n :=
      singularCochainExtend_mem_relativeCochains n ι hιinj subset_rfl ψ.2.1
    have hres : singularCochainMap R A n ι
        (singularCochainExtend R A n ι (ψ : singularCochain W A n)) = ψ :=
      singularCochainMap_singularCochainExtend n ι hιinj _
    have hV : singularCoboundary R X A n
        (singularCochainExtend R A n ι (ψ : singularCochain W A n)) ∈
        relativeCochains R X A V (n + 1) :=
      singularCoboundary_mem_relativeCochains_of_mem hψV
    have hU : singularCoboundary R X A n
        (singularCochainExtend R A n ι (ψ : singularCochain W A n)) ∈
        relativeCochains R X A (Set.range ι) (n + 1) := by
      refine mem_relativeCochains_range_of_singularCochainMap_eq_zero hι ?_
      rw [singularCochainMap_singularCoboundary, hres]
      exact ψ.2.2
    have key := eq_singularCoboundary_of_excision_operator D (hD n) hU hV
      (singularCoboundary_sq_apply R X A n _)
    have hφ : singularCochainExtend R A n ι (ψ : singularCochain W A n) -
        (fun τ => Finsupp.linearCombination ℤ (singularCoboundary R X A n
          (singularCochainExtend R A n ι (ψ : singularCochain W A n)))
            (D n (Finsupp.single τ 1))) ∈ relativeCocycles R X A V n := by
      refine mem_relativeCocycles_iff.2 ⟨Submodule.sub_mem _ hψV (hcompV n _), ?_⟩
      rw [map_sub, ← key, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨_, hφ⟩, ?_⟩
    rw [relativeCohomology.map_mk]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change singularCochainMap R A n ι (singularCochainExtend R A n ι
      (ψ : singularCochain W A n) - (fun τ => Finsupp.linearCombination ℤ
        (singularCoboundary R X A n (singularCochainExtend R A n ι
          (ψ : singularCochain W A n))) (D n (Finsupp.single τ 1)))) = ψ
    rw [map_sub, hres, hcompU n _, sub_zero]

end AlgebraicTopology
