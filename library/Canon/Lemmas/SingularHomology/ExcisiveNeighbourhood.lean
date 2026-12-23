/-
Couples that are excisive because their members are deformation retracts of neighbourhoods.
-/
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.SingularHomology.ExcisiveCouple

/-!
# Excisive couples

Two subsets `S` and `T` of a space form an excisive couple when a deformation of `S ∪ T` that
preserves `S` and `T` pushes a neighbourhood of `S` into `S` and a neighbourhood of `T` into `T`.
In particular two subsets that are open in their union form an excisive couple, and so do many
closed subsets, for instance two closed half-spaces.

## Main results

* `AlgebraicTopology.isExcisiveCouple_of_homotopy`: the criterion.
* `AlgebraicTopology.isExcisiveCouple_of_isOpen_preimage`: subsets open in their union.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {S T : Set X}

/-- The chains of a subspace `U` that come from a smaller subspace `S` are the chains of `U`
carried by `S`. -/
theorem range_lmapDomain_subsetInclusion {U : Set X} (h : S ⊆ U) (n : ℕ) :
    LinearMap.range (Finsupp.lmapDomain ℤ ℤ
      ((TopCat.toSSet.map (TopCat.subsetInclusion h)).app (op ⦋n⦌))) =
        singularChainsIn ↥U (Subtype.val ⁻¹' S) n := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    induction a using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | single σ k =>
      have h1 : Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion h)).app
          (op ⦋n⦌)) (Finsupp.single σ k) = Finsupp.single
            ((TopCat.toSSet.map (TopCat.subsetInclusion h)).app (op ⦋n⦌) σ) k :=
        Finsupp.mapDomain_single
      rw [h1]
      exact single_mem_singularChainsIn_of_forall_mem _
        (fun t => (SingularSimplex.toMap σ t).2) k
  · rintro _ ⟨a, rfl⟩
    induction a using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | single σ k =>
      let g : C(↥(Subtype.val ⁻¹' S : Set ↥U), ↥S) := ⟨fun x => ⟨x.1.1, x.2⟩, by fun_prop⟩
      refine ⟨Finsupp.single ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋n⦌) σ) k, ?_⟩
      rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
      rfl

/-- The sums of a chain of `S` and a chain of `T`, as chains of the space `S ∪ T`. -/
theorem sumChains_eq (n : ℕ) : sumChains S T n =
    singularChainsIn ↥(S ∪ T) (Subtype.val ⁻¹' S) n ⊔
      singularChainsIn ↥(S ∪ T) (Subtype.val ⁻¹' T) n := by
  rw [sumChains, range_lmapDomain_subsetInclusion, range_lmapDomain_subsetInclusion]

/-- **Excisive couples from neighbourhoods.**  Let `H` be a deformation of `S ∪ T` that begins
with the identity and preserves `S` and `T`, and let `U ⊇ S` and `V ⊇ T` be subsets of `S ∪ T`
whose interiors cover `S ∪ T` and which `H` pushes into `S` and into `T` at time `1`.  Then
`{S, T}` is an excisive couple. -/
theorem isExcisiveCouple_of_homotopy (H : C(unitInterval × ↥(S ∪ T), ↥(S ∪ T)))
    (h0 : ∀ x, H (0, x) = x) (hS : ∀ x : ↥(S ∪ T), (x : X) ∈ S → ∀ t, (H (t, x) : X) ∈ S)
    (hT : ∀ x : ↥(S ∪ T), (x : X) ∈ T → ∀ t, (H (t, x) : X) ∈ T) {U V : Set ↥(S ∪ T)}
    (hUV : interior U ∪ interior V = Set.univ) (hSU : Subtype.val ⁻¹' S ⊆ U)
    (hTV : Subtype.val ⁻¹' T ⊆ V) (hU : ∀ x ∈ U, (H (1, x) : X) ∈ S)
    (hV : ∀ x ∈ V, (H (1, x) : X) ∈ T) : TopCat.IsExcisiveCouple S T := by
  obtain ⟨D, hDU, hDV, hD⟩ := exists_excision_operator hUV
  refine isExcisiveCouple_of_forall_exists fun n c hc => ?_
  have hD' : ∀ c : singularChain ↥(S ∪ T) (n + 1),
      c - unionBoundary S T (n + 1) (D (n + 1) c) - D n (unionBoundary S T n c) ∈
        singularChainsIn ↥(S ∪ T) U (n + 1) ⊔ singularChainsIn ↥(S ∪ T) V (n + 1) := fun c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      have h1 := Submodule.add_mem _ ha hb
      simp only [map_add]
      convert h1 using 1
      abel
    | single σ k =>
      have h1 := Submodule.smul_mem _ k (hD n σ)
      have h2 : Finsupp.single σ k = k • Finsupp.single σ 1 := by simp
      rw [h2]
      simpa only [map_smul, smul_sub] using h1
  -- the operator vanishes on the boundary of `c`
  have hDc : D n (unionBoundary S T n c) = 0 := by
    rw [sumChains_eq] at hc
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hc
    rw [← hab, map_add, hDU n a (singularChainsIn_mono hSU n ha),
      hDV n b (singularChainsIn_mono hTV n hb), add_zero]
  have h1 := hD' c
  rw [hDc, sub_zero] at h1
  set e := c - unionBoundary S T (n + 1) (D (n + 1) c) with he
  -- the boundary of `e` is the boundary of `c`
  have hde : unionBoundary S T n e = unionBoundary S T n c := by
    rw [he, map_sub, show unionBoundary S T n (unionBoundary S T (n + 1) (D (n + 1) c)) = 0 from
      intBoundary_intBoundary _ n _, sub_zero]
  -- the end of the deformation pushes `e` into the sums
  have hpush : singularChainPush (n + 1) (homotopySlice H 1) e ∈ sumChains S T (n + 1) := by
    rw [sumChains_eq]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
    rw [← hab, map_add]
    exact Submodule.add_mem_sup
      (singularChainPush_mem_singularChainsIn (n + 1) _ (fun x hx => hU x hx) ha)
      (singularChainPush_mem_singularChainsIn (n + 1) _ (fun x hx => hV x hx) hb)
  have hprism : prismOperator H n (unionBoundary S T n e) ∈ sumChains S T (n + 1) := by
    rw [hde]
    rw [sumChains_eq] at hc ⊢
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hc
    rw [← hab, map_add]
    exact Submodule.add_mem_sup
      (prismOperator_mem_singularChainsIn H n (fun x hx t => hS x hx t) ha)
      (prismOperator_mem_singularChainsIn H n (fun x hx t => hT x hx t) hb)
  have hid : singularChainPush (n + 1) (homotopySlice H 0) e = e := by
    have h2 : singularSimplexMap (n + 1) (homotopySlice H 0) = id :=
      funext fun σ => SingularSimplex.ext_toMap fun t => by
        rw [toMap_singularSimplexMap]
        exact h0 _
    rw [singularChainPush, h2, Finsupp.lmapDomain_id]
    rfl
  refine ⟨D (n + 1) c - prismOperator H (n + 1) e, ?_⟩
  have h3 : unionBoundary S T (n + 1) (prismOperator H (n + 1) e) =
      singularChainPush (n + 1) (homotopySlice H 1) e - e -
        prismOperator H n (unionBoundary S T n e) := by
    have h4 := singularChainBoundary_prismOperator_succ H n e
    rw [hid] at h4
    exact h4
  have h5 : c - unionBoundary S T (n + 1) (D (n + 1) c - prismOperator H (n + 1) e) =
      singularChainPush (n + 1) (homotopySlice H 1) e -
        prismOperator H n (unionBoundary S T n e) := by
    rw [map_sub, h3, he]
    abel
  rw [h5]
  exact Submodule.sub_mem _ hpush hprism

/-- Two subsets that are open in their union form an excisive couple. -/
theorem isExcisiveCouple_of_isOpen_preimage (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
    (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) : TopCat.IsExcisiveCouple S T :=
  isExcisiveCouple_of_homotopy ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl) (fun _ hx _ => hx)
    (fun _ hx _ => hx) (by
      rw [hS.interior_eq, hT.interior_eq]
      exact Set.eq_univ_of_forall fun x => x.2)
    subset_rfl subset_rfl (fun _ hx => hx) fun _ hx => hx

end AlgebraicTopology
