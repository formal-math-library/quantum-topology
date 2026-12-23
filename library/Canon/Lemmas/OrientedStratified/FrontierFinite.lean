/-
The frontier and finiteness conditions.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Operations

/-!
# The frontier and finiteness conditions

* `OrientedStratified.Stratification.isFrontierFinite_of_cover`: the conditions pass from
  finitely many open pieces to their union.
* `OrientedStratified.Stratification.IsFrontierFinite.preimage`: they pass to a subspace.
* `OrientedStratified.Stratification.IsFrontierFinite.prodHalf`: they pass to products with a
  connected part of the half line.
-/

open Set Filter Topology TopologicalSpace

noncomputable section

universe u

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] {S : Stratification C n X}

/-- A stratum of the induced filtration lies in one difference of the filtration, inside `U`. -/
theorem subset_of_mem_strataIn {U A : Set X} (hA : A ∈ S.strataIn U) :
    ∃ j, A ⊆ S.stratum j ∩ U := by
  obtain ⟨j, x, -, rfl⟩ := hA
  exact ⟨j, connectedComponentIn_subset _ _⟩

/-- A stratum is the component of each of its points. -/
theorem eq_component_of_mem_strataIn {U A : Set X} (hA : A ∈ S.strataIn U) {j : ℕ} {y : X}
    (hy : y ∈ A) (hj : y ∈ S.stratum j) : A = connectedComponentIn (S.stratum j ∩ U) y := by
  obtain ⟨i, x, -, rfl⟩ := hA
  obtain rfl := S.stratum_unique (connectedComponentIn_subset _ _ hy).1 hj
  exact (connectedComponentIn_eq hy)

/-- Every point of `U` lies in a stratum. -/
theorem exists_mem_strataIn (S : Stratification C n X) {U : Set X} {y : X} (hy : y ∈ U) :
    ∃ A ∈ S.strataIn U, y ∈ A := by
  obtain ⟨j, hj⟩ := S.exists_mem_stratum y
  exact ⟨_, ⟨j, y, ⟨hj, hy⟩, rfl⟩, mem_connectedComponentIn ⟨hj, hy⟩⟩

/-- Two strata with a common point are equal. -/
theorem strataIn_eq_of_mem {U A B : Set X} (hA : A ∈ S.strataIn U) (hB : B ∈ S.strataIn U)
    {y : X} (hyA : y ∈ A) (hyB : y ∈ B) : A = B := by
  obtain ⟨j, hj⟩ := S.exists_mem_stratum y
  rw [eq_component_of_mem_strataIn hA hyA hj, eq_component_of_mem_strataIn hB hyB hj]

/-- A point of a difference that is in the closure of a stratum of it lies in the stratum. -/
theorem mem_of_mem_closure {U : Set X} {j : ℕ} {x y : X} (hx : x ∈ S.stratum j ∩ U)
    (hy : y ∈ S.stratum j ∩ U) (h : y ∈ closure (connectedComponentIn (S.stratum j ∩ U) x)) :
    y ∈ connectedComponentIn (S.stratum j ∩ U) x := by
  have hpre : IsPreconnected (insert y (connectedComponentIn (S.stratum j ∩ U) x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset h subset_closure)
  exact hpre.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hy (connectedComponentIn_subset _ _)) (mem_insert _ _)

section Cover

variable {ι : Type*} [Finite ι] {W : ι → Type u} [∀ i, TopologicalSpace (W i)]
  (T : ∀ i, Stratification C n (W i)) (f : ∀ i, W i → X) (hf : ∀ i, IsOpenEmbedding (f i))
  {U : Set X} (hU : ∀ x ∈ U, ∃ i, x ∈ range (f i))
  (hstr : ∀ i j y, f i y ∈ S.stratum j ↔ y ∈ (T i).stratum j)
  (h : ∀ i, (T i).IsFrontierFinite (f i ⁻¹' U))

include hf hU hstr h

/-- The frontier and finiteness conditions pass from finitely many open pieces to their union. -/
theorem isFrontierFinite_of_cover : S.IsFrontierFinite U := by
  -- every stratum of a piece lies in one of the union
  have hpiece : ∀ i, ∀ A' ∈ (T i).strataIn (f i ⁻¹' U), ∀ A ∈ S.strataIn U, ∀ y ∈ A',
      f i y ∈ A → f i '' A' ⊆ A := by
    intro i A' hA' A hA y hy hyA
    obtain ⟨j, hj⟩ := S.exists_mem_stratum (f i y)
    rw [eq_component_of_mem_strataIn hA hyA hj]
    refine IsPreconnected.subset_connectedComponentIn ?_ (mem_image_of_mem _ hy) ?_
    · obtain ⟨k, x, -, rfl⟩ := hA'
      exact isPreconnected_connectedComponentIn.image _ (hf i).continuous.continuousOn
    · rintro _ ⟨z, hz, rfl⟩
      rw [eq_component_of_mem_strataIn hA' hy ((hstr i j y).1 hj)] at hz
      have := connectedComponentIn_subset _ _ hz
      exact ⟨(hstr i j z).2 this.1, this.2⟩
  refine ⟨fun A hA B hB hAB => ?_, ?_⟩
  · obtain ⟨j, hAj⟩ := subset_of_mem_strataIn hA
    -- closure in a piece of the trace of `B`
    have hcl : ∀ i y, f i y ∈ closure B → y ∈ closure (f i ⁻¹' B) := fun i y hy => by
      rw [← (hf i).isOpenMap.preimage_closure_eq_closure_preimage (hf i).continuous]
      exact hy
    have hdich : ∀ i, ∀ A' ∈ (T i).strataIn (f i ⁻¹' U), ∀ y ∈ A', f i y ∈ closure B →
        f i '' A' ⊆ closure B := by
      intro i A' hA' y hy hyB
      let 𝓑 := {B' ∈ (T i).strataIn (f i ⁻¹' U) | f i '' B' ⊆ B}
      have hsub : f i ⁻¹' B ⊆ ⋃ B' ∈ 𝓑, B' := fun z hz => by
        obtain ⟨B', hB', hzB'⟩ := (T i).exists_mem_strataIn
          (U := f i ⁻¹' U) (y := z) ((subset_of_mem_strataIn hB).choose_spec hz).2
        exact mem_biUnion ⟨hB', hpiece i B' hB' B hB z hzB' hz⟩ hzB'
      have hy' := closure_mono hsub (hcl i y hyB)
      rw [((h i).2.subset fun B' hB' => hB'.1).closure_biUnion] at hy'
      obtain ⟨B', hB', hyB'⟩ := mem_iUnion₂.1 hy'
      rintro _ ⟨z, hz, rfl⟩
      have := (h i).1 A' hA' B' hB'.1 ⟨y, hy, hyB'⟩ hz
      exact closure_mono hB'.2 (image_closure_subset_closure_image (hf i).continuous
        ⟨z, this, rfl⟩)
    -- the pieces' strata in `A` that miss the closure of `B`
    let 𝓐 : ∀ i, Set (Set (W i)) := fun i =>
      {A' ∈ (T i).strataIn (f i ⁻¹' U) | f i '' A' ⊆ A ∧ ¬ f i '' A' ⊆ closure B}
    let O := ⋃ i, f i '' (closure (⋃ A' ∈ 𝓐 i, A'))ᶜ
    have hO : IsOpen O :=
      isOpen_iUnion fun i => (hf i).isOpenMap _ isClosed_closure.isOpen_compl
    have hcov : A ⊆ O ∪ (closure B)ᶜ := fun a ha => by
      by_cases haB : a ∈ closure B
      · obtain ⟨i, y, rfl⟩ := hU a (hAj ha).2
        refine Or.inl (mem_iUnion.2 ⟨i, y, fun hy => ?_, rfl⟩)
        rw [((h i).2.subset fun A' hA' => hA'.1).closure_biUnion] at hy
        obtain ⟨A', hA', hyA'⟩ := mem_iUnion₂.1 hy
        obtain ⟨k, x, hx, rfl⟩ := hA'.1
        have hyj : y ∈ (T i).stratum j := (hstr i j y).1 (hAj ha).1
        have hxj : f i x ∈ S.stratum j :=
          (hAj (hA'.2.1 ⟨x, mem_connectedComponentIn hx, rfl⟩)).1
        obtain rfl := (T i).stratum_unique hx.1 ((hstr i j x).1 hxj)
        have := mem_of_mem_closure hx ⟨hyj, (hAj ha).2⟩ hyA'
        exact hA'.2.2 (hdich i _ hA'.1 y this haB)
      · exact Or.inr haB
    by_contra hsub
    obtain ⟨a, ha, haB⟩ := not_subset.1 hsub
    obtain ⟨b, hb, hbB⟩ := hAB
    have hpre : IsPreconnected A := by
      obtain ⟨k, x, -, rfl⟩ := hA
      exact isPreconnected_connectedComponentIn
    obtain ⟨c, hc, hcO, hcB⟩ := hpre O (closure B)ᶜ hO isClosed_closure.isOpen_compl hcov
      ⟨b, hb, (hcov hb).resolve_right fun h' => h' hbB⟩ ⟨a, ha, haB⟩
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hcO
    obtain ⟨A', hA', hyA'⟩ := (T i).exists_mem_strataIn (U := f i ⁻¹' U) (y := y) (hAj hc).2
    refine hy (subset_closure (mem_biUnion ⟨hA', hpiece i A' hA' A hA y hyA' hc, ?_⟩ hyA'))
    exact fun h' => hcB (h' ⟨y, hyA', rfl⟩)
  · refine ((finite_iUnion fun i => (h i).2.image fun A' => (i, f i '' A')).image
      (fun p : ι × Set X => {x | ∃ j, ∃ z ∈ p.2 ∩ S.stratum j,
        x ∈ connectedComponentIn (S.stratum j ∩ U) z})).subset fun A hA => ?_
    obtain ⟨j, a, ha, rfl⟩ := hA
    obtain ⟨i, y, rfl⟩ := hU a ha.2
    obtain ⟨A', hA', hy⟩ := (T i).exists_mem_strataIn (U := f i ⁻¹' U) (y := y) ha.2
    refine ⟨(i, f i '' A'), mem_iUnion.2 ⟨i, A', hA', rfl⟩, ?_⟩
    ext x
    refine ⟨fun ⟨k, z, ⟨hz, hzk⟩, hx⟩ => ?_, fun hx =>
      ⟨j, f i y, ⟨⟨y, hy, rfl⟩, ha.1⟩, hx⟩⟩
    have hzA := hpiece i A' hA' _ ⟨j, f i y, ha, rfl⟩ y hy (mem_connectedComponentIn ha) hz
    obtain rfl := S.stratum_unique hzk (connectedComponentIn_subset _ _ hzA).1
    rwa [connectedComponentIn_eq hzA]

end Cover

/-- The frontier and finiteness conditions pass to an embedded subspace containing `U`. -/
theorem IsFrontierFinite.preimage {T : Stratification C n Y} {f : Y → X} (hf : IsEmbedding f)
    {U : Set X} (hU : U ⊆ range f) (hstr : ∀ j y, f y ∈ S.stratum j ↔ y ∈ T.stratum j)
    (h : S.IsFrontierFinite U) : T.IsFrontierFinite (f ⁻¹' U) := by
  have himg : ∀ j, f '' (T.stratum j ∩ f ⁻¹' U) = S.stratum j ∩ U := fun j => by
    ext x
    refine ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ ⟨(hstr j y).2 hy.1, hy.2⟩, fun hx => ?_⟩
    obtain ⟨y, rfl⟩ := hU hx.2
    exact ⟨y, ⟨(hstr j y).1 hx.1, hx.2⟩, rfl⟩
  have hcomp : ∀ j, ∀ y ∈ T.stratum j ∩ f ⁻¹' U,
      f '' connectedComponentIn (T.stratum j ∩ f ⁻¹' U) y =
        connectedComponentIn (S.stratum j ∩ U) (f y) := fun j y hy => by
    refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
      hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy))
      (himg j ▸ image_mono (connectedComponentIn_subset _ _))) ?_
    have hfy : f y ∈ S.stratum j ∩ U := himg j ▸ mem_image_of_mem _ hy
    have hsub : connectedComponentIn (S.stratum j ∩ U) (f y) ⊆ range f :=
      (connectedComponentIn_subset _ _).trans (inter_subset_right.trans hU)
    have hpre : IsPreconnected (f ⁻¹' connectedComponentIn (S.stratum j ∩ U) (f y)) := by
      rw [← hf.isInducing.isPreconnected_image, image_preimage_eq_of_subset hsub]
      exact isPreconnected_connectedComponentIn
    have hsub' : f ⁻¹' connectedComponentIn (S.stratum j ∩ U) (f y) ⊆ T.stratum j ∩ f ⁻¹' U :=
      fun z hz => ⟨(hstr j z).1 (connectedComponentIn_subset _ _ hz).1,
        (connectedComponentIn_subset _ _ hz).2⟩
    rw [← image_preimage_eq_of_subset hsub]
    exact image_mono (hpre.subset_connectedComponentIn (mem_connectedComponentIn hfy) hsub')
  have hmaps : ∀ A ∈ T.strataIn (f ⁻¹' U), f '' A ∈ S.strataIn U := by
    rintro A ⟨j, y, hy, rfl⟩
    exact ⟨j, f y, himg j ▸ mem_image_of_mem _ hy, hcomp j y hy⟩
  refine ⟨fun A hA B hB hAB => ?_, ?_⟩
  · rw [hf.closure_eq_preimage_closure_image] at hAB ⊢
    obtain ⟨y, hy, hyB⟩ := hAB
    exact fun z hz => h.1 _ (hmaps A hA) _ (hmaps B hB) ⟨f y, ⟨y, hy, rfl⟩, hyB⟩ ⟨z, hz, rfl⟩
  · exact Set.Finite.of_finite_image (h.2.subset (image_subset_iff.2 hmaps))
      hf.injective.image_injective.injOn

/-- The frontier and finiteness conditions pass to products with a connected part of the half
line. -/
theorem IsFrontierFinite.prodHalf {S : Stratification fullSpace n X}
    (h : S.IsFrontierFinite univ) {L : Set (Ici 0 : Set ℝ)} (hL : IsPreconnected L) :
    S.prodHalf.IsFrontierFinite (univ ×ˢ L) := by
  have hcomp : ∀ j, ∀ p ∈ S.prodHalf.stratum (j + 1) ∩ univ ×ˢ L,
      connectedComponentIn (S.prodHalf.stratum (j + 1) ∩ univ ×ˢ L) p =
        connectedComponentIn (S.stratum j ∩ univ) p.1 ×ˢ L := fun j p hp => by
    have hp1 : p.1 ∈ S.stratum j ∩ univ := ⟨mem_stratumOf_prodSkeleton.1 hp.1, trivial⟩
    refine Subset.antisymm (fun q hq => ⟨?_, (connectedComponentIn_subset _ _ hq).2.2⟩) ?_
    · refine (isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn)
        |>.subset_connectedComponentIn ⟨p, mem_connectedComponentIn hp, rfl⟩ ?_ ⟨q, hq, rfl⟩
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨mem_stratumOf_prodSkeleton.1 (connectedComponentIn_subset _ _ hr).1, trivial⟩
    · refine (isPreconnected_connectedComponentIn.prod hL).subset_connectedComponentIn
        ⟨mem_connectedComponentIn hp1, hp.2.2⟩ fun q hq => ⟨?_, trivial, hq.2⟩
      exact mem_stratumOf_prodSkeleton.2 (connectedComponentIn_subset _ _ hq.1).1
  have hmaps : ∀ A ∈ S.prodHalf.strataIn (univ ×ˢ L), ∃ A₀ ∈ S.strataIn univ, A = A₀ ×ˢ L := by
    rintro A ⟨j, p, hp, rfl⟩
    cases j with
    | zero => exact absurd hp.1.1 id
    | succ j => exact ⟨_, ⟨j, p.1, ⟨mem_stratumOf_prodSkeleton.1 hp.1, trivial⟩, rfl⟩, hcomp j p hp⟩
  refine ⟨fun A hA B hB hAB => ?_, (h.2.image fun A₀ => A₀ ×ˢ L).subset fun A hA => ?_⟩
  · obtain ⟨A₀, hA₀, rfl⟩ := hmaps A hA
    obtain ⟨B₀, hB₀, rfl⟩ := hmaps B hB
    rw [closure_prod_eq] at hAB ⊢
    obtain ⟨q, hq, hq'⟩ := hAB
    exact prod_mono (h.1 A₀ hA₀ B₀ hB₀ ⟨q.1, hq.1, hq'.1⟩) subset_closure
  · obtain ⟨A₀, hA₀, rfl⟩ := hmaps A hA
    exact mem_image_of_mem _ hA₀

end OrientedStratified.Stratification
