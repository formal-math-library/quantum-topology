/-
Filling several discs: the boundary circles generate the kernel on abelianised fundamental
groups.
-/
import Canon.Lemmas.Surface.DiscFillingGeneration
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Filling several discs

Let `S` be embedded in a Hausdorff space `Y` as the complement of the open unit discs of finitely
many open embeddings of the plane with pairwise disjoint closed unit discs.  If the images of a
set of classes generate the abelianised fundamental group of `Y`, then these classes and the
classes of the boundary circles of the discs generate the abelianised fundamental group of `S`
(`Surface.closure_abelianization_eq_top_of_compl_discs`).

The proof is an induction on the number of discs.  The complement `Y'` of the last open disc
contains `S` as the complement of the other discs, shrunk into `Y'`; the case of one disc, applied
to `Y'` inside `Y`, adds the class of the last circle, and the induction hypothesis for `S`
inside `Y'` adds the others.
-/

open Metric Set Topology

namespace Surface

/-- Let `ι` map a path-connected space `S` continuously onto the complement of the images of
the open unit disc under finitely many continuous maps `D j` of the plane, each of which carries
the unit circle into the image of `ι`.  Then the ambient space is path-connected. -/
theorem pathConnectedSpace_of_range_eq_compl_discs {Y S : Type*} [TopologicalSpace Y]
    [TopologicalSpace S] [PathConnectedSpace S] {m : ℕ}
    (D : Fin m → EuclideanSpace ℝ (Fin 2) → Y) (hD : ∀ j, Continuous (D j))
    (ι : C(S, Y)) (hrange : Set.range ι = (⋃ j, D j '' ball 0 1)ᶜ)
    (c : Fin m → C(Circle, S)) (hc : ∀ j z, ι (c j z) = D j (circlePlane z)) :
    PathConnectedSpace Y := by
  obtain ⟨x₀⟩ := (PathConnectedSpace.nonempty : Nonempty S)
  have key : ∀ y : Y, Joined (ι x₀) y := by
    intro y
    by_cases hy : y ∈ Set.range ι
    · obtain ⟨s, rfl⟩ := hy
      exact ⟨(PathConnectedSpace.somePath x₀ s).map ι.continuous⟩
    · rw [hrange, notMem_compl_iff, mem_iUnion] at hy
      obtain ⟨j, v, -, rfl⟩ := hy
      have h1 : Joined (ι x₀) (ι (c j 1)) :=
        ⟨(PathConnectedSpace.somePath x₀ (c j 1)).map ι.continuous⟩
      have h2 : Joined (D j (circlePlane 1)) (D j v) :=
        ⟨(PathConnectedSpace.somePath (circlePlane 1) v).map (hD j)⟩
      rw [← hc j 1] at h2
      exact h1.trans h2
  exact ⟨⟨ι x₀⟩, fun x y => (key x).symm.trans (key y)⟩

/-- **Filling several discs.**  Let `D j`, `j < m`, be open embeddings of the plane into a
Hausdorff space `Y` with pairwise disjoint closed unit discs and `ι` an embedding of a
path-connected space `S` onto the complement of their open unit discs, and let `c j` be the
closed curve of `S` that `ι` carries to the unit circle of `D j`.  If the images under `ι` of a
set `T` of classes generate the abelianised fundamental group of `Y`, then `T` and the classes
of the curves `c j` generate the abelianised fundamental group of `S`. -/
theorem closure_abelianization_eq_top_of_compl_discs {Y S : Type*} [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace S] [PathConnectedSpace S] {m : ℕ}
    (D : Fin m → EuclideanSpace ℝ (Fin 2) → Y) (hD : ∀ j, Topology.IsOpenEmbedding (D j))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (ι : C(S, Y)) (hι : Topology.IsEmbedding ι) (hrange : Set.range ι = (⋃ j, D j '' ball 0 1)ᶜ)
    (c : Fin m → C(Circle, S)) (hc : ∀ j z, ι (c j z) = D j (circlePlane z))
    (x₀ : S) (T : Set (Abelianization (FundamentalGroup S x₀)))
    (hT : Subgroup.closure (Abelianization.map (FundamentalGroup.map ι x₀) '' T) = ⊤)
    (γ : Fin m → FundamentalGroup S x₀) (hγ : ∀ j, FundamentalGroup.RepresentsLoop (γ j) (c j)) :
    Subgroup.closure (T ∪ Set.range fun j => Abelianization.of (γ j)) = ⊤ := by
  induction m generalizing Y T with
  | zero =>
    -- without discs `ι` is a homeomorphism
    have hsurj : Function.Surjective ι := by
      rw [← Set.range_eq_univ, hrange]
      simp
    have key : ∀ k : C(S, Y), k = ι → Function.Bijective (FundamentalGroup.map k x₀) →
        Function.Bijective (FundamentalGroup.map ι x₀) := by
      rintro k rfl h
      exact h
    have hbij : Function.Bijective (FundamentalGroup.map ι x₀) :=
      key _ (ContinuousMap.ext fun _ => rfl)
        (FundamentalGroup.map_homeomorph_bijective (hι.toHomeomorphOfSurjective hsurj) x₀)
    have hinj : Function.Injective (Abelianization.map (FundamentalGroup.map ι x₀)) :=
      (MulEquiv.abelianizationCongr (MulEquiv.ofBijective _ hbij)).injective
    have h1 : Subgroup.map (Abelianization.map (FundamentalGroup.map ι x₀))
        (Subgroup.closure T) = ⊤ := by
      rw [MonoidHom.map_closure]
      exact hT
    have h2 : Subgroup.closure T = ⊤ := by
      rw [← Subgroup.comap_map_eq_self_of_injective hinj (Subgroup.closure T), h1,
        Subgroup.comap_top]
    exact top_le_iff.1 (h2.symm.le.trans (Subgroup.closure_mono subset_union_left))
  | succ m ih =>
    -- the other discs are shrunk off the last closed disc
    have hO : IsOpen (D (Fin.last m) '' closedBall 0 1)ᶜ :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).image
        (hD (Fin.last m)).continuous).isClosed.isOpen_compl
    have hsub : ∀ j : Fin m,
        D j.castSucc '' closedBall 0 1 ⊆ (D (Fin.last m) '' closedBall 0 1)ᶜ :=
      fun j => (hdisj (Fin.castSucc_lt_last j).ne).subset_compl_right
    choose E hE hEO hEs hEb hEcb hEsph using fun j : Fin m =>
      exists_isOpenEmbedding_range_subset (hD j.castSucc) hO (hsub j)
    have hmemE : ∀ (j : Fin m) (v : EuclideanSpace ℝ (Fin 2)),
        E j v ∈ (D (Fin.last m) '' ball 0 1)ᶜ := fun j v =>
      compl_subset_compl.2 (image_mono ball_subset_closedBall) (hEO j (mem_range_self v))
    have hmemι : ∀ s : S, ι s ∈ (D (Fin.last m) '' ball 0 1)ᶜ := by
      intro s h2
      have h1 : ι s ∈ (⋃ j, D j '' ball 0 1)ᶜ := hrange ▸ mem_range_self s
      exact h1 (mem_iUnion.2 ⟨Fin.last m, h2⟩)
    -- the complement `Y'` of the last open disc, with `S` and the other discs inside
    let ι' : C(S, ↥(D (Fin.last m) '' ball 0 1)ᶜ) :=
      ⟨fun s => ⟨ι s, hmemι s⟩, ι.continuous.subtype_mk hmemι⟩
    let D' : Fin m → EuclideanSpace ℝ (Fin 2) → ↥(D (Fin.last m) '' ball 0 1)ᶜ :=
      fun j v => ⟨E j v, hmemE j v⟩
    let incl : C(↥(D (Fin.last m) '' ball 0 1)ᶜ, Y) := ⟨Subtype.val, continuous_subtype_val⟩
    have hι' : IsEmbedding ι' := hι.codRestrict _ hmemι
    have hD' : ∀ j, IsOpenEmbedding (D' j) := by
      intro j
      refine ⟨(hE j).toIsEmbedding.codRestrict _ (hmemE j), ?_⟩
      have h1 : range (D' j) = Subtype.val ⁻¹' range (E j) := by
        ext y
        constructor
        · rintro ⟨v, rfl⟩
          exact ⟨v, rfl⟩
        · rintro ⟨v, hv⟩
          exact ⟨v, Subtype.ext hv⟩
      rw [h1]
      exact (hE j).isOpen_range.preimage continuous_subtype_val
    have hmem' : ∀ (j : Fin m) (A : Set (EuclideanSpace ℝ (Fin 2)))
        (y : ↥(D (Fin.last m) '' ball 0 1)ᶜ), y ∈ D' j '' A ↔ (y : Y) ∈ E j '' A := by
      intro j A y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, h⟩
        exact ⟨v, hv, Subtype.ext h⟩
    have hdisj' : Pairwise fun i j =>
        Disjoint (D' i '' closedBall 0 1) (D' j '' closedBall 0 1) := by
      intro i j hij
      refine Set.disjoint_left.2 fun y hyi hyj => ?_
      rw [hmem', hEcb] at hyi hyj
      exact Set.disjoint_left.1 (hdisj fun h => hij (Fin.castSucc_injective m h)) hyi hyj
    have hrange' : Set.range ι' = (⋃ j, D' j '' ball 0 1)ᶜ := by
      ext y
      have h1 : y ∈ Set.range ι' ↔ (y : Y) ∈ Set.range ι := by
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨s, rfl⟩
        · rintro ⟨s, hs⟩
          exact ⟨s, Subtype.ext hs⟩
      rw [h1, hrange]
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · intro h j hy
        rw [hmem', hEb] at hy
        exact h j.castSucc hy
      · intro h j
        induction j using Fin.lastCases with
        | last => exact y.2
        | cast i =>
          intro hy
          exact h i ((hmem' i _ y).2 (by rw [hEb]; exact hy))
    have hc' : ∀ (j : Fin m) (z : Circle), ι' (c j.castSucc z) = D' j (circlePlane z) := by
      intro j z
      refine Subtype.ext ?_
      show ι (c j.castSucc z) = E j (circlePlane z)
      rw [hc, hEs j _ (mem_sphere_zero_iff_norm.2 (norm_circlePlane z))]
    have : PathConnectedSpace ↥(D (Fin.last m) '' ball 0 1)ᶜ :=
      pathConnectedSpace_of_range_eq_compl_discs D' (fun j => (hD' j).continuous) ι' hrange'
        (fun j => c j.castSucc) hc'
    -- one disc: `Y'` inside `Y` gives the class of the last circle
    have hcomp : (FundamentalGroup.map incl (ι' x₀)).comp (FundamentalGroup.map ι' x₀) =
        FundamentalGroup.map ι x₀ :=
      MonoidHom.ext fun p => (FundamentalGroup.map_comp_apply incl ι' x₀ p).symm
    have hT₁ : Subgroup.closure (Abelianization.map (FundamentalGroup.map incl (ι' x₀)) ''
        (Abelianization.map (FundamentalGroup.map ι' x₀) '' T)) = ⊤ := by
      rw [Set.image_image]
      simp only [Abelianization.map_map_apply, hcomp]
      exact hT
    have h4a := closure_abelianization_eq_top_of_compl_disc (D (Fin.last m)) (hD (Fin.last m))
      incl IsEmbedding.subtypeVal Subtype.range_coe (ι'.comp (c (Fin.last m)))
      (fun z => hc (Fin.last m) z) (ι' x₀) (Abelianization.map (FundamentalGroup.map ι' x₀) '' T)
      hT₁ (FundamentalGroup.map ι' x₀ (γ (Fin.last m))) ((hγ (Fin.last m)).map ι')
    have hT₂ : Subgroup.closure (Abelianization.map (FundamentalGroup.map ι' x₀) ''
        (T ∪ {Abelianization.of (γ (Fin.last m))})) = ⊤ := by
      refine top_le_iff.1 (h4a.symm.le.trans (Subgroup.closure_mono ?_))
      rintro a (ha | ha)
      · exact image_mono subset_union_left ha
      · rw [mem_singleton_iff] at ha
        rw [ha]
        exact ⟨Abelianization.of (γ (Fin.last m)), Or.inr rfl, Abelianization.map_of _ _⟩
    -- the induction hypothesis: `S` inside `Y'` gives the other circles
    have hfin := ih D' hD' hdisj' ι' hι' hrange' (fun j => c j.castSucc) hc'
      (T ∪ {Abelianization.of (γ (Fin.last m))}) hT₂ (fun j => γ j.castSucc)
      (fun j => hγ j.castSucc)
    refine top_le_iff.1 (hfin.symm.le.trans (Subgroup.closure_mono ?_))
    rintro a ((ha | ha) | ⟨j, rfl⟩)
    · exact Or.inl ha
    · rw [mem_singleton_iff] at ha
      rw [ha]
      exact Or.inr ⟨Fin.last m, rfl⟩
    · exact Or.inr ⟨j.castSucc, rfl⟩

end Surface
