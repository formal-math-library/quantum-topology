/-
Pairs of spaces with finitely generated cohomology.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.CocycleGlue
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finiteness of the cohomology of a pair of spaces

The cohomology of a pair of spaces is finitely generated in degrees `0` and `1`, if the space is
compact apart from finitely many simply connected ends.

## Main statements

* `StatementNotions.OpenModuli.finite_relCohomology_of_cover`
* `StatementNotions.OpenModuli.finite_relCohomology_of_ends`
-/

open Set Topology
open LinearMap (ker)

universe u

namespace StatementNotions.OpenModuli

variable {S : Type u} [TopologicalSpace S] {A : Set S}

/-- The cohomology of a pair of spaces is finitely generated in degrees `0` and `1`, if the space
has a finite cover by simply connected sets and finitely many points meet the overlaps. -/
theorem finite_relCohomology_of_cover {ι : Type*} [Finite ι] {U V : ι → Set S}
    (hU : ∀ i, IsPathConnected (U i)) (hUs : ∀ i, IsRelSimplyConnected (U i))
    (hV : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ U i) (hc : ∀ x, ∃ i, x ∈ V i) {F : Set S}
    [Finite F] (hF : ∀ i j, i ≠ j → ∀ x ∈ V i ∩ V j, ∃ y ∈ F, JoinedIn (U i ∩ U j) x y)
    (hFA : ∀ x ∈ A, ∃ y ∈ F, JoinedIn A x y) :
    Module.Finite ℤ (ker (relCoboundary A)) ∧
      Module.Finite ℤ (relCocycles A ⧸ LinearMap.range (relCoboundary A)) := by
  choose b hb hbj using hU
  constructor
  · let Ψ : ker (relCoboundary A) →ₗ[ℤ] ι → ℤ :=
      { toFun := fun f i => f.1.1 (b i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine Module.Finite.of_injective Ψ ((injective_iff_map_eq_zero Ψ).2 fun f hf =>
      Subtype.ext (Subtype.ext (funext fun x => ?_)))
    obtain ⟨i, hi⟩ := hc x
    have h1 : f.1.1 x - f.1.1 (b i) = 0 :=
      congrFun (congrFun (congrFun (congrArg Subtype.val f.2) (b i)) x)
        (hbj i (hVU i hi)).somePath
    have h2 : f.1.1 (b i) = 0 := congrFun hf i
    exact (sub_eq_zero.1 h1).trans h2
  · classical
    let φ : (∀ x y : S, Path x y → ℤ) → ι → S → ℤ := fun c i x =>
      if h : x ∈ U i then c _ _ (hbj i h).somePath else 0
    let Φ : relCocycles A →ₗ[ℤ] ι × F → ℤ :=
      { toFun := fun c q => φ c.1 q.1 q.2
        map_add' := fun c e => funext fun q => by
          simp only [φ, Pi.add_apply]
          split_ifs
          · rfl
          · rfl
        map_smul' := fun r c => funext fun q => by
          simp only [φ, Pi.smul_apply]
          split_ifs
          · rfl
          · simp }
    have key : ∀ (c : relCocycles A) (i : ι) {x y : S} (p : Path x y), (∀ t, p t ∈ U i) →
        c.1 _ _ p = φ c.1 i y - φ c.1 i x := fun c i x y p hp => by
      have hx : x ∈ U i := by simpa using hp 0
      have hy : y ∈ U i := by simpa using hp 1
      have h := c.2.homotopic (hUs i ((hbj i hx).somePath.trans p) (hbj i hy).somePath
        (fun t => by
          rw [Path.trans_apply]
          split_ifs
          · exact (hbj i hx).somePath_mem _
          · exact hp _) fun t => (hbj i hy).somePath_mem t)
      rw [c.2.trans] at h
      simp only [φ, dif_pos hx, dif_pos hy, ← h]
      abel
    have hker : ker Φ ≤ LinearMap.range (relCoboundary A) := fun c hcΦ => by
      have h0 : ∀ i, ∀ y ∈ F, φ c.1 i y = 0 := fun i y hy => congrFun hcΦ (i, ⟨y, hy⟩)
      have h1 : ∀ i j x, x ∈ V i → x ∈ V j → φ c.1 i x = φ c.1 j x := fun i j x hi hj => by
        rcases eq_or_ne i j with rfl | hij
        · rfl
        obtain ⟨y, hy, hxy⟩ := hF i j hij x ⟨hi, hj⟩
        have h2 := key c i hxy.somePath fun t => (hxy.somePath_mem t).1
        have h3 := key c j hxy.somePath fun t => (hxy.somePath_mem t).2
        rw [h0 i y hy] at h2
        rw [h0 j y hy] at h3
        omega
      choose k hk using hc
      let g : S → ℤ := fun x => φ c.1 (k x) x
      have hg : ∀ i x, x ∈ V i → g x = φ c.1 i x := fun i x hx => h1 _ _ x (hk x) hx
      have hc' : IsRelCocycle ∅ c.1 := ⟨c.2.trans, c.2.homotopic, fun p hp => (hp 0).elim⟩
      let e : relCocycles (∅ : Set S) :=
        ⟨c.1, hc'⟩ - relCoboundary ∅ ⟨g, fun _ hx => absurd hx (notMem_empty _)⟩
      have he : ∀ {x y : S} (p : Path x y), c.1 _ _ p = g y - g x := fun p => sub_eq_zero.1
        (e.2.eq_zero_of_iUnion hV (B := univ) (fun x _ => mem_iUnion.2 ⟨k x, hk x⟩)
          (fun i x y q _ hq => by
            change c.1 _ _ q - (g y - g x) = 0
            rw [key c i q fun t => hVU i (hq t), hg i x (by simpa using hq 0),
              hg i y (by simpa using hq 1), sub_self]) p fun _ => mem_univ _)
      refine ⟨⟨g, fun x hx => ?_⟩, Subtype.ext (funext fun x => funext fun y => funext fun p =>
        (he p).symm)⟩
      obtain ⟨y, hy, hxy⟩ := hFA x hx
      have h2 := he hxy.somePath
      rw [c.2.eq_zero _ hxy.somePath_mem] at h2
      have h3 : g y = 0 := h0 _ y hy
      omega
    have : Module.Finite ℤ (relCocycles A ⧸ ker Φ) :=
      Module.Finite.equiv Φ.quotKerEquivRange.symm
    exact Module.Finite.of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)

/-- The image of a simply connected space under an open embedding is relatively simply connected. -/
theorem isRelSimplyConnected_range {H : Type*} [TopologicalSpace H] [SimplyConnectedSpace H]
    {i : H → S} (hi : IsOpenEmbedding i) : IsRelSimplyConnected (range i) := fun _ _ p q hp hq =>
  Path.Homotopic.of_forall_eq (p' := (liftPath hi p hp).map hi.continuous)
    (q' := (liftPath hi q hq).map hi.continuous) (fun t => (apply_liftPath hi p hp t).symm)
    (fun t => (apply_liftPath hi q hq t).symm)
    ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨i, hi.continuous⟩)

/-- A compact subset of an open set meets finitely many of its path components. -/
theorem exists_finite_joinedIn [LocallyPathConnectedSpace S] {K O : Set S} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) : ∃ F : Set S, F.Finite ∧ ∀ x ∈ K, ∃ y ∈ F, JoinedIn O x y := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => pathComponentIn O x) fun x hx =>
    (hO.pathComponentIn x).mem_nhds (mem_pathComponentIn_self (hKO hx))
  refine ⟨t, t.finite_toSet, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
  exact ⟨y, hy, JoinedIn.symm hxy⟩

/-- The cohomology of a pair of spaces is finitely generated in degrees `0` and `1`, if the space is
compact apart from finitely many simply connected parts with finitely many overlaps. -/
theorem finite_relCohomology_of_parts [T2Space S] [LocallyCompactSpace S]
    [LocallyPathConnectedSpace S] (hS : SemilocallySimplyConnected S) {κ : Type*} [Finite κ]
    {E C : κ → Set S} (hEo : ∀ k, IsOpen (E k)) (hE : ∀ k, IsPathConnected (E k))
    (hEs : ∀ k, IsRelSimplyConnected (E k)) (hCE : ∀ k, C k ⊆ E k) (hC : ∀ k, IsClosed (C k))
    (hCC : ∀ k l, k ≠ l →
      ∃ G : Set S, G.Finite ∧ ∀ x ∈ C k ∩ C l, ∃ y ∈ G, JoinedIn (E k ∩ E l) x y)
    (hK : IsCompact (⋃ k, interior (C k))ᶜ) {F : Set S} (hF : F.Finite)
    (hFA : ∀ x ∈ A, ∃ y ∈ F, JoinedIn A x y) :
    Module.Finite ℤ (ker (relCoboundary A)) ∧
      Module.Finite ℤ (relCocycles A ⧸ LinearMap.range (relCoboundary A)) := by
  choose U hUo hxU _ hU hUs using fun x : S =>
    hS.exists_isOpen_isPathConnected (Filter.univ_mem (f := 𝓝 x))
  choose D hD hxD hDU using fun x => exists_compact_subset (hUo x) (hxU x)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x => interior (D x)) fun x _ =>
    isOpen_interior.mem_nhds (hxD x)
  let U' : κ ⊕ t → Set S := Sum.elim E fun x => U x
  let C' : κ ⊕ t → Set S := Sum.elim C fun x => D x
  have hUo' : ∀ i, IsOpen (U' i) := Sum.rec hEo fun x => hUo x
  have hCU' : ∀ i, C' i ⊆ U' i := Sum.rec hCE fun x => hDU x
  have h : ∀ i j, IsCompact (C' i ∩ C' j) → ∃ G : Set S, G.Finite ∧ ∀ x ∈ C' i ∩ C' j, ∃ y ∈ G,
      JoinedIn (U' i ∩ U' j) x y := fun i j h =>
    exists_finite_joinedIn h ((hUo' i).inter (hUo' j)) (inter_subset_inter (hCU' i) (hCU' j))
  have hCC' : ∀ i j, ∃ G : Set S, G.Finite ∧ (i ≠ j → ∀ x ∈ C' i ∩ C' j, ∃ y ∈ G,
      JoinedIn (U' i ∩ U' j) x y) := by
    rintro (k | x) (l | y)
    · by_cases hkl : k = l
      · exact ⟨∅, finite_empty, fun h' => (h' (congrArg Sum.inl hkl)).elim⟩
      · exact (hCC k l hkl).imp fun _ hG => ⟨hG.1, fun _ => hG.2⟩
    · exact (h (.inl k) (.inr y) ((hD y).inter_left (hC k))).imp fun _ hG => ⟨hG.1, fun _ => hG.2⟩
    · exact (h (.inr x) (.inl l) ((hD x).inter_right (hC l))).imp fun _ hG => ⟨hG.1, fun _ => hG.2⟩
    · exact (h (.inr x) (.inr y) ((hD x).inter (hD y))).imp fun _ hG => ⟨hG.1, fun _ => hG.2⟩
  choose G hG hGj using hCC'
  have : Finite (F ∪ ⋃ i, ⋃ j, G i j : Set S) :=
    (hF.union (finite_iUnion fun i => finite_iUnion fun j => hG i j)).to_subtype
  refine finite_relCohomology_of_cover (U := U') (V := fun i => interior (C' i))
    (F := F ∪ ⋃ i, ⋃ j, G i j) (Sum.rec hE fun x => hU x) (Sum.rec hEs fun x => hUs x)
    (fun _ => isOpen_interior) (fun i => interior_subset.trans (hCU' i)) (fun x => ?_)
    (fun i j hij x hx => ?_) fun x hx => ?_
  · by_cases hx : x ∈ ⋃ k, interior (C k)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact ⟨.inl k, hk⟩
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      exact ⟨.inr ⟨y, hy⟩, hxy⟩
  · obtain ⟨y, hy, hxy⟩ := hGj i j hij x ⟨interior_subset hx.1, interior_subset hx.2⟩
    exact ⟨y, .inr (mem_iUnion₂.2 ⟨i, j, hy⟩), hxy⟩
  · obtain ⟨y, hy, hxy⟩ := hFA x hx
    exact ⟨y, .inl hy, hxy⟩

/-- The cohomology of a pair of spaces is finitely generated in degrees `0` and `1`, if the space is
compact apart from finitely many simply connected ends. -/
theorem finite_relCohomology_of_ends [T2Space S] [LocallyCompactSpace S]
    [LocallyPathConnectedSpace S] (hS : SemilocallySimplyConnected S) {κ : Type*} [Finite κ]
    {E C : κ → Set S} (hEo : ∀ k, IsOpen (E k)) (hE : ∀ k, IsPathConnected (E k))
    (hEs : ∀ k, IsRelSimplyConnected (E k)) (hCE : ∀ k, C k ⊆ E k) (hC : ∀ k, IsClosed (C k))
    (hCC : ∀ k l, k ≠ l → Disjoint (C k) (C l)) (hK : IsCompact (⋃ k, interior (C k))ᶜ) {F : Set S}
    (hF : F.Finite) (hFA : ∀ x ∈ A, ∃ y ∈ F, JoinedIn A x y) :
    Module.Finite ℤ (ker (relCoboundary A)) ∧
      Module.Finite ℤ (relCocycles A ⧸ LinearMap.range (relCoboundary A)) :=
  finite_relCohomology_of_parts hS hEo hE hEs hCE hC
    (fun k l h => ⟨∅, finite_empty, fun _ hx => (disjoint_left.1 (hCC k l h) hx.1 hx.2).elim⟩) hK hF
    hFA

end StatementNotions.OpenModuli
