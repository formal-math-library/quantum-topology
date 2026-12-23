/-
Homeomorphisms of stratified manifolds become smooth along the strata.
-/
import Canon.Lemmas.Manifold.Proofs.SmoothingStep
import Canon.Lemmas.OrientedStratified.LocalDiffeomorphism
import Canon.Lemmas.Topology.EuclideanEmbedding

/-!
# Smoothing along the strata

A homeomorphism of stratified manifolds of dimension at most three that keeps the strata and their
orientations becomes an isomorphism after an isotopy that keeps the strata.  Where it is an
isomorphism already it need not be changed.

Route: the strata are treated in the order of their dimensions.  A homeomorphism of smooth manifolds
of dimension at most three is made smooth on small compact sets
(`Manifold.exists_isotopy_isLocalDiffeomorphAt`); near a stratum the space is a product, so that
isotopies of the stratum extend to the space (`DecompositionSpace.hasStepsOff_of_product`), and
infinitely many of them, with supports that shrink towards the smaller strata, make one isotopy
(`DecompositionSpace.HasStepsOff.exists_isotopy`).

## Main results

* `MaximalAtlas.exists_isotopy_isIsoAt`: smoothing on compact sets.
* `OrientedStratified.Stratification.exists_isotopy_isIsoAt_of_isClosedEmbedding`,
  `OrientedStratified.Stratification.exists_isotopy_isIsoAt`: smoothing along all strata.
-/

open Set Filter Topology SignedModel OrientedStratified DecompositionSpace
open scoped Manifold

noncomputable section

universe u

namespace MaximalAtlas

variable {j : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]

private theorem exists_isotopy_isIsoAt_fullSpace (hj : j ≤ 3)
    {a : MaximalAtlas (smoothGroupoid (fullSpace j)) M}
    {b : MaximalAtlas (smoothGroupoid (fullSpace j)) N} (G : M ≃ₜ N)
    (hG : ∀ x, a.topological.IsIsoAt b.topological G x) {P R U : Set M} (hP : IsClosed P)
    (hPr : ∀ x ∈ P, a.IsIsoAt b G x) (hR : IsCompact R) (hU : IsOpen U) (hRU : R ⊆ U) :
    ∃ (C : Set M) (Φ : SupportedIsotopy M C), IsCompact C ∧ C ⊆ U ∧
      ∀ x ∈ P ∪ R, a.IsIsoAt b (G ∘ Φ.slice 1) x := by
  let _ := a.chartedSpace
  let _ := b.chartedSpace
  have _ := a.isManifold
  have _ := b.isManifold
  obtain ⟨C, Φ, hC, hCU, h⟩ := Manifold.exists_isotopy_isLocalDiffeomorphAt hj G hP
    (fun x hx => (hPr x hx).isLocalDiffeomorphAt) hR hU hRU
  exact ⟨C, Φ, hC, hCU, fun x hx => isIsoAt_of_isLocalDiffeomorphAt (h x hx)
    ((a.topological.isIsoAt_isotopy (T := fun s => Φ.slice s) Φ.track.continuous.snd
      (fun s => (Φ.slice s).injective) Φ.slice_zero 1 x).comp (hG _))⟩

/-- **Smoothing on a compact set.**  A homeomorphism of oriented smooth manifolds of dimension at
most three, all points of which are interior, that preserves the orientation and is an isomorphism
at the points of a closed set becomes one at the points of a compact set as well, after an isotopy
with compact support in a given neighbourhood of the compact set. -/
theorem exists_isotopy_isIsoAt (hj : j ≤ 3) {C : Set (Fin j → ℝ)}
    (hC : C = fullSpace j ∨ C = halfSpace j) {a : MaximalAtlas (smoothGroupoid C) M}
    {b : MaximalAtlas (smoothGroupoid C) N} (ha : ∀ x, x ∈ interiorPoints a) (G : M ≃ₜ N)
    (hG : ∀ x, a.topological.IsIsoAt b.topological G x) {P R U : Set M} (hP : IsClosed P)
    (hPr : ∀ x ∈ P, a.IsIsoAt b G x) (hR : IsCompact R) (hU : IsOpen U) (hRU : R ⊆ U) :
    ∃ (C : Set M) (Φ : SupportedIsotopy M C), IsCompact C ∧ C ⊆ U ∧
      ∀ x ∈ P ∪ R, a.IsIsoAt b (G ∘ Φ.slice 1) x := by
  obtain rfl | rfl := hC
  · exact exists_isotopy_isIsoAt_fullSpace hj G hG hP hPr hR hU hRU
  · have hb : ∀ y, y ∈ interiorPoints b := fun y => by
      obtain ⟨x, rfl⟩ := G.surjective y
      rw [← mem_interiorPoints_topological, mem_interiorPoints_iff_of_isIsoAt
        keepsInterior_degreeGroupoid (hG x), mem_interiorPoints_topological]
      exact ha x
    obtain ⟨a, rfl⟩ := exists_push_interiorChange_eq a ha
    obtain ⟨b, rfl⟩ := exists_push_interiorChange_eq b hb
    simp only [topological_push] at hG
    obtain ⟨K, Φ, hK, hKU, h⟩ := exists_isotopy_isIsoAt_fullSpace hj G
      (fun x => (hG x).of_push _ _ (interior_mem_degreeGroupoid j)) hP
      (fun x hx => (hPr x hx).of_push _ _ (interior_mem_smoothGroupoid j)) hR hU hRU
    exact ⟨K, Φ, hK, hKU, fun x hx => (h x hx).push _ _ _⟩

end MaximalAtlas

/-- A space that is a product along `M` at a point is so along the part of `M` off a closed set. -/
theorem _root_.DecompositionSpace.IsProductAlong.sdiff {X ι : Type*} [TopologicalSpace X]
    {M A : Set X} {D : ι → Set X} {x : X} (h : IsProductAlong M D x) (hM : x ∈ M) (hA : IsClosed A)
    (hx : x ∉ A) : IsProductAlong (M \ A) D x := by
  obtain ⟨E, Z, _, _, c, z₀, hc, ⟨⟨u, z⟩, rfl⟩, hcM, hcD⟩ := h
  obtain rfl := (hcM u z).1 hM
  obtain ⟨O, V, hO, hV, hu, hz, hOV⟩ := isOpen_prod_iff.1
    (hA.isOpen_compl.preimage hc.continuous) u z hx
  refine ⟨O, V, _, _, c ∘ Prod.map Subtype.val Subtype.val, ⟨z, hz⟩,
    hc.comp (hO.isOpenEmbedding_subtypeVal.prodMap hV.isOpenEmbedding_subtypeVal),
    ⟨(⟨u, hu⟩, ⟨z, hz⟩), rfl⟩, fun v w => ?_, fun i v v' w => hcD i v v' w⟩
  exact (and_iff_left (hOV ⟨v.2, w.2⟩)).trans ((hcM v w).trans
    ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type u} [TopologicalSpace X]
  [TopologicalSpace Y] {S : Stratification C n X} {S' : Stratification C n Y} {j : ℕ} {A : Set X}

/-- The part of a stratum off a closed set is open in the stratum. -/
theorem isOpenEmbedding_inclusion (hA : IsClosed A) :
    IsOpenEmbedding (inclusion (sdiff_subset : S.stratum j \ A ⊆ S.stratum j)) := by
  refine ⟨.inclusion _, ?_⟩
  convert hA.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ S.stratum j)))
  ext x
  simp

/-- The map of a stratum given by an isotopy that keeps the filtration. -/
def stratumMap {O : Set X} {Φ : SupportedIsotopy X O} (hΦ : Φ.Keeps S.skeleton) (j : ℕ)
    (s : unitInterval) (x : S.stratum j) : S.stratum j :=
  ⟨Φ.slice s x, (mem_stratum_iff (fun i => hΦ s i x) j).2 x.2⟩

/-- The part of a stratum off the boundary has only interior points. -/
theorem interiorPoints_comap (hA : IsClosed A)
    (hi : ∀ x (hx : x ∈ S.stratum j), x ∉ A → ⟨x, hx⟩ ∈ interiorPoints (S.strataAtlas j))
    (x : (S.stratum j \ A : Set X)) : x ∈ interiorPoints ((S.strataAtlas j).comap _
      (isOpenEmbedding_inclusion (S := S) (j := j) hA).isLocalHomeomorph) :=
  (mem_interiorPoints_iff_of_isIsoAt keepsInterior_smoothGroupoid
    (MaximalAtlas.isIsoAt_comap _ _ _ x)).1 (hi x x.2.1 x.2.2)

/-- Isotopies that keep the strata and rest on the boundary preserve the orientations of the
strata. -/
theorem isIsoAt_stratumMap (hA : IsClosed A)
    (hi : ∀ x (hx : x ∈ S.stratum j), x ∉ A → ⟨x, hx⟩ ∈ interiorPoints (S.strataAtlas j))
    {Φ : SupportedIsotopy X Aᶜ} (hΦ : Φ.Keeps S.skeleton) (s : unitInterval) {x : S.stratum j}
    (hx : (x : X) ∉ A) : (S.strataAtlas j).topological.IsIsoAt (S.strataAtlas j).topological
      (stratumMap hΦ j s) x := by
  let i := inclusion (sdiff_subset : S.stratum j \ A ⊆ S.stratum j)
  have hc := isOpenEmbedding_inclusion (S := S) (j := j) hA
  let T (s : unitInterval) (y : (S.stratum j \ A : Set X)) : (S.stratum j \ A : Set X) :=
    ⟨Φ.slice s y, (stratumMap hΦ j s ⟨y, y.2.1⟩).2, Φ.slice_mem subset_rfl s y.2.2⟩
  have hT : Continuous fun p : unitInterval × (S.stratum j \ A : Set X) => T p.1 p.2 :=
    (Φ.track.continuous.comp (continuous_id.prodMap continuous_subtype_val)).snd.subtype_mk _
  have hC : C j = fullSpace j ∨ C j = halfSpace j := S.isModel.imp (congrFun · j) (congrFun · j)
  have hiso : ∀ y, ((S.strataAtlas j).comap i hc.isLocalHomeomorph).topological.IsIsoAt
      (S.strataAtlas j).topological i y := fun y => (MaximalAtlas.isIsoAt_comap _ _ _ y).topological
  refine (MaximalAtlas.isIsoAt_iff_of_parts (x := ⟨x, x.2, hx⟩) (i := i) (k := i) (g := T s)
    (hiso _) (hiso _) (hT.comp (Continuous.prodMk_right s)).continuousAt
    (Eventually.of_forall fun y => rfl)).2 ?_
  exact MaximalAtlas.isIsoAt_topological_isotopy hC (interiorPoints_comap hA hi) hT
    (fun s y z h => Subtype.ext ((Φ.slice s).injective (congrArg Subtype.val h)))
    (fun y => Subtype.ext (Φ.slice_zero _)) s _

/-- A homeomorphism that keeps the strata and their orientations does so after an isotopy that keeps
the strata and rests on the boundary. -/
theorem IsTopIsoAt.comp_isotopy (hA : IsClosed A)
    (hi : ∀ j x (hx : x ∈ S.stratum j), x ∉ A → ⟨x, hx⟩ ∈ interiorPoints (S.strataAtlas j))
    {h : X → Y} (hh : ∀ x, S.IsTopIsoAt S' h x) {Φ : SupportedIsotopy X Aᶜ}
    (hΦ : Φ.Keeps S.skeleton) {x : X} (hx : x ∉ A) : S.IsTopIsoAt S' (h ∘ Φ.slice 1) x := by
  refine ⟨Eventually.of_forall fun y j => ((hh _).1.self_of_nhds j).trans (hΦ 1 j y),
    fun j hxj => ?_⟩
  obtain ⟨φ, hφ, hφi⟩ := (hh (Φ.slice 1 x)).2 j (stratumMap hΦ j 1 ⟨x, hxj⟩).2
  have h1 := isIsoAt_stratumMap hA (hi j) hΦ 1 (x := ⟨x, hxj⟩) hx
  exact ⟨φ ∘ stratumMap hΦ j 1, h1.continuousAt.eventually hφ, h1.comp hφi⟩

/-- Near `x` the map `f` is, on the `j`-strata, a diffeomorphism onto an open piece, preserving the
orientations. -/
def IsIsoAlong (S : Stratification C n X) (S' : Stratification C n Y) (j : ℕ) (f : X → Y) (x : X) :
    Prop :=
  ∀ hx : x ∈ S.stratum j, ∃ φ : S.stratum j → S'.stratum j,
    (∀ᶠ y in 𝓝 ⟨x, hx⟩, (φ y : Y) = f y) ∧
      (S.strataAtlas j).IsIsoAt (S'.strataAtlas j) φ ⟨x, hx⟩

theorem IsIsoAlong.congr {f g : X → Y} {x : X} (h : S.IsIsoAlong S' j f x)
    (hg : ∀ᶠ y in 𝓝 x, y ∈ S.stratum j → g y = f y) : S.IsIsoAlong S' j g x := fun hx => by
  obtain ⟨φ, hφ, hφi⟩ := h hx
  exact ⟨φ, (hφ.and (continuous_subtype_val.continuousAt.eventually hg)).mono
    fun y hy => hy.1.trans (hy.2 y.2).symm, hφi⟩

/-- The union of the set `A` and the strata of dimension less than `j`. -/
def lower (S : Stratification C n X) (A : Set X) (j : ℕ) : Set X :=
  {x | x ∈ A ∨ ∃ i < j, x ∈ S.skeleton i}

theorem lower_succ (S : Stratification C n X) (A : Set X) (j : ℕ) :
    S.lower A (j + 1) = S.stratum j \ A ∪ S.lower A j := by
  ext x
  constructor
  · rintro (hx | ⟨i, hi, hx⟩)
    · exact .inr (.inl hx)
    · by_cases hA : x ∈ A
      · exact .inr (.inl hA)
      · by_cases h : ∃ i < j, x ∈ S.skeleton i
        · exact .inr (.inr h)
        · push Not at h
          obtain rfl : i = j := le_antisymm (Nat.lt_succ_iff.1 hi) (not_lt.1 fun hij => h i hij hx)
          exact .inl ⟨⟨hx, h⟩, hA⟩
  · rintro (hx | hx | ⟨i, hi, hx⟩)
    · exact .inr ⟨j, j.lt_succ_self, hx.1.1⟩
    · exact .inl hx
    · exact .inr ⟨i, hi.trans j.lt_succ_self, hx⟩

theorem isClosed_lower (hA : IsClosed A) (hp : ∀ x ∉ A, S.IsProductAt x) (j : ℕ) :
    IsClosed (S.lower A j) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨hxA, hx⟩ := not_or.1 hx
  obtain ⟨k, hk⟩ := S.exists_mem_stratum x
  have hjk : j ≤ k := not_lt.1 fun h => hx ⟨k, h, hk.1⟩
  filter_upwards [hA.isOpen_compl.mem_nhds hxA, (hp x hxA k hk).2.1] with y hyA hy
  rintro (h | ⟨i, hi, h⟩)
  · exact hyA h
  · exact hy i (hi.trans_le hjk) h

/-- A homeomorphism that keeps the strata and their orientations becomes smooth on compact subsets
of a stratum after isotopies that keep the strata. -/
theorem hasStepsOff_isIsoAlong [LocallyCompactSpace X] (hj : j ≤ 3) (hA : IsClosed A)
    (hp : ∀ x ∉ A, S.IsProductAt x) (h : X ≃ₜ Y) (hh : ∀ x, S.IsTopIsoAt S' h x) :
    HasStepsOff (fun f x => x ∉ A → S.IsIsoAlong S' j f x) (S.lower A j) S.skeleton h := by
  classical
  have := S.t2Space
  have hAl : A ⊆ S.lower A j := fun x hx => .inl hx
  refine hasStepsOff_of_product (M := S.stratum j \ A) ?_ ?_ ?_ ?_ ?_
  · rw [← lower_succ]
    exact isClosed_lower hA hp _
  · refine disjoint_left.2 fun x hx => ?_
    rintro (h | ⟨i, hi, h⟩)
    exacts [hx.2 h, hx.1.2 i hi h]
  · exact fun f x hx hxA hxj => absurd ⟨hxj, hxA⟩ hx
  · exact fun x hx => (hp x hx.2 j hx.1).2.2.sdiff hx.1 hA hx.2
  intro Θ hΘ P R U hP hPr hR hU hRU
  let Θ' := Manifold3.SmoothUniqueness.supportedIsotopyMono Θ (compl_subset_compl.2 hAl)
  have hΘA : ∀ x, Θ.slice 1 x ∈ A ↔ x ∈ A := fun x => by
    by_cases hx : x ∈ A
    · rw [Θ.slice_of_notMem 1 fun h => h (hAl hx)]
    · exact iff_of_false (Θ'.slice_mem subset_rfl 1 hx) hx
  have hi : ∀ j x (hx : x ∈ S.stratum j), x ∉ A → ⟨x, hx⟩ ∈ interiorPoints (S.strataAtlas j) :=
    fun j x hx hxA => (hp x hxA j hx).1
  -- the homeomorphism of the stratum
  have hM : ∀ x, x ∈ S.stratum j \ A ↔ h (Θ.slice 1 x) ∈ S'.stratum j \ h '' A := fun x => by
    rw [Set.mem_sdiff, Set.mem_sdiff, h.injective.mem_set_image, hΘA,
      mem_stratum_iff (hh _).1.self_of_nhds, mem_stratum_iff fun i => hΘ 1 i x]
  let G : (S.stratum j \ A : Set X) ≃ₜ (S'.stratum j \ h '' A : Set Y) :=
    ((Θ.slice 1).trans h).subtype hM
  have hA' : IsClosed (h '' A) := h.isClosedMap _ hA
  have hc := isOpenEmbedding_inclusion (S := S) (j := j) hA
  have hc' := isOpenEmbedding_inclusion (S := S') (j := j) hA'
  have hiso := MaximalAtlas.isIsoAt_comap (S.strataAtlas j) _ hc.isLocalHomeomorph
  have hiso' := MaximalAtlas.isIsoAt_comap (S'.strataAtlas j) _ hc'.isLocalHomeomorph
  have hC : C j = fullSpace j ∨ C j = halfSpace j := S.isModel.imp (congrFun · j) (congrFun · j)
  -- a map is regular on the stratum exactly when its restriction is an isomorphism
  have hpart : ∀ (x : (S.stratum j \ A : Set X)) (φ : S.stratum j → S'.stratum j),
      (∀ᶠ y in 𝓝 ⟨x, x.2.1⟩, (φ y : Y) = h (Θ.slice 1 y)) →
        ∀ᶠ y in 𝓝 x, φ (inclusion sdiff_subset y) = inclusion sdiff_subset (G y) := fun x φ hφ =>
    (hc.continuous.continuousAt.eventually hφ).mono fun y hy => Subtype.ext hy
  have hG : ∀ x, ((S.strataAtlas j).comap _ hc.isLocalHomeomorph).topological.IsIsoAt
      ((S'.strataAtlas j).comap _ hc'.isLocalHomeomorph).topological G x := fun x => by
    obtain ⟨φ, hφ, hφi⟩ := (IsTopIsoAt.comp_isotopy hA hi hh (Φ := Θ') hΘ x.2.2).2 j x.2.1
    exact (MaximalAtlas.isIsoAt_iff_of_parts (hiso x).topological (hiso' _).topological
      G.continuous.continuousAt (hpart x φ hφ)).1 hφi
  obtain ⟨K, φ, hK, hKU, hφ⟩ := MaximalAtlas.exists_isotopy_isIsoAt hj hC
    (interiorPoints_comap hA (hi j)) G hG hP (fun x hx => by
      obtain ⟨φ, hφ, hφi⟩ := hPr x hx x.2.2 x.2.1
      exact (MaximalAtlas.isIsoAt_iff_of_parts (hiso x) (hiso' _) G.continuous.continuousAt
        (hpart x φ hφ)).1 hφi) hR hU hRU
  refine ⟨K, φ, hK, hKU, fun g hg x hx hxA hxj => ?_⟩
  let ψ (y : S.stratum j) : S'.stratum j := if hy : (y : X) ∈ A then inclusion sdiff_subset (G x)
    else inclusion sdiff_subset (G (φ.slice 1 ⟨y, y.2, hy⟩))
  have hψ : ∀ y : (S.stratum j \ A : Set X),
      ψ (inclusion sdiff_subset y) = inclusion sdiff_subset (G (φ.slice 1 y)) := fun y =>
    dif_neg y.2.2
  refine ⟨ψ, ?_, (MaximalAtlas.isIsoAt_iff_of_parts (hiso x) (hiso' _)
    (G.continuous.comp (φ.slice 1).continuous).continuousAt (Eventually.of_forall hψ)).2 (hφ x hx)⟩
  filter_upwards [(hA.isOpen_compl.preimage continuous_subtype_val).mem_nhds
    (show (⟨x, hxj⟩ : S.stratum j) ∈ _ from hxA)] with y hy
  rw [show ψ y = _ from hψ ⟨y, y.2, hy⟩]
  show h (Θ.slice 1 (φ.slice 1 ⟨y, y.2, hy⟩)) = h (Θ.slice 1 (g y))
  rw [← hg]

/-- A compact stratified manifold lies in a Euclidean space. -/
theorem exists_continuous_injective [CompactSpace X] (S : Stratification C n X) :
    ∃ (k : ℕ) (e : X → Fin k → ℝ), Continuous e ∧ Function.Injective e := by
  have := S.t2Space
  refine exists_continuous_injective_of_local (m := n) fun x => ?_
  obtain ⟨c, -, hx⟩ := S.orientation.exists_mem_source x
  refine ⟨c.source ∩ c ⁻¹' {p | p.1 = (c x).1}, (c.isOpen_inter_preimage ((isOpen_discrete
    {(c x).1}).preimage continuous_fst)).mem_nhds ⟨hx, rfl⟩, fun y => (c y).2,
    (continuous_subtype_val.comp continuous_snd).comp_continuousOn
      (c.continuousOn.mono inter_subset_left), fun y hy z hz h => c.injOn hy.1 hz.1
        (Prod.ext (hy.2.trans hz.2.symm) (Subtype.ext h))⟩

/-- **Smoothing along the strata.**  Let `h` be a homeomorphism of stratified manifolds of dimension
at most three, closed parts of Euclidean spaces, that keeps the strata and their orientations, and
let it be an isomorphism near the closed set `A`, off which the manifold is a product along the
strata.  Then `h` becomes an isomorphism after an isotopy that keeps the strata and rests near
`A`. -/
theorem exists_isotopy_isIsoAt_of_isClosedEmbedding (hn : n ≤ 3) {k : ℕ} {e : X → Fin k → ℝ}
    (he : IsClosedEmbedding e) (h : X ≃ₜ Y) (hh : ∀ x, S.IsTopIsoAt S' h x) (hA : IsClosed A)
    (hAh : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, S.IsIsoAt S' h y) (hp : ∀ x ∉ A, S.IsProductAt x) :
    ∃ Φ : SupportedIsotopy X Aᶜ, Φ.Keeps S.skeleton ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, ∀ t, Φ.slice t y = y) ∧ ∀ x, S.IsIsoAt S' (h ∘ Φ.slice 1) x := by
  have := he.locallyCompactSpace
  have := he.normalSpace
  have hnear : ∀ {B : Set X} (Φ : SupportedIsotopy X Bᶜ) {x}, x ∈ _root_.interior B →
      ∀ᶠ y in 𝓝 x, ∀ t, Φ.slice t y = y := fun {B} Φ x hx => by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy t
    exact Φ.slice_of_notMem t fun h => h hy
  have hi : ∀ j x (hx : x ∈ S.stratum j), x ∉ A → ⟨x, hx⟩ ∈ interiorPoints (S.strataAtlas j) :=
    fun j x hx hxA => (hp x hxA j hx).1
  -- one stratum after the other
  have key : ∀ j ≤ n + 1, ∃ (B : Set X) (Φ : SupportedIsotopy X Bᶜ), A ⊆ _root_.interior B ∧
      Φ.Keeps S.skeleton ∧ (∀ x ∈ B, S.IsIsoAt S' h x) ∧
        ∀ i < j, ∀ x ∉ A, S.IsIsoAlong S' i (h ∘ Φ.slice 1) x := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨u, hu, hAu, huO⟩ := normal_exists_closure_subset hA
        (_root_.isOpen_interior (s := {x | S.IsIsoAt S' h x})) fun x hx =>
          mem_interior_iff_mem_nhds.2 (hAh x hx)
      exact ⟨closure u, .refl, hAu.trans (interior_maximal subset_closure hu),
        fun _ _ _ => Iff.rfl, fun x hx =>
          show x ∈ {x | S.IsIsoAt S' h x} from interior_subset (huO hx), fun i hi => by omega⟩
    | succ j ih =>
      intro hj
      obtain ⟨B, Φ, hAB, hΦ, hB, hr⟩ := ih (by omega)
      obtain ⟨u, hu, hAu, huB⟩ := normal_exists_closure_subset hA _root_.isOpen_interior hAB
      obtain ⟨v, hv, hAv, hvu⟩ := normal_exists_closure_subset hA hu hAu
      have hvB : closure v ⊆ B := hvu.trans (subset_closure.trans (huB.trans interior_subset))
      have hBA : A ⊆ B := hAB.trans interior_subset
      let Φ₀ := Manifold3.SmoothUniqueness.supportedIsotopyMono Φ (compl_subset_compl.2 hBA)
      have hh' : ∀ x, S.IsTopIsoAt S' ((Φ.slice 1).trans h) x := fun x => by
        by_cases hx : x ∈ A
        · exact ((hB x (hBA hx)).congr ((hnear Φ (hAB hx)).mono fun y hy =>
            congrArg h (hy 1))).isTopIsoAt
        · exact IsTopIsoAt.comp_isotopy hA hi hh (Φ := Φ₀) hΦ hx
      obtain ⟨Ψ, hΨ, hΨr⟩ := (hasStepsOff_isIsoAlong (j := j) (by omega) hA hp _ hh').exists_isotopy
        he (fun f g x hfg hg hxA => (hg hxA).congr (hfg.mono fun y hy _ => hy))
        (isClosed_lower hA hp j) (isClosed_closure (s := v)) (isClosed_closure (s := u))
        (hvu.trans (interior_maximal subset_closure hu)) fun x hx _ => IsIsoAlong.congr
          ((hB x (interior_subset (huB hx.1))).2 j) ((hnear Φ (huB hx.1)).mono fun y hy _ =>
            congrArg h (hy 1))
      let Φ' := (Manifold3.SmoothUniqueness.supportedIsotopyMono Ψ
        (compl_subset_compl.2 (subset_union_right (t := closure v)))).trans
          (Manifold3.SmoothUniqueness.supportedIsotopyMono Φ (compl_subset_compl.2 hvB))
      have hΦ' : ∀ t x, Φ'.slice t x = Φ.slice t (Ψ.slice t x) := fun t x =>
        SupportedIsotopy.trans_slice _ _ t x
      refine ⟨closure v, Φ', hAv.trans (interior_maximal subset_closure hv),
        fun t i x => by rw [hΦ', hΦ, hΨ], fun x hx => hB x (hvB hx), fun i hi x hxA => ?_⟩
      have hfun : h ∘ Φ'.slice 1 = (Φ.slice 1).trans h ∘ Ψ.slice 1 :=
        funext fun x => congrArg h (hΦ' 1 x)
      rw [hfun]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hij | rfl
      · refine (hr i hij x hxA).congr (Eventually.of_forall fun y hy => ?_)
        exact congrArg (fun z => h (Φ.slice 1 z)) (Ψ.slice_of_notMem 1 fun h' =>
          h' (.inl (.inr ⟨i, hij, hy.1⟩)))
      · intro hx
        refine hΨr x ?_ hxA hx
        rintro (h | ⟨l, hl, h⟩)
        exacts [hxA h, hx.2 l hl h]
  obtain ⟨B, Φ, hAB, hΦ, hB, hr⟩ := key (n + 1) le_rfl
  refine ⟨Manifold3.SmoothUniqueness.supportedIsotopyMono Φ
    (compl_subset_compl.2 (hAB.trans interior_subset)), hΦ, fun x hx => hnear Φ (hAB hx),
    fun x => ?_⟩
  by_cases hx : x ∈ A
  · exact (hB x (interior_subset (hAB hx))).congr ((hnear Φ (hAB hx)).mono fun y hy =>
      congrArg h (hy 1))
  · refine ⟨Eventually.of_forall fun y j => ((hh _).1.self_of_nhds j).trans (hΦ 1 j y),
      fun j hxj => hr j ?_ x hx hxj⟩
    by_contra hj
    exact (S.stratum_eq_empty (j := j) (by omega)).subset hxj

/-- Smoothing along the strata of compact stratified manifolds. -/
theorem exists_isotopy_isIsoAt [CompactSpace X] (hn : n ≤ 3) (h : X ≃ₜ Y)
    (hh : ∀ x, S.IsTopIsoAt S' h x) (hA : IsClosed A)
    (hAh : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, S.IsIsoAt S' h y) (hp : ∀ x ∉ A, S.IsProductAt x) :
    ∃ Φ : SupportedIsotopy X Aᶜ, Φ.Keeps S.skeleton ∧
      (∀ x ∈ A, ∀ᶠ y in 𝓝 x, ∀ t, Φ.slice t y = y) ∧ ∀ x, S.IsIsoAt S' (h ∘ Φ.slice 1) x :=
  have := S.t2Space
  have ⟨_, _, he, hei⟩ := S.exists_continuous_injective
  exists_isotopy_isIsoAt_of_isClosedEmbedding hn (he.isClosedEmbedding hei) h hh hA hAh hp

end OrientedStratified.Stratification
