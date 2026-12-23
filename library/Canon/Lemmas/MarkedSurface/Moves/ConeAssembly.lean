/-
The cone moves of a homeomorphism supported near the marked points, one marked point at a time.
-/
import Canon.Lemmas.MarkedSurface.Moves.ConeChart

/-!
# Assembling cone moves

Let `K`, `L` be simple diagrams in general position and let `u` be a homeomorphism which fixes
the marked points and every point outside a compact subset of a union of pairwise disjoint discs,
one at each marked point.  The passage from `L` to `u '' L` is then a sequence of replacements of
`L` by `u '' L` in one disc at a time.  When each of them is a cone move, a function of diagrams
which does not change under cone moves takes the same value at `K ∪ L` and at `K ∪ u '' L`.

## Main results

* `MarkedSurface.image_eq_of_isPreconnected`: a homeomorphism supported in a disjoint union of
  open sets maps each preconnected one of them, of which it fixes a point, onto itself.
* `MarkedSurface.union_eq_union_image_of_coneMove`: the induction over the marked points.
* `MarkedSurface.exists_isOpen_forall_chain_union_eq_of`: a homeomorphism `G` supported near the
  marked points changes `L` by a chain of crosscut moves into a diagram in general position with
  `K` with the same value; the general position lemma and the invariance under one cone move are
  hypotheses.
-/

open Topology Set

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A homeomorphism which fixes every point outside a subset of the union of pairwise disjoint
open sets maps each of these sets that is preconnected, and of which it fixes a point, onto
itself. -/
theorem image_eq_of_isPreconnected {u : S ≃ₜ S} {A : Set S} (hu : ∀ x, x ∉ A → u x = x)
    {ι : Type*} {I : Set ι} {D : ι → Set S} (hD : ∀ i ∈ I, IsOpen (D i))
    (hdis : I.PairwiseDisjoint D) (hA : A ⊆ ⋃ i ∈ I, D i) {i : ι} (hi : i ∈ I)
    (hc : IsPreconnected (D i)) {m : S} (hm : m ∈ D i) (hum : u m = m) : u '' D i = D i := by
  have key : ∀ v : S ≃ₜ S, (∀ x, x ∉ A → v x = x) → v m = m → v '' D i ⊆ D i := by
    intro v hv hvm
    have hsub : v '' D i ⊆ D i ∪ ⋃ j ∈ I \ {i}, D j := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxA : x ∈ A
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (hA ((apply_mem_iff_of_forall_notMem hv).2 hxA))
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hxj)
        · exact Or.inr (mem_iUnion₂.2 ⟨j, ⟨hj, hji⟩, hxj⟩)
      · rw [hv x hxA]
        exact Or.inl hx
    refine (hc.image v v.continuous.continuousOn).subset_left_of_subset_union (hD i hi)
      (isOpen_biUnion fun j hj => hD j hj.1) ?_ hsub ⟨m, ⟨m, hm, hvm⟩, hm⟩
    rw [disjoint_iUnion₂_right]
    exact fun j hj => hdis hi hj.1 (Ne.symm hj.2)
  refine (key u hu hum).antisymm fun x hx => ?_
  have h := key u.symm (fun y hy => symm_apply_eq_of_forall_notMem hu hy)
    (by rw [Homeomorph.symm_apply_eq, hum])
  exact ⟨u.symm x, h ⟨x, hx, rfl⟩, u.apply_symm_apply x⟩

/-- **Assembling the cone moves.**  Let `N` be a function on subsets which does not change under
a cone move of simple diagrams in general position with `K`.  Let `V m`, for the marked points
`m`, be pairwise disjoint sets and `Dₒ m ⊆ V m` an open neighbourhood of `m` which misses `L` when
`m` is not on `L`, and which for `m` on `L` is preconnected and, with a compact set `D m`, has the
property that replacing a diagram which agrees with `L` on `V m` by its image in `Dₒ m` is a cone
move.  If the homeomorphism `u` fixes the marked points and every point outside a compact subset
of the union of the `Dₒ m`, and `u '' L` is in general position with `K`, then `N` takes the same
value at `K ∪ L` and at `K ∪ u '' L`. -/
theorem union_eq_union_image_of_coneMove [T2Space S] {Y : Type*} {N : Set S → Y}
    (hcone : ∀ {K L L' : Set S} {m : S}, IsSimpleDiagram M K → IsSimpleDiagram M L →
      IsSimpleDiagram M L' → IsConeMove M K L L' m → InGeneralPosition M K L →
      InGeneralPosition M K L' → N (K ∪ L) = N (K ∪ L'))
    {K L : Set S} (hK : IsSimpleDiagram M K) (hL : IsSimpleDiagram M L)
    (hKL : InGeneralPosition M K L) {V Dₒ D : S → Set S} (hV : M.PairwiseDisjoint V)
    (hD : ∀ m ∈ M, IsOpen (Dₒ m) ∧ m ∈ Dₒ m ∧ Dₒ m ⊆ V m ∧ (m ∉ L → Disjoint (Dₒ m) L) ∧
      (m ∈ L → IsPreconnected (Dₒ m) ∧ Dₒ m ⊆ D m ∧ IsCompact (D m) ∧ D m ⊆ V m ∧
        ∀ (u : S ≃ₜ S) (A L₀ L₁ : Set S), IsCompact A → (∀ x, x ∉ A → u x = x) → u m = m →
          A ∩ D m ⊆ Dₒ m → L₀ ∩ V m = L ∩ V m → L₁ \ Dₒ m = L₀ \ Dₒ m →
          L₁ ∩ Dₒ m = u '' (L₀ ∩ Dₒ m) → IsConeMove M K L₀ L₁ m))
    {u : S ≃ₜ S} {A : Set S} (hA : IsCompact A) (hAW : A ⊆ ⋃ m ∈ M, Dₒ m)
    (hu : ∀ x, x ∉ A → u x = x) (huM : ∀ x ∈ M, u x = x)
    (huL : InGeneralPosition M K (u '' L)) : N (K ∪ L) = N (K ∪ u '' L) := by
  classical
  -- the sets `V m` separate the marked points
  have hsep : ∀ m ∈ M, ∀ m' ∈ M, ∀ x, x ∈ V m → x ∈ V m' → m = m' := by
    intro m hm m' hm' x hx hx'
    by_contra hne
    exact disjoint_left.1 (hV hm hm' hne) hx hx'
  have hdis : M.PairwiseDisjoint Dₒ := fun m hm m' hm' hne =>
    (hV hm hm' hne).mono (hD m hm).2.2.1 (hD m' hm').2.2.1
  -- a point of `L` in `A` lies in the disc of a marked point of `L`
  have hLA : ∀ x ∈ L, x ∈ A → ∃ m ∈ M, m ∈ L ∧ x ∈ Dₒ m := by
    intro x hxL hxA
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 (hAW hxA)
    refine ⟨m, hm, ?_, hxm⟩
    by_contra hmL
    exact disjoint_left.1 ((hD m hm).2.2.2.1 hmL) hxm hxL
  -- the homeomorphism maps the disc of a marked point of `L` onto itself
  have himg : ∀ m ∈ M, m ∈ L → u '' Dₒ m = Dₒ m := fun m hm hmL =>
    image_eq_of_isPreconnected hu (fun i hi => (hD i hi).1) hdis hAW hm
      ((hD m hm).2.2.2.2 hmL).1 (hD m hm).2.1 (huM m hm)
  have hAD : ∀ m ∈ M, m ∈ L → A ∩ D m ⊆ Dₒ m := by
    rintro m hm hmL x ⟨hxA, hxD⟩
    obtain ⟨m', hm', hxm'⟩ := mem_iUnion₂.1 (hAW hxA)
    rw [hsep m hm m' hm' x (((hD m hm).2.2.2.2 hmL).2.2.2.1 hxD) ((hD m' hm').2.2.1 hxm')]
    exact hxm'
  -- the diagram `T t`: the image `u '' L` in the discs of the points of `t`, and `L` elsewhere
  obtain ⟨P, hP⟩ : ∃ P : Finset S → Set S, ∀ t, P t = ⋃ m ∈ t, Dₒ m := ⟨_, fun _ => rfl⟩
  have hPmem : ∀ t x, x ∈ P t ↔ ∃ m ∈ t, x ∈ Dₒ m := fun t x => by
    rw [hP]
    simp
  obtain ⟨T, hT⟩ : ∃ T : Finset S → Set S,
      ∀ t x, x ∈ T t ↔ (x ∈ L ∧ x ∉ P t) ∨ (x ∈ u '' L ∧ x ∈ P t) :=
    ⟨fun t => L \ P t ∪ u '' L ∩ P t, fun t x => Iff.rfl⟩
  -- it is a simple diagram in general position with `K`
  have hTprop : ∀ t : Finset S, (∀ m ∈ t, m ∈ M ∧ m ∈ L) →
      IsSimpleDiagram M (T t) ∧ InGeneralPosition M K (T t) := by
    intro t ht
    have hPo : IsOpen (P t) := by
      rw [hP]
      exact isOpen_biUnion fun m hm => (hD m (ht m hm).1).1
    have hcl : IsClosed (A ∩ P t) := by
      have h1 : A ∩ P t = ⋃ m ∈ t, A ∩ D m := by
        ext x
        rw [mem_iUnion₂]
        constructor
        · rintro ⟨hxA, hxP⟩
          obtain ⟨m, hm, hxm⟩ := (hPmem t x).1 hxP
          exact ⟨m, hm, hxA, ((hD m (ht m hm).1).2.2.2.2 (ht m hm).2).2.1 hxm⟩
        · rintro ⟨m, hm, hx⟩
          exact ⟨hx.1, (hPmem t x).2 ⟨m, hm, hAD m (ht m hm).1 (ht m hm).2 hx⟩⟩
      rw [h1]
      exact (t.isCompact_biUnion fun m hm => hA.inter_right
        ((hD m (ht m hm).1).2.2.2.2 (ht m hm).2).2.2.1.isClosed).isClosed
    have hcov : ∀ x, x ∈ (A ∩ P t)ᶜ ∨ x ∈ P t := fun x => by
      by_cases hx : x ∈ P t
      · exact Or.inr hx
      · exact Or.inl fun h => hx h.2
    have he₁ : T t ∩ (A ∩ P t)ᶜ = L ∩ (A ∩ P t)ᶜ := by
      ext x
      refine and_congr_left fun hx => ?_
      rw [hT]
      by_cases hxP : x ∈ P t
      · have hxA : x ∉ A := fun h => hx ⟨h, hxP⟩
        rw [mem_image_iff_of_forall_notMem hu L hxA]
        tauto
      · tauto
    have he₂ : T t ∩ P t = u '' L ∩ P t := by
      ext x
      refine and_congr_left fun hx => ?_
      rw [hT]
      tauto
    have hs : IsSimpleDiagram M (T t) := IsSimpleDiagram.of_cover hL
      (hL.image_of_forall_eq u huM) hcl.isOpen_compl hPo hcov he₁ he₂
    exact ⟨hs, InGeneralPosition.of_cover hK.1 hs.1 hKL huL hcl.isOpen_compl hPo hcov he₁ he₂⟩
  -- one cone move for each point of `t`
  have hind : ∀ t : Finset S, (∀ m ∈ t, m ∈ M ∧ m ∈ L) → N (K ∪ L) = N (K ∪ T t) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      have h0 : T ∅ = L := by
        ext x
        rw [hT, hPmem]
        simp
      rw [h0]
    | insert m t hmt ih =>
      intro ht
      have ht' : ∀ m' ∈ t, m' ∈ M ∧ m' ∈ L := fun m' hm' => ht m' (Finset.mem_insert_of_mem hm')
      obtain ⟨hmM, hmL⟩ := ht m (Finset.mem_insert_self m t)
      obtain ⟨hs, hg⟩ := hTprop t ht'
      obtain ⟨hs', hg'⟩ := hTprop (insert m t) ht
      rw [ih ht']
      refine hcone (m := m) hK hs hs' ?_ hg hg'
      have hPV : ∀ x ∈ V m, x ∉ P t := by
        intro x hx hxP
        obtain ⟨m', hm', hxm'⟩ := (hPmem t x).1 hxP
        have h1 : m = m' :=
          hsep m hmM m' (ht' m' hm').1 x hx ((hD m' (ht' m' hm').1).2.2.1 hxm')
        exact hmt (h1 ▸ hm')
      have hTV : ∀ x ∈ V m, (x ∈ T t ↔ x ∈ L) := fun x hx => by
        have := hPV x hx
        rw [hT]
        tauto
      have hPins : ∀ x, x ∈ P (insert m t) ↔ x ∈ Dₒ m ∨ x ∈ P t := fun x => by
        rw [hPmem, hPmem, Finset.exists_mem_insert]
      have h1 : T t ∩ V m = L ∩ V m := by
        ext x
        exact and_congr_left fun hx => hTV x hx
      have h2 : T (insert m t) \ Dₒ m = T t \ Dₒ m := by
        ext x
        refine and_congr_left fun hx => ?_
        rw [hT, hT, hPins]
        tauto
      have h3 : T (insert m t) ∩ Dₒ m = u '' (T t ∩ Dₒ m) := by
        have h4 : T t ∩ Dₒ m = L ∩ Dₒ m := by
          ext x
          exact and_congr_left fun hx => hTV x ((hD m hmM).2.2.1 hx)
        rw [h4, image_inter u.injective, himg m hmM hmL]
        ext x
        refine and_congr_left fun hx => ?_
        rw [hT, hPins]
        tauto
      exact ((hD m hmM).2.2.2.2 hmL).2.2.2.2 u A (T t) (T (insert m t)) hA hu (huM m hmM)
        (hAD m hmM hmL) h1 h2 h3
  -- for `t` the set of all marked points of `L` the diagram `T t` is `u '' L`
  have hmem : ∀ m, m ∈ hL.1.finite_marked.toFinset ↔ m ∈ L ∧ m ∈ M := fun m =>
    hL.1.finite_marked.mem_toFinset
  have hfin : T hL.1.finite_marked.toFinset = u '' L := by
    ext x
    rw [hT, hPmem]
    constructor
    · rintro (⟨hxL, hxP⟩ | ⟨hx, -⟩)
      · by_cases hxA : x ∈ A
        · obtain ⟨m, hm, hmL, hxm⟩ := hLA x hxL hxA
          exact absurd ⟨m, (hmem m).2 ⟨hmL, hm⟩, hxm⟩ hxP
        · exact (mem_image_iff_of_forall_notMem hu L hxA).2 hxL
      · exact hx
    · intro hx
      by_cases hxP : ∃ m ∈ hL.1.finite_marked.toFinset, x ∈ Dₒ m
      · exact Or.inr ⟨hx, hxP⟩
      · refine Or.inl ⟨?_, hxP⟩
        by_cases hxA : x ∈ A
        · obtain ⟨y, hy, rfl⟩ := hx
          obtain ⟨m, hm, hmL, hym⟩ := hLA y hy ((apply_mem_iff_of_forall_notMem hu).1 hxA)
          have huy : u y ∈ Dₒ m := himg m hm hmL ▸ mem_image_of_mem u hym
          exact absurd ⟨m, (hmem m).2 ⟨hmL, hm⟩, huy⟩ hxP
        · exact (mem_image_iff_of_forall_notMem hu L hxA).1 hx
  rw [← hfin]
  exact hind _ fun m hm => ((hmem m).1 hm).symm

/-- **Homeomorphisms supported near the marked points.**  Let `N` be a function on subsets which
does not change under a cone move of simple diagrams in general position with `K`, and let `K`,
`L` be simple diagrams in general position.  There is an open set `W` containing the marked
points such that for every homeomorphism `G` which fixes the marked points and every point
outside a compact subset of `W`, and for which `G '' L` is in general position with `K` near the
marked points, a chain of crosscut moves leads from `G '' L` to a diagram in general position
with `K` at which `N`, after the union with `K`, takes the same value as at `L`.  The general
position lemma `hsgp` and the invariance under one cone move `hcone` are hypotheses. -/
theorem exists_isOpen_forall_chain_union_eq_of [T2Space S] (hM : M.Finite) {Y : Type*}
    {N : Set S → Y}
    (hsgp : ∀ {K : Set S}, IsSimpleDiagram M K → ∀ {Xs Ps : Set (Set S)}, Xs.Finite →
      (∀ X ∈ Xs, IsSimpleDiagram M X) → Ps ⊆ Xs → (∀ X ∈ Ps, InGeneralPosition M K X) →
      ∀ {F U Q : Set S}, F.Finite → F ⊆ U → IsOpen U → Disjoint U M → IsCompact Q → Q ⊆ U →
      (∀ X ∈ Xs, ∀ x ∈ K, x ∉ Q → IsGeneralAt M K X x) →
      ∃ (n : ℕ) (κ : ℕ → Set S), κ 0 = K ∧
        (∀ i < n, ∃ B C, IsCrosscutMove M B C (κ i) (κ (i + 1)) ∧ B ⊆ U ∧
          ∀ X ∈ Ps, InGeneralPosition M X C ∧ X ∩ κ i ∩ C = ∅) ∧
        (∀ i ≤ n, ∀ X ∈ Ps, InGeneralPosition M (κ i) X) ∧
        (∀ X ∈ Xs, InGeneralPosition M (κ n) X) ∧ Disjoint (κ n) F)
    (hcone : ∀ {K L L' : Set S} {m : S}, IsSimpleDiagram M K → IsSimpleDiagram M L →
      IsSimpleDiagram M L' → IsConeMove M K L L' m → InGeneralPosition M K L →
      InGeneralPosition M K L' → N (K ∪ L) = N (K ∪ L'))
    {K L : Set S} (hK : IsSimpleDiagram M K) (hL : IsSimpleDiagram M L)
    (hKL : InGeneralPosition M K L) :
    ∃ W : Set S, IsOpen W ∧ M ⊆ W ∧ ∀ G : S ≃ₜ S, (∀ x ∈ M, G x = x) →
      (∃ A : Set S, IsCompact A ∧ A ⊆ W ∧ ∀ x, x ∉ A → G x = x) →
      (∃ O : Set S, IsOpen O ∧ M ⊆ O ∧ ∀ x ∈ G '' L, x ∈ O → IsGeneralAt M (G '' L) K x) →
      ∃ (n : ℕ) (Λ : ℕ → Set S), Λ 0 = G '' L ∧
        (∀ i < n, ∃ B C, IsCrosscutMove M B C (Λ i) (Λ (i + 1))) ∧
        InGeneralPosition M K (Λ n) ∧ N (K ∪ L) = N (K ∪ Λ n) := by
  have hKc : IsClosed K := hK.1.isCompact.isClosed
  have hLc : IsClosed L := hL.1.isCompact.isClosed
  -- pairwise disjoint neighbourhoods of the marked points, and a disc in each of them
  obtain ⟨V, hV, hVd⟩ := hM.t2_separation
  have hVM : ∀ m ∈ M, V m ∩ M = {m} := by
    intro m hm
    ext x
    constructor
    · rintro ⟨hxV, hxM⟩
      by_contra hne
      exact disjoint_left.1 (hVd hxM hm hne) (hV x).1 hxV
    · rintro rfl
      exact ⟨(hV x).1, hm⟩
  have hex : ∀ m ∈ M, ∃ Dₒ D : Set S, IsOpen Dₒ ∧ m ∈ Dₒ ∧ Dₒ ⊆ V m ∧
      (m ∉ L → Disjoint Dₒ L) ∧
      (m ∈ L → IsPreconnected Dₒ ∧ Dₒ ⊆ D ∧ IsCompact D ∧ D ⊆ V m ∧
        ∀ (u : S ≃ₜ S) (A L₀ L₁ : Set S), IsCompact A → (∀ x, x ∉ A → u x = x) → u m = m →
          A ∩ D ⊆ Dₒ → L₀ ∩ V m = L ∩ V m → L₁ \ Dₒ = L₀ \ Dₒ →
          L₁ ∩ Dₒ = u '' (L₀ ∩ Dₒ) → IsConeMove M K L₀ L₁ m) := by
    intro m hm
    by_cases hmL : m ∈ L
    · obtain ⟨Dₒ, D, h1, h2, h3, h4, h5, h6, h7⟩ :=
        hKL.exists_coneMove_disc hK.1 hL.1 hm hmL (hV m).2 (hV m).1 (hVM m hm)
      exact ⟨Dₒ, D, h1, h3, h4.trans h6, fun h => absurd hmL h, fun _ => ⟨h2, h4, h5, h6, h7⟩⟩
    · exact ⟨V m \ L, ∅, (hV m).2.sdiff hLc, ⟨(hV m).1, hmL⟩, sdiff_subset,
        fun _ => disjoint_sdiff_left, fun h => absurd h hmL⟩
  choose! Dₒ D hD using hex
  have hWo : IsOpen (⋃ m ∈ M, Dₒ m) := isOpen_biUnion fun m hm => (hD m hm).1
  refine ⟨⋃ m ∈ M, Dₒ m, hWo, fun m hm => mem_iUnion₂.2 ⟨m, hm, (hD m hm).2.1⟩, ?_⟩
  rintro G hG ⟨A, hA, hAW, hGA⟩ ⟨O, hO, hMO, hGO⟩
  -- the points of `G '' L` at which it is not in general position with `K`
  have hGL : IsSimpleDiagram M (G '' L) := hL.image_of_forall_eq G hG
  obtain ⟨Q, hQ⟩ : ∃ Q : Set S, ∀ x, x ∈ Q ↔ x ∈ G '' L ∧ ¬ IsGeneralAt M (G '' L) K x :=
    ⟨{x | x ∈ G '' L ∧ ¬ IsGeneralAt M (G '' L) K x}, fun x => Iff.rfl⟩
  have hQc : IsClosed Q := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    by_cases hxL : x ∈ G '' L
    · have hgen : IsGeneralAt M (G '' L) K x := by
        by_contra h
        exact hx ((hQ x).2 ⟨hxL, h⟩)
      have hev := hgen.eventually hKc
      rw [eventually_nhdsWithin_iff] at hev
      filter_upwards [hev] with y hy hyQ
      exact ((hQ y).1 hyQ).2 (hy ((hQ y).1 hyQ).1)
    · filter_upwards [hGL.1.isCompact.isClosed.isOpen_compl.mem_nhds hxL] with y hy hyQ
      exact hy ((hQ y).1 hyQ).1
  have hQA : Q ⊆ A := by
    intro x hxQ
    obtain ⟨hxL, hx⟩ := (hQ x).1 hxQ
    by_contra hxA
    refine hx (IsGeneralAt.of_inter_eq_left ((inGeneralPosition_comm.1 hKL).isGeneralAt
      ((mem_image_iff_of_forall_notMem hGA L hxA).1 hxL)) hA.isClosed.isOpen_compl hxA ?_)
    ext y
    exact and_congr_left fun hy => (mem_image_iff_of_forall_notMem hGA L hy).symm
  have hQM : ∀ x ∈ Q, x ∉ M := fun x hxQ hxM =>
    ((hQ x).1 hxQ).2 (hGO x ((hQ x).1 hxQ).1 (hMO hxM))
  -- general position by crosscut moves away from the marked points
  obtain ⟨n, κ, hκ0, hκ, -, hκn, -⟩ := hsgp hGL (Xs := {K}) (Ps := ∅) (finite_singleton K)
    (fun X hX => by rw [mem_singleton_iff.1 hX]; exact hK) (empty_subset _)
    (fun X hX => absurd hX (notMem_empty X)) (F := ∅) (U := (⋃ m ∈ M, Dₒ m) \ M) (Q := Q)
    finite_empty (empty_subset _) (hWo.sdiff hM.isClosed) disjoint_sdiff_left
    (hA.of_isClosed_subset hQc hQA) (fun x hx => ⟨hAW (hQA hx), hQM x hx⟩)
    (fun X hX x hx hxQ => by
      rw [mem_singleton_iff.1 hX]
      by_contra h
      exact hxQ ((hQ x).2 ⟨hx, h⟩))
  -- the chain is the effect of one homeomorphism
  obtain ⟨u₁, A₁, hA₁, hA₁U, hu₁, hu₁κ⟩ := exists_homeomorph_of_chain n κ
    (U := (⋃ m ∈ M, Dₒ m) \ M) fun i hi => by
      obtain ⟨B, C, h1, h2, -⟩ := hκ i hi
      exact ⟨B, C, h1, h2⟩
  have huL : (G.trans u₁) '' L = κ n := by
    rw [← hu₁κ, hκ0, image_image]
    rfl
  have hgen : InGeneralPosition M K (κ n) := inGeneralPosition_comm.1 (hκn K (mem_singleton K))
  refine ⟨n, κ, hκ0, fun i hi => ?_, hgen, ?_⟩
  · obtain ⟨B, C, h1, -⟩ := hκ i hi
    exact ⟨B, C, h1⟩
  · rw [← huL]
    refine union_eq_union_image_of_coneMove hcone hK hL hKL hVd hD (hA.union hA₁)
      (union_subset hAW (hA₁U.trans sdiff_subset)) (fun x hx => ?_) (fun x hx => ?_)
      (huL ▸ hgen)
    · change u₁ (G x) = x
      rw [hGA x fun h => hx (Or.inl h), hu₁ x fun h => hx (Or.inr h)]
    · change u₁ (G x) = x
      rw [hG x hx, hu₁ x fun h => (hA₁U h).2 hx]

end MarkedSurface
