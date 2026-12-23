/-
The union of two surfaces of finite type along a common boundary circle.
-/
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.Surface.DiscShrink
import Canon.Lemmas.Surface.StandardSum

/-!
# Union of two typed surfaces along a circle

Surfaces of finite type, in the sense of `Surface.IsOfType`, which lie in one Hausdorff space and
meet in a common boundary circle.

* `Surface.IsOfType.union_of_inter_eq_range`: let `A` and `B` be subsets of a Hausdorff space,
  of types `(g₁, n₁ + 1, 0)` and `(g₂, n₂ + 1, 0)`, whose intersection is an embedded circle of
  non-planar points of both.  Then `A ∪ B` has type `(g₁ + g₂, n₁ + n₂, 0)`.

Special cases: capping a boundary circle with a disc (`B` a closed disc), attaching a pair of
pants along one circle, attaching a collar (`B` an annulus: the type does not change).  No
orientation enters: both ways of identifying the circle give homeomorphic unions, because the
standard surface has a reflection that preserves the cut circle.

* `Surface.IsOfType.union_collars`: attaching finitely many disjoint annuli, each along one
  boundary circle, does not change the type.
* `Surface.isPlanarAt_union_iff`: planarity at a point of `A` off the closed set `B` is the
  same in `A` and in `A ∪ B`; this keeps the other boundary circles when unions are iterated.

The first statement is reduced to a model by `Surface.IsOfType.union_of_cut`: the standard
surface of genus `g₁ + g₂` is cut by a circle `c` into pieces `L` and `R` of types `(g₁, 1, 0)`
and `(g₂, 1, 0)` (`Surface.exists_cut_standard`).  By the normal form of a surface with a marked
boundary circle (`Surface.IsOfType.exists_homeomorph_compl_discs_of_circles`), applied in the
model of `L` to `A` and to `L` itself, the surface `A` embeds into the model as `L` minus `n₁`
open discs, the common circle going to `c` in the standard way up to a sign
(`Surface.IsOfType.exists_embedding_of_isOpen_diff`); likewise `B` embeds as `R` minus `n₂` open
discs.  If the two signs differ, the embedding of `B` is followed by the reflection `μ` of the
model, which preserves `R` and reverses `c`.  Then the two embeddings agree on the common circle
and paste to a homeomorphism of `A ∪ B` onto the complement of `n₁ + n₂` open discs.

Further statements:

* `Surface.isOpenEmbedding_symm_comp`: a disc chart read through a homeomorphism of a piece.
* `Surface.IsOfType.not_isPlanarAt_of_isOpen_diff`: a circle in a piece of type `(g, 1, 0)` of
  a surface, off which the piece is open, is the boundary circle of the piece.
-/

open Set Metric Topology Function

namespace Surface

/-- The inclusion of `A \ B` in a set `C` between `A \ B` and `A ∪ B` is an open embedding when
`B` is closed. -/
theorem isOpenEmbedding_inclusion_diff {X : Type*} [TopologicalSpace X] {A B C : Set X}
    (hB : IsClosed B) (h : A \ B ⊆ C) (hC : C ⊆ A ∪ B) : IsOpenEmbedding (inclusion h) := by
  refine ⟨IsEmbedding.inclusion h, ?_⟩
  have : range (inclusion h) = Subtype.val ⁻¹' Bᶜ := by
    ext ⟨x, hx⟩
    simp only [range_inclusion, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_sdiff]
    exact ⟨fun hx' => hx'.2, fun hx' => ⟨(hC hx).resolve_right hx', hx'⟩⟩
  rw [this]
  exact hB.isOpen_compl.preimage continuous_subtype_val

/-- Planarity at a point of `A` off the closed set `B` is the same in `A` and in `A ∪ B`. -/
theorem isPlanarAt_union_iff {X : Type*} [TopologicalSpace X] {A B : Set X} (hB : IsClosed B)
    {x : X} (hxA : x ∈ A) (hxB : x ∉ B) :
    IsPlanarAt (⟨x, Or.inl hxA⟩ : ↥(A ∪ B)) ↔ IsPlanarAt (⟨x, hxA⟩ : ↥A) := by
  have h₁ : IsOpenEmbedding (inclusion (sdiff_subset : A \ B ⊆ A)) :=
    isOpenEmbedding_inclusion_diff hB _ subset_union_left
  have h₂ : IsOpenEmbedding (inclusion (sdiff_subset.trans subset_union_left : A \ B ⊆ A ∪ B)) :=
    isOpenEmbedding_inclusion_diff hB _ subset_rfl
  exact (isPlanarAt_iff_of_isOpenEmbedding h₂ (x := ⟨x, hxA, hxB⟩)).trans
    (isPlanarAt_iff_of_isOpenEmbedding h₁ (x := ⟨x, hxA, hxB⟩)).symm

/-- **Pulling a disc chart back into a piece.**  Let `L` be a subset of a space `Z` and `h` a
homeomorphism of `L` onto a subset `Q` of a space `Y`.  Let `O ⊆ Q` be open in `Y` and `W ⊆ L`
open in `Z`, such that `h` maps into `O` only points of `W`.  Then an open embedding `E` of the
plane into `Y` with values in `O`, read through `h`, is an open embedding of the plane
into `Z`. -/
theorem isOpenEmbedding_symm_comp {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {L : Set Z} {Q : Set Y} (h : ↥L ≃ₜ ↥Q) {O : Set Y} (hOQ : O ⊆ Q) {W : Set Z}
    (hW : IsOpen W) (hWL : W ⊆ L) (hhW : ∀ x : ↥L, (h x : Y) ∈ O → (x : Z) ∈ W)
    {E : EuclideanSpace ℝ (Fin 2) → Y} (hE : IsOpenEmbedding E) (hEO : range E ⊆ O) :
    IsOpenEmbedding fun v => ((h.symm ⟨E v, hOQ (hEO (mem_range_self v))⟩ : ↥L) : Z) := by
  have hc : Continuous fun v => ((h.symm ⟨E v, hOQ (hEO (mem_range_self v))⟩ : ↥L) : Z) :=
    continuous_subtype_val.comp (h.symm.continuous.comp (hE.continuous.subtype_mk _))
  have hi : Injective fun v => ((h.symm ⟨E v, hOQ (hEO (mem_range_self v))⟩ : ↥L) : Z) := by
    intro v w hvw
    have h1 := h.symm.injective (Subtype.ext hvw)
    exact hE.injective (congrArg Subtype.val h1)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi fun U hU => ?_
  -- the image of `U`, as a subset of `L`, is open in `L` and lies in `W`
  have hT : IsOpen {x : ↥L | (h x : Y) ∈ E '' U} :=
    (hE.isOpenMap U hU).preimage (continuous_subtype_val.comp h.continuous)
  obtain ⟨V, hV, hVT⟩ := isOpen_induced_iff.1 hT
  have himg : (fun v => ((h.symm ⟨E v, hOQ (hEO (mem_range_self v))⟩ : ↥L) : Z)) '' U =
      V ∩ W := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hmem : h.symm ⟨E v, hOQ (hEO (mem_range_self v))⟩ ∈
          {x : ↥L | (h x : Y) ∈ E '' U} := by
        show (h (h.symm ⟨E v, _⟩) : Y) ∈ E '' U
        rw [Homeomorph.apply_symm_apply]
        exact mem_image_of_mem E hv
      refine ⟨?_, hhW _ ?_⟩
      · rw [← hVT] at hmem
        exact hmem
      · rw [Homeomorph.apply_symm_apply]
        exact hEO (mem_range_self v)
    · rintro ⟨hzV, hzW⟩
      have hz : (⟨z, hWL hzW⟩ : ↥L) ∈ {x : ↥L | (h x : Y) ∈ E '' U} := by
        rw [← hVT]
        exact hzV
      obtain ⟨v, hv, hvz⟩ := hz
      refine ⟨v, hv, ?_⟩
      show ((h.symm ⟨E v, _⟩ : ↥L) : Z) = z
      have h2 : (⟨E v, hOQ (hEO (mem_range_self v))⟩ : ↥Q) = h ⟨z, hWL hzW⟩ := Subtype.ext hvz
      rw [h2, Homeomorph.symm_apply_apply]
  rw [himg]
  exact hV.inter hW

/-- **The boundary circle of a piece.**  Let `L` be a subset of type `(g, 1, 0)` of a Hausdorff
space `Z` all of whose points are planar, and `c` an embedded circle in `L` whose complement in
`L` is open in `Z`.  Then the points of the circle are not planar points of `L`: the circle is
the boundary circle of `L`. -/
theorem IsOfType.not_isPlanarAt_of_isOpen_diff {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (hZ : ∀ x : Z, IsPlanarAt x) {L : Set Z} {g : ℕ} (hL : IsOfType ↥L g 1 0) {c : Circle → Z}
    (hc : Continuous c) (hci : Injective c) (hcL : range c ⊆ L) (hopen : IsOpen (L \ range c))
    (z : Circle) : ¬ IsPlanarAt (⟨c z, hcL (mem_range_self z)⟩ : ↥L) := by
  obtain ⟨D, P, hD, -, -, hcard, ⟨e⟩⟩ := hL
  have hP : P = ∅ := Finset.card_eq_zero.1 hcard
  subst hP
  have hset : ((⋃ j, D j '' ball 0 1) ∪ ((∅ : Finset (standard g)) : Set (standard g)))ᶜ =
      (⋃ j, D j '' ball 0 1)ᶜ := by
    rw [Finset.coe_empty, union_empty]
  let e' : ↥L ≃ₜ ↥(⋃ j, D j '' ball 0 1)ᶜ := e.trans (Homeomorph.setCongr hset)
  have hMp : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
  -- the boundary circle of `L` given by its type
  have hmem : ∀ w : Circle, D 0 (circlePlane w) ∈ (⋃ j, D j '' ball 0 1)ᶜ := by
    intro w hw
    obtain ⟨j, u, hu, huw⟩ := mem_iUnion.1 hw
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [(hD 0).injective huw, mem_ball_zero_iff, norm_circlePlane] at hu
    exact lt_irrefl _ hu
  have hδnp : ∀ w : Circle, ¬ IsPlanarAt (e'.symm ⟨D 0 (circlePlane w), hmem w⟩) := by
    intro w
    rw [← isPlanarAt_homeomorph_iff e', Homeomorph.apply_symm_apply,
      not_isPlanarAt_compl_iUnion_iff hMp fun j => (hD j).continuous]
    exact mem_iUnion.2 ⟨0, circlePlane w,
      by rw [mem_sphere_zero_iff_norm, norm_circlePlane], rfl⟩
  have hδc : ∀ w : Circle, ((e'.symm ⟨D 0 (circlePlane w), hmem w⟩ : ↥L) : Z) ∈ range c := by
    intro w
    by_contra hw
    have hint : ((e'.symm ⟨D 0 (circlePlane w), hmem w⟩ : ↥L) : Z) ∈ interior L :=
      interior_maximal sdiff_subset hopen ⟨Subtype.coe_prop _, hw⟩
    exact hδnp w (IsPlanarAt.of_mem_interior hint (hZ _))
  choose θ hθ using hδc
  have hemb : IsEmbedding c := (hc.isClosedEmbedding hci).isEmbedding
  have hθc : Continuous θ := by
    rw [hemb.continuous_iff]
    have h1 : Continuous fun w : Circle =>
        ((e'.symm ⟨D 0 (circlePlane w), hmem w⟩ : ↥L) : Z) :=
      continuous_subtype_val.comp (e'.symm.continuous.comp
        (((hD 0).continuous.comp continuous_circlePlane).subtype_mk _))
    exact h1.congr fun w => (hθ w).symm
  have hθi : Injective θ := by
    intro w w' hww
    have h1 : ((e'.symm ⟨D 0 (circlePlane w), hmem w⟩ : ↥L) : Z) =
        ((e'.symm ⟨D 0 (circlePlane w'), hmem w'⟩ : ↥L) : Z) := by
      rw [← hθ w, ← hθ w', hww]
    have h2 := congrArg Subtype.val (e'.symm.injective (Subtype.ext h1))
    exact injective_circlePlane ((hD 0).injective h2)
  obtain ⟨w, rfl⟩ := Circle.surjective_of_continuous_of_injective hθc hθi z
  have h3 : (⟨c (θ w), hcL (mem_range_self (θ w))⟩ : ↥L) =
      e'.symm ⟨D 0 (circlePlane w), hmem w⟩ := Subtype.ext (hθ w)
  rw [h3]
  exact hδnp w

/-- **Embedding a typed surface into a piece of a model.**  Let `L` be a subset of type
`(g, 1, 0)` of a Hausdorff space `Z` all of whose points are planar, and `c` an embedded circle in
`L` whose complement in `L` is open in `Z`.  Let `S` be a surface of type `(g, n + 1, 0)` with
an embedded circle `γ` of points that are not planar.  Then `S` embeds into `Z` as `L` minus `n`
open discs, given by open embeddings of the plane into `Z` with pairwise disjoint closed unit
discs inside `L` and off the circle; and on the circles the embedding is `z ↦ z` or `z ↦ z⁻¹`:
it sends `γ z` to `c (z ^ ε)` for a sign `ε`. -/
theorem IsOfType.exists_embedding_of_isOpen_diff {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (hZ : ∀ x : Z, IsPlanarAt x) {L : Set Z} {g n : ℕ} (hL : IsOfType ↥L g 1 0)
    {c : Circle → Z} (hc : Continuous c) (hci : Injective c) (hcL : range c ⊆ L)
    (hopen : IsOpen (L \ range c)) {S : Type*} [TopologicalSpace S]
    (hS : IsOfType S g (n + 1) 0) {γ : Circle → S} (hγ : Continuous γ) (hγi : Injective γ)
    (hγb : ∀ z, ¬ IsPlanarAt (γ z)) :
    ∃ (G : S → Z) (F : Fin n → EuclideanSpace ℝ (Fin 2) → Z) (ε : ℤˣ),
      Continuous G ∧ Injective G ∧ (∀ z, G (γ z) = c (z ^ (ε : ℤ))) ∧
      (∀ j, IsOpenEmbedding (F j)) ∧
      (Pairwise fun i j => Disjoint (F i '' closedBall 0 1) (F j '' closedBall 0 1)) ∧
      (∀ j, F j '' closedBall 0 1 ⊆ L \ range c) ∧ range G = L \ ⋃ j, F j '' ball 0 1 := by
  classical
  -- a system of `1 + n` discs of the standard surface, the first one for the marked circle
  have hS' : IsOfType S g (1 + n) 0 := by
    rw [add_comm]
    exact hS
  obtain ⟨D, -, hD, hdisj, -, -, -⟩ := hS
  set E : Fin (1 + n) → EuclideanSpace ℝ (Fin 2) → standard g :=
    fun j => D (Fin.cast (add_comm 1 n) j) with hEdef
  have hE : ∀ j, IsOpenEmbedding (E j) := fun j => hD _
  have hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) :=
    fun i j hij => hdisj fun h => hij (Fin.cast_injective _ h)
  -- the normal form of `S`
  obtain ⟨HA, εA, hHA⟩ := hS'.exists_homeomorph_compl_discs_of_circles (k := 1) (m := n)
    (γ := fun _ => γ) (fun _ => hγ) (fun _ => hγi) (fun _ z => hγb z)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) ⟨Homeomorph.refl _⟩ hE hEd
  set E₀ : EuclideanSpace ℝ (Fin 2) → standard g := E (Fin.castAdd n 0) with hE₀
  -- the normal form of `L`, with the first disc only
  have hL' : IsOfType ↥L g (1 + 0) 0 := hL
  obtain ⟨HL, εL, hHL⟩ := hL'.exists_homeomorph_compl_discs_of_circles (k := 1) (m := 0)
    (γ := fun _ z => (⟨c z, hcL (mem_range_self z)⟩ : ↥L)) (fun _ => hc.subtype_mk _)
    (fun _ z w hzw => hci (congrArg Subtype.val hzw))
    (fun _ z => hL.not_isPlanarAt_of_isOpen_diff hZ hc hci hcL hopen z)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) ⟨Homeomorph.refl _⟩
    (E := fun _ => E₀) (fun _ => hE _)
    (fun i j hij => absurd (Fin.ext (by have := i.2; have := j.2; omega)) hij)
  have hQ : ∀ y : standard g, y ∈ (⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ ↔ y ∉ E₀ '' ball 0 1 := by
    intro y
    rw [mem_compl_iff, iUnion_const]
  have hO : IsOpen (E₀ '' closedBall 0 1)ᶜ :=
    ((isCompact_closedBall 0 1).image (hE _).continuous).isClosed.isOpen_compl
  have hOQ : (E₀ '' closedBall 0 1)ᶜ ⊆ (⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ := by
    intro y hy
    rw [hQ]
    exact fun h => hy (image_mono ball_subset_closedBall h)
  have hhW : ∀ x : ↥L, (HL x : standard g) ∈ (E₀ '' closedBall 0 1)ᶜ →
      (x : Z) ∈ L \ range c := by
    rintro x hx
    refine ⟨x.2, ?_⟩
    rintro ⟨z, hz⟩
    apply hx
    have hxz : x = ⟨c z, hcL (mem_range_self z)⟩ := Subtype.ext hz.symm
    rw [hxz, hHL 0 z]
    exact mem_image_of_mem _ (by rw [mem_closedBall_zero_iff, norm_circlePlane])
  -- the other discs, shrunk off the first closed disc
  have hne : ∀ j : Fin n, Fin.castAdd n (0 : Fin 1) ≠ Fin.natAdd 1 j := by
    intro j h
    have := congrArg Fin.val h
    simp at this
    omega
  have hsub : ∀ j : Fin n, E (Fin.natAdd 1 j) '' closedBall 0 1 ⊆ (E₀ '' closedBall 0 1)ᶜ :=
    fun j y hy hy0 => disjoint_left.1 (hEd (hne j)) hy0 hy
  have hex : ∀ j : Fin n, ∃ E' : EuclideanSpace ℝ (Fin 2) → standard g, IsOpenEmbedding E' ∧
      range E' ⊆ (E₀ '' closedBall 0 1)ᶜ ∧ E' '' ball 0 1 = E (Fin.natAdd 1 j) '' ball 0 1 ∧
      E' '' closedBall 0 1 = E (Fin.natAdd 1 j) '' closedBall 0 1 := by
    intro j
    obtain ⟨E', h1, h2, -, h3, h4, -⟩ :=
      exists_isOpenEmbedding_range_subset (hE (Fin.natAdd 1 j)) hO (hsub j)
    exact ⟨E', h1, h2, h3, h4⟩
  choose E' hE' hE'O hE'b hE'c using hex
  have hmemQ : ∀ s : S, ((HA s : ↥(⋃ j, E j '' ball 0 1)ᶜ) : standard g) ∈
      (⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ := by
    intro s
    rw [hQ]
    exact fun h => (HA s).2 (mem_iUnion.2 ⟨Fin.castAdd n 0, h⟩)
  refine ⟨fun s => ((HL.symm ⟨(HA s : standard g), hmemQ s⟩ : ↥L) : Z),
    fun j v => ((HL.symm ⟨E' j v, hOQ (hE'O j (mem_range_self v))⟩ : ↥L) : Z),
    εA 0 * εL 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (HL.symm.continuous.comp
      ((continuous_subtype_val.comp HA.continuous).subtype_mk _))
  · intro s t hst
    have h1 := HL.symm.injective (Subtype.ext hst)
    have h2 : (HA s : standard g) = HA t :=
      congrArg (fun q : ↥(⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ => (q : standard g)) h1
    exact HA.injective (Subtype.ext h2)
  · intro z
    have key : (⟨(HA (γ z) : standard g), hmemQ (γ z)⟩ : ↥(⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ) =
        HL ⟨c (z ^ ((εA 0 * εL 0 : ℤˣ) : ℤ)), hcL (mem_range_self _)⟩ := by
      apply Subtype.ext
      show (HA (γ z) : standard g) = _
      rw [hHA 0 z, hHL 0]
      have hpow : (z ^ ((εA 0 * εL 0 : ℤˣ) : ℤ)) ^ ((εL 0 : ℤˣ) : ℤ) = z ^ ((εA 0 : ℤˣ) : ℤ) := by
        rw [← zpow_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]
      rw [hpow]
    show ((HL.symm ⟨(HA (γ z) : standard g), hmemQ (γ z)⟩ : ↥L) : Z) = _
    rw [key, Homeomorph.symm_apply_apply]
  · exact fun j => isOpenEmbedding_symm_comp HL hOQ hopen sdiff_subset hhW (hE' j) (hE'O j)
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    have h1 := congrArg Subtype.val (HL.symm.injective (Subtype.ext hvw))
    have hne' : Fin.natAdd 1 i ≠ Fin.natAdd 1 j := fun h => hij (Fin.natAdd_injective n 1 h)
    have hi : E' i v ∈ E (Fin.natAdd 1 i) '' closedBall 0 1 := by
      rw [← hE'c i]
      exact mem_image_of_mem _ hv
    have hj : E' i v ∈ E (Fin.natAdd 1 j) '' closedBall 0 1 := by
      rw [← hE'c j]
      exact ⟨w, hw, h1⟩
    exact disjoint_left.1 (hEd hne') hi hj
  · rintro j _ ⟨v, hv, rfl⟩
    refine hhW _ ?_
    rw [Homeomorph.apply_symm_apply]
    exact hE'O j (mem_range_self v)
  · ext z
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨Subtype.coe_prop _, fun hmem => ?_⟩
      obtain ⟨j, v, hv, hvs⟩ := mem_iUnion.1 hmem
      have h1 : E' j v = (HA s : standard g) :=
        congrArg Subtype.val (HL.symm.injective (Subtype.ext hvs))
      refine (HA s).2 (mem_iUnion.2 ⟨Fin.natAdd 1 j, ?_⟩)
      rw [← hE'b j, ← h1]
      exact mem_image_of_mem _ hv
    · rintro ⟨hzL, hzF⟩
      have hy : ((HL ⟨z, hzL⟩ : ↥(⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ) : standard g) ∈
          (⋃ j, E j '' ball 0 1)ᶜ := by
        intro hmem
        obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
        induction j using Fin.addCases with
        | left i =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          exact (hQ _).1 (HL ⟨z, hzL⟩).2 hj
        | right j =>
          rw [← hE'b j] at hj
          obtain ⟨v, hv, hvz⟩ := hj
          refine hzF (mem_iUnion.2 ⟨j, v, hv, ?_⟩)
          show ((HL.symm ⟨E' j v, _⟩ : ↥L) : Z) = z
          have h2 : (⟨E' j v, hOQ (hE'O j (mem_range_self v))⟩ :
              ↥(⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ) = HL ⟨z, hzL⟩ := Subtype.ext hvz
          rw [h2, Homeomorph.symm_apply_apply]
      refine ⟨HA.symm ⟨_, hy⟩, ?_⟩
      show ((HL.symm ⟨(HA (HA.symm ⟨_, hy⟩) : standard g), _⟩ : ↥L) : Z) = z
      have h3 : (⟨(HA (HA.symm ⟨_, hy⟩) : standard g), hmemQ _⟩ :
          ↥(⋃ _j : Fin (1 + 0), E₀ '' ball 0 1)ᶜ) = HL ⟨z, hzL⟩ := by
        apply Subtype.ext
        show (HA (HA.symm ⟨_, hy⟩) : standard g) = _
        rw [Homeomorph.apply_symm_apply]
      rw [h3, Homeomorph.symm_apply_apply]

/-- **Union along a circle, from a model.**  Let `Z` be a space homeomorphic to the standard
surface of genus `g`, the union of two closed subsets `L` and `R` of types `(g₁, 1, 0)` and
`(g₂, 1, 0)` which meet in an embedded circle `c`, and suppose that some homeomorphism `μ` of `Z`
preserves `R` and reverses the circle.  Then, for subsets `A` and `B` of a Hausdorff space of
types `(g₁, n₁ + 1, 0)` and `(g₂, n₂ + 1, 0)` whose intersection is an embedded circle
consisting of non-planar points of `A` and of `B`, the union `A ∪ B` has type
`(g, n₁ + n₂, 0)`. -/
theorem IsOfType.union_of_cut {Z : Type*} [TopologicalSpace Z] {g g₁ g₂ : ℕ}
    (hZ : Nonempty (Z ≃ₜ standard g)) {L R : Set Z} (hLc : IsClosed L) (hRc : IsClosed R)
    (hLR : L ∪ R = univ) {c : Circle → Z} (hc : Continuous c) (hci : Injective c)
    (hLRc : L ∩ R = range c) (μ : Z ≃ₜ Z) (hμR : μ '' R = R) (hμc : ∀ z, μ (c z) = c z⁻¹)
    (hL : IsOfType ↥L g₁ 1 0) (hR : IsOfType ↥R g₂ 1 0)
    {X : Type*} [TopologicalSpace X] [T2Space X] {A B : Set X} {n₁ n₂ : ℕ}
    (hA : IsOfType ↥A g₁ (n₁ + 1) 0) (hB : IsOfType ↥B g₂ (n₂ + 1) 0) {γ : Circle → X}
    (hγ : Continuous γ) (hγi : Injective γ) (hAB : A ∩ B = range γ)
    (hγA : ∀ x : ↥A, (x : X) ∈ range γ → ¬ IsPlanarAt x)
    (hγB : ∀ x : ↥B, (x : X) ∈ range γ → ¬ IsPlanarAt x) :
    IsOfType ↥(A ∪ B) g (n₁ + n₂) 0 := by
  classical
  obtain ⟨Φ⟩ := hZ
  have : T2Space Z := Φ.symm.t2Space
  have hZp : ∀ x : Z, IsPlanarAt x := fun x =>
    (isPlanarAt_homeomorph_iff Φ).1 (StandardModel.exists_chart g (Φ x))
  have hcL : range c ⊆ L := hLRc ▸ inter_subset_left
  have hcR : range c ⊆ R := hLRc ▸ inter_subset_right
  have hLopen : IsOpen (L \ range c) := by
    have h : L \ range c = Rᶜ := by
      ext z
      constructor
      · rintro ⟨hzL, hzc⟩ hzR
        exact hzc (hLRc ▸ ⟨hzL, hzR⟩)
      · intro hzR
        have hz : z ∈ L ∪ R := hLR ▸ mem_univ z
        exact ⟨hz.resolve_right hzR, fun hzc => hzR (hcR hzc)⟩
    rw [h]
    exact hRc.isOpen_compl
  have hRopen : IsOpen (R \ range c) := by
    have h : R \ range c = Lᶜ := by
      ext z
      constructor
      · rintro ⟨hzR, hzc⟩ hzL
        exact hzc (hLRc ▸ ⟨hzL, hzR⟩)
      · intro hzL
        have hz : z ∈ L ∪ R := hLR ▸ mem_univ z
        exact ⟨hz.resolve_left hzL, fun hzc => hzL (hcL hzc)⟩
    rw [h]
    exact hLc.isOpen_compl
  have hγmemA : ∀ z, γ z ∈ A := fun z => (hAB ▸ mem_range_self z : γ z ∈ A ∩ B).1
  have hγmemB : ∀ z, γ z ∈ B := fun z => (hAB ▸ mem_range_self z : γ z ∈ A ∩ B).2
  -- the two sides
  obtain ⟨GA, FA, ε, hGAc, hGAi, hGAγ, hFA, hFAd, hFAL, hGAr⟩ :=
    IsOfType.exists_embedding_of_isOpen_diff hZp hL hc hci hcL hLopen hA
      (γ := fun z => (⟨γ z, hγmemA z⟩ : ↥A)) (hγ.subtype_mk _)
      (fun z w hzw => hγi (congrArg Subtype.val hzw))
      (fun z => hγA _ (mem_range_self z))
  obtain ⟨GB, FB, hGBc, hGBi, hGBγ, hFB, hFBd, hFBR, hGBr⟩ :
      ∃ (GB : ↥B → Z) (FB : Fin n₂ → EuclideanSpace ℝ (Fin 2) → Z),
        Continuous GB ∧ Injective GB ∧ (∀ z, GB ⟨γ z, hγmemB z⟩ = c (z ^ (ε : ℤ))) ∧
        (∀ j, IsOpenEmbedding (FB j)) ∧
        (Pairwise fun i j => Disjoint (FB i '' closedBall 0 1) (FB j '' closedBall 0 1)) ∧
        (∀ j, FB j '' closedBall 0 1 ⊆ R \ range c) ∧ range GB = R \ ⋃ j, FB j '' ball 0 1 := by
    obtain ⟨GB, FB, ε', hGBc, hGBi, hGBγ, hFB, hFBd, hFBR, hGBr⟩ :=
      IsOfType.exists_embedding_of_isOpen_diff hZp hR hc hci hcR hRopen hB
        (γ := fun z => (⟨γ z, hγmemB z⟩ : ↥B)) (hγ.subtype_mk _)
        (fun z w hzw => hγi (congrArg Subtype.val hzw))
        (fun z => hγB _ (mem_range_self z))
    by_cases hε : ε' = ε
    · subst hε
      exact ⟨GB, FB, hGBc, hGBi, hGBγ, hFB, hFBd, hFBR, hGBr⟩
    · -- the signs differ: apply the reflection
      have hε' : ε' = -ε := by
        rcases Int.units_eq_one_or ε' with h1 | h1 <;> rcases Int.units_eq_one_or ε with h2 | h2
          <;> simp_all
      have hμrange : μ '' range c = range c := by
        ext z
        constructor
        · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
          exact ⟨w⁻¹, (hμc w).symm⟩
        · rintro ⟨w, rfl⟩
          exact ⟨c w⁻¹, mem_range_self _, by rw [hμc, inv_inv]⟩
      have hμdiff : μ '' (R \ range c) = R \ range c := by
        rw [image_sdiff μ.injective, hμR, hμrange]
      refine ⟨fun b => μ (GB b), fun j v => μ (FB j v), μ.continuous.comp hGBc,
        μ.injective.comp hGBi, fun z => ?_, fun j => μ.isOpenEmbedding.comp (hFB j),
        fun i j hij => ?_, fun j => ?_, ?_⟩
      · show μ (GB ⟨γ z, hγmemB z⟩) = _
        rw [hGBγ, hμc, hε', Units.val_neg, zpow_neg, inv_inv]
      · have h1 : ∀ (i : Fin n₂) (K : Set (EuclideanSpace ℝ (Fin 2))),
            (fun v => μ (FB i v)) '' K = μ '' (FB i '' K) := fun i K => (image_image _ _ _).symm
        show Disjoint ((fun v => μ (FB i v)) '' closedBall 0 1)
          ((fun v => μ (FB j v)) '' closedBall 0 1)
        rw [h1, h1]
        exact disjoint_image_of_injective μ.injective (hFBd hij)
      · have h1 : (fun v => μ (FB j v)) '' closedBall 0 1 = μ '' (FB j '' closedBall 0 1) :=
          (image_image _ _ _).symm
        show (fun v => μ (FB j v)) '' closedBall 0 1 ⊆ R \ range c
        rw [h1, ← hμdiff]
        exact image_mono (hFBR j)
      · have h1 : range (fun b => μ (GB b)) = μ '' range GB := by
          rw [← image_univ, ← image_univ, image_image]
        have h2 : ∀ j : Fin n₂, (fun v => μ (FB j v)) '' ball 0 1 = μ '' (FB j '' ball 0 1) :=
          fun j => (image_image _ _ _).symm
        show range (fun b => μ (GB b)) = R \ ⋃ j, (fun v => μ (FB j v)) '' ball 0 1
        rw [h1, hGBr, image_sdiff μ.injective, hμR, image_iUnion]
        simp only [h2]
  -- the two embeddings agree on the common circle and paste
  have hAc : IsCompact A := isCompact_iff_compactSpace.2 hA.compactSpace
  have hBc : IsCompact B := isCompact_iff_compactSpace.2 hB.compactSpace
  have hpow : ∀ w : Circle, (w ^ (ε : ℤ)) ^ (ε : ℤ) = w := fun w => by
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  have hkeyA : ∀ (a : ↥A) (w : Circle), GA a = c w → (a : X) = γ (w ^ (ε : ℤ)) := by
    intro a w haw
    have h1 : GA ⟨γ (w ^ (ε : ℤ)), hγmemA _⟩ = c w := by rw [hGAγ, hpow]
    exact congrArg Subtype.val (hGAi (haw.trans h1.symm))
  have hkeyB : ∀ (b : ↥B) (w : Circle), GB b = c w → (b : X) = γ (w ^ (ε : ℤ)) := by
    intro b w hbw
    have h1 : GB ⟨γ (w ^ (ε : ℤ)), hγmemB _⟩ = c w := by rw [hGBγ, hpow]
    exact congrArg Subtype.val (hGBi (hbw.trans h1.symm))
  have hGAL : ∀ a : ↥A, GA a ∈ L := fun a =>
    (hGAr ▸ mem_range_self a : GA a ∈ L \ ⋃ j, FA j '' ball 0 1).1
  have hGBR : ∀ b : ↥B, GB b ∈ R := fun b =>
    (hGBr ▸ mem_range_self b : GB b ∈ R \ ⋃ j, FB j '' ball 0 1).1
  let G : ↥(A ∪ B) → Z := fun x =>
    if h : (x : X) ∈ A then GA ⟨x, h⟩ else GB ⟨x, x.2.resolve_left h⟩
  have hG_A : ∀ (x : ↥(A ∪ B)) (h : (x : X) ∈ A), G x = GA ⟨x, h⟩ := fun x h => dif_pos h
  have hG_B : ∀ (x : ↥(A ∪ B)) (h : (x : X) ∈ B), G x = GB ⟨x, h⟩ := by
    intro x h
    by_cases hxA : (x : X) ∈ A
    · obtain ⟨z, hz⟩ : (x : X) ∈ range γ := hAB ▸ ⟨hxA, h⟩
      have h1 : (⟨x, hxA⟩ : ↥A) = ⟨γ z, hγmemA z⟩ := Subtype.ext hz.symm
      have h2 : (⟨x, h⟩ : ↥B) = ⟨γ z, hγmemB z⟩ := Subtype.ext hz.symm
      rw [hG_A x hxA, h1, h2, hGAγ, hGBγ]
    · exact dif_neg hxA
  have hGc : Continuous G := by
    have hSA : IsClosed {x : ↥(A ∪ B) | (x : X) ∈ A} := hAc.isClosed.preimage continuous_subtype_val
    have hSB : IsClosed {x : ↥(A ∪ B) | (x : X) ∈ B} := hBc.isClosed.preimage continuous_subtype_val
    have h1 : ContinuousOn G {x : ↥(A ∪ B) | (x : X) ∈ A} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : ({x : ↥(A ∪ B) | (x : X) ∈ A}).domRestrict G =
          fun x : {x : ↥(A ∪ B) | (x : X) ∈ A} => GA ⟨x.1.1, x.2⟩ :=
        funext fun x => hG_A x.1 x.2
      rw [h]
      exact hGAc.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have h2 : ContinuousOn G {x : ↥(A ∪ B) | (x : X) ∈ B} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h : ({x : ↥(A ∪ B) | (x : X) ∈ B}).domRestrict G =
          fun x : {x : ↥(A ∪ B) | (x : X) ∈ B} => GB ⟨x.1.1, x.2⟩ :=
        funext fun x => hG_B x.1 x.2
      rw [h]
      exact hGBc.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have h3 := h1.union_of_isClosed h2 hSA hSB
    have h4 : {x : ↥(A ∪ B) | (x : X) ∈ A} ∪ {x : ↥(A ∪ B) | (x : X) ∈ B} = univ :=
      eq_univ_of_forall fun x => x.2
    rw [h4] at h3
    exact continuousOn_univ.1 h3
  have hmixed : ∀ (x y : ↥(A ∪ B)), (x : X) ∈ A → (y : X) ∈ B → G x = G y → x = y := by
    intro x y hx hy hxy
    rw [hG_A x hx, hG_B y hy] at hxy
    obtain ⟨w, hw⟩ : GA ⟨x, hx⟩ ∈ range c := hLRc ▸ ⟨hGAL _, hxy ▸ hGBR _⟩
    have h1 := hkeyA ⟨x, hx⟩ w hw.symm
    have h2 := hkeyB ⟨y, hy⟩ w (hxy ▸ hw.symm)
    exact Subtype.ext (h1.trans h2.symm)
  have hGi : Injective G := by
    intro x y hxy
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · rw [hG_A x hx, hG_A y hy] at hxy
      exact Subtype.ext (congrArg (fun a : ↥A => (a : X)) (hGAi hxy))
    · exact hmixed x y hx hy hxy
    · exact (hmixed y x hy hx hxy.symm).symm
    · rw [hG_B x hx, hG_B y hy] at hxy
      exact Subtype.ext (congrArg (fun b : ↥B => (b : X)) (hGBi hxy))
  -- the discs of the union
  let F : Fin (n₁ + n₂) → EuclideanSpace ℝ (Fin 2) → Z :=
    Fin.addCases (motive := fun _ => EuclideanSpace ℝ (Fin 2) → Z) FA FB
  have hFl : ∀ i, F (Fin.castAdd n₂ i) = FA i := fun i => Fin.addCases_left i
  have hFr : ∀ j, F (Fin.natAdd n₁ j) = FB j := fun j => Fin.addCases_right j
  have hF : ∀ j, IsOpenEmbedding (F j) := by
    intro j
    induction j using Fin.addCases with
    | left i => rw [hFl]; exact hFA i
    | right j => rw [hFr]; exact hFB j
  have hLRdisj : Disjoint (L \ range c) (R \ range c) := by
    rw [disjoint_left]
    rintro p ⟨hpL, hpc⟩ ⟨hpR, -⟩
    exact hpc (hLRc ▸ ⟨hpL, hpR⟩)
  have hFd : Pairwise fun i j => Disjoint (F i '' closedBall 0 1) (F j '' closedBall 0 1) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hFl, hFl]
        exact hFAd fun h => hij (congrArg _ h)
      | right j =>
        rw [hFl, hFr]
        exact hLRdisj.mono (hFAL i) (hFBR j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        rw [hFl, hFr]
        exact (hLRdisj.mono (hFAL j) (hFBR i)).symm
      | right j =>
        rw [hFr, hFr]
        exact hFBd fun h => hij (congrArg _ h)
  have hFmem : ∀ p : Z, p ∈ ⋃ j, F j '' ball 0 1 ↔
      p ∈ ⋃ j, FA j '' ball 0 1 ∨ p ∈ ⋃ j, FB j '' ball 0 1 := by
    intro p
    constructor
    · intro hp
      obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      induction j using Fin.addCases with
      | left i => rw [hFl] at hj; exact Or.inl (mem_iUnion.2 ⟨i, hj⟩)
      | right j => rw [hFr] at hj; exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
    · rintro (hp | hp)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨Fin.castAdd n₂ i, by rw [hFl]; exact hi⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
        exact mem_iUnion.2 ⟨Fin.natAdd n₁ j, by rw [hFr]; exact hj⟩
  have hFAoff : ∀ p ∈ R, p ∉ ⋃ j, FA j '' ball 0 1 := by
    intro p hpR hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    have h1 := hFAL j (image_mono ball_subset_closedBall hj)
    exact h1.2 (hLRc ▸ ⟨h1.1, hpR⟩)
  have hFBoff : ∀ p ∈ L, p ∉ ⋃ j, FB j '' ball 0 1 := by
    intro p hpL hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    have h1 := hFBR j (image_mono ball_subset_closedBall hj)
    exact h1.2 (hLRc ▸ ⟨hpL, h1.1⟩)
  have hGr : range G = (⋃ j, F j '' ball 0 1)ᶜ := by
    ext p
    rw [mem_compl_iff, hFmem, not_or]
    constructor
    · rintro ⟨x, rfl⟩
      rcases x.2 with hx | hx
      · rw [hG_A x hx]
        exact ⟨(hGAr ▸ mem_range_self _ : GA ⟨x, hx⟩ ∈ L \ ⋃ j, FA j '' ball 0 1).2,
          hFBoff _ (hGAL _)⟩
      · rw [hG_B x hx]
        exact ⟨hFAoff _ (hGBR _),
          (hGBr ▸ mem_range_self _ : GB ⟨x, hx⟩ ∈ R \ ⋃ j, FB j '' ball 0 1).2⟩
    · rintro ⟨hpA, hpB⟩
      have hp : p ∈ L ∪ R := hLR ▸ mem_univ p
      rcases hp with hpL | hpR
      · obtain ⟨a, rfl⟩ : p ∈ range GA := hGAr ▸ ⟨hpL, hpA⟩
        exact ⟨⟨a, Or.inl a.2⟩, hG_A _ a.2⟩
      · obtain ⟨b, rfl⟩ : p ∈ range GB := hGBr ▸ ⟨hpR, hpB⟩
        exact ⟨⟨b, Or.inr b.2⟩, hG_B _ b.2⟩
  -- conclusion
  have : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.1 (hAc.union hBc)
  have hΦGc : Continuous fun x => Φ (G x) := Φ.continuous.comp hGc
  have hΦGi : Injective fun x => Φ (G x) := Φ.injective.comp hGi
  have hrange : range (fun x => Φ (G x)) =
      ((⋃ j, (fun v => Φ (F j v)) '' ball 0 1) ∪
        ((∅ : Finset (standard g)) : Set (standard g)))ᶜ := by
    have h1 : range (fun x => Φ (G x)) = Φ '' range G := by
      rw [← image_univ, ← image_univ, image_image]
    have h2 : ∀ j, (fun v => Φ (F j v)) '' ball 0 1 = Φ '' (F j '' ball 0 1) :=
      fun j => (image_image _ _ _).symm
    rw [h1, hGr, image_compl_eq Φ.bijective, image_iUnion, Finset.coe_empty, union_empty]
    simp only [h2]
  refine ⟨fun j v => Φ (F j v), ∅, fun j => Φ.isOpenEmbedding.comp (hF j), fun i j hij => ?_,
    fun j => by simp, rfl,
    ⟨((hΦGc.isClosedEmbedding hΦGi).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr hrange)⟩⟩
  have h1 : ∀ (j : Fin (n₁ + n₂)) (K : Set (EuclideanSpace ℝ (Fin 2))),
      (fun v => Φ (F j v)) '' K = Φ '' (F j '' K) := fun j K => (image_image _ _ _).symm
  show Disjoint ((fun v => Φ (F i v)) '' closedBall 0 1) ((fun v => Φ (F j v)) '' closedBall 0 1)
  rw [h1, h1]
  exact disjoint_image_of_injective Φ.injective (hFd hij)

/-- **Union along one circle.**  If `A` and `B` are subsets of a Hausdorff space of types
`(g₁, n₁ + 1, 0)` and `(g₂, n₂ + 1, 0)` whose intersection is an embedded circle consisting of
non-planar points of `A` and of `B`, then `A ∪ B` has type `(g₁ + g₂, n₁ + n₂, 0)`. -/
theorem IsOfType.union_of_inter_eq_range {X : Type*} [TopologicalSpace X] [T2Space X]
    {A B : Set X} {g₁ g₂ n₁ n₂ : ℕ} (hA : IsOfType ↥A g₁ (n₁ + 1) 0)
    (hB : IsOfType ↥B g₂ (n₂ + 1) 0) {γ : Circle → X} (hγ : Continuous γ) (hγi : Injective γ)
    (hAB : A ∩ B = range γ) (hγA : ∀ x : ↥A, (x : X) ∈ range γ → ¬ IsPlanarAt x)
    (hγB : ∀ x : ↥B, (x : X) ∈ range γ → ¬ IsPlanarAt x) :
    IsOfType ↥(A ∪ B) (g₁ + g₂) (n₁ + n₂) 0 := by
  obtain ⟨L, R, c, μ, hLc, hRc, hLR, hc, hci, hLRc, hμR, hμc, hL, hR⟩ :=
    exists_cut_standard g₁ g₂
  exact IsOfType.union_of_cut ⟨Homeomorph.refl _⟩ hLc hRc hLR hc hci hLRc μ hμR hμc hL hR hA hB
    hγ hγi hAB hγA hγB

/-- **Attaching collars.**  Let `A` be a subset of a Hausdorff space of type `(g, n, 0)` and
`Z i` finitely many pairwise disjoint subsets, each homeomorphic to an annulus (of type
`(0, 2, 0)`) and meeting `A` in an embedded circle `γ i` of non-planar points of `A` and of
`Z i`.  Then the union of `A` and the `Z i` has type `(g, n, 0)`. -/
theorem IsOfType.union_collars {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    {g n : ℕ} (hA : IsOfType ↥A g n 0) {ι : Type*} [Finite ι] {Z : ι → Set X}
    (hZ : ∀ i, IsOfType ↥(Z i) 0 2 0) (hZd : Pairwise fun i j => Disjoint (Z i) (Z j))
    {γ : ι → Circle → X} (hγ : ∀ i, Continuous (γ i)) (hγi : ∀ i, Injective (γ i))
    (hAZ : ∀ i, A ∩ Z i = range (γ i))
    (hγA : ∀ i, ∀ x : ↥A, (x : X) ∈ range (γ i) → ¬ IsPlanarAt x)
    (hγZ : ∀ i, ∀ x : ↥(Z i), (x : X) ∈ range (γ i) → ¬ IsPlanarAt x) :
    IsOfType ↥(A ∪ ⋃ i, Z i) g n 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hZc : ∀ i, IsCompact (Z i) := fun i => isCompact_iff_compactSpace.2 (hZ i).compactSpace
  have key : ∀ s : Finset ι, IsOfType ↥(A ∪ ⋃ i ∈ s, Z i) g n 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine hA.of_homeomorph (Homeomorph.setCongr ?_)
      simp
    | insert a s ha ih =>
      have hC : IsClosed (⋃ i ∈ s, Z i) :=
        s.finite_toSet.isClosed_biUnion fun i _ => (hZc i).isClosed
      have hoff : ∀ x ∈ Z a, x ∉ ⋃ i ∈ s, Z i := by
        intro x hxa hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        exact disjoint_left.1 (hZd (show i ≠ a from fun h => ha (h ▸ hi))) hxi hxa
      have hinter : (A ∪ ⋃ i ∈ s, Z i) ∩ Z a = range (γ a) := by
        rw [← hAZ a]
        ext x
        constructor
        · rintro ⟨hx | hx, hxa⟩
          · exact ⟨hx, hxa⟩
          · exact absurd hx (hoff x hxa)
        · rintro ⟨hx, hxa⟩
          exact ⟨Or.inl hx, hxa⟩
      have hγmemA : ∀ z, γ a z ∈ A := fun z => (hAZ a ▸ mem_range_self z : γ a z ∈ A ∩ Z a).1
      have hγmemZ : ∀ z, γ a z ∈ Z a := fun z => (hAZ a ▸ mem_range_self z : γ a z ∈ A ∩ Z a).2
      have hnp : ∀ x : ↥(A ∪ ⋃ i ∈ s, Z i), (x : X) ∈ range (γ a) → ¬ IsPlanarAt x := by
        rintro ⟨x, hx⟩ ⟨z, rfl⟩
        rw [isPlanarAt_union_iff hC (hγmemA z) (hoff _ (hγmemZ z))]
        exact hγA a _ (mem_range_self z)
      -- the surface has a boundary circle
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun hn => ?_
        obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := hA
        have hM : ∀ x : ↥(standard g), IsPlanarAt x := fun x => StandardModel.exists_chart g x
        have hall := (forall_isPlanarAt_iff_of_homeomorph D (P : Set (standard g)) hM
          (fun j => (hD j).continuous) (fun j => (hD j).injective) hdisj P.finite_toSet hDP
          e).2 hn
        exact hγA a ⟨γ a 1, hγmemA 1⟩ (mem_range_self 1) (hall _)
      have h := IsOfType.union_of_inter_eq_range (g₂ := 0) (n₂ := 1) ih (hZ a) (hγ a) (hγi a)
        hinter hnp (hγZ a)
      refine h.of_homeomorph (Homeomorph.setCongr ?_)
      rw [Finset.set_biUnion_insert, union_comm (Z a), union_assoc]
  refine (key Finset.univ).of_homeomorph (Homeomorph.setCongr ?_)
  simp

end Surface
