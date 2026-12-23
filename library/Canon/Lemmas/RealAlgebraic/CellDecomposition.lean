/-
Cell decompositions of Euclidean space adapted to polynomials, and neighbourhood retractions
onto real algebraic sets.
-/
import Canon.Lemmas.RealAlgebraic.Cylinder
import Canon.Lemmas.RealAlgebraic.NeighbourhoodRetract
import Canon.Lemmas.RealAlgebraic.RootContinuity
import Mathlib.Topology.ExtendFrom

/-!
# Cell decompositions

A cell decomposition of a space here is a finite partition into connected cells such that the
closure of a cell is a union of cells, two different cells do not lie in each other's closures,
the closure of a cell is a retract of the space, and a cell is locally connected at the points of
its closure.  A closed union of cells is then a neighbourhood retract.

## Main definitions

* `RealAlgebraic.IsCellDecomposition 𝒞`.
* `RealAlgebraic.IsZeroOrNeZeroOn f C`: `f` vanishes everywhere or nowhere on `C`.

## Main results

* `RealAlgebraic.IsCellDecomposition.isNbhdRetract_biUnion`: closed unions of cells.
* `RealAlgebraic.exists_cellDecomposition_cylinder`: the cells of a cylinder cut by the real
  roots of monic polynomials.
-/

open Set Topology Filter Polynomial

universe u

namespace RealAlgebraic

/-- The function `f` vanishes everywhere on `C` or nowhere on it. -/
def IsZeroOrNeZeroOn {X : Type*} (f : X → ℝ) (C : Set X) : Prop :=
  (∀ x ∈ C, f x = 0) ∨ ∀ x ∈ C, f x ≠ 0

/-- A finite partition of a space into cells with retractions onto their closures. -/
structure IsCellDecomposition {X : Type*} [TopologicalSpace X] (𝒞 : Finset (Set X)) : Prop where
  /-- No cell is empty. -/
  nonempty : ∀ C ∈ 𝒞, C.Nonempty
  /-- Cells are connected. -/
  preconnected : ∀ C ∈ 𝒞, IsPreconnected C
  /-- Cells are disjoint. -/
  eq_of_mem : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, ∀ x, x ∈ C → x ∈ D → C = D
  /-- Every point lies in a cell. -/
  cover : ∀ x, ∃ C ∈ 𝒞, x ∈ C
  /-- The closure of a cell is a union of cells. -/
  frontier : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, (D ∩ closure C).Nonempty → D ⊆ closure C
  /-- Two cells in each other's closure are equal. -/
  antisymm : ∀ C ∈ 𝒞, ∀ D ∈ 𝒞, D ⊆ closure C → C ⊆ closure D → C = D
  /-- The closure of a cell is a retract of the space. -/
  retract : ∀ C ∈ 𝒞, ∃ r : X → X, Continuous r ∧ (∀ x, r x ∈ closure C) ∧ EqOn r id (closure C)
  /-- A cell is locally connected at the points of its closure. -/
  locallyConnected : ∀ C ∈ 𝒞, ∀ x ∈ closure C, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ C)

namespace IsCellDecomposition

variable {X : Type u} [TopologicalSpace X] {𝒞 : Finset (Set X)}

/-- A homeomorphism carries a cell decomposition to one. -/
theorem image {Y : Type*} [TopologicalSpace Y] (h : IsCellDecomposition 𝒞) (e : X ≃ₜ Y)
    [DecidableEq (Set Y)] : IsCellDecomposition (𝒞.image fun C => e '' C) where
  nonempty := by
    simp only [Finset.forall_mem_image]
    exact fun C hC => (h.nonempty C hC).image e
  preconnected := by
    simp only [Finset.forall_mem_image]
    exact fun C hC => (h.preconnected C hC).image e e.continuous.continuousOn
  eq_of_mem := by
    simp only [Finset.forall_mem_image]
    intro C hC D hD y hyC hyD
    obtain ⟨x, hx, rfl⟩ := hyC
    rw [h.eq_of_mem C hC D hD x hx (e.injective.mem_set_image.1 hyD)]
  cover y := by
    obtain ⟨C, hC, hx⟩ := h.cover (e.symm y)
    exact ⟨e '' C, Finset.mem_image_of_mem _ hC, e.symm y, hx, e.apply_symm_apply y⟩
  frontier := by
    simp only [Finset.forall_mem_image, ← e.image_closure]
    intro C hC D hD hne
    rw [← image_inter e.injective, image_nonempty] at hne
    exact image_mono (h.frontier C hC D hD hne)
  antisymm := by
    simp only [Finset.forall_mem_image, ← e.image_closure, image_subset_image_iff e.injective]
    exact fun C hC D hD h1 h2 => congrArg _ (h.antisymm C hC D hD h1 h2)
  retract := by
    simp only [Finset.forall_mem_image, ← e.image_closure]
    intro C hC
    obtain ⟨r, hr, hrm, hrid⟩ := h.retract C hC
    refine ⟨e ∘ r ∘ e.symm, e.continuous.comp (hr.comp e.symm.continuous),
      fun y => mem_image_of_mem e (hrm _), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp [hrid hx]
  locallyConnected := by
    simp only [Finset.forall_mem_image, ← e.image_closure]
    rintro C hC _ ⟨x, hx, rfl⟩ U hU
    obtain ⟨V, hV, hVU, hVc⟩ :=
      h.locallyConnected C hC x hx (e ⁻¹' U) (e.continuous.continuousAt.preimage_mem_nhds hU)
    refine ⟨e '' V, e.map_nhds_eq x ▸ image_mem_map hV, image_subset_iff.2 hVU, ?_⟩
    rw [← image_inter e.injective]
    exact hVc.image e e.continuous.continuousOn

/-- A closed set is a union of cells if every cell that meets it lies in it. -/
theorem eq_biUnion (h : IsCellDecomposition 𝒞) {Z : Set X} [DecidablePred fun C : Set X => C ⊆ Z]
    (hZ : ∀ C ∈ 𝒞, (C ∩ Z).Nonempty → C ⊆ Z) : Z = ⋃ C ∈ 𝒞.filter fun C => C ⊆ Z, C := by
  refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun C hC => (Finset.mem_filter.1 hC).2)
  obtain ⟨C, hC, hxC⟩ := h.cover x
  exact mem_iUnion₂.2 ⟨C, Finset.mem_filter.2 ⟨hC, hZ C hC ⟨x, hxC, hx⟩⟩, hxC⟩

/-- **Closed unions of cells are neighbourhood retracts.** -/
theorem isNbhdRetract_biUnion {X : Type u} [MetricSpace X] [TietzeExtension.{u, u} X]
    {𝒞 : Finset (Set X)} (h : IsCellDecomposition 𝒞) (S : Finset (Set X)) (hS : S ⊆ 𝒞)
    (hcl : IsClosed (⋃ C ∈ S, C)) : IsNbhdRetract (⋃ C ∈ S, C) := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simpa using isNbhdRetract_empty
    obtain ⟨C, hC, hmax⟩ :=
      S.exists_max_image (fun C => (𝒞.filter fun D => D ⊆ closure C).card) hne
    have hbelow : ∀ D ∈ S, closure D ⊆ ⋃ C ∈ S, C := fun D hD =>
      hcl.closure_subset_iff.2 (subset_biUnion_of_mem (u := fun C : Set X => C) (Finset.mem_coe.2 hD))
    have hmem : ∀ D ∈ 𝒞, ∀ x ∈ D, x ∈ (⋃ C ∈ S, C) → D ∈ S := fun D hD x hx hxS => by
      obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.1 hxS
      rw [h.eq_of_mem D hD E (hS hE) x hx hxE]
      exact hE
    have hfree : ∀ D ∈ S, D ≠ C → ∀ x ∈ closure D, x ∉ C := fun D hD hne x hx hxC => by
      have hCD : C ⊆ closure D := h.frontier D (hS hD) C (hS hC) ⟨x, hxC, hx⟩
      have hsub : 𝒞.filter (fun E => E ⊆ closure C) ⊆ 𝒞.filter (fun E => E ⊆ closure D) :=
        fun E hE => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hE).1,
          (Finset.mem_filter.1 hE).2.trans (closure_minimal hCD isClosed_closure)⟩
      have hDC : D ⊆ closure C := by
        have heq := Finset.eq_of_subset_of_card_le hsub (hmax D hD)
        have : D ∈ 𝒞.filter fun E => E ⊆ closure C :=
          heq ▸ Finset.mem_filter.2 ⟨hS hD, subset_closure⟩
        exact (Finset.mem_filter.1 this).2
      exact hne (h.antisymm C (hS hC) D (hS hD) hDC hCD).symm
    set T := S.erase C with hT
    have hTeq : closure (⋃ D ∈ T, D) ⊆ ⋃ D ∈ T, D := by
      rw [Finset.closure_biUnion]
      refine iUnion₂_subset fun D hD x hx => ?_
      obtain ⟨hne, hDS⟩ := Finset.mem_erase.1 hD
      obtain ⟨E, hE, hxE⟩ := mem_iUnion₂.1 (hbelow D hDS hx)
      exact mem_iUnion₂.2
        ⟨E, Finset.mem_erase.2 ⟨fun he => hfree D hDS hne x hx (he ▸ hxE), hE⟩, hxE⟩
    have hTc : IsClosed (⋃ D ∈ T, D) := isClosed_of_closure_subset hTeq
    set T' := T.filter fun D => D ⊆ closure C with hT'
    have hinter : (⋃ D ∈ T, D) ∩ closure C = ⋃ D ∈ T', D := by
      ext x
      constructor
      · rintro ⟨hx, hxC⟩
        obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx
        exact mem_iUnion₂.2 ⟨D, Finset.mem_filter.2 ⟨hD,
          h.frontier C (hS hC) D (hS (Finset.mem_of_mem_erase hD)) ⟨x, hxD, hxC⟩⟩, hxD⟩
      · intro hx
        obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx
        exact ⟨mem_iUnion₂.2 ⟨D, (Finset.mem_filter.1 hD).1, hxD⟩,
          (Finset.mem_filter.1 hD).2 hxD⟩
    have hT'S : T' ⊂ S :=
      lt_of_le_of_lt (Finset.filter_subset _ _) (Finset.erase_ssubset hC)
    have h12 : IsNbhdRetract (⋃ D ∈ T', D) :=
      ih T' hT'S (hT'S.subset.trans hS) (hinter ▸ hTc.inter isClosed_closure)
    have h1 : IsNbhdRetract (⋃ D ∈ T, D) :=
      ih T (Finset.erase_ssubset hC) ((Finset.erase_subset _ _).trans hS) hTc
    obtain ⟨r, hr, hrm, hrid⟩ := h.retract C (hS hC)
    have hunion : (⋃ D ∈ S, D) = (⋃ D ∈ T, D) ∪ closure C := by
      refine subset_antisymm (fun x hx => ?_) (union_subset (fun x hx => ?_) (hbelow C hC))
      · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx
        by_cases hDC : D = C
        · exact Or.inr (subset_closure (hDC ▸ hxD))
        · exact Or.inl (mem_iUnion₂.2 ⟨D, Finset.mem_erase.2 ⟨hDC, hD⟩, hxD⟩)
      · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.1 hx
        exact mem_iUnion₂.2 ⟨D, Finset.mem_of_mem_erase hD, hxD⟩
    rw [hunion]
    exact h1.union hTc isClosed_closure (isNbhdRetract_of_retraction r hr hrm hrid) (hinter ▸ h12)

end IsCellDecomposition

/-- The functions of `ξ` below the band with index `j`. -/
noncomputable def stackLower {X : Type*} {k : ℕ} (ξ : Fin k → X → ℝ) (j : Fin (k + 1)) :
    Finset (X → ℝ) := by
  classical
  exact (Finset.univ.filter fun i : Fin k => (i : ℕ) < j).image ξ

/-- The functions of `ξ` above the band with index `j`. -/
noncomputable def stackUpper {X : Type*} {k : ℕ} (ξ : Fin k → X → ℝ) (j : Fin (k + 1)) :
    Finset (X → ℝ) := by
  classical
  exact (Finset.univ.filter fun i : Fin k => (j : ℕ) ≤ i).image ξ

theorem mem_stackLower {X : Type*} {k : ℕ} {ξ : Fin k → X → ℝ} {j : Fin (k + 1)} {f : X → ℝ} :
    f ∈ stackLower ξ j ↔ ∃ i : Fin k, (i : ℕ) < j ∧ ξ i = f := by
  classical
  simp [stackLower]

theorem mem_stackUpper {X : Type*} {k : ℕ} {ξ : Fin k → X → ℝ} {j : Fin (k + 1)} {f : X → ℝ} :
    f ∈ stackUpper ξ j ↔ ∃ i : Fin k, (j : ℕ) ≤ i ∧ ξ i = f := by
  classical
  simp [stackUpper]

/-- The bands and graphs over one cell cut by the root functions `ξ`. -/
noncomputable def stackCells {X : Type*} {k : ℕ} (C : Set X) (ξ : Fin k → X → ℝ) :
    Finset (Set (ℝ × X)) := by
  classical
  exact (Finset.univ.image fun i => graphCell (ξ i) C) ∪
    Finset.univ.image fun j : Fin (k + 1) => band (stackLower ξ j) (stackUpper ξ j) C

theorem mem_stackCells {X : Type*} {k : ℕ} {C : Set X} {ξ : Fin k → X → ℝ}
    {A : Set (ℝ × X)} (hA : A ∈ stackCells C ξ) :
    (∃ i, A = graphCell (ξ i) C) ∨ ∃ j : Fin (k + 1),
      A = band (stackLower ξ j) (stackUpper ξ j) C := by
  classical
  simp only [stackCells, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hA
  rcases hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

section Stack

variable {X : Type*} {k : ℕ} {C : Set X} {ξ : Fin k → X → ℝ}

theorem mem_stackBand {j : Fin (k + 1)} {p : ℝ × X} :
    p ∈ band (stackLower ξ j) (stackUpper ξ j) C ↔
      p.2 ∈ C ∧ (∀ i : Fin k, (i : ℕ) < j → ξ i p.2 < p.1) ∧
        ∀ i : Fin k, (j : ℕ) ≤ i → p.1 < ξ i p.2 := by
  simp [mem_band, mem_stackLower, mem_stackUpper]

theorem snd_mem_of_mem_stackCells {A : Set (ℝ × X)} (hA : A ∈ stackCells C ξ) {p : ℝ × X}
    (hp : p ∈ A) : p.2 ∈ C := by
  rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> exact hp.1

/-- In one cell of a stack each root function keeps its place relative to the point. -/
theorem cmp_of_mem_stackCells (hmono : ∀ s ∈ C, StrictMono fun i => ξ i s) {A : Set (ℝ × X)}
    (hA : A ∈ stackCells C ξ) {p q : ℝ × X} (hp : p ∈ A) (hq : q ∈ A) (i : Fin k) :
    (ξ i p.2 < p.1 → ξ i q.2 < q.1) ∧ (p.1 < ξ i p.2 → q.1 < ξ i q.2) ∧
      (p.1 = ξ i p.2 → q.1 = ξ i q.2) := by
  rcases mem_stackCells hA with ⟨l, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨hp2, hp1⟩ := hp
    obtain ⟨hq2, hq1⟩ := hq
    rw [hp1, hq1]
    rcases lt_trichotomy i l with h | h | h
    · exact ⟨fun _ => hmono _ hq2 h, fun hh => absurd hh (not_lt.2 (hmono _ hp2 h).le),
        fun hh => absurd hh (hmono _ hp2 h).ne'⟩
    · subst h
      exact ⟨fun hh => absurd hh (lt_irrefl _), fun hh => absurd hh (lt_irrefl _), fun _ => rfl⟩
    · exact ⟨fun hh => absurd hh (not_lt.2 (hmono _ hp2 h).le), fun _ => hmono _ hq2 h,
        fun hh => absurd hh (hmono _ hp2 h).ne⟩
  · obtain ⟨-, hpl, hpu⟩ := mem_stackBand.1 hp
    obtain ⟨-, hql, hqu⟩ := mem_stackBand.1 hq
    rcases lt_or_ge (i : ℕ) j with h | h
    · exact ⟨fun _ => hql i h, fun hh => absurd hh (not_lt.2 (hpl i h).le),
        fun hh => absurd hh (hpl i h).ne'⟩
    · exact ⟨fun hh => absurd hh (not_lt.2 (hpu i h).le), fun _ => hqu i h,
        fun hh => absurd hh (hpu i h).ne⟩

/-- A point over the base lies in exactly one cell of the stack. -/
theorem existsUnique_stackCells (hmono : ∀ s ∈ C, StrictMono fun i => ξ i s) {p : ℝ × X}
    (hp : p.2 ∈ C) : ∃! A, A ∈ stackCells C ξ ∧ p ∈ A := by
  classical
  have huniq : ∀ A ∈ stackCells C ξ, ∀ B ∈ stackCells C ξ, p ∈ A → p ∈ B → A = B := by
    intro A hA B hB hpA hpB
    rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;>
      rcases mem_stackCells hB with ⟨i', rfl⟩ | ⟨j', rfl⟩
    · rw [(hmono _ hp).injective (hpA.2.symm.trans hpB.2)]
    · obtain ⟨-, h1, h2⟩ := mem_stackBand.1 hpB
      rcases lt_or_ge (i : ℕ) j' with h | h
      · exact absurd hpA.2 (h1 i h).ne'
      · exact absurd hpA.2 (h2 i h).ne
    · obtain ⟨-, h1, h2⟩ := mem_stackBand.1 hpA
      rcases lt_or_ge (i' : ℕ) j with h | h
      · exact absurd hpB.2 (h1 i' h).ne'
      · exact absurd hpB.2 (h2 i' h).ne
    · obtain ⟨-, h1, h2⟩ := mem_stackBand.1 hpA
      obtain ⟨-, h1', h2'⟩ := mem_stackBand.1 hpB
      rcases lt_trichotomy (j : ℕ) j' with h | h | h
      · have hk : (j : ℕ) < k := lt_of_lt_of_le h (Nat.le_of_lt_succ j'.2)
        exact absurd (h1' ⟨j, hk⟩ h) (not_lt.2 (h2 ⟨j, hk⟩ le_rfl).le)
      · rw [Fin.ext h]
      · have hk : (j' : ℕ) < k := lt_of_lt_of_le h (Nat.le_of_lt_succ j.2)
        exact absurd (h1 ⟨j', hk⟩ h) (not_lt.2 (h2' ⟨j', hk⟩ le_rfl).le)
  by_cases hroot : ∃ i, p.1 = ξ i p.2
  · obtain ⟨i, hi⟩ := hroot
    have hmem : graphCell (ξ i) C ∈ stackCells C ξ := by
      rw [stackCells, Finset.mem_union]
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact ⟨_, ⟨hmem, hp, hi⟩, fun B hB => huniq B hB.1 _ hmem hB.2 ⟨hp, hi⟩⟩
  · set S := Finset.univ.filter fun i : Fin k => ξ i p.2 < p.1 with hS
    have hScard : S.card < k + 1 := Nat.lt_succ_of_le (S.card_le_univ.trans (Fintype.card_fin k).le)
    have hdown : ∀ i, i ∈ S ↔ (i : ℕ) < S.card := by
      have hlow : ∀ i ∈ S, ∀ l, l ≤ i → l ∈ S := fun i hi l hl => Finset.mem_filter.2
        ⟨Finset.mem_univ _, lt_of_le_of_lt ((hmono _ hp).monotone hl) (Finset.mem_filter.1 hi).2⟩
      intro i
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · have h := Finset.card_le_card (fun l hl => hlow i hi l (Finset.mem_Iic.1 hl) :
          Finset.Iic i ⊆ S)
        rw [Fin.card_Iic] at h
        omega
      · by_contra hni
        have h := Finset.card_le_card (fun l hl => Finset.mem_Iio.2 (lt_of_not_ge fun hle =>
          hni (hlow l hl i hle)) : S ⊆ Finset.Iio i)
        rw [Fin.card_Iio] at h
        omega
    set j : Fin (k + 1) := ⟨S.card, hScard⟩ with hj
    have hmem : band (stackLower ξ j) (stackUpper ξ j) C ∈ stackCells C ξ := by
      rw [stackCells, Finset.mem_union]
      exact Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)
    have hpm : p ∈ band (stackLower ξ j) (stackUpper ξ j) C := by
      refine mem_stackBand.2 ⟨hp, fun i hi => (Finset.mem_filter.1 ((hdown i).2 hi)).2,
        fun i hi => ?_⟩
      refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun he => hroot ⟨i, he⟩
      exact absurd ((hdown i).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩)) (not_lt.2 hi)
    exact ⟨_, ⟨hmem, hpm⟩, fun B hB => huniq B hB.1 _ hmem hB.2 hpm⟩

end Stack

section Cylinder

variable {X : Type*} [TopologicalSpace X] {k : ℕ} {C : Set X} {ξ : Fin k → X → ℝ}

/-- The hypotheses under which the band lemmas apply to the cells of a stack. -/
theorem stackBand_hyps (hc : ∀ i, ContinuousOn (ξ i) (closure C))
    (hmono : ∀ s ∈ C, StrictMono fun i => ξ i s) (j : Fin (k + 1)) :
    (∀ l ∈ stackLower ξ j,
        ContinuousOn l (closure C)) ∧
      (∀ l ∈ stackUpper ξ j,
        ContinuousOn l (closure C)) ∧
      ∀ s ∈ C, ∀ l ∈ stackLower ξ j,
        ∀ h ∈ stackUpper ξ j, l s < h s := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun s hs l hl h hh => ?_⟩
  · obtain ⟨i, -, rfl⟩ := mem_stackLower.1 hl
    exact hc i
  · obtain ⟨i, -, rfl⟩ := mem_stackUpper.1 hl
    exact hc i
  · obtain ⟨i, hi, rfl⟩ := mem_stackLower.1 hl
    obtain ⟨i', hi', rfl⟩ := mem_stackUpper.1 hh
    exact hmono s hs (Fin.lt_def.2 (lt_of_lt_of_le hi hi'))

/-- If the roots over `D ⊆ closure C` continue those over `C`, a cell of the stack over `D` that
meets the closure of a cell of the stack over `C` lies in that closure. -/
theorem subset_closure_of_mem_stackCells {kD : ℕ} {D : Set X} {η : Fin kD → X → ℝ}
    (hc : ∀ i, ContinuousOn (ξ i) (closure C)) (hmono : ∀ s ∈ C, StrictMono fun i => ξ i s)
    (hmonoD : ∀ s ∈ D, StrictMono fun i => η i s) (hD : D ⊆ closure C)
    (hlimit : ∀ i, ∃ j, EqOn (ξ i) (η j) D) {A : Set (ℝ × X)} (hA : A ∈ stackCells C ξ)
    {B : Set (ℝ × X)} (hB : B ∈ stackCells D η) (hne : (B ∩ closure A).Nonempty) :
    B ⊆ closure A := by
  classical
  obtain ⟨p, hpB, hpA⟩ := hne
  intro q hqB
  have hpD := snd_mem_of_mem_stackCells hB hpB
  have hqD := snd_mem_of_mem_stackCells hB hqB
  rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · rw [mem_closure_graphCell (hc i)] at hpA ⊢
    obtain ⟨l, hl⟩ := hlimit i
    refine ⟨hD hqD, ?_⟩
    rw [hl hqD]
    exact (cmp_of_mem_stackCells hmonoD hB hpB hqB l).2.2 (hpA.2.trans (hl hpD))
  · obtain ⟨h1, h2, h3⟩ := stackBand_hyps hc hmono j
    rw [mem_closure_band h1 h2 h3] at hpA ⊢
    refine ⟨hD hqD, fun f hf => ?_, fun f hf => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := mem_stackLower.1 hf
      obtain ⟨l, hl⟩ := hlimit i
      have h := hpA.2.1 _ hf
      rw [hl hpD] at h
      rw [hl hqD]
      rcases lt_or_eq_of_le h with h | h
      · exact ((cmp_of_mem_stackCells hmonoD hB hpB hqB l).1 h).le
      · exact ((cmp_of_mem_stackCells hmonoD hB hpB hqB l).2.2 h.symm).ge
    · obtain ⟨i, hi, rfl⟩ := mem_stackUpper.1 hf
      obtain ⟨l, hl⟩ := hlimit i
      have h := hpA.2.2 _ hf
      rw [hl hpD] at h
      rw [hl hqD]
      rcases lt_or_eq_of_le h with h | h
      · exact ((cmp_of_mem_stackCells hmonoD hB hpB hqB l).2.1 h).le
      · exact ((cmp_of_mem_stackCells hmonoD hB hpB hqB l).2.2 h).le

/-- A cell of a stack is disjoint from the closure of another cell of the same stack, or is a
graph. -/
theorem eq_of_subset_closure_stackCells (hc : ∀ i, ContinuousOn (ξ i) (closure C))
    (hmono : ∀ s ∈ C, StrictMono fun i => ξ i s) {A B : Set (ℝ × X)} (hA : A ∈ stackCells C ξ)
    (hB : B ∈ stackCells C ξ) (hAne : A.Nonempty) (hBne : B.Nonempty) (hBA : B ⊆ closure A)
    (hAB : A ⊆ closure B) : A = B := by
  classical
  have key : ∀ A ∈ stackCells C ξ, ∀ i, A.Nonempty → A ⊆ closure (graphCell (ξ i) C) →
      A = graphCell (ξ i) C := by
    intro A hA i hne hsub
    obtain ⟨p, hp⟩ := hne
    have h2 := snd_mem_of_mem_stackCells hA hp
    have hmem : graphCell (ξ i) C ∈ stackCells C ξ := by
      rw [stackCells, Finset.mem_union]
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact (existsUnique_stackCells hmono h2).unique ⟨hA, hp⟩
      ⟨hmem, h2, ((mem_closure_graphCell (hc i)).1 (hsub hp)).2⟩
  rcases mem_stackCells hB with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact key A hA i hAne hAB
  rcases mem_stackCells hA with ⟨i', rfl⟩ | ⟨j', rfl⟩
  · exact (key _ hB i' hBne hBA).symm
  obtain ⟨p, hp⟩ := hBne
  obtain ⟨h2, hl, hu⟩ := mem_stackBand.1 hp
  obtain ⟨g1, g2, g3⟩ := stackBand_hyps hc hmono j'
  obtain ⟨-, hl', hu'⟩ := (mem_closure_band g1 g2 g3).1 (hBA hp)
  refine (existsUnique_stackCells hmono h2).unique ⟨hA, mem_stackBand.2 ⟨h2, fun i hi => ?_,
    fun i hi => ?_⟩⟩ ⟨hB, hp⟩
  · refine lt_of_le_of_ne (hl' _ (mem_stackLower.2 ⟨i, hi, rfl⟩)) ?_
    rcases lt_or_ge (i : ℕ) j with h | h
    · exact (hl i h).ne
    · exact (hu i h).ne'
  · refine lt_of_le_of_ne (hu' _ (mem_stackUpper.2 ⟨i, hi, rfl⟩)) ?_
    rcases lt_or_ge (i : ℕ) j with h | h
    · exact (hl i h).ne'
    · exact (hu i h).ne

/-- A continuous function on a connected set whose values are among those of finitely many
continuous functions with distinct values coincides with one of them. -/
theorem exists_eqOn_of_forall_exists {D : Set X} (hD : IsPreconnected D) (hne : D.Nonempty)
    {g : X → ℝ} (hg : ContinuousOn g D) {η : Fin k → X → ℝ} (hη : ∀ j, ContinuousOn (η j) D)
    (hinj : ∀ s ∈ D, Function.Injective fun j => η j s) (h : ∀ s ∈ D, ∃ j, g s = η j s) :
    ∃ j, EqOn g (η j) D := by
  classical
  obtain ⟨s₀, hs₀⟩ := hne
  choose idx hidx using h
  set F : X → ℕ := fun s => if hs : s ∈ D then (idx s hs : ℕ) else 0 with hF
  have hFc : ContinuousOn F D := fun s hs => by
    refine tendsto_const_nhds.congr' ?_
    have hev : ∀ᶠ t in 𝓝[D] s, ∀ i, i ≠ idx s hs → g t ≠ η i t := by
      rw [eventually_all]
      intro i
      by_cases hi : i = idx s hs
      · exact Eventually.of_forall fun t h => absurd hi h
      · have hne : g s - η i s ≠ 0 :=
          sub_ne_zero.2 fun he => hi (hinj s hs (he.symm.trans (hidx s hs)))
        filter_upwards [(((hg s hs).sub (hη i s hs))).eventually_ne hne] with t ht
        exact fun _ => sub_ne_zero.1 ht
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htD
    rw [hF]
    dsimp only
    rw [dif_pos hs, dif_pos htD]
    by_contra hne
    exact ht _ (fun he => hne (by rw [he])) (hidx t htD)
  refine ⟨idx s₀ hs₀, fun s hs => ?_⟩
  have hconst := hD.constant hFc hs hs₀
  rw [hF] at hconst
  simp only [dif_pos hs, dif_pos hs₀] at hconst
  rw [← Fin.ext hconst]
  exact hidx s hs

/-- **The cylinder step.**  Over a cell decomposition on whose cells the numbers of distinct
complex roots of monic polynomials and of their product are constant, the real roots cut the
cylinder into a cell decomposition on whose cells each of the polynomials vanishes everywhere or
nowhere. -/
theorem exists_cellDecomposition_cylinder {𝒞 : Finset (Set X)} (h𝒞 : IsCellDecomposition 𝒞)
    {ι : Type*} (s : Finset ι) (P : ι → X → ℝ[X]) (d : ι → ℕ) (hm : ∀ i x, (P i x).Monic)
    (hd : ∀ i x, (P i x).natDegree = d i) (hP : ∀ i m, Continuous fun x => (P i x).coeff m)
    (hcount : ∀ i ∈ s, ∀ C ∈ 𝒞, ∃ r, ∀ x ∈ C, rootCount (P i x) = r)
    (hcountQ : ∀ C ∈ 𝒞, ∃ r, ∀ x ∈ C, rootCount (∏ i ∈ s, P i x) = r) :
    ∃ 𝒟 : Finset (Set (ℝ × X)), IsCellDecomposition 𝒟 ∧
      ∀ i ∈ s, ∀ A ∈ 𝒟, IsZeroOrNeZeroOn (fun p => (P i p.2).eval p.1) A := by
  classical
  set Q : X → ℝ[X] := fun x => ∏ i ∈ s, P i x with hQ
  have hQm : ∀ x, (Q x).Monic := fun x => monic_prod_of_monic _ _ fun i _ => hm i x
  have hQd : ∀ x, (Q x).natDegree = ∑ i ∈ s, d i := fun x => by
    rw [hQ]
    dsimp only
    rw [natDegree_prod_of_monic _ _ fun i _ => hm i x]
    exact Finset.sum_congr rfl fun i _ => hd i x
  have hQc : ∀ m, Continuous fun x => (Q x).coeff m := by
    rw [hQ]
    clear_value Q
    clear hcount hcountQ hQ hQm hQd
    induction s using Finset.induction_on with
    | empty => exact fun m => by simp only [Finset.prod_empty]; exact continuous_const
    | insert a t ha ih =>
      intro m
      simp only [Finset.prod_insert ha, coeff_mul]
      exact continuous_finsetSum _ fun p _ => (hP a p.1).mul (ih p.2)
  have hroots : ∀ C ∈ 𝒞, ∃ (k : ℕ) (ξ : Fin k → X → ℝ), (∀ i, ContinuousOn (ξ i) (closure C)) ∧
      (∀ x ∈ C, StrictMono (fun i => ξ i x) ∧ ∀ u, (Q x).IsRoot u ↔ ∃ i, ξ i x = u) ∧
        ∀ i, ∀ x ∈ closure C, (Q x).IsRoot (ξ i x) := by
    intro C hC
    obtain ⟨r, hr⟩ := hcountQ C hC
    obtain ⟨k, ξ, hξc, hξ⟩ := exists_continuous_roots hQm hQd hQc (h𝒞.preconnected C hC) hr
    have hlim : ∀ i, ∀ x ∈ closure C, ∃ y, (Q x).IsRoot y ∧ Tendsto (ξ i) (𝓝[C] x) (𝓝 y) :=
      fun i x hx => exists_tendsto_of_isRoot hQm hQd hQc (hξc i)
        (fun t ht => ((hξ t ht).2 _).2 ⟨i, rfl⟩) hx (h𝒞.locallyConnected C hC x hx)
    have heq : ∀ i, ∀ x ∈ C, extendFrom C (ξ i) x = ξ i x := fun i x hx =>
      extendFrom_eq (subset_closure hx) (hξc i x hx).tendsto
    refine ⟨k, fun i => extendFrom C (ξ i),
      fun i => continuousOn_extendFrom subset_rfl fun x hx =>
        (hlim i x hx).imp fun y hy => hy.2,
      fun x hx => ⟨?_, fun u => ?_⟩, fun i x hx => ?_⟩
    · simp only [fun i => heq i x hx]
      exact (hξ x hx).1
    · simp only [fun i => heq i x hx]
      exact (hξ x hx).2 u
    · obtain ⟨y, hy, hty⟩ := hlim i x hx
      show (Q x).IsRoot (extendFrom C (ξ i) x); rwa [extendFrom_eq hx hty]
  choose k ξ hξc hξ hξroot using hroots
  set 𝒟 : Finset (Set (ℝ × X)) := 𝒞.attach.biUnion fun C => stackCells C.1 (ξ C.1 C.2) with h𝒟
  have hmem𝒟 : ∀ A ∈ 𝒟, ∃ C, ∃ hC : C ∈ 𝒞, A ∈ stackCells C (ξ C hC) := fun A hA => by
    obtain ⟨C, -, hA⟩ := Finset.mem_biUnion.1 hA
    exact ⟨C.1, C.2, hA⟩
  have hmono : ∀ C (hC : C ∈ 𝒞), ∀ x ∈ C, StrictMono fun i => ξ C hC i x :=
    fun C hC x hx => (hξ C hC x hx).1
  have hne : ∀ C (hC : C ∈ 𝒞), ∀ A ∈ stackCells C (ξ C hC), A.Nonempty := by
    intro C hC A hA
    obtain ⟨x, hx⟩ := h𝒞.nonempty C hC
    rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨(ξ C hC i x, x), hx, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := stackBand_hyps (hξc C hC) (hmono C hC) j
      obtain ⟨m, -, hmem⟩ := exists_section (fun l hl => (h1 l hl).mono subset_closure)
        (fun l hl => (h2 l hl).mono subset_closure) h3
      exact ⟨_, hmem x hx⟩
  have hlimit : ∀ C (hC : C ∈ 𝒞) D (hD : D ∈ 𝒞), D ⊆ closure C → ∀ i,
      ∃ j, EqOn (ξ C hC i) (ξ D hD j) D := fun C hC D hD hDC i =>
    exists_eqOn_of_forall_exists (h𝒞.preconnected D hD) (h𝒞.nonempty D hD)
      ((hξc C hC i).mono hDC) (fun j => (hξc D hD j).mono subset_closure)
      (fun x hx => (hmono D hD x hx).injective) fun x hx =>
        (((hξ D hD x hx).2 _).1 (hξroot C hC i x (hDC hx))).imp fun j hj => hj.symm
  have hbase : ∀ C (hC : C ∈ 𝒞) A, A ∈ stackCells C (ξ C hC) → ∀ p ∈ closure A,
      p.2 ∈ closure C := fun C hC A hA p hp =>
    map_mem_closure continuous_snd hp fun q hq => snd_mem_of_mem_stackCells hA hq
  refine ⟨𝒟, ⟨fun A hA => ?_, fun A hA => ?_, fun A hA B hB p hpA hpB => ?_, fun p => ?_,
    fun A hA B hB hAB => ?_, fun A hA B hB hBA hAB => ?_, fun A hA => ?_,
    fun A hA p hp W hW => ?_⟩, fun i hi A hA => ?_⟩
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    exact hne C hC A hA
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact isPreconnected_graphCell (h𝒞.preconnected C hC) ((hξc C hC i).mono subset_closure)
    · obtain ⟨h1, h2, h3⟩ := stackBand_hyps (hξc C hC) (hmono C hC) j
      exact isPreconnected_band (h𝒞.preconnected C hC)
        (fun l hl => (h1 l hl).mono subset_closure) (fun l hl => (h2 l hl).mono subset_closure) h3
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    obtain ⟨D, hD, hB⟩ := hmem𝒟 B hB
    obtain rfl := h𝒞.eq_of_mem C hC D hD p.2 (snd_mem_of_mem_stackCells hA hpA)
      (snd_mem_of_mem_stackCells hB hpB)
    exact (existsUnique_stackCells (hmono C hC) (snd_mem_of_mem_stackCells hA hpA)).unique
      ⟨hA, hpA⟩ ⟨hB, hpB⟩
  · obtain ⟨C, hC, hpC⟩ := h𝒞.cover p.2
    obtain ⟨A, ⟨hA, hpA⟩, -⟩ := existsUnique_stackCells (hmono C hC) hpC
    exact ⟨A, Finset.mem_biUnion.2 ⟨⟨C, hC⟩, Finset.mem_attach _ _, hA⟩, hpA⟩
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    obtain ⟨D, hD, hB⟩ := hmem𝒟 B hB
    obtain ⟨p, hpB, hpA⟩ := hAB
    have hDC : D ⊆ closure C := h𝒞.frontier C hC D hD
      ⟨p.2, snd_mem_of_mem_stackCells hB hpB, hbase C hC A hA p hpA⟩
    exact subset_closure_of_mem_stackCells (hξc C hC) (hmono C hC) (hmono D hD) hDC
      (hlimit C hC D hD hDC) hA hB ⟨p, hpB, hpA⟩
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    obtain ⟨D, hD, hB⟩ := hmem𝒟 B hB
    obtain ⟨p, hp⟩ := hne C hC A hA
    obtain ⟨q, hq⟩ := hne D hD B hB
    obtain rfl := h𝒞.antisymm C hC D hD
      (h𝒞.frontier C hC D hD ⟨q.2, snd_mem_of_mem_stackCells hB hq, hbase C hC A hA q (hBA hq)⟩)
      (h𝒞.frontier D hD C hC ⟨p.2, snd_mem_of_mem_stackCells hA hp, hbase D hD B hB p (hAB hp)⟩)
    exact eq_of_subset_closure_stackCells (hξc C hC) (hmono C hC) hA hB ⟨p, hp⟩ ⟨q, hq⟩ hBA hAB
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    obtain ⟨r, hr, hrm, hrid⟩ := h𝒞.retract C hC
    rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact exists_retraction_graphCell (hξc C hC i) hr hrm hrid
    · obtain ⟨h1, h2, h3⟩ := stackBand_hyps (hξc C hC) (hmono C hC) j
      exact exists_retraction_band h1 h2 h3 hr hrm hrid
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    rcases mem_stackCells hA with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact exists_isPreconnected_inter_graphCell (hξc C hC i) (h𝒞.locallyConnected C hC) hp hW
    · obtain ⟨h1, h2, h3⟩ := stackBand_hyps (hξc C hC) (hmono C hC) j
      obtain ⟨q1, q2, q3⟩ := (mem_closure_band h1 h2 h3).1 hp
      obtain ⟨S, hS, hS'⟩ := exists_isPreconnected_inter_band h1 h2 h3 q1 q2 q3 hW
      obtain ⟨B, hB, hBS, hBc⟩ := h𝒞.locallyConnected C hC p.2 q1 S hS
      obtain ⟨V, hV, hVW, hVc, -⟩ := hS' B hB hBS
      exact ⟨V, hV, hVW, hVc hBc⟩
  · obtain ⟨C, hC, hA⟩ := hmem𝒟 A hA
    obtain ⟨r, hr⟩ := hcount i hi C hC
    obtain ⟨kp, η, hηc, hη⟩ :=
      exists_continuous_roots (hm i) (hd i) (hP i) (h𝒞.preconnected C hC) hr
    have hsub : ∀ x ∈ C, ∀ u, (P i x).IsRoot u → ∃ l, ξ C hC l x = u := fun x hx u hu =>
      ((hξ C hC x hx).2 u).1 (hu.dvd (Finset.dvd_prod_of_mem _ hi))
    rcases mem_stackCells hA with ⟨l, rfl⟩ | ⟨j, rfl⟩
    · by_cases hl : ∃ t, EqOn (η t) (ξ C hC l) C
      · obtain ⟨t, ht⟩ := hl
        exact Or.inl fun p hp =>
          ((hη p.2 hp.1).2 _).2 ⟨t, (ht hp.1).trans hp.2.symm⟩
      · refine Or.inr fun p hp h0 => ?_
        obtain ⟨t, ht⟩ := ((hη p.2 hp.1).2 _).1 h0
        obtain ⟨l', hl'⟩ := exists_eqOn_of_forall_exists (h𝒞.preconnected C hC)
          (h𝒞.nonempty C hC) (hηc t) (fun j => (hξc C hC j).mono subset_closure)
          (fun x hx => (hmono C hC x hx).injective) fun x hx =>
            (hsub x hx _ (((hη x hx).2 _).2 ⟨t, rfl⟩)).imp fun j hj => hj.symm
        refine hl ⟨t, ?_⟩
        rwa [← (hmono C hC p.2 hp.1).injective ((hl' hp.1).symm.trans (ht.trans hp.2))]
    · refine Or.inr fun p hp h0 => ?_
      obtain ⟨h2, hlo, hhi⟩ := mem_stackBand.1 hp
      obtain ⟨l, hl⟩ := hsub p.2 h2 _ h0
      rcases lt_or_ge (l : ℕ) j with h | h
      · exact absurd hl (hlo l h).ne
      · exact absurd hl (hhi l h).ne'

end Cylinder

end RealAlgebraic
