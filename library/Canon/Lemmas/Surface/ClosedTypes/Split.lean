/-
Splitting a surface with marked boundary circles along a circle.
-/
import Canon.Lemmas.Surface.TypeUnion
import Canon.Lemmas.Surface.TypeHandle

/-!
# Splitting a surface along a circle

A compact surface of type `(g₀ + g₁, k₀ + k₁, 0)` with all its boundary circles marked is the
union of two pieces of types `(g₀, k₀ + 1, 0)` and `(g₁, k₁ + 1, 0)` which meet in one circle,
the first `k₀` marked circles lying in the first piece only and the others in the second only.

* `Surface.IsOfType.exists_split`: the statement.
* `Surface.exists_isOfType`: every type occurs.
-/

open Set Function Metric Topology

namespace Surface

/-- Every type of compact surface occurs, as a compact Hausdorff space. -/
theorem exists_isOfType (g n : ℕ) :
    ∃ E : Fin n → EuclideanSpace ℝ (Fin 2) → standard g, (∀ j, IsOpenEmbedding (E j)) ∧
      Pairwise (fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1)) ∧
      CompactSpace ↥(⋃ j, E j '' ball 0 1)ᶜ ∧
      IsOfType ↥(⋃ j, E j '' ball 0 1)ᶜ g n 0 := by
  have hcpt : CompactSpace ↥(standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  obtain ⟨x, hx⟩ := (StandardModel.isPathConnected_carrier g).nonempty
  obtain ⟨E, P, hE, hEd, hEP, -⟩ :=
    exists_discs_points (X := ↥(standard g)) (x := ⟨x, hx⟩) (StandardModel.exists_chart g _) n 0
  have hclosed : IsClosed (⋃ j, E j '' ball 0 1)ᶜ :=
    (isOpen_iUnion fun j => (hE j).isOpenMap _ isOpen_ball).isClosed_compl
  refine ⟨E, hE, hEd, isCompact_iff_compactSpace.1 (IsClosed.isCompact hclosed),
    E, ∅, hE, hEd, fun j => by simp, rfl, ⟨Homeomorph.setCongr (by simp)⟩⟩

/-- **Splitting along a circle.** -/
theorem IsOfType.exists_split {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {g₀ g₁ k₀ k₁ : ℕ} (hP : IsOfType P (g₀ + g₁) (k₀ + k₁) 0)
    {γ : Fin (k₀ + k₁) → Circle → P} (hγc : ∀ i, Continuous (γ i))
    (hγi : ∀ i, Injective (γ i)) (hγb : ∀ i z, ¬ IsPlanarAt (γ i z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ (A B : Set P) (c : Circle → P), IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧
      A ∩ B = range c ∧ Continuous c ∧ Injective c ∧
      IsOfType ↥B g₀ (k₀ + 1) 0 ∧ IsOfType ↥A g₁ (k₁ + 1) 0 ∧
      (∀ x : ↥B, (x : P) ∈ range c → ¬ IsPlanarAt x) ∧
      (∀ x : ↥A, (x : P) ∈ range c → ¬ IsPlanarAt x) ∧
      (∀ i z, γ (Fin.castAdd k₁ i) z ∉ A) ∧ (∀ i z, γ (Fin.natAdd k₀ i) z ∉ B) := by
  classical
  obtain ⟨L, R, c, μ, hL, hR, hLR, hc, hci, hint, -, -, hLt, hRt⟩ := exists_cut_standard g₀ g₁
  have hZ : ∀ x : standard (g₀ + g₁), IsPlanarAt x := StandardModel.exists_chart _
  have : CompactSpace (standard (g₀ + g₁)) :=
    isCompact_iff_compactSpace.1 (isCompact_standard _)
  have hLc : L \ range c = Rᶜ := by
    rw [← hint, sdiff_inter, sdiff_self, empty_union, sdiff_eq, inter_eq_right]
    exact fun x hx => ((hLR ▸ mem_univ x : x ∈ L ∪ R)).resolve_right hx
  have hRc : R \ range c = Lᶜ := by
    rw [← hint, sdiff_inter, sdiff_self, union_empty, sdiff_eq, inter_eq_right]
    exact fun x hx => ((hLR ▸ mem_univ x : x ∈ L ∪ R)).resolve_left hx
  -- a piece of each kind with a marked circle
  obtain ⟨D₀, hD₀, hD₀d, hS₀cpt, hS₀⟩ := exists_isOfType g₀ (k₀ + 1)
  obtain ⟨D₁, hD₁, hD₁d, hS₁cpt, hS₁⟩ := exists_isOfType g₁ (k₁ + 1)
  have hcirc : ∀ {g n : ℕ} {D : Fin n → EuclideanSpace ℝ (Fin 2) → standard g},
      (∀ j, IsOpenEmbedding (D j)) →
      Pairwise (fun i j : Fin n => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) →
      ∀ i : Fin n,
      ∃ δ : Circle → ↥(⋃ j, D j '' ball 0 1)ᶜ,
        Continuous δ ∧ Injective δ ∧ ∀ z, ¬ IsPlanarAt (δ z) := by
    intro g n D hD hDd i
    have hmem : ∀ z, D i (circlePlane z) ∈ (⋃ j, D j '' ball 0 1)ᶜ := by
      intro z hz
      obtain ⟨j, v, hv, hvz⟩ := mem_iUnion.1 hz
      by_cases hij : j = i
      · subst hij
        rw [(hD j).injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
        exact lt_irrefl _ hv
      · exact disjoint_left.1 (hDd hij) ⟨v, ball_subset_closedBall hv, hvz⟩
          ⟨circlePlane z, by rw [mem_closedBall_zero_iff, norm_circlePlane], rfl⟩
    refine ⟨fun z => ⟨_, hmem z⟩, ((hD i).continuous.comp continuous_circlePlane).subtype_mk _,
      fun z w h => injective_circlePlane ((hD i).injective (congrArg Subtype.val h)), fun z => ?_⟩
    refine (not_isPlanarAt_compl_iUnion_iff (StandardModel.exists_chart g)
      (fun j => (hD j).continuous) _).2 ?_
    exact mem_iUnion.2 ⟨i, circlePlane z, by rw [mem_sphere_zero_iff_norm, norm_circlePlane], rfl⟩
  obtain ⟨δ₀, hδ₀c, hδ₀i, hδ₀b⟩ := hcirc hD₀ hD₀d 0
  obtain ⟨δ₁, hδ₁c, hδ₁i, hδ₁b⟩ := hcirc hD₁ hD₁d 0
  obtain ⟨G₀, F₀, ε₀, hG₀, hG₀i, hG₀c, hF₀, hF₀d, hF₀s, hG₀r⟩ :=
    hLt.exists_embedding_of_isOpen_diff hZ hc hci (hint ▸ inter_subset_left)
      (hLc ▸ hR.isOpen_compl) hS₀ hδ₀c hδ₀i hδ₀b
  obtain ⟨G₁, F₁, ε₁, hG₁, hG₁i, hG₁c, hF₁, hF₁d, hF₁s, hG₁r⟩ :=
    hRt.exists_embedding_of_isOpen_diff hZ hc hci (hint ▸ inter_subset_right)
      (hRc ▸ hL.isOpen_compl) hS₁ hδ₁c hδ₁i hδ₁b
  -- the discs of the two sides, and the normal form
  set E : Fin (k₀ + k₁) → EuclideanSpace ℝ (Fin 2) → standard (g₀ + g₁) := Fin.append F₀ F₁
    with hE
  have hEl : ∀ i, E (Fin.castAdd k₁ i) = F₀ i := fun i => Fin.append_left F₀ F₁ i
  have hEr : ∀ i, E (Fin.natAdd k₀ i) = F₁ i := fun i => Fin.append_right F₀ F₁ i
  have hEemb : ∀ j, IsOpenEmbedding (E j) := fun j => by
    induction j using Fin.addCases with
    | left i => exact (hEl i).symm ▸ hF₀ i
    | right i => exact (hEr i).symm ▸ hF₁ i
  have hLR' : ∀ i j, Disjoint (F₀ i '' closedBall 0 1) (F₁ j '' closedBall 0 1) := fun i j =>
    disjoint_left.2 fun x h1 h2 => (hLc ▸ hF₀s i h1 : x ∈ Rᶜ) (hF₁s j h2).1
  have hEd : Pairwise fun i j => Disjoint (E i '' closedBall 0 1) (E j '' closedBall 0 1) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [hEl]
        exact hF₀d fun h => hij (h ▸ rfl)
      | right j =>
        simp only [hEl, hEr]
        exact hLR' i j
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [hEl, hEr]
        exact (hLR' j i).symm
      | right j =>
        simp only [hEr]
        exact hF₁d fun h => hij (h ▸ rfl)
  obtain ⟨H, ε, hH⟩ := (show IsOfType P (g₀ + g₁) (k₀ + k₁ + 0) 0 from
    hP).exists_homeomorph_compl_discs_of_circles (k := k₀ + k₁) (m := 0) hγc hγi hγb hγd
      ⟨Homeomorph.refl _⟩ (E := E) hEemb hEd
  have hballs : (⋃ j, E j '' ball 0 1) = (⋃ i, F₀ i '' ball 0 1) ∪ ⋃ i, F₁ i '' ball 0 1 := by
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      induction j using Fin.addCases with
      | left i => exact Or.inl ⟨i, hEl i ▸ hj⟩
      | right i => exact Or.inr ⟨i, hEr i ▸ hj⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨_, (hEl i).symm ▸ hi⟩
      · exact ⟨_, (hEr i).symm ▸ hi⟩
  have hF₀R : ∀ {x}, x ∈ ⋃ i, F₀ i '' ball 0 1 → x ∉ R := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hLc ▸ hF₀s i (image_mono ball_subset_closedBall hi) : x ∈ Rᶜ)
  have hF₁L : ∀ {x}, x ∈ ⋃ i, F₁ i '' ball 0 1 → x ∉ L := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact (hRc ▸ hF₁s i (image_mono ball_subset_closedBall hi) : x ∈ Lᶜ)
  have hccompl : ∀ z, c z ∈ (⋃ j, E j '' ball 0 1)ᶜ := by
    intro z hz
    have hz' : c z ∈ L ∩ R := hint ▸ mem_range_self z
    rw [hballs] at hz
    exact hz.elim (fun h => hF₀R h hz'.2) (fun h => hF₁L h hz'.1)
  set c' : Circle → P := fun z => H.symm ⟨c z, hccompl z⟩
  have hc'H : ∀ z, (H (c' z) : standard (g₀ + g₁)) = c z := fun z => by
    rw [H.apply_symm_apply]
  have hcH : ∀ p, p ∈ range c' ↔ (H p : standard (g₀ + g₁)) ∈ range c := by
    refine fun p => ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, (hc'H z).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, H.injective (Subtype.ext ((hc'H z).trans hz))⟩
  have hHv : Continuous fun p => (H p : standard (g₀ + g₁)) :=
    continuous_subtype_val.comp H.continuous
  -- a side and the embedded piece
  have piece : ∀ {T : Set (standard (g₀ + g₁))} {g k : ℕ} {S : Type} [TopologicalSpace S]
      [CompactSpace S] {G : S → standard (g₀ + g₁)} {δ : Circle → S} {e : ℤˣ},
      IsOfType S g k 0 → Continuous G → Injective G → (∀ z, ¬ IsPlanarAt (δ z)) →
      (∀ z, G (δ z) = c (z ^ (e : ℤ))) → range G = T ∩ (⋃ j, E j '' ball 0 1)ᶜ →
      IsOfType ↥{p | (H p : standard (g₀ + g₁)) ∈ T} g k 0 ∧
        ∀ x : ↥{p | (H p : standard (g₀ + g₁)) ∈ T}, (x : P) ∈ range c' → ¬ IsPlanarAt x := by
    intro T g k S _ _ G δ e hS hG hGi hδ hGc hGr
    have hm : ∀ s, G s ∈ (⋃ j, E j '' ball 0 1)ᶜ ∧ G s ∈ T := fun s =>
      ((hGr ▸ mem_range_self s : G s ∈ T ∩ _)).symm
    let f : S → ↥{p | (H p : standard (g₀ + g₁)) ∈ T} := fun s =>
      ⟨H.symm ⟨G s, (hm s).1⟩, by rw [mem_ofPred_eq, H.apply_symm_apply]; exact (hm s).2⟩
    have hf : Continuous f := (H.symm.continuous.comp (hG.subtype_mk _)).subtype_mk _
    have hfb : Bijective f := by
      constructor
      · intro s t hst
        exact hGi (congrArg Subtype.val (H.symm.injective (congrArg Subtype.val hst)))
      · rintro ⟨p, hp⟩
        obtain ⟨s, hs⟩ : (H p : standard (g₀ + g₁)) ∈ range G := hGr ▸ ⟨hp, (H p).2⟩
        exact ⟨s, Subtype.ext (H.injective (Subtype.ext (by rw [H.apply_symm_apply]; exact hs)))⟩
    let Φ := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
    refine ⟨hS.of_homeomorph Φ, ?_⟩
    rintro x ⟨z, hz⟩
    have hx : Φ (δ (z ^ (e : ℤ))) = x := Subtype.ext (H.injective (Subtype.ext (by
      have h1 : G (δ (z ^ (e : ℤ))) = c z := by
        rw [hGc, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      show (H (H.symm ⟨G (δ (z ^ (e : ℤ))), _⟩) : standard (g₀ + g₁)) = _
      rw [H.apply_symm_apply, ← hz, hc'H]
      exact h1)))
    rw [← hx, isPlanarAt_homeomorph_iff]
    exact hδ _
  have hG₀r' : range G₀ = L ∩ (⋃ j, E j '' ball 0 1)ᶜ := by
    rw [hG₀r, hballs]
    exact Set.ext fun x => ⟨fun h => ⟨h.1, fun h' => h'.elim h.2 fun h'' => hF₁L h'' h.1⟩,
      fun h => ⟨h.1, fun h' => h.2 (Or.inl h')⟩⟩
  have hG₁r' : range G₁ = R ∩ (⋃ j, E j '' ball 0 1)ᶜ := by
    rw [hG₁r, hballs]
    exact Set.ext fun x => ⟨fun h => ⟨h.1, fun h' => h'.elim (fun h'' => hF₀R h'' h.1) h.2⟩,
      fun h => ⟨h.1, fun h' => h.2 (Or.inr h')⟩⟩
  obtain ⟨hBt, hBb⟩ := piece hS₀ hG₀ hG₀i hδ₀b hG₀c hG₀r'
  obtain ⟨hAt, hAb⟩ := piece hS₁ hG₁ hG₁i hδ₁b hG₁c hG₁r'
  refine ⟨{p | (H p : standard (g₀ + g₁)) ∈ R}, {p | (H p : standard (g₀ + g₁)) ∈ L}, c',
    hR.preimage hHv, hL.preimage hHv, eq_univ_of_forall fun p => ?_, ?_,
    H.symm.continuous.comp (hc.subtype_mk _),
    fun z w h => hci (congrArg Subtype.val (H.symm.injective h)), hBt, hAt, hBb, hAb,
    fun i z h => ?_, fun i z h => ?_⟩
  · exact ((hLR ▸ mem_univ _ : (H p : standard (g₀ + g₁)) ∈ L ∪ R)).symm
  · ext p
    rw [hcH, ← hint]
    exact ⟨And.symm, And.symm⟩
  · have h1 : (H (γ (Fin.castAdd k₁ i) z) : standard (g₀ + g₁)) ∈ F₀ i '' closedBall 0 1 := by
      rw [hH, ← hEl i]
      exact ⟨_, by rw [mem_closedBall_zero_iff, norm_circlePlane], rfl⟩
    exact (hLc ▸ hF₀s i h1 : _ ∈ Rᶜ) h
  · have h1 : (H (γ (Fin.natAdd k₀ i) z) : standard (g₀ + g₁)) ∈ F₁ i '' closedBall 0 1 := by
      rw [hH, ← hEr i]
      exact ⟨_, by rw [mem_closedBall_zero_iff, norm_circlePlane], rfl⟩
    exact (hRc ▸ hF₁s i h1 : _ ∈ Lᶜ) h

end Surface
