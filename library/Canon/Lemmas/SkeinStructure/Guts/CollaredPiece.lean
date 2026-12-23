/-
Closed pieces of a space with collared frontier.
-/
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Closed pieces with collared frontier

A closed set `Y` whose frontier is the middle of a product neighbourhood, `Y` on its lower side,
is a deformation retract of the open set that it makes with the neighbourhood, and so is the
closure of its complement.  By the sequence of Mayer and Vietoris the Euler characteristics add,
`Y` has homology of finite type when the space and the frontier have.

## Main definitions

* `SkeinStructure.Guts.IsCollaredPiece`: a closed set with collared frontier.

## Main results

* `SkeinStructure.Guts.IsCollaredPiece.flip`: the closure of the complement is collared too.
* `SkeinStructure.Guts.IsCollaredPiece.isHomologyFinite`,
  `SkeinStructure.Guts.IsCollaredPiece.eulerCharacteristic_add`.
-/

open Set Topology AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X K : Type} [TopologicalSpace X] [TopologicalSpace K] {Y : Set X} {c : K × ℝ → X}

/-- The closed set `Y` has the middle of the product neighbourhood `c` for frontier and lies on
its lower side. -/
structure IsCollaredPiece (Y : Set X) (c : K × ℝ → X) : Prop where
  isClosed : IsClosed Y
  isOpenEmbedding : IsOpenEmbedding c
  frontier_eq : frontier Y = range fun k => c (k, 0)
  mem_iff : ∀ k t, c (k, t) ∈ Y ↔ t ≤ 0

/-- A product with the line has the homotopy type of its first factor. -/
def prodRealHomotopyEquiv (K : Type) [TopologicalSpace K] :
    ContinuousMap.HomotopyEquiv (K × ℝ) K where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun k => (k, 0), by fun_prop⟩
  left_inv := ⟨{
    toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun p => by simp
    map_one_left := fun p => by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _

namespace IsCollaredPiece

variable (h : IsCollaredPiece Y c)
include h

/-- The middle lies in the piece. -/
theorem middle_mem (k : K) : c (k, 0) ∈ Y :=
  (h.mem_iff k 0).2 le_rfl

/-- The closure of the complement is a collared piece for the turned neighbourhood. -/
theorem flip : IsCollaredPiece (closure Yᶜ) fun p => c (p.1, -p.2) := by
  have hmem : ∀ k t, c (k, t) ∈ closure Yᶜ ↔ 0 ≤ t := by
    intro k t
    refine ⟨fun hk => by_contra fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨x, ⟨⟨k', t'⟩, ht', rfl⟩, hx⟩ := mem_closure_iff.1 hk (c '' (univ ×ˢ Iio 0))
        (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
        (mem_image_of_mem c ⟨trivial, not_le.1 ht⟩)
      exact hx ((h.mem_iff k' t').2 ht'.2.le)
    · rcases ht.eq_or_lt with rfl | ht
      · have : c (k, 0) ∈ frontier Y := h.frontier_eq ▸ ⟨k, rfl⟩
        rw [frontier_eq_closure_inter_closure] at this
        exact this.2
      · exact subset_closure fun hy => ht.not_ge ((h.mem_iff k t).1 hy)
  refine ⟨isClosed_closure,
    h.isOpenEmbedding.comp ((Homeomorph.refl K).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding,
    ?_, fun k t => (hmem k (-t)).trans neg_nonneg⟩
  simp only [neg_zero, ← h.frontier_eq]
  refine Subset.antisymm (frontier_closure_subset.trans (frontier_compl Y).subset) ?_
  rw [h.frontier_eq]
  rintro _ ⟨k, rfl⟩
  refine ⟨subset_closure ((hmem k 0).2 le_rfl), fun hint => ?_⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    ((show Continuous fun t : ℝ => c (k, t) from
      h.isOpenEmbedding.continuous.comp (by fun_prop)).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds hint) (x := 0))
  have : c (k, -(ε / 2)) ∈ closure Yᶜ := interior_subset (hb (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε))
  linarith [(hmem k _).1 this]

/-- The open set made of the piece and its neighbourhood. -/
theorem isOpen_union_range : IsOpen (Y ∪ range c) := by
  have : Y ∪ range c = interior Y ∪ range c := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset_union_left _ interior_subset)
    rcases hx with hx | hx
    · by_cases hi : x ∈ interior Y
      · exact Or.inl hi
      · have : x ∈ frontier Y := ⟨subset_closure hx, hi⟩
        rw [h.frontier_eq] at this
        obtain ⟨k, rfl⟩ := this
        exact Or.inr ⟨_, rfl⟩
    · exact Or.inr hx
  rw [this]
  exact isOpen_interior.union h.isOpenEmbedding.isOpen_range

/-- The retraction of the open set onto the piece, as a homotopy fixed on the piece. -/
theorem exists_retraction : ∃ H : C(I × ↥(Y ∪ range c), ↥(Y ∪ range c)),
    (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : X) ∈ Y) ∧
    (∀ s (x : ↥(Y ∪ range c)), (x : X) ∈ Y → H (s, x) = x) ∧
    ∀ s k t, ∀ hx : c (k, t) ∈ Y ∪ range c,
      (H (s, ⟨c (k, t), hx⟩) : X) = c (k, t - (s : ℝ) * max t 0) := by
  classical
  rcases isEmpty_or_nonempty K with hK | hK
  · have hall : ∀ x : ↥(Y ∪ range c), (x : X) ∈ Y := fun x =>
      x.2.elim id fun ⟨p, _⟩ => isEmptyElim p.1
    exact ⟨⟨Prod.snd, continuous_snd⟩, fun x => rfl, fun x => hall x, fun s x _ => rfl,
      fun s k => isEmptyElim k⟩
  let g : X → K × ℝ := Function.invFun c
  have hg : ∀ p, g (c p) = p := Function.leftInverse_invFun h.isOpenEmbedding.injective
  let f : I × ↥(Y ∪ range c) → X := fun q =>
    if (q.2 : X) ∈ range c then c ((g q.2).1, (g q.2).2 - (q.1 : ℝ) * max (g q.2).2 0) else q.2
  have hfc : ∀ s k t, ∀ hx : c (k, t) ∈ Y ∪ range c,
      f (s, ⟨c (k, t), hx⟩) = c (k, t - (s : ℝ) * max t 0) := fun s k t hx => by
    simp only [f, if_pos (show c (k, t) ∈ range c from mem_range_self _), hg]
  have hfY : ∀ s (x : ↥(Y ∪ range c)), (x : X) ∈ Y → f (s, x) = x := by
    rintro s ⟨x, hx⟩ hY
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      rw [hfc, max_eq_right ((h.mem_iff k t).1 hY), mul_zero, sub_zero]
    · simp only [f, if_neg hr]
  have hmem : ∀ q, f q ∈ Y ∪ range c := by
    rintro ⟨s, x, hx⟩
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      rw [hfc]
      exact Or.inr (mem_range_self _)
    · simp only [f, if_neg hr]
      exact hx
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    by_cases hr : (x : X) ∈ range c
    · let e := h.isOpenEmbedding.isEmbedding.toHomeomorph
      have hU : IsOpen {q : I × ↥(Y ∪ range c) | (q.2 : X) ∈ range c} :=
        h.isOpenEmbedding.isOpen_range.preimage (by fun_prop)
      refine (ContinuousOn.continuousAt ?_ (hU.mem_nhds hr))
      rw [continuousOn_iff_continuous_domRestrict]
      have : Continuous fun q : {q : I × ↥(Y ∪ range c) // (q.2 : X) ∈ range c} =>
          c ((e.symm ⟨_, q.2⟩).1,
            (e.symm ⟨_, q.2⟩).2 - (q.1.1 : ℝ) * max (e.symm ⟨_, q.2⟩).2 0) := by
        have hc := h.isOpenEmbedding.continuous
        have he : Continuous fun q : {q : I × ↥(Y ∪ range c) // (q.2 : X) ∈ range c} =>
            e.symm ⟨_, q.2⟩ := e.symm.continuous.comp (by fun_prop)
        fun_prop
      refine this.congr fun q => ?_
      obtain ⟨⟨s', x', hx'⟩, p, hp⟩ := q
      obtain ⟨k, t⟩ := p
      dsimp only at hp
      subst hp
      have hep : e.symm ⟨c (k, t), mem_range_self _⟩ = (k, t) :=
        e.symm_apply_eq.2 (Subtype.ext rfl)
      rw [hep]
      exact (hfc s' k t hx').symm
    · have hxY : (x : X) ∈ Y := x.2.resolve_right hr
      have hxi : (x : X) ∈ interior Y := by
        by_contra hi
        have : (x : X) ∈ frontier Y := ⟨subset_closure hxY, hi⟩
        rw [h.frontier_eq] at this
        obtain ⟨k, hk⟩ := this
        exact hr ⟨_, hk⟩
      refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(isOpen_interior.preimage
        (continuous_subtype_val.comp continuous_snd)).mem_nhds hxi] with q hq
      exact (hfY q.1 q.2 (interior_subset hq)).symm
  refine ⟨⟨fun q => ⟨f q, hmem q⟩, hcont.subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => ?_,
    fun s x hx => Subtype.ext (hfY s x hx), hfc⟩
  · obtain ⟨x, hx⟩ := x
    show f (0, ⟨x, hx⟩) = x
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      simp [hfc]
    · simp only [f, if_neg hr]
  · obtain ⟨x, hx⟩ := x
    show f (1, ⟨x, hx⟩) ∈ Y
    by_cases hr : x ∈ range c
    · obtain ⟨⟨k, t⟩, rfl⟩ := hr
      rw [hfc, h.mem_iff]
      rcases le_total t 0 with ht | ht
      · simpa [max_eq_right ht] using ht
      · simp [max_eq_left ht]
    · simp only [f, if_neg hr]
      exact hx.resolve_right hr

/-- The piece has the homotopy type of the open set made of it and its neighbourhood. -/
theorem nonempty_homotopyEquiv :
    Nonempty (ContinuousMap.HomotopyEquiv ↥Y ↥(Y ∪ range c)) := by
  obtain ⟨H, h0, h1, hY, -⟩ := h.exists_retraction
  let r : C(↥(Y ∪ range c), ↥Y) := ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
  let i : C(↥Y, ↥(Y ∪ range c)) := ⟨fun x => ⟨x, Or.inl x.2⟩, by fun_prop⟩
  refine ⟨{ toFun := i, invFun := r, left_inv := ?_, right_inv := ?_ }⟩
  · have : r.comp i = ContinuousMap.id _ :=
      ContinuousMap.ext fun x =>
      Subtype.ext ((congrArg Subtype.val (hY 1 (i x) x.2) :) : ((r.comp i) x : X) = x)
    rw [this]
  · refine ContinuousMap.Homotopic.symm ⟨⟨H, fun x => ?_, fun x => ?_⟩⟩
    · exact h0 x
    · rfl

omit h in
/-- The neighbourhood is the product. -/
theorem isHomologyFinite_range {N : ℕ} (hc : IsOpenEmbedding c) (hK : IsHomologyFinite K N) :
    IsHomologyFinite ↥(range c) N ∧
      eulerCharacteristic ↥(range c) = eulerCharacteristic K :=
  ⟨(hK.of_homotopyEquiv (prodRealHomotopyEquiv K)).of_homeomorph hc.isEmbedding.toHomeomorph,
    (eulerCharacteristic_eq_of_homeomorph hc.isEmbedding.toHomeomorph.symm).trans
      (eulerCharacteristic_eq_of_homotopyEquiv (prodRealHomotopyEquiv K))⟩

omit h [TopologicalSpace X] in
/-- The neighbourhood does not change when it is turned. -/
theorem range_flip : range (fun p : K × ℝ => c (p.1, -p.2)) = range c :=
  ((Homeomorph.refl K).prodCongr (Homeomorph.neg ℝ)).surjective.range_comp c

/-- The two open sets of the cover meet in the neighbourhood. -/
theorem inter_union_range : (Y ∪ range c) ∩ (closure Yᶜ ∪ range c) = range c := by
  refine Subset.antisymm ?_ fun x hx => ⟨Or.inr hx, Or.inr hx⟩
  rintro x ⟨hx | hx, hx' | hx'⟩
  · have : x ∈ frontier Y := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hx, hx'⟩
    rw [h.frontier_eq] at this
    obtain ⟨k, rfl⟩ := this
    exact mem_range_self _
  all_goals assumption

omit h [TopologicalSpace K] in
/-- The two open sets of the cover make up the space. -/
theorem union_union_range (Y : Set X) (c : K × ℝ → X) :
    (Y ∪ range c) ∪ (closure Yᶜ ∪ range c) = univ :=
  eq_univ_of_forall fun x => (em (x ∈ Y)).elim (fun hx => Or.inl (Or.inl hx))
    fun hx => Or.inr (Or.inl (subset_closure hx))

/-- The piece has homology of finite type when the space and the frontier have. -/
theorem isHomologyFinite {N : ℕ} (hX : IsHomologyFinite X N) (hK : IsHomologyFinite K N) :
    IsHomologyFinite ↥Y N := by
  have ho : IsOpen (closure Yᶜ ∪ range c) := range_flip (c := c) ▸ h.flip.isOpen_union_range
  refine IsHomologyFinite.of_homotopyEquiv ?_ h.nonempty_homotopyEquiv.some
  refine IsHomologyFinite.left_of_cover (V := closure Yᶜ ∪ range c) ?_ hX ?_
  · rw [h.isOpen_union_range.interior_eq, ho.interior_eq, union_union_range]
  · rw [h.inter_union_range]
    exact (isHomologyFinite_range h.isOpenEmbedding hK).1

/-- The Euler characteristics of the piece and of the closure of its complement add up. -/
theorem eulerCharacteristic_add {N : ℕ} (hX : IsHomologyFinite X N)
    (hK : IsHomologyFinite K N) :
    eulerCharacteristic X =
      eulerCharacteristic ↥Y + eulerCharacteristic ↥(closure Yᶜ) - eulerCharacteristic K := by
  have e : ContinuousMap.HomotopyEquiv ↥(closure Yᶜ) ↥(closure Yᶜ ∪ range c) := by
    have := h.flip.nonempty_homotopyEquiv
    rw [range_flip] at this
    exact this.some
  have ho : IsOpen (closure Yᶜ ∪ range c) := range_flip (c := c) ▸ h.flip.isOpen_union_range
  have fU := (h.isHomologyFinite hX hK).of_homotopyEquiv h.nonempty_homotopyEquiv.some.symm
  have fV := (h.flip.isHomologyFinite hX hK).of_homotopyEquiv e.symm
  have hR := isHomologyFinite_range h.isOpenEmbedding hK
  obtain ⟨-, hχ⟩ := fU.union_of_isOpen h.isOpen_union_range ho fV
    (by rw [h.inter_union_range]; exact hR.1)
  rw [union_union_range, h.inter_union_range, hR.2,
    eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)] at hχ
  rw [hχ, eulerCharacteristic_eq_of_homotopyEquiv h.nonempty_homotopyEquiv.some,
    eulerCharacteristic_eq_of_homotopyEquiv e]

end IsCollaredPiece

end SkeinStructure.Guts

end
