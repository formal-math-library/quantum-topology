/-
Two copies of a manifold with boundary glued along the boundary: the quotient model, and the
glued space as a manifold without boundary.
-/
import Canon.Lemmas.Manifold.DoubleModels
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.BoundaryGluing
import Canon.Lemmas.TopManifold.Closed

/-!
# Two copies of a manifold glued along the boundary

Let `j₁ j₂ : M → N` be closed embeddings whose images cover `N` and which identify a point of the
first copy with a point of the second copy exactly when both are one and the same point of a set
`B ⊆ M`.  Such a space `N` exists as soon as `B` is closed: the quotient of the disjoint union
`M ⊕ M` by the identification of the two copies of each point of `B`.  If `M` is Hausdorff then
so is `N`.  If `M` is a manifold with boundary and `B` is its boundary, every point of `N` has a
neighbourhood homeomorphic to an open subset of `ℝⁿ`, and if moreover `M` is compact then `N` is
a closed manifold.

The statements are about closed embeddings, with no notion of a double, so that tests of doubles
and their counter-proofs can share them.

## Main definitions

* `GluedCopies.setoid B`: the equivalence relation on `M ⊕ M` identifying the two copies of each
  point of `B`.

## Main results

* `GluedCopies.isGlued_quotient`: the quotient of `M ⊕ M` is glued from two closed copies of `M`
  along a closed set `B`.
* `GluedCopies.t2Space`: a space glued from two closed copies of a Hausdorff space is Hausdorff.
* `TopManifold.isClosed_boundary_of_forall_exists_chart`: the boundary of a manifold with
  boundary is closed.
* `TopManifold.exists_chart_of_glued`, `TopManifold.isClosedManifold_of_glued`: two copies of a
  compact manifold with boundary glued along the boundary form a closed manifold.
-/

open Set Topology

namespace GluedCopies

section Quotient

variable {M : Type*} (B : Set M)

/-- The equivalence relation on the disjoint union of two copies of `M` which identifies the two
copies of each point of the set `B`, and nothing else. -/
def setoid : Setoid (M ⊕ M) where
  r a b := a = b ∨ (Sum.elim id id a = Sum.elim id id b ∧ Sum.elim id id a ∈ B)
  iseqv :=
    ⟨fun _ => Or.inl rfl,
      fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr ⟨h.1.symm, h.1 ▸ h.2⟩,
      fun h h' => by
        rcases h with rfl | h
        · exact h'
        · rcases h' with rfl | h'
          · exact Or.inr h
          · exact Or.inr ⟨h.1.trans h'.1, h.2⟩⟩

variable {B}

/-- Two points of the first copy of `M` have the same class for `setoid B` exactly when they are
equal. -/
theorem mk_inl_eq_mk_inl_iff {x y : M} :
    (Quotient.mk (setoid B) (Sum.inl x) = Quotient.mk (setoid B) (Sum.inl y)) ↔ x = y := by
  rw [Quotient.eq]
  constructor
  · rintro (h | h)
    · exact Sum.inl_injective h
    · exact h.1
  · rintro rfl
    exact Or.inl rfl

/-- Two points of the second copy of `M` have the same class for `setoid B` exactly when they are
equal. -/
theorem mk_inr_eq_mk_inr_iff {x y : M} :
    (Quotient.mk (setoid B) (Sum.inr x) = Quotient.mk (setoid B) (Sum.inr y)) ↔ x = y := by
  rw [Quotient.eq]
  constructor
  · rintro (h | h)
    · exact Sum.inr_injective h
    · exact h.1
  · rintro rfl
    exact Or.inl rfl

/-- A point `x` of the first copy of `M` and a point `y` of the second copy have the same class for
`setoid B` exactly when `x = y` and `x` lies in `B`. -/
theorem mk_inl_eq_mk_inr_iff {x y : M} :
    (Quotient.mk (setoid B) (Sum.inl x) = Quotient.mk (setoid B) (Sum.inr y)) ↔
      x = y ∧ x ∈ B := by
  rw [Quotient.eq]
  constructor
  · rintro (h | h)
    · exact absurd h Sum.inl_ne_inr
    · exact h
  · exact fun h => Or.inr h

variable [TopologicalSpace M]

/-- **The quotient model.**  For a closed subset `B` of a space `M`, the quotient of the disjoint
union `M ⊕ M` by the identification of the two copies of each point of `B` is glued from two
closed copies of `M`: the two inclusions are closed embeddings, their images cover the quotient,
and they identify exactly the two copies of each point of `B`. -/
theorem isGlued_quotient (hB : IsClosed B) :
    IsClosedEmbedding (fun x : M => Quotient.mk (setoid B) (Sum.inl x)) ∧
      IsClosedEmbedding (fun x : M => Quotient.mk (setoid B) (Sum.inr x)) ∧
      (range fun x : M => Quotient.mk (setoid B) (Sum.inl x)) ∪
          (range fun x : M => Quotient.mk (setoid B) (Sum.inr x)) = univ ∧
      ∀ x y : M, Quotient.mk (setoid B) (Sum.inl x) = Quotient.mk (setoid B) (Sum.inr y) ↔
        x = y ∧ x ∈ B := by
  have hq : IsQuotientMap (Quotient.mk (setoid B)) := isQuotientMap_quotient_mk'
  refine ⟨?_, ?_, ?_, fun x y => mk_inl_eq_mk_inr_iff⟩
  · refine IsClosedEmbedding.of_continuous_injective_isClosedMap
      (hq.continuous.comp continuous_inl) (fun x y h => mk_inl_eq_mk_inl_iff.1 h) fun C hC => ?_
    rw [← hq.isClosed_preimage, isClosed_sum_iff]
    have h1 : Sum.inl ⁻¹' (Quotient.mk (setoid B) ⁻¹'
        ((fun x : M => Quotient.mk (setoid B) (Sum.inl x)) '' C)) = C := by
      ext x
      constructor
      · rintro ⟨c, hc, h⟩
        exact mk_inl_eq_mk_inl_iff.1 h ▸ hc
      · exact fun hx => ⟨x, hx, rfl⟩
    have h2 : Sum.inr ⁻¹' (Quotient.mk (setoid B) ⁻¹'
        ((fun x : M => Quotient.mk (setoid B) (Sum.inl x)) '' C)) = C ∩ B := by
      ext x
      constructor
      · rintro ⟨c, hc, h⟩
        obtain ⟨rfl, hcB⟩ := mk_inl_eq_mk_inr_iff.1 h
        exact ⟨hc, hcB⟩
      · exact fun hx => ⟨x, hx.1, mk_inl_eq_mk_inr_iff.2 ⟨rfl, hx.2⟩⟩
    rw [h1, h2]
    exact ⟨hC, hC.inter hB⟩
  · refine IsClosedEmbedding.of_continuous_injective_isClosedMap
      (hq.continuous.comp continuous_inr) (fun x y h => mk_inr_eq_mk_inr_iff.1 h) fun C hC => ?_
    rw [← hq.isClosed_preimage, isClosed_sum_iff]
    have h1 : Sum.inl ⁻¹' (Quotient.mk (setoid B) ⁻¹'
        ((fun x : M => Quotient.mk (setoid B) (Sum.inr x)) '' C)) = C ∩ B := by
      ext x
      constructor
      · rintro ⟨c, hc, h⟩
        obtain ⟨rfl, hxB⟩ := mk_inl_eq_mk_inr_iff.1 h.symm
        exact ⟨hc, hxB⟩
      · exact fun hx => ⟨x, hx.1, (mk_inl_eq_mk_inr_iff.2 ⟨rfl, hx.2⟩).symm⟩
    have h2 : Sum.inr ⁻¹' (Quotient.mk (setoid B) ⁻¹'
        ((fun x : M => Quotient.mk (setoid B) (Sum.inr x)) '' C)) = C := by
      ext x
      constructor
      · rintro ⟨c, hc, h⟩
        exact mk_inr_eq_mk_inr_iff.1 h ▸ hc
      · exact fun hx => ⟨x, hx, rfl⟩
    rw [h1, h2]
    exact ⟨hC.inter hB, hC⟩
  · refine eq_univ_of_forall fun q => ?_
    obtain ⟨a, rfl⟩ := Quotient.mk_surjective q
    rcases a with x | x
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩

end Quotient

section Glued

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {j₁ j₂ : M → N}

/-- In a space glued from two closed copies of `M`, the two copies of an open subset of `M` form
an open set. -/
theorem isOpen_image_union_image (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hc : range j₁ ∪ range j₂ = univ) (hj : ∀ x y, j₁ x = j₂ y → x = y) {U : Set M}
    (hU : IsOpen U) : IsOpen (j₁ '' U ∪ j₂ '' U) := by
  have hcl : IsClosed (j₁ '' Uᶜ ∪ j₂ '' Uᶜ) :=
    (h₁.isClosedMap _ hU.isClosed_compl).union (h₂.isClosedMap _ hU.isClosed_compl)
  have heq : j₁ '' U ∪ j₂ '' U = (j₁ '' Uᶜ ∪ j₂ '' Uᶜ)ᶜ := by
    ext p
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
      · exact hy (by rw [h₁.injective hxy]; exact hx)
      · exact hy (by rw [← hj x y hxy.symm]; exact hx)
      · exact hy (by rw [hj y x hxy]; exact hx)
      · exact hy (by rw [h₂.injective hxy]; exact hx)
    · intro hp
      have hp' : p ∈ range j₁ ∪ range j₂ := hc ▸ mem_univ p
      rcases hp' with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · by_cases hx : x ∈ U
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact absurd (Or.inl ⟨x, hx, rfl⟩) hp
      · by_cases hx : x ∈ U
        · exact Or.inr ⟨x, hx, rfl⟩
        · exact absurd (Or.inr ⟨x, hx, rfl⟩) hp
  rw [heq]
  exact hcl.isOpen_compl

/-- In a space glued from two closed copies of `M` along a set `B`, the part of the first copy
outside `B` is open: it is the complement of the second copy. -/
theorem isOpenEmbedding_comp_val (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hc : range j₁ ∪ range j₂ = univ) {B : Set M} (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ B) :
    IsOpenEmbedding (j₁ ∘ (Subtype.val : ↥Bᶜ → M)) := by
  refine ⟨h₁.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have hr : range (j₁ ∘ (Subtype.val : ↥Bᶜ → M)) = (range j₂)ᶜ := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩ ⟨y, hy⟩
      exact x.2 ((hj x.1 y).1 hy.symm).2
    · intro hp
      have hp' : p ∈ range j₁ ∪ range j₂ := hc ▸ mem_univ p
      rcases hp' with ⟨x, rfl⟩ | hp'
      · exact ⟨⟨x, fun hx => hp ⟨x, ((hj x x).2 ⟨rfl, hx⟩).symm⟩⟩, rfl⟩
      · exact absurd hp' hp
  rw [hr]
  exact h₂.isClosed_range.isOpen_compl

/-- In a space glued from two closed copies of `M` along a set `B`, the part of the second copy
outside `B` is open. -/
theorem isOpenEmbedding_comp_val' (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hc : range j₁ ∪ range j₂ = univ) {B : Set M} (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ B) :
    IsOpenEmbedding (j₂ ∘ (Subtype.val : ↥Bᶜ → M)) := by
  refine isOpenEmbedding_comp_val h₂ h₁ (by rw [union_comm]; exact hc) fun x y => ?_
  rw [eq_comm, hj y x]
  constructor
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨rfl, hx⟩

/-- A space glued from two closed copies of a Hausdorff space is Hausdorff. -/
theorem t2Space [T2Space M] (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂)
    (hc : range j₁ ∪ range j₂ = univ) (hj : ∀ x y, j₁ x = j₂ y → x = y) : T2Space N := by
  have hpt : ∀ p : N, ∃ x, p = j₁ x ∨ p = j₂ x := by
    intro p
    have hp : p ∈ range j₁ ∪ range j₂ := hc ▸ mem_univ p
    rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨x, Or.inl rfl⟩
    · exact ⟨x, Or.inr rfl⟩
  have hcompl : Disjoint (range j₂)ᶜ (range j₁)ᶜ := by
    rw [Set.disjoint_left]
    intro a ha hb
    have : a ∈ range j₁ ∪ range j₂ := hc ▸ mem_univ a
    exact this.elim hb ha
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨x, hx⟩ := hpt p
  obtain ⟨y, hy⟩ := hpt q
  by_cases hxy : x = y
  · subst hxy
    have hne : j₁ x ≠ j₂ x := by
      intro h
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hpq rfl
      · exact hpq h
      · exact hpq h.symm
      · exact hpq rfl
    have h1 : j₁ x ∈ (range j₂)ᶜ := by
      rintro ⟨z, hz⟩
      obtain rfl := hj x z hz.symm
      exact hne hz.symm
    have h2 : j₂ x ∈ (range j₁)ᶜ := by
      rintro ⟨z, hz⟩
      obtain rfl := hj z x hz
      exact hne hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hpq
    · exact ⟨_, _, h₂.isClosed_range.isOpen_compl, h₁.isClosed_range.isOpen_compl, h1, h2,
        hcompl⟩
    · exact ⟨_, _, h₁.isClosed_range.isOpen_compl, h₂.isClosed_range.isOpen_compl, h2, h1,
        hcompl.symm⟩
    · exact absurd rfl hpq
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
    refine ⟨j₁ '' U ∪ j₂ '' U, j₁ '' V ∪ j₂ '' V, isOpen_image_union_image h₁ h₂ hc hj hU,
      isOpen_image_union_image h₁ h₂ hc hj hV, ?_, ?_, ?_⟩
    · rcases hx with rfl | rfl
      · exact Or.inl ⟨x, hxU, rfl⟩
      · exact Or.inr ⟨x, hxU, rfl⟩
    · rcases hy with rfl | rfl
      · exact Or.inl ⟨y, hyV, rfl⟩
      · exact Or.inr ⟨y, hyV, rfl⟩
    · rw [Set.disjoint_left]
      rintro a (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) (⟨v, hv, huv⟩ | ⟨v, hv, huv⟩)
      · exact Set.disjoint_left.1 hUV hu (by rw [← h₁.injective huv]; exact hv)
      · exact Set.disjoint_left.1 hUV hu (by rw [hj u v huv.symm]; exact hv)
      · exact Set.disjoint_left.1 hUV hu (by rw [← hj v u huv]; exact hv)
      · exact Set.disjoint_left.1 hUV hu (by rw [← h₂.injective huv]; exact hv)

end Glued

end GluedCopies

namespace TopManifold

variable {n : ℕ} [NeZero n] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {j₁ j₂ : M → N}

/-- **The boundary of a manifold with boundary is closed.**  If every point of a space lies in
the domain of an open partial homeomorphism to the closed half-space, the boundary is a closed
subset. -/
theorem isClosed_boundary_of_forall_exists_chart
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source) :
    IsClosed (boundary n M) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨Φ, hΦ⟩ := hM x
  have hx0 : (Φ x).1 0 ≠ 0 := fun h => hx ((mem_boundary_iff_of_mem_source Φ hΦ).2 h)
  have hval : Continuous fun y : EuclideanHalfSpace n => (y.1 : EuclideanSpace ℝ (Fin n)) :=
    continuous_subtype_val
  have hcont : Continuous fun y : EuclideanHalfSpace n => y.1 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) 0).comp hval
  have hopen : IsOpen (Φ.source ∩ Φ ⁻¹' {y : EuclideanHalfSpace n | y.1 0 ≠ 0}) :=
    Φ.isOpen_inter_preimage (isOpen_ne_fun hcont continuous_const)
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨hΦ, hx0⟩) ?_
  rintro y ⟨hy, hy0⟩ hyb
  exact hy0 ((mem_boundary_iff_of_mem_source Φ hy).1 hyb)

/-- **The interior of a manifold with boundary is dense.**  If every point of a space lies in the
domain of an open partial homeomorphism to the closed half-space, the points that are not
boundary points form a dense subset. -/
theorem dense_compl_boundary_of_forall_exists_chart
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source) :
    Dense (boundary n M)ᶜ := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hxU⟩
  by_cases hx : x ∈ boundary n M
  swap
  · exact ⟨x, hxU, hx⟩
  obtain ⟨Φ, hΦ⟩ := hM x
  have hx0 : (Φ x).1 0 = 0 := (mem_boundary_iff_of_mem_source Φ hΦ).1 hx
  have hW : IsOpen (Φ.target ∩ Φ.symm ⁻¹' U) := Φ.isOpen_inter_preimage_symm hU
  -- the ray from `Φ x` into the half-space
  have hγ0 : ∀ t : ℝ, (0 : ℝ) ≤ ((Φ x).1 + |t| • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 := by
    intro t
    simp [hx0]
  let γ : ℝ → EuclideanHalfSpace n := fun t =>
    ⟨(Φ x).1 + |t| • EuclideanSpace.single (0 : Fin n) (1 : ℝ), hγ0 t⟩
  have hγc : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hγ : γ 0 = Φ x := by
    apply Subtype.ext
    simp [γ]
  have hmem : (0 : ℝ) ∈ γ ⁻¹' (Φ.target ∩ Φ.symm ⁻¹' U) := by
    rw [mem_preimage, hγ]
    exact ⟨Φ.map_source hΦ, by rw [mem_preimage, Φ.left_inv hΦ]; exact hxU⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hγc) 0 hmem
  have hε2 : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨hyT, hyU⟩ := hball hε2
  refine ⟨Φ.symm (γ (ε / 2)), hyU, fun hyb => ?_⟩
  have h0 := (mem_boundary_iff_of_mem_source Φ (Φ.map_target hyT)).1 hyb
  rw [Φ.right_inv hyT] at h0
  have h1 : (γ (ε / 2)).1 0 = ε / 2 := by
    simp [γ, hx0, abs_of_pos (half_pos hε)]
  rw [h1] at h0
  exact absurd h0 (ne_of_gt (half_pos hε))

/-- **Two copies of a manifold with boundary glued along the boundary have no boundary.**  Let
every point of `M` lie in the domain of an open partial homeomorphism to the closed half-space,
and let `N` be glued from two closed copies of `M` along the boundary of `M`.  Then every point
of `N` lies in the domain of an open partial homeomorphism to `ℝⁿ`. -/
theorem exists_chart_of_glued
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M) (p : N) :
    ∃ Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)), p ∈ Ψ.source := by
  have cA : ∀ a : range j₁,
      ∃ Φ : OpenPartialHomeomorph (range j₁) (EuclideanHalfSpace n), a ∈ Φ.source := by
    intro a
    obtain ⟨Φ, hΦ⟩ := hM (h₁.isEmbedding.toHomeomorph.symm a)
    exact ⟨h₁.isEmbedding.toHomeomorph.symm.transOpenPartialHomeomorph Φ, hΦ⟩
  have cB : ∀ b : range j₂,
      ∃ Φ : OpenPartialHomeomorph (range j₂) (EuclideanHalfSpace n), b ∈ Φ.source := by
    intro b
    obtain ⟨Φ, hΦ⟩ := hM (h₂.isEmbedding.toHomeomorph.symm b)
    exact ⟨h₂.isEmbedding.toHomeomorph.symm.transOpenPartialHomeomorph Φ, hΦ⟩
  have bA : boundary n (range j₁) = {a : range j₁ | (a : N) ∈ range j₂} := by
    rw [← image_boundary h₁.isEmbedding.toHomeomorph]
    ext a
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ((hj x x).2 ⟨rfl, hx⟩).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := h₁.isEmbedding.toHomeomorph.surjective a
      have hxy : j₁ x = j₂ y := hy.symm
      exact ⟨x, ((hj x y).1 hxy).2, rfl⟩
  have bB : boundary n (range j₂) = {b : range j₂ | (b : N) ∈ range j₁} := by
    rw [← image_boundary h₂.isEmbedding.toHomeomorph]
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, (hj x x).2 ⟨rfl, hx⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := h₂.isEmbedding.toHomeomorph.surjective b
      have hxy : j₁ y = j₂ x := hy
      obtain ⟨rfl, hyb⟩ := (hj y x).1 hxy
      exact ⟨y, hyb, rfl⟩
  exact exists_chart_of_isClosed_union h₁.isClosed_range h₂.isClosed_range hc cA cB bA bB p

/-- **The double of a compact manifold with boundary is a closed manifold.**  If `M` is a compact
manifold with boundary of dimension `n` and `N` is glued from two closed copies of `M` along the
boundary of `M`, then `N` is a closed manifold of dimension `n`. -/
theorem isClosedManifold_of_glued [CompactSpace M] (hM : IsTopologicalManifold n M)
    (h₁ : IsClosedEmbedding j₁) (h₂ : IsClosedEmbedding j₂) (hc : range j₁ ∪ range j₂ = univ)
    (hj : ∀ x y, j₁ x = j₂ y ↔ x = y ∧ x ∈ boundary n M) : IsClosedManifold n N := by
  have : T2Space M := hM.t2Space
  have : T2Space N := GluedCopies.t2Space h₁ h₂ hc fun x y h => ((hj x y).1 h).1
  have : CompactSpace N := by
    refine ⟨?_⟩
    rw [← hc]
    exact (isCompact_range h₁.continuous).union (isCompact_range h₂.continuous)
  exact isClosedManifold_of_compactSpace
    (exists_chart_of_glued hM.exists_halfSpace_chart h₁ h₂ hc hj)

end TopManifold
