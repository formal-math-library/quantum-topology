/-
Open embeddings assembled from two closed pieces, and the fold of a quadrant.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Corner

/-!
# Charts assembled from two closed pieces

A map into a space covered by two closed sets is an open embedding as soon as it is one, piece by
piece, into the two sets and respects the division.  The squaring map folds the closed quadrant
onto the closed upper half-plane; with it two half-planes that share a half-line become one
half-plane.

## Main results

* `TopManifold.isOpenEmbedding_of_two_pieces`: the criterion.
* `TopManifold.exists_bicollar_of_two_pieces`: two one-sided collars make a two-sided one.
* `TopManifold.quadrantFold`: the fold of the quadrant.
* `TopManifold.isTopologicalManifold_nnreal`, `TopManifold.boundary_nnreal`: the half-line.
-/

open Set Topology
open scoped NNReal

noncomputable section

namespace TopManifold

/-- A map into a space covered by the closed copies of `A` and `B` is an open embedding if on each
of two closed pieces of its domain it is an open embedding into `A`, respectively `B`, and only the
first piece meets `A` and only the second meets `B`. -/
theorem isOpenEmbedding_of_two_pieces {P T A B : Type*} [TopologicalSpace P] [TopologicalSpace T]
    [TopologicalSpace A] [TopologicalSpace B] {φ : P → T} {ιA : A → T} {ιB : B → T}
    (hA : IsClosedEmbedding ιA) (hB : IsClosedEmbedding ιB) (hcov : range ιA ∪ range ιB = univ)
    {P₁ P₂ : Set P} (h₁ : IsClosed P₁) (h₂ : IsClosed P₂) (hP : P₁ ∪ P₂ = univ)
    {ψ₁ : P₁ → A} {ψ₂ : P₂ → B} (hψ₁ : IsOpenEmbedding ψ₁) (hψ₂ : IsOpenEmbedding ψ₂)
    (e₁ : ∀ p : P₁, φ p = ιA (ψ₁ p)) (e₂ : ∀ p : P₂, φ p = ιB (ψ₂ p))
    (m₁ : ∀ p, φ p ∈ range ιA → p ∈ P₁) (m₂ : ∀ p, φ p ∈ range ιB → p ∈ P₂) :
    IsOpenEmbedding φ := by
  have mem : ∀ p, p ∈ P₁ ∨ p ∈ P₂ := fun p => by
    have := hP.symm ▸ mem_univ p
    exact this
  have hcont : Continuous φ := by
    refine continuousOn_univ.1 (hP ▸ ContinuousOn.union_of_isClosed ?_ ?_ h₁ h₂)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hA.continuous.comp hψ₁.continuous).congr fun p => (e₁ p).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hB.continuous.comp hψ₂.continuous).congr fun p => (e₂ p).symm
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont (fun p q h => ?_) fun O hO => ?_
  · rcases mem p with hp | hp
    · have hq := m₁ q (h ▸ e₁ ⟨p, hp⟩ ▸ mem_range_self _)
      exact congrArg Subtype.val (hψ₁.injective (hA.injective
        (((e₁ ⟨p, hp⟩).symm.trans h).trans (e₁ ⟨q, hq⟩))))
    · have hq := m₂ q (h ▸ e₂ ⟨p, hp⟩ ▸ mem_range_self _)
      exact congrArg Subtype.val (hψ₂.injective (hB.injective
        (((e₂ ⟨p, hp⟩).symm.trans h).trans (e₂ ⟨q, hq⟩))))
  · -- the complement of the image is closed in each of the two pieces
    have hSA : ιA ⁻¹' (φ '' O) = ψ₁ '' (Subtype.val ⁻¹' O) := by
      ext a
      constructor
      · rintro ⟨p, hp, h⟩
        have hp₁ := m₁ p ⟨a, h.symm⟩
        exact ⟨⟨p, hp₁⟩, hp, hA.injective ((e₁ ⟨p, hp₁⟩).symm.trans h)⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, e₁ p⟩
    have hSB : ιB ⁻¹' (φ '' O) = ψ₂ '' (Subtype.val ⁻¹' O) := by
      ext b
      constructor
      · rintro ⟨p, hp, h⟩
        have hp₂ := m₂ p ⟨b, h.symm⟩
        exact ⟨⟨p, hp₂⟩, hp, hB.injective ((e₂ ⟨p, hp₂⟩).symm.trans h)⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, e₂ p⟩
    have hcompl : (φ '' O)ᶜ =
        ιA '' (ιA ⁻¹' (φ '' O))ᶜ ∪ ιB '' (ιB ⁻¹' (φ '' O))ᶜ := by
      ext x
      constructor
      · intro hx
        rcases hcov.symm ▸ mem_univ x with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact Or.inl ⟨a, hx, rfl⟩
        · exact Or.inr ⟨b, hx, rfl⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact ha
        · exact hb
    rw [← isClosed_compl_iff, hcompl]
    refine (hA.isClosedMap _ ?_).union (hB.isClosedMap _ ?_)
    · rw [hSA]
      exact (hψ₁.isOpenMap _ (hO.preimage continuous_subtype_val)).isClosed_compl
    · rw [hSB]
      exact (hψ₂.isOpenMap _ (hO.preimage continuous_subtype_val)).isClosed_compl

/-- Two one-sided collars with the same bottom, each in one of two closed sets that cover `T` and
meeting the other one only at the bottom, make an open two-sided collar. -/
theorem exists_bicollar_of_two_pieces {T A B X : Type*} [TopologicalSpace T] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] {ιA : A → T} {ιB : B → T}
    (hA : IsClosedEmbedding ιA) (hB : IsClosedEmbedding ιB) (hcov : range ιA ∪ range ιB = univ)
    {F₁ : ℝ≥0 × X → A} {F₂ : ℝ≥0 × X → B} (h₁ : IsOpenEmbedding F₁) (h₂ : IsOpenEmbedding F₂)
    (h0 : ∀ x, ιA (F₁ (0, x)) = ιB (F₂ (0, x)))
    (m₁ : ∀ q, ιA (F₁ q) ∈ range ιB → q.1 = 0) (m₂ : ∀ q, ιB (F₂ q) ∈ range ιA → q.1 = 0) :
    ∃ φ : X × ℝ → T, IsOpenEmbedding φ ∧ (∀ (r : ℝ≥0) x, φ (x, -(r : ℝ)) = ιA (F₁ (r, x))) ∧
      ∀ (r : ℝ≥0) x, φ (x, (r : ℝ)) = ιB (F₂ (r, x)) := by
  classical
  let φ : X × ℝ → T := fun q =>
    if q.2 ≤ 0 then ιA (F₁ ((-q.2).toNNReal, q.1)) else ιB (F₂ (q.2.toNNReal, q.1))
  let P₁ : Set (X × ℝ) := {q | q.2 ≤ 0}
  let P₂ : Set (X × ℝ) := {q | 0 ≤ q.2}
  let e₁ : P₁ ≃ₜ ℝ≥0 × X :=
    { toFun := fun q => (⟨-q.1.2, neg_nonneg.2 q.2⟩, q.1.1)
      invFun := fun q => ⟨(q.2, -(q.1 : ℝ)), neg_nonpos.2 q.1.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (neg_neg _))
      right_inv := fun q => Prod.ext (Subtype.ext (neg_neg _)) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₂ : P₂ ≃ₜ ℝ≥0 × X :=
    { toFun := fun q => (⟨q.1.2, q.2⟩, q.1.1)
      invFun := fun q => ⟨(q.2, (q.1 : ℝ)), q.1.2⟩
      left_inv := fun q => Subtype.ext rfl
      right_inv := fun q => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hneg : ∀ q : P₁, φ q = ιA (F₁ (e₁ q)) := fun ⟨q, hq⟩ => by
    have hq' : q.2 ≤ 0 := hq
    show φ q = _
    simp only [φ, if_pos hq']
    exact congrArg (fun r => ιA (F₁ (r, q.1)))
      (Subtype.ext (Real.coe_toNNReal _ (neg_nonneg.2 hq')))
  have hpos : ∀ q : P₂, φ q = ιB (F₂ (e₂ q)) := fun ⟨q, hq⟩ => by
    have hq' : 0 ≤ q.2 := hq
    show φ q = _
    rcases hq'.eq_or_lt with h | h
    · simp only [φ, if_pos h.ge, ← h, neg_zero, Real.toNNReal_zero]
      exact (h0 q.1).trans (congrArg (fun r => ιB (F₂ (r, q.1))) (Subtype.ext h))
    · simp only [φ, if_neg (not_le.2 h)]
      exact congrArg (fun r => ιB (F₂ (r, q.1))) (Subtype.ext (Real.coe_toNNReal _ hq'))
  refine ⟨φ, isOpenEmbedding_of_two_pieces hA hB hcov (P₁ := P₁) (P₂ := P₂)
    (isClosed_le continuous_snd continuous_const) (isClosed_le continuous_const continuous_snd)
    (eq_univ_of_forall fun q => le_total q.2 0) (h₁.comp e₁.isOpenEmbedding)
    (h₂.comp e₂.isOpenEmbedding) hneg hpos (fun q hq => ?_) (fun q hq => ?_),
    fun r x => ?_, fun r x => ?_⟩
  · by_contra h
    have h' : 0 < q.2 := not_le.1 h
    have := m₂ _ (hpos ⟨q, h'.le⟩ ▸ hq)
    exact h'.ne' (congrArg NNReal.toReal this :)
  · by_contra h
    have h' : q.2 < 0 := not_le.1 h
    have := m₁ _ (hneg ⟨q, h'.le⟩ ▸ hq)
    exact (neg_pos.2 h').ne' (congrArg NNReal.toReal this :)
  · exact (hneg ⟨(x, -(r : ℝ)), neg_nonpos.2 r.2⟩).trans
      (congrArg (fun r => ιA (F₁ (r, x))) (Subtype.ext (neg_neg _)))
  · exact hpos ⟨(x, (r : ℝ)), r.2⟩

/-- The closed quadrant folded onto the closed upper half-plane by `(a, b) ↦ (a² - b², 2ab)`. -/
def quadrantFold : ℝ≥0 × ℝ≥0 ≃ₜ ℝ × ℝ≥0 where
  toFun q := ((q.1 : ℝ) ^ 2 - (q.2 : ℝ) ^ 2, 2 * q.1 * q.2)
  invFun p := (⟨cornerFst p.2 p.1, cornerFst_nonneg _ _⟩, ⟨cornerSnd p.2 p.1, Real.sqrt_nonneg _⟩)
  left_inv q := Prod.ext
    (Subtype.ext (cornerFst_fold (b := (q.2 : ℝ)) q.1.2))
    (Subtype.ext (cornerSnd_fold (a := (q.1 : ℝ)) q.2.2))
  right_inv p := Prod.ext (cornerFst_sq_sub_cornerSnd_sq _ _)
    (Subtype.ext (two_mul_cornerFst_mul_cornerSnd p.2.2 _))
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact continuous_cornerFst.comp
        ((NNReal.continuous_coe.comp continuous_snd).prodMk continuous_fst)
    · exact continuous_cornerSnd.comp
        ((NNReal.continuous_coe.comp continuous_snd).prodMk continuous_fst)

/-- The fold in coordinates. -/
theorem quadrantFold_apply (a b : ℝ≥0) :
    quadrantFold (a, b) = ((a : ℝ) ^ 2 - (b : ℝ) ^ 2, 2 * a * b) :=
  rfl

/-- On the bottom of the half-plane the fold only meets the two axes: if the height `2ab` is zero
and `a² - b² ≤ 0` then `a = 0`. -/
theorem fst_eq_zero_of_quadrantFold {a b : ℝ≥0} (hz : (quadrantFold (a, b)).2 = 0)
    (hx : (quadrantFold (a, b)).1 ≤ 0) : a = 0 := by
  rw [quadrantFold_apply] at hz hx
  rcases mul_eq_zero.1 hz with h | h
  · exact (mul_eq_zero.1 h).resolve_left two_ne_zero
  · subst h
    simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hx
    exact NNReal.coe_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hx (sq_nonneg _)))

/-- The half-line is a manifold of dimension one. -/
theorem isTopologicalManifold_nnreal : IsTopologicalManifold 1 ℝ≥0 :=
  isTopologicalManifold_halfSpace.of_homeomorph Manifold.halfLineHomeomorph.symm

/-- The boundary of the half-line is its end. -/
theorem boundary_nnreal : boundary 1 ℝ≥0 = {0} := by
  ext t
  rw [← mem_boundary_iff_of_isOpenEmbedding Manifold.halfLineHomeomorph.isOpenEmbedding t,
    boundary_halfSpace, mem_ofPred_eq, mem_singleton_iff]
  show Manifold.halfLineCoord (Manifold.halfLineMk t) = 0 ↔ t = 0
  rw [Manifold.halfLineCoord_mk_of_nonneg (show (0 : ℝ) ≤ (t : ℝ) from t.2), NNReal.coe_eq_zero]

end TopManifold

end
