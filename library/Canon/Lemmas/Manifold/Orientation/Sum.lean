/-
Orientation of disjoint unions: behaviour of orientation-preserving maps.
-/
import Canon.Manifold.Orientation.Sum
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Orientation-preserving maps and disjoint unions

The differential of a map out of (or into) a disjoint union `M ⊕ M'` at a point of a summand is
the differential of its restriction (corestriction) to that summand.  Consequently a map out of
`M ⊕ M'` preserves orientation exactly when both restrictions do, and the canonical maps
(inclusions, `Sum.map`, `Sum.swap`, the associativity and unit maps) preserve the sum orientations.
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M']
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N]

/-- A map out of a disjoint union is differentiable at a point of the left summand exactly when
its restriction to that summand is. -/
theorem mdifferentiableAt_comp_inl (f : M ⊕ M' → N) (x : M) :
    MDifferentiableAt I I₂ (f ∘ Sum.inl) x ↔ MDifferentiableAt I I₂ f (Sum.inl x) := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  have h1 : ContinuousAt (f ∘ Sum.inl) x ↔ ContinuousAt f (Sum.inl x) :=
    Topology.IsOpenEmbedding.inl.continuousAt_iff
  have h2 : writtenInExtChartAt I I₂ (Sum.inl x : M ⊕ M') f =
      writtenInExtChartAt I I₂ x (f ∘ Sum.inl) := by
    simp only [writtenInExtChartAt, extChartAt_inl_symm, Function.comp_apply]
    rfl
  rw [h1, h2, extChartAt_inl_apply]

/-- A map out of a disjoint union is differentiable at a point of the right summand exactly when
its restriction to that summand is. -/
theorem mdifferentiableAt_comp_inr (f : M ⊕ M' → N) (x : M') :
    MDifferentiableAt I I₂ (f ∘ Sum.inr) x ↔ MDifferentiableAt I I₂ f (Sum.inr x) := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  have h1 : ContinuousAt (f ∘ Sum.inr) x ↔ ContinuousAt f (Sum.inr x) :=
    Topology.IsOpenEmbedding.inr.continuousAt_iff
  have h2 : writtenInExtChartAt I I₂ (Sum.inr x : M ⊕ M') f =
      writtenInExtChartAt I I₂ x (f ∘ Sum.inr) := by
    simp only [writtenInExtChartAt, extChartAt_inr_symm, Function.comp_apply]
    rfl
  rw [h1, h2, extChartAt_inr_apply]

/-- The differential of a map out of a disjoint union at a point of the left summand is the
differential of its restriction to that summand. -/
theorem mfderiv_comp_inl (f : M ⊕ M' → N) (x : M) :
    mfderiv I I₂ (f ∘ Sum.inl) x = mfderiv I I₂ f (Sum.inl x) := by
  have h2 : writtenInExtChartAt I I₂ (Sum.inl x : M ⊕ M') f =
      writtenInExtChartAt I I₂ x (f ∘ Sum.inl) := by
    simp only [writtenInExtChartAt, extChartAt_inl_symm, Function.comp_apply]
    rfl
  by_cases h : MDifferentiableAt I I₂ f (Sum.inl x)
  · rw [h.mfderiv, ((mdifferentiableAt_comp_inl f x).2 h).mfderiv, h2, extChartAt_inl_apply]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_comp_inl f x).1 h'))]
    rfl

/-- The differential of a map out of a disjoint union at a point of the right summand is the
differential of its restriction to that summand. -/
theorem mfderiv_comp_inr (f : M ⊕ M' → N) (x : M') :
    mfderiv I I₂ (f ∘ Sum.inr) x = mfderiv I I₂ f (Sum.inr x) := by
  have h2 : writtenInExtChartAt I I₂ (Sum.inr x : M ⊕ M') f =
      writtenInExtChartAt I I₂ x (f ∘ Sum.inr) := by
    simp only [writtenInExtChartAt, extChartAt_inr_symm, Function.comp_apply]
    rfl
  by_cases h : MDifferentiableAt I I₂ f (Sum.inr x)
  · rw [h.mfderiv, ((mdifferentiableAt_comp_inr f x).2 h).mfderiv, h2, extChartAt_inr_apply]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_comp_inr f x).1 h'))]
    rfl

/-- A map into the left summand of a disjoint union, followed by the inclusion, is differentiable
at a point exactly when the map is. -/
theorem mdifferentiableAt_inl_comp (f : N → M) (x : N) :
    MDifferentiableAt I₂ I ((Sum.inl : M → M ⊕ M') ∘ f) x ↔ MDifferentiableAt I₂ I f x := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  have h1 : ContinuousAt ((Sum.inl : M → M ⊕ M') ∘ f) x ↔ ContinuousAt f x :=
    (Topology.IsOpenEmbedding.inl.isInducing.continuousAt_iff).symm
  have h2 : writtenInExtChartAt I₂ I x ((Sum.inl : M → M ⊕ M') ∘ f) =
      writtenInExtChartAt I₂ I x f := by
    ext y
    simp [writtenInExtChartAt]
  rw [h1, h2]

/-- A map into the right summand of a disjoint union, followed by the inclusion, is
differentiable at a point exactly when the map is. -/
theorem mdifferentiableAt_inr_comp (f : N → M') (x : N) :
    MDifferentiableAt I₂ I ((Sum.inr : M' → M ⊕ M') ∘ f) x ↔ MDifferentiableAt I₂ I f x := by
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff]
  have h1 : ContinuousAt ((Sum.inr : M' → M ⊕ M') ∘ f) x ↔ ContinuousAt f x :=
    (Topology.IsOpenEmbedding.inr.isInducing.continuousAt_iff).symm
  have h2 : writtenInExtChartAt I₂ I x ((Sum.inr : M' → M ⊕ M') ∘ f) =
      writtenInExtChartAt I₂ I x f := by
    ext y
    simp [writtenInExtChartAt]
  rw [h1, h2]

/-- The differential of a map into the left summand of a disjoint union, followed by the
inclusion, is the differential of the map. -/
theorem mfderiv_inl_comp (f : N → M) (x : N) :
    mfderiv I₂ I ((Sum.inl : M → M ⊕ M') ∘ f) x = mfderiv I₂ I f x := by
  have h2 : writtenInExtChartAt I₂ I x ((Sum.inl : M → M ⊕ M') ∘ f) =
      writtenInExtChartAt I₂ I x f := by
    ext y
    simp [writtenInExtChartAt]
  by_cases h : MDifferentiableAt I₂ I f x
  · rw [h.mfderiv, ((mdifferentiableAt_inl_comp f x).2 h).mfderiv, h2]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_inl_comp f x).1 h'))]
    rfl

/-- The differential of a map into the right summand of a disjoint union, followed by the
inclusion, is the differential of the map. -/
theorem mfderiv_inr_comp (f : N → M') (x : N) :
    mfderiv I₂ I ((Sum.inr : M' → M ⊕ M') ∘ f) x = mfderiv I₂ I f x := by
  have h2 : writtenInExtChartAt I₂ I x ((Sum.inr : M' → M ⊕ M') ∘ f) =
      writtenInExtChartAt I₂ I x f := by
    ext y
    simp [writtenInExtChartAt]
  by_cases h : MDifferentiableAt I₂ I f x
  · rw [h.mfderiv, ((mdifferentiableAt_inr_comp f x).2 h).mfderiv, h2]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt
      (fun h' ↦ h ((mdifferentiableAt_inr_comp f x).1 h'))]
    rfl

namespace Orientation

variable [IsManifold I 1 M] [IsManifold I 1 M'] [IsManifold I₂ 1 N]

/-- A map out of a disjoint union preserves orientation exactly when its restrictions to the two
summands do. -/
theorem preserves_sum_iff (o : Orientation I M) (o' : Orientation I M') (o₂ : Orientation I₂ N)
    (f : M ⊕ M' → N) :
    (o.sum o').Preserves o₂ f ↔ o.Preserves o₂ (f ∘ Sum.inl) ∧ o'.Preserves o₂ (f ∘ Sum.inr) := by
  constructor
  · intro h
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨A, hA, h'⟩ := h (Sum.inl x)
      exact ⟨A, fun v ↦ by rw [mfderiv_comp_inl]; exact hA v, h'⟩
    · obtain ⟨A, hA, h'⟩ := h (Sum.inr x)
      exact ⟨A, fun v ↦ by rw [mfderiv_comp_inr]; exact hA v, h'⟩
  · rintro ⟨h1, h2⟩ (x | x)
    · obtain ⟨A, hA, h'⟩ := h1 x
      exact ⟨A, fun v ↦ by rw [← mfderiv_comp_inl]; exact hA v, h'⟩
    · obtain ⟨A, hA, h'⟩ := h2 x
      exact ⟨A, fun v ↦ by rw [← mfderiv_comp_inr]; exact hA v, h'⟩

/-- A map into the left summand of a disjoint union, followed by the inclusion, preserves
orientation exactly when the map does. -/
theorem preserves_inl_comp_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (f : N → M) :
    o₂.Preserves (o.sum o') (Sum.inl ∘ f) ↔ o₂.Preserves o f := by
  constructor
  · intro h x
    obtain ⟨A, hA, h'⟩ := h x
    exact ⟨A, fun v ↦ by rw [← mfderiv_inl_comp (M' := M')]; exact hA v, h'⟩
  · intro h x
    obtain ⟨A, hA, h'⟩ := h x
    exact ⟨A, fun v ↦ by rw [mfderiv_inl_comp]; exact hA v, h'⟩

/-- A map into the right summand of a disjoint union, followed by the inclusion, preserves
orientation exactly when the map does. -/
theorem preserves_inr_comp_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (f : N → M') :
    o₂.Preserves (o.sum o') (Sum.inr ∘ f) ↔ o₂.Preserves o' f := by
  constructor
  · intro h x
    obtain ⟨A, hA, h'⟩ := h x
    exact ⟨A, fun v ↦ by rw [← mfderiv_inr_comp (M := M)]; exact hA v, h'⟩
  · intro h x
    obtain ⟨A, hA, h'⟩ := h x
    exact ⟨A, fun v ↦ by rw [mfderiv_inr_comp]; exact hA v, h'⟩

/-- Transporting an orientation of a vector space along the identity map and reindexing by the
identity of `Fin n` does nothing. -/
theorem reindex_finCongr_map_refl {n : ℕ} (h : n = n) (w : _root_.Orientation ℝ E (Fin n)) :
    _root_.Orientation.reindex ℝ E (finCongr h)
      (_root_.Orientation.map (Fin n) (LinearEquiv.refl ℝ E) w) = w := by
  rw [_root_.Orientation.map_refl, finCongr_refl, _root_.Orientation.reindex_refl]
  rfl

/-- The inclusion of the left summand of a disjoint union preserves orientation. -/
theorem preserves_inl (o : Orientation I M) (o' : Orientation I M') :
    o.Preserves (o.sum o') Sum.inl := by
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v ↦ ?_, reindex_finCongr_map_refl (E := E) _ _⟩
  rw [mfderiv_sumInl (p := Sum.inl x)]
  rfl

/-- The inclusion of the right summand of a disjoint union preserves orientation. -/
theorem preserves_inr (o : Orientation I M) (o' : Orientation I M') :
    o'.Preserves (o.sum o') Sum.inr := by
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v ↦ ?_, reindex_finCongr_map_refl (E := E) _ _⟩
  rw [mfderiv_sumInr]
  rfl

variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace H₂ N'] [IsManifold I₂ 1 N']

/-- The disjoint union of two orientation-preserving maps preserves the sum orientations. -/
theorem Preserves.sumMap {o : Orientation I M} {o' : Orientation I M'} {o₂ : Orientation I₂ N}
    {o₂' : Orientation I₂ N'} {f : M → N} {g : M' → N'} (hf : o.Preserves o₂ f)
    (hg : o'.Preserves o₂' g) : (o.sum o').Preserves (o₂.sum o₂') (Sum.map f g) :=
  (preserves_sum_iff _ _ _ _).2
    ⟨(preserves_inl_comp_iff o₂ o₂' o f).2 hf, (preserves_inr_comp_iff o₂ o₂' o' g).2 hg⟩

/-- Exchanging the two summands of a disjoint union preserves the sum orientations. -/
theorem preserves_sumSwap (o : Orientation I M) (o' : Orientation I M') :
    (o.sum o').Preserves (o'.sum o) Sum.swap :=
  (preserves_sum_iff _ _ _ _).2 ⟨preserves_inr o' o, preserves_inl o' o⟩

variable {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I 1 M'']

/-- The associativity map `(M ⊕ M') ⊕ M'' → M ⊕ (M' ⊕ M'')` preserves the sum orientations. -/
theorem preserves_sumAssoc (o : Orientation I M) (o' : Orientation I M')
    (o'' : Orientation I M'') :
    ((o.sum o').sum o'').Preserves (o.sum (o'.sum o'')) (Equiv.sumAssoc M M' M'') :=
  (preserves_sum_iff _ _ _ _).2
    ⟨(preserves_sum_iff _ _ _ _).2
      ⟨preserves_inl o (o'.sum o''),
        (preserves_inr_comp_iff o (o'.sum o'') o' Sum.inl).2 (preserves_inl o' o'')⟩,
      (preserves_inr_comp_iff o (o'.sum o'') o'' Sum.inr).2 (preserves_inr o' o'')⟩

/-- The inverse associativity map `M ⊕ (M' ⊕ M'') → (M ⊕ M') ⊕ M''` preserves the sum
orientations. -/
theorem preserves_sumAssoc_symm (o : Orientation I M) (o' : Orientation I M')
    (o'' : Orientation I M'') :
    (o.sum (o'.sum o'')).Preserves ((o.sum o').sum o'') (Equiv.sumAssoc M M' M'').symm :=
  (preserves_sum_iff _ _ _ _).2
    ⟨(preserves_inl_comp_iff (o.sum o') o'' o Sum.inl).2 (preserves_inl o o'),
      (preserves_sum_iff _ _ _ _).2
        ⟨(preserves_inl_comp_iff (o.sum o') o'' o' Sum.inr).2 (preserves_inr o o'),
          preserves_inr (o.sum o') o''⟩⟩

/-- Every map out of an empty manifold preserves orientation. -/
theorem preserves_of_isEmpty [IsEmpty M] (o : Orientation I M) (o₂ : Orientation I₂ N)
    (f : M → N) : o.Preserves o₂ f :=
  fun x ↦ isEmptyElim x

/-- The right unit map `M ⊕ ∅ → M` preserves orientation. -/
theorem preserves_sumEmpty [IsEmpty M'] (o : Orientation I M) (o' : Orientation I M') :
    (o.sum o').Preserves o (Equiv.sumEmpty M M') := by
  refine (preserves_sum_iff _ _ _ _).2 ⟨fun x ↦ ?_, preserves_of_isEmpty _ _ _⟩
  refine ⟨LinearEquiv.refl ℝ E, fun v ↦ ?_, reindex_finCongr_map_refl (E := E) _ _⟩
  have h : (Equiv.sumEmpty M M' : M ⊕ M' → M) ∘ Sum.inl = id := rfl
  rw [h, mfderiv_id]
  rfl

/-- The left unit map `∅ ⊕ M → M` preserves orientation. -/
theorem preserves_emptySum [IsEmpty M'] (o : Orientation I M) (o' : Orientation I M') :
    (o'.sum o).Preserves o (Equiv.emptySum M' M) := by
  refine (preserves_sum_iff _ _ _ _).2 ⟨preserves_of_isEmpty _ _ _, fun x ↦ ?_⟩
  refine ⟨LinearEquiv.refl ℝ E, fun v ↦ ?_, reindex_finCongr_map_refl (E := E) _ _⟩
  have h : (Equiv.emptySum M' M : M' ⊕ M → M) ∘ Sum.inr = id := rfl
  rw [h, mfderiv_id]
  rfl

/-- Reversing the orientation of a disjoint union reverses the orientation of each summand. -/
theorem neg_sum (o : Orientation I M) (o' : Orientation I M') :
    -(o.sum o') = (-o).sum (-o') := by
  have h : (-(o.sum o')).toFun = ((-o).sum (-o')).toFun := by
    funext p
    cases p <;> rfl
  rcases hA : -(o.sum o') with ⟨a, ha⟩
  rcases hB : (-o).sum (-o') with ⟨b, hb⟩
  have hab : a = b := by
    rw [hA, hB] at h
    exact h
  subst hab
  rfl

variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace H₂ N'] [IsManifold I₂ 1 N']

/-- A map out of a disjoint union preserves orientation at a point of the left summand exactly
when its restriction to that summand does. -/
theorem preservesAt_comp_inl_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (f : M ⊕ M' → N) (x : M) :
    o.PreservesAt o₂ (f ∘ Sum.inl) x ↔ (o.sum o').PreservesAt o₂ f (Sum.inl x) := by
  constructor
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [← mfderiv_comp_inl]; exact hA v, h'⟩
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [mfderiv_comp_inl]; exact hA v, h'⟩

/-- A map out of a disjoint union preserves orientation at a point of the right summand exactly
when its restriction to that summand does. -/
theorem preservesAt_comp_inr_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (f : M ⊕ M' → N) (x : M') :
    o'.PreservesAt o₂ (f ∘ Sum.inr) x ↔ (o.sum o').PreservesAt o₂ f (Sum.inr x) := by
  constructor
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [← mfderiv_comp_inr]; exact hA v, h'⟩
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [mfderiv_comp_inr]; exact hA v, h'⟩

/-- A map into the left summand of a disjoint union, followed by the inclusion, preserves
orientation at a point exactly when the map does. -/
theorem preservesAt_inl_comp_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (f : N → M) (x : N) :
    o₂.PreservesAt (o.sum o') (Sum.inl ∘ f) x ↔ o₂.PreservesAt o f x := by
  constructor
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [← mfderiv_inl_comp (M' := M')]; exact hA v, h'⟩
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [mfderiv_inl_comp]; exact hA v, h'⟩

/-- A map into the right summand of a disjoint union, followed by the inclusion, preserves
orientation at a point exactly when the map does. -/
theorem preservesAt_inr_comp_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (f : N → M') (x : N) :
    o₂.PreservesAt (o.sum o') (Sum.inr ∘ f) x ↔ o₂.PreservesAt o' f x := by
  constructor
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [← mfderiv_inr_comp (M := M)]; exact hA v, h'⟩
  · rintro ⟨A, hA, h'⟩
    exact ⟨A, fun v ↦ by rw [mfderiv_inr_comp]; exact hA v, h'⟩

/-- The disjoint union of two maps preserves the sum orientations at a point of the left summand
exactly when the left map preserves orientation there. -/
theorem preservesAt_sumMap_inl_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (o₂' : Orientation I₂ N') (f : M → N) (g : M' → N') (x : M) :
    (o.sum o').PreservesAt (o₂.sum o₂') (Sum.map f g) (Sum.inl x) ↔ o.PreservesAt o₂ f x := by
  rw [← preservesAt_comp_inl_iff]
  exact preservesAt_inl_comp_iff o₂ o₂' o f x

/-- The disjoint union of two maps preserves the sum orientations at a point of the right
summand exactly when the right map preserves orientation there. -/
theorem preservesAt_sumMap_inr_iff (o : Orientation I M) (o' : Orientation I M')
    (o₂ : Orientation I₂ N) (o₂' : Orientation I₂ N') (f : M → N) (g : M' → N') (x : M') :
    (o.sum o').PreservesAt (o₂.sum o₂') (Sum.map f g) (Sum.inr x) ↔ o'.PreservesAt o₂' g x := by
  rw [← preservesAt_comp_inr_iff]
  exact preservesAt_inr_comp_iff o₂ o₂' o' g x

end Orientation

end Manifold
