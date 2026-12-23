/-
The generators of the open-closed cobordisms and their standard models.
-/
import Canon.Bordism.OpenClosed.Generators
import Canon.Lemmas.OpenClosedBordism.Equiv

/-!
# The generators and their planar models

The ten generators of the open-closed cobordisms are drawn in the plane. Up to equivalence each of
them is the cobordism with its picture, five of them after they are read backwards.

* `OpenClosedBordism.equiv_disc_iff`, `equiv_pants_iff`, `equiv_halfDisc_iff`, `equiv_merge_iff`,
  `equiv_zipper_iff`: **the generators with one outgoing end.**
* `OpenClosedBordism.equiv_cap_iff`, `equiv_copants_iff`, `equiv_halfDiscCap_iff`,
  `equiv_split_iff`, `equiv_cozipper_iff`: **the generators with one incoming end.**
-/

open scoped Manifold ContDiff
open Set Function Manifold

namespace OpenClosedBordism

variable {X Y : CompactOrientedCurve}

/-- A planar model of a cobordism is one of every equivalent cobordism. -/
theorem Equiv.exists_isPlanarEmbedding {W W' : OpenClosedBordism X Y} (h : W.Equiv W')
    {ι' : W'.carrier → ℂ} (hι : W'.IsPlanarEmbedding ι') :
    ∃ ι : W.carrier → ℂ, W.IsPlanarEmbedding ι ∧ range ι = range ι' ∧
      (∀ x, ι (W.inEnd x) = ι' (W'.inEnd x)) ∧ ∀ y, ι (W.outEnd y) = ι' (W'.outEnd y) := by
  obtain ⟨ψ, ho, hi, hj⟩ := h
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hι
  refine ⟨ι' ∘ ψ, ⟨⟨h₁.comp ψ.injective, h₂.comp ψ.contMDiff, fun J M _ _ f x hf => ?_⟩,
    fun w => (h₄ (ψ w)).comp (ho w) ((h₂ _).mdifferentiableAt (by simp))
      ((ψ.contMDiff w).mdifferentiableAt (by simp))⟩, ψ.surjective.range_comp ι',
    fun x => congrArg ι' (hi x), fun y => congrArg ι' (hj y)⟩
  have := (ψ.symm.contMDiff _).comp x (h₃ J (ψ ∘ f) x hf)
  rwa [← comp_assoc, show ψ.symm ∘ ψ = id from funext ψ.symm_apply_apply] at this

/-- Two cobordisms are equivalent to each other read backwards in either order. -/
theorem equiv_reverse_iff {W : OpenClosedBordism X Y} {W' : OpenClosedBordism Y X} :
    W.Equiv W'.reverse ↔ W.reverse.Equiv W' := by
  have key : ∀ {X Y : CompactOrientedCurve} (W : OpenClosedBordism X Y),
      W.reverse.reverse.Equiv W := fun W =>
    ⟨Diffeomorph.refl _ _ _, by
      change (- -W.orientation).Preserves W.orientation _
      rw [Manifold.Orientation.neg_neg]
      exact Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => rfl, fun _ => rfl⟩
  exact ⟨fun h => h.reverse.trans (key W'), fun h => (key W).symm.trans h.reverse⟩

/-! ### The generators with one outgoing end -/

/-- The disc is the cobordism with the standard disc as planar model. -/
theorem equiv_disc_iff {W : OpenClosedBordism .empty .circle} :
    W.Equiv disc ↔ ∃ ι, IsStandardDisc W ι := by
  obtain ⟨κ, hκ, hr, ho⟩ := Classical.choose_spec exists_isStandardDisc
  constructor
  · intro h
    obtain ⟨ι, hι, hr', -, ho'⟩ := h.exists_isPlanarEmbedding hκ
    exact ⟨ι, hι, hr'.trans hr, fun y => (ho' y).trans (ho y)⟩
  · rintro ⟨ι, hι, hr', ho'⟩
    exact equiv_of_isPlanarEmbedding hι hκ (hr'.trans hr.symm) isEmptyElim fun y =>
      (ho' y).trans (ho y).symm

/-- The pair of pants is the cobordism with the standard pair of pants as planar model. -/
theorem equiv_pants_iff {W : OpenClosedBordism (.sum .circle .circle) .circle} :
    W.Equiv pants ↔ ∃ ι, IsStandardPants W ι := by
  obtain ⟨κ, hκ, hr, hl, hl', ho⟩ := Classical.choose_spec exists_isStandardPants
  constructor
  · intro h
    obtain ⟨ι, hι, hr', hi, ho'⟩ := h.exists_isPlanarEmbedding hκ
    exact ⟨ι, hι, hr'.trans hr, fun x => (hi _).trans (hl x), fun x => (hi _).trans (hl' x),
      fun y => (ho' y).trans (ho y)⟩
  · rintro ⟨ι, hι, hr', hi, hi', ho'⟩
    refine equiv_of_isPlanarEmbedding hι hκ (hr'.trans hr.symm) ?_ fun y =>
      (ho' y).trans (ho y).symm
    rintro (x | x)
    exacts [(hi x).trans (hl x).symm, (hi' x).trans (hl' x).symm]

/-- The half disc is the cobordism with the standard half disc as planar model. -/
theorem equiv_halfDisc_iff {W : OpenClosedBordism .empty .interval} :
    W.Equiv halfDisc ↔ ∃ ι, IsStandardHalfDisc W ι := by
  obtain ⟨κ, hκ, hr, ho⟩ := Classical.choose_spec exists_isStandardHalfDisc
  constructor
  · intro h
    obtain ⟨ι, hι, hr', -, ho'⟩ := h.exists_isPlanarEmbedding hκ
    exact ⟨ι, hι, hr'.trans hr, fun y => (ho' y).trans (ho y)⟩
  · rintro ⟨ι, hι, hr', ho'⟩
    exact equiv_of_isPlanarEmbedding hι hκ (hr'.trans hr.symm) isEmptyElim fun y =>
      (ho' y).trans (ho y).symm

/-- The merging strip is the cobordism with the standard merging strip as planar model. -/
theorem equiv_merge_iff {W : OpenClosedBordism (.sum .interval .interval) .interval} :
    W.Equiv merge ↔ ∃ ι, IsStandardMerge W ι := by
  obtain ⟨κ, hκ, hr, hl, hl', ho⟩ := Classical.choose_spec exists_isStandardMerge
  constructor
  · intro h
    obtain ⟨ι, hι, hr', hi, ho'⟩ := h.exists_isPlanarEmbedding hκ
    exact ⟨ι, hι, hr'.trans hr, fun x => (hi _).trans (hl x), fun x => (hi _).trans (hl' x),
      fun y => (ho' y).trans (ho y)⟩
  · rintro ⟨ι, hι, hr', hi, hi', ho'⟩
    refine equiv_of_isPlanarEmbedding hι hκ (hr'.trans hr.symm) ?_ fun y =>
      (ho' y).trans (ho y).symm
    rintro (x | x)
    exacts [(hi x).trans (hl x).symm, (hi' x).trans (hl' x).symm]

/-- The zipper is the cobordism with the standard zipper as planar model. -/
theorem equiv_zipper_iff {W : OpenClosedBordism .circle .interval} :
    W.Equiv zipper ↔ ∃ ι, IsStandardZipper W ι := by
  obtain ⟨κ, hκ, hr, hl, ho⟩ := Classical.choose_spec exists_isStandardZipper
  constructor
  · intro h
    obtain ⟨ι, hι, hr', hi, ho'⟩ := h.exists_isPlanarEmbedding hκ
    exact ⟨ι, hι, hr'.trans hr, fun x => (hi x).trans (hl x), fun y => (ho' y).trans (ho y)⟩
  · rintro ⟨ι, hι, hr', hi, ho'⟩
    exact equiv_of_isPlanarEmbedding hι hκ (hr'.trans hr.symm)
      (fun x => (hi x).trans (hl x).symm) fun y => (ho' y).trans (ho y).symm

/-! ### The generators with one incoming end -/

/-- Read backwards, the cap has the standard disc as planar model. -/
theorem equiv_cap_iff {W : OpenClosedBordism .circle .empty} :
    W.Equiv cap ↔ ∃ ι, IsStandardDisc W.reverse ι :=
  equiv_reverse_iff.trans equiv_disc_iff

/-- Read backwards, the pair of pants from one circle to two has the standard pair of pants as
planar model. -/
theorem equiv_copants_iff {W : OpenClosedBordism .circle (.sum .circle .circle)} :
    W.Equiv copants ↔ ∃ ι, IsStandardPants W.reverse ι :=
  equiv_reverse_iff.trans equiv_pants_iff

/-- Read backwards, the half disc from the interval has the standard half disc as planar model. -/
theorem equiv_halfDiscCap_iff {W : OpenClosedBordism .interval .empty} :
    W.Equiv halfDiscCap ↔ ∃ ι, IsStandardHalfDisc W.reverse ι :=
  equiv_reverse_iff.trans equiv_halfDisc_iff

/-- Read backwards, the splitting strip has the standard merging strip as planar model. -/
theorem equiv_split_iff {W : OpenClosedBordism .interval (.sum .interval .interval)} :
    W.Equiv split ↔ ∃ ι, IsStandardMerge W.reverse ι :=
  equiv_reverse_iff.trans equiv_merge_iff

/-- Read backwards, the cozipper has the standard zipper as planar model. -/
theorem equiv_cozipper_iff {W : OpenClosedBordism .interval .circle} :
    W.Equiv cozipper ↔ ∃ ι, IsStandardZipper W.reverse ι :=
  equiv_reverse_iff.trans equiv_zipper_iff

end OpenClosedBordism
