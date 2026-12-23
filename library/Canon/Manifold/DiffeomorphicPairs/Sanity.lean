/-
Tests for orientation-preserving diffeomorphism of pairs.
-/
import Canon.Manifold.DiffeomorphicPairs
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Virtual.FlippedPair
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `Manifold.Orientation.DiffeomorphicPairs`

* The relation is reflexive, symmetric and transitive, passes to complements, and for the empty
  subsets and for the whole manifolds it is `Manifold.Orientation.Diffeomorphic`.
* On the real line one point is related to any other.  The set `{0} ∪ [1, 2]` is carried to
  `[-2, -1] ∪ {0}` by `x ↦ -x`, which reverses orientation, and by no orientation-preserving
  diffeomorphism: an increasing map cannot put the point above the segment.
* In the thickened torus, turning over relates two parallel meridians over a longitude to a
  meridian over two parallel longitudes, although the boundary tori are exchanged and the two
  links are not stably equivalent with the lower torus kept below.
-/

namespace Manifold

open scoped Manifold ContDiff
open Set Module

namespace Orientation

section Relation

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''}
  {M M' M'' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' ∞ M'']
  {o : Orientation I M} {o' : Orientation I' M'} {o'' : Orientation I'' M''}
  {A : Set M} {A' : Set M'} {A'' : Set M''}

/-- Every pair is related to itself. -/
theorem DiffeomorphicPairs.refl (o : Orientation I M) (A : Set M) :
    o.DiffeomorphicPairs o A A :=
  ⟨Diffeomorph.refl I M ∞, o.preserves_diffeomorph_refl, image_id A⟩

/-- The relation is symmetric. -/
theorem DiffeomorphicPairs.symm (h : o.DiffeomorphicPairs o' A A') :
    o'.DiffeomorphicPairs o A' A := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨f.symm, hf.diffeomorph_symm, f.symm_image_image A⟩

/-- The relation is transitive. -/
theorem DiffeomorphicPairs.trans (h : o.DiffeomorphicPairs o' A A')
    (h' : o'.DiffeomorphicPairs o'' A' A'') : o.DiffeomorphicPairs o'' A A'' := by
  obtain ⟨f, hf, rfl⟩ := h
  obtain ⟨g, hg, rfl⟩ := h'
  exact ⟨f.trans g, hf.diffeomorph_trans hg, by rw [Diffeomorph.coe_trans, image_comp]⟩

/-- Diffeomorphic pairs have diffeomorphic complements. -/
theorem DiffeomorphicPairs.compl (h : o.DiffeomorphicPairs o' A A') :
    o.DiffeomorphicPairs o' Aᶜ A'ᶜ := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨f, hf, image_compl_eq f.bijective⟩

/-- For empty subsets the relation is oriented diffeomorphism of manifolds. -/
theorem diffeomorphicPairs_empty_iff :
    o.DiffeomorphicPairs o' ∅ ∅ ↔ o.Diffeomorphic o' :=
  ⟨fun ⟨f, hf, _⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨f, hf, image_empty f⟩⟩

/-- For the whole manifolds the relation is oriented diffeomorphism of manifolds. -/
theorem diffeomorphicPairs_univ_iff :
    o.DiffeomorphicPairs o' univ univ ↔ o.Diffeomorphic o' :=
  ⟨fun ⟨f, hf, _⟩ => ⟨f, hf⟩, fun ⟨f, hf⟩ => ⟨f, hf, image_univ_of_surjective f.surjective⟩⟩

/-- An empty subset is only related to an empty one. -/
theorem DiffeomorphicPairs.eq_empty (h : o.DiffeomorphicPairs o' ∅ A') : A' = ∅ := by
  obtain ⟨f, -, rfl⟩ := h
  exact image_empty f

end Relation

section Line

variable (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))

/-- A translation of the line preserves orientation, so any two points are related. -/
theorem diffeomorphicPairs_singleton (a b : ℝ) :
    (ofModel 𝓘(ℝ, ℝ) w).DiffeomorphicPairs (ofModel 𝓘(ℝ, ℝ) w) {a} {b} := by
  refine ⟨⟨Equiv.addRight (b - a), contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const),
    contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)⟩, fun x => ?_, ?_⟩
  · exact preservesAt_ofModel_of_hasDerivAt_pos ((hasDerivAt_id x).add_const _) one_pos w
  · show (fun x : ℝ => x + (b - a)) '' {a} = {b}
    simp

/-- A diffeomorphism of the line which preserves its orientation is increasing. -/
theorem strictMono_of_preserves_ofModel (f : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ)
    (hf : (ofModel 𝓘(ℝ, ℝ) w).Preserves (ofModel 𝓘(ℝ, ℝ) w) f) : StrictMono f := by
  have hd : ∀ (g : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (x : ℝ), HasDerivAt g (deriv g x) x := fun g x =>
    ((contMDiff_iff_contDiff.1 g.contMDiff).differentiable (by simp) x).hasDerivAt
  refine strictMono_of_deriv_pos fun x => ?_
  rcases lt_trichotomy (deriv f x) 0 with hneg | hzero | hpos
  · exact absurd (preservesAt_neg_ofModel_of_hasDerivAt_neg (hd f x) hneg w) (hf x).not_neg
  · have h1 := (hd f.symm (f x)).comp x (hd f x)
    rw [hzero, mul_zero] at h1
    have h2 : (f.symm ∘ f : ℝ → ℝ) = id := funext f.symm_apply_apply
    rw [h2] at h1
    exact absurd (h1.unique (hasDerivAt_id x)) zero_ne_one
  · exact hpos

/-- The point `0` with the segment `[1, 2]` and the segment `[-2, -1]` with the point `0` are
carried to each other by `x ↦ -x`, which reverses orientation, and by no diffeomorphism of the
line which preserves it. -/
theorem not_diffeomorphicPairs_line_mirror :
    (ofModel 𝓘(ℝ, ℝ) w).DiffeomorphicPairs (-ofModel 𝓘(ℝ, ℝ) w) (insert (0 : ℝ) (Icc 1 2))
        (insert (0 : ℝ) (Icc (-2) (-1))) ∧
      ¬ (ofModel 𝓘(ℝ, ℝ) w).DiffeomorphicPairs (ofModel 𝓘(ℝ, ℝ) w) (insert (0 : ℝ) (Icc 1 2))
        (insert (0 : ℝ) (Icc (-2) (-1))) := by
  constructor
  · refine ⟨⟨Equiv.neg ℝ, contMDiff_iff_contDiff.2 contDiff_neg,
      contMDiff_iff_contDiff.2 contDiff_neg⟩, fun x => ?_, ?_⟩
    · exact preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg x) (by norm_num) w
    · show (fun x : ℝ => -x) '' insert (0 : ℝ) (Icc 1 2) = _
      rw [image_insert_eq, image_neg_Icc, neg_zero]
  · rintro ⟨f, hf, himg⟩
    have hm := strictMono_of_preserves_ofModel w f hf
    have hmem : ∀ x, f x ∈ insert (0 : ℝ) (Icc (-2) (-1)) ↔ x ∈ insert (0 : ℝ) (Icc 1 2) := by
      intro x
      rw [← himg]
      exact f.injective.mem_set_image
    obtain ⟨x₀, hx₀⟩ : ∃ x, f x = (-2 : ℝ) := f.surjective _
    obtain ⟨x₁, hx₁⟩ : ∃ x, f x = (-1 : ℝ) := f.surjective _
    obtain ⟨x₂, hx₂⟩ : ∃ x, f x = (0 : ℝ) := f.surjective _
    have hx : x₀ < x₁ ∧ x₁ < x₂ :=
      ⟨hm.lt_iff_lt.1 (by rw [hx₀, hx₁]; norm_num), hm.lt_iff_lt.1 (by rw [hx₁, hx₂]; norm_num)⟩
    have hin : ∀ x ∈ Icc x₀ x₁, x ∈ insert (0 : ℝ) (Icc 1 2) := fun x hx' =>
      (hmem x).1 (.inr ⟨hx₀ ▸ hm.monotone hx'.1, hx₁ ▸ hm.monotone hx'.2⟩)
    have h2 : x₂ ∈ insert (0 : ℝ) (Icc 1 2) := (hmem x₂).1 (.inl hx₂)
    rcases hin x₀ (left_mem_Icc.2 hx.1.le) with h0 | h0
    · rcases hin x₁ (right_mem_Icc.2 hx.1.le) with h1 | h1
      · linarith
      · rcases hin (1 / 2) ⟨by linarith, by linarith [h1.1]⟩ with h | h
        · norm_num at h
        · norm_num at h
    · rcases hin x₁ (right_mem_Icc.2 hx.1.le) with h1 | h1
      · linarith [h0.1]
      · rcases h2 with h2 | h2
        · linarith [h0.1]
        · have h3 : f 0 ∈ insert (0 : ℝ) (Icc (-2) (-1)) := (hmem 0).2 (.inl rfl)
          have h4 : f 0 < f x₀ := hm (by linarith [h0.1])
          rcases h3 with h3 | h3
          · linarith
          · linarith [h3.1]

/-- On the line the empty set is related neither to the line nor to a point. -/
theorem not_diffeomorphicPairs_empty_line :
    ¬ (ofModel 𝓘(ℝ, ℝ) w).DiffeomorphicPairs (ofModel 𝓘(ℝ, ℝ) w) ∅ univ ∧
      ¬ (ofModel 𝓘(ℝ, ℝ) w).DiffeomorphicPairs (ofModel 𝓘(ℝ, ℝ) w) ∅ {0} :=
  ⟨fun h => univ_nonempty.ne_empty h.eq_empty, fun h => singleton_ne_empty 0 h.eq_empty⟩

end Line

section ThickenedTorus

open Virtual Virtual.Witnesses

/-- Turning the thickened torus over relates two parallel meridians over a longitude to a
meridian over two parallel longitudes.  The two links are not stably equivalent by moves which
keep the lower boundary torus below, so the exchange of boundary components is allowed. -/
theorem diffeomorphicPairs_twoMeridians_turnedOver :
    (Surface.torusOrientation.prod (Manifold.Orientation.icc 0 1)).DiffeomorphicPairs
        (Surface.torusOrientation.prod (Manifold.Orientation.icc 0 1))
        twoMeridiansPair.link.carrier flippedMeridiansPair.link.carrier ∧
      ¬ SurfaceLink.StablyEquivalent flippedMeridiansPair twoMeridiansPair :=
  ⟨⟨torusTurnOver, preserves_torusTurnOver, image_carrier_twoMeridiansPair⟩,
    not_stablyEquivalent_flippedMeridiansPair⟩

end ThickenedTorus

end Orientation

end Manifold
