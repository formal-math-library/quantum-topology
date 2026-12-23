/-
Tests for the oriented connected sum of manifolds.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SphereBall
import Canon.Lemmas.Manifold3.ConnectedSum.Hausdorff
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.IrreduciblePrime
import Canon.Lemmas.Riemannian.Elliptisation.SumGroup
import Canon.Lemmas.TopManifold.ConnectedSum.Pieces
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sum
import Canon.Manifold3.Irreducible
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tests for `Manifold3.IsConnectedSum`

* Example.  The sphere is the connected sum of two spheres, for every orientation
  (`isConnectedSum_sphere`, `isConnectedSum_sphere_three`): the two pieces are the complements of
  two antipodal points, the balls are the two stereographic charts, whose transition map is the
  inversion in the unit sphere.
* Properties.  The relation is symmetric in the two summands (`isConnectedSum_symm`), survives
  the reversal of all three orientations (`isConnectedSum_neg`) and orientation preserving
  diffeomorphisms of the sum (`isConnectedSum_of_diffeomorph`).  A sum of compact manifolds is
  compact (`compactSpace_of_isConnectedSum`), a sum of Hausdorff manifolds is Hausdorff
  (`t2Space_of_isConnectedSum`), and a sum of manifolds that stay connected when a point is removed
  is connected (`connectedSpace_of_isConnectedSum`).
* The unit law (`isConnectedSum_sphere_right`, `isConnectedSum_euclidean_sphere_three`): a
  manifold without boundary is the connected sum of itself and a sphere.
* The form with balls removed (`isConnectedSum_ball_form`): in positive dimension the sum is the
  union of the two manifolds minus the open unit balls of the two charts, which keep their
  orientations and meet exactly along the two unit spheres, identified by the two charts.
* Non-examples.  Euclidean space is not a connected sum of two spheres
  (`not_isConnectedSum_sphere_euclidean`), and neither is the disjoint union of two spheres
  (`not_isConnectedSum_sum_sphere_three`).
* Dimension zero, where an orientation is a sign at each point and the two pieces are disjoint.
  The connected sums of a positive and a negative point are the empty manifolds
  (`isConnectedSum_points_iff`).
  Two positive points and one negative point add up to one positive point
  (`isConnectedSum_two_points`) and not to one negative point, in either order of the summands
  (`not_isConnectedSum_two_points_neg`, `not_isConnectedSum_point_two_points_neg`): the pieces
  keep their orientations.  Two positive points and a pair of opposite points do not add up to
  one positive point (`not_isConnectedSum_two_pairs`): the pieces are disjoint.
  Nor do two positive points and a third one (`not_isConnectedSum_two_points_pos`): the removed
  points have opposite signs.
* Existence.  Two oriented manifolds of positive dimension have a connected sum
  (`exists_isConnectedSum`).  For two 3-tori it is a closed 3-manifold which is not irreducible, and
  its fundamental group is a free product (`exists_isConnectedSum_torus`).
* Prime manifolds.  If an irreducible 3-manifold is a connected sum of two connected 3-manifolds,
  then one of the summands is a 3-sphere (`nonempty_homeomorph_sphere_three_of_isIrreducible`): so
  Euclidean 3-space, the 3-sphere and the 3-torus have only the trivial decompositions of the unit
  law (`nonempty_homeomorph_sphere_three_of_isConnectedSum_euclidean`,
  `nonempty_homeomorph_sphere_three_of_isConnectedSum_sphere`,
  `nonempty_homeomorph_sphere_three_of_isConnectedSum_torus`).
-/

namespace Manifold3.ConnectedSumTest

open scoped Manifold ContDiff
open Metric Module Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
  {oP : Manifold.Orientation I P}

/-- The inversion in the unit sphere maps the punctured space to itself. -/
theorem inversion_ne_zero {x : E} (hx : x ≠ 0) : EuclideanGeometry.inversion (0 : E) 1 x ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center'] using hx

/-- The connected sum is symmetric in its two summands: exchange the two balls and reverse the
orientation of the model space. -/
theorem isConnectedSum_symm (h : IsConnectedSum oM oN oP) : IsConnectedSum oN oM oP := by
  obtain ⟨i₁, i₂, U₁, U₂, k₁, k₂, h1, h2, h3, h4, ⟨oE, hp, hr⟩, hU₁, a1, a2, hU₂, b1, b2, a3, b3,
    hcover, hinter, hinv⟩ := h
  have key : ∀ p ∈ U₁ ∩ U₂, ∃ x : E, x ≠ 0 ∧ k₁ p = i₁ x := fun p hp => by
    obtain ⟨x, hx, hxp⟩ : k₁ p ∈ i₁ '' {0}ᶜ := hinter ▸ ⟨p, hp, rfl⟩
    exact ⟨x, hx, hxp.symm⟩
  refine ⟨i₂, i₁, U₂, U₁, k₂, k₁, h3, h4, h1, h2, ⟨-oE, ?_, ?_⟩, hU₂, b1, b2, hU₁, a1, a2, b3, a3,
    (Set.union_comm _ _).trans hcover, ?_, ?_⟩
  · intro y
    have := (hr y).neg
    rwa [Manifold.Orientation.neg_neg, Orientation.neg_ofModel] at this
  · intro x
    have := (hp x).neg
    rwa [Orientation.neg_ofModel] at this
  · rw [Set.inter_comm]
    ext n
    constructor
    · rintro ⟨p, hp', rfl⟩
      obtain ⟨x, hx, hxp⟩ := key p hp'
      exact ⟨_, inversion_ne_zero hx, (hinv p hp' x hxp).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, hp', hpy⟩ : i₁ (EuclideanGeometry.inversion 0 1 y) ∈ k₁ '' (U₁ ∩ U₂) :=
        hinter ▸ ⟨_, inversion_ne_zero hy, rfl⟩
      exact ⟨p, hp', by
        rw [hinv p hp' _ hpy, EuclideanGeometry.inversion_inversion _ one_ne_zero]⟩
  · rintro p ⟨hp₂, hp₁⟩ y hy
    obtain ⟨x, -, hxp⟩ := key p ⟨hp₁, hp₂⟩
    rw [hinv p ⟨hp₁, hp₂⟩ x hxp] at hy
    rw [hxp, ← h4 hy, EuclideanGeometry.inversion_inversion _ one_ne_zero]

/-- Reversing the orientations of both summands reverses the orientation of the sum. -/
theorem isConnectedSum_neg (h : IsConnectedSum oM oN oP) : IsConnectedSum (-oM) (-oN) (-oP) := by
  obtain ⟨i₁, i₂, U₁, U₂, k₁, k₂, h1, h2, h3, h4, ⟨oE, hp, hr⟩, hU₁, a1, a2, hU₂, b1, b2, a3, b3,
    hcover⟩ := h
  refine ⟨i₁, i₂, U₁, U₂, k₁, k₂, h1, h2, h3, h4, ⟨-oE, ?_, ?_⟩, hU₁, a1, a2, hU₂, b1, b2,
    fun p hp => (a3 p hp).neg, fun p hp => (b3 p hp).neg, hcover⟩
  · intro x
    have := (hp x).neg
    rwa [Orientation.neg_ofModel] at this
  · intro y
    have := (hr y).neg
    rwa [Orientation.neg_ofModel] at this

/-- A manifold related to a connected sum by an orientation preserving diffeomorphism is again a
connected sum of the same two manifolds. -/
theorem isConnectedSum_of_diffeomorph {P' : Type*} [TopologicalSpace P'] [ChartedSpace H P']
    [IsManifold I ∞ P'] {oP' : Manifold.Orientation I P'} (h : IsConnectedSum oM oN oP)
    (f : P ≃ₘ^∞⟮I, I⟯ P') (hf : oP.Preserves oP' f) : IsConnectedSum oM oN oP' := by
  obtain ⟨i₁, i₂, U₁, U₂, k₁, k₂, h1, h2, h3, h4, h5, hU₁, a1, a2, hU₂, b1, b2, a3, b3, hcover,
    hinter, hinv⟩ := h
  have hg := f.symm.isLocalDiffeomorph
  have hbij : ∀ U : Set P, Set.BijOn f.symm (f.symm ⁻¹' U) U := fun U =>
    ⟨fun _ h => h, f.symm.injective.injOn,
      fun p hp => ⟨f p, by simpa using hp, f.symm_apply_apply p⟩⟩
  refine ⟨i₁, i₂, f.symm ⁻¹' U₁, f.symm ⁻¹' U₂, k₁ ∘ f.symm, k₂ ∘ f.symm, h1, h2, h3, h4, h5,
    hU₁.preimage f.symm.continuous, fun p => (hg p.1).comp I M (a1 ⟨_, p.2⟩), a2.comp (hbij U₁),
    hU₂.preimage f.symm.continuous, fun p => (hg p.1).comp I N (b1 ⟨_, p.2⟩), b2.comp (hbij U₂),
    fun p hp => (a3 _ hp).comp (hf.diffeomorph_symm p) ((a1 ⟨_, hp⟩).mdifferentiableAt (by simp))
      ((hg p).mdifferentiableAt (by simp)),
    fun p hp => (b3 _ hp).comp (hf.diffeomorph_symm p) ((b1 ⟨_, hp⟩).mdifferentiableAt (by simp))
      ((hg p).mdifferentiableAt (by simp)), ?_, ?_, fun p hp => hinv _ hp⟩
  · rw [← Set.preimage_union, hcover, Set.preimage_univ]
  · rw [← Set.preimage_inter, Set.image_comp, (hbij _).image_eq, hinter]

omit [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] in
/-- Every point of the first piece lies in the first manifold minus the open unit ball of its
chart or in the second manifold minus the open unit ball of its chart. -/
theorem mem_union_image_compl_ball {i₁ : E → M} {i₂ : E → N} {j₁ : M → P} {j₂ : N → P}
    (h4 : Function.Injective i₂)
    (h14 : ∀ x : E, x ≠ 0 → j₁ (i₁ x) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 x)))
    {m : M} (hm : m ≠ i₁ 0) :
    j₁ m ∈ j₁ '' (i₁ '' ball 0 1)ᶜ ∪ j₂ '' (i₂ '' ball 0 1)ᶜ := by
  by_cases hmb : m ∈ i₁ '' ball 0 1
  · obtain ⟨x, hx, rfl⟩ := hmb
    have hx0 : x ≠ 0 := fun h0 => hm (by rw [h0])
    refine Or.inr ⟨i₂ (EuclideanGeometry.inversion 0 1 x), ?_, (h14 x hx0).symm⟩
    rintro ⟨y, hy, hyx⟩
    rw [h4 hyx, mem_ball, EuclideanGeometry.dist_inversion_center] at hy
    rw [mem_ball] at hx
    have hpos : 0 < dist x 0 := dist_pos.2 hx0
    rw [one_pow, div_lt_one hpos] at hy
    linarith
  · exact Or.inl ⟨m, hmb, rfl⟩

/-- A connected sum of two compact manifolds is compact. -/
theorem compactSpace_of_isConnectedSum [CompactSpace M] [CompactSpace N]
    (h : IsConnectedSum oM oN oP) : CompactSpace P := by
  rcases isEmpty_or_nonempty P with hP | hP
  · infer_instance
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, h6, -, h8, -, -, -, h12, -, h14⟩ := h.exists_mapsInto
  have h14' : ∀ y : E, y ≠ 0 → j₂ (i₂ y) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 y)) := by
    intro y hy
    rw [h14 _ (inversion_ne_zero hy), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have hsub₁ : (i₁ '' ball 0 1)ᶜ ⊆ ({i₁ 0}ᶜ : Set M) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hsub₂ : (i₂ '' ball 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set N) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hA : IsCompact (j₁ '' (i₁ '' ball 0 1)ᶜ) :=
    (h1.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
      (h6.contMDiffOn.continuousOn.mono hsub₁)
  have hB : IsCompact (j₂ '' (i₂ '' ball 0 1)ᶜ) :=
    (h3.isOpenMap _ isOpen_ball).isClosed_compl.isCompact.image_of_continuousOn
      (h8.contMDiffOn.continuousOn.mono hsub₂)
  refine ⟨(hA.union hB).of_isClosed_subset isClosed_univ ?_⟩
  rw [← h12]
  rintro p (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
  · exact mem_union_image_compl_ball h4 h14 hm
  · exact (mem_union_image_compl_ball h2 h14' hm).symm

/-- A connected sum of Hausdorff manifolds is Hausdorff: the punctured balls are glued so that their
ends are exchanged. -/
theorem t2Space_of_isConnectedSum [FiniteDimensional ℝ E] [T2Space M] [T2Space N]
    (h : IsConnectedSum oM oN oP) : T2Space P := by
  obtain ⟨i₁, i₂, U₁, U₂, k₁, k₂, h1, -, h3, -, -, hU₁, a1, a2, hU₂, b1, b2, -, -, hcover, hinter,
    hinv⟩ := h
  exact t2Space_of_inversion h1.contMDiff.continuous h3.contMDiff.continuous hU₁
    a1.contMDiffOn.continuousOn a2 hU₂ b1.contMDiffOn.continuousOn b2 hcover hinter hinv

/-- A manifold without the open unit ball of the chart `i`. -/
abbrev withoutBall {M : Type*} (i : E → M) : Set M := (i '' ball 0 1)ᶜ

/-- The form with balls removed: in positive dimension a connected sum is the union of the first
manifold minus the open unit ball of its chart and of the second manifold minus the open unit ball
of its chart; the first chart preserves orientation and the second reverses it, the two pieces are
embedded and keep their orientations, they meet exactly along the images of the unit sphere, and
there the two charts are identified. -/
theorem isConnectedSum_ball_form [Nontrivial E] (h : IsConnectedSum oM oN oP) :
    ∃ (i₁ : E → M) (i₂ : E → N) (j₁ : M → P) (j₂ : N → P),
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₁ ∧ Function.Injective i₁ ∧
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₂ ∧ Function.Injective i₂ ∧
      (∃ oE : Orientation ℝ E (Fin (finrank ℝ E)),
        (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁ ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂) ∧
      Set.InjOn j₁ (withoutBall i₁) ∧ Set.InjOn j₂ (withoutBall i₂) ∧
      (∀ x ∈ withoutBall i₁, oM.PreservesAt oP j₁ x) ∧
      (∀ y ∈ withoutBall i₂, oN.PreservesAt oP j₂ y) ∧
      j₁ '' withoutBall i₁ ∪ j₂ '' withoutBall i₂ = Set.univ ∧
      j₁ '' withoutBall i₁ ∩ j₂ '' withoutBall i₂ = j₁ '' (i₁ '' sphere 0 1) ∧
      ∀ u ∈ sphere (0 : E) 1, j₁ (i₁ u) = j₂ (i₂ u) := by
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, -, h7, -, h9, h10, h11, h12, h13, h14⟩ :=
    isConnectedSum_iff_mapsInto.1 h
  have h14' : ∀ y : E, y ≠ 0 → j₂ (i₂ y) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 y)) := by
    intro y hy
    rw [h14 _ (inversion_ne_zero hy), EuclideanGeometry.inversion_inversion _ one_ne_zero]
  have hsub₁ : (i₁ '' ball 0 1)ᶜ ⊆ ({i₁ 0}ᶜ : Set M) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hsub₂ : (i₂ '' ball 0 1)ᶜ ⊆ ({i₂ 0}ᶜ : Set N) := fun m hm hm0 =>
    hm ⟨0, mem_ball_self one_pos, hm0.symm⟩
  have hsph : ∀ u ∈ sphere (0 : E) 1, j₁ (i₁ u) = j₂ (i₂ u) := by
    intro u hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    have := h14 u hu0
    rwa [EuclideanGeometry.inversion_of_mem_sphere hu] at this
  refine ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h7.mono hsub₁, h9.mono hsub₂,
    fun x hx => h10 x (hsub₁ hx), fun y hy => h11 y (hsub₂ hy), ?_, ?_, hsph⟩
  · refine Set.eq_univ_of_forall fun p => ?_
    have hp : p ∈ j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ := by
      rw [h12]
      exact Set.mem_univ p
    rcases hp with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
    · exact mem_union_image_compl_ball h4 h14 hm
    · exact (mem_union_image_compl_ball h2 h14' hm).symm
  · ext p
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, ⟨m', hm', hmm'⟩⟩
      have hp : j₁ m ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
        ⟨⟨m, hsub₁ hm, rfl⟩, ⟨m', hsub₂ hm', hmm'⟩⟩
      rw [h13] at hp
      obtain ⟨_, ⟨x, hx, rfl⟩, hxm⟩ := hp
      have hxm' : i₁ x = m := h7 (fun h0 => hx (h2 h0)) (hsub₁ hm) hxm
      have hm'x : m' = i₂ (EuclideanGeometry.inversion 0 1 x) :=
        h9 (hsub₂ hm') (fun h0 => inversion_ne_zero hx (h4 h0))
          (by rw [hmm', ← hxm, h14 x hx])
      have hx1 : ¬ dist x 0 < 1 := fun hlt => hm ⟨x, mem_ball.2 hlt, hxm'⟩
      have hx2 : ¬ dist (EuclideanGeometry.inversion 0 1 x) 0 < 1 := fun hlt =>
        hm' ⟨_, mem_ball.2 hlt, hm'x.symm⟩
      have hpos : 0 < dist x 0 := dist_pos.2 hx
      rw [EuclideanGeometry.dist_inversion_center, one_pow, div_lt_one hpos] at hx2
      refine ⟨i₁ x, ⟨x, ?_, rfl⟩, by rw [hxm']⟩
      rw [mem_sphere]
      linarith
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hu1 : dist u 0 = 1 := mem_sphere.1 hu
      refine ⟨⟨i₁ u, ?_, rfl⟩, ⟨i₂ u, ?_, (hsph u hu).symm⟩⟩
      · rintro ⟨y, hy, hyu⟩
        rw [h2 hyu, mem_ball, hu1] at hy
        exact lt_irrefl _ hy
      · rintro ⟨y, hy, hyu⟩
        rw [h4 hyu, mem_ball, hu1] at hy
        exact lt_irrefl _ hy

/-- In positive dimension, a connected sum of two manifolds which stay connected when a point is
removed is connected. -/
theorem connectedSpace_of_isConnectedSum [Nontrivial E] (h : IsConnectedSum oM oN oP)
    (hM : ∀ p : M, IsPreconnected ({p}ᶜ : Set M)) (hN : ∀ q : N, IsPreconnected ({q}ᶜ : Set N)) :
    ConnectedSpace P := by
  obtain ⟨i₁, i₂, j₁, j₂, -, h2, -, h4, -, h6, -, h8, -, -, -, h12, -, h14⟩ :=
    isConnectedSum_iff_mapsInto.1 h
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hA : IsPreconnected (j₁ '' {i₁ 0}ᶜ) := (hM _).image _ h6.contMDiffOn.continuousOn
  have hB : IsPreconnected (j₂ '' {i₂ 0}ᶜ) := (hN _).image _ h8.contMDiffOn.continuousOn
  have hmem₁ : j₁ (i₁ x) ∈ j₁ '' {i₁ 0}ᶜ := ⟨i₁ x, fun h0 => hx (h2 h0), rfl⟩
  have hmem₂ : j₁ (i₁ x) ∈ j₂ '' {i₂ 0}ᶜ :=
    ⟨i₂ (EuclideanGeometry.inversion 0 1 x), fun h0 => inversion_ne_zero hx (h4 h0),
      (h14 x hx).symm⟩
  have hU : IsPreconnected (Set.univ : Set P) := by
    rw [← h12]
    exact hA.union (j₁ (i₁ x)) hmem₁ hmem₂ hB
  have : PreconnectedSpace P := ⟨hU⟩
  exact { toNonempty := ⟨j₁ (i₁ x)⟩ }

/-- The unit law in abstract form.  Let `N` be covered by a chart `κ` of the whole model space
and one more point, the centre of a second chart `i₂` matched with `κ` by the inversion.  Then a
manifold `M` with a ball chart `i₁` is the connected sum of itself and `N`: glue `N` minus the
centre of `i₂`, which is the image of `κ`, into the ball of `M`. -/
theorem isConnectedSum_self_of_charts [Nontrivial E] [FiniteDimensional ℝ E]
    {i₁ : E → M} {i₂ κ : E → N}
    (h1 : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₁) (h2 : Function.Injective i₁)
    (h3 : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ i₂) (h4 : Function.Injective i₂)
    (hκ : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ κ) (hκinj : Function.Injective κ)
    (hrange : Set.range κ = {i₂ 0}ᶜ)
    (hglue : ∀ y : E, y ≠ 0 → i₂ y = κ (EuclideanGeometry.inversion 0 1 y))
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    (hp : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oM i₁)
    (hr : (Orientation.ofModel 𝓘(ℝ, E) oE).Reverses oN i₂) : IsConnectedSum oM oN oM := by
  have hκo : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves oN κ :=
    Orientation.reverses_neg_iff.1
      (Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp) h3 hκ hglue hr)
  have key : ∀ z, (i₁ ∘ Function.invFun κ) (κ z) = i₁ z := fun z =>
    congrArg i₁ (Function.leftInverse_invFun hκinj z)
  have hmem : ∀ z, κ z ∈ ({i₂ 0}ᶜ : Set N) := fun z => by
    rw [← hrange]
    exact ⟨z, rfl⟩
  have hj₂ : IsLocalDiffeomorphOn I I ∞ (i₁ ∘ Function.invFun κ) {i₂ 0}ᶜ := by
    intro y
    obtain ⟨z, hz⟩ : (y : N) ∈ Set.range κ := by
      rw [hrange]
      exact y.2
    rw [← hz]
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (hκ z) (h1 z)
      (Filter.Eventually.of_forall key)
  have hid : IsLocalDiffeomorph I I ∞ (id : M → M) :=
    (Diffeomorph.refl I M ∞).isLocalDiffeomorph
  refine isConnectedSum_of_mapsInto (j₁ := id) (j₂ := i₁ ∘ Function.invFun κ) h1 h2 h3 h4
    ⟨oE, hp, hr⟩ (hid.isLocalDiffeomorphOn _) (Set.injOn_id _) hj₂ ?_
    (fun x _ => Orientation.preservesAt_id oM x) ?_ ?_ ?_ ?_
  · intro y hy y' hy' hyy'
    rw [← hrange] at hy hy'
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨z', rfl⟩ := hy'
    rw [key, key] at hyy'
    rw [h2 hyy']
  · intro y hy
    have hy' : y ∈ Set.range κ := by
      rw [hrange]
      exact hy
    obtain ⟨z, rfl⟩ := hy'
    have hcomp : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt oM
        ((i₁ ∘ Function.invFun κ) ∘ κ) z := by
      have : (i₁ ∘ Function.invFun κ) ∘ κ = i₁ := funext key
      rw [this]
      exact hp z
    exact Orientation.PreservesAt.of_comp_right (hκo z) hcomp
      ((hj₂ ⟨κ z, hmem z⟩).mdifferentiableAt (by simp)) ((hκ z).mdifferentiableAt (by simp))
  · refine Set.eq_univ_of_forall fun x => ?_
    by_cases hx : x = i₁ 0
    · exact Or.inr ⟨κ 0, hmem 0, by rw [key, hx]⟩
    · exact Or.inl ⟨x, hx, rfl⟩
  · rw [Set.image_id, Set.image_id]
    ext x
    constructor
    · rintro ⟨hx, y, hy, rfl⟩
      rw [← hrange] at hy
      obtain ⟨z, rfl⟩ := hy
      rw [key] at hx ⊢
      exact ⟨z, fun hz => hx (by rw [Set.mem_singleton_iff.1 hz]; exact Set.mem_singleton _), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨fun h => hz (h2 h), κ z, hmem z, key z⟩
  · intro x hx
    have hx' := inversion_ne_zero hx
    rw [hglue _ hx', EuclideanGeometry.inversion_inversion _ one_ne_zero, key]
    rfl

end General

section Sphere

/-- Euclidean space of positive dimension is not reduced to a point. -/
theorem nontrivial_euclideanSpace (n : ℕ) [NeZero n] : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))

/-- The sphere of dimension `n ≥ 1` is the connected sum of two copies of itself, for each of its
orientations: remove two antipodal points and glue the two stereographic charts by the
inversion. -/
theorem isConnectedSum_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    [NeZero n] [Fact (finrank ℝ E = n + 1)]
    (o : Manifold.Orientation (𝓡 n) (sphere (0 : E) 1)) : IsConnectedSum o o o := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [(Fact.out : finrank ℝ E = n + 1)]; exact Nat.succ_pos n)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
  let v : sphere (0 : E) 1 := ⟨v₀, hv₀⟩
  obtain ⟨oE, hoE⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (isLocalDiffeomorph_sphereBall (n := n) v) o
  have hrev : (Orientation.ofModel (𝓡 n) oE).Reverses o (sphereBall' (n := n) v) :=
    Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp)
      (isLocalDiffeomorph_sphereBall v) (isLocalDiffeomorph_sphereBall' v)
      (fun x hx => sphereBall_eq_sphereBall'_inversion v hx) hoE
  have hid : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (id : sphere (0 : E) 1 → sphere (0 : E) 1) :=
    (Diffeomorph.refl (𝓡 n) (sphere (0 : E) 1) ∞).isLocalDiffeomorph
  refine isConnectedSum_of_mapsInto (j₁ := id) (j₂ := id) (isLocalDiffeomorph_sphereBall v)
    (injective_sphereBall v) (isLocalDiffeomorph_sphereBall' v) (injective_sphereBall' v)
    ⟨oE, hoE, hrev⟩ (hid.isLocalDiffeomorphOn _) (Set.injOn_id _) (hid.isLocalDiffeomorphOn _)
    (Set.injOn_id _) (fun x _ => Orientation.preservesAt_id o x)
    (fun x _ => Orientation.preservesAt_id o x) ?_ ?_ fun x hx =>
      sphereBall_eq_sphereBall'_inversion v hx
  · rw [Set.image_id, Set.image_id]
    exact compl_sphereBall_zero_union v
  · rw [Set.image_id, Set.image_id, Set.image_id]
    exact compl_sphereBall_zero_inter v

/-- The 3-sphere is the connected sum of two 3-spheres, for each of its orientations. -/
theorem isConnectedSum_sphere_three
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsConnectedSum o o o := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact isConnectedSum_sphere o

/-- Euclidean 3-space is not a connected sum of two 3-spheres, whatever the orientations: a sum
of compact manifolds is compact. -/
theorem not_isConnectedSum_sphere_euclidean
    (o o' : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsConnectedSum o o' oE := by
  intro h
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := nontrivial_euclideanSpace 3
  have hc : CompactSpace (EuclideanSpace ℝ (Fin 3)) := compactSpace_of_isConnectedSum h
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin 3))).noncompact_univ
    hc.isCompact_univ

/-- The disjoint union of two 3-spheres is not a connected sum of two 3-spheres: a connected sum
of spheres is connected. -/
theorem not_isConnectedSum_sum_sphere_three
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsConnectedSum o o (Manifold.Orientation.sum o o) := by
  intro h
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := nontrivial_euclideanSpace 3
  have hconn := connectedSpace_of_isConnectedSum h
    (fun p => (isConnected_compl_singleton_sphere 3 p).isPreconnected)
    (fun p => (isConnected_compl_singleton_sphere 3 p).isPreconnected)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 4)))
    (r := 1)).2 zero_le_one
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨v₀, hv₀⟩
  have hcl : IsClopen (Set.range (Sum.inl : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    isClopen_range_inl
  rcases isClopen_iff.1 hcl with h0 | h1
  · have hmem : (Sum.inl v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Set.range Sum.inl := ⟨v, rfl⟩
    rw [h0] at hmem
    exact hmem
  · have : (Sum.inr v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ Set.range Sum.inl := by
      rw [h1]
      exact Set.mem_univ _
    obtain ⟨w, hw⟩ := this
    exact Sum.inl_ne_inr hw

/-- The unit law: every oriented smooth manifold without boundary, of dimension `n ≥ 1`, is the
connected sum of itself and the sphere of dimension `n`, whichever orientation the sphere is
given. -/
theorem isConnectedSum_sphere_right {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [Nonempty M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = n + 1)]
    (oM : Manifold.Orientation (𝓡 n) M) (oS : Manifold.Orientation (𝓡 n) (sphere (0 : E) 1)) :
    IsConnectedSum oM oS oM := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [(Fact.out : finrank ℝ E = n + 1)]; exact Nat.succ_pos n)
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨i₁, h1, h2, -⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin n)) x₀
  obtain ⟨oE, hp⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp) h1 oM
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
  let v : sphere (0 : E) 1 := ⟨v₀, hv₀⟩
  have hglue : ∀ y : EuclideanSpace ℝ (Fin n), y ≠ 0 →
      sphereBall' (n := n) v y = sphereBall v (EuclideanGeometry.inversion 0 1 y) := by
    intro y hy
    rw [sphereBall_eq_sphereBall'_inversion v (inversion_ne_zero hy),
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
  obtain ⟨oE', hoE'⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (isLocalDiffeomorph_sphereBall (n := n) v) oS
  rcases _root_.Orientation.eq_or_eq_neg oE' oE (by simp) with h | h
  · rw [h] at hoE'
    have hrev : (Orientation.ofModel (𝓡 n) oE).Reverses oS (sphereBall' (n := n) v) :=
      Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp)
        (isLocalDiffeomorph_sphereBall v) (isLocalDiffeomorph_sphereBall' v)
        (fun x hx => sphereBall_eq_sphereBall'_inversion v hx) hoE'
    refine isConnectedSum_self_of_charts h1 h2 (isLocalDiffeomorph_sphereBall' v)
      (injective_sphereBall' v) (isLocalDiffeomorph_sphereBall v) (injective_sphereBall v) ?_
      hglue hp hrev
    rw [sphereBall'_zero, range_sphereBall]
  · rw [h, ← Orientation.neg_ofModel] at hoE'
    have hrev : (Orientation.ofModel (𝓡 n) oE).Reverses oS (sphereBall (n := n) v) :=
      Orientation.neg_preserves_iff.1 hoE'
    refine isConnectedSum_self_of_charts h1 h2 (isLocalDiffeomorph_sphereBall v)
      (injective_sphereBall v) (isLocalDiffeomorph_sphereBall' v) (injective_sphereBall' v) ?_
      (fun y hy => sphereBall_eq_sphereBall'_inversion v hy) hp hrev
    rw [sphereBall_zero, range_sphereBall']

/-- Euclidean 3-space is the connected sum of itself and a 3-sphere. -/
theorem isConnectedSum_euclidean_sphere_three
    (oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsConnectedSum oE o oE := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact isConnectedSum_sphere_right oE o

end Sphere

section DimensionZero

/-- The connected sums of a positive and a negative point are the empty manifolds: the two balls are
the two points, and nothing is left when they are removed. -/
theorem isConnectedSum_points_iff {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) P] [IsManifold (𝓡 0) ∞ P]
    (oP : Manifold.Orientation (𝓡 0) P) :
    IsConnectedSum (Orientation.euclidean 0) (-Orientation.euclidean 0) oP ↔ IsEmpty P := by
  have h0 : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have hid : IsLocalDiffeomorph (𝓡 0) (𝓡 0) ∞ (id : EuclideanSpace ℝ (Fin 0) → _) :=
    (Diffeomorph.refl (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞).isLocalDiffeomorph
  have hempty : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => hy (Subsingleton.elim y 0)
  constructor
  · rintro ⟨i₁, i₂, U₁, U₂, k₁, k₂, -, -, -, -, -, -, -, a2, -, -, b2, -, -, hcover, -⟩
    refine ⟨fun p => ?_⟩
    rcases hcover.symm ▸ Set.mem_univ p with hp | hp
    · exact a2.mapsTo hp (Subsingleton.elim _ _)
    · exact b2.mapsTo hp (Subsingleton.elim _ _)
  · intro hP
    refine ⟨id, id, ∅, ∅, isEmptyElim, isEmptyElim, hid, Function.injective_id, hid,
      Function.injective_id, ⟨(Orientation.euclidean 0).toFun 0,
        fun x => Orientation.preservesAt_of_finrank_eq_zero h0 ?_,
        fun x => Orientation.preservesAt_of_finrank_eq_zero h0 ?_⟩, isOpen_empty,
      fun p => p.2.elim, ?_, isOpen_empty, fun p => p.2.elim, ?_, isEmptyElim, isEmptyElim,
      Subsingleton.elim _ _, ?_, isEmptyElim⟩
    · rfl
    · exact (neg_neg ((Orientation.euclidean 0).toFun x)).symm
    · exact Set.bijOn_empty_iff_right.2 hempty
    · exact Set.bijOn_empty_iff_right.2 hempty
    · rw [hempty, Set.inter_empty, Set.image_empty, Set.image_empty]

/-- Two positive points and one negative point add up to one positive point.  Here the dimension
is zero and an orientation is a sign at each point: remove the first positive point and the
negative point; the second positive point stays, with its sign. -/
theorem isConnectedSum_two_points :
    IsConnectedSum ((Orientation.euclidean 0).sum (Orientation.euclidean 0))
      (-Orientation.euclidean 0) (Orientation.euclidean 0) := by
  have h0 : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have hid : IsLocalDiffeomorph (𝓡 0) (𝓡 0) ∞ (id : EuclideanSpace ℝ (Fin 0) → _) :=
    (Diffeomorph.refl (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞).isLocalDiffeomorph
  have hempty : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy => hy (Subsingleton.elim y 0)
  refine ⟨Sum.inl, id, Set.univ, ∅, Sum.inr, id, fun x => isLocalDiffeomorphAt_inl x,
    Sum.inl_injective, hid, Function.injective_id, ?_, isOpen_univ,
    fun x => isLocalDiffeomorphAt_inr x.1, ?_, isOpen_empty, fun p => p.2.elim, ?_, ?_,
    fun p hp => hp.elim, Set.union_empty _, ?_, fun p hp => hp.2.elim⟩
  · refine ⟨_, Orientation.preserves_inl (Orientation.euclidean 0) (Orientation.euclidean 0),
      fun x => Orientation.preservesAt_of_finrank_eq_zero h0 ?_⟩
    exact (neg_neg ((Orientation.euclidean 0).toFun x)).symm
  · refine ⟨fun p _ => Sum.inr_ne_inl, Sum.inr_injective.injOn, ?_⟩
    rintro (x | y) hx
    · exact absurd (congrArg Sum.inl (Subsingleton.elim x 0)) hx
    · exact ⟨y, Set.mem_univ _, rfl⟩
  · exact Set.bijOn_empty_iff_right.2 hempty
  · exact fun p _ => Orientation.preservesAt_of_finrank_eq_zero h0 rfl
  · rw [hempty, Set.inter_empty, Set.image_empty, Set.image_empty]

/-- Two positive points and one negative point do not add up to one negative point: the point
of the first summand that is not removed keeps its sign in a connected sum. -/
theorem not_isConnectedSum_two_points_neg :
    ¬ IsConnectedSum ((Orientation.euclidean 0).sum (Orientation.euclidean 0))
      (-Orientation.euclidean 0) (-Orientation.euclidean 0) := by
  intro h
  obtain ⟨i₁, i₂, j₁, j₂, -, -, -, -, -, -, -, -, -, h10, -⟩ := h.exists_mapsInto
  have h0 : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have key : ∀ x : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0), x ≠ i₁ 0 → False := by
    intro x hx
    have h := Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero h0 (h10 x hx)
    rcases x with x | x
    · exact Module.Ray.ne_neg_self _ h
    · exact Module.Ray.ne_neg_self _ h
  rcases h : i₁ 0 with a | a
  · exact key (Sum.inr 0) (by rw [h]; exact Sum.inr_ne_inl)
  · exact key (Sum.inl 0) (by rw [h]; exact Sum.inl_ne_inr)

/-- The same with the summands exchanged: one negative point and two positive points do not add
up to one negative point, since the point of the second summand that is not removed keeps its
sign as well. -/
theorem not_isConnectedSum_point_two_points_neg :
    ¬ IsConnectedSum (-Orientation.euclidean 0)
      ((Orientation.euclidean 0).sum (Orientation.euclidean 0)) (-Orientation.euclidean 0) := by
  intro h
  obtain ⟨i₁, i₂, j₁, j₂, -, -, -, -, -, -, -, -, -, -, h11, -⟩ := h.exists_mapsInto
  have h0 : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have key : ∀ y : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0), y ≠ i₂ 0 → False := by
    intro y hy
    have h := Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero h0 (h11 y hy)
    rcases y with y | y
    · exact Module.Ray.ne_neg_self _ h
    · exact Module.Ray.ne_neg_self _ h
  rcases h : i₂ 0 with a | a
  · exact key (Sum.inr 0) (by rw [h]; exact Sum.inr_ne_inl)
  · exact key (Sum.inl 0) (by rw [h]; exact Sum.inl_ne_inr)

/-- Three positive points and one negative point do not add up to a single positive point: the
two points of the first summand that are not removed stay two points of the sum. -/
theorem not_isConnectedSum_three_points :
    ¬ IsConnectedSum
      ((Orientation.euclidean 0).sum ((Orientation.euclidean 0).sum (Orientation.euclidean 0)))
      (-Orientation.euclidean 0) (Orientation.euclidean 0) := by
  intro h
  obtain ⟨i₁, i₂, j₁, j₂, -, -, -, -, -, -, h7, -⟩ := h.exists_mapsInto
  have key : ∀ x y, x ≠ i₁ 0 → y ≠ i₁ 0 → x = y :=
    fun x y hx hy => h7 hx hy (Subsingleton.elim _ _)
  rcases h : i₁ 0 with a | a | a
  · simpa using key (Sum.inr (Sum.inl 0)) (Sum.inr (Sum.inr 0)) (by simp [h]) (by simp [h])
  · simpa using key (Sum.inl 0) (Sum.inr (Sum.inr 0)) (by simp [h]) (by simp [h])
  · simpa using key (Sum.inl 0) (Sum.inr (Sum.inl 0)) (by simp [h]) (by simp [h])

/-- Two positive points and a pair of opposite points do not add up to one positive point: the
point that stays in the first summand and the one that stays in the second are two points of
the sum, since outside the removed balls the pieces do not meet. -/
theorem not_isConnectedSum_two_pairs :
    ¬ IsConnectedSum ((Orientation.euclidean 0).sum (Orientation.euclidean 0))
      ((Orientation.euclidean 0).sum (-Orientation.euclidean 0)) (Orientation.euclidean 0) := by
  intro h
  obtain ⟨i₁, i₂, j₁, j₂, -, -, -, -, -, -, -, -, -, -, -, -, h13, -⟩ := h.exists_mapsInto
  have : Nontrivial (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) :=
    ⟨Sum.inl 0, Sum.inr 0, Sum.inl_ne_inr⟩
  obtain ⟨x, hx⟩ := exists_ne (i₁ 0)
  obtain ⟨y, hy⟩ := exists_ne (i₂ 0)
  have h : j₁ x ∈ j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ :=
    ⟨⟨x, hx, rfl⟩, ⟨y, hy, Subsingleton.elim _ _⟩⟩
  rw [h13] at h
  obtain ⟨-, ⟨z, hz, -⟩, -⟩ := h
  exact hz (Subsingleton.elim z 0)

/-- Two positive points and a third positive point do not add up to one positive point: the two
removed points have opposite signs, as one chart preserves the orientation and the other reverses
it. -/
theorem not_isConnectedSum_two_points_pos :
    ¬ IsConnectedSum ((Orientation.euclidean 0).sum (Orientation.euclidean 0))
      (Orientation.euclidean 0) (Orientation.euclidean 0) := by
  rintro ⟨i₁, i₂, -, -, -, -, -, -, -, -, ⟨oE, hp, hr⟩, -⟩
  have h0 : finrank ℝ (EuclideanSpace ℝ (Fin 0)) = 0 := finrank_euclideanSpace_fin
  have h1 := Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero h0 (hp 0)
  have h2 := Orientation.toFun_eq_of_preservesAt_of_finrank_eq_zero h0 (hr 0)
  have h := h1.symm.trans h2
  rcases hi : i₁ 0 with a | a <;> rw [hi] at h <;> exact Module.Ray.ne_neg_self _ h

end DimensionZero

section Prime

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {oM : Manifold.Orientation I M} {oN : Manifold.Orientation I N}
  {oP : Manifold.Orientation I P}

/-- Irreducible 3-manifolds are prime: if a Hausdorff 3-manifold in which every bicollared
2-sphere bounds a ball is a connected sum of two connected Hausdorff 3-manifolds, then one of the
two summands is homeomorphic to the 3-sphere. -/
theorem nonempty_homeomorph_sphere_three_of_isIrreducible [T2Space M] [T2Space N] [T2Space P]
    [ConnectedSpace M] [ConnectedSpace N] (hP : IsIrreducible P) (h : IsConnectedSum oM oN oP) :
    Nonempty (M ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) ∨
      Nonempty (N ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) := by
  have e : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 = {x | ‖x‖ = 1} := by
    ext x
    simp
  obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, -, h6, h7, h8, h9, -, -, h12, h13, h14⟩ :=
    isConnectedSum_iff_mapsInto.1 h
  rcases nonempty_homeomorph_sphere_of_sum hP
      (h1.isLocalHomeomorph.isOpenEmbedding_of_injective h2)
      (h3.isLocalHomeomorph.isOpenEmbedding_of_injective h4) h6.isLocalHomeomorphOn h7
      h8.isLocalHomeomorphOn h9 h12 h13 h14 with hg | hg
  · exact Or.inl (hg.map fun g => g.trans (Homeomorph.setCongr e))
  · exact Or.inr (hg.map fun g => g.trans (Homeomorph.setCongr e))

/-- The 3-torus is prime: if a 3-manifold homeomorphic to `S¹ × S¹ × S¹` is a connected sum of
two connected Hausdorff 3-manifolds, then one of the two summands is homeomorphic to the
3-sphere. -/
theorem nonempty_homeomorph_sphere_three_of_isConnectedSum_torus [T2Space M] [T2Space N]
    [ConnectedSpace M] [ConnectedSpace N] (e : P ≃ₜ (Circle × Circle) × Circle)
    (h : IsConnectedSum oM oN oP) :
    Nonempty (M ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) ∨
      Nonempty (N ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) := by
  have : T2Space P := e.symm.t2Space
  exact nonempty_homeomorph_sphere_three_of_isIrreducible
    (forall_bicollar_exists_ball_of_homeomorph e.symm fun _ hc =>
      exists_ball_of_bicollar_torus3 hc) h

end Prime

section PrimeEuclidean

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}

/-- Euclidean 3-space is prime: if it is a connected sum of two connected Hausdorff 3-manifolds,
then one of the two summands is homeomorphic to the 3-sphere. -/
theorem nonempty_homeomorph_sphere_three_of_isConnectedSum_euclidean [T2Space M] [T2Space N]
    [ConnectedSpace M] [ConnectedSpace N]
    {oE : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : IsConnectedSum oM oN oE) :
    Nonempty (M ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) ∨
      Nonempty (N ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) :=
  nonempty_homeomorph_sphere_three_of_isIrreducible
    (fun _ hc => exists_ball_of_bicollar_euclidean hc) h

/-- The 3-sphere is prime: if it is a connected sum of two connected Hausdorff 3-manifolds, then
one of the two summands is homeomorphic to the 3-sphere. -/
theorem nonempty_homeomorph_sphere_three_of_isConnectedSum_sphere [T2Space M] [T2Space N]
    [ConnectedSpace M] [ConnectedSpace N]
    {oS : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsConnectedSum oM oN oS) :
    Nonempty (M ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) ∨
      Nonempty (N ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) :=
  nonempty_homeomorph_sphere_three_of_isIrreducible
    (fun _ hc => exists_ball_of_bicollar_sphere hc) h

end PrimeEuclidean

section Existence

variable {n : ℕ} {M N : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]

/-- The orientations of the model space. -/
abbrev ModelOrientation (n : ℕ) : Type :=
  _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))

/-- Every point of an oriented manifold of positive dimension is the centre of a ball which
preserves a given orientation of the model. -/
theorem exists_ballChart_preserves [NeZero n] (o : Orientation (𝓡 n) M) (x : M)
    (oE : ModelOrientation n) :
    ∃ i : EuclideanSpace ℝ (Fin n) → M, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ i ∧
      Function.Injective i ∧ i 0 = x ∧ (Orientation.ofModel (𝓡 n) oE).Preserves o i := by
  obtain ⟨i, hi, hi', hx⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin n)) x
  obtain ⟨w, hw⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp) hi o
  obtain ⟨A, hA⟩ := Orientation.exists_linearEquiv_map_eq
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n)) oE w
  let A' := A.toContinuousLinearEquiv
  have hA' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ A' := A'.toDiffeomorph.isLocalDiffeomorph
  have h := Orientation.preserves_ofModel_continuousLinearEquiv A' oE
  rw [show _root_.Orientation.map _ A'.toLinearEquiv oE = w from hA] at h
  exact ⟨i ∘ A', fun x => IsLocalDiffeomorphAt.comp _ _ (hA' x) (hi _), hi'.comp A'.injective,
    (congrArg i (map_zero A')).trans hx, fun x => (hw _).comp (h x)
      ((hi _).mdifferentiableAt (by simp)) ((hA' x).mdifferentiableAt (by simp))⟩

/-- The inversion in the unit sphere of the model space. -/
noncomputable abbrev unitInversion : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  EuclideanGeometry.inversion 0 1

/-- The inversion is a local diffeomorphism away from the centre. -/
private theorem isLocalDiffeomorphAt_unitInversion (v : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (unitInversion (n := n)) v := by
  let ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := EuclideanGeometry.inversion 0 1
  have hι : ∀ x, ι (ι x) = x := EuclideanGeometry.inversion_inversion _ one_ne_zero
  have hιs : ContDiffOn ℝ ∞ ι {0}ᶜ :=
    ContDiffOn.inversion (c := fun _ => 0) (R := fun _ => 1) (x := id) contDiffOn_const
      contDiffOn_const contDiffOn_id fun _ h => h
  exact ⟨⟨⟨ι, ι, {0}ᶜ, {0}ᶜ, fun _ h => inversion_ne_zero h,
    fun _ h => inversion_ne_zero h, fun x _ => hι x, fun x _ => hι x⟩, isOpen_compl_singleton,
    isOpen_compl_singleton, hιs.contMDiffOn, hιs.contMDiffOn⟩, hv, fun _ _ => rfl⟩

/-- The inversion matches two punctured balls, one preserving and one reversing orientation, by an
injective local diffeomorphism which preserves orientation. -/
theorem exists_ballMatch {oM : Orientation (𝓡 n) M} {oN : Orientation (𝓡 n) N}
    {oE : ModelOrientation n} {a : EuclideanSpace ℝ (Fin n) → M}
    {b : EuclideanSpace ℝ (Fin n) → N}
    (had : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ a) (hai : Function.Injective a)
    (hao : (Orientation.ofModel (𝓡 n) oE).Preserves oM a)
    (hbd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b) (hbi : Function.Injective b)
    (hbo : (Orientation.ofModel (𝓡 n) oE).Reverses oN b)
    (A : TopologicalSpace.Opens M) (hA : (A : Set M) = {a 0}ᶜ)
    (B : TopologicalSpace.Opens N) (hB : (B : Set N) = {b 0}ᶜ)
    (U : TopologicalSpace.Opens B) (hU : (U : Set B) = Subtype.val ⁻¹' Set.range b) :
    ∃ σ : U → A, Function.Injective σ ∧ IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ σ ∧
      ((oN.restrictOpens B).restrictOpens U).Preserves (oM.restrictOpens A) σ ∧
      ∀ (x : U) v, (x : N) = b v → (σ x : M) = a (unitInversion v) := by
  let ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := EuclideanGeometry.inversion 0 1
  have hι : ∀ x, ι (ι x) = x := EuclideanGeometry.inversion_inversion _ one_ne_zero
  have hιd : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ ι v :=
    isLocalDiffeomorphAt_unitInversion
  let R : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  -- the punctured balls
  obtain ⟨α, hα⟩ : ∃ α : R → A, ∀ v, (α v : M) = a (ι v) :=
    ⟨fun v => ⟨a (ι v), hA.ge fun h => inversion_ne_zero v.2 (hai h)⟩, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : R → U, ∀ v, (β v : N) = b v :=
    ⟨fun v => ⟨⟨b v, hB.ge fun h => v.2 (hbi h)⟩, hU.ge (Set.mem_range_self _)⟩, fun _ => rfl⟩
  have hαd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ α := fun v =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val A (α v)) (by
        rw [show Subtype.val ∘ α = (a ∘ ι) ∘ Subtype.val from funext hα]
        exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val R v)
          (IsLocalDiffeomorphAt.comp _ _ (hιd v v.2) (had _)))
  have hβd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ β := fun v =>
    isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val U (β v))
      (isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
        (isLocalDiffeomorph_subtype_val B _) (by
          rw [show Subtype.val ∘ Subtype.val ∘ β = b ∘ Subtype.val from funext hβ]
          exact IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val R v) (hbd _)))
  have hβb : Function.Bijective β := by
    refine ⟨fun v w h => Subtype.ext (hbi ?_), fun x => ?_⟩
    · rw [← hβ, ← hβ, h]
    · obtain ⟨v, hv⟩ := hU.le x.2
      exact ⟨⟨v, fun h => hB.le x.1.2 (hv.symm.trans (congrArg b h))⟩,
        Subtype.ext (Subtype.ext ((hβ _).trans hv))⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : U → A, ∀ v, σ (β v) = α v :=
    ⟨α ∘ (Equiv.ofBijective β hβb).symm,
      fun v => congrArg α (Equiv.ofBijective_symm_apply_apply β hβb v)⟩
  have hσd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ σ := fun x => by
    obtain ⟨v, rfl⟩ := hβb.2 x
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (hβd v) (hαd v) (.of_forall hσ)
  refine ⟨σ, fun x y h => ?_, hσd, fun x => ?_, fun x v hv => ?_⟩
  · obtain ⟨v, rfl⟩ := hβb.2 x
    obtain ⟨w, rfl⟩ := hβb.2 y
    rw [hσ, hσ] at h
    have h' : ι v = ι w := hai (by rw [← hα, ← hα, h])
    rw [show v = w from Subtype.ext (by rw [← hι v, h', hι])]
  · obtain ⟨v, rfl⟩ := hβb.2 x
    have hd {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
        [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] {f : X → Y} {x : X}
        (h : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f x) : MDifferentiableAt (𝓡 n) (𝓡 n) f x :=
      h.mdifferentiableAt (by simp)
    have hvR := hd (isLocalDiffeomorph_subtype_val R v)
    have hw := Orientation.restrictOpens_preserves (-Orientation.ofModel (𝓡 n) oE) R v
    have h₁ : ((-Orientation.ofModel (𝓡 n) oE).restrictOpens R).PreservesAt
        (oM.restrictOpens A) α v := by
      refine Orientation.PreservesAt.of_comp_left (oM.restrictOpens_preserves A (α v)) ?_
        (hd (isLocalDiffeomorph_subtype_val A _)) (hd (hαd v))
      rw [show Subtype.val ∘ α = (a ∘ ι) ∘ Subtype.val from funext hα]
      exact Orientation.PreservesAt.comp
        (Orientation.preservesAt_neg_left_iff.2 ((hao _).comp_inversion v.2 (hd (had _)))) hw
        ((hd (had _)).comp _ (mdifferentiableAt_inversion v.2)) hvR
    have h₂ : ((-Orientation.ofModel (𝓡 n) oE).restrictOpens R).PreservesAt
        ((oN.restrictOpens B).restrictOpens U) β v := by
      refine Orientation.PreservesAt.of_comp_left
        (Orientation.restrictOpens_preserves _ U (β v)) ?_
        (hd (isLocalDiffeomorph_subtype_val U _)) (hd (hβd v))
      refine Orientation.PreservesAt.of_comp_left (oN.restrictOpens_preserves B _) ?_
        (hd (isLocalDiffeomorph_subtype_val B _))
        ((hd (isLocalDiffeomorph_subtype_val U _)).comp _ (hd (hβd v)))
      rw [show Subtype.val ∘ Subtype.val ∘ β = b ∘ Subtype.val from funext hβ]
      exact Orientation.PreservesAt.comp (Orientation.preservesAt_neg_left_iff.2 (hbo _)) hw
        (hd (hbd _)) hvR
    exact h₂.of_comp_right (by rw [show σ ∘ β = α from funext hσ]; exact h₁) (hd (hσd _))
      (hd (hβd v))
  · obtain ⟨w, rfl⟩ := hβb.2 x
    rw [hσ, hα, hbi ((hβ w).symm.trans hv)]

/-- **Existence.**  Two oriented Hausdorff manifolds of positive dimension have a connected sum,
which is Hausdorff. -/
theorem exists_isConnectedSum [NeZero n] [T2Space M] [T2Space N] [Nonempty M] [Nonempty N]
    (oM : Orientation (𝓡 n) M) (oN : Orientation (𝓡 n) N) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) P)
      (_ : IsManifold (𝓡 n) ∞ P) (_ : T2Space P) (oP : Orientation (𝓡 n) P),
      IsConnectedSum oM oN oP := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  let ι : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := EuclideanGeometry.inversion 0 1
  have hι : ∀ x, ι (ι x) = x := EuclideanGeometry.inversion_inversion _ one_ne_zero
  let oE := (Orientation.euclidean n).toFun 0
  obtain ⟨a, had, hai, -, hao⟩ := exists_ballChart_preserves oM (Classical.arbitrary M) oE
  obtain ⟨b, hbd, hbi, -, hbo⟩ := exists_ballChart_preserves (-oN) (Classical.arbitrary N) oE
  let A : TopologicalSpace.Opens M := ⟨{a 0}ᶜ, isOpen_compl_singleton⟩
  let B : TopologicalSpace.Opens N := ⟨{b 0}ᶜ, isOpen_compl_singleton⟩
  let U : TopologicalSpace.Opens B :=
    ⟨Subtype.val ⁻¹' Set.range b, hbd.isOpen_range.preimage continuous_subtype_val⟩
  obtain ⟨σ, hσi, hσd, hσo, hσ⟩ := exists_ballMatch had hai hao hbd hbi hbo A rfl B rfl U rfl
  have hb0 : ∀ v, v ≠ 0 → b v ∈ B := fun v hv h => hv (hbi h)
  have hσ' : ∀ v hv, (σ ⟨⟨b v, hb0 v hv⟩, v, rfl⟩ : M) = a (ι v) := fun v _ => hσ _ v rfl
  have hclA : IsClosed (a '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image had.contMDiff.continuous).isClosed
  have hclB : IsClosed (b '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hbd.contMDiff.continuous).isClosed
  have hsep : ∀ (x : A) (y : B), x ∉ Set.range σ → y ∉ U → ∃ (P : Set A) (Q : Set B),
      IsOpen P ∧ IsOpen Q ∧ x ∈ P ∧ y ∈ Q ∧ ∀ z : U, (z : B) ∈ Q → σ z ∉ P := by
    refine fun x y hx hy => ⟨Subtype.val ⁻¹' (a '' closedBall 0 1)ᶜ,
      Subtype.val ⁻¹' (b '' closedBall 0 1)ᶜ, hclA.isOpen_compl.preimage continuous_subtype_val,
      hclB.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, fun z hz hP => ?_⟩
    · rintro ⟨v, -, hv⟩
      have hv0 : v ≠ 0 := fun h => x.2 (by rw [← hv, h]; rfl)
      exact hx ⟨_, Subtype.ext ((hσ' (ι v) (inversion_ne_zero hv0)).trans
        ((congrArg a (hι v)).trans hv))⟩
    · rintro ⟨v, -, hv⟩
      exact hy ⟨v, hv⟩
    · obtain ⟨v, hv⟩ := z.2
      refine hP ⟨ι v, ?_, (hσ z v hv.symm).symm⟩
      have h1 : 1 < ‖v‖ := not_le.1 fun h => hz ⟨v, mem_closedBall_zero_iff.2 h, hv⟩
      rw [mem_closedBall, EuclideanGeometry.dist_inversion_center, one_pow, dist_zero_right,
        div_le_one (by linarith)]
      exact h1.le
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have : Nonempty B := ⟨⟨b v₀, hb0 v₀ hv₀⟩⟩
  obtain ⟨P, _, _, _, _, ja, jb, hja, hjb, hjad, hjbd, hcov, hglue, ho⟩ :=
    GaugeAnalysis.Closure.exists_euclideanGluing (I := 𝓡 n) (J := 𝓡 n) (n := n) (by simp) (by simp) U σ
      hσi hσd hsep
  obtain ⟨oP, ha, hb⟩ := ho (oM.restrictOpens A) (oN.restrictOpens B) hσo
  -- the maps are used off the centres only
  obtain ⟨j₁, h₁⟩ : ∃ j₁ : M → P, ∀ x : A, j₁ x = ja x :=
    ⟨Function.extend Subtype.val ja fun _ => jb (Classical.arbitrary B),
      Subtype.val_injective.extend_apply _ _⟩
  obtain ⟨j₂, h₂⟩ : ∃ j₂ : N → P, ∀ x : B, j₂ x = jb x :=
    ⟨Function.extend Subtype.val jb fun _ => jb (Classical.arbitrary B),
      Subtype.val_injective.extend_apply _ _⟩
  have hj₁ (x : A) : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j₁ x :=
    isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_subtype_val A x) (hjad x)
      (.of_forall h₁)
  have hj₂ (x : B) : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ j₂ x :=
    isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_subtype_val B x) (hjbd x)
      (.of_forall h₂)
  have hj {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) : j₂ (b v) = j₁ (a (ι v)) := by
    rw [h₂ ⟨b v, hb0 v hv⟩, ← hσ' v hv, h₁]
    exact ((hglue _ _).2 ⟨⟨v, rfl⟩, rfl⟩).symm
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, oP,
    isConnectedSum_of_mapsInto (j₁ := j₁) (j₂ := j₂) had hai hbd hbi ⟨oE, hao, hbo⟩
    (fun x => hj₁ ⟨x.1, x.2⟩) (fun x hx y hy h => ?_) (fun x => hj₂ ⟨x.1, x.2⟩)
    (fun x hx y hy h => ?_) (fun x hx => ?_) (fun x hx => ?_) ?_ ?_ fun x hx => ?_⟩
  · exact congrArg Subtype.val (hja.injective ((h₁ ⟨x, hx⟩).symm.trans (h.trans (h₁ ⟨y, hy⟩))))
  · exact congrArg Subtype.val (hjb.injective ((h₂ ⟨x, hx⟩).symm.trans (h.trans (h₂ ⟨y, hy⟩))))
  · exact (oM.restrictOpens_preserves A ⟨x, hx⟩).of_comp_right
      (by rw [show j₁ ∘ Subtype.val = ja from funext h₁]; exact ha _)
      ((hj₁ ⟨x, hx⟩).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val (n := ∞) A _).mdifferentiableAt (by simp))
  · exact (oN.restrictOpens_preserves B ⟨x, hx⟩).of_comp_right
      (by rw [show j₂ ∘ Subtype.val = jb from funext h₂]; exact hb _)
      ((hj₂ ⟨x, hx⟩).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val (n := ∞) B _).mdifferentiableAt (by simp))
  · refine Set.eq_univ_of_forall fun p => ?_
    rcases hcov.ge (Set.mem_univ p) with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl ⟨x, x.2, h₁ x⟩
    · exact Or.inr ⟨x, x.2, h₂ x⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
      obtain ⟨hU, h⟩ := (hglue ⟨x, hx⟩ ⟨y, hy⟩).1 ((h₁ ⟨x, hx⟩).symm.trans
        (hxy.symm.trans (h₂ ⟨y, hy⟩)))
      obtain ⟨v, hv⟩ := hU
      exact ⟨x, ⟨ι v, inversion_ne_zero fun h => hy (hv.symm.trans (congrArg b h)),
        (hσ _ v hv.symm).symm.trans (congrArg Subtype.val h)⟩, rfl⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨⟨_, fun h => hv (hai h), rfl⟩, b (ι v), hb0 _ (inversion_ne_zero hv), ?_⟩
      rw [hj (inversion_ne_zero hv)]
      exact congrArg (j₁ ∘ a) (hι v)
  · rw [hj (inversion_ne_zero hx)]
    exact congrArg (j₁ ∘ a) (hι x).symm

/-- The sphere of positive dimension has an orientation: it maps by a local diffeomorphism to two
oriented copies of the model space glued by the inversion. -/
private theorem nonempty_orientation_sphere {n : ℕ} [NeZero n] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fact (finrank ℝ E = n + 1)] :
    Nonempty (Manifold.Orientation (𝓡 n) (sphere (0 : E) 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace n
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [(Fact.out : finrank ℝ E = n + 1)]; exact Nat.succ_pos n)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
  let v : sphere (0 : E) 1 := ⟨v₀, hv₀⟩
  have hι : ∀ x : EuclideanSpace ℝ (Fin n), unitInversion (unitInversion x) = x :=
    EuclideanGeometry.inversion_inversion _ one_ne_zero
  let oE : ModelOrientation n := (Orientation.euclidean n).toFun 0
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  let σ : U → EuclideanSpace ℝ (Fin n) := unitInversion ∘ Subtype.val
  have hσi : Function.Injective σ := fun x y h =>
    Subtype.ext ((hι x.1).symm.trans ((congrArg unitInversion h).trans (hι y.1)))
  have hσd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ σ := fun x =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_subtype_val U x)
      (isLocalDiffeomorphAt_unitInversion x.1 x.2)
  have hsep : ∀ x y : EuclideanSpace ℝ (Fin n), x ∉ Set.range σ → y ∉ U →
      ∃ P Q : Set (EuclideanSpace ℝ (Fin n)), IsOpen P ∧ IsOpen Q ∧ x ∈ P ∧ y ∈ Q ∧
        ∀ z : U, (z : EuclideanSpace ℝ (Fin n)) ∈ Q → σ z ∉ P := by
    intro x y hx hy
    have hx0 : x = 0 := Classical.byContradiction fun h =>
      hx ⟨⟨unitInversion x, inversion_ne_zero h⟩, hι x⟩
    have hy0 : y = 0 := Classical.byContradiction fun h => hy h
    refine ⟨ball 0 1, ball 0 1, isOpen_ball, isOpen_ball, by rw [hx0]; exact mem_ball_self one_pos,
      by rw [hy0]; exact mem_ball_self one_pos, fun z hz hP => ?_⟩
    have hP' : dist (EuclideanGeometry.inversion 0 1 z.1) 0 < 1 := hP
    have hpos : 0 < dist z.1 0 := dist_pos.2 z.2
    rw [EuclideanGeometry.dist_inversion_center, one_pow, div_lt_one hpos] at hP'
    exact lt_asymm hP' (mem_ball.1 hz)
  have hinv (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
      (-Orientation.ofModel (𝓡 n) oE).PreservesAt (Orientation.ofModel (𝓡 n) oE)
        (unitInversion (n := n)) x := by
    have h := Orientation.preservesAt_neg_left_iff.2
      ((Orientation.preservesAt_id (Orientation.ofModel (𝓡 n) oE)
        (EuclideanGeometry.inversion 0 1 x)).comp_inversion hx mdifferentiableAt_id)
    exact h
  have hσo : ((-Orientation.ofModel (𝓡 n) oE).restrictOpens U).Preserves
      (Orientation.ofModel (𝓡 n) oE) σ := fun x =>
    Orientation.PreservesAt.comp (hinv x.1 x.2)
      (Orientation.restrictOpens_preserves (-Orientation.ofModel (𝓡 n) oE) U x)
      ((isLocalDiffeomorphAt_unitInversion x.1 x.2).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_subtype_val (n := ∞) U x).mdifferentiableAt (by simp))
  obtain ⟨P, _, _, _, _, ja, jb, -, -, hjad, hjbd, -, hglue, ho⟩ :=
    GaugeAnalysis.Closure.exists_euclideanGluing (I := 𝓡 n) (J := 𝓡 n) (n := n) (by simp) (by simp) U σ
      hσi hσd hsep
  obtain ⟨oP, -, -⟩ := ho (Orientation.ofModel (𝓡 n) oE) (-Orientation.ofModel (𝓡 n) oE) hσo
  have hr : Set.range (sphereBall (n := n) v) = {sphereBall' (n := n) v 0}ᶜ := by
    rw [sphereBall'_zero, range_sphereBall]
  obtain ⟨f, hf₁, hf₀⟩ : ∃ f : sphere (0 : E) 1 → P,
      (∀ x, f (sphereBall (n := n) v x) = ja x) ∧ f (sphereBall' (n := n) v 0) = jb 0 :=
    ⟨Function.extend (sphereBall (n := n) v) ja fun _ => jb 0,
      (injective_sphereBall v).extend_apply _ _,
      Function.extend_apply' _ _ _ fun h => hr.le h rfl⟩
  have hf₂ : ∀ y, f (sphereBall' (n := n) v y) = jb y := by
    intro y
    by_cases hy : y = 0
    · rw [hy, hf₀]
    · have h : sphereBall' (n := n) v y = sphereBall v (EuclideanGeometry.inversion 0 1 y) := by
        rw [sphereBall_eq_sphereBall'_inversion v (inversion_ne_zero hy),
          EuclideanGeometry.inversion_inversion _ one_ne_zero]
      rw [h, hf₁]
      exact (hglue _ _).2 ⟨hy, rfl⟩
  have hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := by
    intro s
    by_cases hs : s = sphereBall' (n := n) v 0
    · rw [hs]
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_sphereBall' v 0)
        (hjbd 0) (.of_forall hf₂)
    · obtain ⟨x, rfl⟩ := hr.ge hs
      exact isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_sphereBall v x)
        (hjad x) (.of_forall hf₁)
  obtain ⟨oS, -⟩ := Manifold.Orientation.existsUnique_preserves (I := 𝓡 n) oP
    (hf.contMDiff.of_le (by simp)) fun y => (hf y).bijective_mfderiv (by simp)
  exact ⟨oS⟩

/-- **Example (a closed 3-manifold).**  The 3-torus `T` has a connected sum `T # T`.  It is closed
and connected, it is not irreducible, as the sphere between the two tori bounds no ball, and its
fundamental group is the free product of two copies of the fundamental group of `T`. -/
theorem exists_isConnectedSum_torus :
    ∃ (T P : Type) (_ : TopologicalSpace T) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) T)
      (_ : IsManifold (𝓡 3) ∞ T) (_ : TopologicalSpace P)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) P) (_ : IsManifold (𝓡 3) ∞ P)
      (oT : Orientation (𝓡 3) T) (oP : Orientation (𝓡 3) P),
      Nonempty (T ≃ₜ (Circle × Circle) × Circle) ∧ IsConnectedSum oT oT oP ∧ T2Space P ∧
        CompactSpace P ∧ ConnectedSpace P ∧ ¬ IsIrreducible P ∧ ∀ (x y : T) (z : P),
          Nonempty (Monoid.Coprod (FundamentalGroup T x) (FundamentalGroup T y) ≃*
            FundamentalGroup P z) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : Nontrivial (EuclideanSpace ℝ (Fin 3)) := nontrivial_euclideanSpace 3
  obtain ⟨T, _, _, _, ⟨e⟩⟩ := GaugeAnalysis.Closure.exists_euclideanCopy (n := 3)
    (I := ((𝓡 1).prod (𝓡 1)).prod (𝓡 1)) (by simp) ((Circle × Circle) × Circle)
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨oC⟩ : Nonempty (Manifold.Orientation (𝓡 1) Circle) :=
    nonempty_orientation_sphere (n := 1) (E := ℂ)
  obtain ⟨oT, -⟩ := Manifold.Orientation.existsUnique_preserves (I := 𝓡 3)
    ((oC.prod oC).prod oC)
    (e.symm.contMDiff.of_le (by simp)) fun y =>
      (e.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)
  have t := e.toHomeomorph
  have := t.t2Space
  have := t.compactSpace
  have : PathConnectedSpace T := t.surjective.pathConnectedSpace t.continuous
  obtain ⟨P, _, _, _, _, oP, hP⟩ := exists_isConnectedSum oT oT
  have hc (p : T) : IsPreconnected ({p}ᶜ : Set T) := by
    obtain ⟨i, hi, hi', rfl⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) p
    exact TopManifold.isPreconnected_compl_centre (by norm_num)
      (hi.isLocalHomeomorph.isOpenEmbedding_of_injective hi')
  refine ⟨T, P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oT, oP, ⟨t.symm⟩, hP, inferInstance, compactSpace_of_isConnectedSum hP,
    connectedSpace_of_isConnectedSum hP hc hc, fun h => ?_, hP.nonempty_coprod_mulEquiv (by simp)⟩
  have key : ¬ Nonempty (T ≃ₜ {x : EuclideanSpace ℝ (Fin 4) // ‖x‖ = 1}) := fun ⟨s⟩ => by
    have hs : {x : EuclideanSpace ℝ (Fin 4) | ‖x‖ = 1} = sphere 0 1 := by ext x; simp
    exact Circle.not_simplyConnectedSpace_prod (Circle × Circle)
      ((t.trans s).trans (Homeomorph.setCongr hs)).toHomotopyEquiv.simplyConnectedSpace
  exact (nonempty_homeomorph_sphere_three_of_isIrreducible h hP).elim key key

end Existence

end Manifold3.ConnectedSumTest
