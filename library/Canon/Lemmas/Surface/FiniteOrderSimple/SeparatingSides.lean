/-
A separating smooth annulus cuts a closed surface into two surfaces with one boundary circle.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.SurfaceTypeStep
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Skein.FiniteGeneration.SublevelBordism
import Canon.Lemmas.Surface.TypeUnion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The two sides of a separating annulus

Let `Ψ` be a diffeomorphism of `Circle × ℝ` onto an open subset of a closed oriented surface `M`
whose core `C` separates.  Every component of the complement of `C` reaches into the annulus, so
there are exactly two, and the height of the annulus, saturated to `±1`, extends to a smooth
function on `M` with `C` as a regular level.  Its two sublevel sets are connected compact domains
bounded by `C`, hence surfaces of types `(h, 1, 0)` and `(k, 1, 0)`.

## Main results

* `Surface.FiniteOrderSimple.exists_height`: the function.
* `Surface.FiniteOrderSimple.exists_sides`: the two sides.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Surface

namespace FiniteOrderSimple

/-- A smooth function of the line with the sign of its argument, equal to it near zero and equal
to the sign beyond `-1` and `1`. -/
def saturation (t : ℝ) : ℝ :=
  t * Real.smoothTransition ((1 - t ^ 2) / (15 / 16)) +
    (1 - Real.smoothTransition ((1 - t ^ 2) / (15 / 16))) *
      (2 * Real.smoothTransition (2 * t + 1 / 2) - 1)

/-- The saturation is smooth. -/
theorem contDiff_saturation : ContDiff ℝ ∞ saturation := by
  have h := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  unfold saturation
  exact (contDiff_id.mul (h.comp (by fun_prop))).add
    ((contDiff_const.sub (h.comp (by fun_prop))).mul
      ((contDiff_const.mul (h.comp (by fun_prop))).sub contDiff_const))

/-- Near zero the saturation is the identity. -/
theorem saturation_of_sq_le {t : ℝ} (h : t ^ 2 ≤ 1 / 16) : saturation t = t := by
  rw [saturation, Real.smoothTransition.one_of_one_le
    (by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 15 / 16)]; linarith)]
  ring

/-- Beyond `1` the saturation is one. -/
theorem saturation_of_one_le {t : ℝ} (h : 1 ≤ t) : saturation t = 1 := by
  rw [saturation, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Beyond `-1` the saturation is minus one. -/
theorem saturation_of_le_neg_one {t : ℝ} (h : t ≤ -1) : saturation t = -1 := by
  rw [saturation, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The saturation is positive on positive numbers. -/
theorem saturation_pos {t : ℝ} (h : 0 < t) : 0 < saturation t := by
  rcases le_or_gt (t ^ 2) (1 / 16) with ht | ht
  · rwa [saturation_of_sq_le ht]
  have h4 : 1 / 4 < t := by nlinarith
  rw [saturation, Real.smoothTransition.one_of_one_le (x := 2 * t + 1 / 2) (by linarith)]
  nlinarith [Real.smoothTransition.nonneg ((1 - t ^ 2) / (15 / 16)),
    Real.smoothTransition.le_one ((1 - t ^ 2) / (15 / 16))]

/-- The saturation is negative on negative numbers. -/
theorem saturation_neg {t : ℝ} (h : t < 0) : saturation t < 0 := by
  rcases le_or_gt (t ^ 2) (1 / 16) with ht | ht
  · rwa [saturation_of_sq_le ht]
  have h4 : t < -(1 / 4) := by nlinarith
  rw [saturation, Real.smoothTransition.zero_of_nonpos (x := 2 * t + 1 / 2) (by linarith)]
  nlinarith [Real.smoothTransition.nonneg ((1 - t ^ 2) / (15 / 16)),
    Real.smoothTransition.le_one ((1 - t ^ 2) / (15 / 16))]

/-- The derivative of the saturation at zero is one. -/
theorem hasDerivAt_saturation_zero : HasDerivAt saturation 1 0 := by
  refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
  refine saturation_of_sq_le ?_
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
  nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {U : TopologicalSpace.Opens M} (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U)

/-- The annulus as a map to the surface. -/
def annulusMap (p : Circle × ℝ) : M := (Ψ p : M)

/-- The annulus is an open embedding. -/
theorem isOpenEmbedding_annulusMap : IsOpenEmbedding (annulusMap Ψ) :=
  U.isOpen.isOpenEmbedding_subtypeVal.comp Ψ.toHomeomorph.isOpenEmbedding

/-- The core of the annulus. -/
def core : Set M := annulusMap Ψ '' {p | p.2 = 0}

/-- The core is the image of one circle. -/
theorem core_eq_range : core Ψ = range fun z : Circle => annulusMap Ψ (z, 0) := by
  ext x
  constructor
  · rintro ⟨⟨z, t⟩, rfl, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), rfl, rfl⟩

/-- Every point of a smooth surface without boundary is planar. -/
theorem isPlanarAt_of_boundaryless [IsManifold (𝓡∂ 2) ∞ M] [BoundarylessManifold (𝓡∂ 2) M]
    (x : M) : IsPlanarAt x :=
  isPlanarAt_of_isInteriorPoint (I := 𝓡∂ 2) finrank_euclideanSpace_fin
    BoundarylessManifold.isInteriorPoint

variable [T2Space M]

/-- The core is closed. -/
theorem isClosed_core : IsClosed (core Ψ) := by
  rw [core_eq_range]
  exact (isCompact_range ((isOpenEmbedding_annulusMap Ψ).continuous.comp (by fun_prop))).isClosed

variable [ConnectedSpace M]

/-- Off the core only two components: that of the point at height one and that of the point at
height minus one. -/
theorem compl_core_eq_union :
    (core Ψ)ᶜ = connectedComponentIn (core Ψ)ᶜ (annulusMap Ψ (1, 1)) ∪
      connectedComponentIn (core Ψ)ᶜ (annulusMap Ψ (1, -1)) := by
  have hopen := (isOpenEmbedding_annulusMap Ψ)
  have hoff : ∀ p : Circle × ℝ, p.2 ≠ 0 → annulusMap Ψ p ∈ (core Ψ)ᶜ := by
    rintro p hp ⟨q, hq, hqp⟩
    exact hp (hopen.injective hqp ▸ hq)
  have hhalf : ∀ (s : Set ℝ) (a : ℝ), Convex ℝ s → (0 : ℝ) ∉ s → a ∈ s → ∀ p : Circle × ℝ,
      p.2 ∈ s → connectedComponentIn (core Ψ)ᶜ (annulusMap Ψ p) =
        connectedComponentIn (core Ψ)ᶜ (annulusMap Ψ (1, a)) := by
    intro s a hs h0 ha p hp
    refine connectedComponentIn_eq ?_ |>.symm
    refine (((isPreconnected_univ (α := Circle)).prod hs.isPreconnected).image _
      hopen.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (⟨mem_univ _, ha⟩ : ((1 : Circle), a) ∈ univ ×ˢ s)) ?_
        (mem_image_of_mem _ ⟨mem_univ _, hp⟩)
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    exact hoff q fun h => h0 (h ▸ hq)
  refine subset_antisymm (fun x hx => ?_)
    (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
  set K := connectedComponentIn (core Ψ)ᶜ x with hK
  by_contra hxn
  -- the component of `x` misses the annulus
  have hmiss : ∀ p : Circle × ℝ, annulusMap Ψ p ∉ K := by
    intro p hp
    have hp2 : p.2 ≠ 0 := fun h => connectedComponentIn_subset _ _ hp ⟨p, h, rfl⟩
    rcases hp2.lt_or_gt with h | h
    · refine hxn (Or.inr ?_)
      rw [← hhalf (Iio 0) (-1) (convex_Iio 0) (notMem_Iio.2 le_rfl)
          (by norm_num : (-1 : ℝ) < 0) p h,
        ← connectedComponentIn_eq hp]
      exact mem_connectedComponentIn hx
    · refine hxn (Or.inl ?_)
      rw [← hhalf (Ioi 0) 1 (convex_Ioi 0) (notMem_Ioi.2 le_rfl) (by norm_num : (0 : ℝ) < 1) p h,
        ← connectedComponentIn_eq hp]
      exact mem_connectedComponentIn hx
  have hlc : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M
  have hKo : IsOpen K := (isClosed_core Ψ).isOpen_compl.connectedComponentIn
  -- so it is closed, hence everything
  have hKc : IsClosed K := by
    refine closure_subset_iff_isClosed.1 fun y hy => ?_
    by_cases hyC : y ∈ core Ψ
    · obtain ⟨z, -, rfl⟩ := hyC
      obtain ⟨w, ⟨q, rfl⟩, hw⟩ := mem_closure_iff.1 hy _ hopen.isOpen_range (mem_range_self z)
      exact absurd hw (hmiss q)
    · have hsub : IsPreconnected (K ∪ {y}) :=
        isPreconnected_connectedComponentIn.subset_closure subset_union_left
          (union_subset subset_closure (singleton_subset_iff.2 hy))
      refine hsub.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hx)) ?_
        (Or.inr rfl)
      exact union_subset (connectedComponentIn_subset _ _) (singleton_subset_iff.2 hyC)
  rcases isClopen_iff.1 ⟨hKc, hKo⟩ with h | h
  · exact Set.notMem_empty x (h ▸ (mem_connectedComponentIn hx : x ∈ K))
  · exact hmiss (1, 0) (h.symm ▸ mem_univ _)

/-- **A separating core is a regular level.**  If the complement of the core is not connected,
some smooth function on the surface is the saturated height on the annulus and vanishes nowhere
else. -/
theorem exists_height [CompactSpace M] (hsep : ¬ IsPreconnected (core Ψ)ᶜ) :
    ∃ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ p, f (annulusMap Ψ p) = saturation p.2) ∧
      (∀ x, f x = 0 ↔ x ∈ core Ψ) ∧ (∀ x, f x = 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      IsConnected {x | f x ≤ 0} ∧ IsConnected {x | 0 ≤ f x} := by
  classical
  have hopen := isOpenEmbedding_annulusMap Ψ
  set Sp := connectedComponentIn (core Ψ)ᶜ (annulusMap Ψ (1, 1)) with hSp
  set Sm := connectedComponentIn (core Ψ)ᶜ (annulusMap Ψ (1, -1)) with hSm
  have hunion : (core Ψ)ᶜ = Sp ∪ Sm := compl_core_eq_union Ψ
  have hoff : ∀ p : Circle × ℝ, p.2 ≠ 0 → annulusMap Ψ p ∈ (core Ψ)ᶜ := by
    rintro p hp ⟨q, hq, hqp⟩
    exact hp (hopen.injective hqp ▸ hq)
  have hdisj : Disjoint Sp Sm := by
    rw [disjoint_left]
    intro x hxp hxm
    refine hsep ?_
    rw [hunion]
    exact isPreconnected_connectedComponentIn.union x hxp hxm isPreconnected_connectedComponentIn
  have hposmem : ∀ p : Circle × ℝ, 0 < p.2 → annulusMap Ψ p ∈ Sp := fun p hp =>
    (((isPreconnected_univ (α := Circle)).prod isPreconnected_Ioi).image _
      hopen.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (⟨mem_univ _, mem_Ioi.2 one_pos⟩ :
          ((1 : Circle), (1 : ℝ)) ∈ univ ×ˢ Ioi (0 : ℝ)))
        (by rintro _ ⟨q, ⟨-, hq⟩, rfl⟩; exact hoff q (ne_of_gt hq))
        (mem_image_of_mem _ ⟨mem_univ _, hp⟩)
  have hnegmem : ∀ p : Circle × ℝ, p.2 < 0 → annulusMap Ψ p ∈ Sm := fun p hp =>
    (((isPreconnected_univ (α := Circle)).prod isPreconnected_Iio).image _
      hopen.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (⟨mem_univ _, mem_Iio.2 (by norm_num)⟩ :
          ((1 : Circle), (-1 : ℝ)) ∈ univ ×ˢ Iio (0 : ℝ)))
        (by rintro _ ⟨q, ⟨-, hq⟩, rfl⟩; exact hoff q (ne_of_lt hq))
        (mem_image_of_mem _ ⟨mem_univ _, hp⟩)
  let f : M → ℝ := fun x =>
    if hx : x ∈ U then saturation (Ψ.symm ⟨x, hx⟩).2 else if x ∈ Sp then 1 else -1
  have hfA : ∀ p, f (annulusMap Ψ p) = saturation p.2 := fun p => by
    have hp : annulusMap Ψ p ∈ U := (Ψ p).2
    simp only [f, dif_pos hp]
    exact congrArg (fun q => saturation q.2) (Ψ.left_inv p)
  have hfsign : ∀ x, x ∉ annulusMap Ψ '' (univ ×ˢ Icc (-1 : ℝ) 1) →
      (x ∈ Sp → f x = 1) ∧ (x ∈ Sm → f x = -1) := by
    intro x hx
    by_cases hxU : x ∈ U
    · obtain ⟨p, rfl⟩ : ∃ p, annulusMap Ψ p = x :=
        ⟨Ψ.symm ⟨x, hxU⟩, congrArg Subtype.val (Ψ.right_inv ⟨x, hxU⟩)⟩
      rw [hfA]
      have hp : p.2 < -1 ∨ 1 < p.2 := by
        by_contra! h
        exact hx (mem_image_of_mem _ ⟨mem_univ _, h.1, h.2⟩)
      rcases hp with h | h
      · exact ⟨fun h' => absurd (hnegmem p (by linarith)) (disjoint_left.1 hdisj h'),
          fun _ => saturation_of_le_neg_one h.le⟩
      · exact ⟨fun _ => saturation_of_one_le h.le,
          fun h' => absurd (hposmem p (by linarith)) (disjoint_right.1 hdisj h')⟩
    · simp only [f, dif_neg hxU]
      exact ⟨fun h => if_pos h, fun h => if_neg (disjoint_right.1 hdisj h)⟩
  have hlc : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M
  have hSpo : IsOpen Sp := (isClosed_core Ψ).isOpen_compl.connectedComponentIn
  have hSmo : IsOpen Sm := (isClosed_core Ψ).isOpen_compl.connectedComponentIn
  have hK : IsClosed (annulusMap Ψ '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image hopen.continuous).isClosed
  have hsmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    by_cases hxU : x ∈ U
    · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun y : U => f y := by
        have h2 : (fun y : U => f y) = fun y : U => saturation (Ψ.symm y).2 := by
          funext y
          simp only [f, dif_pos y.2]
        rw [h2]
        exact contDiff_saturation.contMDiff.comp (contMDiff_snd.comp Ψ.symm.contMDiff)
      exact (contMDiffAt_subtype_iff (x := (⟨x, hxU⟩ : U))).1 (h1 ⟨x, hxU⟩)
    · have hxK : x ∉ annulusMap Ψ '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
        rintro ⟨p, -, rfl⟩
        exact hxU (Ψ p).2
      have hxC : x ∈ (core Ψ)ᶜ := by
        rintro ⟨p, -, rfl⟩
        exact hxU (Ψ p).2
      rw [hunion] at hxC
      rcases hxC with h | h
      · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hSpo.mem_nhds h, hK.isOpen_compl.mem_nhds hxK] with y hy hy'
        exact (hfsign y hy').1 hy
      · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hSmo.mem_nhds h, hK.isOpen_compl.mem_nhds hxK] with y hy hy'
        exact (hfsign y hy').2 hy
  have hcases : ∀ x, x ∈ core Ψ ∧ f x = 0 ∨ x ∈ Sp ∧ 0 < f x ∨ x ∈ Sm ∧ f x < 0 := by
    intro x
    by_cases hxC : x ∈ core Ψ
    · obtain ⟨p, hp, rfl⟩ := hxC
      exact Or.inl ⟨⟨p, hp, rfl⟩,
        by rw [hfA, show p.2 = 0 from hp, saturation_of_sq_le (by norm_num)]⟩
    · have hxC' : x ∈ Sp ∪ Sm := hunion ▸ hxC
      by_cases hxK : x ∈ annulusMap Ψ '' (univ ×ˢ Icc (-1 : ℝ) 1)
      · obtain ⟨p, -, rfl⟩ := hxK
        rcases lt_trichotomy p.2 0 with h | h | h
        · exact Or.inr (Or.inr ⟨hnegmem p h, hfA p ▸ saturation_neg h⟩)
        · exact absurd ⟨p, h, rfl⟩ hxC
        · exact Or.inr (Or.inl ⟨hposmem p h, hfA p ▸ saturation_pos h⟩)
      · rcases hxC' with h | h
        · exact Or.inr (Or.inl ⟨h, by rw [(hfsign x hxK).1 h]; norm_num⟩)
        · exact Or.inr (Or.inr ⟨h, by rw [(hfsign x hxK).2 h]; norm_num⟩)
  have hzero : ∀ x, f x = 0 ↔ x ∈ core Ψ := fun x => by
    rcases hcases x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact iff_of_true h' h
    · exact iff_of_false h'.ne' (connectedComponentIn_subset _ _ h)
    · exact iff_of_false h'.ne (connectedComponentIn_subset _ _ h)
  refine ⟨f, hsmooth, hfA, hzero, fun x hx hd => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (hzero x).1 hx
    -- differentiate along the vertical line of the annulus
    let v : ℝ → M := fun t => annulusMap Ψ (p.1, t)
    have hv : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ v :=
      contMDiff_subtype_val.comp (Ψ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
    have hv0 : v 0 = annulusMap Ψ p := congrArg (annulusMap Ψ) (Prod.ext rfl
      (show p.2 = 0 from hp).symm)
    have hcomp : f ∘ v = saturation := funext fun t => hfA (p.1, t)
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ v) 0 = 0 := by
      rw [mfderiv_comp 0 (hsmooth.mdifferentiableAt (by simp))
        (hv.mdifferentiableAt (by simp)), hv0, hd]
      rfl
    rw [hcomp, mfderiv_eq_fderiv] at h1
    have h2 : deriv saturation 0 = 0 := by rw [← fderiv_apply_one_eq_deriv, h1]; rfl
    rw [hasDerivAt_saturation_zero.deriv] at h2
    exact one_ne_zero h2
  · have hset : {x | f x ≤ 0} = Sm ∪ core Ψ := by
      ext x
      rcases hcases x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact iff_of_true h'.le (Or.inr h)
      · exact iff_of_false (not_le.2 h') (not_or.2
          ⟨disjoint_left.1 hdisj h, connectedComponentIn_subset _ _ h⟩)
      · exact iff_of_true h'.le (Or.inl h)
    rw [hset]
    have hmem : annulusMap Ψ (1, -1) ∈ Sm := hnegmem _ (by norm_num)
    refine ⟨⟨_, Or.inl hmem⟩, isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure ?_)⟩
    rintro _ ⟨p, hp, rfl⟩
    refine mem_closure_of_tendsto (f := fun t : ℝ => annulusMap Ψ (p.1, t))
      (b := nhdsWithin (0 : ℝ) (Iio 0)) ?_ ?_
    · rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp]
      exact ((hopen.continuous.comp (by fun_prop)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hnegmem _ ht
  · have hset : {x | 0 ≤ f x} = Sp ∪ core Ψ := by
      ext x
      rcases hcases x with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact iff_of_true h'.ge (Or.inr h)
      · exact iff_of_true h'.le (Or.inl h)
      · exact iff_of_false (not_le.2 h') (not_or.2
          ⟨disjoint_right.1 hdisj h, connectedComponentIn_subset _ _ h⟩)
    rw [hset]
    have hmem : annulusMap Ψ (1, 1) ∈ Sp := hposmem _ (by norm_num)
    refine ⟨⟨_, Or.inl hmem⟩, isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure ?_)⟩
    rintro _ ⟨p, hp, rfl⟩
    refine mem_closure_of_tendsto (f := fun t : ℝ => annulusMap Ψ (p.1, t))
      (b := nhdsWithin (0 : ℝ) (Ioi 0)) ?_ ?_
    · rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl hp]
      exact ((hopen.continuous.comp (by fun_prop)).tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hposmem _ ht

omit [ConnectedSpace M] in
/-- **A sublevel set with connected boundary.**  On a closed oriented surface, a connected
sublevel set whose boundary level is regular and connected has type `(h, 1, 0)` for some `h`. -/
theorem exists_isOfType_sublevel [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] (o : Manifold.Orientation (𝓡∂ 2) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x, f x = 0 → mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hle : IsConnected {x | f x ≤ 0}) (hlev : IsConnected {x | f x = 0}) :
    ∃ h : ℕ, IsOfType ↥{x | f x ≤ 0} h 1 0 := by
  have hproper : ∀ a, IsCompact (f ⁻¹' Iic a) := fun a =>
    (isClosed_Iic.preimage hf.continuous).isCompact
  obtain ⟨D⟩ := nonempty_levelCollar o hf hproper hreg
  obtain ⟨W, j, hj, hji, hjr⟩ := D.exists_bordism_preimage_Iic hf.continuous (hproper 0)
  let eW : W.carrier ≃ₜ ↥{x | f x ≤ 0} :=
    (hj.continuous.isClosedEmbedding hji).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hjr)
  have hβc : Continuous fun y : D.L.carrier => D.β (0, y) :=
    continuous_iff_continuousAt.2 fun y =>
      (D.continuousAt_β (p := ((0 : ℝ), y)) (by simpa using D.δ_pos)).comp
        (continuousAt_const.prodMk continuousAt_id)
  have hβi : Function.Injective fun y : D.L.carrier => D.β (0, y) := fun y y' h =>
    congrArg Prod.snd (D.injOn_β (x₁ := ((0 : ℝ), y)) (x₂ := ((0 : ℝ), y'))
      (by simpa using D.δ_pos) (by simpa using D.δ_pos) h)
  have hβr : range (fun y : D.L.carrier => D.β (0, y)) = {x | f x = 0} := by
    ext x
    rw [mem_ofPred_eq, D.eq_iff_mem_image]
    exact ⟨fun ⟨y, hy⟩ => ⟨(0, y), rfl, hy⟩, fun ⟨⟨s, y⟩, hs, hy⟩ => ⟨y, by
      rw [← hy, show s = 0 from hs]⟩⟩
  let eL : D.L.carrier ≃ₜ ↥{x | f x = 0} :=
    (hβc.isClosedEmbedding hβi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hβr)
  have : ConnectedSpace ↥{x | f x = 0} := isConnected_iff_connectedSpace.1 hlev
  have : ConnectedSpace D.L.carrier := eL.symm.surjective.connectedSpace eL.symm.continuous
  have : ConnectedSpace ↥{x | f x ≤ 0} := isConnected_iff_connectedSpace.1 hle
  have : ConnectedSpace W.carrier := eW.symm.surjective.connectedSpace eW.symm.continuous
  obtain ⟨w⟩ : Nonempty W.carrier := inferInstance
  have h0 : Fintype.card (ConnectedComponents
      (BordismB.ClosedOrientedManifold.empty 1).carrier) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun c => by
      obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim y⟩
  have h1 : Fintype.card (ConnectedComponents D.L.carrier) = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_unique
  have h := BordismB.isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk w)
  rw [h0, h1] at h
  exact ⟨_, h.of_homeomorph eW⟩

/-- **The two sides of a separating annulus.**  If the complement of the core is not connected,
the surface is the union of two closed subsets of types `(h, 1, 0)` and `(k, 1, 0)`, which meet
in the core, their boundary circle, and contain one half of the annulus each; the surface has
genus `h + k`. -/
theorem exists_sides [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ M] [BoundarylessManifold (𝓡∂ 2) M]
    (o : Manifold.Orientation (𝓡∂ 2) M) (hsep : ¬ IsPreconnected (core Ψ)ᶜ) :
    ∃ (h k : ℕ) (A B : Set M), IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧ A ∩ B = core Ψ ∧
      (∀ p, annulusMap Ψ p ∈ A ↔ p.2 ≤ 0) ∧ (∀ p, annulusMap Ψ p ∈ B ↔ 0 ≤ p.2) ∧
      IsOfType ↥A h 1 0 ∧ IsOfType ↥B k 1 0 ∧
      (∀ x : ↥A, (x : M) ∈ core Ψ → ¬ IsPlanarAt x) ∧
      (∀ x : ↥B, (x : M) ∈ core Ψ → ¬ IsPlanarAt x) ∧ IsOfType M (h + k) 0 0 := by
  obtain ⟨f, hf, hfA, hzero, hreg, hcA, hcB⟩ := exists_height Ψ hsep
  have hopen := isOpenEmbedding_annulusMap Ψ
  have hlev : IsConnected {x | f x = 0} := by
    rw [show {x | f x = 0} = core Ψ from Set.ext hzero, core_eq_range]
    exact isConnected_range (hopen.continuous.comp (by fun_prop))
  obtain ⟨h, hA⟩ := exists_isOfType_sublevel o hf hreg hcA hlev
  obtain ⟨k, hB⟩ := exists_isOfType_sublevel o (f := fun x => -f x) hf.neg
    (fun x hx hd => hreg x (neg_eq_zero.1 hx) (by
      rw [show (fun x => -f x) = -f from rfl, mfderiv_neg] at hd
      exact neg_eq_zero.1 hd))
    (by simpa only [neg_nonpos] using hcB) (by simpa only [neg_eq_zero] using hlev)
  rw [show {x | (fun x => -f x) x ≤ 0} = {x | 0 ≤ f x} from
    Set.ext fun _ => by simp] at hB
  have hAB : {x | f x ≤ 0} ∩ {x | 0 ≤ f x} = core Ψ := by
    ext x
    rw [← hzero x]
    show f x ≤ 0 ∧ 0 ≤ f x ↔ f x = 0
    exact le_antisymm_iff.symm
  let γ : Circle → M := fun z => annulusMap Ψ (z, 0)
  have hγ : Continuous γ := hopen.continuous.comp (by fun_prop)
  have hγi : Function.Injective γ := fun z z' e => congrArg Prod.fst (hopen.injective e)
  have hγr : range γ = core Ψ := (core_eq_range Ψ).symm
  have hp : ∀ (L : Set M) {g : ℕ}, IsOfType ↥L g 1 0 → core Ψ ⊆ L → IsOpen (L \ core Ψ) →
      ∀ x : ↥L, (x : M) ∈ core Ψ → ¬ IsPlanarAt x := by
    intro L g hL hsub ho' x hx
    obtain ⟨z, hz⟩ := hγr.symm ▸ hx
    have hsub' : range γ ⊆ L := hγr ▸ hsub
    rw [show x = ⟨γ z, hsub' (mem_range_self z)⟩ from Subtype.ext hz.symm]
    exact hL.not_isPlanarAt_of_isOpen_diff isPlanarAt_of_boundaryless hγ hγi hsub'
      (hγr.symm ▸ ho') z
  have hpA := hp _ hA (fun x hx => ((hzero x).2 hx).le) (by
    rw [show {x | f x ≤ 0} \ core Ψ = f ⁻¹' Iio 0 from by
      ext x
      rw [mem_sdiff, ← hzero x]
      show f x ≤ 0 ∧ ¬f x = 0 ↔ f x < 0
      exact lt_iff_le_and_ne.symm]
    exact isOpen_Iio.preimage hf.continuous)
  have hpB := hp _ hB (fun x hx => ((hzero x).2 hx).ge) (by
    rw [show {x | 0 ≤ f x} \ core Ψ = f ⁻¹' Ioi 0 from by
      ext x
      rw [mem_sdiff, ← hzero x]
      show 0 ≤ f x ∧ ¬f x = 0 ↔ 0 < f x
      exact (lt_iff_le_and_ne.trans (and_congr_right fun _ => ne_comm)).symm]
    exact isOpen_Ioi.preimage hf.continuous)
  have hcover : {x | f x ≤ 0} ∪ {x | 0 ≤ f x} = univ := eq_univ_of_forall fun x => le_total (f x) 0
  refine ⟨h, k, _, _, isClosed_Iic.preimage hf.continuous, isClosed_Ici.preimage hf.continuous,
    hcover, hAB, fun p => ?_, fun p => ?_, hA, hB, hpA, hpB, ?_⟩
  · rw [mem_preimage, mem_Iic, hfA]
    exact ⟨fun h' => not_lt.1 fun h'' => (saturation_pos h'').not_ge h', fun h' =>
      h'.lt_or_eq.elim (fun h'' => (saturation_neg h'').le)
        (fun h'' => by rw [h'', saturation_of_sq_le (by norm_num)])⟩
  · rw [mem_preimage, mem_Ici, hfA]
    exact ⟨fun h' => not_lt.1 fun h'' => (saturation_neg h'').not_ge h', fun h' =>
      h'.lt_or_eq.elim (fun h'' => (saturation_pos h'').le)
        (fun h'' => by rw [← h'', saturation_of_sq_le (by norm_num)])⟩
  · exact (IsOfType.union_of_inter_eq_range hA hB hγ hγi (hAB.trans hγr.symm)
      (fun x hx => hpA x (hγr ▸ hx)) (fun x hx => hpB x (hγr ▸ hx))).of_homeomorph
      ((Homeomorph.setCongr hcover).trans (Homeomorph.Set.univ M))

end FiniteOrderSimple

end Surface
