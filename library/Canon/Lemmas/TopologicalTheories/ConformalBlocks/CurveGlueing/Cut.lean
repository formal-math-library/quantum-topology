/-
A surface cut along an embedded circle, the two sides collapsed to points.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.CurveGlueing.Radial
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Canon.Lemmas.Manifold.CutCap

/-!
# Cutting a surface along a circle

A shell in a closed oriented surface has a middle circle.  There is a closed oriented surface with
two points and a map of the first surface to it which is a diffeomorphism of the complement of the
circle onto the complement of the two points and, near the circle, the logarithm of the radius in
coordinates at the two points.

## Main results

* `FarTopology.ConformalBlocks.CurveGlueing.exists_orientation_extension`: orientations extend
  over caps.
* `FarTopology.ConformalBlocks.CurveGlueing.IsCutAlong`: the cut surface and its collapse.
* `FarTopology.ConformalBlocks.CurveGlueing.exists_isCutAlong`: it exists.
-/

open Set Function Filter Topology Metric Manifold
open BordismB (ClosedOrientedManifold)
open BordismB.MarkedSurface (polar)
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.CurveGlueing

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

/-- **An orientation pulled back to the complement of caps extends**: when the caps are disjoint
and meet the complement in preconnected sets, some orientation of a manifold which has one is
preserved by a local diffeomorphism of the complement. -/
theorem exists_orientation_extension (o₀ : Orientation 𝓘(ℝ, E) A) (o : Orientation 𝓘(ℝ, E) P)
    {f : A → P} {U : Set A} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x) {κ : Type*} (D : κ → Set A)
    (hD : ∀ k, IsOpen (D k)) (hdisj : ∀ k l, (D k ∩ D l).Nonempty → k = l)
    (hcov : ∀ x, x ∉ U → ∃ k, x ∈ D k) (hpre : ∀ k, IsPreconnected (D k ∩ U)) :
    ∃ o' : Orientation 𝓘(ℝ, E) A, ∀ x ∈ U, o'.PreservesAt o f x := by
  classical
  have : LocallyConnectedSpace A := ChartedSpace.locallyConnectedSpace E A
  have hbij : ∀ x ∈ U, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x) := fun x hx =>
    ((hf x hx).mfderivToContinuousLinearEquiv (by simp)).bijective
  let pos : A → Prop := fun x => (x ∈ U → o₀.PreservesAt o f x) ∧
    ∀ k, x ∈ D k → ∀ y ∈ D k ∩ U, o₀.PreservesAt o f y
  have hone : ∀ k, ∀ x ∈ D k ∩ U, o₀.PreservesAt o f x →
      ∀ y ∈ D k ∩ U, o₀.PreservesAt o f y := fun k x hx h y hy =>
    h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) (hpre k) (fun z hz => hf z hz.2) hx hy
  have hpos : ∀ x ∈ U, pos x ↔ o₀.PreservesAt o f x := fun x hx =>
    ⟨fun h => h.1 hx, fun h => ⟨fun _ => h, fun k hk => hone k x ⟨hk, hx⟩ h⟩⟩
  have hev : ∀ x₀, ∀ᶠ x in 𝓝 x₀, (pos x ↔ pos x₀) := by
    intro x₀
    by_cases hx₀ : x₀ ∈ U
    · obtain ⟨V, hVU, hVo, hxV, hV⟩ :=
        locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 this x₀ U (hU.mem_nhds hx₀)
      filter_upwards [hVo.mem_nhds hxV] with x hx
      rw [hpos x (hVU hx), hpos x₀ hx₀]
      exact ⟨fun h => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hV.isPreconnected
          (fun z hz => hf z (hVU hz)) hx hxV,
        fun h => h.of_isPreconnected_of_isLocalDiffeomorphAt (by simp) hV.isPreconnected
          (fun z hz => hf z (hVU hz)) hxV hx⟩
    · obtain ⟨k, hk⟩ := hcov x₀ hx₀
      have key : ∀ x ∈ D k, pos x ↔ ∀ y ∈ D k ∩ U, o₀.PreservesAt o f y := fun x hx =>
        ⟨fun h => h.2 k hx, fun h => ⟨fun hxU => h x ⟨hx, hxU⟩,
          fun l hl => by obtain rfl := hdisj l k ⟨x, hl, hx⟩; exact h⟩⟩
      filter_upwards [(hD k).mem_nhds hk] with x hx
      rw [key x hx, key x₀ hk]
  let o' : Orientation 𝓘(ℝ, E) A :=
    { toFun := fun x => if pos x then o₀.toFun x else -o₀.toFun x
      locally_const := fun x₀ => by
        filter_upwards [o₀.locally_const x₀, hev x₀] with x hx hiff
        obtain ⟨L, hL, hLo⟩ := hx
        refine ⟨L, hL, ?_⟩
        by_cases h : pos x₀
        · rw [if_pos h, if_pos (hiff.2 h)]
          exact hLo
        · rw [if_neg h, if_neg (mt hiff.1 h), _root_.Orientation.map_neg, hLo] }
  refine ⟨o', fun x hx => ?_⟩
  by_cases h : pos x
  · obtain ⟨L, hL, hLo⟩ := (hpos x hx).1 h
    refine ⟨L, hL, ?_⟩
    rw [show o'.toFun x = o₀.toFun x from if_pos h]
    exact hLo
  · have hneg : (-o₀).PreservesAt o f x := Orientation.preservesAt_neg_left_iff.2
      ((Orientation.preservesAt_or_neg o₀ o (hbij x hx)).resolve_left fun h' =>
        h ((hpos x hx).2 h'))
    obtain ⟨L, hL, hLo⟩ := hneg
    refine ⟨L, hL, ?_⟩
    rw [show o'.toFun x = (-o₀).toFun x from if_neg h]
    exact hLo

end Extension

/-- The norm of a point given by polar coordinates with positive radius. -/
theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  simp [EuclideanSpace.norm_eq, polar, Fin.sum_univ_two, mul_pow, ← mul_add, Real.sqrt_sq hr]

/-- Multiples of points given by polar coordinates. -/
theorem smul_polar (a r θ : ℝ) : a • polar r θ = polar (a * r) θ := by
  rw [BordismB.MarkedSurface.polar_eq_smul r, BordismB.MarkedSurface.polar_eq_smul (a * r),
    smul_smul]

/-- The inversion in the unit circle in polar coordinates. -/
theorem inversion_polar {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    EuclideanGeometry.inversion (0 : E₂) 1 (polar r θ) = polar r⁻¹ θ := by
  rw [EuclideanGeometry.inversion, dist_zero_right, norm_polar hr.le, vsub_eq_sub, sub_zero,
    vadd_eq_add, add_zero, smul_polar]
  congr 1
  field_simp

variable {P : Type} [TopologicalSpace P] [ChartedSpace E₂ P] [IsManifold (𝓡 2) ∞ P]

/-- The surface `A` with the two discs `i` and the map `c` is the surface `P` **cut along the
middle circle** of the shell `φ`, the two sides collapsed to the centres of the discs. -/
structure IsCutAlong (o : Orientation (𝓡 2) P) (φ : E₂ → P) {A : Type} [TopologicalSpace A]
    [ChartedSpace E₂ A] [IsManifold (𝓡 2) ∞ A] (oA : Orientation (𝓡 2) A) (i : Bool → E₂ → A)
    (R ε : ℝ) (c : P → A) : Prop where
  /-- The discs are positive in size. -/
  radius_pos : 0 < R
  /-- The collar is positive in size. -/
  width_pos : 0 < ε
  /-- The two discs are smooth coordinates. -/
  isLocalDiffeomorphAt_disc : ∀ k, ∀ x ∈ ball (0 : E₂) R,
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (i k) x
  /-- The two discs are embedded and disjoint. -/
  injOn_disc : InjOn (fun z : Bool × E₂ => i z.1 z.2) (univ ×ˢ ball 0 R)
  /-- One disc is positive and the other negative. -/
  preservesAt_disc : ∃ w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂)),
    ∀ x ∈ ball (0 : E₂) R, (Orientation.ofModel (𝓡 2) w).PreservesAt oA (i true) x ∧
      (Orientation.ofModel (𝓡 2) w).PreservesAt (-oA) (i false) x
  /-- The circle goes to the centre of the first disc. -/
  collapse_circle : ∀ y ∈ φ '' sphere 0 1, c y = i true 0
  /-- The complement of the circle goes bijectively onto that of the two centres. -/
  bijOn_collapse : BijOn c (φ '' sphere 0 1)ᶜ {i true 0, i false 0}ᶜ
  /-- Off the circle the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt_collapse : ∀ y ∉ φ '' sphere 0 1,
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c y
  /-- Off the circle it preserves orientation. -/
  preservesAt_collapse : ∀ y ∉ φ '' sphere 0 1, o.PreservesAt oA c y
  /-- The outer collar goes to the first disc, the radius to its logarithm. -/
  collapse_outer : ∀ r θ, 0 < r → r < ε → c (φ (polar (Real.exp r) θ)) = i true (polar r θ)
  /-- The inner collar goes to the second disc, the radius to minus its logarithm. -/
  collapse_inner : ∀ r θ, -ε < r → r < 0 →
    c (φ (polar (Real.exp r) θ)) = i false (polar (-r) θ)

/-- **A surface can be cut along an embedded circle with a shell.** -/
theorem exists_isCutAlong [T2Space P] [CompactSpace P] (o : Orientation (𝓡 2) P) {φ : E₂ → P}
    {R : ℝ} (hR : 1 < R)
    (hφ : IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R})
    (hinj : InjOn φ {x | R⁻¹ < ‖x‖ ∧ ‖x‖ < R}) :
    ∃ (A : ClosedOrientedManifold 2) (i : Bool → E₂ → A.carrier) (ε : ℝ) (c : P → A.carrier),
      IsCutAlong o φ A.orientation i R ε c := by
  classical
  have hrank : 1 < Module.rank ℝ E₂ := Module.one_lt_rank_of_one_lt_finrank (by simp)
  obtain ⟨A, tA, cA, mA, j, i, hT2, hC, hil, hiinj, hjl, hjinj, hjimg, hjt, hjf, hor⟩ :=
    Manifold.exists_cutCapped (ι := Unit) (φ := fun _ => φ) hR (fun _ => hφ)
      (fun x hx y hy h => Prod.ext (Subsingleton.elim _ _) (hinj hx.2 hy.2 h))
  obtain ⟨o₀⟩ := hor hrank ⟨o⟩
  set d : Bool → E₂ → A := fun k => i ((), k) with hd
  have hdl : ∀ k, ∀ x ∈ ball (0 : E₂) R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (d k) x :=
    fun k x hx => hil _ ⟨x, hx⟩
  have hdinj : ∀ {k l : Bool} {x y : E₂}, ‖x‖ < R → ‖y‖ < R → d k x = d l y → k = l ∧ x = y := by
    intro k l x y hx hy h
    have := hiinj (x₁ := (((), k), x)) ⟨trivial, mem_ball_zero_iff.2 hx⟩
      (x₂ := (((), l), y)) ⟨trivial, mem_ball_zero_iff.2 hy⟩ h
    simpa using this
  have hR0 : (0 : ℝ) < R := zero_lt_one.trans hR
  -- the part of the complement of the discs
  set O : Set A := (⋃ k, i k '' closedBall 0 1)ᶜ with hO
  have hcap : ∀ {z : Unit × Bool}, z = ((), z.2) := fun {z} => Prod.ext (Subsingleton.elim _ _) rfl
  have hmem : ∀ {k : Bool} {x : E₂}, ‖x‖ < R → (d k x ∈ O ↔ 1 < ‖x‖) := by
    intro k x hx
    refine ⟨fun h => not_le.1 fun hle => h (mem_iUnion.2 ⟨((), k), x,
      mem_closedBall_zero_iff.2 hle, rfl⟩), fun h hmem => ?_⟩
    obtain ⟨z, y, hy, he⟩ := mem_iUnion.1 hmem
    rw [hcap (z := z)] at he
    obtain ⟨-, rfl⟩ := hdinj ((mem_closedBall_zero_iff.1 hy).trans_lt hR) hx he
    exact absurd (mem_closedBall_zero_iff.1 hy) h.not_ge
  have hcont : ∀ k, ContinuousOn (d k) (ball 0 R) := fun k x hx =>
    (hdl k x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hclosed : ∀ {s : ℝ}, s < R → IsClosed (⋃ k, d k '' closedBall 0 s) := fun {s} hs =>
    (isCompact_iUnion fun k => (isCompact_closedBall _ _).image_of_continuousOn
      ((hcont k).mono (closedBall_subset_ball hs))).isClosed
  have hOo : IsOpen O := by
    rw [hO, show (⋃ k, i k '' closedBall 0 1) = ⋃ k, d k '' closedBall 0 1 from
      Set.ext fun x => ⟨fun hx => by
        obtain ⟨z, hz⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨z.2, by rwa [hcap (z := z)] at hz⟩, fun hx => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨((), k), hk⟩⟩]
    exact (hclosed hR).isOpen_compl
  have hjl' : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j x := fun x hx => hjl ⟨x, hx⟩
  -- the orientation
  have hDopen : ∀ k, IsOpen (d k '' ball 0 R) := fun k => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hdl k x hx
    have hopen := Φ.open_source.inter (isOpen_ball : IsOpen (ball (0 : E₂) R))
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hopen
      inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy.2, hΦ hy.1⟩
  have hshell : IsPreconnected {x : E₂ | 1 < ‖x‖ ∧ ‖x‖ < R} := by
    simpa using Manifold.isPreconnected_norm_sub_mem_Ioo hrank (0 : E₂) zero_le_one (b := R)
  obtain ⟨oA, hoA⟩ := exists_orientation_extension o₀ o hOo hjl' (fun k => d k '' ball 0 R)
    hDopen (fun k l ⟨_, ⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ => (hdinj (mem_ball_zero_iff.1 hx)
      (mem_ball_zero_iff.1 hy) (hxe.trans hye.symm)).1)
    (fun x hx => by
      obtain ⟨z, y, hy, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      exact ⟨z.2, y, closedBall_subset_ball hR hy, by rw [hcap (z := z)]⟩)
    (fun k => by
      rw [show d k '' ball 0 R ∩ O = d k '' {x | 1 < ‖x‖ ∧ ‖x‖ < R} from Set.ext fun y =>
        ⟨by rintro ⟨⟨x, hx, rfl⟩, hy⟩
            exact ⟨x, ⟨(hmem (mem_ball_zero_iff.1 hx)).1 hy, mem_ball_zero_iff.1 hx⟩, rfl⟩,
          by rintro ⟨x, ⟨h1, h2⟩, rfl⟩
             exact ⟨⟨x, mem_ball_zero_iff.2 h2, rfl⟩, (hmem h2).2 h1⟩⟩]
      exact hshell.image _ ((hcont k).mono fun x hx => mem_ball_zero_iff.2 hx.2))
  have hjt' : ∀ x, 1 < ‖x‖ → ‖x‖ < R → j (d true x) = φ x := fun x => hjt () x
  have hjf' : ∀ x, 1 < ‖x‖ → ‖x‖ < R →
      j (d false x) = φ (EuclideanGeometry.inversion 0 1 x) := fun x => hjf () x
  -- a point of the shell
  obtain ⟨b, hb1, hbR⟩ := exists_between hR
  obtain ⟨a, ha1, hab⟩ := exists_between hb1
  obtain ⟨r₀, hr₀, hr₀R⟩ := exists_between hbR
  set x₀ : E₂ := polar r₀ 0
  have hx₀ : ‖x₀‖ = r₀ := norm_polar (zero_le_one.trans (hb1.trans hr₀).le) 0
  have hr1 : 1 < r₀ := hb1.trans hr₀
  have hx₀R : x₀ ∈ ball (0 : E₂) R := mem_ball_zero_iff.2 (hx₀ ▸ hr₀R)
  -- the signs of the discs
  have hsign : ∃ w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂)),
      ∀ x ∈ ball (0 : E₂) R, (Orientation.ofModel (𝓡 2) w).PreservesAt oA (d true) x ∧
        (Orientation.ofModel (𝓡 2) w).PreservesAt (-oA) (d false) x := by
    obtain ⟨w, hw⟩ : ∃ w : _root_.Orientation ℝ E₂ (Fin (Module.finrank ℝ E₂)),
        ∀ x ∈ ball (0 : E₂) R, (Orientation.ofModel (𝓡 2) w).PreservesAt oA (d true) x := by
      rcases Orientation.forall_preservesAt_or_forall_neg
        (Orientation.ofModel (𝓡 2) (Module.finBasis ℝ E₂).orientation) oA
        (by simp : (1 : WithTop ℕ∞) ≤ ∞) (convex_ball (0 : E₂) R).isPreconnected (hdl true)
        with h | h
      · exact ⟨_, h⟩
      · exact ⟨-(Module.finBasis ℝ E₂).orientation, fun x hx => by
          rw [← Orientation.neg_ofModel]
          exact Orientation.preservesAt_neg_left_iff.2 (h x hx)⟩
    refine ⟨w, fun x hx => ⟨hw x hx, ?_⟩⟩
    rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel (𝓡 2) w) oA
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) (convex_ball (0 : E₂) R).isPreconnected (hdl false)
      with h | h
    swap
    · exact h x hx
    exfalso
    -- at the point of the shell the two discs differ by the inversion
    have hy1 : 1 < ‖x₀‖ := hx₀ ▸ hr1
    have hy2 : ‖x₀‖ < R := hx₀ ▸ hr₀R
    have hsh : {y : E₂ | 1 < ‖y‖ ∧ ‖y‖ < R} ∈ 𝓝 x₀ :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hy1, hy2⟩
    have hinv : EuclideanGeometry.inversion (0 : E₂) 1 x₀ ∈ {y : E₂ | R⁻¹ < ‖y‖ ∧ ‖y‖ < R} := by
      rw [inversion_polar (zero_lt_one.trans hr1), mem_ofPred_eq,
        norm_polar (inv_nonneg.2 (zero_le_one.trans hr1.le))]
      exact ⟨inv_strictAnti₀ (zero_lt_one.trans hr1) hr₀R, (inv_lt_one_of_one_lt₀ hr1).trans hR⟩
    have hj : ∀ k, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j (d k x₀) := fun k =>
      hjl' _ ((hmem hy2).2 hy1)
    have et : (Orientation.ofModel (𝓡 2) w).PreservesAt o φ x₀ :=
      ((hoA _ ((hmem hy2).2 hy1)).comp (hw x₀ hx₀R) ((hj true).mdifferentiableAt (by simp))
        ((hdl true x₀ hx₀R).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (by filter_upwards [hsh] with y hy using hjt' y hy.1 hy.2)
    have ef : (Orientation.ofModel (𝓡 2) w).PreservesAt o
        (φ ∘ EuclideanGeometry.inversion (0 : E₂) 1) x₀ :=
      ((hoA _ ((hmem hy2).2 hy1)).comp (h x₀ hx₀R) ((hj false).mdifferentiableAt (by simp))
        ((hdl false x₀ hx₀R).mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (by filter_upwards [hsh] with y hy using hjf' y hy.1 hy.2)
    have hsh' : IsPreconnected {y : E₂ | R⁻¹ < ‖y‖ ∧ ‖y‖ < R} := by
      simpa using Manifold.isPreconnected_norm_sub_mem_Ioo (b := R) hrank (0 : E₂)
        (inv_nonneg.2 hR0.le)
    rcases Orientation.forall_preservesAt_or_forall_neg (Orientation.ofModel (𝓡 2) w) o
      (by simp : (1 : WithTop ℕ∞) ≤ ∞) hsh' (fun y hy => hφ ⟨y, hy⟩) with hp | hp
    · have hx0 : x₀ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hy1)
      exact Orientation.PreservesAt.not_eventuallyEq_comp_inversion hx0 ef (hp _ hinv)
        ((hφ ⟨_, hinv⟩).mdifferentiableAt (by simp)) Filter.EventuallyEq.rfl
    · exact et.not_neg (hp x₀ ⟨(inv_lt_one_of_one_lt₀ hR).trans hy1, hy2⟩)
  -- the squash of the two discs onto their centres
  obtain ⟨K, hKl, hKb, hKlt, hKid, hKlog⟩ := exists_radial_squash (E := E₂) ha1 hab
  let σ : A → A := fun x =>
    if h : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = x then d h.choose.1 (K h.choose.2) else x
  have hσd : ∀ {k x}, ‖x‖ < R → σ (d k x) = d k (K x) := by
    intro k x hx
    have h : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = d k x := ⟨(k, x), hx, rfl⟩
    obtain ⟨e₁, e₂⟩ := hdinj h.choose_spec.1 hx h.choose_spec.2
    simp only [σ, dif_pos h, e₁, e₂]
  have hKR : ∀ {x : E₂}, 1 < ‖x‖ → ‖x‖ < R → ‖K x‖ < R := fun {x} h1 h2 => by
    rcases lt_or_ge ‖x‖ b with h | h
    · exact (hKlt x h1 h).trans hbR
    · rwa [hKid x h]
  have hσid : ∀ x, x ∉ ⋃ k, d k '' closedBall 0 b → σ x = x := by
    intro x hx
    by_cases h : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = x
    · obtain ⟨z, hz, rfl⟩ := h
      rw [hσd hz, hKid _ (not_lt.1 fun hlt => hx
        (mem_iUnion.2 ⟨z.1, z.2, mem_closedBall_zero_iff.2 hlt.le, rfl⟩))]
    · simp only [σ, dif_neg h]
  have hσev : ∀ x, x ∉ ⋃ k, d k '' closedBall 0 b → σ =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [(hclosed hbR).isOpen_compl.mem_nhds hx] with z hz using hσid z hz
  have hσl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ σ x := by
    intro x hx
    by_cases h : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = x
    · obtain ⟨⟨k, y⟩, hy, rfl⟩ := h
      have hy1 := (hmem hy).1 hx
      refine Manifold.isLocalDiffeomorphAt_of_comp_right (hdl k y (mem_ball_zero_iff.2 hy)) ?_
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((hKl y hy1).comp (𝓡 2) A (hdl k _ (mem_ball_zero_iff.2 (hKR hy1 hy)))) ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
        using (hσd hz).symm
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) A ∞).isLocalDiffeomorph x)
        (hσev x fun hm => h <| by
          obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hm
          exact ⟨(k, y), (mem_closedBall_zero_iff.1 hy).trans_lt hbR, rfl⟩).symm
  have hσo : ∀ x ∈ O, oA.PreservesAt oA σ x := by
    intro x hx
    by_cases h : x ∈ ⋃ k, d k '' closedBall 0 b
    · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 h
      have hyR : ‖y‖ < R := (mem_closedBall_zero_iff.1 hy).trans_lt hbR
      refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
        (by simp : (1 : WithTop ℕ∞) ≤ ∞)
        (hshell.image _ ((hcont k).mono fun z hz => mem_ball_zero_iff.2 hz.2)) ?_
        (x₀ := d k x₀) ⟨x₀, ⟨hx₀ ▸ hr1, hx₀ ▸ hr₀R⟩, rfl⟩ ?_
        ⟨y, ⟨(hmem hyR).1 hx, hyR⟩, rfl⟩
      · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
        exact hσl _ ((hmem hz2).2 hz1)
      · refine (Orientation.preservesAt_id oA _).congr_of_eventuallyEq (hσev _ fun hm => ?_).symm
        obtain ⟨l, z, hz, he⟩ := mem_iUnion.1 hm
        obtain ⟨-, rfl⟩ := hdinj ((mem_closedBall_zero_iff.1 hz).trans_lt hbR) (hx₀ ▸ hr₀R) he
        exact absurd (mem_closedBall_zero_iff.1 hz) (by rw [hx₀]; exact hr₀.not_ge)
    · exact (Orientation.preservesAt_id oA _).congr_of_eventuallyEq (hσev x h).symm
  have hσb : BijOn σ O {d true 0, d false 0}ᶜ := by
    have hctr : ∀ {k : Bool} {z : E₂}, ‖z‖ < R → z ≠ 0 →
        d k z ∉ ({d true 0, d false 0} : Set A) := by
      rintro k z hz hz0 (h | h) <;>
        exact hz0 (hdinj hz (by simpa using hR0) h).2
    have hout : ∀ {x}, (¬ ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = x) → σ x = x :=
      fun {x} h => by simp only [σ, dif_neg h]
    refine ⟨fun x hx => ?_, fun x hx y hy he => ?_, fun x hx => ?_⟩
    · by_cases h : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = x
      · obtain ⟨⟨k, z⟩, hz, rfl⟩ := h
        rw [hσd hz]
        exact hctr (hKR ((hmem hz).1 hx) hz) (hKb.mapsTo ((hmem hz).1 hx))
      · rw [hout h]
        rintro (rfl | rfl)
        · exact h ⟨(true, 0), by simpa using hR0, rfl⟩
        · exact h ⟨(false, 0), by simpa using hR0, rfl⟩
    · by_cases h : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = x <;>
        by_cases h' : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = y
      · obtain ⟨⟨k, z⟩, hz, rfl⟩ := h
        obtain ⟨⟨l, z'⟩, hz', rfl⟩ := h'
        have h1 := (hmem hz).1 hx
        have h1' := (hmem hz').1 hy
        rw [hσd hz, hσd hz'] at he
        obtain ⟨rfl, he'⟩ := hdinj (hKR h1 hz) (hKR h1' hz') he
        rw [hKb.injOn h1 h1' he']
      · obtain ⟨⟨k, z⟩, hz, rfl⟩ := h
        rw [hσd hz, hout h'] at he
        exact absurd ⟨(k, K z), hKR ((hmem hz).1 hx) hz, he⟩ h'
      · obtain ⟨⟨l, z'⟩, hz', rfl⟩ := h'
        rw [hσd hz', hout h] at he
        exact absurd ⟨(l, K z'), hKR ((hmem hz').1 hy) hz', he.symm⟩ h
      · rwa [hout h, hout h'] at he
    · by_cases h : ∃ z : Bool × E₂, ‖z.2‖ < R ∧ d z.1 z.2 = x
      · obtain ⟨⟨k, z⟩, hz, rfl⟩ := h
        have hz0 : z ≠ 0 := by
          rintro rfl
          exact hx (by cases k <;> simp)
        obtain ⟨y, hy, rfl⟩ := hKb.surjOn hz0
        have hyR : ‖y‖ < R := not_le.1 fun hle => by
          rw [hKid y (hbR.le.trans hle)] at hz
          exact absurd hz hle.not_gt
        exact ⟨d k y, (hmem hyR).2 hy, hσd hyR⟩
      · refine ⟨x, fun hm => h ?_, hout h⟩
        obtain ⟨z, y, hy, rfl⟩ := mem_iUnion.1 hm
        exact ⟨(z.2, y), (mem_closedBall_zero_iff.1 hy).trans_lt hR, by rw [hcap (z := z)]⟩
  -- the inverse of the map back, and the collapse
  set C : Set P := φ '' sphere 0 1 with hCdef
  have hC' : (⋃ _ : Unit, φ '' sphere (0 : E₂) 1) = C := iUnion_const _
  have hjb : BijOn j O Cᶜ := by
    rw [← hC', ← hjimg]
    exact hjinj.bijOn_image
  have : Nonempty A := ⟨d true 0⟩
  let jinv : P → A := invFunOn j O
  have hjinv : InvOn jinv j O Cᶜ := hjb.invOn_invFunOn
  have hjm : MapsTo jinv Cᶜ O := hjb.surjOn.mapsTo_invFunOn
  let c : P → A := fun y => if y ∈ C then d true 0 else σ (jinv y)
  have hCc : IsClosed C :=
    ((isCompact_sphere (0 : E₂) 1).image_of_continuousOn fun x hx =>
      (hφ ⟨x, by rw [mem_ofPred_eq, mem_sphere_zero_iff_norm.1 hx]
                 exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩⟩).contMDiffAt.continuousAt
        |>.continuousWithinAt).isClosed
  have hcev : ∀ y ∉ C, c =ᶠ[𝓝 y] σ ∘ jinv := fun y hy => by
    filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz using if_neg hz
  have hjid : ∀ x ∈ O, jinv ∘ j =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hOo.mem_nhds hx] with z hz using hjinv.1 hz
  have hjinvl : ∀ y ∉ C, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ jinv y := fun y hy => by
    have h := Manifold.isLocalDiffeomorphAt_of_comp_right (hjl' _ (hjm hy))
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) A ∞).isLocalDiffeomorph (jinv y)) (hjid _ (hjm hy)).symm)
    rwa [hjinv.2 hy] at h
  have hjinvo : ∀ y ∉ C, o.PreservesAt oA jinv y := fun y hy => by
    refine Orientation.PreservesAt.of_comp_left (g := j) (hoA _ (hjm hy)) ?_
      ((hjl' _ (hjm hy)).mdifferentiableAt (by simp)) ((hjinvl y hy).mdifferentiableAt (by simp))
    refine (Orientation.preservesAt_id o y).congr_of_eventuallyEq ?_
    filter_upwards [hCc.isOpen_compl.mem_nhds hy] with z hz using (hjinv.2 hz).symm
  have hjside : ∀ (k : Bool) (x : E₂) (y : P), 1 < ‖x‖ → ‖x‖ < R → j (d k x) = y → ‖x‖ ≤ a →
      c y = d k ((Real.log ‖x‖ / ‖x‖) • x) := by
    intro k x y h1 h2 hy hxa
    have hyC : y ∈ Cᶜ := hy ▸ hjb.mapsTo ((hmem h2).2 h1)
    show (if y ∈ C then d true 0 else σ (jinv y)) = _
    rw [if_neg hyC, ← hy, hjinv.1 ((hmem h2).2 h1), hσd h2, hKlog x hxa]
  refine ⟨{ carrier := A, orientation := oA }, d, Real.log a, c,
    ⟨hR0, Real.log_pos ha1, hdl, fun x hx y hy h => ?_, hsign, fun y hy => if_pos hy, ?_,
      fun y hy => ?_, fun y hy => ?_, fun r θ hr hra => ?_, fun r θ hra hr => ?_⟩⟩
  · obtain ⟨e₁, e₂⟩ := hdinj (mem_ball_zero_iff.1 hx.2) (mem_ball_zero_iff.1 hy.2) h
    exact Prod.ext e₁ e₂
  · exact ((hσb.comp (hjb.invOn_invFunOn.symm.bijOn hjm hjb.mapsTo)).congr
      fun y hy => (if_neg hy).symm)
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((hjinvl y hy).comp (𝓡 2) A (hσl _ (hjm hy))) (hcev y hy).symm
  · exact (((hσo _ (hjm hy)).comp (hjinvo y hy) ((hσl _ (hjm hy)).mdifferentiableAt (by simp))
      ((hjinvl y hy).mdifferentiableAt (by simp)))).congr_of_eventuallyEq (hcev y hy).symm
  · have hn : ‖polar (Real.exp r) θ‖ = Real.exp r := norm_polar (Real.exp_pos r).le θ
    have h1 : 1 < Real.exp r := Real.one_lt_exp_iff.2 hr
    have ha' : Real.exp r ≤ a := by
      rw [← Real.exp_log (zero_lt_one.trans ha1)]
      exact Real.exp_le_exp.2 hra.le
    rw [hjside true (polar (Real.exp r) θ) _ (hn.symm ▸ h1)
      (hn.symm ▸ ha'.trans_lt (hab.trans hbR)) (hjt' _ (hn.symm ▸ h1)
      (hn.symm ▸ ha'.trans_lt (hab.trans hbR))) (hn.symm ▸ ha'), hn, Real.log_exp, smul_polar,
      div_mul_cancel₀ _ (Real.exp_pos r).ne']
  · have hn : ‖polar (Real.exp (-r)) θ‖ = Real.exp (-r) := norm_polar (Real.exp_pos _).le θ
    have h1 : 1 < Real.exp (-r) := Real.one_lt_exp_iff.2 (neg_pos.2 hr)
    have ha' : Real.exp (-r) ≤ a := by
      rw [← Real.exp_log (zero_lt_one.trans ha1)]
      exact Real.exp_le_exp.2 (by linarith)
    have hy : j (d false (polar (Real.exp (-r)) θ)) = φ (polar (Real.exp r) θ) := by
      rw [hjf' _ (hn.symm ▸ h1) (hn.symm ▸ ha'.trans_lt (hab.trans hbR)),
        inversion_polar (Real.exp_pos _), Real.exp_neg, inv_inv]
    rw [hjside false (polar (Real.exp (-r)) θ) _ (hn.symm ▸ h1)
      (hn.symm ▸ ha'.trans_lt (hab.trans hbR)) hy (hn.symm ▸ ha'), hn, Real.log_exp, smul_polar,
      div_mul_cancel₀ _ (Real.exp_pos _).ne']

end FarTopology.ConformalBlocks.CurveGlueing

end
