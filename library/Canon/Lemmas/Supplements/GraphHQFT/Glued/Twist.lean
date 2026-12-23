/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Turn
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Collar
import Canon.Lemmas.Supplements.GraphHQFT.Tiles.Ends
import Canon.Lemmas.FurtherProofs.Exterior.PointExtension

/-!
# Squares of two graphs around the same marked points

Two coloured graphs have ends at the same coloured surface.  The squares in which arcs of the first
graph end are turned by an isotopy into those of the second graph.  On the way they are off the base
points.

## Main definitions

* `Supplements.GraphHQFT.Twist`: the squares of both graphs and the isotopy.

## Main results

* `Supplements.GraphHQFT.nonempty_twist`: the isotopy exists.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory TensorCat HQFT Clasper
open FurtherTheory.GraphHQFT Manifold MonotoneInterpolation FurtherTheorems.GraphHQFT.Thickening
open FurtherTheorems.GraphHQFT (unitTile)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

/-- A function that stretches the middle third of the unit interval to the whole interval, and the
line to an interval that is only a little longer. -/
theorem exists_middleStretch {r : ℝ} (hr : 0 < r) : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ t, 0 < deriv θ t) ∧ (∀ s ∈ Icc (0 : ℝ) 1, θ ((1 + s) / 3) = s) ∧
      ∀ t, θ t ∈ Ioo (-r) (1 + r) := by
  obtain ⟨κ, hκ, hκd, hκi, hκl⟩ := exists_contDiff_squeeze hr
  have hm : StrictMono κ := strictMono_of_deriv_pos hκd
  let g : ℝ → ℝ := fun x => 1 - r / 4 + κ (x - 1 + r / 4)
  have hg : ∀ x, HasDerivAt g (deriv κ (x - 1 + r / 4) * 1) x := fun x =>
    ((hasDerivAt_of_contDiff hκ (x - 1 + r / 4)).comp x
      (((hasDerivAt_id x).sub_const 1).add_const (r / 4))).const_add (1 - r / 4)
  have hgs : ContDiff ℝ ∞ g := by fun_prop
  have hgi : ∀ x ≤ 1, g x = x := fun x hx => by
    simp only [g]
    rw [hκi _ (by linarith)]
    ring
  have hgm : StrictMono g := fun x y h => by
    have := hm (show x - 1 + r / 4 < y - 1 + r / 4 by linarith)
    simp only [g]
    linarith
  have hgl : ∀ x, g x < 1 + r := fun x => by
    have := hκl (x - 1 + r / 4)
    simp only [g]
    linarith
  refine ⟨fun t => 1 - g (1 - g (3 * t - 1)), by fun_prop, fun t => ?_, fun s hs => ?_, fun t => ?_⟩
  · have h₁ : HasDerivAt (fun t : ℝ => 3 * t - 1) 3 t := by
      simpa using ((hasDerivAt_id t).const_mul 3).sub_const 1
    have h₂ := ((hg _).comp t (((hg (3 * t - 1)).comp t h₁).const_sub 1)).const_sub 1
    rw [show deriv (fun t => 1 - g (1 - g (3 * t - 1))) t = _ from h₂.deriv]
    have := mul_pos (hκd (1 - g (3 * t - 1) - 1 + r / 4)) (hκd (3 * t - 1 - 1 + r / 4))
    simp only [Function.comp_apply]
    linarith
  · show 1 - g (1 - g (3 * ((1 + s) / 3) - 1)) = s
    rw [show 3 * ((1 + s) / 3) - 1 = s by ring, hgi s hs.2, hgi _ (by linarith [hs.1])]
    ring
  · refine ⟨by linarith [hgl (1 - g (3 * t - 1))], ?_⟩
    show 1 - g (1 - g (3 * t - 1)) < 1 + r
    rcases le_total 0 (g (3 * t - 1)) with h | h
    · rw [hgi (1 - g (3 * t - 1)) (by linarith)]
      linarith [hgl (3 * t - 1)]
    · have := hgm.monotone (show (1 : ℝ) ≤ 1 - g (3 * t - 1) by linarith)
      rw [hgi 1 le_rfl] at this
      linarith

/-- A change of the first coordinate of the plane is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_prodMap_id {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {q : ℝ × ℝ}
    (hd : 0 < deriv θ q.1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.map θ id) q := by
  have h : HasFDerivAt (Prod.map θ id) ((deriv θ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    ((hasDerivAt_of_contDiff hθ q.1).comp_hasFDerivAt q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall fun y => (hθ.prodMap contDiff_id).contMDiff y) ?_
  rw [mfderiv_eq_fderiv, h.fderiv]
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_,
    fun v => ⟨((deriv θ q.1)⁻¹ * v.1, v.2), ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    exact Prod.ext ((mul_eq_zero.1 h₁).resolve_left hd.ne') h₂
  · exact Prod.ext (mul_inv_cancel_left₀ hd.ne' _) rfl

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {Q : Bool → ColouredXGraph S φ} {o : Bool → Bool}

/-- **The squares of two coloured graphs** around the marked points of a surface, in which arcs of
these graphs end, and an isotopy of the surface that turns the squares of the first graph into those
of the second one.  The squares of the first graph are thirds of wider ones, which are off the base
points at the time `1 / 2`. -/
structure Twist (f : ∀ b, M.EndIso (Q b) (o b)) where
  /-- The squares in which arcs end. -/
  tile : Bool → M.marks → ℝ × ℝ → M.M
  endsIn : ∀ b, (f b).EndsIn (tile b)
  tile_ray : ∀ b a, ∃ D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun z => tile b a (1 / 2, z)) 0 D ∧
      ∃ l > (0 : ℝ), D 1 = l • (M.direction a).someVector
  /-- The wider squares. -/
  square : M.marks → ℝ × ℝ → M.M
  /-- Neighbourhoods of the unit square. -/
  dom : M.marks → Set (ℝ × ℝ)
  isOpen_dom : ∀ a, IsOpen (dom a)
  subset_dom : ∀ a, unitTile ⊆ dom a
  isLocalDiffeomorphAt : ∀ a, ∀ q ∈ dom a, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (square a) q
  injOn : ∀ a, InjOn (square a) (dom a)
  disjoint : Pairwise fun a b => Disjoint (square a '' dom a) (square b '' dom b)
  square_eq : ∀ a, ∀ q ∈ unitTile, square a ((1 + q.1) / 3, q.2) = tile false a q
  /-- The isotopy. -/
  isotopy : SupportedIsotopy (𝓡 2) M.M
  isotopy_of_le : ∀ t ≤ 0, ∀ m, isotopy.toFun t m = m
  isotopy_of_ge : ∀ t ≥ 1, ∀ a, ∀ q ∈ unitTile, isotopy.toFun t (tile false a q) = tile true a q
  notMem_basepoints : ∀ a, ∀ q ∈ unitTile, isotopy.toFun (1 / 2) (square a q) ∉ M.basepoints
  keepsRay : ∀ t (a : M.marks),
    KeepsRay (𝓡 2) (isotopy.toFun t) (a : M.M) (M.direction a).someVector

/-- **There are such squares and such an isotopy.** -/
theorem nonempty_twist (f : ∀ b, M.EndIso (Q b) (o b)) : Nonempty (Twist f) := by
  have := M.finite_marks.to_subtype
  choose T hT hm hr hd hf using fun b => (f b).exists_squares
  obtain ⟨ψ, hψ₀, hψ, hψr⟩ := exists_isotopy_through (hT false) (hT true)
    (fun a => (hm false a).trans (hm true a).symm) (fun a => (M.direction a).someVector_ne_zero)
    (hr false) (hr true) (hd false) (hd true)
    (HQFTExterior.finite_basepoints M.toPointedClosedManifold).isClosed.isOpen_compl fun a h =>
      disjoint_left.1 M.disjoint_marks a.2 (hm false a ▸ h)
  obtain ⟨V, hV, hV₁, hVd, -⟩ := exists_isPatch_isTile (hT false) (hd false) isClosed_empty
    fun _ => disjoint_empty _
  -- the part of the squares that is carried off the base points
  let O : M.marks → Set (ℝ × ℝ) := fun a => V a ∩ (ψ.toFun (1 / 2) ∘ T false a) ⁻¹' M.basepointsᶜ
  have hO : ∀ a, IsOpen (O a) := fun a => ((ψ.contMDiff _).continuous.comp_continuousOn
    (hV a).contMDiffOn.continuousOn).isOpen_inter_preimage (hV a).isOpen
      (HQFTExterior.finite_basepoints M.toPointedClosedManifold).isClosed.isOpen_compl
  have hO₁ : ∀ a, unitTile ⊆ O a := fun a q hq =>
    ⟨hV₁ a hq, ((hψ a).self_of_nhdsSet q hq).1 _ (by norm_num)⟩
  obtain ⟨r, hr₀, hrO⟩ :
      ∃ r > 0, ∀ x ∈ Ioo (-r) (1 + r), ∀ z ∈ Icc (-1 : ℝ) 1, ∀ a, (x, z) ∈ O a := by
    obtain ⟨r, hr₀, h⟩ := isCompact_unitTile.exists_thickening_subset_open
      (isOpen_iInter_of_finite hO) (subset_iInter hO₁)
    refine ⟨r, hr₀, fun x hx z hz => mem_iInter.1 (h (Metric.mem_thickening_iff.2
      ⟨(max 0 (min 1 x), z), ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hz⟩, ?_⟩))⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
    rcases max_cases 0 (min 1 x) with h₁ | h₁ <;> rcases min_cases 1 x with h₂ | h₂ <;>
      constructor <;> linarith [hx.1, hx.2]
  obtain ⟨θ, hθ, hθd, hθ₁, hθr⟩ := exists_middleStretch hr₀
  let Θ : ℝ × ℝ → ℝ × ℝ := Prod.map θ id
  exact ⟨{
    tile := T
    endsIn := fun b a q hq => (hf b a).self_of_nhdsSet q hq
    tile_ray := fun b a => by
      have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
      obtain ⟨V, hV, hV₁, hs, -, ho⟩ := hT b a
      obtain ⟨A, hA, -⟩ := ho _ (hV₁ hc)
      have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z : ℝ => ((1 / 2, z) : ℝ × ℝ)) 0
          (.inr ℝ ℝ ℝ) := (hasFDerivAt_prodMk_right (1 / 2 : ℝ) (0 : ℝ)).hasMFDerivAt
      refine ⟨_, ((hs.contMDiffAt (hV.mem_nhds (hV₁ hc))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp 0 h₁, (hr b a).exists_pos_right ?_
          (M.direction a).someVector_ne_zero⟩
      exact fun h => one_ne_zero (congrArg Prod.snd ((map_eq_zero_iff A A.injective).1
        ((hA (0, 1)).trans h)))
    square := fun a => T false a ∘ Θ
    dom := fun a => Θ ⁻¹' O a
    isOpen_dom := fun a => (hO a).preimage (hθ.continuous.prodMap continuous_id)
    subset_dom := fun a q hq => hrO _ (hθr _) _ hq.2 a
    isLocalDiffeomorphAt := fun a q hq => (isLocalDiffeomorphAt_prodMap_id hθ (hθd q.1)).comp _ _
      (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (mem_of_superset ((hV a).isOpen.mem_nhds hq.1) fun y hy =>
          (hV a).contMDiffOn.contMDiffAt ((hV a).isOpen.mem_nhds hy)) ((hV a).bijective _ hq.1))
    injOn := fun a q hq q' hq' h => (strictMono_of_deriv_pos hθd).injective.prodMap injective_id
      ((hV a).injOn hq.1 hq'.1 h)
    disjoint := fun a b hab => (hVd hab).mono
      (image_comp (T false a) Θ _ ▸ image_mono (image_subset_iff.2 fun q hq => hq.1))
      (image_comp (T false b) Θ _ ▸ image_mono (image_subset_iff.2 fun q hq => hq.1))
    square_eq := fun a q hq => congrArg (T false a) (Prod.ext (hθ₁ q.1 hq.1) rfl)
    isotopy := ψ
    isotopy_of_le := fun t ht => hψ₀ t (by linarith)
    isotopy_of_ge := fun t ht a q hq => ((hψ a).self_of_nhdsSet q hq).2 t (by linarith)
    notMem_basepoints := fun a q hq => (hrO _ (hθr _) _ hq.2 a).2
    keepsRay := fun t a => hm false a ▸ hψr a t }⟩

end Supplements.GraphHQFT
