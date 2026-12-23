/-
The order of the ends of a boundary tangle of the strip on a wall: the wall move which puts the
ends on a wall in the order of their heights.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Skein.BigonCollarStd
import Canon.Lemmas.Skein.Wall.ChartShrink

/-!
# The order of the ends on a wall of the strip

The ends of a boundary tangle of the strip `[0, 1] × ℝ` on a wall `x = w` are *in order* when
the second coordinate increases with the height.  A wall move
`((x, y), h) ↦ ((x, y + χ(x) τ(h)), h)` (`Skein.Bigon.wallMove`), with `χ` a cutoff at the wall
and `τ` constant on the heights of each end, brings them in order: the new second coordinate of
an end is an increasing function of its height.  The shift `τ` can be taken zero on a given
interval of heights which no end on the wall has, so that the move is the identity on a box at
the wall with these heights, and the ends below the box come before a given bound, the ends
above it after another one: the box is then *in a gap* of the ends.

## Main definitions and results

* `Skein.Bigon.IsWallOrdered`, `Skein.Bigon.IsWallGap`: the ends on a wall are in order; the
  half-ball of a chart at the wall is in a gap of the ends.
* `Skein.Bigon.IsTangleParam.comp_wallShear`, `Skein.Bigon.IsTangleParam.isotopicB_wallMove`: a
  shear along the walls which is constant along the ends is an isotopy.
* `Skein.Bigon.exists_contDiff_eq_of_pairwise_disjoint`: a smooth function with given values on
  finitely many pairwise disjoint compact intervals.
* `Skein.Bigon.exists_wallOrder_shear`: the shear which brings the ends on a wall in order.
* `Skein.Bigon.exists_heightShrink`: the heights of a half-ball shrunk to a little more than
  the heights of its picture.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

namespace Bigon

/-- The ends of the arcs `a` on the wall `x = e` of the strip are *in order*: of two ends on this
wall the higher one has the larger second coordinate. -/
def IsWallOrdered {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : ℝ) : Prop :=
  ∀ (j j' : Fin m) (b b' : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = e →
    ((a j' (endParam b', 0)).1.1 : ℝ) = e →
    (a j (endParam b, 0)).2 < (a j' (endParam b', 0)).2 →
    (a j (endParam b, 0)).1.2 < (a j' (endParam b', 0)).1.2

/-- The half-ball of the chart `ψ`, `f` at a wall of the strip lies *in a gap* of the ends of
the arcs `a` on this wall: every end is either below the heights of the half-ball and before
its points of the wall, or above the heights and after the points. -/
def IsWallGap {m : ℕ} (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (ψ : EuclideanHalfSpace 2 → Icc (0 : ℝ) 1 × ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = ((ψ 0).1 : ℝ) →
    ((a j (endParam b, 0)).2 < f (-3) ∧ ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 → |x.1 1| ≤ 3 →
        (a j (endParam b, 0)).1.2 < (ψ x).2) ∨
      (f 3 < (a j (endParam b, 0)).2 ∧ ∀ x : EuclideanHalfSpace 2, x.1 0 = 0 → |x.1 1| ≤ 3 →
        (ψ x).2 < (a j (endParam b, 0)).1.2)

/-! ### Shears along the walls -/

section Shear

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- A shear along the walls of the strip which is constant along every end of a boundary tangle
carries its parametrisation to a parametrisation of a boundary tangle. -/
theorem IsTangleParam.comp_wallShear
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {B : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2)
    (hend : ∀ e : Fin m × Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
      B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2 =
        B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2) (u : ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
      (fun i => wallMove B (fun _ _ => 0) u ∘ c i)
      (fun j => wallMove B (fun _ _ => 0) u ∘ a j) := by
  have h0 : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℝ) := contDiff_const
  have hid : ∀ x : ℝ, (fun z : ℝ => z + u * (fun _ _ => (0 : ℝ)) x z) = id := fun x => by
    funext z
    simp
  have hendF : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      (wallMove B (fun _ _ => 0) u (a e.1 (endParam e.2, s))).1 ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∧
        (wallMove B (fun _ _ => 0) u (a e.1 (endParam e.2, s))).1 =
          (wallMove B (fun _ _ => 0) u (a e.1 (endParam e.2, 0))).1 := by
    intro e s hs
    have h1 := h.2.1 e.1 _ (endParam_mem e.2) s hs
    refine ⟨(mem_boundary_strip_iff (wallMove B (fun _ _ => 0) u (a e.1 (endParam e.2, s))).1).2
      ((mem_boundary_strip_iff (a e.1 (endParam e.2, s)).1).1 h1.1), ?_⟩
    show ((a e.1 (endParam e.2, s)).1.1, (a e.1 (endParam e.2, s)).1.2 +
        u * B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2) =
      ((a e.1 (endParam e.2, 0)).1.1, (a e.1 (endParam e.2, 0)).1.2 +
        u * B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2)
    rw [hend e s hs, h1.2]
  have hupF : ∀ e : Fin m × Bool,
      StrictMonoOn (fun s => (wallMove B (fun _ _ => 0) u (a e.1 (endParam e.2, s))).2)
        (Icc (-1) 1) := by
    intro e s hs s' hs' hlt
    have hh := h.2.2.1 e.1 _ (endParam_mem e.2) hs hs' hlt
    show (a e.1 (endParam e.2, s)).2 + u * 0 < (a e.1 (endParam e.2, s')).2 + u * 0
    simpa using hh
  refine h.comp_of_mem_boundary_iff (contMDiff_wallMove_apply hB h0 u)
    (injective_wallMove fun x => by rw [hid x]; exact strictMono_id)
    (injective_mfderiv_wallMove hB h0 fun x z => by rw [hid x]; simp)
    (wallMove_mem_boundary_iff B _ u) ?_ ?_ ?_
  · rintro j t (rfl | rfl) s hs
    · exact hendF (j, false) s hs
    · exact hendF (j, true) s hs
  · rintro j t (rfl | rfl)
    · exact hupF (j, false)
    · exact hupF (j, true)
  · intro p hp q hq hpb hqb hcomp hheq
    have hpX : p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.1 hpb
    have hqX : q.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      TangleStack.mem_boundary_prod_real_iff.1 hqb
    have hpX' : (wallMove B (fun _ _ => 0) u p).1 ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (mem_boundary_strip_iff (wallMove B (fun _ _ => 0) u p).1).2
        ((mem_boundary_strip_iff p.1).1 hpX)
    have hqX' : (wallMove B (fun _ _ => 0) u q).1 ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
      (mem_boundary_strip_iff (wallMove B (fun _ _ => 0) u q).1).2
        ((mem_boundary_strip_iff q.1).1 hqX)
    rw [connectedComponentIn_boundary_strip hpX', connectedComponentIn_boundary_strip hqX']
      at hcomp
    have hx : (p.1.1 : ℝ) = q.1.1 := by
      have h1 : (wallMove B (fun _ _ => 0) u p).1 ∈
          {z : (Icc (0 : ℝ) 1 × ℝ) | (z.1 : ℝ) = ((wallMove B (fun _ _ => 0) u q).1.1 : ℝ)} := by
        rw [← hcomp]
        rfl
      exact h1
    have hz : p.2 = q.2 := by
      have h2 : p.2 + u * 0 = q.2 + u * 0 := hheq
      simpa using h2
    refine h.2.2.2 p hp q hq hpb hqb ?_ hz
    rw [connectedComponentIn_boundary_strip hpX, connectedComponentIn_boundary_strip hqX, hx]

/-- A shear along the walls of the strip which is constant along every end of a stated tangle
moves it by an isotopy. -/
theorem IsTangleParam.isotopicB_wallMove
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {B : ℝ → ℝ → ℝ}
    (hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2)
    (hend : ∀ e : Fin m × Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
      B (a e.1 (endParam e.2, s)).1.1 (a e.1 (endParam e.2, s)).2 =
        B (a e.1 (endParam e.2, 0)).1.1 (a e.1 (endParam e.2, 0)).2) (σ : Fin m → Bool → ℤˣ) :
    (StatedTangle.ofParam h σ).IsotopicB
      (StatedTangle.ofParam (IsTangleParam.comp_wallShear h hB hend 1) σ) :=
  h.isotopicB_comp (contMDiff_wallMove hB (Z := fun _ _ => 0) contDiff_const) (wallMove_zero B _)
    (fun u _ => IsTangleParam.comp_wallShear h hB hend u) σ

end Shear

/-! ### A smooth function with given values on disjoint closed sets -/

section Values

variable {ι : Type*} [Finite ι]

/-- A smooth function of the line with given constant values on finitely many pairwise disjoint
closed sets. -/
theorem exists_contDiff_eq_of_pairwise_disjoint {K : ι → Set ℝ} (hK : ∀ i, IsClosed (K i))
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) (d : ι → ℝ) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ∀ i, ∀ z ∈ K i, τ z = d i := by
  classical
  cases nonempty_fintype ι
  have hex : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ z ∈ K i, φ z = 1) ∧
      ∀ j, j ≠ i → ∀ z ∈ K j, φ z = 0 := by
    intro i
    have hcl : IsClosed (⋃ j ∈ {j : ι | j ≠ i}, K j) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => hK j
    have hdis : Disjoint (⋃ j ∈ {j : ι | j ≠ i}, K j) (K i) := by
      rw [Set.disjoint_left]
      intro z hz hzi
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
      exact Set.disjoint_left.1 (hd hj) hzj hzi
    obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ, ℝ) hcl
      (hK i) hdis
    exact ⟨φ, φ.contMDiff.contDiff, fun z hz => h1 hz,
      fun j hj z hz => h0 (mem_biUnion (x := j) hj hz)⟩
  choose φ hφ hφ1 hφ0 using hex
  refine ⟨fun z => ∑ i, d i * φ i z, ContDiff.sum fun i _ => contDiff_const.mul (hφ i),
    fun i z hz => ?_⟩
  show ∑ j, d j * φ j z = d i
  rw [Finset.sum_eq_single i]
  · rw [hφ1 i z hz, mul_one]
  · intro j _ hj
    rw [hφ0 j i (Ne.symm hj) z hz, mul_zero]
  · intro hne
    exact absurd (Finset.mem_univ _) hne

/-- A function which is constant on each of finitely many pairwise disjoint closed sets is
constant on every preconnected subset of their union. -/
theorem eq_of_isPreconnected_of_pairwise_disjoint {α β : Type*} [TopologicalSpace α]
    {K : ι → Set α} (hK : ∀ i, IsClosed (K i)) (hd : Pairwise fun i j => Disjoint (K i) (K j))
    {τ : α → β} {d : ι → β} (hτ : ∀ i, ∀ z ∈ K i, τ z = d i) {V : Set α}
    (hV : IsPreconnected V) (hsub : V ⊆ ⋃ i, K i) {z z' : α} (hz : z ∈ V) (hz' : z' ∈ V) :
    τ z = τ z' := by
  obtain ⟨i, hzi⟩ := mem_iUnion.1 (hsub hz)
  have hVi : V ⊆ K i := by
    intro q hq
    by_contra hq'
    have hcover : V ⊆ K i ∪ ⋃ j ∈ {j : ι | j ≠ i}, K j := by
      intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.1 (hsub hx)
      by_cases hj : j = i
      · exact Or.inl (hj ▸ hxj)
      · exact Or.inr (mem_biUnion (x := j) hj hxj)
    have hclosed : IsClosed (⋃ j ∈ {j : ι | j ≠ i}, K j) :=
      (Set.toFinite _).isClosed_biUnion fun j _ => hK j
    obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hV _ _ (hK i) hclosed hcover
      ⟨z, hz, hzi⟩ ⟨q, hq, (hcover hq).resolve_left hq'⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxB
    exact Set.disjoint_left.1 (hd hj) hxj hxA
  rw [hτ i z hzi, hτ i z' (hVi hz')]

end Values

/-! ### The shear which brings the ends on a wall in order -/

section Order

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The shift along a wall.**  For a boundary tangle of the strip, a wall `x = w`, an interval
`[α, β]` of heights which no end on this wall has and a function `ρ`, there is a smooth function
`τ` of the height which vanishes on `[α, β]`, is constant on the heights of each end on the
wall, and shifts the end of middle height `z` to the point of second coordinate `ρ z`.  It is
constant on every connected set of heights of `[α, β]` and of the ends on the wall. -/
theorem exists_wallShift
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (w : ℝ) {α β : ℝ} (ρ : ℝ → ℝ)
    (hfree : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      ∀ p ∈ endSegment a e, p.2 ∉ Icc α β) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ z ∈ Icc α β, τ z = 0) ∧
      (∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
        ∀ p ∈ endSegment a e, p.1.2 + τ p.2 = ρ (a e.1 (endParam e.2, 0)).2) ∧
      ∀ V : Set ℝ, IsPreconnected V →
        (∀ z ∈ V, z ∈ Icc α β ∨ ∃ e : Fin m × Bool,
          ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w ∧ ∃ p ∈ endSegment a e, p.2 = z) →
        ∀ z ∈ V, ∀ z' ∈ V, τ z = τ z' := by
  classical
  let ι : Type := Option {e : Fin m × Bool // ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w}
  let K : ι → Set ℝ := fun i => i.elim (Icc α β) fun e => Prod.snd '' endSegment a e.1
  let d : ι → ℝ := fun i => i.elim 0 fun e =>
    ρ (a e.1.1 (endParam e.1.2, 0)).2 - (a e.1.1 (endParam e.1.2, 0)).1.2
  have hK : ∀ i, IsClosed (K i) := by
    rintro (_ | e)
    · exact isClosed_Icc
    · exact ((h.isCompact_endSegment e.1).image continuous_snd).isClosed
  have hd : Pairwise fun i j => Disjoint (K i) (K j) := by
    rintro (_ | e) (_ | e') hne
    · exact absurd rfl hne
    · rw [Set.disjoint_left]
      rintro z hz ⟨p, hp, rfl⟩
      exact hfree e'.1 e'.2 p hp hz
    · rw [Set.disjoint_right]
      rintro z hz ⟨p, hp, rfl⟩
      exact hfree e.1 e.2 p hp hz
    · rw [Set.disjoint_left]
      rintro z ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
      obtain ⟨s, hs, rfl⟩ := hp
      obtain ⟨s', hs', rfl⟩ := hp'
      exact hne (congrArg some (Subtype.ext
        (IsTangleParam.end_height_ne h (e.2.trans e'.2.symm) hs hs' hpp'.symm)))
  obtain ⟨τ, hτ, hτK⟩ := exists_contDiff_eq_of_pairwise_disjoint hK hd d
  refine ⟨τ, hτ, fun z hz => hτK none z hz, fun e he p hp => ?_,
    fun V hV hsub z hz z' hz' => ?_⟩
  · have h1 : τ p.2 = ρ (a e.1 (endParam e.2, 0)).2 - (a e.1 (endParam e.2, 0)).1.2 :=
      hτK (some ⟨e, he⟩) p.2 ⟨p, hp, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hp
    have hy : (a e.1 (endParam e.2, s)).1.2 = (a e.1 (endParam e.2, 0)).1.2 := by
      rw [(h.2.1 e.1 _ (endParam_mem e.2) s hs).2]
    rw [h1, hy]
    ring
  · refine eq_of_isPreconnected_of_pairwise_disjoint hK hd hτK hV (fun x hx => ?_) hz hz'
    rcases hsub x hx with hx' | ⟨e, he, p, hp, rfl⟩
    · exact mem_iUnion.2 ⟨none, hx'⟩
    · exact mem_iUnion.2 ⟨some ⟨e, he⟩, p, hp, rfl⟩

/-- **The shear which brings the ends on a wall in order.**  For a boundary tangle of the
strip, a wall `x = w`, an interval `[α, β]` of heights which no end on this wall has and two
bounds `Ylo ≤ Yhi`, there is a smooth function `B` such that the shear
`((x, y), h) ↦ ((x, y + B x h), h)`

* is the identity at the heights of `[α, β]`;
* is constant along every end of every boundary tangle whose boundary points are, outside the
  heights of `[α, β]`, points of the given tangle;
* brings the ends on the wall in order, the ends below `α` before `Ylo` and the ends above `β`
  after `Yhi`. -/
theorem exists_wallOrder_shear
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {w : ℝ} (hw : w = 0 ∨ w = 1)
    {α β Ylo Yhi : ℝ} (hαβ : α ≤ β) (hY : Ylo ≤ Yhi)
    (hfree : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      ∀ p ∈ endSegment a e, p.2 ∉ Icc α β) :
    ∃ B : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun q : ℝ × ℝ => B q.1 q.2) ∧
      (∀ x z, z ∈ Icc α β → B x z = 0) ∧
      (∀ {n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
          {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ},
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a' →
        (∀ p ∈ bandSystemSet c' a',
          p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) × ℝ) →
          p.2 ∈ Icc α β ∨ p ∈ bandSystemSet c a) →
        ∀ e : Fin m' × Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
          B (a' e.1 (endParam e.2, s)).1.1 (a' e.1 (endParam e.2, s)).2 =
            B (a' e.1 (endParam e.2, 0)).1.1 (a' e.1 (endParam e.2, 0)).2) ∧
      IsWallOrdered (fun j => wallMove B (fun _ _ => 0) 1 ∘ a j) w ∧
      ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = w →
        ((a j (endParam b, 0)).2 < α ∧
            (wallMove B (fun _ _ => 0) 1 (a j (endParam b, 0))).1.2 < Ylo) ∨
          (β < (a j (endParam b, 0)).2 ∧
            Yhi < (wallMove B (fun _ _ => 0) 1 (a j (endParam b, 0))).1.2) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let ρ : ℝ → ℝ := fun z => if z < α then z - α + Ylo else z - β + Yhi
  have hρlo : ∀ z, z < α → ρ z = z - α + Ylo := fun z hz => if_pos hz
  have hρhi : ∀ z, β < z → ρ z = z - β + Yhi := fun z hz => if_neg (by linarith)
  obtain ⟨τ, hτ, hτ0, hτe, hτV⟩ := exists_wallShift h w ρ hfree
  have hcut1 : cutLeft ((w - w) ^ 2) = 1 := cutLeft_of_le (by norm_num)
  have hcut0 : ∀ x : ℝ, x = 0 ∨ x = 1 → x ≠ w → cutLeft ((x - w) ^ 2) = 0 := by
    intro x hx hne
    apply cutLeft_of_ge
    rcases hx with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl hne
    · norm_num
    · norm_num
    · exact absurd rfl hne
  -- the middle point of an end on the wall
  have hmid : ∀ (j : Fin m) (b : Bool), ((a j (endParam b, 0)).1.1 : ℝ) = w →
      (wallMove (fun x z => cutLeft ((x - w) ^ 2) * τ z) (fun _ _ => 0) 1
        (a j (endParam b, 0))).1.2 = ρ (a j (endParam b, 0)).2 ∧
      (a j (endParam b, 0)).2 ∉ Icc α β := by
    intro j b hj
    have hmem : a j (endParam b, 0) ∈ endSegment a (j, b) := ⟨0, h0, rfl⟩
    refine ⟨?_, hfree (j, b) hj _ hmem⟩
    show (a j (endParam b, 0)).1.2 +
      1 * (cutLeft ((((a j (endParam b, 0)).1.1 : ℝ) - w) ^ 2) * τ (a j (endParam b, 0)).2) = _
    rw [hj, hcut1, one_mul, one_mul]
    exact hτe (j, b) hj _ hmem
  refine ⟨fun x z => cutLeft ((x - w) ^ 2) * τ z,
    (contDiff_cutLeft.comp ((contDiff_fst.sub contDiff_const).pow 2)).mul (hτ.comp contDiff_snd),
    fun x z hz => by show cutLeft _ * τ z = 0; rw [hτ0 z hz, mul_zero], ?_, ?_, ?_⟩
  · intro n' m' c' a' h' hsub e s hs
    have h1 := h'.2.1 e.1 _ (endParam_mem e.2) s hs
    have hx : ((a' e.1 (endParam e.2, s)).1.1 : ℝ) = (a' e.1 (endParam e.2, 0)).1.1 := by
      rw [h1.2]
    show cutLeft ((((a' e.1 (endParam e.2, s)).1.1 : ℝ) - w) ^ 2) * τ _ =
      cutLeft ((((a' e.1 (endParam e.2, 0)).1.1 : ℝ) - w) ^ 2) * τ _
    rw [hx]
    by_cases hxw : ((a' e.1 (endParam e.2, 0)).1.1 : ℝ) = w
    · congr 1
      refine hτV (Prod.snd '' endSegment a' e)
        ((h'.isPreconnected_endSegment e).image _ continuous_snd.continuousOn) ?_ _
        ⟨_, ⟨s, hs, rfl⟩, rfl⟩ _ ⟨_, ⟨0, h0, rfl⟩, rfl⟩
      rintro _ ⟨p, hp, rfl⟩
      have hpB := h'.endSegment_subset e hp
      rcases hsub p hpB.1 hpB.2 with hz | hpc
      · exact Or.inl hz
      · obtain ⟨e₀, he₀⟩ := h.exists_mem_endSegment hpc hpB.2
        refine Or.inr ⟨e₀, ?_, p, he₀, rfl⟩
        obtain ⟨s₀, hs₀, hp0⟩ := he₀
        obtain ⟨s₁, hs₁, hp1⟩ := hp
        have hp0' : a e₀.1 (endParam e₀.2, s₀) = p := hp0
        have hp1' : a' e.1 (endParam e.2, s₁) = p := hp1
        rw [← (h.2.1 e₀.1 _ (endParam_mem e₀.2) s₀ hs₀).2, hp0', ← hp1',
          (h'.2.1 e.1 _ (endParam_mem e.2) s₁ hs₁).2, hxw]
    · have hb := (mem_boundary_strip_iff _).1 (h'.2.1 e.1 _ (endParam_mem e.2) 0 h0).1
      rw [hcut0 _ hb hxw, zero_mul, zero_mul]
  · intro j j' b b' hj hj' hlt
    have hj₀ : ((a j (endParam b, 0)).1.1 : ℝ) = w := hj
    have hj₀' : ((a j' (endParam b', 0)).1.1 : ℝ) = w := hj'
    have hlt' : (a j (endParam b, 0)).2 < (a j' (endParam b', 0)).2 := by
      have h2 : (a j (endParam b, 0)).2 + 1 * 0 < (a j' (endParam b', 0)).2 + 1 * 0 := hlt
      simpa using h2
    obtain ⟨e1, e2⟩ := hmid j b hj₀
    obtain ⟨e1', e2'⟩ := hmid j' b' hj₀'
    show (wallMove (fun x z => cutLeft ((x - w) ^ 2) * τ z) (fun _ _ => 0) 1
        (a j (endParam b, 0))).1.2 <
      (wallMove (fun x z => cutLeft ((x - w) ^ 2) * τ z) (fun _ _ => 0) 1
        (a j' (endParam b', 0))).1.2
    rw [e1, e1']
    rcases lt_or_ge (a j (endParam b, 0)).2 α with hlo | hge
    · rcases lt_or_ge (a j' (endParam b', 0)).2 α with hlo' | hge'
      · rw [hρlo _ hlo, hρlo _ hlo']
        linarith
      · have hhi' : β < (a j' (endParam b', 0)).2 := not_le.1 fun hle => e2' ⟨hge', hle⟩
        rw [hρlo _ hlo, hρhi _ hhi']
        linarith
    · have hhi : β < (a j (endParam b, 0)).2 := not_le.1 fun hle => e2 ⟨hge, hle⟩
      rw [hρhi _ hhi, hρhi _ (hhi.trans hlt')]
      linarith
  · intro j b hj
    obtain ⟨e1, e2⟩ := hmid j b hj
    rw [e1]
    rcases lt_or_ge (a j (endParam b, 0)).2 α with hlo | hge
    · refine Or.inl ⟨hlo, ?_⟩
      rw [hρlo _ hlo]
      linarith
    · have hhi : β < (a j (endParam b, 0)).2 := not_le.1 fun hle => e2 ⟨hge, hle⟩
      refine Or.inr ⟨hhi, ?_⟩
      rw [hρhi _ hhi]
      linarith

end Order

/-! ### The heights of a half-ball shrunk to those of its picture -/

section Shrink

/-- A smooth change of heights which is the identity on the heights `[-1/4, 5/4]` of the
standard pictures and carries the heights `[-3, 3]` of the standard half-ball into a given
neighbourhood of them. -/
theorem exists_heightShrink {a₀ b₀ : ℝ} (ha : a₀ ∈ Ioo (-3 : ℝ) (-1 / 4))
    (hb : b₀ ∈ Ioo (5 / 4 : ℝ) 3) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧
      (∀ t ∈ Icc (-1 / 4 : ℝ) (5 / 4), κ t = t) ∧ a₀ < κ (-3) ∧ κ 3 < b₀ := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  set a₁ : ℝ := (a₀ + -1 / 4) / 2 with ha₁
  set b₁ : ℝ := (b₀ + 5 / 4) / 2 with hb₁
  have hδa : 0 < (a₁ - a₀) / 3 := by rw [ha₁]; linarith
  have hδb : 0 < (b₀ - b₁) / 3 := by rw [hb₁]; linarith
  obtain ⟨φ₁, hφ₁, hd₁, hl₁, hr₁⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := a₁) (b := -1 / 4) (α₀ := (a₁ - a₀) / 3) (β₀ := a₁ - (a₁ - a₀) / 3 * a₁) (α₁ := 1)
    (β₁ := 0) (by rw [ha₁]; linarith) hδa one_pos (by rw [ha₁]; linarith)
  obtain ⟨φ₂, hφ₂, hd₂, hl₂, hr₂⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine
    (a := 5 / 4) (b := b₁) (α₀ := 1) (β₀ := 0) (α₁ := (b₀ - b₁) / 3)
    (β₁ := b₁ - (b₀ - b₁) / 3 * b₁) (by rw [hb₁]; linarith) one_pos hδb (by rw [hb₁]; linarith)
  have hder : ∀ t, HasDerivAt (fun t => φ₁ t + φ₂ t - t) (deriv φ₁ t + deriv φ₂ t - 1) t :=
    fun t => (((hφ₁.differentiable (by simp)) t).hasDerivAt.add
      ((hφ₂.differentiable (by simp)) t).hasDerivAt).sub (hasDerivAt_id t)
  refine ⟨fun t => φ₁ t + φ₂ t - t, (hφ₁.add hφ₂).sub contDiff_id, fun t => ?_,
    fun t ht => ?_, ?_, ?_⟩
  · rw [(hder t).deriv]
    rcases le_or_gt t 0 with h | h
    · have h2 : φ₂ =ᶠ[nhds t] fun t => 1 * t + 0 := by
        filter_upwards [Iio_mem_nhds (show t < 5 / 4 by linarith)] with x hx
        exact hl₂ x (le_of_lt hx)
      have h3 : deriv φ₂ t = 1 := by
        rw [h2.deriv_eq]
        simp
      rw [h3]
      linarith [hd₁ t]
    · have h2 : φ₁ =ᶠ[nhds t] fun t => 1 * t + 0 := by
        filter_upwards [Ioi_mem_nhds (show -1 / 4 < t by linarith)] with x hx
        exact hr₁ x (le_of_lt hx)
      have h3 : deriv φ₁ t = 1 := by
        rw [h2.deriv_eq]
        simp
      rw [h3]
      linarith [hd₂ t]
  · show φ₁ t + φ₂ t - t = t
    rw [hr₁ t ht.1, hl₂ t ht.2]
    ring
  · show a₀ < φ₁ (-3) + φ₂ (-3) - -3
    rw [hl₁ (-3) (by rw [ha₁]; linarith), hl₂ (-3) (by norm_num)]
    have h3 : 0 < 3 + a₁ := by rw [ha₁]; linarith
    have h4 : a₁ < 0 := by rw [ha₁]; linarith
    nlinarith
  · show φ₁ 3 + φ₂ 3 - 3 < b₀
    rw [hr₁ 3 (by norm_num), hr₂ 3 (by rw [hb₁]; linarith)]
    have h3 : 0 < 3 - b₁ := by rw [hb₁]; linarith
    have h4 : 0 < b₁ := by rw [hb₁]; linarith
    nlinarith

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The heights of the half-ball made free of ends.**  If no end of a boundary tangle of the
strip on the wall `x = w` has a height of the picture of a chart with the change of heights
`f`, then a change of heights `f ∘ κ` with the same picture has a half-ball none of whose
heights is the height of an end on this wall. -/
theorem exists_heightShrink_of_notMem
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (w : ℝ) {f : ℝ → ℝ}
    (hf : IsHeightChange f)
    (hfree : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      ∀ p ∈ endSegment a e, p.2 ∉ Icc (f (-1 / 4)) (f (5 / 4))) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧
      (∀ t ∈ Icc (-1 / 4 : ℝ) (5 / 4), κ t = t) ∧ -3 < κ (-3) ∧ κ 3 < 3 ∧
      ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
        ∀ p ∈ endSegment a e, p.2 ∉ Icc (f (κ (-3))) (f (κ 3)) := by
  have hfm : StrictMono f := strictMono_of_deriv_pos hf.2
  have hfc : Continuous f := hf.1.continuous
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  let ht : Fin m × Bool → ℝ → ℝ := fun e s => (a e.1 (endParam e.2, s)).2
  have hmono : ∀ e : Fin m × Bool, StrictMonoOn (ht e) (Icc (-1 : ℝ) 1) := fun e =>
    h.2.2.1 e.1 _ (endParam_mem e.2)
  have hAB : f (-1 / 4) ≤ f (5 / 4) := hfm.monotone (by norm_num)
  -- every end on the wall is below or above the heights of the picture
  have hdich : ∀ e : Fin m × Bool, ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = w →
      ht e 1 < f (-1 / 4) ∨ f (5 / 4) < ht e (-1) := by
    intro e he
    have hlo : ht e (-1) ∉ Icc (f (-1 / 4)) (f (5 / 4)) := hfree e he _ ⟨-1, hm1, rfl⟩
    have hhi : ht e 1 ∉ Icc (f (-1 / 4)) (f (5 / 4)) := hfree e he _ ⟨1, hp1, rfl⟩
    rcases lt_or_ge (ht e (-1)) (f (-1 / 4)) with h1 | h1
    · rcases lt_or_ge (ht e 1) (f (-1 / 4)) with h2 | h2
      · exact Or.inl h2
      · obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
          (IsTangleParam.continuousOn_end_height h e)
          (show f (-1 / 4) ∈ Icc (ht e (-1)) (ht e 1) from ⟨h1.le, h2⟩)
        exact absurd ⟨hsz.ge, hsz.le.trans hAB⟩ (hfree e he _ ⟨s, hs, rfl⟩)
    · exact Or.inr (not_le.1 fun hle => hlo ⟨h1, hle⟩)
  -- the new bounds of the heights
  have hev1 : ∀ᶠ t in nhds (-1 / 4 : ℝ), ∀ e : Fin m × Bool,
      ht e 1 < f (-1 / 4) → ht e 1 < f t := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : ht e 1 < f (-1 / 4)
    · filter_upwards [hfc.continuousAt.eventually (lt_mem_nhds he)] with t ht' _ using ht'
    · exact Filter.Eventually.of_forall fun t h' => absurd h' he
  have hev2 : ∀ᶠ t in nhds (5 / 4 : ℝ), ∀ e : Fin m × Bool,
      f (5 / 4) < ht e (-1) → f t < ht e (-1) := by
    refine Filter.eventually_all.2 fun e => ?_
    by_cases he : f (5 / 4) < ht e (-1)
    · filter_upwards [hfc.continuousAt.eventually (gt_mem_nhds he)] with t ht' _ using ht'
    · exact Filter.Eventually.of_forall fun t h' => absurd h' he
  obtain ⟨a₀, ha₀, ha₀'⟩ := ((hev1.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (show (-3 : ℝ) < -1 / 4 by norm_num))).exists
  obtain ⟨b₀, hb₀, hb₀'⟩ := ((hev2.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (5 / 4 : ℝ) < 3 by norm_num))).exists
  obtain ⟨κ, hκ, hκd, hκid, hκa, hκb⟩ := exists_heightShrink ha₀' hb₀'
  refine ⟨κ, hκ, hκd, hκid, ha₀'.1.trans hκa, hκb.trans hb₀'.2, ?_⟩
  rintro e he _ ⟨s, hs, rfl⟩ hmem
  have hr1 : ht e (-1) ≤ ht e s := (hmono e).monotoneOn hm1 hs hs.1
  have hr2 : ht e s ≤ ht e 1 := (hmono e).monotoneOn hs hp1 hs.2
  have hmem' : ht e s ∈ Icc (f (κ (-3))) (f (κ 3)) := hmem
  rcases hdich e he with h1 | h1
  · have := ha₀ e h1
    have := hfm hκa
    linarith [hmem'.1]
  · have := hb₀ e h1
    have := hfm hκb
    linarith [hmem'.2]

end Shrink

/-! ### The pictures of a chart after the shrinking of the heights and after a shear -/

section Pictures

variable {S : Type*} {ψ : EuclideanHalfSpace 2 → S} {f κ : ℝ → ℝ}

/-- A set of the thickened half-plane at the heights `[-1/4, 5/4]` of the standard pictures has
the same image in the charts with the changes of heights `f ∘ κ` and `f`, for `κ` the identity
on these heights. -/
theorem image_prodMap_comp_heightShrink (hκid : ∀ t ∈ Icc (-1 / 4 : ℝ) (5 / 4), κ t = t)
    {A : Set (EuclideanHalfSpace 2 × ℝ)} (hA : ∀ p ∈ A, p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4)) :
    Prod.map ψ (f ∘ κ) '' A = Prod.map ψ f '' A := by
  refine image_congr fun p hp => ?_
  show (ψ p.1, f (κ p.2)) = (ψ p.1, f p.2)
  rw [hκid _ (hA p hp)]

/-- The half-ball of the chart with the change of heights `f ∘ κ` is the image in the chart with
the change of heights `f` of the half-ball with the heights changed by `κ`. -/
theorem image_prodMap_comp_standardHalfBall :
    Prod.map ψ (f ∘ κ) '' standardHalfBall =
      Prod.map ψ f '' (Prod.map id κ '' standardHalfBall) := by
  rw [image_image]
  rfl

/-- The half-ball with the heights changed by `κ` lies in the half-ball. -/
theorem image_prodMap_id_standardHalfBall_subset (hκ3 : MapsTo κ (Icc (-3) 3) (Icc (-3) 3)) :
    Prod.map id κ '' standardHalfBall ⊆ standardHalfBall := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨hp.1, hκ3 hp.2⟩

/-- The injectivity of a chart with a change of heights on the standard half-ball. -/
theorem injOn_prodMap_standardHalfBall (hψ : InjOn ψ standardHalfDisc) (hf : Injective f) :
    InjOn (Prod.map ψ f) standardHalfBall := fun _ hp _ hq hpq =>
  Prod.ext (hψ hp.1 hq.1 (congrArg Prod.fst hpq)) (hf (congrArg Prod.snd hpq))

/-- **The picture in the chart with shrunk heights.**  A set which inside the half-ball of the
chart `ψ`, `f` is the image of a picture `A` at the heights `[-1/4, 5/4]` is the image of `A`
inside the half-ball of the chart `ψ`, `f ∘ κ`, for `κ` injective, the identity on these heights
and with values in `[-3, 3]` on `[-3, 3]`. -/
theorem inter_image_heightShrink (hψ : InjOn ψ standardHalfDisc) (hf : Injective f)
    (hκ : Injective κ) (hκid : ∀ t ∈ Icc (-1 / 4 : ℝ) (5 / 4), κ t = t)
    (hκ3 : MapsTo κ (Icc (-3) 3) (Icc (-3) 3)) {A : Set (EuclideanHalfSpace 2 × ℝ)}
    (hA : ∀ p ∈ A, p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4)) {B : Set (S × ℝ)}
    (h : B ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (A ∩ standardHalfBall)) :
    B ∩ Prod.map ψ (f ∘ κ) '' standardHalfBall =
      Prod.map ψ (f ∘ κ) '' (A ∩ standardHalfBall) := by
  have hAZ : A ∩ Prod.map id κ '' standardHalfBall = Prod.map id κ '' (A ∩ standardHalfBall) := by
    ext q
    constructor
    · rintro ⟨hq, p, hp, rfl⟩
      have h1 : κ (κ p.2) = κ p.2 := hκid _ (hA _ hq)
      have h2 : Prod.map id κ p = p := Prod.ext rfl (hκ h1)
      rw [h2] at hq ⊢
      exact ⟨p, ⟨hq, hp⟩, h2⟩
    · rintro ⟨p, ⟨hpA, hp⟩, rfl⟩
      have h2 : Prod.map id κ p = p := Prod.ext rfl (hκid _ (hA _ hpA))
      exact ⟨by rw [h2]; exact hpA, p, hp, rfl⟩
  have key := KRel.inter_image_eq_of_subset (injOn_prodMap_standardHalfBall hψ hf)
    (image_prodMap_id_standardHalfBall_subset hκ3) h
  rw [hAZ] at key
  rw [image_prodMap_comp_standardHalfBall, key, image_image]
  rfl

/-- **Outside the half-ball of the chart with shrunk heights.**  Two sets which inside the
half-ball of the chart `ψ`, `f` are the images of two pictures at the heights `[-1/4, 5/4]` and
coincide outside it coincide outside the half-ball of the chart `ψ`, `f ∘ κ`. -/
theorem diff_image_heightShrink (hκid : ∀ t ∈ Icc (-1 / 4 : ℝ) (5 / 4), κ t = t)
    {A₁ A₃ : Set (EuclideanHalfSpace 2 × ℝ)} (hA₁ : ∀ p ∈ A₁, p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4))
    (hA₃ : ∀ p ∈ A₃, p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4)) {B₁ B₃ : Set (S × ℝ)}
    (h₁ : B₁ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (A₁ ∩ standardHalfBall))
    (h₃ : B₃ ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (A₃ ∩ standardHalfBall))
    (hout : B₁ \ Prod.map ψ f '' standardHalfBall = B₃ \ Prod.map ψ f '' standardHalfBall) :
    B₁ \ Prod.map ψ (f ∘ κ) '' standardHalfBall =
      B₃ \ Prod.map ψ (f ∘ κ) '' standardHalfBall := by
  have hfix : ∀ {A : Set (EuclideanHalfSpace 2 × ℝ)}, (∀ p ∈ A, p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4)) →
      ∀ z ∈ standardHalfBall, z ∉ Prod.map id κ '' standardHalfBall → z ∉ A := by
    intro A hA z hz hzZ hzA
    exact hzZ ⟨z, hz, Prod.ext rfl (hκid _ (hA z hzA))⟩
  rw [image_prodMap_comp_standardHalfBall]
  exact KRel.diff_image_eq_of_subset (Z := Prod.map id κ '' standardHalfBall)
    (fun z hz hzZ => iff_of_false (hfix hA₁ z hz hzZ) (hfix hA₃ z hz hzZ)) h₁ h₃ hout

/-- The standard strands lie at the heights `[-1/4, 5/4]`. -/
theorem snd_mem_Icc_of_mem_endStrands {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ endStrands) :
    p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
  rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
  · have h0 := Real.smoothTransition.nonneg (1 - p.1.1 0)
    have h1 := Real.smoothTransition.le_one (1 - p.1.1 0)
    rw [abs_le] at hp
    constructor <;> linarith [hp.1, hp.2]
  · rw [abs_le] at hp
    constructor <;> linarith [hp.1, hp.2]

/-- The standard cap lies at the heights `[-1/4, 5/4]`. -/
theorem snd_mem_Icc_of_mem_endCap {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ endCap) :
    p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
  obtain ⟨-, hp⟩ := hp
  rw [abs_le] at hp
  constructor <;> linarith [hp.1, hp.2]

/-- The upper end of the standard pictures lies at the heights `[-1/4, 5/4]`. -/
theorem snd_mem_Icc_of_mem_upperEnd {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ upperEnd) :
    p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
  obtain ⟨-, -, hp⟩ := hp
  rw [abs_le] at hp
  constructor <;> linarith [hp.1, hp.2]

/-- The lower end of the standard pictures lies at the heights `[-1/4, 5/4]`. -/
theorem snd_mem_Icc_of_mem_lowerEnd {p : EuclideanHalfSpace 2 × ℝ} (hp : p ∈ lowerEnd) :
    p.2 ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
  obtain ⟨-, -, hp⟩ := hp
  rw [abs_le] at hp
  constructor <;> linarith [hp.1, hp.2]

variable {M : Type*} {Φ : M × ℝ → M × ℝ} {α β : ℝ}

/-- A map which fixes the points at the heights of `[α, β]` and does not change the heights does
not change a set inside a set at these heights. -/
theorem image_inter_of_fix (hfix : ∀ p : M × ℝ, p.2 ∈ Icc α β → Φ p = p)
    (hht : ∀ p, (Φ p).2 = p.2) {Bx : Set (M × ℝ)} (hBx : ∀ p ∈ Bx, p.2 ∈ Icc α β)
    (T : Set (M × ℝ)) : Φ '' T ∩ Bx = T ∩ Bx := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    have h1 : Φ p = p := hfix p (by rw [← hht p]; exact hBx _ hq)
    rw [h1] at hq ⊢
    exact ⟨hp, hq⟩
  · rintro ⟨hq, hqB⟩
    exact ⟨⟨q, hq, hfix q (hBx q hqB)⟩, hqB⟩

/-- A map which fixes the points at the heights of `[α, β]` and does not change the heights
carries the part of a set outside a set at these heights to the part of its image outside. -/
theorem image_diff_of_fix (hfix : ∀ p : M × ℝ, p.2 ∈ Icc α β → Φ p = p)
    (hht : ∀ p, (Φ p).2 = p.2) {Bx : Set (M × ℝ)} (hBx : ∀ p ∈ Bx, p.2 ∈ Icc α β)
    (T : Set (M × ℝ)) : Φ '' T \ Bx = Φ '' (T \ Bx) := by
  ext q
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hq⟩
    refine ⟨p, ⟨hp, fun hpB => hq ?_⟩, rfl⟩
    rw [hfix p (hBx p hpB)]
    exact hpB
  · rintro ⟨p, ⟨hp, hpB⟩, rfl⟩
    refine ⟨⟨p, hp, rfl⟩, fun hq => hpB ?_⟩
    have h1 : Φ p = p := hfix p (by rw [← hht p]; exact hBx _ hq)
    rw [h1] at hq
    exact hq

/-- A map which fixes the points of two added ends carries the state with the added ends to the
image of the state with the same added ends. -/
theorem image_addEnds_of_fix {L : Type*} (e : L → Set (M × ℝ)) {U V : Set (M × ℝ)}
    (hU : ∀ p ∈ U, Φ p = p) (hV : ∀ p ∈ V, Φ p = p) (μ ν l : L) :
    Φ '' addEnds e U V μ ν l = addEnds (fun l => Φ '' e l) U V μ ν l := by
  have key : ∀ {W : Set (M × ℝ)} (κ : L), (∀ p ∈ W, Φ p = p) →
      Φ '' {p | p ∈ W ∧ κ = l} = {p | p ∈ W ∧ κ = l} := by
    intro W κ hW
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [hW p hp.1]
      exact hp
    · intro hq
      exact ⟨q, hq, hW q hq.1⟩
  show Φ '' (e l ∪ {p | p ∈ U ∧ μ = l} ∪ {p | p ∈ V ∧ ν = l}) =
    Φ '' e l ∪ {p | p ∈ U ∧ μ = l} ∪ {p | p ∈ V ∧ ν = l}
  rw [image_union, image_union, key μ hU, key ν hV]

end Pictures

end Bigon

end Skein
