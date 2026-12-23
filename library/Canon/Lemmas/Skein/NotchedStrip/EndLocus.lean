/-
The stated tangles of the strip without points of its right edge, read in the strip.
-/
import Canon.Lemmas.Skein.BigonTriangleEndLocus
import Canon.Lemmas.Skein.NotchedStrip.Basic

/-!
# Tangles of the strip without points of its right edge as tangles of the strip

Let `N` be a closed set of real numbers.  The stated tangles of the strip `[0, 1] × ℝ` without
the points `(1, y)`, `y ∈ N`, of its right edge (`Skein.NotchedStrip.surface`) are the stated
tangles of the strip whose end locus is the boundary of the strip without the removed points:
two ends on the right edge which are separated by a removed point lie on different components of
this end locus, so that their heights are independent.  An isotopy of the strip through such
tangles is an isotopy of the surface.

A vertical shear near the right edge brings the ends on different edges to different heights;
after it the tangle is a stated tangle of the strip proper.

## Main definitions and statements

* `Skein.NotchedStrip.endLocus N`: the boundary of the strip without the removed points.
* `Skein.NotchedStrip.isMarkedEmbedding_endLocus`: the inclusion of the surface in the strip is
  an embedding of marked surfaces for this end locus.
* `Skein.NotchedStrip.exists_isotopicB_of_mapEmbedding`: an isotopy of the strip with this end
  locus which starts at a tangle of the surface is an isotopy of the surface.
* `Skein.NotchedStrip.exists_contDiff_countBelow`: a smooth function which counts the points of
  a finite set below a point, away from this set.
* `Skein.NotchedStrip.exists_isotopicB_separated`: the shear which separates the ends on
  different edges.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace NotchedStrip

variable (N : TopologicalSpace.Closeds ℝ)

/-! ### The end locus -/

/-- The end locus of the surface in the strip: the two boundary lines of the strip without the
removed points `(1, y)`, `y ∈ N`. -/
def endLocus : Set (Icc (0 : ℝ) 1 × ℝ) :=
  ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∩ surface N

variable {N}

/-- The end locus lies in the boundary of the strip. -/
theorem endLocus_subset_boundary :
    endLocus N ⊆ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
  inter_subset_left

/-- The end locus lies in the surface. -/
theorem endLocus_subset_surface : endLocus N ⊆ surface N :=
  inter_subset_right

/-- A point of the strip lies in the end locus when it lies on the left line, or on the right
line and is not removed. -/
theorem mem_endLocus_iff (z : Icc (0 : ℝ) 1 × ℝ) :
    z ∈ endLocus N ↔ (z.1 : ℝ) = 0 ∨ ((z.1 : ℝ) = 1 ∧ z.2 ∉ N) := by
  rw [endLocus, mem_inter_iff, mem_boundary_strip_iff, SetLike.mem_coe, mem_surface_iff]
  constructor
  · rintro ⟨h0 | h1, h⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h1, h h1⟩
  · rintro (h0 | ⟨h1, h⟩)
    · exact ⟨Or.inl h0, fun h1 => absurd (h0.symm.trans h1) zero_ne_one⟩
    · exact ⟨Or.inr h1, fun _ => h⟩

/-- The end locus read in the surface is the boundary of the surface. -/
theorem preimage_val_endLocus :
    (Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ) ⁻¹' endLocus N =
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
  ext y
  constructor
  · rintro ⟨h, -⟩
    exact (mem_boundary_iff y).2 ((mem_boundary_strip_iff _).1 h)
  · intro h
    exact ⟨(mem_boundary_strip_iff _).2 ((mem_boundary_iff y).1 h), y.2⟩

/-- Two points of one component of the end locus have the same first coordinate and, on the
right edge, no removed point lies between them. -/
theorem eq_of_connectedComponentIn_endLocus_eq {x y : Icc (0 : ℝ) 1 × ℝ} (hx : x ∈ endLocus N)
    (hy : y ∈ endLocus N)
    (h : connectedComponentIn (endLocus N) x = connectedComponentIn (endLocus N) y) :
    (x.1 : ℝ) = (y.1 : ℝ) ∧ ((x.1 : ℝ) = 1 → ∀ t ∈ uIcc x.2 y.2, t ∉ N) := by
  have h1 := connectedComponentIn_preimage_val_eq endLocus_subset_surface
    (x := ⟨x, hx.2⟩) (y := ⟨y, hy.2⟩) hx h
  rw [preimage_val_endLocus] at h1
  have hx' : (⟨x, hx.2⟩ : surface N) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
    rw [← preimage_val_endLocus]
    exact hx
  have hy' : (⟨y, hy.2⟩ : surface N) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
    rw [← preimage_val_endLocus]
    exact hy
  exact ends_of_connectedComponentIn_eq hx' hy' h1

/-- Two points of the end locus with the same first coordinate and, on the right edge, no
removed point between them, lie in one component of the end locus. -/
theorem connectedComponentIn_endLocus_eq {x y : Icc (0 : ℝ) 1 × ℝ} (hx : x ∈ endLocus N)
    (hy : y ∈ endLocus N) (h1 : (x.1 : ℝ) = (y.1 : ℝ))
    (h2 : (x.1 : ℝ) = 1 → ∀ t ∈ uIcc x.2 y.2, t ∉ N) :
    connectedComponentIn (endLocus N) x = connectedComponentIn (endLocus N) y := by
  have hx' : (⟨x, hx.2⟩ : surface N) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
    rw [← preimage_val_endLocus]
    exact hx
  have hy' : (⟨y, hy.2⟩ : surface N) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
    rw [← preimage_val_endLocus]
    exact hy
  have h3 := (connectedComponentIn_eq_iff hx' hy').2 ⟨h1, h2⟩
  rw [← preimage_val_endLocus] at h3
  exact connectedComponentIn_val_eq h3

variable (N) in
/-- The inclusion of the surface in the strip is an embedding of marked surfaces, from the
surface with its boundary to the strip with the end locus of the surface. -/
theorem isMarkedEmbedding_endLocus :
    IsMarkedEmbedding (orientation N) Bigon.orientation
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) (endLocus N)
      (Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ) where
  contMDiff := contMDiff_subtype_val
  injective := Subtype.val_injective
  preserves := Bigon.orientation.restrictOpens_preserves (surface N)
  boundary := fun x hx => (mem_boundary_strip_iff _).2 ((mem_boundary_iff x).1 hx)
  mapsTo := fun x hx => ⟨(mem_boundary_strip_iff _).2 ((mem_boundary_iff x).1 hx), x.2⟩
  component := fun x hx y _ h => by
    have h1 := connectedComponentIn_preimage_val_eq endLocus_subset_surface (x := x) (y := y)
      ⟨(mem_boundary_strip_iff _).2 ((mem_boundary_iff x).1 hx), x.2⟩ h
    rwa [preimage_val_endLocus] at h1

/-- **Isotopies of the strip through tangles of the surface are isotopies of the surface.**
If the image in the strip of a stated tangle `T` of the surface is isotopic, through stated
tangles of the strip with the end locus of the surface, to `U`, then `U` is the image of a
stated tangle of the surface to which `T` is isotopic. -/
theorem exists_isotopicB_of_mapEmbedding
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}
    {U : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (endLocus N) ℤˣ}
    (h : (T.mapEmbedding (isMarkedEmbedding_endLocus N)).IsotopicB U) :
    ∃ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N),
      U.1.1 = incl N '' T'.1.1 ∧ (∀ l, U.1.2 l = incl N '' T'.1.2 l) ∧ T.IsotopicB T' := by
  refine StatedTangle.IsotopicB.exists_lift_opens (V := surface N) (fun x hx => ?_)
    endLocus_subset_surface preimage_val_endLocus.symm rfl (fun _ => rfl) h
  rw [mem_surface_iff]
  intro h1
  exact absurd ((mem_boundary_strip_iff x).2 (Or.inr h1))
    ((((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx)

/-! ### Counting the removed points below an end -/

/-- A positive lower bound of finitely many positive numbers. -/
private theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- **A smooth counting function.**  For a finite set `S` of real numbers and `ε > 0` there is a
smooth function whose value at every point at distance at least `ε` from `S` is the number of
points of `S` below it. -/
theorem exists_contDiff_countBelow (S : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧
      ∀ y : ℝ, (∀ n ∈ S, ε ≤ |y - n|) → G y = ((S.filter (· < y)).card : ℝ) := by
  refine ⟨fun y => ∑ n ∈ S, Real.smoothTransition ((y - (n - ε)) / (2 * ε)),
    ContDiff.sum fun n _ => Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _), fun y hy => ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h := hy n hn
  split_ifs with hlt
  · rw [abs_of_pos (by linarith)] at h
    rw [Nat.cast_one]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  · rw [abs_of_nonpos (by linarith)] at h
    rw [Nat.cast_zero]
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- Two points with no point of `S` between them have the same points of `S` below them. -/
private theorem filter_lt_eq_of_forall_notMem {S : Finset ℝ} {y y' : ℝ}
    (h : ∀ n ∈ S, n ∉ uIcc y y') : S.filter (· < y) = S.filter (· < y') := by
  ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun hn => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · by_contra h2
    exact h n hn (mem_uIcc.2 (Or.inr ⟨not_lt.1 h2, h1.le⟩))
  · by_contra h2
    exact h n hn (mem_uIcc.2 (Or.inl ⟨not_lt.1 h2, h1.le⟩))

/-- A point above a point `n` of `S` has more points of `S` below it than a point which is not
above `n`. -/
private theorem card_filter_lt_add_one_le {S : Finset ℝ} {y y' n : ℝ} (hn : n ∈ S) (h1 : y ≤ n)
    (h2 : n < y') : ((S.filter (· < y)).card : ℝ) + 1 ≤ ((S.filter (· < y')).card : ℝ) := by
  have hlt : (S.filter (· < y)).card < (S.filter (· < y')).card := by
    refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, lt_of_lt_of_le hx.2 (h1.trans h2.le)⟩
    · have := hsub (Finset.mem_filter.2 ⟨hn, h2⟩)
      exact absurd (Finset.mem_filter.1 this).2 (not_lt.2 h1)
  exact_mod_cast Nat.succ_le_of_lt hlt

/-! ### The separating shear -/

section Shear

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The separating shear.**  A stated tangle of the strip with the end locus of the surface
is isotopic, by a change of heights `F` near the right edge, to one whose ends on different
boundary edges of the surface have different heights: the sheared parametrisation is a boundary
tangle of the strip proper.  The shear raises every end on the right edge by a multiple of the
number of the removed points below it that separate two ends. -/
theorem exists_isotopicB_separated
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (endLocus N) c a) (σ : Fin m → Bool → ℤˣ) :
    ∃ (F : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (endLocus N) (fun i => F ∘ c i)
        (fun j => F ∘ a j)),
      (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) ∧
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i => F ∘ c i)
          (fun j => F ∘ a j) ∧
        ∀ p, (F p).1 = p.1 := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hendX := h.2.1
  have hxb : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ((a j (t, 0)).1.1 : ℝ) = 0 ∨ ((a j (t, 0)).1.1 : ℝ) = 1 := fun j t ht =>
    (mem_boundary_strip_iff _).1 (hendX j t ht 0 h0).1.1
  have hnot : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ((a j (t, 0)).1.1 : ℝ) = 1 →
      (a j (t, 0)).1.2 ∉ N := fun j t ht hx =>
    (mem_surface_iff _).1 (hendX j t ht 0 h0).1.2 hx
  -- finitely many removed points which separate the ends
  obtain ⟨S, hSN, hS⟩ : ∃ S : Finset ℝ, (∀ ν ∈ S, ν ∈ N) ∧
      ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
        (∃ v ∈ uIcc (a j (t, 0)).1.2 (a j' (t', 0)).1.2, v ∈ N) →
        ∃ ν ∈ S, ν ∈ uIcc (a j (t, 0)).1.2 (a j' (t', 0)).1.2 := by
    let y : Fin m × ({0, 1} : Set ℝ) → ℝ := fun e => (a e.1 ((e.2 : ℝ), 0)).1.2
    let ν : (Fin m × ({0, 1} : Set ℝ)) × (Fin m × ({0, 1} : Set ℝ)) → ℝ := fun q =>
      if hq : ∃ v ∈ uIcc (y q.1) (y q.2), v ∈ N then hq.choose else 0
    refine ⟨(Finset.univ.filter fun q : (Fin m × ({0, 1} : Set ℝ)) × (Fin m × ({0, 1} : Set ℝ)) =>
      ∃ v ∈ uIcc (y q.1) (y q.2), v ∈ N).image ν, fun x hx => ?_, fun j j' t ht t' ht' hv => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
      have hq' := (Finset.mem_filter.1 hq).2
      simp only [ν, dif_pos hq']
      exact hq'.choose_spec.2
    · have hq' : ∃ v ∈ uIcc (y (j, ⟨t, ht⟩)) (y (j', ⟨t', ht'⟩)), v ∈ N := hv
      refine ⟨ν ((j, ⟨t, ht⟩), (j', ⟨t', ht'⟩)), Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq'⟩), ?_⟩
      simp only [ν, dif_pos hq']
      exact hq'.choose_spec.1
  -- the distance of the ends on the right edge to these removed points
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ((a j (t, 0)).1.1 : ℝ) = 1 → ∀ ν ∈ S, ε ≤ |(a j (t, 0)).1.2 - ν| := by
    obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le_of_finite
      (ι := (Fin m × ({0, 1} : Set ℝ)) × S)
      (fun e => if ((a e.1.1 ((e.1.2 : ℝ), 0)).1.1 : ℝ) = 1 then
        |(a e.1.1 ((e.1.2 : ℝ), 0)).1.2 - (e.2 : ℝ)| else 1) (fun e => by
        split_ifs with hx
        · refine abs_pos.2 (sub_ne_zero.2 fun he => ?_)
          exact hnot e.1.1 _ e.1.2.2 hx (he ▸ hSN _ e.2.2)
        · exact one_pos)
    refine ⟨ε, hε, fun j t ht hx ν hν => ?_⟩
    have h1 := hle ((j, ⟨t, ht⟩), ⟨ν, hν⟩)
    simp only [if_pos hx] at h1
    exact h1
  obtain ⟨G, hGs, hG⟩ := exists_contDiff_countBelow S hε
  -- a bound of the heights of the ends
  let M : ℝ := ∑ e : Fin m × ({0, 1} : Set ℝ),
    (|(a e.1 ((e.2 : ℝ), -1)).2| + |(a e.1 ((e.2 : ℝ), 1)).2|)
  have hM : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, |(a j (t, s)).2| ≤ M := by
    intro j t ht s hs
    have hmono := (h.2.2.1 j t ht).monotoneOn
    have h1 : (a j (t, -1)).2 ≤ (a j (t, s)).2 := hmono hm1 hs hs.1
    have h2 : (a j (t, s)).2 ≤ (a j (t, 1)).2 := hmono hs hp1 hs.2
    have h3 : |(a j (t, -1)).2| + |(a j (t, 1)).2| ≤ M :=
      Finset.single_le_sum (f := fun e : Fin m × ({0, 1} : Set ℝ) =>
        |(a e.1 ((e.2 : ℝ), -1)).2| + |(a e.1 ((e.2 : ℝ), 1)).2|)
        (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ (j, ⟨t, ht⟩))
    have h4 := neg_abs_le (a j (t, -1)).2
    have h5 := le_abs_self (a j (t, 1)).2
    have h6 := abs_nonneg (a j (t, -1)).2
    have h7 := abs_nonneg (a j (t, 1)).2
    rw [abs_le]
    constructor <;> linarith
  -- the shear
  let g : Icc (0 : ℝ) 1 × ℝ → ℝ := fun z => Bigon.cutRight z.1 * G z.2
  let Φ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun u p =>
    (p.1, p.2 + u * ((2 * M + 1) * g p.1))
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => Φ q.1 q.2 := by
    have hh : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ =>
        v.2.2.2 + v.1 * ((2 * M + 1) * (Bigon.cutRight v.2.1 * G v.2.2.1)) :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_fst.mul
        (contDiff_const.mul ((Bigon.contDiff_cutRight.comp (contDiff_fst.comp contDiff_snd)).mul
          (hGs.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))))
    have h21 : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2.1 := contMDiff_fst.comp contMDiff_snd
    exact h21.prodMk (hh.contMDiff.comp Bigon.contMDiff_thickStrip_coords)
  have hΦu : ∀ u : ℝ, ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (Φ u) := fun u =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  -- the shear at the ends: an end on the right edge is raised by the number of the chosen
  -- removed points below it
  have hgend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      g (a j (t, s)).1 = if ((a j (t, 0)).1.1 : ℝ) = 1 then
        ((S.filter (· < (a j (t, 0)).1.2)).card : ℝ) else 0 := by
    intro j t ht s hs
    rw [(hendX j t ht s hs).2]
    show Bigon.cutRight _ * G _ = _
    rcases hxb j t ht with hx | hx
    · rw [hx, Bigon.cutRight_of_le (by norm_num), zero_mul, if_neg (by norm_num)]
    · rw [if_pos hx, hx, Bigon.cutRight_of_ge (by norm_num), one_mul]
      exact hG _ (hεle j t ht hx)
  -- two ends on one boundary edge are raised by the same amount
  have hsame : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      ((a j (t, 0)).1.1 : ℝ) = (a j' (t', 0)).1.1 →
      (((a j (t, 0)).1.1 : ℝ) = 1 → ∀ v ∈ uIcc (a j (t, 0)).1.2 (a j' (t', 0)).1.2, v ∉ N) →
      (if ((a j (t, 0)).1.1 : ℝ) = 1 then ((S.filter (· < (a j (t, 0)).1.2)).card : ℝ) else 0) =
        if ((a j' (t', 0)).1.1 : ℝ) = 1 then
          ((S.filter (· < (a j' (t', 0)).1.2)).card : ℝ) else 0 := by
    intro j j' t _ t' _ hx hv
    by_cases hx1 : ((a j (t, 0)).1.1 : ℝ) = 1
    · rw [if_pos hx1, if_pos (hx.symm.trans hx1),
        filter_lt_eq_of_forall_notMem fun ν hν hν' => hv hx1 ν hν' (hSN ν hν)]
    · rw [if_neg hx1, if_neg fun h1 => hx1 (hx.trans h1)]
  -- the members of the shear are tangles of the surface
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (endLocus N)
      (fun i => Φ u ∘ c i) (fun j => Φ u ∘ a j) := by
    intro u _
    have hφ : ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        fun q : (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2 + u * ((2 * M + 1) * g q.1) :=
      contMDiff_snd.comp (hΦu u)
    refine h.comp_of_mem_boundary_iff (hΦu u)
      (KRel.injective_heightChange (φ := fun z w => w + u * ((2 * M + 1) * g z))
        fun z w w' hw => by simpa using hw)
      (fun x => KRel.injective_mfderiv_heightChange
        (φ := fun z w => w + u * ((2 * M + 1) * g z)) (hφ.mdifferentiableAt (by simp))
        (by simp))
      (fun x => by
        rw [Bigon.mem_boundary_thickStrip_iff, Bigon.mem_boundary_thickStrip_iff])
      (fun j t ht s hs => hendX j t ht s hs) (fun j t ht s hs s' hs' hlt => ?_)
      fun p hp q hq hpb hqb hcc hz => ?_
    · show (a j (t, s)).2 + u * ((2 * M + 1) * g (a j (t, s)).1) <
        (a j (t, s')).2 + u * ((2 * M + 1) * g (a j (t, s')).1)
      rw [hgend j t ht s hs, hgend j t ht s' hs']
      exact add_lt_add_left (h.2.2.1 j t ht hs hs' hlt) _
    · obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hpb
      obtain ⟨j', t', ht', s', hs', rfl⟩ := h.exists_end_of_mem_boundary hq hqb
      have hcc' : connectedComponentIn (endLocus N) (a j (t, s)).1 =
          connectedComponentIn (endLocus N) (a j' (t', s')).1 := hcc
      have hz' : (a j (t, s)).2 + u * ((2 * M + 1) * g (a j (t, s)).1) =
          (a j' (t', s')).2 + u * ((2 * M + 1) * g (a j' (t', s')).1) := hz
      have hside := eq_of_connectedComponentIn_endLocus_eq (hendX j t ht s hs).1
        (hendX j' t' ht' s' hs').1 hcc'
      rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2] at hside
      rw [hgend j t ht s hs, hgend j' t' ht' s' hs',
        hsame j j' t ht t' ht' hside.1 hside.2] at hz'
      exact h.2.2.2 _ hp _ hq hpb hqb hcc' (by linarith)
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦ0 : Φ 0 = id := by
    funext p
    show (p.1, p.2 + 0 * ((2 * M + 1) * g p.1)) = p
    rw [zero_mul, add_zero]
  have hF1 : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (Φ 1 (a j (t, s))).2 =
      (a j (t, s)).2 + (2 * M + 1) * if ((a j (t, 0)).1.1 : ℝ) = 1 then
        ((S.filter (· < (a j (t, 0)).1.2)).card : ℝ) else 0 := by
    intro j t ht s hs
    show (a j (t, s)).2 + 1 * ((2 * M + 1) * g (a j (t, s)).1) = _
    rw [hgend j t ht s hs, one_mul]
  refine ⟨Φ 1, hT 1 h11, h.isotopicB_comp hΦ hΦ0 hT σ, ⟨(hT 1 h11).1, fun j t ht s hs =>
    ⟨endLocus_subset_boundary ((hT 1 h11).2.1 j t ht s hs).1, ((hT 1 h11).2.1 j t ht s hs).2⟩,
    (hT 1 h11).2.2.1, ?_⟩, fun _ => rfl⟩
  rw [TangleStack.bandSystemSet_comp]
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpb hqb hcc hz
  have hpb' : p ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary _ := by
    rw [TangleStack.mem_boundary_prod_real_iff] at hpb ⊢
    exact hpb
  have hqb' : q ∈ (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).boundary _ := by
    rw [TangleStack.mem_boundary_prod_real_iff] at hqb ⊢
    exact hqb
  obtain ⟨j, t, ht, s, hs, rfl⟩ := h.exists_end_of_mem_boundary hp hpb'
  obtain ⟨j', t', ht', s', hs', rfl⟩ := h.exists_end_of_mem_boundary hq hqb'
  have hx : ((a j (t, 0)).1.1 : ℝ) = (a j' (t', 0)).1.1 := by
    have h1 : (a j' (t', s')).1 ∈ connectedComponentIn
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (a j (t, s)).1 := by
      have h2 : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
          (a j (t, s)).1 = connectedComponentIn
            (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (a j' (t', s')).1 := hcc
      rw [h2]
      exact mem_connectedComponentIn (endLocus_subset_boundary (hendX j' t' ht' s' hs').1)
    rw [connectedComponentIn_boundary_strip
      (endLocus_subset_boundary (hendX j t ht s hs).1)] at h1
    have h3 : ((a j' (t', s')).1.1 : ℝ) = (a j (t, s)).1.1 := h1
    rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2] at h3
    exact h3.symm
  have hz' : (Φ 1 (a j (t, s))).2 = (Φ 1 (a j' (t', s'))).2 := hz
  rw [hF1 j t ht s hs, hF1 j' t' ht' s' hs'] at hz'
  have hMp := abs_le.1 (hM j t ht s hs)
  have hMq := abs_le.1 (hM j' t' ht' s' hs')
  -- two ends on different boundary edges have different heights after the shear
  have hedge : ((a j (t, 0)).1.1 : ℝ) = 1 →
      ∀ v ∈ uIcc (a j (t, 0)).1.2 (a j' (t', 0)).1.2, v ∉ N := by
    intro hx1
    by_contra hcon
    push Not at hcon
    obtain ⟨ν, hνS, hν⟩ := hS j j' t ht t' ht' hcon
    have hνN := hSN ν hνS
    have hy := hnot j t ht hx1
    have hy' := hnot j' t' ht' (hx.symm.trans hx1)
    rw [if_pos hx1, if_pos (hx.symm.trans hx1)] at hz'
    rcases le_total (a j (t, 0)).1.2 (a j' (t', 0)).1.2 with hle | hle
    · rw [uIcc_of_le hle] at hν
      have h1 := card_filter_lt_add_one_le hνS hν.1
        (lt_of_le_of_ne hν.2 fun e => hy' (e ▸ hνN))
      nlinarith
    · rw [uIcc_of_ge hle] at hν
      have h1 := card_filter_lt_add_one_le hνS hν.1
        (lt_of_le_of_ne hν.2 fun e => hy (e ▸ hνN))
      nlinarith
  refine (hT 1 h11).2.2.2 _ (by rw [TangleStack.bandSystemSet_comp]; exact ⟨_, hp, rfl⟩)
    _ (by rw [TangleStack.bandSystemSet_comp]; exact ⟨_, hq, rfl⟩) hpb hqb ?_ hz
  refine connectedComponentIn_endLocus_eq (hendX j t ht s hs).1 (hendX j' t' ht' s' hs').1
    ?_ ?_
  · rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2]
    exact hx
  · rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2]
    exact hedge

end Shear

end NotchedStrip

end Skein
