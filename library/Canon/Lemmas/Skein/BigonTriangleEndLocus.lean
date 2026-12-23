/-
The stated tangles of the bigon without a point of its right edge, read in the strip.
-/
import Canon.Lemmas.Skein.BigonTriangleExchange
import Canon.Lemmas.Skein.BigonCollarStd
import Canon.Lemmas.Skein.MullerEmbedding
import Canon.Lemmas.Skein.TangleIsotopyOpens
import Canon.Lemmas.Skein.Wall.EndHeight

/-!
# Tangles of the triangle as tangles of the strip

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge is an ideal triangle
(`Skein.BigonTriangle.surface`).  Its stated tangles are the stated tangles of the strip whose
end locus is the boundary of the strip without the removed point: the ends on the right edge
above and below the removed point lie on two different components of this end locus, so that
their heights are independent.  An isotopy of the strip through such tangles is an isotopy of the
triangle.

A vertical shear near the right edge lifts the ends above the removed point over all the ends
below it; after it the tangle is a stated tangle of the strip proper.

## Main definitions and statements

* `Skein.connectedComponentIn_preimage_val_eq`: the components of a subset of an open subset.
* `Skein.BigonTriangle.endLocus`: the boundary of the strip without the removed point.
* `Skein.BigonTriangle.isMarkedEmbedding_endLocus`: the inclusion of the triangle in the strip is
  an embedding of marked surfaces for this end locus.
* `Skein.BigonTriangle.exists_isotopicB_of_mapEmbedding`: an isotopy of the strip with this end
  locus which starts at a tangle of the triangle is an isotopy of the triangle.
* `Skein.BigonTriangle.exists_isotopicB_separated`: the shear which separates the ends above the
  removed point from those below it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Components

variable {N : Type*} [TopologicalSpace N] {V : TopologicalSpace.Opens N}

/-- Two points of an open subset `V` which lie in one connected component of a subset `X` of
`V` lie in one connected component of `X` read in `V`. -/
theorem connectedComponentIn_preimage_val_eq {X : Set N} (hX : X ⊆ V) {x y : V}
    (hx : (x : N) ∈ X)
    (h : connectedComponentIn X (x : N) = connectedComponentIn X (y : N)) :
    connectedComponentIn (Subtype.val ⁻¹' X : Set V) x =
      connectedComponentIn (Subtype.val ⁻¹' X : Set V) y := by
  have hyX : (y : N) ∈ X := by
    by_contra hy
    have h1 : (x : N) ∈ connectedComponentIn X (x : N) := mem_connectedComponentIn hx
    rw [h, connectedComponentIn_eq_empty hy] at h1
    exact h1
  have hy : (y : N) ∈ connectedComponentIn X (x : N) := by
    rw [h]
    exact mem_connectedComponentIn hyX
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn X (x : N) : Set V) :=
    isPreconnected_connectedComponentIn.preimage_of_isOpenMap Subtype.val_injective
      V.isOpen.isOpenMap_subtype_val
      fun z hz => ⟨⟨z, hX (connectedComponentIn_subset _ _ hz)⟩, rfl⟩
  have hsub : (Subtype.val ⁻¹' connectedComponentIn X (x : N) : Set V) ⊆ Subtype.val ⁻¹' X :=
    preimage_mono (connectedComponentIn_subset _ _)
  have hxm : x ∈ (Subtype.val ⁻¹' connectedComponentIn X (x : N) : Set V) :=
    mem_connectedComponentIn hx
  exact connectedComponentIn_eq (hpre.subset_connectedComponentIn hxm hsub hy)

end Components

namespace BigonTriangle

/-! ### The end locus -/

/-- The end locus of the triangle in the strip: the two boundary lines of the strip without the
removed point `(1, 1/2)`. -/
def endLocus : Set (Icc (0 : ℝ) 1 × ℝ) :=
  ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ∩ surface

theorem endLocus_subset_boundary :
    endLocus ⊆ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
  inter_subset_left

theorem endLocus_subset_surface : endLocus ⊆ surface :=
  inter_subset_right

/-- The end locus read in the triangle is the boundary of the triangle. -/
theorem preimage_val_endLocus :
    (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) ⁻¹' endLocus =
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
  ext y
  constructor
  · rintro ⟨h, -⟩
    exact (mem_boundary_iff y).2 ((mem_boundary_strip_iff _).1 h)
  · intro h
    exact ⟨(mem_boundary_strip_iff _).2 ((mem_boundary_iff y).1 h), y.2⟩

/-- Two points of one component of the end locus have the same first coordinate and, on the
right edge, lie on the same side of the removed point. -/
theorem eq_of_connectedComponentIn_endLocus_eq {x y : Icc (0 : ℝ) 1 × ℝ} (hx : x ∈ endLocus)
    (hy : y ∈ endLocus) (h : connectedComponentIn endLocus x = connectedComponentIn endLocus y) :
    (x.1 : ℝ) = (y.1 : ℝ) ∧ ((x.1 : ℝ) = 1 → (1 / 2 < x.2 ↔ 1 / 2 < y.2)) := by
  have h1 := connectedComponentIn_preimage_val_eq endLocus_subset_surface
    (x := ⟨x, hx.2⟩) (y := ⟨y, hy.2⟩) hx h
  rw [preimage_val_endLocus] at h1
  have hx' : (⟨x, hx.2⟩ : surface) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
    rw [← preimage_val_endLocus]
    exact hx
  have hy' : (⟨y, hy.2⟩ : surface) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
    rw [← preimage_val_endLocus]
    exact hy
  exact ends_of_connectedComponentIn_eq hx' hy' h1

/-- Two points of the end locus with the same first coordinate which, on the right edge, lie on
the same side of the removed point, lie in one component of the end locus. -/
theorem connectedComponentIn_endLocus_eq {x y : Icc (0 : ℝ) 1 × ℝ} (hx : x ∈ endLocus)
    (hy : y ∈ endLocus) (h1 : (x.1 : ℝ) = (y.1 : ℝ))
    (h2 : (x.1 : ℝ) = 1 → (1 / 2 < x.2 ↔ 1 / 2 < y.2)) :
    connectedComponentIn endLocus x = connectedComponentIn endLocus y := by
  have hx' : (⟨x, hx.2⟩ : surface) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
    rw [← preimage_val_endLocus]
    exact hx
  have hy' : (⟨y, hy.2⟩ : surface) ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface := by
    rw [← preimage_val_endLocus]
    exact hy
  have h3 := (connectedComponentIn_eq_iff hx' hy').2 ⟨h1, h2⟩
  rw [← preimage_val_endLocus] at h3
  exact connectedComponentIn_val_eq h3

/-- The inclusion of the triangle in the strip is an embedding of marked surfaces, from the
triangle with its boundary to the strip with the end locus of the triangle. -/
theorem isMarkedEmbedding_endLocus :
    IsMarkedEmbedding orientation Bigon.orientation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary surface)
      endLocus (Subtype.val : surface → Icc (0 : ℝ) 1 × ℝ) where
  contMDiff := contMDiff_subtype_val
  injective := Subtype.val_injective
  preserves := Bigon.orientation.restrictOpens_preserves surface
  boundary := fun x hx => (mem_boundary_strip_iff _).2 ((mem_boundary_iff x).1 hx)
  mapsTo := fun x hx => ⟨(mem_boundary_strip_iff _).2 ((mem_boundary_iff x).1 hx), x.2⟩
  component := fun x hx y _ h => by
    have h1 := connectedComponentIn_preimage_val_eq endLocus_subset_surface (x := x) (y := y)
      ⟨(mem_boundary_strip_iff _).2 ((mem_boundary_iff x).1 hx), x.2⟩ h
    rwa [preimage_val_endLocus] at h1

/-- **Isotopies of the strip through tangles of the triangle are isotopies of the triangle.**
If the image in the strip of a stated tangle `T` of the triangle is isotopic, through stated
tangles of the strip with the end locus of the triangle, to `U`, then `U` is the image of a
stated tangle of the triangle to which `T` is isotopic. -/
theorem exists_isotopicB_of_mapEmbedding
    {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface}
    {U : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) endLocus ℤˣ}
    (h : (T.mapEmbedding isMarkedEmbedding_endLocus).IsotopicB U) :
    ∃ T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) surface,
      U.1.1 = incl '' T'.1.1 ∧ (∀ l, U.1.2 l = incl '' T'.1.2 l) ∧ T.IsotopicB T' := by
  have : Nonempty surface := ⟨toSurface (⟨0, left_mem_Icc.2 zero_le_one⟩, 0)⟩
  refine StatedTangle.IsotopicB.exists_lift_opens (V := surface) (fun x hx => ?_)
    endLocus_subset_surface preimage_val_endLocus.symm rfl (fun _ => rfl) h
  rw [mem_surface_iff]
  intro h1
  exact absurd ((mem_boundary_strip_iff x).2 (Or.inr h1))
    ((((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx)

/-! ### The separating shear -/

/-- A positive lower bound of finitely many positive numbers. -/
private theorem exists_pos_forall_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- A smooth step in the direction of the right edge: `0` up to `1/2 - ε` and `1` from
`1/2 + ε` on. -/
def notchStep (ε y : ℝ) : ℝ :=
  Real.smoothTransition ((y - (1 / 2 - ε)) / (2 * ε))

theorem contDiff_notchStep (ε : ℝ) : ContDiff ℝ ∞ (notchStep ε) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem notchStep_of_le {ε y : ℝ} (hε : 0 < ε) (hy : y ≤ 1 / 2 - ε) : notchStep ε y = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem notchStep_of_ge {ε y : ℝ} (hε : 0 < ε) (hy : 1 / 2 + ε ≤ y) : notchStep ε y = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)

section Shear

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **The separating shear.**  A stated tangle of the strip with the end locus of the triangle
is isotopic, by a change of heights `F` near the right edge, to one all of whose ends above the
removed point are higher than all its ends below it; the sheared parametrisation is a boundary
tangle of the strip proper. -/
theorem exists_isotopicB_separated (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) endLocus c a)
    (σ : Fin m → Bool → ℤˣ) :
    ∃ (F : (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
      (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) endLocus (fun i => F ∘ c i)
        (fun j => F ∘ a j)),
      (StatedTangle.ofParam h σ).IsotopicB (StatedTangle.ofParam h' σ) ∧
        IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
          (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i => F ∘ c i)
          (fun j => F ∘ a j) ∧
        (∀ p, (F p).1 = p.1) ∧
        ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
          ((a j (t, 0)).1.1 : ℝ) = 1 → ((a j' (t', 0)).1.1 : ℝ) = 1 →
          (a j (t, 0)).1.2 < 1 / 2 → 1 / 2 < (a j' (t', 0)).1.2 →
          (F (a j (t, 0))).2 < (F (a j' (t', 0))).2 := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hendX := h.2.1
  have hxb : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ((a j (t, 0)).1.1 : ℝ) = 0 ∨ ((a j (t, 0)).1.1 : ℝ) = 1 := fun j t ht =>
    (mem_boundary_strip_iff _).1 (hendX j t ht 0 h0).1.1
  -- the distance of the ends on the right edge to the removed point
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      ((a j (t, 0)).1.1 : ℝ) = 1 → ε ≤ |(a j (t, 0)).1.2 - 1 / 2| := by
    obtain ⟨ε, hε, hle⟩ := exists_pos_forall_le (ι := Fin m × ({0, 1} : Set ℝ))
      (fun e => if ((a e.1 ((e.2 : ℝ), 0)).1.1 : ℝ) = 1 then
        |(a e.1 ((e.2 : ℝ), 0)).1.2 - 1 / 2| else 1) (fun e => by
        split_ifs with hx
        · exact abs_pos.2 (sub_ne_zero.2
            ((mem_surface_iff _).1 (hendX e.1 _ e.2.2 0 h0).1.2 hx))
        · exact one_pos)
    refine ⟨ε, hε, fun j t ht hx => ?_⟩
    have h1 := hle (j, ⟨t, ht⟩)
    simp only [if_pos hx] at h1
    exact h1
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
  let g : Icc (0 : ℝ) 1 × ℝ → ℝ := fun z => Bigon.cutRight z.1 * notchStep ε z.2
  let Φ : ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ := fun u p =>
    (p.1, p.2 + u * ((2 * M + 1) * g p.1))
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => Φ q.1 q.2 := by
    have hh : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ × ℝ =>
        v.2.2.2 + v.1 * ((2 * M + 1) * (Bigon.cutRight v.2.1 * notchStep ε v.2.2.1)) :=
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).add (contDiff_fst.mul
        (contDiff_const.mul ((Bigon.contDiff_cutRight.comp (contDiff_fst.comp contDiff_snd)).mul
          ((contDiff_notchStep ε).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))))))
    have h21 : ContMDiff (𝓘(ℝ, ℝ).prod (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
        fun q : ℝ × (Icc (0 : ℝ) 1 × ℝ) × ℝ => q.2.1 := contMDiff_fst.comp contMDiff_snd
    exact h21.prodMk (hh.contMDiff.comp Bigon.contMDiff_thickStrip_coords)
  have hΦu : ∀ u : ℝ, ContMDiff (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ (Φ u) := fun u =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  -- the shear at the ends: it lifts the ends above the removed point, by the same amount
  have hgend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      g (a j (t, s)).1 =
        if ((a j (t, 0)).1.1 : ℝ) = 1 ∧ 1 / 2 < (a j (t, 0)).1.2 then 1 else 0 := by
    intro j t ht s hs
    rw [(hendX j t ht s hs).2]
    show Bigon.cutRight _ * notchStep ε _ = _
    rcases hxb j t ht with hx | hx
    · rw [hx, Bigon.cutRight_of_le (by norm_num), zero_mul, if_neg]
      rintro ⟨h1, -⟩
      norm_num at h1
    · have hle := hεle j t ht hx
      rw [hx, Bigon.cutRight_of_ge (by norm_num), one_mul]
      by_cases hy : 1 / 2 < (a j (t, 0)).1.2
      · rw [if_pos ⟨rfl, hy⟩]
        rw [abs_of_pos (by linarith)] at hle
        exact notchStep_of_ge hε (by linarith)
      · rw [if_neg fun h1 => hy h1.2]
        rw [abs_of_nonpos (by linarith)] at hle
        exact notchStep_of_le hε (by linarith)
  -- the members of the shear are tangles of the triangle
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) endLocus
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
      have hcc' : connectedComponentIn endLocus (a j (t, s)).1 =
          connectedComponentIn endLocus (a j' (t', s')).1 := hcc
      have hz' : (a j (t, s)).2 + u * ((2 * M + 1) * g (a j (t, s)).1) =
          (a j' (t', s')).2 + u * ((2 * M + 1) * g (a j' (t', s')).1) := hz
      have hside := eq_of_connectedComponentIn_endLocus_eq (hendX j t ht s hs).1
        (hendX j' t' ht' s' hs').1 hcc'
      rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2] at hside
      have hiff : (((a j (t, 0)).1.1 : ℝ) = 1 ∧ 1 / 2 < (a j (t, 0)).1.2) ↔
          (((a j' (t', 0)).1.1 : ℝ) = 1 ∧ 1 / 2 < (a j' (t', 0)).1.2) :=
        ⟨fun h1 => ⟨hside.1 ▸ h1.1, (hside.2 h1.1).1 h1.2⟩,
          fun h1 => ⟨hside.1.symm ▸ h1.1, (hside.2 (hside.1.symm ▸ h1.1)).2 h1.2⟩⟩
      rw [hgend j t ht s hs, hgend j' t' ht' s' hs', if_congr hiff rfl rfl] at hz'
      exact h.2.2.2 _ hp _ hq hpb hqb hcc' (by linarith)
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦ0 : Φ 0 = id := by
    funext p
    show (p.1, p.2 + 0 * ((2 * M + 1) * g p.1)) = p
    rw [zero_mul, add_zero]
  have hF1 : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (Φ 1 (a j (t, s))).2 =
      (a j (t, s)).2 + (2 * M + 1) *
        if ((a j (t, 0)).1.1 : ℝ) = 1 ∧ 1 / 2 < (a j (t, 0)).1.2 then 1 else 0 := by
    intro j t ht s hs
    show (a j (t, s)).2 + 1 * ((2 * M + 1) * g (a j (t, s)).1) = _
    rw [hgend j t ht s hs, one_mul]
  refine ⟨Φ 1, hT 1 h11, h.isotopicB_comp hΦ hΦ0 hT σ, ⟨(hT 1 h11).1, fun j t ht s hs =>
    ⟨endLocus_subset_boundary ((hT 1 h11).2.1 j t ht s hs).1, ((hT 1 h11).2.1 j t ht s hs).2⟩,
    (hT 1 h11).2.2.1, ?_⟩, fun _ => rfl, fun j j' t ht t' ht' hx hx' hy hy' => ?_⟩
  · rw [TangleStack.bandSystemSet_comp]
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
    by_cases hU : ((a j (t, 0)).1.1 : ℝ) = 1 ∧ 1 / 2 < (a j (t, 0)).1.2
    · by_cases hU' : ((a j' (t', 0)).1.1 : ℝ) = 1 ∧ 1 / 2 < (a j' (t', 0)).1.2
      · refine (hT 1 h11).2.2.2 _ (by rw [TangleStack.bandSystemSet_comp]; exact ⟨_, hp, rfl⟩)
          _ (by rw [TangleStack.bandSystemSet_comp]; exact ⟨_, hq, rfl⟩) hpb hqb ?_ hz
        refine connectedComponentIn_endLocus_eq (hendX j t ht s hs).1 (hendX j' t' ht' s' hs').1
          ?_ fun _ => ?_
        · rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2]
          exact hx
        · rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2]
          exact ⟨fun _ => hU'.2, fun _ => hU.2⟩
      · rw [if_pos hU, if_neg hU'] at hz'
        linarith
    · by_cases hU' : ((a j' (t', 0)).1.1 : ℝ) = 1 ∧ 1 / 2 < (a j' (t', 0)).1.2
      · rw [if_neg hU, if_pos hU'] at hz'
        linarith
      · refine (hT 1 h11).2.2.2 _ (by rw [TangleStack.bandSystemSet_comp]; exact ⟨_, hp, rfl⟩)
          _ (by rw [TangleStack.bandSystemSet_comp]; exact ⟨_, hq, rfl⟩) hpb hqb ?_ hz
        refine connectedComponentIn_endLocus_eq (hendX j t ht s hs).1 (hendX j' t' ht' s' hs').1
          ?_ fun h1 => ?_
        · rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2]
          exact hx
        · rw [(hendX j t ht s hs).2] at h1
          rw [(hendX j t ht s hs).2, (hendX j' t' ht' s' hs').2]
          exact ⟨fun h2 => absurd ⟨h1, h2⟩ hU, fun h2 => absurd ⟨hx ▸ h1, h2⟩ hU'⟩
  · rw [hF1 j t ht 0 h0, hF1 j' t' ht' 0 h0, if_neg fun h1 => absurd h1.2 (not_lt.2 hy.le),
      if_pos ⟨hx', hy'⟩]
    have hMp := abs_le.1 (hM j t ht 0 h0)
    have hMq := abs_le.1 (hM j' t' ht' 0 h0)
    linarith

end Shear

end BigonTriangle

end Skein
