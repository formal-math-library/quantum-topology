/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.HeightInterpolation
import Canon.Lemmas.Skein.Wall.ThinEnds
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The heights of the ends of a family of tangles made constant

A *change of heights* of the thickened surface `S × ℝ` is a map `(x, z) ↦ (x, φ x z)`, where
every `φ x` is an increasing function of the height.  Such maps carry germs of tangles with ends
(`Skein.KRel.IsTangleGerm`) to germs of tangles.  Along a family of germs of tangles the heights
of the ends move; a smooth family of changes of heights, the identity at time `0` and over a
given closed set off the boundary, brings them back to their heights at time `0`
(`Skein.KRel.IsTangleGermFamily.exists_heightChange`).

The ends are grouped by the component of the end locus over which they lie, which does not
change in time (`Skein.KRel.IsTangleGermFamily.connectedComponentIn_end`).  The end points of one group sweep out a compact set; these compact sets are
pairwise disjoint and have cut-off functions with pairwise disjoint supports off the given
closed set.  The heights of the ends of one group are pairwise distinct at all times, and are
brought back to their initial values by a family of increasing diffeomorphisms of the line
(`Skein.KRel.exists_interpolation`).  The change of heights is the convex combination of the
identity and these diffeomorphisms with the cut-off functions as weights.

## Main results

* `Skein.KRel.injective_mfderiv_heightChange`: the differential of a change of heights is
  injective where the derivative of `φ x` does not vanish.
* `Skein.IsBandGerm.comp_heightChange`, `Skein.KRel.IsTangleGerm.comp_heightChange`: germs of
  bands and of tangles under a change of heights.
* `Skein.KRel.IsTangleGermFamily.comp_heightChange`: a family of germs of tangles under a smooth
  family of changes of heights which brings the ends back to their heights at time `0`.
* `Skein.KRel.exists_contMDiff_cutoff_of_isCompact`: smooth cut-off functions of compact subsets
  of a Hausdorff manifold of finite dimension, with no assumption of countability.
* `Skein.KRel.deriv_pos_and_surjective_add_mul_sub`: convex combinations of the identity with an
  increasing surjection of the line.
* `Skein.KRel.IsTangleGermFamily.exists_heightChange`: the heights of the ends made constant.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

namespace KRel

/-! ### Cut-off functions and convex combinations -/

/-- Finitely many pairwise disjoint compact subsets of a Hausdorff space have pairwise disjoint
open neighbourhoods. -/
theorem exists_isOpen_pairwise_disjoint {Y : Type*} [TopologicalSpace Y] [T2Space Y] {ι : Type*}
    [Finite ι] {K : ι → Set Y} (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K)) :
    ∃ U : ι → Set Y, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧ Pairwise (Disjoint on U) := by
  have h1 : Pairwise (Disjoint on fun i => 𝓝ˢ (K i)) := fun i j hij =>
    separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij))
  obtain ⟨V, hV, hVd⟩ := h1.exists_mem_filter_of_disjoint
  exact ⟨fun i => interior (V i), fun i => isOpen_interior,
    fun i => subset_interior_iff_mem_nhdsSet.2 (hV i),
    fun i j hij => (hVd hij).mono interior_subset interior_subset⟩

/-- In a Hausdorff smooth manifold of finite dimension a compact set `K` inside an open set `U`
has a smooth cut-off function: with values in `[0, 1]`, equal to `1` on `K` and to `0` off
`U`. -/
theorem exists_contMDiff_cutoff_of_isCompact [FiniteDimensional ℝ E] [T2Space S]
    [IsManifold I ∞ S] {K U : Set S} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ K, χ x = 1) ∧ ∀ x, x ∉ U → χ x = 0 := by
  have hb : ∀ c : S, ∃ f : SmoothBumpFunction I c, c ∈ K → tsupport f ⊆ U := by
    intro c
    by_cases hc : c ∈ K
    · obtain ⟨f, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := I)
        (hU.mem_nhds (hKU hc))).ex_mem
      exact ⟨f, fun _ => hf⟩
    · exact ⟨Classical.arbitrary _, fun h => (hc h).elim⟩
  choose f hf using hb
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover (fun c => interior (f c ⁻¹' {1}))
    fun c _ => interior_mem_nhds.2 (f c).eventuallyEq_one
  refine ⟨fun x => 1 - ∏ c ∈ t, (1 - f c x), contMDiff_const.sub
    (contMDiff_finsetProd fun c _ => contMDiff_const.sub (f c).contMDiff), fun x => ?_,
    fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · exact sub_nonneg.2 (Finset.prod_le_one (fun c _ => sub_nonneg.2 (f c).le_one)
      fun c _ => sub_le_self _ (f c).nonneg)
  · exact sub_le_self _ (Finset.prod_nonneg fun c _ => sub_nonneg.2 (f c).le_one)
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (ht hx)
    have h1' : x ∈ f c ⁻¹' {1} := interior_subset hxc
    have h1 : f c x = 1 := h1'
    have h2 : ∏ c ∈ t, (1 - f c x) = 0 := Finset.prod_eq_zero hc (by rw [h1, sub_self])
    show 1 - ∏ c ∈ t, (1 - f c x) = 1
    rw [h2, sub_zero]
  · have h0 : ∀ c ∈ t, 1 - f c x = 1 := fun c hc => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hf c (htK c hc) h), sub_zero]
    show 1 - ∏ c ∈ t, (1 - f c x) = 0
    rw [Finset.prod_eq_one h0, sub_self]

/-- A convex combination of the identity of the line with a surjective function with positive
derivative has positive derivative and is surjective. -/
theorem deriv_pos_and_surjective_add_mul_sub {g : ℝ → ℝ} (hg : ∀ z, 0 < deriv g z)
    (hs : Surjective g) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (∀ z, 0 < deriv (fun z => z + c * (g z - z)) z) ∧ Surjective fun z => z + c * (g z - z) := by
  have hd : ∀ z, HasDerivAt g (deriv g z) z := fun z =>
    (differentiableAt_of_deriv_ne_zero (hg z).ne').hasDerivAt
  have hd' : ∀ z, HasDerivAt (fun z => z + c * (g z - z)) (1 + c * (deriv g z - 1)) z :=
    fun z => (hasDerivAt_id z).add (((hd z).sub (hasDerivAt_id z)).const_mul c)
  have hmono : Monotone g := (strictMono_of_deriv_pos hg).monotone
  have hcont : Continuous fun z => z + c * (g z - z) :=
    continuous_iff_continuousAt.2 fun z => (hd' z).continuousAt
  refine ⟨fun z => ?_, fun w => ?_⟩
  · rw [(hd' z).deriv]
    rcases h0.eq_or_lt with rfl | hc
    · simp
    · nlinarith [mul_pos hc (hg z)]
  · obtain ⟨y, rfl⟩ := hs w
    have h2 : g y ∈ Icc (min (g y) y + c * (g (min (g y) y) - min (g y) y))
        (max (g y) y + c * (g (max (g y) y) - max (g y) y)) := by
      have h3 : g (min (g y) y) ≤ g y := hmono (min_le_right _ _)
      have h4 : g y ≤ g (max (g y) y) := hmono (le_max_right _ _)
      have h5 := min_le_left (g y) y
      have h6 := le_max_left (g y) y
      constructor
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h3), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h5)]
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h6)]
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (min_le_max (a := g y) (b := y))
      hcont.continuousOn h2
    exact ⟨z, hz⟩

/-! ### Changes of heights -/

/-- A point of the thickened surface `S × ℝ` is a boundary point exactly when it lies over a
boundary point of the surface. -/
theorem mem_boundary_prod_line_iff {p : S × ℝ} :
    p ∈ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 ∈ I.boundary S := by
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact ⟨fun h => h.1, fun h => ⟨h, mem_univ _⟩⟩

omit [TopologicalSpace S] in
/-- A change of heights `(x, z) ↦ (x, φ x z)` which is strictly increasing on every fibre is
injective. -/
theorem injective_heightChange {φ : S → ℝ → ℝ} (hφ : ∀ x, StrictMono (φ x)) :
    Injective fun p : S × ℝ => (p.1, φ p.1 p.2) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ h
  obtain ⟨rfl, h2⟩ := Prod.mk.inj h
  exact Prod.ext rfl ((hφ x).injective h2)

/-- The differential of a change of heights `(x, z) ↦ (x, φ x z)` is injective at the points
where the derivative of `φ x` does not vanish. -/
theorem injective_mfderiv_heightChange {φ : S → ℝ → ℝ} {p : S × ℝ}
    (hφ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => φ q.1 q.2) p)
    (hpos : deriv (φ p.1) p.2 ≠ 0) :
    Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (fun q : S × ℝ => (q.1, φ q.1 q.2)) p) := by
  rw [mfderiv_prodMk mdifferentiableAt_fst hφ]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : mfderiv (I.prod 𝓘(ℝ, ℝ)) I Prod.fst p v = 0 := congrArg Prod.fst hv
  have h2 : mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => φ q.1 q.2) p v = 0 :=
    congrArg Prod.snd hv
  rw [mfderiv_fst] at h1
  have hv1 : v.1 = 0 := h1
  have h3 : mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q : S × ℝ => φ q.1 q.2) p v =
      mfderiv I 𝓘(ℝ, ℝ) (fun z : S => φ z p.2) p.1 v.1 +
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => φ p.1 z) p.2 v.2 :=
    mfderiv_prod_eq_add_apply hφ
  have h4 : mfderiv I 𝓘(ℝ, ℝ) (fun z : S => φ z p.2) p.1 v.1 = 0 :=
    (congrArg (mfderiv I 𝓘(ℝ, ℝ) (fun z : S => φ z p.2) p.1) hv1).trans
      (map_zero (mfderiv I 𝓘(ℝ, ℝ) (fun z : S => φ z p.2) p.1))
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => φ p.1 z) p.2 v.2 = v.2 * deriv (φ p.1) p.2 := by
    have h := fderiv_eq_smul_deriv (𝕜 := ℝ) (F := ℝ) (f := φ p.1) (x := p.2) v.2
    rw [smul_eq_mul] at h
    rw [mfderiv_eq_fderiv]
    exact h
  have h6 : v.2 * deriv (φ p.1) p.2 = 0 :=
    h5.symm.trans <| (zero_add _).symm.trans <|
      (congrArg (· + mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun z : ℝ => φ p.1 z) p.2 v.2) h4.symm).trans <|
        h3.symm.trans h2
  exact Prod.ext hv1 ((mul_eq_zero.1 h6).resolve_right hpos)

/-- A smooth change of heights `(x, z) ↦ (x, φ x z)` with positive derivative on every fibre
carries germs of bands of the thickened surface to germs of bands. -/
theorem _root_.Skein.IsBandGerm.comp_heightChange {n : ℕ} {b : Fin n → ℝ × ℝ → S × ℝ}
    (hb : IsBandGerm (I.prod 𝓘(ℝ, ℝ)) b) {φ : S → ℝ → ℝ}
    (hφ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : S × ℝ => φ q.1 q.2)
    (hpos : ∀ x z, 0 < deriv (φ x) z) :
    IsBandGerm (I.prod 𝓘(ℝ, ℝ)) fun i q => ((b i q).1, φ (b i q).1 (b i q).2) := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hb
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : S × ℝ => (q.1, φ q.1 q.2) := contMDiff_fst.prodMk hφ
  have hΦinj := injective_heightChange fun x => strictMono_of_deriv_pos (hpos x)
  refine ⟨fun i => hΦ.comp (hsm i), fun i s t => ?_, fun i s => ?_,
    fun i j s s' h => hsep i j s s' (hΦinj h), fun i s => ?_⟩
  · show ((b i (s + 1, t)).1, φ (b i (s + 1, t)).1 (b i (s + 1, t)).2) = _
    rw [hper i s t]
  · have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun q => ((b i q).1, φ (b i q).1 (b i q).2)) (s, 0) =
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun q : S × ℝ => (q.1, φ q.1 q.2))
          (b i (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (b i) (s, 0)) :=
      mfderiv_comp (s, 0) (hΦ.mdifferentiableAt (by simp)) ((hsm i).mdifferentiableAt (by simp))
    rw [h3]
    exact (injective_mfderiv_heightChange (hφ.mdifferentiableAt (by simp))
      (hpos _ _).ne').comp (hinj i s)
  · have h4 := hint i s
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h4 ⊢
    intro h5
    have h6 : (b i (s, 0)).1 ∈ I.boundary S :=
      mem_boundary_prod_line_iff (p := ((b i (s, 0)).1, φ (b i (s, 0)).1 (b i (s, 0)).2)).1 h5
    exact h4 (mem_boundary_prod_line_iff.2 h6)

variable {X : Set S} {n m : ℕ}

/-- A smooth change of heights `(x, z) ↦ (x, φ x z)` with positive derivative on every fibre
carries a germ of a tangle to a germ of a tangle, provided that the new heights of the ends
over one component of `X` are distinct. -/
theorem IsTangleGerm.comp_heightChange {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleGerm I X c a) {φ : S → ℝ → ℝ}
    (hφ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : S × ℝ => φ q.1 q.2)
    (hpos : ∀ x z, 0 < deriv (φ x) z)
    (hend : ∀ j j', ∀ t ∈ ({0, 1} : Set ℝ), ∀ t' ∈ ({0, 1} : Set ℝ),
      connectedComponentIn X (a j (t, 0)).1 = connectedComponentIn X (a j' (t', 0)).1 →
      φ (a j (t, 0)).1 (a j (t, 0)).2 = φ (a j' (t', 0)).1 (a j' (t', 0)).2 → j = j' ∧ t = t') :
    IsTangleGerm I X (fun i q => ((c i q).1, φ (c i q).1 (c i q).2))
      fun j q => ((a j q).1, φ (a j q).1 (a j q).2) := by
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : S × ℝ => (q.1, φ q.1 q.2) := contMDiff_fst.prodMk hφ
  have hΦinj := injective_heightChange fun x => strictMono_of_deriv_pos (hpos x)
  refine ⟨h.closed.comp_heightChange hφ hpos, fun j => hΦ.comp_contMDiffOn (h.contMDiffOn j),
    fun j t ht => ?_, fun j j' t ht t' ht' he => h.arc_injective j j' t ht t' ht' (hΦinj he),
    fun i s j t ht he => h.closed_ne_arc i s j t ht (hΦinj he), fun j t ht s => ?_,
    fun j t ht s => h.end_vertical j t ht s, fun j t ht => ?_, hend⟩
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) (t, 0) ⟨ht, mem_univ _⟩)
    have h3 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ))
        (fun q => ((a j q).1, φ (a j q).1 (a j q).2)) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) =
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (fun q : S × ℝ => (q.1, φ q.1 q.2))
          (a j (t, 0))).comp
          (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)) :=
      mfderiv_comp_mfderivWithin (t, 0) (hΦ.mdifferentiableAt (by simp))
        ((h.contMDiffOn j (t, 0) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)) hu
    rw [h3]
    exact (injective_mfderiv_heightChange (hφ.mdifferentiableAt (by simp))
      (hpos _ _).ne').comp (h.injective_mfderivWithin j t ht)
  · rw [← h.mem_boundary_iff j t ht s, mem_boundary_prod_line_iff, mem_boundary_prod_line_iff]
  · have h5 : (fun s => φ (a j (t, s)).1 (a j (t, s)).2) =
        φ (a j (t, 0)).1 ∘ fun s => (a j (t, s)).2 := by
      funext s
      rw [Function.comp_apply, (h.end_vertical j t ht s).1]
    have h6 := h.end_upward j t ht
    rw [h5, deriv_comp (0 : ℝ) (differentiableAt_of_deriv_ne_zero (hpos _ _).ne')
      (differentiableAt_of_deriv_ne_zero h6.ne')]
    exact mul_pos (hpos _ _) h6

variable {C : ℝ → Fin n → ℝ × ℝ → S × ℝ} {A : ℝ → Fin m → ℝ × ℝ → S × ℝ}

/-- The points of the transversals of the arcs of a family of germs of tangles depend smoothly
on the time. -/
theorem IsTangleGermFamily.contMDiff_apply (h : IsTangleGermFamily I X C A) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ fun u => A u j (t, s) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun u : ℝ => (u, t, s) :=
    contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  exact contMDiffOn_univ.1 ((h.contMDiffOn j).comp h1.contMDiffOn fun u _ =>
    ⟨mem_univ _, ht, mem_univ _⟩)

/-- A smooth family of changes of heights `(x, z) ↦ (x, f u x z)` with positive derivative on
every fibre, which brings the ends back to their heights at time `0`, carries a family of germs
of tangles to a family of germs of tangles. -/
theorem IsTangleGermFamily.comp_heightChange (h : IsTangleGermFamily I X C A)
    {f : ℝ → S → ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : ℝ × S × ℝ => f q.1 q.2.1 q.2.2)
    (hpos : ∀ u x z, 0 < deriv (f u x) z)
    (hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      f u (A u j (t, 0)).1 (A u j (t, 0)).2 = (A 0 j (t, 0)).2) :
    IsTangleGermFamily I X (fun u i q => ((C u i q).1, f u (C u i q).1 (C u i q).2))
      fun u j q => ((A u j q).1, f u (A u j q).1 (A u j q).2) := by
  refine ⟨fun i => ?_, fun j => ?_, fun u hu => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
        fun q : ℝ × ℝ × ℝ => (q.1, C q.1 i q.2) :=
      contDiff_fst.contMDiff.prodMk (h.contMDiff i)
    exact (contMDiff_fst.comp (h.contMDiff i)).prodMk (hf.comp h1)
  · have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
        (fun q : ℝ × ℝ × ℝ => (q.1, A q.1 j q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk (h.contMDiffOn j)
    exact (contMDiff_fst.comp_contMDiffOn (h.contMDiffOn j)).prodMk (hf.comp_contMDiffOn h1)
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hφ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun q : S × ℝ => f u q.1 q.2 :=
      hf.comp (contMDiff_const.prodMk contMDiff_id)
    refine (h.isTangleGerm hu).comp_heightChange hφ (hpos u) fun j j' t ht t' ht' hcomp hh => ?_
    rw [hend u hu j t ht, hend u hu j' t' ht'] at hh
    rw [h.connectedComponentIn_end hu j ht, h.connectedComponentIn_end hu j' ht'] at hcomp
    exact (h.isTangleGerm h0).end_height j j' t ht t' ht' hcomp hh

/-! ### The heights of the ends made constant -/

/-- **The heights of the ends made constant in time.**  Along a family of germs of tangles
there is a smooth family `f u` of changes of heights, the identity at time `0` and over a given
closed set `W` off the boundary, such that the family `(x, h) ↦ (x, f u x h)` of the germs has
its ends at constant heights. -/
theorem IsTangleGermFamily.exists_heightChange [FiniteDimensional ℝ E] [T2Space S]
    [IsManifold I ∞ S] {W : Set S} (hW : IsClosed W) (hWX : Disjoint W (I.boundary S))
    (hX : X ⊆ I.boundary S) (h : IsTangleGermFamily I X C A) :
    ∃ f : ℝ → S → ℝ → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × S × ℝ => f q.1 q.2.1 q.2.2) ∧
      (∀ u x z, 0 < deriv (f u x) z) ∧ (∀ u x, Function.Surjective (f u x)) ∧
      (∀ x z, f 0 x z = z) ∧ (∀ u, ∀ x ∈ W, ∀ z, f u x z = z) ∧
      IsTangleGermFamily I X (fun u i q => ((C u i q).1, f u (C u i q).1 (C u i q).2))
        (fun u j q => ((A u j q).1, f u (A u j q).1 (A u j q).2)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
        f u (A u j (t, 0)).1 (A u j (t, 0)).2 = (A 0 j (t, 0)).2 := by
  classical
  have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  -- the ends, their points of the surface, their heights and their components
  set xe : Fin m × ({0, 1} : Set ℝ) → ℝ → S := fun e u => (A u e.1 ((e.2 : ℝ), 0)).1 with hxe
  set pe : Fin m × ({0, 1} : Set ℝ) → ℝ → ℝ := fun e u => (A u e.1 ((e.2 : ℝ), 0)).2 with hpe
  set comp : Fin m × ({0, 1} : Set ℝ) → Set S := fun e => connectedComponentIn X (xe e 0)
    with hcomp
  have hxX : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, xe e u ∈ X := fun e u hu =>
    ((h.isTangleGerm hu).end_vertical e.1 e.2 e.2.2 0).2
  have hxcomp : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, connectedComponentIn X (xe e u) = comp e :=
    fun e u hu => h.connectedComponentIn_end hu e.1 e.2.2
  have hxmem : ∀ e, ∀ u ∈ Icc (0 : ℝ) 1, xe e u ∈ comp e := fun e u hu => by
    rw [← hxcomp e u hu]
    exact mem_connectedComponentIn (hxX e u hu)
  have hxc : ∀ e, Continuous (xe e) := fun e =>
    continuous_fst.comp (h.contMDiff_apply e.1 (h01 _ e.2.2) 0).continuous
  have hpc : ∀ e, ContDiff ℝ ∞ (pe e) := fun e =>
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp (h.contMDiff_apply e.1 (h01 _ e.2.2) 0))
  -- the groups of ends and their trajectories
  let ι : Type _ := Set.range comp
  have : Fintype ι := Fintype.ofFinite ι
  set K : ι → Set S := fun g => ⋃ e : {e // comp e = (g : Set S)}, xe e.1 '' Icc (0 : ℝ) 1
    with hK
  have hKc : ∀ g, IsCompact (K g) := fun g =>
    isCompact_iUnion fun e => isCompact_Icc.image (hxc e.1)
  have hKg : ∀ g : ι, K g ⊆ (g : Set S) ∩ X := by
    intro g x hx
    obtain ⟨e, u, hu, rfl⟩ := mem_iUnion.1 hx
    have h1 := hxmem e.1 u hu
    rw [e.2] at h1
    exact ⟨h1, hxX e.1 u hu⟩
  have hKd : Pairwise (Disjoint on K) := by
    intro g g' hgg'
    refine Set.disjoint_left.2 fun x hx hx' => hgg' (Subtype.ext ?_)
    obtain ⟨e, he⟩ := g.2
    obtain ⟨e', he'⟩ := g'.2
    have h1 := (hKg g hx).1
    have h2 := (hKg g' hx').1
    rw [← he] at h1
    rw [← he'] at h2
    rw [← he, ← he']
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  obtain ⟨U₀, hU₀o, hKU₀, hU₀d⟩ := exists_isOpen_pairwise_disjoint hKc hKd
  -- the cut-off functions of the groups
  have hcut : ∀ g, ∃ χ : S → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
      (∀ x ∈ K g, χ x = 1) ∧ ∀ x, x ∉ U₀ g ∩ Wᶜ → χ x = 0 := fun g =>
    exists_contMDiff_cutoff_of_isCompact (hKc g) ((hU₀o g).inter hW.isOpen_compl)
      fun x hx => ⟨hKU₀ g hx, fun hxW => Set.disjoint_left.1 hWX hxW (hX (hKg g hx).2)⟩
  choose χ hχs hχ0 hχ1 hχK hχU using hcut
  -- the changes of heights of the groups
  have hint : ∀ g : ι, ∃ γ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun y : ℝ × ℝ => γ y.1 y.2) ∧
      (∀ u z, 0 < deriv (γ u) z) ∧ (∀ u, Function.Surjective (γ u)) ∧ (∀ z, γ 0 z = z) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ e : {e // comp e = (g : Set S)}, γ u (pe e.1 u) = pe e.1 0 := by
    intro g
    refine exists_interpolation (q := fun e : {e // comp e = (g : Set S)} => pe e.1)
      (fun e => hpc e.1) fun u hu e e' hee' => ?_
    have h1 := (h.isTangleGerm hu).end_height e.1.1 e'.1.1 e.1.2 e.1.2.2 e'.1.2 e'.1.2.2
      (((hxcomp e.1 u hu).trans (e.2.trans e'.2.symm)).trans (hxcomp e'.1 u hu).symm) hee'
    exact Subtype.ext (Prod.ext h1.1 (Subtype.ext h1.2))
  choose γ hγs hγpos hγsurj hγ0 hγe using hint
  set f : ℝ → S → ℝ → ℝ := fun u x z => z + ∑ g, χ g x * (γ g u z - z) with hf
  -- at each point at most one cut-off function does not vanish
  have hone : ∀ x g, χ g x ≠ 0 → ∀ g', g' ≠ g → χ g' x = 0 := by
    intro x g hg g' hg'
    by_contra hne
    have h1 : x ∈ U₀ g := by
      by_contra hx
      exact hg (hχU g x fun hh => hx hh.1)
    have h2 : x ∈ U₀ g' := by
      by_contra hx
      exact hne (hχU g' x fun hh => hx hh.1)
    exact Set.disjoint_left.1 (hU₀d hg') h2 h1
  have hform : ∀ x, ∃ (c : ℝ) (ψ : ℝ → ℝ → ℝ), 0 ≤ c ∧ c ≤ 1 ∧ (∀ u z, 0 < deriv (ψ u) z) ∧
      (∀ u, Surjective (ψ u)) ∧ ∀ u, f u x = fun z => z + c * (ψ u z - z) := by
    intro x
    by_cases hx : ∃ g, χ g x ≠ 0
    · obtain ⟨g, hg⟩ := hx
      refine ⟨χ g x, γ g, hχ0 g x, hχ1 g x, hγpos g, hγsurj g, fun u => funext fun z => ?_⟩
      show z + ∑ g', χ g' x * (γ g' u z - z) = _
      rw [Finset.sum_eq_single g (fun g' _ hg' => by rw [hone x g hg g' hg', zero_mul])
        fun hh => (hh (Finset.mem_univ g)).elim]
    · have hx' : ∀ g, χ g x = 0 := fun g => by_contra fun hg => hx ⟨g, hg⟩
      refine ⟨0, fun _ z => z, le_rfl, zero_le_one, fun u z => by simp, fun u => surjective_id,
        fun u => funext fun z => ?_⟩
      show z + ∑ g', χ g' x * (γ g' u z - z) = _
      simp [hx']
  have hfpos : ∀ u x z, 0 < deriv (f u x) z := by
    intro u x z
    obtain ⟨c, ψ, hc0, hc1, hψ, hψs, hfx⟩ := hform x
    rw [hfx u]
    exact (deriv_pos_and_surjective_add_mul_sub (hψ u) (hψs u) hc0 hc1).1 z
  have hfsurj : ∀ u x, Surjective (f u x) := by
    intro u x
    obtain ⟨c, ψ, hc0, hc1, hψ, hψs, hfx⟩ := hform x
    rw [hfx u]
    exact (deriv_pos_and_surjective_add_mul_sub (hψ u) (hψs u) hc0 hc1).2
  have hfs : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × S × ℝ => f q.1 q.2.1 q.2.2) := by
    have hz : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × S × ℝ => q.2.2) := contMDiff_snd.comp contMDiff_snd
    refine hz.add (contMDiff_finsetSum fun g _ => ?_)
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × S × ℝ => χ g q.2.1) := (hχs g).comp (contMDiff_fst.comp contMDiff_snd)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : ℝ × S × ℝ => (q.1, q.2.2)) := contMDiff_fst.prodMk_space hz
    exact h1.mul (((hγs g).contMDiff.comp h2).sub hz)
  have hfend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      f u (A u j (t, 0)).1 (A u j (t, 0)).2 = (A 0 j (t, 0)).2 := by
    intro u hu j t ht
    set e : Fin m × ({0, 1} : Set ℝ) := (j, ⟨t, ht⟩) with he
    set g : ι := ⟨comp e, mem_range_self e⟩ with hg
    have hxK : xe e u ∈ K g := mem_iUnion.2 ⟨⟨e, rfl⟩, u, hu, rfl⟩
    have h1 : χ g (xe e u) = 1 := hχK g _ hxK
    show pe e u + ∑ g', χ g' (xe e u) * (γ g' u (pe e u) - pe e u) = pe e 0
    rw [Finset.sum_eq_single g (fun g' _ hg' => by
      rw [hone (xe e u) g (by rw [h1]; exact one_ne_zero) g' hg', zero_mul])
      fun hh => (hh (Finset.mem_univ g)).elim, h1, one_mul, hγe g u hu ⟨e, rfl⟩]
    ring
  refine ⟨f, hfs, hfpos, hfsurj, fun x z => ?_, fun u x hx z => ?_,
    h.comp_heightChange hfs hfpos hfend, hfend⟩
  · show z + ∑ g, χ g x * (γ g 0 z - z) = z
    simp [hγ0]
  · show z + ∑ g, χ g x * (γ g u z - z) = z
    have h1 : ∀ g, χ g x = 0 := fun g => hχU g x fun hh => hh.2 hx
    simp [h1]

end KRel

end Skein
