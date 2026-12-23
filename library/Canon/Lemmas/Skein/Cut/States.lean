/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Heights
import Canon.Lemmas.Skein.Cut.Labelling
import Canon.Lemmas.Skein.Cut.Lift
import Canon.Lemmas.Skein.Cut.Segments
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Skein.Splitting

/-!
# The lifts of a tangle transverse to the wall of a cut map

Let `j : S₁ → S` cut the surface `S` along the wall `W` (`Skein.IsCutMap`), and let `T` be a
stated tangle of `S` that is transverse to the wall.  The bands of `T`, divided at the wall, lift
to `S₁`; so `T` is cut by `j` in the sense of `Skein.IsTangleCut`, and its lifts along `j`
(`Skein.IsSplittingHom.lifts`) are the labellings of its wall ends: the finitely many vertical
segments in which it meets the wall.

## Main results

* `Skein.IsCutBandSystem.exists_wallSegments`: the points over the wall of a system of bands
  cut along the wall form finitely many disjoint vertical segments.
* `Skein.IsCutMap.isTangleCut`: a cut map cuts every stated tangle transverse to its wall.
* `Skein.IsCutMap.t2Space`: a surface cut by a cut map from a Hausdorff surface is Hausdorff.
* `Skein.IsCutMap.existsUnique_mem_lifts`, `Skein.IsCutMap.eq_preimage_of_mem_lifts`: exactly one
  lift for every labelling of the wall ends, the preimage of the tangle and of the labelling.
* `Skein.IsCutMap.isWallLabelling_wallLabels`: the states on the wall of a lift are a labelling.
* `Skein.IsCutMap.lifts_nonempty`: a stated tangle transverse to the wall has a lift.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

/-! ### The wall ends of a system of cut bands -/

section Segments

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {W : Set S}
  {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {A : Fin m → ℝ × ℝ → S × ℝ}

/-- **The wall ends of cut bands.**  The points over the wall of a system of bands cut along the
wall form finitely many pairwise disjoint vertical segments over points of the wall: the ends
over the wall of the rectangles, two ends that meet being the same segment. -/
theorem IsCutBandSystem.exists_wallSegments (hA : IsCutBandSystem W c A) :
    ∃ (k : ℕ) (x : Fin k → S) (lo hi : Fin k → ℝ), (∀ i, x i ∈ W ∧ lo i < hi i) ∧
      {p | p ∈ bandSystemSet c A ∧ p.1 ∈ W} = ⋃ i, {x i} ×ˢ Icc (lo i) (hi i) ∧
      Pairwise fun i j => Disjoint ({x i} ×ˢ Icc (lo i) (hi i)) ({x j} ×ˢ Icc (lo j) (hi j)) := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the ends over the wall
  set x : Fin m × Bool → S := fun e => (A e.1 (endParam e.2, 0)).1 with hx
  set g : Fin m × Bool → ℝ → ℝ := fun e s => (A e.1 (endParam e.2, s)).2 with hg
  have hend : ∀ (e : Fin m × Bool) (s : ℝ), s ∈ Icc (-1 : ℝ) 1 →
      A e.1 (endParam e.2, s) = (x e, g e s) := fun e s hs =>
    Prod.ext (hA.vertical e.1 _ (endParam_mem e.2) s hs) rfl
  have hgc : ∀ e, ContinuousOn (g e) (Icc (-1 : ℝ) 1) := fun e =>
    continuous_snd.comp_continuousOn ((hA.contMDiffOn e.1).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs => endParam_mem_bandRect e.2 hs)
  have hgm : ∀ e, MonotoneOn (g e) (Icc (-1 : ℝ) 1) := fun e =>
    (hA.strictMonoOn e.1 _ (endParam_mem e.2)).monotoneOn
  -- the segment of an end is the image of the end
  have hseg : ∀ e : Fin m × Bool, ({x e} ×ˢ Icc (g e (-1)) (g e 1) : Set (S × ℝ)) =
      (fun s => A e.1 (endParam e.2, s)) '' Icc (-1 : ℝ) 1 := by
    intro e
    ext p
    constructor
    · rintro ⟨hp1, hp2⟩
      have hp1' : p.1 = x e := hp1
      obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) (hgc e) hp2
      exact ⟨s, hs, (hend e s hs).trans (Prod.ext hp1'.symm hgs)⟩
    · rintro ⟨s, hs, rfl⟩
      change A e.1 (endParam e.2, s) ∈ _
      rw [hend e s hs]
      exact ⟨rfl, hgm e hm1 hs hs.1, hgm e hs h1 hs.2⟩
  set seg : {e : Fin m × Bool // x e ∈ W} → Set (S × ℝ) := fun e =>
    {x e.1} ×ˢ Icc (g e.1 (-1)) (g e.1 1) with hsegdef
  have key : {p | p ∈ bandSystemSet c A ∧ p.1 ∈ W} = ⋃ e, seg e := by
    ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨hp | hp, hpW⟩
      · obtain ⟨i, s, t, ht, rfl⟩ := hp
        exact absurd hpW (hA.notMem_wall i s t ht)
      · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hp
        have ht : q.1 ∈ ({0, 1} : Set ℝ) := (hA.mem_iff k q hq).1 (Or.inr hpW)
        obtain ⟨b, hb⟩ : ∃ b, endParam b = q.1 := by
          rcases ht with h | h
          · exact ⟨false, h.symm⟩
          · exact ⟨true, h.symm⟩
        have hq' : A k q = (x (k, b), g (k, b) q.2) := by
          rw [← hend (k, b) q.2 hq.2, hb]
        have hxW : x (k, b) ∈ W := by
          have := hpW
          rw [hq'] at this
          exact this
        refine ⟨⟨(k, b), hxW⟩, ?_⟩
        rw [hq']
        exact ⟨rfl, hgm (k, b) hm1 hq.2 hq.2.1, hgm (k, b) hq.2 h1 hq.2.2⟩
    · rintro ⟨⟨e, he⟩, hp⟩
      have hp' : p ∈ (fun s => A e.1 (endParam e.2, s)) '' Icc (-1 : ℝ) 1 := hseg e ▸ hp
      obtain ⟨s, hs, rfl⟩ := hp'
      refine ⟨Or.inr (mem_iUnion.2 ⟨e.1, _, endParam_mem_bandRect e.2 hs, rfl⟩), ?_⟩
      change (A e.1 (endParam e.2, s)).1 ∈ W
      rw [hend e s hs]
      exact he
  -- two segments that meet are equal
  have hmeet : ∀ e e' : {e : Fin m × Bool // x e ∈ W}, (seg e ∩ seg e').Nonempty →
      seg e = seg e' := by
    rintro ⟨e, he⟩ ⟨e', he'⟩ ⟨p, hp, hp'⟩
    have hp1 : p ∈ (fun s => A e.1 (endParam e.2, s)) '' Icc (-1 : ℝ) 1 := hseg e ▸ hp
    have hp2 : p ∈ (fun s => A e'.1 (endParam e'.2, s)) '' Icc (-1 : ℝ) 1 := hseg e' ▸ hp'
    obtain ⟨s, hs, rfl⟩ := hp1
    obtain ⟨s', hs', hss⟩ := hp2
    change ({x e} ×ˢ Icc (g e (-1)) (g e 1) : Set (S × ℝ)) = {x e'} ×ˢ Icc (g e' (-1)) (g e' 1)
    rw [hseg e, hseg e']
    rcases hA.eq_of_eq e.1 e'.1 _ (endParam_mem_bandRect e.2 hs) _
      (endParam_mem_bandRect e'.2 hs') hss.symm with ⟨h1, h2⟩ | ⟨-, -, h3⟩
    · have h4 : e = e' := Prod.ext h1 (endParam_injective (congrArg Prod.fst h2))
      rw [h4]
    · exact image_congr fun r hr => h3 r hr
  -- an enumeration of the segments without repetition
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin (Set.range seg)
  choose rep hrep using fun σ : Set.range seg => σ.2
  refine ⟨k, fun i => x (rep (ε.symm i)).1, fun i => g (rep (ε.symm i)).1 (-1),
    fun i => g (rep (ε.symm i)).1 1, fun i => ⟨(rep (ε.symm i)).2,
      hA.strictMonoOn _ _ (endParam_mem _) hm1 h1 (by norm_num)⟩, ?_, ?_⟩
  · rw [key]
    ext p
    rw [mem_iUnion, mem_iUnion]
    constructor
    · rintro ⟨e, hp⟩
      refine ⟨ε ⟨seg e, e, rfl⟩, ?_⟩
      have h2 : seg (rep (ε.symm (ε ⟨seg e, e, rfl⟩))) = seg e := by
        rw [Equiv.symm_apply_apply]
        exact hrep ⟨seg e, e, rfl⟩
      change p ∈ seg (rep (ε.symm (ε ⟨seg e, e, rfl⟩)))
      rw [h2]
      exact hp
    · rintro ⟨i, hp⟩
      exact ⟨rep (ε.symm i), hp⟩
  · intro i i' hii
    change Disjoint (seg (rep (ε.symm i))) (seg (rep (ε.symm i')))
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    intro hne
    have h2 := hmeet _ _ hne
    rw [hrep, hrep] at h2
    exact hii (ε.symm.injective (Subtype.ext h2))

end Segments

/-! ### Cutting a transverse tangle -/

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {j : S₁ → S} {W : Set S} {T : StatedSurfaceTangle (𝓡∂ 2) S}

/-- **A cut map cuts the tangles transverse to its wall.**  Let `j : S₁ → S` cut the surface `S`
along the wall `W`, and let the stated tangle `T` of `S` be transverse to the wall.  Then the
preimage of the bands of `T` is the set of bands of a tangle of `S₁`, and the points of `T` over
the wall form finitely many vertical segments. -/
theorem IsCutMap.isTangleCut [T2Space S₁] (hj : IsCutMap j W) (hT : T.IsWallTransverse W) :
    IsTangleCut (S₀ := fun _ : Unit => S₁) (fun _ => j) W T := by
  obtain ⟨n, m, cl, a, σ, hp, hTe, h₁, h₂, h₃⟩ := hT
  have hT1 : T.1.1 = bandSystemSet cl a := congrArg Prod.fst hTe
  obtain ⟨n', m', c, A, hA, hset, -, -, -⟩ :=
    exists_isCutBandSystem hj.isClosed_wall hj.disjoint_wall_boundary hp h₁ h₂
  have hh : ∀ y y' : S₁, y' ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) y → ∀ t : ℝ,
      (j y, t) ∈ bandSystemSet c A → (j y', t) ∈ bandSystemSet c A → j y = j y' := by
    intro y y' hy' t hyt hyt'
    have hy : y ∈ (𝓡∂ 2).boundary S₁ := by
      by_contra hy
      rw [connectedComponentIn_eq_empty hy] at hy'
      exact hy'
    have hyC : y ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) y := mem_connectedComponentIn hy
    rw [hset] at hyt hyt'
    rcases hj.image_connectedComponentIn_boundary hy with hsub | hsub
    · have hpre : IsPreconnected (j '' connectedComponentIn ((𝓡∂ 2).boundary S₁) y) :=
        isPreconnected_connectedComponentIn.image j hj.continuous.continuousOn
      have h1 : j y' ∈ connectedComponentIn W (j y) :=
        hpre.subset_connectedComponentIn (mem_image_of_mem j hyC) hsub (mem_image_of_mem j hy')
      exact congrArg Prod.fst (h₃ (j y, t) (hT1 ▸ hyt) (j y', t) (hT1 ▸ hyt')
        (hsub (mem_image_of_mem j hyC)) (hsub (mem_image_of_mem j hy'))
        (connectedComponentIn_eq h1) rfl)
    · have hmem : ∀ z ∈ connectedComponentIn ((𝓡∂ 2).boundary S₁) y,
          ((j z, t) : S × ℝ) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
        intro z hz
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨connectedComponentIn_subset _ _ (hsub (mem_image_of_mem j hz)), mem_univ _⟩
      exact congrArg Prod.fst (hp.2.2.2 _ hyt _ hyt' (hmem y hyC) (hmem y' hy')
        (connectedComponentIn_eq (hsub (mem_image_of_mem j hy'))) rfl)
  obtain ⟨c₁, a₁, hp₁, hset₁, -, -⟩ := hj.exists_isTangleParam_of_isCutBandSystem hA hh
  obtain ⟨k, x, lo, hi, -, hseg, -⟩ := hA.exists_wallSegments
  refine ⟨hj.disjoint_wall_boundary, fun _ y => (hj.mem_boundary_iff y).trans Or.comm,
    fun x _ => ⟨(), hj.surjective x⟩, fun _ => ⟨n', m', c₁, a₁, hp₁, ?_⟩, k, x, lo, hi, ?_⟩
  · rw [hset₁, hset, hT1]
  · rw [← hseg, hset, ← hT1]
    rfl

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The surface cut by a cut map from a Hausdorff surface is Hausdorff: a cut map is closed and
onto, with finite fibres. -/
theorem IsCutMap.t2Space [T2Space S₁] (hj : IsCutMap j W) : T2Space S := by
  refine ⟨fun p q hpq => ?_⟩
  have hdis : Disjoint (j ⁻¹' {p}) (j ⁻¹' {q}) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact hpq (hz.symm.trans hz')
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hj.finite_preimage p).isCompact (hj.finite_preimage q).isCompact hdis
  refine ⟨(j '' Uᶜ)ᶜ, (j '' Vᶜ)ᶜ, (hj.isClosedMap _ hU.isClosed_compl).isOpen_compl,
    (hj.isClosedMap _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨z, hz, hzp⟩
    exact hz (hpU hzp)
  · rintro ⟨z, hz, hzq⟩
    exact hz (hqV hzq)
  · rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨z, rfl⟩ := hj.surjective y
    have hzU : z ∈ U := by
      by_contra h
      exact hy ⟨z, h, rfl⟩
    have hzV : z ∈ V := by
      by_contra h
      exact hy' ⟨z, h, rfl⟩
    exact Set.disjoint_left.1 hUV hzU hzV

variable [T2Space S₁]

/-- **The states on the wall of a lift form a labelling.**  If `T₁` is a lift along a cut map of
a stated tangle transverse to the wall, then the states of the ends of `T₁` over the wall form a
labelling of the wall ends of the tangle. -/
theorem IsCutMap.isWallLabelling_wallLabels (hj : IsCutMap j W) (hT : T.IsWallTransverse W)
    {T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ IsSplittingHom.lifts j T) :
    IsWallLabelling (wallEnds W T)
      (wallLabels (S₀ := fun _ : Unit => S₁) (fun _ => j) W fun _ => T₁) := by
  have := hj.t2Space
  exact (hj.isTangleCut hT).isWallLabelling_wallLabels hT₁

/-- **The lift with a labelling.**  A lift along a cut map of a stated tangle transverse to the
wall is determined by the states of its ends over the wall: its bands are the preimage of the
bands of the tangle, and its ends with a given state are the preimage of the ends of the tangle
and of the wall ends with this state. -/
theorem IsCutMap.eq_preimage_of_mem_lifts (hj : IsCutMap j W) (hT : T.IsWallTransverse W)
    {Λ : ℤˣ → Set (S × ℝ)} (hΛ : IsWallLabelling (wallEnds W T) Λ)
    {T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ IsSplittingHom.lifts j T)
    (hlab : wallLabels (S₀ := fun _ : Unit => S₁) (fun _ => j) W (fun _ => T₁) = Λ) :
    T₁.1 = (Prod.map j id ⁻¹' T.1.1, fun l => Prod.map j id ⁻¹' (Λ l ∪ T.1.2 l)) := by
  have := hj.t2Space
  have h := hj.isTangleCut hT
  have h1 := congrFun (h.eq_lift hΛ (T₀ := fun _ => T₁) hT₁ hlab) ()
  rw [h1]
  rfl

/-- **The cutting lemma for a cut map.**  A stated tangle transverse to the wall of a cut map
has exactly one lift for every labelling of its wall ends. -/
theorem IsCutMap.existsUnique_mem_lifts (hj : IsCutMap j W) (hT : T.IsWallTransverse W)
    {Λ : ℤˣ → Set (S × ℝ)} (hΛ : IsWallLabelling (wallEnds W T) Λ) :
    ∃! T₁ : StatedSurfaceTangle (𝓡∂ 2) S₁, T₁ ∈ IsSplittingHom.lifts j T ∧
      wallLabels (S₀ := fun _ : Unit => S₁) (fun _ => j) W (fun _ => T₁) = Λ := by
  have := hj.t2Space
  have h := hj.isTangleCut hT
  have he : (fun _ : Unit => h.lift hΛ ()) = h.lift hΛ := funext fun _ => rfl
  refine ⟨h.lift hΛ (), ⟨?_, ?_⟩, fun T₁ hT₁ => ?_⟩
  · have h1 := h.isCutLift_lift hΛ
    rw [← he] at h1
    exact h1
  · have h1 := h.wallLabels_lift hΛ
    rw [← he] at h1
    exact h1
  · exact congrFun (h.eq_lift hΛ (T₀ := fun _ => T₁) hT₁.1 hT₁.2) ()

/-- **A stated tangle transverse to the wall of a cut map has a lift.** -/
theorem IsCutMap.lifts_nonempty (hj : IsCutMap j W) (hT : T.IsWallTransverse W) :
    (IsSplittingHom.lifts j T).Nonempty := by
  have := hj.t2Space
  obtain ⟨T₀, hT₀⟩ := (hj.isTangleCut hT).exists_isCutLift
  have he : (fun _ : Unit => T₀ ()) = T₀ := funext fun _ => rfl
  refine ⟨T₀ (), ?_⟩
  change StatedTangle.IsCutLift (S₀ := fun _ : Unit => S₁) (fun _ => j) T fun _ => T₀ ()
  rw [he]
  exact hT₀

end Skein
