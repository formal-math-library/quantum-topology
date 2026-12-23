/-
Bands between the spheres of disjoint balls and the slabs that they span.
-/
import Canon.NormalSurfaces.Crushing.Proofs.BallSplit

/-!
# Bands between balls

A space with finitely many disjoint balls is given, and outside the balls finitely many disjoint
bands, circle times interval times interval, which run from sphere to sphere.  The end bands are
the rims of slabs in the balls, which leave finitely many balls beside them.

## Main definitions

* `NormalSurfaces.BandedBalls`: balls and bands.
* `NormalSurfaces.BandSlabs`: slabs spanned by the ends of the bands, and the balls beside them.

## Main results

* `NormalSurfaces.BandedBalls.nonempty_bandSlabs`.
-/

open Set Metric Function Topology Canon

noncomputable section

namespace NormalSurfaces

/-- The domain of a band: a point of the circle, one along the band from end to end, and one
across it. -/
abbrev stripDomain : Set (EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2

/-- Disjoint balls and disjoint bands outside them from sphere to sphere. -/
structure BandedBalls (Z : Type) [TopologicalSpace Z] (J L : Type) where
  /-- Charts about the balls. -/
  cap : J → (EuclideanSpace ℝ (Fin 3)) → Z
  /-- The bands. -/
  band : L → (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ → Z
  isOpenEmbedding_cap : ∀ j, IsOpenEmbedding (cap j)
  disjoint_cap : ∀ i j, i ≠ j → Disjoint (cap i '' closedBall 0 1) (cap j '' closedBall 0 1)
  continuousOn_band : ∀ l, ContinuousOn (band l) stripDomain
  injOn_band : ∀ l, InjOn (band l) stripDomain
  disjoint_band : ∀ l m, l ≠ m → Disjoint (band l '' stripDomain) (band m '' stripDomain)
  band_notMem_ball : ∀ l, ∀ q ∈ stripDomain, ∀ j, band l q ∉ cap j '' ball 0 1
  band_mem_sphere_iff : ∀ l, ∀ q ∈ stripDomain,
    (∃ j, band l q ∈ cap j '' sphere 0 1) ↔ |q.2.1| = 1

namespace BandedBalls

variable {Z : Type} [TopologicalSpace Z] {J L : Type} (D : BandedBalls Z J L)

/-- The balls. -/
def balls : Set Z :=
  ⋃ j, D.cap j '' closedBall 0 1

/-- The spheres of the balls. -/
def spheres : Set Z :=
  ⋃ j, D.cap j '' sphere 0 1

/-- The core: what is outside the open balls and off the middle halves of the bands. -/
def core : Set Z :=
  (⋃ j, D.cap j '' ball 0 1)ᶜ \
    ⋃ l, D.band l '' (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)

/-- The end of a band at a side. -/
def endBand (p : L × Bool) (q : (EuclideanSpace ℝ (Fin 2)) × ℝ) : Z :=
  D.band p.1 (q.1, (faceLevel p.2 : ℝ), 2 * q.2)

/-- A point of an end band comes from the band. -/
theorem end_mem_stripDomain (b : Bool) {q : (EuclideanSpace ℝ (Fin 2)) × ℝ} (hq : q ∈ bandDomain) :
    ((q.1, (faceLevel b : ℝ), 2 * q.2) : (EuclideanSpace ℝ (Fin 2)) × ℝ × ℝ) ∈ stripDomain :=
  ⟨hq.1, (faceLevel b).2, by constructor <;> linarith [hq.2.1, hq.2.2]⟩

/-- An end band is continuous. -/
theorem continuousOn_endBand (p : L × Bool) : ContinuousOn (D.endBand p) bandDomain :=
  (D.continuousOn_band p.1).comp
    (show Continuous fun q : (EuclideanSpace ℝ (Fin 2)) × ℝ => (q.1, (faceLevel p.2 : ℝ), 2 * q.2)
        by fun_prop).continuousOn
    fun _ hq => end_mem_stripDomain p.2 hq

/-- An end band is injective. -/
theorem injOn_endBand (p : L × Bool) : InjOn (D.endBand p) bandDomain := fun a ha b hb h => by
  have h' := D.injOn_band p.1 (end_mem_stripDomain p.2 ha) (end_mem_stripDomain p.2 hb) h
  simp only [Prod.mk.injEq, mul_right_inj' (two_ne_zero (α := ℝ))] at h'
  exact Prod.ext h'.1 h'.2.2

/-- The end bands are disjoint. -/
theorem disjoint_endBand {p q : L × Bool} (hpq : p ≠ q) :
    Disjoint (D.endBand p '' bandDomain) (D.endBand q '' bandDomain) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, h⟩
  by_cases hl : p.1 = q.1
  · obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    obtain rfl : p₁ = q₁ := hl
    have h' := D.injOn_band p₁ (end_mem_stripDomain q₂ hb) (end_mem_stripDomain p₂ ha) h
    simp only [Prod.mk.injEq] at h'
    exact hpq (Prod.ext rfl (faceLevel_injective (Subtype.ext h'.2.1.symm)))
  · exact disjoint_left.1 (D.disjoint_band _ _ hl) ⟨_, end_mem_stripDomain p.2 ha, rfl⟩
      ⟨_, end_mem_stripDomain q.2 hb, h⟩

/-- An end band lies in one sphere. -/
theorem exists_endBand_sphere [T2Space Z] [Finite J] (p : L × Bool) :
    ∃ j, MapsTo (D.endBand p) bandDomain (D.cap j '' sphere 0 1) := by
  classical
  have hmem : ∀ q ∈ bandDomain, ∃ j, D.endBand p q ∈ D.cap j '' sphere 0 1 := fun q hq =>
    (D.band_mem_sphere_iff p.1 _ (end_mem_stripDomain p.2 hq)).2 (abs_faceLevel p.2)
  obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 2)))).2
      (zero_le_one (α := ℝ))
  have h0 : ((u, 0) : (EuclideanSpace ℝ (Fin 2)) × ℝ) ∈ bandDomain := ⟨hu, by norm_num⟩
  obtain ⟨j, hj⟩ := hmem _ h0
  refine ⟨j, mapsTo_iff_image_subset.2 ?_⟩
  have hpre : IsPreconnected (D.endBand p '' bandDomain) :=
    ((isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1).prod
      isPreconnected_Icc).image _ (D.continuousOn_endBand p)
  have hcl : ∀ i, IsClosed (D.cap i '' sphere 0 1) := fun i =>
    ((isCompact_sphere 0 1).image (D.isOpenEmbedding_cap i).continuous).isClosed
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hpre _
    (⋃ i : {i // i ≠ j}, D.cap i '' sphere 0 1) (hcl j)
    (isClosed_iUnion_of_finite fun i => hcl i.1) ?_ ?_).resolve_right fun h => ?_
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨i, hi⟩ := hmem q hq
    by_cases hij : i = j
    · exact .inl (hij ▸ hi)
    · exact .inr (mem_iUnion.2 ⟨⟨i, hij⟩, hi⟩)
  · refine eq_empty_of_forall_notMem ?_
    rintro x ⟨-, hx, hx'⟩
    obtain ⟨⟨i, hij⟩, hxi⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 (D.disjoint_cap i j hij) (image_mono sphere_subset_closedBall hxi)
      (image_mono sphere_subset_closedBall hx)
  · obtain ⟨⟨i, hij⟩, hi⟩ := mem_iUnion.1 (h (mem_image_of_mem _ h0))
    exact disjoint_left.1 (D.disjoint_cap i j hij) (image_mono sphere_subset_closedBall hi)
      (image_mono sphere_subset_closedBall hj)

/-- The chart makes each ball a ball pair with its sphere. -/
theorem isBallPair_cap (j : J) :
    BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (D.cap j '' closedBall 0 1)
        (D.cap j '' sphere 0 1) := by
  refine isBallPair_of_isEmbedding (φ := fun y : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      D.cap j y)
    ((D.isOpenEmbedding_cap j).isEmbedding.comp IsEmbedding.subtypeVal) ?_ ?_
  · rw [range_comp', Subtype.range_coe]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, sphere_subset_closedBall hy⟩, mem_sphere_zero_iff_norm.1 hy, rfl⟩

end BandedBalls

/-- Slabs spanned by the end bands in the balls, and the balls beside the slabs. -/
structure BandSlabs {Z : Type} [TopologicalSpace Z] {J L : Type} (D : BandedBalls Z J L)
    (κ : Type) where
  /-- The slab at an end of a band. -/
  slab : L × Bool → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) → Z
  /-- The balls beside the slabs. -/
  region : κ → Set Z
  isEmbedding_slab : ∀ p, IsEmbedding (slab p)
  slab_mem_balls : ∀ p w, slab p w ∈ D.balls
  disjoint_slab : ∀ p q, p ≠ q → Disjoint (range (slab p)) (range (slab q))
  slab_mem_spheres_iff : ∀ p w, slab p w ∈ D.spheres ↔ ‖(w.1 : (EuclideanSpace ℝ (Fin 2)))‖ = 1
  slab_rim : ∀ p (w : (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1)),
      ‖(w.1 : (EuclideanSpace ℝ (Fin 2)))‖ = 1 →
    slab p w = D.band p.1 ((w.1 : (EuclideanSpace ℝ (Fin 2))), (faceLevel p.2 : ℝ), (w.2 : ℝ))
  region_ball : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (region k)
    (D.spheres ∪ ⋃ (p) (b : Bool), (fun z => slab p (z, faceLevel b)) '' univ)
  disjoint_region : ∀ k k', k ≠ k' → Disjoint (region k) (region k')
  iUnion_region : ⋃ k, region k = D.balls \ ⋃ p, slab p '' {w | |(w.2 : ℝ)| < 1}

namespace BandedBalls

variable {Z : Type} [TopologicalSpace Z] {J L : Type} (D : BandedBalls Z J L)

/-- **The end bands span slabs which cut the balls into balls.** -/
theorem nonempty_bandSlabs [T2Space Z] [Finite J] [Finite L] :
    ∃ κ : Type, Finite κ ∧ Nonempty (BandSlabs D κ) := by
  classical
  choose jb hjb using fun p => D.exists_endBand_sphere p
  let e : ∀ j, {p // jb p = j} ≃ Fin (Nat.card {p // jb p = j}) := fun j => Finite.equivFin _
  let θ : ∀ j, Fin (Nat.card {p // jb p = j}) → (EuclideanSpace ℝ (Fin 2)) × ℝ → Z := fun j i =>
      D.endBand ((e j).symm i).1
  choose s κ hκ Q hs hsB hsd hsR hsθ hQ hQd hQU using fun j => exists_split_of_bands
    (D.isBallPair_cap j) (θ j) (fun i => D.continuousOn_endBand _) (fun i => D.injOn_endBand _)
    (fun i q hq => by
      have h := hjb ((e j).symm i).1 hq
      rw [((e j).symm i).2] at h
      exact ⟨image_mono sphere_subset_closedBall h, h⟩)
    (fun i k hik => D.disjoint_endBand fun h => hik ((e j).symm.injective (Subtype.ext h)))
  -- a ball meets the spheres in its own one
  have hsph : ∀ j x, x ∈ D.cap j '' closedBall 0 1 →
      (x ∈ D.spheres ↔ x ∈ D.cap j '' sphere 0 1) := fun j x hx => by
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, h⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (D.disjoint_cap i j hij)
      (image_mono sphere_subset_closedBall hi) hx
    exact hi
  let sl : L × Bool → (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1) → Z := fun p =>
      s (jb p) (e (jb p) ⟨p, rfl⟩)
  have hsl : ∀ j i, sl ((e j).symm i).1 = s j i := by
    intro j i
    set q := (e j).symm i
    have hi : i = e j q := ((e j).apply_symm_apply i).symm
    obtain ⟨p, rfl⟩ := q
    rw [hi]
  have hslB : ∀ p, range (sl p) ⊆ D.cap (jb p) '' closedBall 0 1 := fun p => hsB _ _
  have hface : ∀ j x, x ∈ D.cap j '' closedBall 0 1 →
      (x ∈ ⋃ (p) (b : Bool), (fun z => sl p (z, faceLevel b)) '' univ ↔
        x ∈ ⋃ q, range (slabFace (s j) q)) := by
    intro j x hx
    simp only [mem_iUnion, image_univ, mem_range, slabFace, Prod.exists]
    constructor
    · rintro ⟨l, b', b, z, rfl⟩
      obtain rfl : jb (l, b') = j := by_contra fun hij => disjoint_left.1 (D.disjoint_cap _ j hij)
        (hslB _ (mem_range_self _)) hx
      exact ⟨e _ ⟨(l, b'), rfl⟩, b, z, rfl⟩
    · rintro ⟨i, b, z, rfl⟩
      exact ⟨((e j).symm i).1.1, ((e j).symm i).1.2, b, z, by rw [Prod.mk.eta, hsl]⟩
  refine ⟨Σ j, κ j, inferInstance, ⟨{
    slab := sl
    region := fun k => Q k.1 k.2
    isEmbedding_slab := fun p => hs _ _
    slab_mem_balls := fun p w => mem_iUnion.2 ⟨_, hslB p (mem_range_self w)⟩
    disjoint_slab := fun p q hpq => ?_
    slab_mem_spheres_iff := fun p w => (hsph _ _ (hslB p (mem_range_self w))).trans (hsR _ _ w)
    slab_rim := fun p w hw => ?_
    region_ball := fun k => ?_
    disjoint_region := ?_
    iUnion_region := ?_ }⟩⟩
  · by_cases h : jb p = jb q
    · obtain ⟨j, hj⟩ : ∃ j, jb q = j := ⟨_, rfl⟩
      have hp := hsl j (e j ⟨p, h.trans hj⟩)
      have hq := hsl j (e j ⟨q, hj⟩)
      rw [Equiv.symm_apply_apply] at hp hq
      show Disjoint (range (sl p)) (range (sl q))
      rw [hp, hq]
      exact hsd j _ _ fun h' => hpq (congrArg Subtype.val ((e j).injective h'))
    · exact (D.disjoint_cap _ _ h).mono (hslB p) (hslB q)
  · refine (hsθ _ _ w hw).trans ?_
    simp only [θ, Equiv.symm_apply_apply, endBand]
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  · obtain ⟨j, k⟩ := k
    obtain ⟨a, ha⟩ := hQ j k
    have hQB : Q j k ⊆ D.cap j '' closedBall 0 1 := fun x hx =>
      sdiff_subset ((hQU j).subset (mem_iUnion.2 ⟨k, hx⟩))
    exact ⟨a, fun x => (or_congr (hsph j _ (hQB x.2)) (hface j _ (hQB x.2))).trans (ha x)⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hne
    have hQB : ∀ j k, Q j k ⊆ D.cap j '' closedBall 0 1 := fun j k x hx =>
      sdiff_subset ((hQU j).subset (mem_iUnion.2 ⟨k, hx⟩))
    by_cases hj : j = j'
    · subst hj
      exact hQd j k k' fun h => hne (by rw [h])
    · exact (D.disjoint_cap j j' hj).mono (hQB j k) (hQB j' k')
  · ext x
    simp only [Sigma.exists, mem_iUnion]
    constructor
    · rintro ⟨j, k, hk⟩
      obtain ⟨hxB, hxn⟩ := (hQU j).subset (mem_iUnion.2 ⟨k, hk⟩)
      refine ⟨mem_iUnion.2 ⟨j, hxB⟩, fun hm => hxn ?_⟩
      obtain ⟨p, w, hw, rfl⟩ := mem_iUnion.1 hm
      obtain rfl : jb p = j := by_contra fun hij => disjoint_left.1 (D.disjoint_cap _ j hij)
        (hslB p (mem_range_self w)) hxB
      exact mem_iUnion.2 ⟨_, w, hw, rfl⟩
    · rintro ⟨hxB, hxn⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxB
      have hxC : x ∈ slabComplement (s j) (D.cap j '' closedBall 0 1) := ⟨hj, fun hm => hxn (by
        obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨((e j).symm i).1, w, hw, by rw [hsl]⟩)⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((hQU j).superset hxC)
      exact ⟨j, k, hk⟩

end BandedBalls

end NormalSurfaces
