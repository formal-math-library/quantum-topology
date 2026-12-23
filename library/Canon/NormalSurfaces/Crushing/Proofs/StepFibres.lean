/-
The part of a crushing step over the bundle of straight fibres.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.OuterBands
import Canon.NormalSurfaces.Crushing.Proofs.OuterFilling
import Canon.NormalSurfaces.Crushing.Proofs.StepParts

/-!
# The fibred part of a crushing step

In the filling after surgery along the bands the part of the core over the bundle of fibres
carries the strips of the bands at their lower margin and no others, each made of whole fibres
between its two circles.  So this part of the space, given potentials of order two, is a union of
spheres.

## Main results

* `NormalSurfaces.isSphereUnion_fibrePart`.
-/

open Set Metric Topology Canon NormalSurface TetrahedralGluing
open scoped unitInterval

noncomputable section

namespace NormalSurfaces

variable {τ : Type} [Finite τ] {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
  {q : τ → Option (Fin 3)} {μ : τ → ZMod 2} {hμ : IsSigning g μ} {η ε : ℝ}

/-- The end points at the lower margin of a band. -/
private def bandEnds (x : τ × Fin 10 → ℕ) (η ε : ℝ) (l : SideCircle q hμ) (S : Set g.space) :
    Set S :=
  {r | ∃ z ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    (r : g.space) = l.band (withLinks x) η ε (z, -1, -1)}

omit [Finite τ] in
/-- A band at the lower margin is made of whole fibres from its ends. -/
private theorem band_image_eq_fibres (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice (withLinks x) q) (hε : 0 < ε) (hm : IsMargin (withLinks x) η (2 * ε))
    (hinj : g.InjectiveOnInteriors) (l : SideCircle q hμ) (S : Set I) (U : Set ℝ)
    (hU : U ⊆ Icc (-1 : ℝ) 1) (hUS : ∀ u ∈ U, projIcc 0 1 zero_le_one ((u + 1) / 2) ∈ S)
    (hSU : ∀ s ∈ S, 2 * (s : ℝ) - 1 ∈ U) :
    l.band (withLinks x) η ε '' (sphere 0 1 ×ˢ U ×ˢ {(-1 : ℝ)}) =
      (crushFibres hx hc (bandMargin_isMargin hm hε
        (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num))).fibrePoint ''
        (bandEnds x η ε l _ ×ˢ S) := by
  set hlo := bandMargin_isMargin hm hε (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  set Fam := crushFibres hx hc hlo
  have hle : bandMargin ε (-1) ≤ bandMargin ε (-1) := le_rfl
  have hband : ∀ (l : SideCircle q hμ) {z : EuclideanSpace ℝ (Fin 2)}, z ∈ sphere 0 1 →
      ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 →
      ∃ h : l.band (withLinks x) η ε (z, -1, -1) ∈ Fam.endSet,
        Fam.fibrePoint (⟨_, h⟩, projIcc 0 1 zero_le_one ((u + 1) / 2)) =
          l.band (withLinks x) η ε (z, u, -1) := fun l z hz u hu =>
    hx.fibrePoint_band hc hm l hinj hε hlo hz hu (by norm_num) hle
  ext w
  constructor
  · rintro ⟨⟨z, u, t⟩, ⟨hz, hu, rfl : t = -1⟩, rfl⟩
    obtain ⟨h, he⟩ := hband l hz (hU hu)
    exact ⟨(⟨_, h⟩, _), ⟨⟨z, hz, rfl⟩, hUS u hu⟩, he⟩
  · rintro ⟨⟨r, s⟩, ⟨⟨z, hz, hr⟩, hs⟩, rfl⟩
    obtain ⟨h, he⟩ := hband l hz (hU (hSU s hs))
    refine ⟨(z, 2 * (s : ℝ) - 1, -1), ⟨hz, hSU s hs, rfl⟩, he.symm.trans ?_⟩
    rw [show r = ⟨_, h⟩ from Subtype.ext hr,
      show projIcc (0 : ℝ) 1 zero_le_one ((2 * (s : ℝ) - 1 + 1) / 2) = s by
        rw [show (2 * (s : ℝ) - 1 + 1) / 2 = s by ring, projIcc_val]]

/-- Only the strips at the lower margin lie over the bundle of fibres. -/
private theorem strip_side_eq_false (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice (withLinks x) q) (hε : 0 < ε) (hm : IsMargin (withLinks x) η (2 * ε))
    {V : Type} [TopologicalSpace V] {κ : Type} (F : Filling V (SideCircle q hμ × Bool) κ)
    {j : g.space → V} (hji : InjOn j (outerSet g x η \ openBands hμ x q η ε))
    (hstrip : ∀ (l : SideCircle q hμ) (b : Bool), F.strip (l, b) =
      j '' (l.band (withLinks x) η ε ''
        (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(faceLevel b : ℝ)})))
    {i : SideCircle q hμ × Bool}
    (hi : F.strip i ⊆ j '' (crushFibres hx hc (bandMargin_isMargin hm hε
      (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num))).bundle) : i.2 = false := by
  set hlo := bandMargin_isMargin hm hε (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  set Fam := crushFibres hx hc hlo
  set C₀ := outerSet g x η \ openBands hμ x q η ε with hC₀
  have hbC : Fam.bundle ⊆ C₀ := by
    rw [hC₀, hx.outerSet_diff_openBands hc hm hε]
    exact subset_union_right
  obtain ⟨l, _ | _⟩ := i
  · rfl
  exfalso
  obtain ⟨z, hz⟩ : ∃ z : EuclideanSpace ℝ (Fin 2), z ∈ sphere 0 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp : (z, (0 : ℝ), (1 : ℝ)) ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ
      Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := ⟨hz, by norm_num, by norm_num⟩
  have hmem : j (l.band (withLinks x) η ε (z, 0, 1)) ∈ j '' Fam.bundle :=
    hi ((hstrip l true).superset
    ⟨_, ⟨(z, 0, 1), ⟨hz, by norm_num, by simp [faceLevel]⟩, rfl⟩, rfl⟩)
  obtain ⟨w, hw, he⟩ := hmem
  have hzC : l.band (withLinks x) η ε (z, 0, 1) ∈ C₀ := by
    rw [hC₀, hx.outerSet_diff_openBands hc hm hε]
    exact .inl ((hx.iUnion_band_one hc hm hε).subset
      (mem_iUnion.2 ⟨l, (z, 0, 1), ⟨hz, by norm_num, rfl⟩, rfl⟩)).1
  rw [hji (hbC hw) hzC he] at hw
  rw [hx.band_mem_bundle_iff hc hm l hp hε hlo (bandMargin_mem hε (by norm_num)).2,
    bandMargin_le_iff hε] at hw
  norm_num at hw

/-- **The part over the bundle of fibres is a union of spheres** if the space has potentials of
order two. -/
theorem isSphereUnion_fibrePart (hx : IsFlatCoordinates g x)
    (hc : IsSquareChoice (withLinks x) q) (hε : 0 < ε)
    (hm : IsMargin (withLinks x) η (2 * ε)) (hinj : g.InjectiveOnInteriors)
    {V : Type} [TopologicalSpace V] [T2Space V] {κ : Type} [Finite κ]
    (F : Filling V (SideCircle q hμ × Bool) κ)
    (hreg : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (F.region k) (F.rim k))
    {j : g.space → V} (hj : ContinuousOn j (outerSet g x η \ openBands hμ x q η ε))
    (hji : InjOn j (outerSet g x η \ openBands hμ x q η ε))
    (hhor : F.horizontal =
      j '' ((outerSet g x η \ openBands hμ x q η ε) ∩ outerBoundary g x η))
    (hstrip : ∀ (l : SideCircle q hμ) (b : Bool), F.strip (l, b) =
      j '' (l.band (withLinks x) η ε ''
        (sphere 0 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ {(faceLevel b : ℝ)})))
    (hcircle : ∀ (l : SideCircle q hμ) (b e : Bool), F.circle (l, b) e =
      j '' (l.band (withLinks x) η ε ''
        (sphere 0 1 ×ˢ {(faceLevel e : ℝ)} ×ˢ {(faceLevel b : ℝ)})))
    {ν : Type*} [Finite ν] {K : ν → Set V} (hK : F.CoreSplit K) {m : ν}
    (hKm : K m = j '' (crushFibres hx hc (bandMargin_isMargin hm hε
      (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num))).bundle)
    (hpot : HasPotentials (Multiplicative (ZMod 2)) V) : IsSphereUnion (hK.partSet m) := by
  classical
  rcases isEmpty_or_nonempty (hK.partSet m) with h0 | h0
  · exact fun z => (h0.false z).elim
  set hlo := bandMargin_isMargin hm hε (show (-1 : ℝ) ∈ Icc (-2) 2 by norm_num)
  set Fam := crushFibres hx hc hlo
  set C₀ := outerSet g x η \ openBands hμ x q η ε with hC₀
  have hbC : Fam.bundle ⊆ C₀ := by
    rw [hC₀, hx.outerSet_diff_openBands hc hm hε]
    exact subset_union_right
  let j' : g.space → hK.partSet m := fun z =>
    if h : j z ∈ hK.partSet m then ⟨j z, h⟩ else h0.some
  have hj' : ∀ z ∈ Fam.bundle, (j' z : V) = j z := fun z hz => by
    have h : j z ∈ hK.partSet m := hK.subset_partSet m (hKm ▸ mem_image_of_mem j hz)
    simp only [j', dif_pos h]
  have himage : ∀ {A : Set g.space}, A ⊆ Fam.bundle →
      ((↑) ⁻¹' (j '' A) : Set (hK.partSet m)) = j' '' A := by
    intro A hA
    ext v
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, Subtype.ext ((hj' z (hA hz)).trans he)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hj' z (hA hz)).symm⟩
  -- the bands at the lower margin and their times
  let C : SideCircle q hμ → Set Fam.endSet := fun l => bandEnds x η ε l _
  have hfib := band_image_eq_fibres (hμ := hμ) hx hc hε hm hinj
  have hfp : ∀ p, Fam.fibrePoint p ∈ Fam.bundle := fun p =>
    (Fam.range_fibrePoint hinj).subset (mem_range_self p)
  have hside : ∀ i : {i // F.strip i ⊆ K m}, i.1.2 = false := fun i =>
    strip_side_eq_false hx hc hε hm F hji hstrip (i.2.trans hKm.subset)
  have hlev : (faceLevel false : ℝ) = -1 := by simp [faceLevel]
  refine (hK.piece m).isSphereUnion_of_fibreFamily
    (fun k => hK.isBallPair_piece_region m k (hreg k.1)) Fam hinj (j := j')
    ?_ ?_ ?_ ?_ (C := fun i => C i.1.1) (fun i => ?_) (fun i => ?_)
    (hK.hasPotentials_partSet m hpot)
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (hj.mono hbC).congr hj'
  · intro z hz w hw e
    refine hji (hbC hz) (hbC hw) ?_
    rw [← hj' z hz, ← hj' w hw, e]
  · show Subtype.val ⁻¹' K m = _
    rw [hKm, himage Subset.rfl]
  · rw [hK.horizontal_piece m, hKm, hhor, ← hji.image_inter hbC inter_subset_left,
      ← inter_assoc, inter_eq_left.2 hbC, ← hx.endSet_crushFibres hc hlo]
    exact himage ((hx.endSet_crushFibres hc hlo).subset.trans inter_subset_left)
  · show Subtype.val ⁻¹' F.strip i.1 = _
    have hi := hside i
    obtain ⟨⟨l, b⟩, hi'⟩ := i
    dsimp only at hi ⊢
    subst hi
    rw [hstrip, hlev, hfib l univ _ Subset.rfl (fun _ _ => trivial)
      (fun s _ => ⟨by linarith [s.2.1], by linarith [s.2.2]⟩), image_comp]
    exact himage (image_subset_iff.2 fun p _ => hfp p)
  · have hi := hside i
    obtain ⟨⟨l, b⟩, hi'⟩ := i
    dsimp only at hi ⊢
    subst hi
    have key : ∀ (e : Bool) (s₀ : I), 2 * (s₀ : ℝ) - 1 = faceLevel e →
        (hK.piece m).circle ⟨(l, false), hi'⟩ e =
          (j' ∘ Fam.fibrePoint) '' (C l ×ˢ {s₀}) := by
      intro e s₀ hs
      show Subtype.val ⁻¹' F.circle (l, false) e = _
      rw [hcircle, hlev, hfib l {s₀} _ ?_ ?_ ?_, image_comp]
      · exact himage (image_subset_iff.2 fun p _ => hfp p)
      · rw [singleton_subset_iff]
        exact (faceLevel e).2
      · intro u hu
        rw [show u = 2 * (s₀ : ℝ) - 1 from (mem_singleton_iff.1 hu).trans hs.symm,
          show (2 * (s₀ : ℝ) - 1 + 1) / 2 = s₀ by ring, projIcc_val]
        exact mem_singleton _
      · intro s hs'
        rw [mem_singleton_iff.1 hs']
        exact hs
    exact ⟨key false 0 (by simp [faceLevel]), key true 1 (by norm_num [faceLevel])⟩

end NormalSurfaces
