import Canon.Lemmas.Links3.Geometry.Refinement
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Walls

/-!
# Wall crossings and flips

Heights on a finite set of points change their regular triangulation at walls, where the two sides
of a wall are the two triangulations of an exchange along an affine dependence. The official notions
speak of almost-triangulations, their two refinements, and the flips between them. The two agree as
soon as the heights on the wall give a subdivision that is no triangulation, that is, as soon as the
two sides of the wall are different.

## Main results

* `Published3.Links.WallFlip.coe_simplices`: the simplices of a regular subdivision.
* `Published3.Links.WallFlip.isAlmostTriangulation_iff`: the heights on a wall.
* `Published3.Links.WallFlip.coe_wallSide`: the side of a wall.
* `Published3.Links.WallFlip.isWallFlip_iff`: the exchange across a wall.
* `Published3.Links.WallFlip.isRegularStep_iff`: the step between regular triangulations.
-/

open SpineCalculus

namespace Published3.Links.WallFlip

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Finset E} {h γ : E → ℝ}

/-- **The simplices of a regular subdivision** are the official ones. -/
theorem coe_simplices (A : Finset E) (h : E → ℝ) :
    ((↑) '' (Regular.simplices A h : Set (Finset E)) : Set (Set E)) =
      RegularFlip.simplices (A : Set E) h := by
  ext F
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain ⟨h1, h2⟩ := Regular.mem_simplices.1 hG
    exact ⟨Regular.isLowerFacet_iff.2 ⟨G, rfl, h1⟩, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨G, rfl, hG⟩ := Regular.isLowerFacet_iff.1 h1
    exact ⟨G, Regular.mem_simplices.2 ⟨hG, h2⟩, rfl⟩

/-- An affine dependence of a finite subset is one of the whole set that vanishes outside the
subset. -/
theorem isDependence_iff {G : Finset E} (hG : G ⊆ A) :
    RegularFlip.IsDependence A (G : Set E) γ ↔ Regular.IsDependence G γ :=
  ⟨fun H => Regular.IsDependence.restrict (t := A) ⟨fun p hp => H.1 p fun h => hp (hG h), H.2⟩ hG
    fun p _ hp => H.1 p hp, fun H => ⟨H.1, (H.mono hG).2⟩⟩

/-- Heights on a wall that do not give a triangulation are those whose cells are simplices or have
one affine dependence, the same for all. -/
theorem isWall_iff : RegularFlip.IsWall A {F | Geometry.IsLowerFacet (A : Set E) h F} γ ↔
    Regular.IsWall A h γ ∧ ¬ Regular.IsSimplicial A h := by
  classical
  constructor
  · intro W
    obtain ⟨C, hC, hi⟩ := W.exists_cell
    obtain ⟨G, rfl, hG⟩ := Regular.isLowerFacet_iff.1 hC
    have hγ := (isDependence_iff hG.subset).1 (W.isDependence hC hi)
    refine ⟨⟨W.ne_zero, hγ.mono hG.subset, ?_, fun F hF hFi => ?_⟩, fun H => hi (H G hG)⟩
    · obtain ⟨f, -, rfl, -⟩ := hG
      exact Regular.pairing_eq_zero Regular.contact_subset hγ fun p hp =>
        (Regular.mem_contact.1 hp).2
    · have hF' : Geometry.IsLowerFacet (A : Set E) h F := Regular.isLowerFacet_iff.2 ⟨F, rfl, hF⟩
      have hd := W.isDependence hF' hFi
      refine ⟨(isDependence_iff hF.subset).1 hd, fun z hz => ⟨(F.erase_subset z).trans hF.subset,
        Regular.affineIndependent_iff_dependence.2 fun w hw => ?_, ?_⟩⟩
      · obtain ⟨t, rfl⟩ := W.eq_smul hF' hFi
          ((isDependence_iff hF.subset).2 (hw.mono (F.erase_subset z)))
        have h0 : t * γ z = 0 := hw.1 z (F.notMem_erase z)
        rw [(mul_eq_zero.1 h0).resolve_right hz, zero_smul]
      · rw [Finset.coe_erase, RegularFlip.affineSpan_sdiff_singleton hd hz
          (Finset.coe_subset.2 hF.subset), hF.span]
  · rintro ⟨W, hs⟩
    refine ⟨RegularFlip.isSubdivision_isLowerFacet A.finite_toSet h, fun C hC => ?_, ?_⟩
    · obtain ⟨G, rfl, hG⟩ := Regular.isLowerFacet_iff.1 hC
      refine or_iff_not_imp_left.2 fun hi => ?_
      obtain ⟨hd, hb⟩ := W.cell G hG hi
      refine ⟨(isDependence_iff hG.subset).2 hd, fun w hw => ?_⟩
      obtain ⟨z, hz⟩ := Function.ne_iff.1 W.ne_zero
      have h0 := Regular.affineIndependent_iff_dependence.1 (hb z hz).indep _
        ((((isDependence_iff hG.subset).1 hw).smul_sub_smul hd 1 (w z / γ z)).restrict
          (G.erase_subset z) fun p hp hpz => by
            obtain rfl : p = z := not_not.1 fun h => hpz (Finset.mem_erase.2 ⟨h, hp⟩)
            simp [div_mul_cancel₀ _ hz])
      exact ⟨w z / γ z, by rwa [one_smul, sub_eq_zero] at h0⟩
    · rw [Regular.IsSimplicial] at hs
      push Not at hs
      obtain ⟨G, hG, hi⟩ := hs
      exact ⟨G, Regular.isLowerFacet_iff.2 ⟨G, rfl, hG⟩, hi⟩

/-- A subdivision whose cells are simplices or have one affine dependence, the same for all, is an
almost-triangulation. -/
theorem isAlmostTriangulation {S : Set (Set E)} (W : RegularFlip.IsWall A S γ) :
    RegularFlip.IsAlmostTriangulation (A : Set E) S := by
  have hf (C) (hC : C ∈ S) : C.Finite := A.finite_toSet.subset (W.subset C hC)
  obtain ⟨C₀, hC₀, hi₀⟩ := W.exists_cell
  have hZ (C) (hC : C ∈ S) (hi : ¬ AffineIndependent ℝ ((↑) : C → E)) : {x | γ x ≠ 0} ⊆ C :=
    fun x hx => not_not.1 fun h => hx ((W.isDependence hC hi).1 x h)
  refine ⟨W.isSubdivision, fun H => hi₀ (H.2 C₀ hC₀), fun C hC => ?_, {x | γ x ≠ 0}, ⟨?_, ?_⟩,
    fun C hC h1 => hZ C hC fun hi => ?_⟩
  · by_cases hi : AffineIndependent ℝ ((↑) : C → E)
    · exact ((RegularFlip.corank_eq_zero_iff (hf C hC)).2 hi).trans_le zero_le_one
    · obtain ⟨x, hx⟩ := Function.ne_iff.1 W.ne_zero
      have hd := W.isDependence hC hi
      have h0 : RegularFlip.corank (C \ {x}) = 0 := by
        rw [RegularFlip.corank_eq_zero_iff ((hf C hC).subset Set.sdiff_subset),
          RegularFlip.affineIndependent_iff_dependence (Set.sdiff_subset.trans (W.subset C hC))]
        intro w hw
        obtain ⟨t, rfl⟩ := W.eq_smul hC hi (hw.mono Set.sdiff_subset)
        have h0 : t * γ x = 0 := hw.1 x fun h => h.2 rfl
        rw [(mul_eq_zero.1 h0).resolve_right hx, zero_smul]
      have h1 : vectorSpan ℝ (C \ {x}) = vectorSpan ℝ C := by
        rw [← direction_affineSpan,
          RegularFlip.affineSpan_sdiff_singleton hd hx (W.subset C hC), direction_affineSpan]
      have h2 := Set.ncard_sdiff_singleton_add_one (hZ C hC hi hx) (hf C hC)
      rw [RegularFlip.corank, h1] at h0
      rw [RegularFlip.corank]
      omega
  · exact fun H => W.ne_zero ((RegularFlip.affineIndependent_iff_dependence
      ((hZ C₀ hC₀ hi₀).trans (W.subset C₀ hC₀))).1 H γ
        ⟨fun x hx => not_not.1 hx, (W.isDependence hC₀ hi₀).2⟩)
  · intro D hD hDZ
    rw [RegularFlip.affineIndependent_iff_dependence
      ((hDZ.trans (hZ C₀ hC₀ hi₀)).trans (W.subset C₀ hC₀))] at hD
    push Not at hD
    obtain ⟨w, hw, hw0⟩ := hD
    obtain ⟨t, rfl⟩ := W.eq_smul hC₀ hi₀ (hw.mono (hDZ.trans (hZ C₀ hC₀ hi₀)))
    exact fun x hx => not_not.1 fun h => (mul_ne_zero (fun ht => hw0 (by rw [ht, zero_smul])) hx)
      (hw.1 x h)
  · rw [(RegularFlip.corank_eq_zero_iff (hf C hC)).2 hi] at h1
    exact zero_ne_one h1

/-- **Heights on a wall** that do not give a triangulation are those that give an
almost-triangulation. -/
theorem isAlmostTriangulation_iff (A : Finset E) (h : E → ℝ) :
    RegularFlip.IsAlmostTriangulation (A : Set E) {F | Geometry.IsLowerFacet (A : Set E) h F} ↔
      (∃ γ, Regular.IsWall A h γ) ∧ ¬ Regular.IsSimplicial A h := by
  constructor
  · intro H
    obtain ⟨C, hC, l, hl, hl0⟩ := H.exists_isDependence
    obtain ⟨h1, h2⟩ := isWall_iff.1 (H.isWall hC hl hl0)
    exact ⟨⟨l, h1⟩, h2⟩
  · rintro ⟨⟨γ, h1⟩, h2⟩
    exact isAlmostTriangulation (isWall_iff.2 ⟨h1, h2⟩)

/-- **The side of a wall** is the refinement of the regular subdivision along the points with
positive coefficient. -/
theorem coe_wallSide (A : Finset E) (h γ : E → ℝ) :
    ((↑) '' (Regular.wallSide A h γ : Set (Finset E)) : Set (Set E)) =
      RegularFlip.refineAlong {F | Geometry.IsLowerFacet (A : Set E) h F} {x | 0 < γ x} := by
  classical
  ext F
  constructor
  · rintro ⟨G, hG, rfl⟩
    obtain hG | ⟨C, z, hC, hi, hz, rfl⟩ := Regular.mem_wallSide.1 hG
    · exact Or.inl ((coe_simplices A h).subset ⟨G, hG, rfl⟩)
    · exact Or.inr ⟨C, Regular.isLowerFacet_iff.2 ⟨C, rfl, hC⟩, hi, z, hz, by simp⟩
  · rintro (hF | ⟨C, hC, hi, z, hz, rfl⟩)
    · obtain ⟨G, hG, rfl⟩ := (coe_simplices A h).superset hF
      exact ⟨G, Regular.mem_wallSide.2 (Or.inl hG), rfl⟩
    · obtain ⟨G, rfl, hG⟩ := Regular.isLowerFacet_iff.1 hC
      exact ⟨G.erase z, Regular.mem_wallSide.2 (Or.inr ⟨G, z, hG, hi, hz, by congr⟩), by simp⟩

/-- **The two sides of a wall**, if they are different, are the triangulations connected by a flip
supported on the regular subdivision of the heights on the wall. -/
theorem isWallFlip_iff {R R' : Finset (Finset E)} (hR : R ≠ R') : Regular.IsWallFlip A R R' ↔
    ∃ h, RegularFlip.IsFlipOn (A : Set E) {F | Geometry.IsLowerFacet (A : Set E) h F}
      ((↑) '' (R : Set (Finset E))) ((↑) '' (R' : Set (Finset E))) := by
  have hinj : Function.Injective fun T : Finset (Finset E) =>
      ((↑) '' (T : Set (Finset E)) : Set (Set E)) :=
    (Set.image_injective.2 Finset.coe_injective).comp Finset.coe_injective
  have hneg (γ : E → ℝ) : {x | 0 < (-γ) x} = {x | γ x < 0} := Set.ext fun x => neg_pos (a := γ x)
  constructor
  · rintro ⟨h, γ, W, rfl, rfl⟩
    have hs : ¬ Regular.IsSimplicial A h := fun hs => hR <| by
      have key (δ : E → ℝ) : Regular.wallSide A h δ = Regular.simplices A h := by
        ext G
        rw [Regular.mem_wallSide, or_iff_left]
        rintro ⟨C, -, hC, hi, -⟩
        exact hi (hs C hC)
      rw [key, key]
    have W' := isWall_iff.2 ⟨W, hs⟩
    obtain ⟨C, hC, hi⟩ := W'.exists_cell
    have H := (isAlmostTriangulation W').isFlipOn hC (W'.isDependence hC hi) W.ne_zero
    exact ⟨h, by rwa [coe_wallSide, coe_wallSide, hneg]⟩
  · rintro ⟨h, H⟩
    obtain ⟨C, hC, l, hl, hl0⟩ := H.1.exists_isDependence
    have W := H.1.isWall hC hl hl0
    have H' := H.1.isFlipOn hC hl hl0
    have h1 := (H'.2.2 _).1 ((H.2.2 _).2 (Or.inl rfl))
    have h2 := (H'.2.2 _).1 ((H.2.2 _).2 (Or.inr rfl))
    rw [← hneg, ← coe_wallSide, ← coe_wallSide] at h1 h2
    obtain h1 | h1 := h1 <;> obtain h2 | h2 := h2
    · exact absurd (h1.trans h2.symm) H.2.1
    · exact ⟨h, l, (isWall_iff.1 W).1, hinj h1, hinj h2⟩
    · exact ⟨h, -l, (isWall_iff.1 W.neg).1, hinj h1, by rw [neg_neg]; exact hinj h2⟩
    · exact absurd (h1.trans h2.symm) H.2.1

/-- **The step between two different regular triangulations** across a wall is the flip supported on
a regular subdivision. -/
theorem isRegularStep_iff {R R' : Finset (Finset E)} (hR : R ≠ R') :
    Regular.IsRegularStep A R R' ↔ RegularFlip.IsRegularFlip (A : Set E)
      ((↑) '' (R : Set (Finset E))) ((↑) '' (R' : Set (Finset E))) := by
  refine ⟨fun H => ⟨A.finite_toSet, (isWallFlip_iff hR).1 H.1⟩, fun H => ?_⟩
  have key {T : Finset (Finset E)}
      (hT : Geometry.IsRegularTriangulation (A : Set E) ((↑) '' (T : Set (Finset E)))) :
      ∃ h, Regular.IsSimplicial A h ∧ T = Regular.simplices A h := by
    obtain ⟨h, hs, he⟩ := Regular.exists_isSimplicial_of_isRegularTriangulation hT
    refine ⟨h, hs, Finset.ext fun G => ?_⟩
    rw [hs.mem_simplices]
    exact Set.ext_iff.1 (Set.image_injective.2 Finset.coe_injective he) G
  exact ⟨(isWallFlip_iff hR).2 H.2, key H.isRegularTriangulation.1, key H.isRegularTriangulation.2⟩

end Published3.Links.WallFlip
