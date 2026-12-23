import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Setting
import Canon.Published3.Manifold3.BoundaryParallelArc
import Canon.Published3.Manifold3.MeridionalSphere

/-!
# The spheres in a pair of fillings

The proof of the cyclic surgery theorem works with a smoothly collared sphere that meets a tube
`S¹ × ℂ` about a knot in the meridian discs over two or more points.  These are the official spheres
that meet the knot in meridian discs.  A trivial arc on such a sphere cuts off a disc from the tube
of radius one half, and it is an official boundary-parallel arc, with the tube in the place of the
boundary surface.

## Main results

* `Published3.Links.SpherePairLevels.exists_sphereLevel_iff`
* `Published3.Links.SpherePairLevels.exists_isTrivialArc_iff`
-/

open Set Metric Topology
open Canon.SpherePair
open scoped Manifold ContDiff

namespace Published3.Links.SpherePairLevels

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The levels are spheres that meet the knot in meridian discs**: a smooth collar and a set `Z`
of points of the knot form a level exactly when the middle sphere of the collar meets the tube in
meridian discs, at least two, and `Z` consists of the points of the knot on the sphere. -/
theorem exists_sphereLevel_iff {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {f : Circle × ℂ → M}
    (hf : ∀ t w, T 0 (t, w) = f (Circle.exp t, w))
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M) (Z : Finset Circle) :
    (∃ L : SphereLevel f, L.collar = c ∧ L.points = Z) ↔
      1 < Z.card ∧ IsOpenEmbedding c ∧ IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c ∧
        IsMeridionalSphere T Z.card (c '' {x | x.2 = 0}) ∧
          ∀ z, f (z, 0) ∈ c '' {x | x.2 = 0} ↔ z ∈ Z := by
  have hmid : c '' {x | x.2 = 0} = range fun y => c (y, 0) := by
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, rfl, rfl⟩
      exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(y, 0), rfl, rfl⟩
  have htube : T.closedTube = f '' (univ ×ˢ closedBall 0 1) := by
    rw [Knot.Tube.closedTube, iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]]
    ext x
    constructor
    · rintro ⟨⟨t, w⟩, hw, rfl⟩
      exact ⟨_, ⟨trivial, hw.2⟩, (hf t w).symm⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨(t, w), ⟨trivial, hw.2⟩, hf t w⟩
  rw [hmid]
  constructor
  · rintro ⟨L, rfl, rfl⟩
    refine ⟨L.one_lt_card_points, L.collar_isOpenEmbedding, L.collar_isLocalDiffeomorph,
      ⟨⟨_, L.collar_isOpenEmbedding, hmid.symm⟩, L.points, rfl, ?_⟩,
      fun z => L.tube_mem_middle_iff z 0 (by simp)⟩
    rw [htube]
    ext x
    constructor
    · rintro ⟨hx, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      have hw' := mem_closedBall_zero_iff.1 hw
      exact ⟨(t, w), ⟨(L.tube_mem_middle_iff _ _ hw').1 hx, hw'⟩, hf t w⟩
    · rintro ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
      rw [hf]
      exact ⟨(L.tube_mem_middle_iff _ _ hw).2 ht, _, ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  · rintro ⟨hn, hc, hd, ⟨-, Z', -, hZ⟩, hcore⟩
    have key (z : Circle) (w : ℂ) (hw : ‖w‖ ≤ 1) :
        f (z, w) ∈ range (fun y => c (y, 0)) ↔ z ∈ Z' := by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [← hf]
      have ht : T 0 (t, w) ∈ T.closedTube :=
        mem_iUnion.2 ⟨0, _, ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
      refine ⟨fun h => ?_, fun h => (hZ.superset ⟨(t, w), ⟨h, hw⟩, rfl⟩).1⟩
      obtain ⟨⟨s, v⟩, ⟨hs, -⟩, e⟩ := hZ.subset ⟨h, ht⟩
      obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq e
      rwa [← show Circle.exp s = Circle.exp t from Circle.exp_eq_exp.2 ⟨k, by linarith⟩]
    obtain rfl : Z' = Z := Finset.ext fun z => (key z 0 (by simp)).symm.trans (hcore z)
    exact ⟨⟨c, hc, hd, Z', hn, key⟩, rfl, rfl⟩

/-- **Trivial arcs are boundary-parallel**: an arc `a`, with its interior in `A`, cuts off a disc of
the sphere from the tube of radius one half exactly when it lies in `A` off the tube and is parallel
to an arc of the tube that misses the rest of `A`. -/
theorem exists_isTrivialArc_iff {f : Circle × ℂ → M} (L : SphereLevel f) (A a : Set M) :
    (∃ D, L.IsTrivialArc A D ∧ (fun w => L.collar (D w, 0)) '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im} = a) ↔
      a \ f '' (univ ×ˢ closedBall 0 (1 / 2)) ⊆ A ∧
        IsBoundaryParallelArc {x | L.side x = 0} (f '' (univ ×ˢ closedBall 0 (1 / 2))) (A \ a)
          a := by
  have hc (x : closedBall (0 : ℂ) 1) : (starRingEnd ℂ) x ∈ closedBall (0 : ℂ) 1 := by
    simpa using mem_closedBall_zero_iff.1 x.2
  have hemb : IsEmbedding fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => L.collar (y, 0) :=
    L.collar_isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  constructor
  · rintro ⟨D, hD, rfl⟩
    have hcont : Continuous fun x : closedBall (0 : ℂ) 1 => D ((starRingEnd ℂ) x) :=
      hD.continuousOn.comp_continuous (Complex.continuous_conj.comp continuous_subtype_val) hc
    have hinj : Function.Injective fun x : closedBall (0 : ℂ) 1 => D ((starRingEnd ℂ) x) :=
      fun x y hxy => Subtype.ext ((starRingEnd ℂ).injective (hD.injOn (hc x) (hc y) hxy))
    have hmem (x : closedBall (0 : ℂ) 1) : L.collar (D ((starRingEnd ℂ) x), 0) ∈
        f '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im := by
      rw [hD.mem_tube_iff _ (hc x)]
      simp
    refine ⟨?_, fun x => L.collar (D ((starRingEnd ℂ) x), 0),
      hemb.comp (hcont.isClosedEmbedding hinj).isEmbedding, ?_, hmem, ?_, ?_⟩
    · rintro _ ⟨⟨w, ⟨hw, -⟩, rfl⟩, h⟩
      refine hD.upper _ hw ?_
      rw [hD.mem_tube_iff _ (mem_closedBall_zero_iff.2 hw.le), not_and, not_le] at h
      exact h hw
    · rintro _ ⟨x, rfl⟩
      exact (L.side_eq_zero_iff _).2 ⟨_, rfl⟩
    · rw [disjoint_left]
      rintro _ ⟨⟨x, rfl⟩, hx⟩ ⟨hA, ha⟩
      obtain ⟨h1, h0⟩ := (hmem x).1 hx
      refine hD.lower _ (by simpa using h1) ?_ hA
      rw [Complex.conj_im, neg_lt_zero]
      exact h0.lt_of_ne fun h => ha ⟨_, ⟨by simpa using h1, by simp [← h]⟩, rfl⟩
    · ext y
      constructor
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨_, ⟨by simpa using hx, by simpa using hx'⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        exact ⟨⟨(starRingEnd ℂ) w, by simpa using hw.le⟩, ⟨by simpa using hw, by simpa using hw'⟩,
          by simp⟩
  · rintro ⟨ha, D, hD, hL, hS, hdis, rfl⟩
    choose g hg using fun x => (L.side_eq_zero_iff _).1 (hL (mem_range_self x))
    have hgc : Continuous g := hemb.continuous_iff.2 (hD.continuous.congr fun x => (hg x).symm)
    let r : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun x => ⟨_, hc x⟩
    have hr : Continuous r := (Complex.continuous_conj.comp continuous_subtype_val).subtype_mk _
    classical
    let F : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun w =>
      if h : w ∈ closedBall 0 1 then g (r ⟨w, h⟩) else g 0
    have hF (w) (h : w ∈ closedBall (0 : ℂ) 1) : F w = g (r ⟨w, h⟩) := dif_pos h
    have hLF (w) (h : w ∈ closedBall (0 : ℂ) 1) : L.collar (F w, 0) = D (r ⟨w, h⟩) := by
      rw [hF w h]
      exact hg _
    refine ⟨F, ⟨?_, fun v hv w hw e => ?_, fun w hw => ?_, fun w hw hw' => ?_,
      fun w hw hw' hA => ?_⟩, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hgc.comp hr).congr fun x => (hF x x.2).symm
    · have h := hLF v hv
      rw [e, hLF w hw] at h
      exact (starRingEnd ℂ).injective (congrArg Subtype.val (hD.injective h.symm))
    · rw [hLF w hw, hS]
      simp [r]
    · have h := mem_closedBall_zero_iff.2 hw.le
      rw [hLF w h]
      refine ha ⟨⟨_, ⟨by simpa [r] using hw, by simpa [r] using hw'.le⟩, rfl⟩, fun h' => ?_⟩
      have := ((hS _).1 h').2
      simp only [r, Complex.conj_im] at this
      linarith
    · have h := mem_closedBall_zero_iff.2 hw.le
      rw [hLF w h] at hA
      refine disjoint_left.1 hdis ⟨mem_range_self _, (hS _).2 ⟨by simpa [r] using hw,
        by simpa [r] using hw'.le⟩⟩ ⟨hA, ?_⟩
      rintro ⟨x, ⟨-, hx⟩, e⟩
      rw [hD.injective e] at hx
      simp only [r, Complex.conj_im] at hx
      linarith
    · ext y
      constructor
      · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
        exact ⟨r ⟨w, mem_closedBall_zero_iff.2 hw.le⟩,
          ⟨by simpa [r] using hw, by simpa [r] using hw'⟩,
          (hLF w (mem_closedBall_zero_iff.2 hw.le)).symm⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        exact ⟨r x, ⟨by simpa [r] using hx, by simpa [r] using hx'⟩,
          (hLF (r x) (r x).2).trans (congrArg D (Subtype.ext (by simp [r])))⟩

end Published3.Links.SpherePairLevels
