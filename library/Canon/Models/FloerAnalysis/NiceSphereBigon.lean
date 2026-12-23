/-
A class of index one without basepoint in a nice diagram, with an empty embedded bigon as domain.
-/
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Models.FloerAnalysis.NiceSphere

/-!
# A bigon of the nice sphere diagram

Each of the four regions of the two great circles is the image of a holomorphic bigon.  In the
first symmetric product its class has Maslov index one, and its domain, the indicator of the
region, is an empty embedded bigon.  The bigon of the region of `-i / 2` avoids both basepoints of
the sphere diagram, so the hypotheses of the count in nice diagrams are met there.

## Main results

* `FloerAnalysis.NiceSphere.isEmptyPolygon_region`: every region is an empty embedded bigon.
* `FloerAnalysis.NiceSphere.exists_wFree_bigon`: a `w`-free class of index one of the sphere
  diagram whose domain is an empty embedded bigon.
-/

open Set Topology Metric Complex OnePoint
open Manifold3 HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.NiceSphere

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  powerCharted power_isManifold

open GreatCircles

/-- The bigon of the region `i`, in the first symmetric product. -/
def bigonAt (i : Fin 4) : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (OnePoint ℂ) 1) :=
  ⟨fun z => SymmetricProductSpace.mk (bigon i z),
    SymmetricProductSpace.isQuotientMap_mk.continuous.comp (bigon i).continuous⟩

/-- The bigon of the region `i` is a Whitney disc from its first corner to its second one. -/
theorem isWhitneyDisk_bigonAt (i : Fin 4) :
    IsWhitneyDisk (torus realCircle) (torus unitCircle) (SymmetricProductSpace.mk (pt (corner i)))
      (SymmetricProductSpace.mk (pt (-corner i))) (bigonAt i) := by
  obtain ⟨h1, h2, h3, h4⟩ := isWhitneyDisk_bigon i
  refine ⟨fun z hz => congrArg SymmetricProductSpace.mk (h1 z hz),
    fun z hz => congrArg SymmetricProductSpace.mk (h2 z hz), fun z hn hre => ?_,
    fun z hn hre => ?_⟩
  · obtain ⟨q, hq, he⟩ := h3 z hn hre
    exact ⟨q, hq, congrArg SymmetricProductSpace.mk he⟩
  · obtain ⟨q, hq, he⟩ := h4 z hn hre
    exact ⟨q, hq, congrArg SymmetricProductSpace.mk he⟩

/-- The class of the bigon of the region `i`. -/
def bigonClass (i : Fin 4) : WhitneyClass (torus realCircle) (torus unitCircle)
    (SymmetricProductSpace.mk (pt (corner i))) (SymmetricProductSpace.mk (pt (-corner i))) :=
  Quot.mk _ ⟨bigonAt i, isWhitneyDisk_bigonAt i⟩

/-- The class of a bigon has the indicator of its region as domain. -/
theorem isDomain_bigonClass (i : Fin 4) :
    IsDomain realCircle unitCircle (bigonClass i) ((sphereRegion i).indicator 1) := by
  intro x hx n
  rw [DomainSanity.offCurves_greatCircles] at hx
  have hm : HasMultiplicity SymmetricProductSpace.mk x (bigonAt i)
      ((sphereRegion i).indicator 1 x) := by
    have h0 : HasMultiplicity qS x (bigon i) ((sphereRegion i).indicator 1 x) := by
      induction x using OnePoint.rec with
      | infty => exact absurd hx infty_notMem_offCircles
      | coe v =>
        obtain ⟨hr, hn⟩ := coe_mem_offCircles.1 hx
        have h := hasMultiplicity_bigon i hr hn
        by_cases hs : SameRegion (regionPoint i) v
        · rw [indicator_of_mem (show (v : OnePoint ℂ) ∈ sphereRegion i from
            ⟨v, ⟨hr, hn, hs⟩, rfl⟩)]
          exact h.1 hs
        · rw [indicator_of_notMem (show (v : OnePoint ℂ) ∉ sphereRegion i from
            fun ⟨w, hw, hwv⟩ => hs (OnePoint.coe_injective hwv ▸ hw.2.2))]
          exact h.2 hs
    obtain ⟨Z, ε, h1, h2, h3⟩ := h0
    have hinj := FirstPower.mk_injective (S := OnePoint ℂ)
    have hext : ∀ z, diskExtension (bigonAt i) z =
        SymmetricProductSpace.mk (diskExtension (bigon i) z) := fun z => by
      unfold diskExtension
      split_ifs <;> rfl
    refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ?_, h3⟩
    · simp only [hext, hinj.eq_iff]
      exact h1 z hz
    · obtain ⟨hn, hu, r, L, hr⟩ := h2 z₀ hz₀
      refine ⟨hn, fun p hp => hu p (hinj (hp.trans (hext z₀))), r, L, ?_⟩
      simpa only [hext, hinj.eq_iff] using hr
  have h : IsClassMultiplicity realCircle unitCircle x (bigonClass i)
      ((sphereRegion i).indicator 1 x) := ⟨bigonAt i, isWhitneyDisk_bigonAt i, rfl, hm⟩
  exact ⟨fun hn => ClassMultiplicity.hasClassMultiplicity_unique
    SymmetricProductSpace.isQuotientMap_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun k => (notMem_of_mem_offCircles hx k).1) (fun k => (notMem_of_mem_offCircles hx k).2) hn h,
    fun hn => hn ▸ h⟩

/-- The class of a bigon has Maslov index one. -/
theorem isMaslovIndex_bigonClass (i : Fin 4) :
    IsMaslovIndex realCircle unitCircle (bigonClass i) 1 := by
  refine ⟨bigonAt i, isWhitneyDisk_bigonAt i, rfl, ?_⟩
  let Φ : (Fin 1 → OnePoint ℂ) ≃ₘ^1⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯
      SymmetricProductSpace (OnePoint ℂ) 1 :=
    ⟨(FirstPower.symmDiffeomorph (OnePoint ℂ)).toEquiv,
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).contMDiff.of_le le_top,
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).symm.contMDiff.of_le le_top⟩
  have h := MaslovTransport.hasMaslovIndex_comp Φ (hasMaslovIndex_bigon i)
  have hq : ⇑Φ ∘ qS = ⇑SymmetricProductSpace.mk := funext fun p => rfl
  have hu : (Φ.toHomeomorph : C(Fin 1 → OnePoint ℂ,
      SymmetricProductSpace (OnePoint ℂ) 1)).comp (bigon i) = bigonAt i :=
    ContinuousMap.ext fun z => rfl
  rw [hq, hu] at h
  exact h

/-- Every region of the two great circles is an empty embedded bigon between its corners. -/
theorem isEmptyPolygon_region (i : Fin 4) :
    IsPolygonDomain realCircle unitCircle 1 (SymmetricProductSpace.mk (pt (corner i)))
      (SymmetricProductSpace.mk (pt (-corner i))) ((sphereRegion i).indicator 1) := by
  have hsupp : {q ∈ offCurves realCircle unitCircle |
      (sphereRegion i).indicator (1 : OnePoint ℂ → ℤ) q = 1} = sphereRegion i := by
    rw [DomainSanity.offCurves_greatCircles]
    ext q
    constructor
    · rintro ⟨-, h⟩
      by_contra hq
      simp [indicator, hq] at h
    · exact fun h => ⟨iUnion_sphereRegion ▸ mem_iUnion.2 ⟨i, h⟩, by simp [indicator, h]⟩
  have hvert : {p | IsCrossing realCircle unitCircle p ∧
      pointMeasureAt realCircle unitCircle ((sphereRegion i).indicator 1) p = 1 / 4} =
      {((1 : ℂ) : OnePoint ℂ), ((-1 : ℂ) : OnePoint ℂ)} := by
    ext p
    refine ⟨fun h => DomainSanity.isCrossing_greatCircles_iff.1 h.1,
      fun h => ⟨DomainSanity.isCrossing_greatCircles_iff.2 h, ?_⟩⟩
    rcases h with rfl | rfl
    · exact DomainSanity.pointMeasureAt_indicator i (Or.inl rfl)
    · exact DomainSanity.pointMeasureAt_indicator i (Or.inr rfl)
  refine ⟨⟨bigonClass i, isDomain_bigonClass i⟩, fun p _ => ?_, ?_, ?_, fun p hp => ?_,
    fun p hp hint => ?_⟩
  · by_cases h : p ∈ sphereRegion i <;> simp [indicator, h]
  · rw [hsupp]; exact nonempty_closure_sphereRegion_homeomorph i
  · rw [hvert, Set.encard_pair (fun h => by
      have := OnePoint.coe_injective h
      norm_num at this)]
    rfl
  · have hm : pointMeasureAt realCircle unitCircle ((sphereRegion i).indicator 1) p = 1 / 4 := by
      rcases DomainSanity.isCrossing_greatCircles_iff.1 hp with rfl | rfl
      · exact DomainSanity.pointMeasureAt_indicator i (Or.inl rfl)
      · exact DomainSanity.pointMeasureAt_indicator i (Or.inr rfl)
    rw [hm]; norm_num
  · rw [hsupp] at hint
    have hcorner : corner i = 1 ∨ corner i = -1 := by fin_cases i <;> simp [corner]
    obtain ⟨s, hs, rfl⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ p = (s : OnePoint ℂ) := by
      simp only [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn] at hp
      rcases hp with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨corner i, hcorner, rfl⟩
      · refine ⟨-corner i, ?_, rfl⟩
        rcases hcorner with h | h <;> simp [h]
    obtain ⟨c, hc⟩ := DomainSanity.isCrossing_greatCircles_iff.2
      (show ((s : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∨ ((s : ℂ) : OnePoint ℂ) = ((-1 : ℂ) : OnePoint ℂ) by
        rcases hs with rfl | rfl <;> simp)
    have hm := DomainSanity.pointMeasureAt_indicator i hs
    rw [DomainSanity.pointMeasureAt_eq hc (DomainSanity.indicator_constant i)
      (fun j => quadrantPoint c j) (fun j => DomainSanity.quadrantPoint_mem c j)] at hm
    obtain ⟨j, hj⟩ : ∃ j, quadrantPoint c j ∉ sphereRegion i := by
      by_contra hall
      have hall' : ∀ j, quadrantPoint c j ∈ sphereRegion i :=
        fun j => by_contra fun hn => hall ⟨j, hn⟩
      simp [indicator, hall'] at hm
    have hoff : quadrantPoint c j ∈ offCircles := by
      rw [← DomainSanity.offCurves_greatCircles]
      exact DomainSanity.quadrantPoint_mem_offCurves hc j
    obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_sphereRegion ▸ hoff)
    have hki : k ≠ i := fun h => hj (h ▸ hk)
    have hR : sphereRegion k ∈ regions realCircle unitCircle := by
      rw [DomainSanity.regions_greatCircles]; exact mem_range_self k
    have hcl : (s : OnePoint ℂ) ∈ closure (sphereRegion k) := by
      refine closure_mono ((DomainSanity.quadrantPoint_mem_region_iff hc j hR).1 hk) ?_
      have hz : (0 : ℂ) ∈ closure (sector j) := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨z, hz, hzε⟩ := exists_mem_sector_inter_ball j hε
        exact ⟨z, hz, by rw [dist_comm]; exact mem_ball.1 hzε⟩
      rw [← hc.2.1]
      refine ContinuousWithinAt.mem_closure_image ?_ hz
      exact ((continuous_subtype_val.continuousAt).comp
        (c.continuousAt_symm (by rw [hc.1]; simp))).continuousWithinAt
    obtain ⟨x, hx0, hxk⟩ := mem_closure_iff.1 hcl (interior (closure (sphereRegion i)))
      isOpen_interior hint
    obtain ⟨y, hyk, hyi⟩ := mem_closure_iff.1 (interior_subset hx0) (sphereRegion k)
      (isOpen_sphereRegion k) hxk
    exact disjoint_left.1 (disjoint_sphereRegion hki) hyk hyi

/-- The bigon of the region of `-i / 2` avoids both basepoints of the sphere diagram. -/
theorem isWFree_bigonClass :
    IsWFree realCircle unitCircle SpherePair.basepoint (bigonClass 1) := by
  have hw : ∀ m, SpherePair.basepoint m ∈ offCurves realCircle unitCircle := by
    rw [DomainSanity.offCurves_greatCircles]
    exact fun m => coe_mem_offCircles.2 ⟨im_regionPoint_ne_zero _, norm_regionPoint_ne_one _⟩
  refine (DomainSanity.isWFree_iff hw (isDomain_bigonClass 1)).2 fun m => ?_
  refine indicator_of_notMem ?_ (1 : OnePoint ℂ → ℤ)
  have hin : SpherePair.basepoint m ∈ sphereRegion ((![0, 3] : Fin 2 → Fin 4) m) :=
    ⟨_, ⟨im_regionPoint_ne_zero _, norm_regionPoint_ne_one _, sameRegion_regionPoint_iff.2 rfl⟩,
      rfl⟩
  refine disjoint_left.1 (disjoint_sphereRegion ?_) hin
  fin_cases m <;> decide

/-- The nice sphere diagram has a `w`-free class of index one whose domain is an empty embedded
bigon. -/
theorem exists_wFree_bigon :
    ∃ (x y : SymmetricProductSpace (OnePoint ℂ) 1)
      (φ : WhitneyClass (torus realCircle) (torus unitCircle) x y) (f : OnePoint ℂ → ℤ),
      IsWFree realCircle unitCircle SpherePair.basepoint φ ∧
        IsMaslovIndex realCircle unitCircle φ 1 ∧ IsDomain realCircle unitCircle φ f ∧
          IsPolygonDomain realCircle unitCircle 1 x y f :=
  ⟨_, _, bigonClass 1, _, isWFree_bigonClass, isMaslovIndex_bigonClass 1, isDomain_bigonClass 1,
    isEmptyPolygon_region 1⟩

end FloerAnalysis.NiceSphere
