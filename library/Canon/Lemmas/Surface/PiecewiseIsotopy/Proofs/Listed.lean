/-
Finite complexes as listed complexes, with their boundaries.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Piecewise
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# Homeomorphisms of a surface made piecewise affine relative to the boundary

A finite complex is linearly homeomorphic to the complex of a list of simplices, with the same
boundary.  So what is known about listed surfaces holds for every compact triangulated surface: its
boundary is the set of the points in no open disc, and a homeomorphism of the surface to itself
which is piecewise affine on the boundary becomes so everywhere by an isotopy.

## Main results

* `Surface.exists_listComplex_homeomorph`.
* `Surface.notMem_boundary_iff`.
* `Surface.exists_isotopy_self`.
-/

open Set Geometry Canon NormalSurfaces.Conjugacy

namespace Surface

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : SimplicialComplex ℝ V}

/-- A finite complex is linearly homeomorphic to a listed one, and the boundary sides correspond to
the boundary. -/
theorem exists_listComplex_homeomorph (hJ : J.faces.Finite) :
    ∃ (c : ℕ × List (List ℕ)) (l : (Fin (c.1 + 1) → ℝ) →L[ℝ] V)
      (e : (listComplex c).space ≃ₜ J.space), (∀ x, (e x : V) = l x) ∧
      ∀ x : (listComplex c).space, (e x : V) ∈ (J.boundary 2).space ↔
        (x : Fin (c.1 + 1) → ℝ) ∈ boundarySides c := by
  classical
  obtain ⟨c, p, -, hm, hs, hp, e, he⟩ := LowDimensionalTopology.Tower.exists_listedComplex hJ.toFinset
    (fun s hs => J.indep (hJ.mem_toFinset.1 hs)) fun s hs u hu =>
      J.inter_subset_convexHull (hJ.mem_toFinset.1 hs) (hJ.mem_toFinset.1 hu)
  have hJs : ⋃ s ∈ hJ.toFinset, convexHull ℝ (s : Set V) = J.space := by
    simp [SimplicialComplex.space]
  let P : Fin (c.1 + 1) → V := fun i => p i
  let l : (Fin (c.1 + 1) → ℝ) →L[ℝ] V :=
    ∑ i, (ContinuousLinearMap.proj i : (Fin (c.1 + 1) → ℝ) →L[ℝ] ℝ).smulRight (P i)
  have hl : ∀ x, l x = ∑ i, x i • P i := fun x => by simp [l]
  -- the faces are the images of the sets of labels
  let A : Finset (Fin (c.1 + 1)) → Prop := fun t => ∃ m ∈ c.2, ∀ i ∈ t, (i : ℕ) ∈ m
  have hinj : ∀ {t t'}, A t → A t' → t.image P ⊆ t'.image P → t ⊆ t' := by
    rintro t t' ⟨m, hm₁, ht⟩ ⟨m', hm₁', ht'⟩ h i hi
    obtain ⟨j, hj, hij⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem P hi))
    rwa [← Fin.ext (hp ((hm m' hm₁').1 j (ht' j hj)) ((hm m hm₁).1 i (ht i hi)) hij)]
  have hcard : ∀ {t}, A t → (t.image P).card = t.card := fun {t} ⟨m, hm₁, ht⟩ =>
    Finset.card_image_of_injOn fun i hi j hj hij =>
      Fin.ext (hp ((hm m hm₁).1 i (ht i hi)) ((hm m hm₁).1 j (ht j hj)) hij)
  have hface : ∀ {t}, A t → t.Nonempty → t.image P ∈ J.faces := by
    rintro t ⟨m, hm₁, ht⟩ hne
    obtain ⟨s, hs, hsm⟩ := (hm m hm₁).2
    refine J.down_closed (hJ.mem_toFinset.1 hs) (fun v hv => ?_) (hne.image P)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    exact (hsm _).2 ⟨i, ht i hi, rfl⟩
  have hsurj : ∀ f ∈ J.faces, ∃ t, A t ∧ t.image P = f := by
    intro f hf
    obtain ⟨m, hm₁, hfm⟩ := hs f (hJ.mem_toFinset.2 hf)
    refine ⟨Finset.univ.filter fun i => (i : ℕ) ∈ m, ⟨m, hm₁, fun i hi =>
      (Finset.mem_filter.1 hi).2⟩, Finset.ext fun v => ?_⟩
    rw [hfm, Finset.mem_image]
    refine ⟨fun ⟨i, hi, h⟩ => ⟨i, (Finset.mem_filter.1 hi).2, h⟩, fun ⟨k, hk, h⟩ =>
      ⟨⟨k, Nat.lt_succ_of_lt ((hm m hm₁).1 k hk)⟩, by simpa using hk, h⟩⟩
  have hhull : ∀ t : Finset (Fin (c.1 + 1)),
      l '' convexHull ℝ ((t.map unitVertex : Finset _) : Set (Fin (c.1 + 1) → ℝ)) =
        convexHull ℝ ((t.image P : Finset V) : Set V) := fun t => by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.image_convexHull, Finset.coe_map,
      Finset.coe_image, image_image]
    congr 1
    refine image_congr fun i _ => ?_
    simp [hl, unitVertex_apply]
  let e' : (listComplex c).space ≃ₜ J.space := ((Homeomorph.setCongr (space_listComplex c)).trans
    e).trans (Homeomorph.setCongr hJs)
  have he' : ∀ x, (e' x : V) = l x := fun x => (he _).trans (hl _).symm
  refine ⟨c, l, e', he', fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨f, ⟨-, u, hu, hfu, hu2, w, ⟨hw, huw, hw3⟩, huniq⟩, hxf⟩ :=
      SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨s, hAs, rfl⟩ := hsurj u hu
    obtain ⟨t, hAt, rfl⟩ := hsurj w hw
    rw [hcard hAs] at hu2
    rw [hcard hAt] at hw3
    have hst := hinj hAs hAt huw
    obtain ⟨a, hat, has⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show s.card < t.card by omega)
    obtain rfl : s = t.erase a := Finset.eq_of_subset_of_card_le (fun i hi => Finset.mem_erase.2
      ⟨fun h => has (h ▸ hi), hst hi⟩) (by rw [Finset.card_erase_of_mem hat]; omega)
    refine ⟨t, a, ⟨hw3, hAt⟩, hat, fun t' ht' h => ?_, ?_⟩
    · have := huniq (t'.image P) ⟨hface ht'.2 (Finset.card_pos.1 (by rw [ht'.1]; norm_num)),
        Finset.image_subset_image h, by rw [hcard ht'.2, ht'.1]⟩
      exact (hinj ht'.2 hAt this.subset).antisymm (hinj hAt ht'.2 this.superset)
    · obtain ⟨y, hy, hyx⟩ := (hhull _).superset (convexHull_mono (Finset.coe_subset.2 hfu) hxf)
      have hyK : y ∈ (listComplex c).space := (listComplex c).convexHull_subset_space
        ((mem_faces_listComplex c).2 ⟨Finset.card_pos.1 (by omega), hAs⟩) hy
      rw [e'.injective (Subtype.ext (hyx.symm.trans (he' ⟨y, hyK⟩).symm))]
      exact eq_zero_of_mem_convexHull hy
  · rintro ⟨t, a, ht, ha, hb, h0⟩
    have hA : A (t.erase a) := ht.2.imp fun m h =>
      ⟨h.1, fun i hi => h.2 i (Finset.mem_of_mem_erase hi)⟩
    have h2 : (t.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, ht.1]
    have hu := hface hA (Finset.card_pos.1 (by omega))
    refine SimplicialComplex.mem_space_iff.2 ⟨(t.erase a).image P, ⟨hu, _, hu, subset_rfl,
      (hcard hA).trans h2, t.image P, ⟨hface ht.2 ⟨a, ha⟩,
        Finset.image_subset_image (Finset.erase_subset _ _), (hcard ht.2).trans ht.1⟩, ?_⟩,
      (hhull _).subset ⟨x, (convexHull_map_unitVertex _).symm.subset
        ⟨mem_stdSimplex_of_mem x.2, h0⟩, (he' x).symm⟩⟩
    rintro w' ⟨hw', huw', hw3'⟩
    obtain ⟨t', hAt', rfl⟩ := hsurj w' hw'
    rw [hb t' ⟨(hcard hAt').symm.trans hw3', hAt'⟩ (hinj hA hAt' huw')]

/-- The points of a surface off its boundary are those inside embedded discs. -/
theorem notMem_boundary_iff (hJ : J.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 J.space) {x : J.space} :
    (x : V) ∉ (J.boundary 2).space ↔
      ∃ δ : C((Metric.closedBall (0 : ℂ) 1), J.space), Function.Injective δ ∧
        ∃ z : (Metric.closedBall (0 : ℂ) 1), ‖(z : ℂ)‖ < 1 ∧ δ z = x := by
  obtain ⟨c, l, e, -, hb⟩ := exists_listComplex_homeomorph hJ
  rw [← e.apply_symm_apply x, hb, notMem_boundarySides_iff (hM.of_homeomorph e.symm)]
  constructor
  · rintro ⟨δ, hδ, z, hz, he⟩
    exact ⟨⟨e ∘ δ, by fun_prop⟩, e.injective.comp hδ, z, hz, congrArg e he⟩
  · rintro ⟨δ, hδ, z, hz, he⟩
    exact ⟨⟨e.symm ∘ δ, by fun_prop⟩, e.symm.injective.comp hδ, z, hz,
      e.symm_apply_eq.2 he⟩

/-- A homeomorphism of a surface to itself, piecewise affine on the boundary, becomes piecewise
affine by an isotopy that fixes the boundary. -/
theorem exists_isotopy_self [FiniteDimensional ℝ V] (hJ : J.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 J.space) (h : J.space ≃ₜ J.space) {σ : V → V}
    (hσ : IsPiecewiseAffineOn σ (J.boundary 2).space)
    (hσh : ∀ x : J.space, (x : V) ∈ (J.boundary 2).space → σ x = h x) :
    ∃ (F : C(unitInterval × J.space, J.space)) (τ : V → V), (∀ x, F (0, x) = x) ∧
      (∀ t, ∃ g : J.space ≃ₜ J.space, ∀ x, g x = F (t, x)) ∧
      (∀ t (x : J.space), (x : V) ∈ (J.boundary 2).space → F (t, x) = x) ∧
      IsPiecewiseAffineOn τ J.space ∧ ∀ x : J.space, τ x = F (1, h x) := by
  obtain ⟨c, l, e, hle, hb⟩ := exists_listComplex_homeomorph hJ
  have hl : IsPiecewiseAffineBijOn l (listComplex c).space J.space := by
    refine ⟨isPiecewiseAffineOn_continuousAffineMap l.toContinuousAffineMap _,
      fun x hx => hle ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2, fun x hx y hy hxy => ?_, fun y hy => ?_⟩
    · rw [← hle ⟨x, hx⟩, ← hle ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
    · exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, by rw [← hle, e.apply_symm_apply]⟩
  obtain ⟨r, hr, hrl, hlr⟩ := Ends.exists_symm_space (finite_faces_listComplex c) hl
  have hre : ∀ y : J.space, r y = e.symm y := fun y => by
    conv_lhs => rw [← e.apply_symm_apply y, hle]
    exact hrl (e.symm y).2
  have hσ' : IsPiecewiseAffineOn (r ∘ σ ∘ l) ((listComplex c).space ∩ boundarySides c) := by
    have hm : MapsTo l ((listComplex c).space ∩ boundarySides c) (J.boundary 2).space :=
      fun x hx => hle ⟨x, hx.1⟩ ▸ (hb ⟨x, hx.1⟩).2 hx.2
    refine hr.isPiecewiseAffineOn.comp (hσ.comp (hl.isPiecewiseAffineOn.mono inter_subset_left) hm)
      fun x hx => ?_
    have := hσh (e ⟨x, hx.1⟩) ((hb ⟨x, hx.1⟩).2 hx.2)
    rw [hle] at this
    exact mem_of_eq_of_mem this (h (e ⟨x, hx.1⟩)).2
  obtain ⟨F, τ, hF0, hF, hτ, hτF⟩ := exists_isotopy_boundarySides (hM.of_homeomorph e.symm)
    (e.trans (h.trans e.symm)) hσ' fun x hx => by
      simp only [Function.comp_apply, ← hle, hσh (e x) ((hb x).2 hx), hre, Homeomorph.trans_apply]
  refine ⟨⟨fun p => e (F (p.1, e.symm p.2)), by fun_prop⟩, l ∘ τ ∘ r, fun x => ?_, fun t => ?_,
    fun t x hx => ?_, ?_, fun x => ?_⟩
  · simp [hF0]
  · obtain ⟨g, -, hg⟩ := hF t
    exact ⟨e.symm.trans (g.trans e), fun x => by simp [hg]⟩
  · obtain ⟨g, hg₁, hg⟩ := hF t
    have := hg₁ (e.symm x) ((hb _).1 (by simpa using hx))
    simp [← hg, this]
  · refine hl.isPiecewiseAffineOn.comp (hτ.comp hr.isPiecewiseAffineOn hr.bijOn.mapsTo)
      fun x hx => ?_
    have := hτF (e.symm ⟨x, hx⟩)
    rw [← hre] at this
    exact mem_of_eq_of_mem this (Subtype.prop _)
  · have := hτF (e.symm x)
    simp [hre, this, ← hle]

end Surface
