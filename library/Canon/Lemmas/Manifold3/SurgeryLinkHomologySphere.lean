/-
A surgery on a link of the 3-sphere with trivial first homology has the homology of the 3-sphere.
-/
import Canon.Lemmas.Knot.TubeProduct
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.SingularHomology.CoverSubstitution
import Canon.Lemmas.SingularHomology.KnotComplement
import Canon.Lemmas.SingularHomology.NoncompactVanishing
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.Topology.LowSpheres
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.HomologySphere

/-!
# Homology spheres by surgery on a link

The result of a surgery on a non-empty link of the 3-sphere is covered by the link complement and
the new open solid tori, as the sphere is by the complement and the old solid tori.  The
complement is a non-compact 3-manifold and the solid tori have the homotopy type of circles, so
`AlgebraicTopology.HasHomologyOfSphere.of_cover_substitution` applies: the result has the integral
homology of the 3-sphere as soon as it is an integral homology sphere in the sense of a trivial
first homology group.

## Main results

* `Knot.Tube.nonempty_singularHomology_iUnion_range_linearEquiv`: the homology of the union of
  the open solid tori of a tube is the sum of one copy of the homology of the circle for each
  component.
* `Manifold3.subsingleton_singularHomology_complement_of_le`: the complement of a non-empty link
  of the sphere has no homology from degree three on.
* `Manifold3.IsOrientedDehnSurgery.hasHomologyOfSphere_of_isIntegralHomologySphere`.
-/

universe v

open Set AlgebraicTopology Metric
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The open solid tori of a tube are disjoint, so the homology of their union is the direct sum
of their homologies, each that of the circle. -/
theorem nonempty_singularHomology_iUnion_range_linearEquiv (R : Type v) [CommRing R]
    (T : Tube L) (k : ℕ) :
    Nonempty (singularHomology R k ↥(⋃ i, range (T i)) ≃ₗ[R]
      DirectSum (Fin n) fun _ => singularHomology R k Circle) := by
  have hd : Pairwise (Function.onFun Disjoint fun i => range (T i)) := fun i j hij => by
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨⟨s, w⟩, rfl⟩ ⟨⟨t, w'⟩, h⟩
    exact hij (T.injective h.symm).1
  have hopen : ∀ i, ∃ O : Set M, IsOpen O ∧ O ∩ ⋃ j, range (T j) = range (T i) := fun i =>
    ⟨range (T i), (T.isOpenMap i).isOpen_range,
      inter_eq_left.2 (subset_iUnion (fun j => range (T j)) i)⟩
  choose e he using fun i => exists_true_iff_nonempty.2 (T.nonempty_homotopyEquiv_range_circle i)
  exact ⟨(LinearEquiv.ofBijective _
      (bijective_toModule_homologyMap_iUnion R (fun i => range (T i)) hd hopen k)).symm.trans
    (DFinsupp.mapRange.linearEquiv fun i => singularHomologyLinearEquivOfHomotopyEquiv
      (ModuleCat.of R (ULift.{0} R)) k (e i))⟩

/-- The open solid tori of a tube have no homology from degree two on. -/
theorem subsingleton_singularHomology_iUnion_range (R : Type v) [CommRing R] (T : Tube L) {k : ℕ}
    (hk : 2 ≤ k) : Subsingleton (singularHomology R k ↥(⋃ i, range (T i))) := by
  obtain ⟨e⟩ := T.nonempty_singularHomology_iUnion_range_linearEquiv R k
  have : Subsingleton (singularHomology R k
      (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)) :=
    subsingleton_singularHomology_sphere (by omega) (by omega)
  have : Subsingleton (singularHomology R k Circle) :=
    @Equiv.subsingleton _ _ (singularHomologyLinearEquivOfHomeomorph
      (ModuleCat.of R (ULift.{0} R)) k Circle.homeomorphSphere).toEquiv this
  exact e.toEquiv.subsingleton

/-- The first homology of the union of the open solid tori of a tube is finitely generated. -/
theorem finite_singularHomology_one_iUnion_range (R : Type v) [CommRing R] (T : Tube L) :
    Module.Finite R (singularHomology R 1 ↥(⋃ i, range (T i))) := by
  obtain ⟨eV⟩ := T.nonempty_singularHomology_iUnion_range_linearEquiv R 1
  obtain ⟨eS⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of R (ULift.{0} R)) (d := 1) one_ne_zero
  have : Module.Finite R (singularHomology R 1 Circle) :=
    Module.Finite.equiv ((singularHomologyLinearEquivOfHomeomorph (ModuleCat.of R (ULift.{0} R)) 1
      Circle.homeomorphSphere).trans eS).symm
  exact Module.Finite.equiv eV.symm

end Knot.Tube

namespace Manifold3

variable {c : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c}

/-- The complement of a non-empty link of the 3-sphere is a connected 3-manifold that is not
compact, so it has no homology from degree three on. -/
theorem subsingleton_singularHomology_complement_of_le (T : Knot.Tube L) (i₀ : Fin c) {k : ℕ}
    (hk : 3 ≤ k) :
    Subsingleton (singularHomology ℤ k
      ↥(L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  have := EuclideanSpace.pathConnectedSpace_sphere 2
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := this
  have hE : IsPathConnected (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    isPathConnected_complement_of_tube T
  have : PathConnectedSpace (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 hE
  have : NoncompactSpace (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    refine not_compactSpace_iff.1 fun h => ?_
    have hc : IsClosed (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
      (isCompact_iff_compactSpace.2 h).isClosed
    have huniv := IsClopen.eq_univ ⟨hc, L.complement.isOpen⟩ hE.nonempty
    exact (L.mem_complement (L i₀ 0)).1 (SetLike.mem_coe.1 (huniv.symm ▸ mem_univ _)) i₀ 0 rfl
  let u : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    OpenPartialHomeomorph.univBall (EuclideanSpace.single 0 2) 1
  have hu : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hpos : ∀ x, (u x).ofLp 0 ≥ 0 := fun x => by
    have hx : u x ∈ ball (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) 1 := by
      rw [← OpenPartialHomeomorph.univBall_target _ one_pos]
      exact u.map_source (hu ▸ mem_univ x)
    have h1 : |(u x).ofLp 0 - 2| ≤ dist (u x) (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) := by
      rw [dist_eq_norm]
      simpa using PiLp.norm_apply_le (u x - EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) 0
    rw [mem_ball] at hx
    linarith [(abs_le.1 h1).1]
  have hval : Topology.IsOpenEmbedding u := u.isOpenEmbedding hu
  have hψ : Topology.IsOpenEmbedding fun x => (⟨u x, hpos x⟩ : EuclideanHalfSpace 3) :=
    ⟨hval.isEmbedding.codRestrict {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y.ofLp 0} hpos, by
      convert hval.isOpen_range.preimage continuous_subtype_val using 1
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3))
      ↥(L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    inferInstanceAs (ChartedSpace _ L.complement)
  have hY : ∀ y : ↥(L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      ∃ (U : Set ↥(L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
        (φ : U → EuclideanHalfSpace 3), IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding φ := fun y => by
    let χ := chartAt (EuclideanSpace ℝ (Fin 3)) y
    exact ⟨χ.source, _, χ.open_source, mem_chart_source _ _,
      hψ.comp χ.isOpenEmbedding_restrict⟩
  rcases hk.eq_or_lt with rfl | hlt
  · exact subsingleton_singularHomology_of_noncompactSpace ℤ hY _ ULift.moduleEquiv
  · exact subsingleton_singularHomology_of_lt ℤ hY hlt _ ULift.moduleEquiv

/-- The first homology of the complement of a link of the 3-sphere is finitely generated. -/
theorem finite_singularHomology_one_complement :
    Module.Finite ℤ (singularHomology ℤ 1
      ↥(L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) := by
  choose γ hγ hγr using fun i => (L.periodic i).exists_circle_map (L.contMDiff i).continuous
    fun s t hst => (L.injective hst).2
  have hγd : Pairwise (Function.onFun Disjoint fun i => range (γ i)) := fun i j hij => by
    rw [Function.onFun, hγr, hγr, Set.disjoint_left]
    rintro x ⟨s, rfl⟩ ⟨t, ht⟩
    exact hij (L.injective ht.symm).1
  have hcompl : (L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      (⋃ i, range (γ i))ᶜ := by
    simp only [hγr]
    rfl
  obtain ⟨eE⟩ := SingularHomology.nonempty_singularHomology_compl_iUnion_range_circle_linearEquiv
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    γ hγ hγd one_ne_zero rfl
  exact Module.Finite.equiv ((singularHomologyLinearEquivOfHomeomorph
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (Homeomorph.setCongr hcompl)).trans eE).symm

/-- In a surgery on a link, a point of the image of the link complement lies in a new solid torus
exactly when the point of the complement it comes from lies in an old one. -/
theorem SurgeryData.mem_iUnion_range_iff {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Knot.Link (𝓡 3) Y c} {T : Knot.Tube K}
    {M : Type*} [TopologicalSpace M] {e : K.complement → M} {h : Fin c → ℝ × ℂ → M}
    {p q r s : Fin c → ℤ} (he : Topology.IsEmbedding e) (hh : ∀ i, Continuous (h i))
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin c) (y : K.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (y : K.complement) : e y ∈ ⋃ i, range (h i) ↔ (y : Y) ∈ ⋃ i, range (T i) := by
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, ⟨t, w⟩, hw⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact core_notMem_range he.isInducing hh hglue i t ⟨y, hw.symm⟩
    obtain ⟨y', t₁, w₁, hy, hyT, -⟩ := exists_tube_eq hglue i (x := (t, w)) hw0
    have hyy : y = y' := he.injective (hw.symm.trans hy)
    exact ⟨i, (t₁, w₁), by rw [hyy]; exact hyT.symm⟩
  · rintro ⟨i, ⟨t₁, w₁⟩, hw⟩
    obtain ⟨z, hz, -⟩ := exists_apply_eq hdet hglue i y hw.symm
    exact ⟨i, z, hz.symm⟩

/-- **A surgery on a link of the 3-sphere that is an integral homology sphere has the homology of
the 3-sphere in every degree.** -/
theorem IsOrientedDehnSurgery.hasHomologyOfSphere_of_isIntegralHomologySphere (i₀ : Fin c)
    {T : Knot.Tube L} {p q : Fin c → ℤ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oN)
    (hN : IsIntegralHomologySphere (𝓡 3) N) : HasHomologyOfSphere ℤ 3 N := by
  have : ConnectedSpace N := hN.2.2.2.2.1
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) N
  obtain ⟨hT2, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hT2
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K', T', hT'⟩ := SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  have hV : (⋃ i, range (h i)) = ⋃ i, range (T' i) :=
    iUnion_congr fun i => congrArg range (funext fun x => (hT' i x).symm)
  have hh : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  have hopen : IsOpen (⋃ i, range (h i)) := by
    rw [hV]
    exact isOpen_iUnion fun i => (T'.isOpenMap i).isOpen_range
  have hUV : interior (range e) ∪ interior (⋃ i, range (h i)) = univ := by
    rw [he.isOpen_range.interior_eq, hopen.interior_eq, hcov]
  have hUV' : interior (L.complement : Set _) ∪ interior (⋃ i, range (T i)) = univ := by
    rw [L.complement.isOpen.interior_eq,
      (isOpen_iUnion fun i => (T.isOpenMap i).isOpen_range).interior_eq]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ L.complement
    · exact Or.inl hy
    · rw [L.mem_complement] at hy
      push Not at hy
      obtain ⟨i, t, hy⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨i, (t, 0), (T.core i t).trans hy⟩)
  let f : range e ≃ₜ ↥(L.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    he.isEmbedding.toHomeomorph.symm
  have hf : ∀ x : range e, (x : N) ∈ ⋃ i, range (T' i) ↔
      (f x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ ⋃ i, range (T i) := fun x => by
    rw [← hV]
    have hx := SurgeryData.mem_iUnion_range_iff he.isEmbedding hh hdet hglue
      (he.isEmbedding.toHomeomorph.symm x)
    rwa [show e (he.isEmbedding.toHomeomorph.symm x) = x from
      congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply x)] at hx
  have := finite_singularHomology_one_complement (L := L)
  have := T.finite_singularHomology_one_iUnion_range ℤ
  obtain ⟨eV'⟩ := T.nonempty_singularHomology_iUnion_range_linearEquiv ℤ 1
  obtain ⟨eV⟩ := T'.nonempty_singularHomology_iUnion_range_linearEquiv ℤ 1
  rw [hV] at hUV
  exact HasHomologyOfSphere.of_cover_substitution
    (fun _ => ⟨LinearEquiv.refl ℤ _⟩) hUV hUV' f hf
    (fun _ hk => subsingleton_singularHomology_complement_of_le T i₀ hk)
    (fun _ hk => T'.subsingleton_singularHomology_iUnion_range ℤ hk)
    (fun _ hk => T.subsingleton_singularHomology_iUnion_range ℤ hk)
    ⟨eV.trans eV'.symm⟩ hN.2.2.2.2.2

end Manifold3
