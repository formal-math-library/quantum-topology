/-
A surface of the double that avoids the seam, as a flat witness in the list.
-/
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Surface.Saturation
import Canon.Lemmas.Manifold3.TwoSidedBasic
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.JoinList
import Canon.Lemmas.NormalSurfaces.Haken.Realise
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Manifold3.TopologicalHaken.Proofs.FlatCut
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Union

/-!
# The first surface in the injective boundary case

A connected injective flat surface of the double that avoids the seam lies in one copy.  There it
is the flat surface of numbers on the tetrahedra of the list, which agree on common edges, and it
is a connected witness: closed, two-sided, injective on fundamental groups and no sphere.

## Main results

* `NormalSurfaces.Haken.Hierarchy.isWitness_of_collar`.
* `NormalSurfaces.Haken.Hierarchy.exists_first_surface_of_seamFree`.
-/

open Set Function Topology Metric NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- **A closed connected collared surface that is injective on fundamental groups and no sphere is
a witness** in an orientable 3-manifold. -/
theorem isWitness_of_collar {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
    (hor : Canon.IsOrientableManifold 3 M) {c : Y × ℝ → M} (hc : IsOpenEmbedding c)
    (hB : Disjoint (range c) (TopManifold.boundary 3 M))
    (hsph : ¬ Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : Manifold3.IsPi1Injective (range fun y => c (y, 0))) :
    IsTopologicalHaken.IsWitness (range fun y => c (y, 0)) ∧
      IsConnected (range fun y => c (y, 0)) := by
  have hM := TopManifold.IsTopologicalManifold.ofOther hor.1
  have := hM.t2Space
  have hcont : Continuous fun y : Y => c (y, 0) :=
    hc.continuous.comp (continuous_id.prodMk continuous_const)
  have hprop := TopManifold.isProperSubmanifold_of_bicollar (k := 2) hc
    (isCompact_range hcont).isClosed
  have htwo : Manifold3.IsTwoSided (range fun y => c (y, 0)) :=
    Manifold3.isTwoSidedRel_of_isOpenEmbedding_real_of_disjoint hc hB
  have hconn : IsConnected (range fun y => c (y, 0)) := isConnected_range hcont
  set T := range fun y => c (y, 0) with hT
  have hT2 : TopManifold.IsTopologicalManifold 2 T := hprop.isTopologicalManifold hM
  let e : Y ≃ₜ T := (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
  have hbd : TopManifold.boundary 2 T = ∅ := by
    rw [← TopManifold.image_boundary e, TopManifold.boundary_eq_empty_of_chartedSpace, image_empty]
  refine ⟨⟨hprop, htwo, (isIncompressible_iff_of_isConnected hconn).2
    ⟨⟨hM, hT2, fun x hx => (hbd.subset hx).elim, hprop.2.1⟩, fun ⟨φ⟩ => hsph ⟨e.trans φ⟩,
      fun hq => ?_, fun ⟨⟨φ⟩, _⟩ => ?_,
      isLoopIncompressible_of_isPi1Injective hT2 hinj⟩⟩, hconn⟩
  · obtain ⟨φ⟩ := Canon.nonempty_homeomorph_realProjectivePlane_iff.2 hq
    have : Nonempty T := ⟨e (Classical.arbitrary Y)⟩
    have : Nonempty (T × ℝ) := inferInstance
    exact Canon.RealProjectivePlane.not_isOrientableManifold
      ((Canon.isOrientableManifold_two_of_prod_real hT2.toOther (hor.of_isOpenEmbedding
        (hc.comp (e.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))).of_homeomorph φ)
  · have h := TopManifold.image_boundary (n := 2) φ
    rw [hbd, image_empty, TopManifold.boundary_complexClosedBall] at h
    exact (Set.ext_iff.1 h ⟨1, by simp⟩).2 (by simp)

/-- Numbers whose points on a segment are those of others there have as many gaps on it. -/
private theorem edgeGaps_le_of_edge {τ σ : Type} {x : τ × Fin 10 → ℕ} {y : σ × Fin 10 → ℕ}
    (hx : IsDiscNumbers x) (hy : IsDiscNumbers y) {t : τ} {u : σ} {b c b' c' : Fin 4}
    (hbc : b ≠ c) (hbc' : b' ≠ c')
    (h : ∀ (r : ℝ) (z z' : stdSimplex ℝ (Fin 4)),
      (z : Fin 4 → ℝ) = (1 - r) • Pi.single b 1 + r • Pi.single c 1 →
      (z' : Fin 4 → ℝ) = (1 - r) • Pi.single b' 1 + r • Pi.single c' 1 →
      z ∈ flatBand x t {0} → z' ∈ flatBand y u {0}) :
    edgeGaps x t b c ≤ edgeGaps y u b' c' := by
  have h1 : 1 ≤ edgeGaps y u b' c' := by simp [edgeGaps, hbc']
  rcases le_or_gt (edgeGaps x t b c) 1 with hG | hG
  · exact hG.trans h1
  set G : ℕ := edgeGaps x t b c
  have hG0 : (0 : ℝ) < G := by exact_mod_cast (zero_lt_one.trans hG)
  have hr1 : 1 / (G : ℝ) ≤ 1 := (div_le_one hG0).2 (by exact_mod_cast hG.le)
  let p : ∀ b c : Fin 4, stdSimplex ℝ (Fin 4) := fun b c =>
    ⟨(1 - 1 / (G : ℝ)) • Pi.single b 1 + (1 / (G : ℝ)) • Pi.single c 1,
      convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ b) (single_mem_stdSimplex ℝ c)
        (sub_nonneg.2 hr1) (by positivity) (sub_add_cancel _ _)⟩
  have hout : ∀ b c a : Fin 4, a ≠ b → a ≠ c → (p b c : Fin 4 → ℝ) a = 0 := fun b c a hb hc => by
    show ((1 - 1 / (G : ℝ)) • Pi.single b 1 + (1 / (G : ℝ)) • Pi.single c 1 : Fin 4 → ℝ) a = 0
    simp [hb, hc]
  have hval : ∀ b c : Fin 4, b ≠ c → (p b c : Fin 4 → ℝ) c = 1 / (G : ℝ) := fun b c hbc => by
    show ((1 - 1 / (G : ℝ)) • Pi.single b 1 + (1 / (G : ℝ)) • Pi.single c 1 : Fin 4 → ℝ) c = _
    simp [hbc.symm]
  have h0 : ∀ r ∈ ({0} : Set ℝ), -r ∈ ({0} : Set ℝ) := fun r hr => by
    simp [mem_singleton_iff.1 hr]
  have hs : ∀ r ∈ ({0} : Set ℝ), |r| < 1 / 2 := fun r hr => by
    simp [mem_singleton_iff.1 hr]
  have hz : p b c ∈ flatBand x t {0} := (hx.mem_flatBand_iff_edge h0 hs hbc (hout b c)).2
    ⟨0, hG, by
      rw [mem_singleton_iff, hval b c hbc, one_div_mul_cancel hG0.ne']
      simp⟩
  obtain ⟨i, -, hi⟩ := (hy.mem_flatBand_iff_edge h0 hs hbc' (hout b' c')).1
    (h _ _ _ rfl rfl hz)
  rw [mem_singleton_iff, hval b' c' hbc', sub_eq_zero, one_div_mul_eq_div,
    div_eq_iff hG0.ne'] at hi
  have hle : (G : ℝ) ≤ edgeGaps y u b' c' := by
    rw [hi]
    exact le_mul_of_one_le_left hG0.le (by simp)
  exact_mod_cast hle

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}

section Copy

variable {σ : Type} {g : TetrahedralGluing σ} {y : σ × Fin 10 → ℕ}

/-- The discs of the numbers of one copy are the discs upstairs. -/
private theorem mem_flatBand_copy_iff (hy : IsFlatCoordinates g y)
    (e : Fin (tetraList d).length → σ) (t : Fin (tetraList d).length)
    (z : stdSimplex ℝ (Fin 4)) :
    z ∈ flatBand (fun p : Fin (tetraList d).length × Fin 10 => y (e p.1, p.2)) t {0} ↔
      Quot.mk g.Glued ⟨e t, z⟩ ∈ flatSurface y g := by
  have : flatBand (fun p : Fin (tetraList d).length × Fin 10 => y (e p.1, p.2)) t {(0 : ℝ)} =
      flatBand y (e t) {0} := by
    ext z
    simp [flatBand, discLevel, cornerLevel, squareLevel, edgeGaps, edgeCount, arcSum]
  rw [this, ← hy.tetrahedronPart_flatSurface]
  rfl

variable {fold : C(g.space, tetrahedraSpace d)} {e : Fin (tetraList d).length → σ}
  {i j : C(tetrahedraSpace d, g.space)}
  (hfold : ∀ t z, (fold (Quot.mk g.Glued ⟨e t, z⟩) : Fin (d.1 + 1) → ℝ) = placeMap V t z)
  (hsec : ∀ t z, i (fold (Quot.mk g.Glued ⟨e t, z⟩)) = Quot.mk g.Glued ⟨e t, z⟩)

include hfold hsec

/-- The numbers of one copy agree on common edges: a common point is one point upstairs. -/
private theorem isLabelledNumbers_copy (hy : IsFlatCoordinates g y) (hV : ∀ t, Injective (V t))
    (hset : ∀ t u, range (V t) = range (V u) → t = u) :
    IsLabelledNumbers V fun p => y (e p.1, p.2) := by
  set x : Fin (tetraList d).length × Fin 10 → ℕ := fun p => y (e p.1, p.2)
  have hnum : IsDiscNumbers x := ⟨fun t => hy.compatible (e t), fun t => hy.octagon (e t)⟩
  have hle : ∀ t u b c b' c', b ≠ c → V t b = V u b' → V t c = V u c' →
      edgeGaps x t b c ≤ edgeGaps x u b' c' := by
    intro t u b c b' c' hbc hb hc
    refine edgeGaps_le_of_edge hnum hnum hbc (fun h => hbc (hV t (by rw [hb, hc, h])))
      fun r z z' hz hz' h => ?_
    have hpl : ∀ (v : Fin (tetraList d).length) (a : Fin 4),
        placeMap V v (Pi.single a 1) = Pi.single (V v a) 1 := fun v a => by
      simp [placeMap, Pi.single_apply]
    have hpt : placeMap V u z' = placeMap V t z := by
      rw [hz, hz', map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      simp only [hpl, hb, hc]
    rw [mem_flatBand_copy_iff hy] at h ⊢
    rw [← hsec t] at h
    rw [← hsec u]
    rwa [show fold (Quot.mk g.Glued ⟨e u, z'⟩) = fold (Quot.mk g.Glued ⟨e t, z⟩) from
      Subtype.ext (((hfold u z').trans hpt).trans (hfold t z).symm)]
  exact ⟨hnum, hV, hset, fun t u b c b' c' hb hc => by
    rcases eq_or_ne b c with rfl | hbc
    · obtain rfl : b' = c' := hV u (hb.symm.trans hc)
      simp [edgeGaps]
    · exact (hle t u b c b' c' hbc hb hc).antisymm
        (hle u t b' c' b c (fun h => hbc (hV t (by rw [hb, hc, h]))) hb.symm hc.symm)⟩

/-- The flat surface in the list is the surface seen in the copy. -/
private theorem flatSet_copy (hy : IsFlatCoordinates g y)
    (hspace : tetrahedraSpace d = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ) :
    flatSet V (fun p => y (e p.1, p.2)) = i ⁻¹' flatSurface y g := by
  ext p
  constructor
  · rintro ⟨t, z, hz, hp⟩
    rw [mem_preimage, show p = fold (Quot.mk g.Glued ⟨e t, z⟩) from
      Subtype.ext (hp.symm.trans (hfold t z).symm), hsec]
    exact (mem_flatBand_copy_iff hy e t z).1 hz
  · intro hp
    obtain ⟨t, z, -, hz⟩ := mem_iUnion.1 (hspace.subset p.2)
    have hpz : p = fold (Quot.mk g.Glued ⟨e t, z⟩) := Subtype.ext (hz.symm.trans (hfold t z).symm)
    rw [mem_preimage, hpz, hsec] at hp
    exact ⟨t, z, (mem_flatBand_copy_iff hy e t z).2 hp, hz⟩

omit hfold hsec

variable (hfi : ∀ x, fold (i x) = x) (hcov : (range j)ᶜ ⊆ range i)

include hfi hcov

/-- A subset of the inside of a copy that is injective in the double is injective in the list. -/
private theorem isPi1Injective_preimage_copy {S : Set g.space} (hS : Manifold3.IsPi1Injective S)
    (hoff : S ⊆ (range j)ᶜ) : Manifold3.IsPi1Injective (i ⁻¹' S) := by
  refine (TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).2 fun f hf => ?_
  let h : C(i ⁻¹' S, S) :=
    ⟨fun w => ⟨i w, w.2⟩, (i.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hk : ∀ w : S, fold (w : g.space) ∈ i ⁻¹' S := fun w => by
    rw [mem_preimage]
    obtain ⟨v, hv⟩ := hcov (hoff w.2)
    rw [← hv, hfi, hv]
    exact w.2
  let k : C(S, i ⁻¹' S) := ⟨fun w => ⟨fold w, hk w⟩,
    (fold.continuous.comp continuous_subtype_val).subtype_mk hk⟩
  have hn := ((TopManifold.injective_fundamentalGroup_map_iff_nullhomotopic _).1 hS (h.comp f)
    (hf.comp_right i)).comp_right k
  rwa [show k.comp (h.comp f) = f from ContinuousMap.ext fun v => Subtype.ext (hfi _)] at hn

/-- A collar inside a copy is a collar in the list. -/
private theorem isOpenEmbedding_fold_collar {Y : Type} [TopologicalSpace Y] {c : Y → g.space}
    (hc : IsOpenEmbedding c) (hO : range c ⊆ (range j)ᶜ) :
    IsOpenEmbedding (fold ∘ c) ∧ ∀ q, i (fold (c q)) = c q := by
  have hI : ∀ q, i (fold (c q)) = c q := fun q => by
    obtain ⟨w, hw⟩ := hcov (hO ⟨q, rfl⟩)
    rw [← hw, hfi]
  refine ⟨IsOpenEmbedding.mk (IsEmbedding.of_comp (fold.continuous.comp hc.continuous)
    i.continuous ?_) ?_, hI⟩
  · rw [show i ∘ fold ∘ c = c from funext hI]
    exact hc.isEmbedding
  · rw [show range (fold ∘ c) = i ⁻¹' range c from Set.ext fun w =>
      ⟨fun ⟨q, hq⟩ => ⟨q, by rw [← hq]; exact (hI q).symm⟩,
        fun ⟨q, hq⟩ => ⟨q, show fold (c q) = w by rw [hq, hfi]⟩⟩]
    exact hc.isOpen_range.preimage i.continuous

/-- A surface that lies in the inside of a copy is a witness in the list. -/
private theorem isWitness_preimage_copy [Finite σ]
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d)) [CompactSpace (tetrahedraSpace d)]
    (hbd : ∀ x ∈ TopManifold.boundary 3 (tetrahedraSpace d), i x ∈ range j)
    (hy : IsFlatCoordinates g y) (hco : g.IsCoorientable y)
    (hconn : IsConnected (flatSurface y g))
    (hsph : ¬ Nonempty (flatSurface y g ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : Manifold3.IsPi1Injective (flatSurface y g))
    (hoff : flatSurface y g ⊆ (range j)ᶜ) :
    IsTopologicalHaken.IsWitness (i ⁻¹' flatSurface y g) ∧
      IsConnected (i ⁻¹' flatSurface y g) := by
  obtain ⟨ν, hν⟩ := hco
  obtain ⟨C₀, hC₀, -⟩ := exists_flatCut hy hν
  have := g.t2Space_space
  have hjc : IsClosed (range j) := (isCompact_range j.continuous).isClosed
  obtain ⟨C, hC, hCO⟩ := C₀.exists_range_collar_subset hjc.isOpen_compl (hC₀ ▸ hoff)
  rw [hC₀] at hC
  obtain ⟨hF, hI⟩ := isOpenEmbedding_fold_collar hfi hcov C.isOpenEmbedding hCO
  have hrange : (range fun s => (fold ∘ C.collar) (s, 0)) = i ⁻¹' flatSurface y g := by
    ext w
    constructor
    · rintro ⟨s, rfl⟩
      show i (fold (C.collar (s, 0))) ∈ flatSurface y g
      rw [hI, C.collar_zero, ← hC]
      exact s.2
    · intro hw
      refine ⟨⟨i w, hC ▸ hw⟩, ?_⟩
      show fold (C.collar (_, 0)) = w
      rw [C.collar_zero]
      exact hfi w
  -- the surface has charts in the plane
  have hpc : g.HasPieceCoordinates C.surface y := hC ▸ hasPieceCoordinates_flatSurface hy
  choose ch hch using exists_planeChart_of_hasPieceCoordinates hpc
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.surface :=
    { atlas := univ
      chartAt := fun z => (ch z).symm.trans
        Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph
      mem_chart_source := fun z => ⟨hch z, mem_univ _⟩
      chart_mem_atlas := fun _ => mem_univ _ }
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 (hC ▸ hconn)
  have hdisj : Disjoint (range (fold ∘ C.collar))
      (TopManifold.boundary 3 (tetrahedraSpace d)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hq
    exact hCO ⟨q, rfl⟩ (hI q ▸ hbd _ hq)
  have hw := isWitness_of_collar hX hF hdisj (by rwa [hC])
    (hrange.symm ▸ isPi1Injective_preimage_copy hfi hcov hinj hoff)
  rwa [hrange] at hw

end Copy

/-- **The first surface, seen in the list.**  A connected injective flat surface of the double
that avoids the seam gives numbers on the list whose flat surface is a connected witness. -/
theorem exists_first_surface_of_seamFree (hd : IsTetrahedronList d)
    (hX : Canon.IsOrientableManifold 3 (tetrahedraSpace d))
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {g : TetrahedralGluing (Fin ((tetraList d).length + (tetraList d).length))}
    {fold : C(g.space, tetrahedraSpace d)} {i₀ i₁ : C(tetrahedraSpace d, g.space)}
    {y : Fin ((tetraList d).length + (tetraList d).length) × Fin 10 → ℕ}
    (hcl : TopManifold.IsClosedManifold 3 g.space)
    (hfold : ∀ t z,
      (fold (Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩) : Fin (d.1 + 1) → ℝ) = placeMap V t z ∧
        (fold (Quot.mk g.Glued ⟨Fin.natAdd _ t, z⟩) : Fin (d.1 + 1) → ℝ) = placeMap V t z)
    (hsec : ∀ t z, i₀ (fold (Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩)) =
          Quot.mk g.Glued ⟨Fin.castAdd _ t, z⟩ ∧
        i₁ (fold (Quot.mk g.Glued ⟨Fin.natAdd _ t, z⟩)) =
          Quot.mk g.Glued ⟨Fin.natAdd _ t, z⟩)
    (hfi : ∀ x, fold (i₀ x) = x ∧ fold (i₁ x) = x) (hcov : range i₀ ∪ range i₁ = univ)
    (hglue : ∀ x z, i₀ x = i₁ z ↔ x = z ∧ x ∈ TopManifold.boundary 3 (tetrahedraSpace d))
    (hy : IsFlatCoordinates g y) (hcon : g.IsConnectedCoordinates y) (hco : g.IsCoorientable y)
    (hne : ¬ g.HasEulerCharacteristic y 2) (hinj : Manifold3.IsPi1Injective (flatSurface y g))
    (hfree : Disjoint (flatSurface y g) (range i₀ ∩ range i₁)) :
    ∃ x : Fin (tetraList d).length × Fin 10 → ℕ,
      IsLabelledNumbers V x ∧ IsTopologicalHaken.IsWitness (flatSet V x) ∧
      IsConnected (flatSet V x) := by
  obtain ⟨V', hV', hinjV, hsetV, -, -, hspace⟩ := exists_cornerLabels hd
  obtain rfl : V' = V :=
    funext fun t => funext fun b => Fin.ext ((hV' t b).symm.trans (hlab t b))
  have hpc := hasPieceCoordinates_flatSurface hy
  have hconn : IsConnected (flatSurface y g) :=
    isConnected_of_hasPieceCoordinates hpc hcon fun t => by simp [hy.octagon]
  have hsph : ¬ Nonempty (flatSurface y g ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun h =>
    hne ((nonempty_sphere_iff_of_candidate hcl (Finset.sum_eq_zero fun t _ => by
      simp [hy.octagon]) hcon hpc).1 h)
  have := g.t2Space_space
  have : CompactSpace (tetrahedraSpace d) := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [hspace]
    exact isCompact_iUnion fun t => isCompact_univ.image
      ((placeMap V' t).continuous_of_finiteDimensional.comp continuous_subtype_val)
  have key : flatSurface y g ⊆ (range i₁)ᶜ ∨ flatSurface y g ⊆ (range i₀)ᶜ := by
    refine or_iff_not_imp_left.2 fun h => ?_
    obtain ⟨w, hwS, hw1⟩ := not_subset.1 h
    intro v hv hv0
    obtain ⟨u, hu, hu0, hu1⟩ := isPreconnected_closed_iff.1 hconn.isPreconnected _ _
      (isCompact_range i₀.continuous).isClosed (isCompact_range i₁.continuous).isClosed
      (hcov ▸ subset_univ _) ⟨v, hv, hv0⟩ ⟨w, hwS, not_not.1 hw1⟩
    exact disjoint_left.1 hfree hu ⟨hu0, hu1⟩
  rcases key with h | h
  · have hf := fun t z => (hfold t z).1
    have hs := fun t z => (hsec t z).1
    refine ⟨_, isLabelledNumbers_copy hf hs hy hinjV hsetV, ?_⟩
    rw [flatSet_copy hf hs hy hspace]
    exact isWitness_preimage_copy (j := i₁) (fun x => (hfi x).1)
      (compl_subset_iff_union.2 ((union_comm _ _).trans hcov)) hX
      (fun x hx => ⟨x, ((hglue x x).2 ⟨rfl, hx⟩).symm⟩) hy hco hconn hsph hinj h
  · have hf := fun t z => (hfold t z).2
    have hs := fun t z => (hsec t z).2
    refine ⟨_, isLabelledNumbers_copy hf hs hy hinjV hsetV, ?_⟩
    rw [flatSet_copy hf hs hy hspace]
    exact isWitness_preimage_copy (j := i₀) (fun x => (hfi x).2)
      (compl_subset_iff_union.2 hcov) hX
      (fun x hx => ⟨x, (hglue x x).2 ⟨rfl, hx⟩⟩) hy hco hconn hsph hinj h

end NormalSurfaces.Haken.Hierarchy
