import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.FibredClass.CappedEuler
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SmoothEdge
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Implicit

/-!
# The curves on the edge of a cut piece

The edge has an Euler characteristic; the rim and the sutures are finitely many circles, so have
Euler characteristic zero; and they meet in finitely many points.

## Main results

* `Canon.exists_submersionChart`: a chart in which a map with onto differential is a projection.
* `Canon.Chartwise.IsCompactSide.exists_hasEulerChar_edge`.
* `Canon.Sutured.Piece.hasEulerChar_sutures`, `Canon.Sutured.Piece.IsSheet.hasEulerChar_rim`.
* `Canon.Sutured.Piece.IsSheet.finite_rim_inter_sutures`.
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon

/-- Where the differential of a smooth map is onto there is a topological chart in which the map
is the first coordinate, the second counting the lost dimensions. -/
theorem exists_submersionChart {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {G : N → V}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G) {p : N}
    (hp : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G p)) {k : ℕ} (hk : k + Module.finrank ℝ V = 3) :
    ∃ e : OpenPartialHomeomorph N (V × EuclideanSpace ℝ (Fin k)),
      p ∈ e.source ∧ ∀ x ∈ e.source, (e x).1 = G x := by
  set c := extChartAt (𝓡 3) p
  have hpc : p ∈ c.source := mem_extChartAt_source p
  have hT : IsOpen c.target := isOpen_extChartAt_target p
  have hf : ContDiffOn ℝ ∞ (G ∘ c.symm) c.target :=
    (hG.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn
  have hstrict := (hf.contDiffAt (hT.mem_nhds (c.map_source hpc))).hasStrictFDerivAt (by simp)
  set D := fderiv ℝ (G ∘ c.symm) (c p)
  have hD : D.range = ⊤ := LinearMap.range_eq_top.2 fun v => by
    obtain ⟨u, hu⟩ := hp v
    exact ⟨_, (mfderiv_eq_fderiv_chart hpc ((hG p).mdifferentiableAt (by simp)) u).symm.trans hu⟩
  have hker : Module.finrank ℝ D.ker = k := by
    have h := D.toLinearMap.finrank_range_add_finrank_ker
    rw [show LinearMap.range D.toLinearMap = ⊤ from hD, finrank_top,
      finrank_euclideanSpace_fin] at h
    change Module.finrank ℝ (LinearMap.ker D.toLinearMap) = k
    omega
  obtain ⟨L⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show Module.finrank ℝ D.ker = Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) by
      rw [hker, finrank_euclideanSpace_fin])
  set I := hstrict.implicitToOpenPartialHomeomorph (G ∘ c.symm) D hD
  let c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)) :=
    chartAt (EuclideanSpace ℝ (Fin 3)) p
  refine ⟨(c'.trans I).transHomeomorph
    ((Homeomorph.refl V).prodCongr L.toHomeomorph), ⟨mem_chart_source _ p, ?_⟩, fun x hx => ?_⟩
  · exact hstrict.mem_implicitToOpenPartialHomeomorph_source hD
  · show (I (c' x)).1 = G x
    rw [hstrict.implicitToOpenPartialHomeomorph_fst hD]
    exact congrArg G (c'.left_inv hx.1)

/-- A compact space with arcs is finitely many circles, of Euler characteristic zero. -/
theorem HasArcs.hasEulerChar {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (hX : HasArcs X) :
    HasEulerChar X 0 := by
  classical
  have := hX.locallyConnectedSpace
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents X)
  have hA : ∀ q : ConnectedComponents X, IsOpen (ConnectedComponents.mk ⁻¹' {q}) := fun q =>
    (isOpen_discrete _).preimage ConnectedComponents.continuous_coe
  have h := HasEulerChar.iUnion_finset (fun q : ConnectedComponents X =>
      ConnectedComponents.mk ⁻¹' {q}) hA (fun q q' hq => (disjoint_singleton.2 hq).preimage _)
    (a := 0) (fun q => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
      obtain ⟨e⟩ := (hX.connectedComponent_circle x).2
      rw [connectedComponents_preimage_singleton]
      exact hasEulerChar_circle.of_homeomorph e.symm) Finset.univ
  rw [mul_zero, show (⋃ q ∈ Finset.univ, ConnectedComponents.mk ⁻¹' {q}) = (univ : Set X) from
    eq_univ_of_forall fun x => mem_biUnion (Finset.mem_univ _) rfl] at h
  exact h.of_homeomorph (Homeomorph.Set.univ X)

/-- A common level of two functions with independent differentials has arcs. -/
theorem hasArcs_level_pair {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {G : N → ℝ × ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G) {C O : Set N} (hO : IsOpen O)
    (hCO : C = O ∩ G ⁻¹' {0}) (hreg : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x)) :
    HasArcs C := by
  refine fun ⟨p, hp⟩ => ?_
  obtain ⟨e, hpe, he⟩ := exists_submersionChart hG (hreg p hp) (k := 1) (by simp)
  let ι : ℝ ≃ₜ EuclideanSpace ℝ (Fin 1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
      ).toHomeomorph.symm
  let line : ℝ → (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) := fun t => (0, ι t)
  have hline : Continuous line := continuous_const.prodMk ι.continuous
  set r := ι.symm (e p).2
  have hpr : e p = line r := Prod.ext (by rw [he p hpe]; exact ((hCO ▸ hp :)).2)
    (ι.apply_symm_apply _).symm
  let J : Set ℝ := line ⁻¹' (e.target ∩ e.symm ⁻¹' O)
  have hJ : IsOpen J :=
    (e.symm.continuousOn.isOpen_inter_preimage e.open_target hO).preimage hline
  have hpJ : J ∈ 𝓝 r := hJ.mem_nhds (by
    show line r ∈ e.target ∩ e.symm ⁻¹' O
    rw [← hpr]
    exact ⟨e.map_source hpe, by rw [mem_preimage, e.left_inv hpe]; exact ((hCO ▸ hp :)).1⟩)
  obtain ⟨ε, hε, hεJ⟩ := Metric.mem_nhds_iff.1 hpJ
  let φ := OpenPartialHomeomorph.univBall r ε
  have hφs : ∀ s, s ∈ φ.source := fun s => by simp [φ]
  have hφJ : ∀ s, φ s ∈ J := fun s => hεJ (by
    simpa [φ, OpenPartialHomeomorph.univBall_target _ hε] using φ.map_source (hφs s))
  let pt : ℝ → N := fun s => e.symm (line (φ s))
  have hept : ∀ s, pt s ∈ e.source ∧ e (pt s) = line (φ s) := fun s =>
    ⟨e.map_target (hφJ s).1, e.right_inv (hφJ s).1⟩
  have hptC : ∀ s, pt s ∈ C := fun s => hCO ▸ ⟨(hφJ s).2, by
    show G (pt s) = 0
    rw [← he _ (hept s).1, (hept s).2]⟩
  refine ⟨fun s => ⟨pt s, hptC s⟩, .of_continuous_injective_isOpenMap ?_ (fun s t h => ?_)
    fun A hA => ?_, 0, Subtype.ext ?_⟩
  · exact (e.symm.continuousOn.comp_continuous (hline.comp
      (φ.continuousOn.comp_continuous continuous_id hφs)) fun s => (hφJ s).1).subtype_mk _
  · refine φ.injOn (hφs s) (hφs t) (ι.injective ?_)
    have h' := congrArg e (show pt s = pt t from congrArg Subtype.val h)
    rw [(hept s).2, (hept t).2] at h'
    exact congrArg Prod.snd h'
  · rw [show (fun s => (⟨pt s, hptC s⟩ : C)) '' A = Subtype.val ⁻¹'
      (e.source ∩ (fun y => ι.symm (e y).2) ⁻¹' (φ '' A)) from ?_]
    · exact ((ι.symm.continuous.comp continuous_snd).comp_continuousOn e.continuousOn
        |>.isOpen_inter_preimage e.open_source
          (φ.isOpen_image_of_subset_source hA fun s _ => hφs s)).preimage continuous_subtype_val
    ext ⟨y, hy⟩
    refine ⟨fun ⟨s, hs, h⟩ => ?_, fun ⟨hye, s, hs, h⟩ => ⟨s, hs, Subtype.ext ?_⟩⟩
    · obtain rfl : pt s = y := congrArg Subtype.val h
      refine ⟨(hept s).1, s, hs, ?_⟩
      show φ s = ι.symm (e (pt s)).2
      rw [(hept s).2, ι.symm_apply_apply]
    · refine e.injOn (hept s).1 hye ?_
      rw [(hept s).2]
      refine Prod.ext ?_ ?_
      · rw [he y hye]
        exact ((hCO ▸ hy :)).2.symm
      · show ι (φ s) = (e y).2
        rw [show φ s = ι.symm (e y).2 from h, ι.apply_symm_apply]
  · show e.symm (line (φ 0)) = p
    rw [show φ 0 = r from OpenPartialHomeomorph.univBall_apply_zero _ _, ← hpr, e.left_inv hpe]

/-- A compact common level of two functions with independent differentials is finitely many
circles. -/
theorem hasEulerChar_level_pair {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] {G : N → ℝ × ℝ}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G) {C O : Set N} (hC : IsCompact C) (hO : IsOpen O)
    (hCO : C = O ∩ G ⁻¹' {0}) (hreg : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x)) :
    HasEulerChar C 0 :=
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  (hasArcs_level_pair hG hO hCO hreg).hasEulerChar

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- In an oriented manifold the edge of a compact side has an Euler characteristic. -/
theorem _root_.Canon.Chartwise.IsCompactSide.exists_hasEulerChar_edge [SigmaCompactSpace N]
    {h : N → ℝ} (hh : Chartwise.IsCompactSide h) (o : ManifoldOrientation (𝓡 3) N) :
    ∃ χ, HasEulerChar {x // h x = 0} χ := by
  obtain ⟨g, -, hg, ⟨m⟩⟩ := hh.exists_levelModel o
  obtain ⟨χ, hχ, -⟩ := m.surface.exists_hasEulerChar
  exact ⟨χ, hχ.of_homeomorph (m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hg)))⟩

/-- The sutures have Euler characteristic zero. -/
theorem hasEulerChar_sutures (P : Piece N) : HasEulerChar P.sutures 0 :=
  hasEulerChar_level_pair (P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign)
    P.isCompact_sutures isOpen_univ
    (Set.ext fun x => ⟨fun h => ⟨trivial, Prod.ext h.1 h.2⟩,
      fun h => ⟨congrArg Prod.fst h.2.out, congrArg Prod.snd h.2.out⟩⟩)
    fun x hx => P.transverse x hx.1 (by simp [show P.sign x = 0 from hx.2])

variable {P : Piece N} {φ : N → ℂ}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- The rim is compact. -/
theorem IsSheet.isCompact_rim (hφ : P.IsSheet φ) : IsCompact (P.rim φ) :=
  P.isCompact_edge.of_isClosed_subset ((isClosed_eq P.isCompactSide.contMDiff.continuous
    continuous_const).inter (isClosed_eq hφ.contMDiff.continuous continuous_const))
      fun _ h => h.1

omit [T2Space N] in
/-- The rim has arcs. -/
theorem IsSheet.hasArcs_rim (hφ : P.IsSheet φ) : HasArcs (P.rim φ) :=
  hasArcs_level_pair (P.isCompactSide.contMDiff.prodMk_space hφ.contMDiff_im)
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous) :
      IsOpen {x | 0 < (φ x).re})
    (Set.ext fun x => ⟨fun h => ⟨by simp [h.2], Prod.ext h.1 (by simp [h.2])⟩, fun h =>
      ⟨congrArg Prod.fst h.2.out, hφ.eq_one_of_im_eq_zero (congrArg Prod.fst h.2.out).ge
        (congrArg Prod.snd h.2.out) h.1.out.le⟩⟩)
    fun x hx => hφ.transverse x hx.1 hx.2

/-- The rim has Euler characteristic zero. -/
theorem IsSheet.hasEulerChar_rim (hφ : P.IsSheet φ) : HasEulerChar (P.rim φ) 0 :=
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  hφ.hasArcs_rim.hasEulerChar

omit [T2Space N] in
/-- The rim meets the sutures in finitely many points. -/
theorem IsSheet.finite_rim_inter_sutures (hφ : P.IsSheet φ) :
    (P.rim φ ∩ P.sutures).Finite := by
  have hc : IsCompact (P.rim φ ∩ P.sutures) :=
    hφ.isCompact_rim.inter_right ((isClosed_eq P.isCompactSide.contMDiff.continuous
      continuous_const).inter (isClosed_eq P.contMDiff_sign.continuous continuous_const))
  refine hc.finite (isDiscrete_iff_discreteTopology.2 (discreteTopology_iff_isOpen_singleton.2
    fun ⟨p, hpr, hps⟩ => ?_))
  obtain ⟨e, hpe, he⟩ := exists_submersionChart
    (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space hφ.contMDiff_im))
    (hφ.transverse_sutures p hps.1 hps.2 hpr.2) (k := 0) (by simp)
  rw [show ({⟨p, hpr, hps⟩} : Set ↥(P.rim φ ∩ P.sutures)) = Subtype.val ⁻¹' e.source from ?_]
  · exact e.open_source.preimage continuous_subtype_val
  refine Subset.antisymm (fun x hx => ?_) fun ⟨x, hxr, hxs⟩ hx => Subtype.ext ?_
  · rw [mem_singleton_iff.1 hx]; exact hpe
  · refine e.injOn hx hpe (Prod.ext ?_ (Subsingleton.elim _ _))
    rw [he x hx, he p hpe]
    simp [show P.height x = 0 from hxs.1, show P.height p = 0 from hps.1,
      show P.sign x = 0 from hxs.2, show P.sign p = 0 from hps.2, hxr.2, hpr.2]

end Sutured.Piece

end Canon

end
