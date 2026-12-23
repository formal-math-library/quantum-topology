/-
A level around the boundary of a listed manifold.
-/
import Canon.Bridge.Proofs.KneserMilnor.SideModel
import Canon.Bridge.Proofs.Manifold3.BoundaryPush
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutCells
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.SeamCoordinates
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.Tower
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Smooth

/-!
# A level around the boundary

A listed compact orientable manifold has a function, negative on the boundary and in general
position to the tetrahedra, whose zeros are a parallel copy of the boundary: the middle level of
the seam around the sides.  If the boundary is injective and has a component that is no sphere,
the zeros are injective and have an obstructed homomorphism.

## Main results

* `NormalSurfaces.Haken.hasObstructedHom_manifoldBoundary`
* `NormalSurfaces.Haken.exists_seamLevel`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open NormalSurfaces.Retriangulate TetrahedralGluing
open Canon (IsTopologicalManifoldWithBoundary IsOrientableManifold manifoldBoundary)

namespace NormalSurfaces.Haken

/-- Injectivity passes to a set that moves homotopically into an injective one and is a retract of
it up to homotopy. -/
theorem isPi1Injective_of_homotopic {M : Type*} [TopologicalSpace M] {S T : Set M}
    (hS : Manifold3.IsPi1Injective S) (r : C(T, S)) (σ : C(S, T))
    (hr : ((⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)).comp r).Homotopic
      ⟨Subtype.val, continuous_subtype_val⟩)
    (hσ : (σ.comp r).Homotopic (ContinuousMap.id T)) : Manifold3.IsPi1Injective T := by
  obtain ⟨H⟩ := hr
  obtain ⟨G⟩ := hσ
  intro z a b hab
  rw [FundamentalGroup.map_eq_mulEquivOfPath_evalAt H z a,
    FundamentalGroup.map_eq_mulEquivOfPath_evalAt H z b] at hab
  have h := (FundamentalGroup.fundamentalGroupMulEquivOfPath _).injective hab
  rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply] at h
  have hl : ∀ l, l = FundamentalGroup.fundamentalGroupMulEquivOfPath (G.evalAt z)
      (FundamentalGroup.map σ (r z) (FundamentalGroup.map r z l)) := fun l =>
    (FundamentalGroup.map_id_apply z l).symm.trans
      ((FundamentalGroup.map_eq_mulEquivOfPath_evalAt G z l).trans
        (congrArg _ (FundamentalGroup.map_comp_apply σ r z l)))
  rw [hl a, hl b, hS (r z) h]

/-- A boundary of a compact orientable 3-manifold with a component that is no sphere has an
obstructed homomorphism. -/
theorem hasObstructedHom_manifoldBoundary {M : Type} [TopologicalSpace M] [CompactSpace M]
    (hor : IsOrientableManifold 3 M) {x : M} (hx : x ∈ manifoldBoundary 3 M)
    (hsph : IsEmpty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    HasObstructedHom (manifoldBoundary 3 M) := by
  classical
  obtain ⟨P, _, _, _, _, _, h, hh, ho, e, he⟩ := KneserMilnor.exists_compactSideModel hor.1
  obtain ⟨o⟩ := ho hor ⟨x⟩
  obtain ⟨f, -, hf, ⟨m⟩⟩ := hh.exists_levelModel o
  have hset : (Subtype.val ∘ e) '' manifoldBoundary 3 M = {y | f y = 0} := by
    ext y
    refine ⟨fun ⟨z, hz, hy⟩ => hy ▸ (hf _).2 ((he z).2 hz), fun hy => ?_⟩
    have h0 : h y = 0 := (hf y).1 hy
    refine ⟨e.symm ⟨y, h0.ge⟩, (he _).1 ?_, ?_⟩ <;> simp [h0]
  let φ : m.surface.carrier ≃ₜ manifoldBoundary 3 M :=
    m.zeroHomeomorph.trans ((Homeomorph.setCongr hset.symm).trans
      ((IsEmbedding.subtypeVal.comp e.isEmbedding).homeomorphImage _).symm)
  set p := φ.symm ⟨x, hx⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  let U : TopologicalSpace.Opens m.surface.carrier :=
    ⟨connectedComponent p, isOpen_connectedComponent⟩
  let T := m.surface.part U isClosed_connectedComponent
  have : ConnectedSpace T.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  obtain ⟨n, d, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface T
  have hcomp : φ '' connectedComponent p = connectedComponent ⟨x, hx⟩ := by
    refine Subset.antisymm ?_ fun y hy => ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    · simpa [p] using φ.continuous.image_connectedComponent_subset p
    · exact φ.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hy)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let k : T.carrier ≃ₜ connectedComponentIn (manifoldBoundary 3 M) x :=
      ((φ.image (connectedComponent p)).trans (Homeomorph.setCongr hcomp)).trans
        ((IsEmbedding.subtypeVal.homeomorphImage _).trans
          (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm))
    obtain ⟨j⟩ := Surface.nonempty_homeomorph_closedModel_standard 0
    exact isEmptyElim (k.symm.trans (d.toHomeomorph.trans
      (j.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere))))
  · have hU : HasObstructedHom ↥(connectedComponent p) :=
      hasObstructedHom_surface hn d.toHomeomorph
    have hcl : IsClopen (connectedComponent p) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    let g : m.surface.carrier → ↥(connectedComponent p) := fun y =>
      ⟨(connectedComponent p).piecewise id (fun _ => p) y, by
        by_cases hy : y ∈ connectedComponent p
        · rwa [piecewise_eq_of_mem _ _ _ hy]
        · rw [piecewise_eq_of_notMem _ _ _ hy]
          exact mem_connectedComponent⟩
    have hg : Continuous g := (continuous_piecewise (by simp [hcl.frontier_eq])
      continuousOn_id continuousOn_const).subtype_mk _
    have hS : HasObstructedHom m.surface.carrier :=
      hU.of_retraction ⟨Subtype.val, continuous_subtype_val⟩ ⟨g, hg⟩ fun y =>
        Subtype.ext (piecewise_eq_of_mem (connectedComponent p) id (fun _ => p) y.2)
    exact hS.of_retraction (φ : C(_, _)) (φ.symm : C(_, _)) φ.symm_apply_apply

variable {ι : Type} [Fintype ι] {B : Set (Finset ι)} {X : Set (ι → ℝ)}

/-- A small enough push keeps the levels up to a half below one and the positive ones positive,
and the whole push makes all of them positive. -/
theorem exists_thin_push [CompactSpace X] (C : Canon.CollarPush 3 X)
    (hXs : X ⊆ stdSimplex ℝ ι)
    (hbd : ∀ x : X, x ∈ manifoldBoundary 3 X ↔ seamLevel B (x : ι → ℝ) = 0) :
    ∃ u : ℝ, (∀ x : X, seamLevel B (x : ι → ℝ) ≤ 1 / 2 →
      seamLevel B (C.push u x : ι → ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t : unitInterval, ∀ x : X, seamLevel B (x : ι → ℝ) ≤ 1 / 2 →
        seamLevel B (C.push ((t : ℝ) * u) x : ι → ℝ) < 1 ∧
          (0 < seamLevel B (x : ι → ℝ) → 0 < seamLevel B (C.push ((t : ℝ) * u) x : ι → ℝ)) := by
  have hφ : Continuous fun x : X => seamLevel B (x : ι → ℝ) :=
    (continuous_seamLevel B).comp continuous_subtype_val
  set K : Set X := {x | seamLevel B (x : ι → ℝ) ≤ 1 / 2}
  have hK : IsCompact K := (isClosed_le hφ continuous_const).isCompact
  obtain ⟨I, J, hI, -, hI0, hKJ, hIJ⟩ := generalized_tube_lemma isCompact_singleton hK
    (n := {p : ℝ × X | seamLevel B (C.push p.1 p.2 : ι → ℝ) < 1})
    (isOpen_lt (hφ.comp C.continuous_push) continuous_const) (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩
      obtain rfl := hs
      show seamLevel B (C.push 0 x : ι → ℝ) < 1
      rw [C.push_zero]
      exact lt_of_le_of_lt hx (by norm_num))
  obtain ⟨ε, hε, hεI⟩ := Metric.isOpen_iff.1 hI 0 (hI0 rfl)
  have hu : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
  set u := min (ε / 2) (1 / 2)
  have hlt : ∀ t : unitInterval, ∀ x ∈ K, seamLevel B (C.push ((t : ℝ) * u) x : ι → ℝ) < 1 :=
    fun t x hx => by
      refine hIJ (a := ((t : ℝ) * u, x)) ⟨hεI ?_, hKJ hx⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg t.2.1 hu.le)]
      exact (mul_le_of_le_one_left hu.le t.2.2).trans_lt
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  have hpos : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 → ∀ x, 0 < seamLevel B (C.push s x : ι → ℝ) :=
    fun s hs hs' x => (seamLevel_nonneg (hXs (C.push s x).2).1).lt_of_ne
      fun h => C.push_notMem_boundary hs hs' x ((hbd _).2 h.symm)
  refine ⟨u, fun x hx => ⟨hpos u hu (min_le_right _ _) x, by simpa using hlt 1 x hx⟩,
    fun t x hx => ⟨hlt t x hx, fun h0 => ?_⟩⟩
  rcases t.2.1.eq_or_lt with h | h
  · rwa [← h, zero_mul, C.push_zero]
  · exact hpos _ (mul_pos h hu)
      ((mul_le_of_le_one_left hu.le t.2.2).trans (min_le_right _ _)) _

/-- The levels strictly between zero and one slide onto the middle level, fixing it, and the
slide does not change the shrink to level zero. -/
theorem exists_seamMiddleSlide (hXs : X ⊆ stdSimplex ℝ ι)
    (hsub : ∀ z ∈ X, ∀ w ∈ stdSimplex ℝ ι, (∀ v, z v = 0 → w v = 0) → w ∈ X) :
    ∃ slide : C({x : X | seamLevel B (x : ι → ℝ) ∈ Ioo (0 : ℝ) 1},
        {x : X | seamLevel B (x : ι → ℝ) - 1 / 2 = 0}),
      (∀ x, seamShrink B 0 ((slide x).1.1 : ι → ℝ) =
          seamShrink B 0 ((x : X) : ι → ℝ)) ∧
        ∀ (x : X) (hx : seamLevel B (x : ι → ℝ) ∈ Ioo (0 : ℝ) 1),
          seamLevel B (x : ι → ℝ) = 1 / 2 → (slide ⟨x, hx⟩ : X) = x := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  refine ⟨⟨fun x => ⟨⟨seamSlide B (1 / 2) ((x : X) : ι → ℝ), hsub _ x.1.2 _
      (seamSlide_mem (hXs x.1.2) x.2 hhalf) fun v hv => seamMove_apply_eq_zero hv⟩,
      sub_eq_zero.2 (seamLevel_seamSlide x.2 hhalf)⟩,
    (((continuousOn_seamSlide B).comp_continuous (f := fun x : {x : X |
      seamLevel B (x : ι → ℝ) ∈ Ioo (0 : ℝ) 1} => ((1 / 2 : ℝ),
      ((x : X) : ι → ℝ))) (by fun_prop) fun x => x.2).subtype_mk _).subtype_mk _⟩,
    fun x => seamShrink_seamSlide x.2 (by norm_num), fun x hx0 hx => Subtype.ext ?_⟩
  show seamSlide B (1 / 2) (x : ι → ℝ) = _
  rw [← hx, seamSlide_self hx0]

/-- The middle level of the seam in a compact manifold is locally path connected. -/
theorem seamMiddle_locallyPathConnectedSpace (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hXs : X ⊆ stdSimplex ℝ ι)
    (hsub : ∀ z ∈ X, ∀ w ∈ stdSimplex ℝ ι, (∀ v, z v = 0 → w v = 0) → w ∈ X) :
    LocallyPathConnectedSpace {x : X | seamLevel B (x : ι → ℝ) - 1 / 2 = 0} := by
  set O : Set X := {x | seamLevel B (x : ι → ℝ) ∈ Ioo (0 : ℝ) 1}
  obtain ⟨slide, -, hfix⟩ := exists_seamMiddleSlide (B := B) hXs hsub
  have hO : ∀ z : {x : X | seamLevel B (x : ι → ℝ) - 1 / 2 = 0},
      seamLevel B ((z : X) : ι → ℝ) ∈ Ioo (0 : ℝ) 1 := fun z => by
    rw [sub_eq_zero.1 z.2]
    norm_num
  have := hX.locallyPathConnectedSpace
  have hOo : IsOpen O :=
    isOpen_Ioo.preimage ((continuous_seamLevel B).comp continuous_subtype_val)
  have := hOo.locallyPathConnectedSpace
  exact (Topology.IsQuotientMap.of_inverse
    (f := fun z : {x : X | seamLevel B (x : ι → ℝ) - 1 / 2 = 0} => (⟨z, hO z⟩ : O))
    (continuous_subtype_val.subtype_mk _) slide.continuous
    fun z => Subtype.ext (hfix z (hO z) (sub_eq_zero.1 z.2))).locallyPathConnectedSpace

/-- In a compact manifold whose boundary is where the seam has level zero, the middle level is a
copy of the boundary up to homotopy: it is injective and has an obstructed homomorphism with the
boundary. -/
theorem seamMiddle_spec [CompactSpace X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hXs : X ⊆ stdSimplex ℝ ι)
    (hsub : ∀ z ∈ X, ∀ w ∈ stdSimplex ℝ ι, (∀ v, z v = 0 → w v = 0) → w ∈ X)
    (hbd : ∀ x : X, x ∈ manifoldBoundary 3 X ↔ seamLevel B (x : ι → ℝ) = 0) :
    (Manifold3.IsPi1Injective (manifoldBoundary 3 X) →
        Manifold3.IsPi1Injective {x : X | seamLevel B (x : ι → ℝ) - 1 / 2 = 0}) ∧
      (HasObstructedHom (manifoldBoundary 3 X) →
        HasObstructedHom {x : X | seamLevel B (x : ι → ℝ) - 1 / 2 = 0}) := by
  set Z : Set X := {x | seamLevel B (x : ι → ℝ) - 1 / 2 = 0}
  have hZ : ∀ z : Z, seamLevel B ((z : X) : ι → ℝ) = 1 / 2 := fun z => sub_eq_zero.1 z.2
  set O : Set X := {x | seamLevel B (x : ι → ℝ) ∈ Ioo (0 : ℝ) 1}
  have hZO : ∀ z : Z, (z : X) ∈ O := fun z => by
    show seamLevel B ((z : X) : ι → ℝ) ∈ Ioo (0 : ℝ) 1
    rw [hZ z]
    norm_num
  -- the slide to the middle
  obtain ⟨slide, hdown, hfix⟩ := exists_seamMiddleSlide (B := B) hXs hsub
  have hslide : ∀ z : Z, slide ⟨z, hZO z⟩ = z := fun z =>
    Subtype.ext (hfix z (hZO z) (hZ z))
  -- a thin collar
  obtain ⟨C⟩ := hX.nonempty_collarPush
  set K : Set X := {x | seamLevel B (x : ι → ℝ) ≤ 1 / 2}
  obtain ⟨u, hone, hthin⟩ := exists_thin_push C hXs hbd
  -- the shrink to the boundary
  set D : Set X := {x | seamLevel B (x : ι → ℝ) < 1}
  have hmem : ∀ (t : unitInterval) (x : D), seamShrink B t ((x : X) : ι → ℝ) ∈ X := fun t x =>
    hsub _ x.1.2 _ (seamShrink_mem (hXs x.1.2) x.2 t.2).1 fun v hv => seamMove_apply_eq_zero hv
  let shrink : C(unitInterval × D, X) := ⟨fun p => ⟨_, hmem p.1 p.2⟩,
    ((continuousOn_seamShrink B).comp_continuous (f := fun p : unitInterval × D =>
      ((p.1 : ℝ), ((p.2 : X) : ι → ℝ))) (by fun_prop) fun p => p.2.2).subtype_mk _⟩
  have hlevel : ∀ t x, seamLevel B (shrink (t, x) : ι → ℝ) = t * seamLevel B ((x : X) : ι → ℝ) :=
    fun t x => (seamShrink_mem (hXs x.1.2) x.2 t.2).2
  let retract : C(D, manifoldBoundary 3 X) := ⟨fun x => ⟨shrink (0, x),
    (hbd _).2 ((hlevel 0 x).trans (by simp))⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have hZD : ∀ z : Z, (z : X) ∈ D := fun z => (hZO z).2
  have hbK : ∀ x : manifoldBoundary 3 X, (x : X) ∈ K := fun x => by
    show seamLevel B ((x : X) : ι → ℝ) ≤ 1 / 2
    rw [(hbd _).1 x.2]
    norm_num
  let ρ : C(Z, manifoldBoundary 3 X) :=
    retract.comp ⟨fun z => ⟨z, hZD z⟩, continuous_subtype_val.subtype_mk _⟩
  have hpush : Continuous fun x : X => C.push u x :=
    C.continuous_push.comp (continuous_const.prodMk continuous_id)
  let σ : C(manifoldBoundary 3 X, Z) := slide.comp
    ⟨fun x => ⟨C.push u x, hone _ (hbK x)⟩,
      (hpush.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨fun hinj => isPi1Injective_of_homotopic hinj ρ σ ?_ ?_,
    fun hhom => hhom.of_homotopic_retraction σ ρ ?_⟩
  · refine ⟨{ toFun := fun p => shrink (p.1, ⟨p.2, hZD p.2⟩)
              continuous_toFun := by fun_prop
              map_zero_left := fun z => rfl
              map_one_left := fun z => Subtype.ext (seamShrink_one (hZD z)) }⟩
  · have hin : ∀ (t : unitInterval) (z : Z), shrink (t, ⟨z, hZD z⟩) ∈ K := fun t z => by
      show seamLevel B (shrink (t, ⟨z, hZD z⟩) : ι → ℝ) ≤ 1 / 2
      rw [hlevel]
      exact (mul_le_of_le_one_left (by rw [hZ z]; norm_num) t.2.2).trans (hZ z).le
    have hzK : ∀ z : Z, (z : X) ∈ K := fun z => (hZ z).le
    have hnear : ∀ (t : unitInterval) (z : Z), C.push ((t : ℝ) * u) z ∈ O := fun t z =>
      ⟨(hthin t z (hzK z)).2 (hZO z).1, (hthin t z (hzK z)).1⟩
    let mid : C(Z, Z) := slide.comp ⟨fun z => ⟨C.push u z, hone _ (hzK z)⟩,
      (hpush.comp continuous_subtype_val).subtype_mk _⟩
    refine ContinuousMap.Homotopic.trans (g := mid) ?_ (ContinuousMap.Homotopic.symm ?_)
    · exact ⟨{ toFun := fun p => slide ⟨C.push u (shrink (p.1, ⟨p.2, hZD p.2⟩)),
                hone _ (hin p.1 p.2)⟩
               continuous_toFun := slide.continuous.comp
                (Continuous.subtype_mk (hpush.comp (by fun_prop)) _)
               map_zero_left := fun z => rfl
               map_one_left := fun z => by
                refine congrArg slide (Subtype.ext (congrArg (C.push u) ?_))
                exact Subtype.ext (seamShrink_one (hZD z)) }⟩
    · exact ⟨{ toFun := fun p => slide ⟨C.push ((p.1 : ℝ) * u) p.2, hnear p.1 p.2⟩
               continuous_toFun := slide.continuous.comp (Continuous.subtype_mk
                (C.continuous_push.comp ((by fun_prop : Continuous fun p : unitInterval × Z =>
                  (p.1 : ℝ) * u).prodMk (by fun_prop))) _)
               map_zero_left := fun z =>
                (congrArg slide (Subtype.ext (by simp [C.push_zero]))).trans (hslide z)
               map_one_left := fun z => congrArg slide (Subtype.ext (by simp)) }⟩
  · refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => retract ⟨C.push ((p.1 : ℝ) * u) p.2, (hthin p.1 _ (hbK p.2)).1⟩
      continuous_toFun := retract.continuous.comp (Continuous.subtype_mk
        (C.continuous_push.comp ((by fun_prop :
          Continuous fun p : unitInterval × manifoldBoundary 3 X => (p.1 : ℝ) * u).prodMk
            (by fun_prop))) _)
      map_zero_left := fun x => Subtype.ext (Subtype.ext ?_)
      map_one_left := fun x => Subtype.ext (Subtype.ext ?_) }⟩
    · show seamShrink B 0 (C.push (((0 : unitInterval) : ℝ) * u) (x : X) : ι → ℝ) = _
      rw [Icc.coe_zero, zero_mul, C.push_zero,
        seamShrink_of_level_eq_zero (hXs x.1.2).1 ((hbd _).1 x.2)]
      rfl
    · show seamShrink B 0 (C.push (((1 : unitInterval) : ℝ) * u) (x : X) : ι → ℝ) = _
      rw [Icc.coe_one, one_mul]
      exact (hdown ⟨_, hone _ (hbK x)⟩).symm

variable {c : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (c.1 + 1)}

/-- **A listed manifold with injective boundary has a function, negative on the boundary and in
general position to the tetrahedra, with injective, locally path connected zeros that have an
obstructed homomorphism.**  The conditions of general position are stated on every reading of the
function on a tetrahedron. -/
theorem exists_seamLevel (hV : ∀ t, Injective (V t))
    (hspace : Manifold3.tetrahedraSpace c =
      ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ)
    (hor : IsOrientableManifold 3 (Manifold3.tetrahedraSpace c))
    (hne : (manifoldBoundary 3 (Manifold3.tetrahedraSpace c)).Nonempty)
    (hinj : Manifold3.IsPi1Injective (manifoldBoundary 3 (Manifold3.tetrahedraSpace c)))
    (hsph : ∀ x ∈ manifoldBoundary 3 (Manifold3.tetrahedraSpace c),
      IsEmpty (connectedComponentIn (manifoldBoundary 3 (Manifold3.tetrahedraSpace c)) x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ f : C(Manifold3.tetrahedraSpace c, ℝ),
      (∀ x ∈ manifoldBoundary 3 (Manifold3.tetrahedraSpace c), f x < 0) ∧
      (∀ (t : Fin m) (r : stdSimplex ℝ (Fin 4) → ℝ),
        (∀ (z : stdSimplex ℝ (Fin 4)) (x : Manifold3.tetrahedraSpace c),
          (x : Fin (c.1 + 1) → ℝ) = placeMap V t z → r z = f x) →
        (∀ a, r ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩ ≠ 0) ∧
        (∀ x y, x ≠ y → ∀ s ∈ Ioo (0 : ℝ) 1, r (edgeParam x y s) = 0 →
          ∀ᶠ u in 𝓝[>] (0 : ℝ), r (edgeParam x y (s - u)) * r (edgeParam x y (s + u)) < 0) ∧
        (∀ (j : Fin 4), ∀ z ∈ {z : stdSimplex ℝ (Fin 4) | (z : Fin 4 → ℝ) j = 0 ∧
            r z ∈ ({0} : Set ℝ)}, ∃ U ∈ 𝓝 z,
          (∀ p ∈ U ∩ {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Ioi (0 : ℝ)},
            ∀ q ∈ U ∩ {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Ioi (0 : ℝ)},
            JoinedIn {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Ioi (0 : ℝ)} p q) ∧
          (∀ p ∈ U ∩ {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Iio (0 : ℝ)},
            ∀ q ∈ U ∩ {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Iio (0 : ℝ)},
            JoinedIn {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Iio (0 : ℝ)} p q) ∧
          z ∈ closure {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Ioi (0 : ℝ)} ∧
          z ∈ closure {w : stdSimplex ℝ (Fin 4) | (w : Fin 4 → ℝ) j = 0 ∧ r w ∈ Iio (0 : ℝ)})) ∧
      Manifold3.IsPi1Injective {x | f x = 0} ∧ LocallyPathConnectedSpace {x | f x = 0} ∧
      HasObstructedHom {x | f x = 0} := by
  classical
  set X := Manifold3.tetrahedraSpace c
  have : CompactSpace X := compactSpace_tetrahedraSpace
  let B : Set (Finset (Fin (c.1 + 1))) :=
    {σ | σ.Nonempty ∧ ∃ w ∈ Canon.TriangleSurface.boundaryTriangles (quadSets c), σ ⊆ w}
  have hB : ∀ σ ∈ B, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ B := fun σ hσ τ hτ hne' =>
    ⟨hne', hσ.2.imp fun w hw => ⟨hw.1, hτ.trans hw.2⟩⟩
  have hXs : X ⊆ stdSimplex ℝ (Fin (c.1 + 1)) := fun z hz => by
    obtain ⟨l, -, hzl⟩ := mem_iUnion₂.1 hz
    exact hzl.1
  have hsub : ∀ z ∈ X, ∀ w ∈ stdSimplex ℝ (Fin (c.1 + 1)), (∀ v, z v = 0 → w v = 0) → w ∈ X :=
    fun z hz w hw hzw => by
      obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨l, hl, hw, fun v hv => hzw v (hzl.2 v hv)⟩
  have hbd : ∀ x : X, x ∈ manifoldBoundary 3 X ↔ seamLevel B (x : Fin (c.1 + 1) → ℝ) = 0 := by
    intro x
    rw [← (TopManifold.IsTopologicalManifold.ofOther hor.1).boundary_eq_other,
      ← Subtype.val_injective.mem_set_image,
      image_boundary_eq_sideSpace (.ofOther hor.1), space_spanComplex, mem_iUnion₂,
      seamLevel_eq_zero_iff hB (hXs x.2)]
    constructor
    · rintro ⟨w, hw, hxw⟩
      obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        ((hXs x.2).2.trans_ne one_ne_zero)
      exact ⟨⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, ((hXs x.2).1 v).lt_of_ne' hv⟩⟩, w, hw,
        fun v hv => by_contra fun h => (Finset.mem_filter.1 hv).2.ne' (hxw.2 v h)⟩
    · rintro ⟨-, w, hw, hsw⟩
      exact ⟨w, hw, hXs x.2, fun v hv => by_contra fun h =>
        hv (hsw (Finset.mem_filter.2 ⟨Finset.mem_univ v, ((hXs x.2).1 v).lt_of_ne' h⟩))⟩
  obtain ⟨hpi, hhom⟩ := seamMiddle_spec hor.1 hXs hsub hbd
  have hlpc := seamMiddle_locallyPathConnectedSpace (B := B) hor.1 hXs hsub
  refine ⟨⟨fun x => seamLevel B (x : Fin (c.1 + 1) → ℝ) - 1 / 2,
    ((continuous_seamLevel B).comp continuous_subtype_val).sub continuous_const⟩,
    fun x hx => by simp [(hbd x).1 hx], fun t r hr => ?_, hpi hinj, hlpc,
    hhom (hasObstructedHom_manifoldBoundary hor hne.some_mem (hsph _ hne.some_mem))⟩
  -- the readings are the levels of the family pulled back
  set B' : Set (Finset (Fin 4)) := {σ | σ.map ⟨V t, hV t⟩ ∈ B}
  have hread : ∀ z, r z = seamLevel B' (z : Fin 4 → ℝ) - 1 / 2 := fun z => by
    have hz : placeMap V t z ∈ X := hspace ▸ mem_iUnion.2 ⟨t, z, mem_univ _, rfl⟩
    rw [hr z ⟨_, hz⟩ rfl]
    exact congrArg (· - 1 / 2) (seamLevel_of_injective ⟨V t, hV t⟩
      (fun b => placeMap_apply_label hV t _ b)
      fun v hv => placeMap_apply_of_notMem _ _ fun b hb => hv ⟨b, hb⟩)
  obtain rfl : r = fun z : stdSimplex ℝ (Fin 4) => seamLevel B' (z : Fin 4 → ℝ) - 1 / 2 :=
    funext hread
  refine ⟨fun a => ?_, fun x y hxy s hs h0 =>
    eventually_seamLevel_mul_neg hxy hs (sub_eq_zero.1 h0), fun j z hz =>
    exists_nhds_joinedIn_seamLevel hz.1 (sub_eq_zero.1 hz.2)⟩
  show seamLevel B' (Pi.single a 1) - 1 / 2 ≠ 0
  rcases seamLevel_single (B := B') a with h | h <;> rw [h] <;> norm_num

end NormalSurfaces.Haken
