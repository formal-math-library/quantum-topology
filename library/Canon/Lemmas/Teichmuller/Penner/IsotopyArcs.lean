/-
Every ideal triangulation of a punctured surface lifts, up to isotopy, to any Farey set of it.
-/
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcClass
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcDictionary
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Teichmuller.Penner.IsotopyExtend
import Canon.Lemmas.Teichmuller.Penner.IsotopySurface

/-!
# The arcs of the triangulations of a punctured surface

Let `j : S → Sbar` present a punctured surface and let `T` be a triangulation on a Farey set of
`S`.  The edges of any ideal triangulation `T₁` of `S` close up to arcs of the closed surface
with the punctures marked.  They are pairwise compatible, so their orbits of pairs of cusps are
edges of a triangulation `U` that flips lead to from `T`; both have `6 g - 6 + 3 k` edges, so
the correspondence is a bijection, and corresponding edges are isotopic.

## Main results

* `Surface.IdealTriangulation.eq_of_isotopic_edgeSet`: different edges are not isotopic.
* `FareySet.IdealTriangulation.exists_isotopic_edgeSet`: every triangulation is, edge by edge up
  to isotopy, one on the given Farey set.
-/

open Filter Topology Set
open scoped Manifold

namespace Surface

/-- A closed surface of some genus is charted over the half-plane. -/
theorem IsOfType.nonempty_chartedSpace {K : Type*} [TopologicalSpace K] {g : ℕ}
    (h : IsOfType K g 0 0) : Nonempty (ChartedSpace (EuclideanHalfSpace 2) K) := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  let e' : K ≃ₜ standard g := e.trans ((Homeomorph.setCongr (by simp)).trans
    (Homeomorph.Set.univ (standard g)))
  have hf : IsOpenEmbedding fun v : EuclideanSpace ℝ (Fin 2) =>
      (⟨WithLp.toLp 2 ![Real.exp (v 0), v 1], (Real.exp_pos _).le⟩ : EuclideanHalfSpace 2) := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
      exact continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop
    · intro v w hvw
      have := congrArg Subtype.val hvw
      have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) this
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) this
      ext i
      fin_cases i
      · exact Real.exp_injective (by simpa using h0)
      · simpa using h1
    · intro U hU
      have hinv : ContinuousOn
          (fun y : EuclideanHalfSpace 2 => WithLp.toLp 2 ![Real.log (y.1 0), y.1 1])
          {y | 0 < y.1 0} := by
        refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
        fin_cases i
        · exact Real.continuousOn_log.comp (by fun_prop) fun y hy => ne_of_gt hy
        · simp only [Fin.mk_one, Matrix.cons_val_one]
          fun_prop
      refine (congrArg IsOpen (Set.ext fun y => ?_)).mpr
        (hinv.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop)) hU)
      simp only [mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨show (0 : ℝ) < Real.exp (v 0) from Real.exp_pos _, ?_⟩
        convert hv using 1
        ext i
        fin_cases i <;> simp
      · rintro ⟨hy, hyU⟩
        refine ⟨_, hyU, Subtype.ext ?_⟩
        ext i
        fin_cases i <;> simp [Real.exp_log hy]
  let : ChartedSpace (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) :=
    hf.singletonChartedSpace
  let : ChartedSpace (EuclideanHalfSpace 2) (standard g) :=
    ChartedSpace.comp (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2)) (standard g)
  exact ⟨e'.chartedSpacePullback⟩

end Surface

namespace MarkedSurface

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
  {M : Finset K}

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- A closed subset of the complement of the marked points is the trace of its closure. -/
theorem mem_closure_image_val_iff {A : Set {x : K // x ∉ (↑M : Set K)}} (hA : IsClosed A)
    (x : {x : K // x ∉ (↑M : Set K)}) : x.1 ∈ closure (Subtype.val '' A) ↔ x ∈ A := by
  rw [← closure_subtype, hA.closure_eq]

variable [T2Space K] [CompactSpace K]

/-- An isotopy of the complement of the marked points moves the closure of a closed subset by an
isotopy fixing them, and conversely. -/
theorem ambientIsotopic_closure_iff {A B : Set {x : K // x ∉ (↑M : Set K)}} (hA : IsClosed A)
    (hB : IsClosed B) :
    AmbientIsotopic (↑M) (closure (Subtype.val '' A)) (closure (Subtype.val '' B)) ↔
      ∃ h : {x : K // x ∉ (↑M : Set K)} ≃ₜ {x : K // x ∉ (↑M : Set K)},
        h.IsotopicB (Homeomorph.refl _) ∧ h '' A = B := by
  have hj : IsOpenEmbedding (Subtype.val : {x : K // x ∉ (↑M : Set K)} → K) :=
    M.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  have hr : ∀ x : K, x ∈ range (Subtype.val : {x : K // x ∉ (↑M : Set K)} → K) ↔ x ∉ M := by simp
  constructor
  · rintro ⟨H, hH, h0, hfix, hAB⟩
    obtain ⟨h, hh, hh1⟩ := hj.exists_isotopicB_of_isotopy H hH h0
      fun t x hx => hfix t x (by simpa [hr] using hx)
    refine ⟨h, hh, Subset.antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [← mem_closure_image_val_iff hB, hh1, ← hAB]
      exact mem_image_of_mem _ ((mem_closure_image_val_iff hA x).2 hx)
    · obtain ⟨z, hz, hzy⟩ := hAB ▸ (mem_closure_image_val_iff hB y).2 hy
      have hzM : z ∉ (↑M : Set K) := fun hzM => y.2 (by rwa [← hzy, hfix 1 z hzM])
      exact ⟨⟨z, hzM⟩, (mem_closure_image_val_iff hA _).1 hz, Subtype.ext ((hh1 _).trans hzy)⟩
  · rintro ⟨h, hh, rfl⟩
    have : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) K
    obtain ⟨H, hH, h0, hfix, h1⟩ := hj.exists_isotopy_extension
      (M.finite_toSet.subset fun x hx => by_contra fun hxM => hx ((hr x).2 hxM)) hh
    refine ⟨H, hH, h0, fun t x hx => hfix t x (by simpa [hr] using hx), ?_⟩
    rw [(H 1).image_closure, image_image, image_image]
    simp only [h1]

variable {g₀ n : ℕ} {ι : Type*}

/-- The closed edges of a triangulation of the complement are arcs, pairwise compatible and
pairwise different. -/
theorem exists_arcs_of_idealTriangulation (hS : Surface.IsOfType {x : K // x ∉ (↑M : Set K)} g₀ 0
      M.card) (T₁ : Surface.IdealTriangulation {x : K // x ∉ (↑M : Set K)} (Fin n) ι) :
    ∃ a : ι → Arc (𝓡∂ 2) M, Function.Injective a ∧ (∀ i j, (a i).Compatible (a j)) ∧
      ∀ i, (a i).IsRepresentative (closure (Subtype.val '' T₁.edgeSet i)) := by
  have := hS.connectedSpace
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₁
  have := T.isFareyAction
  have hin := T.isInnerEdge_of_isOfType hS
  refine ⟨fun i => Arc.mk _ (isSimpleArcCurve_closure_edgeSet T hπ hL (hin i)), fun i j hij => ?_,
    fun i j => ?_, fun i => ⟨_, rfl⟩⟩
  · obtain ⟨s, hs⟩ := T.exists_label_eq i
    obtain ⟨t, ht⟩ := T.exists_label_eq j
    obtain ⟨_, _, e₁⟩ := arcOrbit_edge T T hπ hL (hin i) hs
    obtain ⟨_, _, e₂⟩ := arcOrbit_edge T T hπ hL (hin j) ht
    obtain ⟨g, hg⟩ := FareySet.ArcOrbit.mk_eq_mk_iff.1
      (e₁.symm.trans ((congrArg (arcOrbit T) hij).trans e₂))
    rw [← hg, T.label_smul, hs] at ht
    exact Option.some.inj ht
  · by_cases hij : i = j
    · exact Or.inl (by rw [hij])
    refine Or.inr ⟨_, _, ⟨_, rfl⟩, ⟨_, rfl⟩, fun x ⟨hx, hx'⟩ => ?_⟩
    by_contra hxM
    have key : ∀ l, x ∈ closure (Subtype.val '' T₁.edgeSet l) →
        (⟨x, hxM⟩ : {x : K // x ∉ (↑M : Set K)}) ∈ T₁.edgeSet l := fun l hl =>
      (mem_closure_image_val_iff (T₁.isClosed_edgeSet l) _).1 hl
    exact Set.disjoint_left.1 (T₁.edgeSet_disjoint hij) (key i hx) (key j hx')

end MarkedSurface

namespace MarkedSurface

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] [T2Space K]
  [CompactSpace K] {M : Finset K} {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → {x : K // x ∉ (↑M : Set K)}} {cusp : C → Filter E}

/-- A triangulation of the complement of the marked points is, edge by edge up to isotopy, a
triangulation on the Farey set, reached by flips from the given one. -/
theorem exists_isotopic_edgeSet (T : FareySet.IdealTriangulation G p cusp ι) {g₀ n : ℕ}
    (hS : Surface.IsOfType {x : K // x ∉ (↑M : Set K)} g₀ 0 M.card) {ι' : Type*}
    (T₁ : Surface.IdealTriangulation {x : K // x ∉ (↑M : Set K)} (Fin n) ι') :
    ∃ (U : FareySet.IdealTriangulation G p cusp ι) (m : ℕ)
      (U₀ : Surface.IdealTriangulation {x : K // x ∉ (↑M : Set K)} (Fin m) ι)
      (π : C × C × C → Fin m × Fin 3) (σ : ι ≃ ι'),
      Relation.ReflTransGen (fun U U' => ∃ i, FareySet.IdealTriangulation.IsFlip U U' i) T U ∧
      FareySet.IdealTriangulation.IsCornerMap G U.label U₀.side π ∧
      FareySet.HasFaceLifts p cusp U.label U₀ π ∧
      ∀ i, ∃ h : {x : K // x ∉ (↑M : Set K)} ≃ₜ {x : K // x ∉ (↑M : Set K)},
        h.IsotopicB (Homeomorph.refl _) ∧ h '' U₀.edgeSet i = T₁.edgeSet (σ i) := by
  have := T.isFareyAction
  obtain ⟨a, hainj, hacomp, harep⟩ := exists_arcs_of_idealTriangulation hS T₁
  obtain ⟨U, hU, hsub⟩ := T.exists_subset_arcs (X := range fun i => arcOrbit T (a i)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact (compatible_arcOrbit_iff T _ _).2 (hacomp i j))
  -- the edge of `U` with the orbit of each arc
  have hedge : ∀ i, ∃ (s : Sym2 C) (hi : FareySet.IsInnerPair s)
      (hs : FareySet.IsSimplePair G s) (l : ι),
      arcOrbit T (a i) = FareySet.ArcOrbit.mk s hi hs ∧ U.label s = some l := by
    intro i
    obtain ⟨s, hi, hs, e⟩ := (arcOrbit T (a i)).exists_mk
    obtain ⟨l, hl⟩ := U.isEdge_iff_exists.mp
      ((U.mk_mem_arcs_iff (hi := hi) (hs := hs)).mp (e ▸ hsub ⟨i, rfl⟩))
    exact ⟨s, hi, hs, l, e.symm, hl⟩
  choose s hin hsim l hl hsl using hedge
  have hlinj : Function.Injective l := fun i j hij => by
    obtain ⟨g, hg⟩ := U.exists_smul_eq (s i) (s j) (l i) (hsl i) (hij ▸ hsl j)
    exact hainj (arcOrbit_injective T ((hl i).trans
      ((FareySet.ArcOrbit.mk_eq_mk_iff.2 ⟨g, hg⟩).trans (hl j).symm)))
  have : Finite ι := T.finite_index
  have hlb : Function.Bijective l := hlinj.bijective_of_nat_card_le (by
    have h1 := T.card_edges_add_six_of_isOfType hS
    have h2 := T₁.card_edges_add_six_of_isOfType hS
    omega)
  obtain ⟨m, U₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
  refine ⟨U, m, U₀, π, (Equiv.ofBijective l hlb).symm, hU, hπ, hL, fun i => ?_⟩
  obtain ⟨i', rfl⟩ := hlb.2 i
  rw [Equiv.ofBijective_symm_apply_apply]
  obtain ⟨hA, eA⟩ := harep i'
  obtain ⟨hB, eB⟩ := isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL (hl i') (hsl i')
  exact (ambientIsotopic_closure_iff (U₀.isClosed_edgeSet _) (T₁.isClosed_edgeSet _)).1
    (Arc.mk_eq_mk_iff.1 (eB.trans eA.symm))

end MarkedSurface

section PuncturedSurface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g k : ℕ}
  {F ι' : Type*}

/-- A punctured surface is the complement of a finite set of marked points of a compact surface
charted over the half-plane. -/
theorem Surface.IsPuncturedSurface.exists_homeomorph_compl (hS : IsPuncturedSurface j g k) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) Sbar) (_ : T2Space Sbar) (_ : CompactSpace Sbar)
      (M : Finset Sbar) (_ : S ≃ₜ {x : Sbar // x ∉ (↑M : Set Sbar)}),
      IsOfType {x : Sbar // x ∉ (↑M : Set Sbar)} g 0 M.card := by
  obtain ⟨hc⟩ := hS.1.nonempty_chartedSpace
  have hset : range j = {x : Sbar | x ∉ (↑hS.2.2.1.toFinset : Set Sbar)} := Set.ext fun x => by
    rw [Set.mem_ofPred_eq, Set.Finite.coe_toFinset, Set.notMem_compl_iff]
  let e := hS.2.1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hset)
  have hM : hS.2.2.1.toFinset.card = k := (Set.ncard_eq_toFinset_card _ _).symm.trans hS.2.2.2
  exact ⟨hc, hS.1.t2Space, hS.1.compactSpace, _, e, hM.symm ▸ hS.isOfType.of_homeomorph e⟩

/-- Conjugation by a homeomorphism keeps isotopy to the identity. -/
theorem Homeomorph.IsotopicB.conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {h : Y ≃ₜ Y} (hh : h.IsotopicB (Homeomorph.refl Y)) (e : X ≃ₜ Y) :
    ((e.trans h).trans e.symm).IsotopicB (Homeomorph.refl X) := by
  have := ((Homeomorph.IsotopicB.refl e).trans_homeomorph hh).trans_homeomorph
    (Homeomorph.IsotopicB.refl e.symm)
  convert this using 1
  exact Homeomorph.ext fun x => (e.symm_apply_apply x).symm

/-- **Different edges of an ideal triangulation of a punctured surface are not isotopic.** -/
theorem Surface.IdealTriangulation.eq_of_isotopic_edgeSet (hS : IsPuncturedSurface j g k)
    (T₁ : IdealTriangulation S F ι') {i i' : ι'}
    (h : ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧ h '' T₁.edgeSet i = T₁.edgeSet i') :
    i = i' := by
  obtain ⟨_, _, _, M, e, hS'⟩ := hS.exists_homeomorph_compl
  have := T₁.finite_faces
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨a, hainj, -, harep⟩ := MarkedSurface.exists_arcs_of_idealTriangulation hS'
    ((T₁.reindexBoth ε.symm (Equiv.refl ι')).congr e)
  obtain ⟨h, hh, him⟩ := h
  obtain ⟨hA, eA⟩ := harep i
  obtain ⟨hB, eB⟩ := harep i'
  refine hainj ((eA.symm.trans (Quot.sound ?_)).trans eB)
  refine (MarkedSurface.ambientIsotopic_closure_iff
    (IdealTriangulation.isClosed_edgeSet _ _) (IdealTriangulation.isClosed_edgeSet _ _)).2
    ⟨(e.symm.trans h).trans e, hh.conj e.symm, ?_⟩
  simp only [IdealTriangulation.congr_edgeSet, IdealTriangulation.reindexBoth_edgeSet,
    Equiv.refl_apply, ← him, Set.image_image, Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]

variable {E : Type*} [TopologicalSpace E] {G C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  {ι : Type*}

/-- **Every ideal triangulation of a punctured surface is, edge by edge up to isotopy, a
triangulation on the given Farey set.** -/
theorem FareySet.IdealTriangulation.exists_isotopic_edgeSet
    (T : FareySet.IdealTriangulation G p cusp ι) (hS : Surface.IsPuncturedSurface j g k)
    (T₁ : Surface.IdealTriangulation S F ι') :
    ∃ (U : FareySet.IdealTriangulation G p cusp ι) (m : ℕ)
      (U₀ : Surface.IdealTriangulation S (Fin m) ι) (π : C × C × C → Fin m × Fin 3) (σ : ι ≃ ι'),
      IsCornerMap G U.label U₀.side π ∧ HasFaceLifts p cusp U.label U₀ π ∧
      ∀ i, ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧
        h '' U₀.edgeSet i = T₁.edgeSet (σ i) := by
  obtain ⟨_, _, _, M, e, hS'⟩ := hS.exists_homeomorph_compl
  have := T₁.finite_faces
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  obtain ⟨U, m, U₀, π, σ, -, hπ, hL, hiso⟩ := MarkedSurface.exists_isotopic_edgeSet
    (T.congrSurface e) hS' ((T₁.reindexBoth ε.symm (Equiv.refl ι')).congr e)
  have hL' := hasFaceLifts_congr hL e.symm
  simp only [Homeomorph.symm_apply_apply] at hL'
  refine ⟨{ T with
    label := U.label
    label_smul := U.label_smul
    exists_smul_eq := U.exists_smul_eq
    exists_label_eq := U.exists_label_eq
    label_eq_none_of_isDiag := U.label_eq_none_of_isDiag
    not_crosses := U.not_crosses
    finite_crosses := U.finite_crosses
    exists_crosses := U.exists_crosses
    exists_surface := ⟨m, U₀.congr e.symm, π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff, hL'⟩ },
    m, U₀.congr e.symm, π, σ, ⟨hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩, hL', fun i => ?_⟩
  obtain ⟨h, hh, him⟩ := hiso i
  refine ⟨(e.trans h).trans e.symm, hh.conj e, ?_⟩
  rw [Surface.IdealTriangulation.congr_edgeSet, Surface.IdealTriangulation.reindexBoth_edgeSet,
    Equiv.refl_apply] at him
  simp only [Surface.IdealTriangulation.congr_edgeSet, Set.image_image, Homeomorph.trans_apply,
    Homeomorph.apply_symm_apply]
  rw [← Set.image_image e.symm h, him, Set.image_image]
  simp only [Homeomorph.symm_apply_apply, Set.image_id']

end PuncturedSurface
