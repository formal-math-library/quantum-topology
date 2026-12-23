/-
Classes of a balanced diagram carried to a capping, with their domains and measures.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.IND.Pullback
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindingMap
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Lemmas.Sutured.Decomposition.SheetEuler
import Canon.Lemmas.SymmetricProduct.Orderings

/-!
# Classes carried to a closed surface

A Whitney disc of a balanced diagram whose points stay in the domain of a capping gives one on
the closed surface, with the same Maslov index and, on the image of the domain, the same
multiplicities; at the other points the multiplicity is zero.  A function on the surface that is
zero outside a compact part of the domain extends by zero, keeps the property of splitting along
circles there, and keeps its point measures.

## Main definitions and results

* `Sutured.BalancedDiagram.Capping.extend`: the extension by zero.
* `Sutured.BalancedDiagram.Capping.isSplit_extend`: it splits.
* `Sutured.BalancedDiagram.Capping.domain_image_eq`: the domain of the image of a disc.
* `Sutured.BalancedDiagram.Capping.exists_class_image`: the class on the closed surface.
* `Sutured.BalancedDiagram.Capping.pointMeasureAt_extend`: the point measures.
* `Sutured.BalancedDiagram.exists_compact_points`: the points of a disc are compact.
-/

noncomputable section

open Set Filter Metric Topology SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- The points of the tuples of a disc form a compact set. -/
theorem exists_compact_points (u : C(closedBall (0 : ℂ) 1, D.SymProduct)) :
    ∃ K : Set D.Surface, IsCompact K ∧ ∀ z, ∀ p ∈ points (u z), p ∈ K := by
  have : T2Space D.Surface := D.t2Space_surface
  have hproper : IsProperMap (SymmetricProductSpace.mk : (Fin D.size → D.Surface) → D.SymProduct) :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨SymmetricProductSpace.mk.continuous, isClosedMap_mk, fun s => by
      refine Set.Finite.isCompact ?_
      obtain ⟨p, rfl⟩ := mk_surjective s
      refine (finite_range fun σ : Equiv.Perm (Fin D.size) => p ∘ σ).subset fun q hq => ?_
      obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff p q).1 (Eq.symm hq)
      exact ⟨σ, hσ.symm⟩⟩
  set A := (SymmetricProductSpace.mk : (Fin D.size → D.Surface) → D.SymProduct) ⁻¹' range u
  have hA : IsCompact A := hproper.isCompact_preimage (isCompact_range u.continuous)
  refine ⟨⋃ k, (fun P : Fin D.size → D.Surface => P k) '' A,
    isCompact_iUnion fun k => hA.image (continuous_apply k), fun z p hp => ?_⟩
  obtain ⟨P, hP⟩ := mk_surjective (u z)
  obtain ⟨k, hk⟩ := mem_points_mk.1 (hP.symm ▸ hp)
  exact mem_iUnion.2 ⟨k, P, ⟨z, hP.symm⟩, hk⟩

namespace Capping

variable {K : Set D.Surface} (C : D.Capping K)

/-- A function on the surface, on the closed surface: zero outside the image of the domain. -/
def extend (f : D.Surface → ℤ) : C.Closed → ℤ :=
  C.map.target.indicator (f ∘ C.map.symm)

/-- The extension at the image of a point. -/
theorem extend_map (f : D.Surface → ℤ) {p : D.Surface} (hp : p ∈ C.map.source) :
    C.extend f (C.map p) = f p := by
  simp [extend, C.map.map_source hp, C.map.left_inv hp]

/-- The extension is zero outside the image of the domain. -/
theorem extend_of_notMem (f : D.Surface → ℤ) {y : C.Closed} (hy : y ∉ C.map.target) :
    C.extend f y = 0 :=
  indicator_of_notMem hy _

/-- **The extension of a split function splits**, when it is zero outside a compact part of the
domain. -/
theorem isSplit_extend {f : D.Surface → ℤ} {A B L : Set D.Surface} (hA : A ⊆ C.map.source)
    (hB : B ⊆ C.map.source) (hL : IsCompact L) (hLs : L ⊆ C.map.source)
    (hf : ∀ p ∉ L, f p = 0) (h : IsSplit A B f) :
    IsSplit (C.map '' A) (C.map '' B) (C.extend f) := by
  intro y
  by_cases hy : y ∈ C.map.target
  · obtain ⟨U, hU, hyU, f₁, f₂, hf₁, hf₂, hsum⟩ := h (C.map.symm y)
    have hmem : ∀ {V : Set D.Surface}, V ⊆ C.map.source → ∀ {z}, z ∈ C.map.target →
        (z ∈ C.map '' V ↔ C.map.symm z ∈ V) := by
      intro V hV z hz
      refine ⟨?_, fun hm => ⟨_, hm, C.map.right_inv hz⟩⟩
      rintro ⟨p, hp, rfl⟩
      rwa [C.map.left_inv (hV hp)]
    refine ⟨C.map.target ∩ C.map.symm ⁻¹' U,
      C.map.continuousOn_symm.isOpen_inter_preimage C.map.open_target hU, ⟨hy, hyU⟩,
      f₁ ∘ C.map.symm, f₂ ∘ C.map.symm, ?_, ?_, fun z hz => ?_⟩
    · exact hf₁.comp (C.map.continuousOn_symm.mono fun z hz => hz.1.1) fun z hz =>
        ⟨hz.1.2, fun h' => hz.2 ((hmem hA hz.1.1).2 h')⟩
    · exact hf₂.comp (C.map.continuousOn_symm.mono fun z hz => hz.1.1) fun z hz =>
        ⟨hz.1.2, fun h' => hz.2 ((hmem hB hz.1.1).2 h')⟩
    · rw [extend, indicator_of_mem hz.1.1]
      exact hsum _ ⟨hz.1.2, fun h' => hz.2 (h'.imp (hmem hA hz.1.1).2 (hmem hB hz.1.1).2)⟩
  · have hLc : IsClosed (C.map '' L) :=
      (hL.image_of_continuousOn (C.map.continuousOn.mono hLs)).isClosed
    refine ⟨(C.map '' L)ᶜ, hLc.isOpen_compl,
      fun ⟨p, hp, he⟩ => hy (he ▸ C.map.map_source (hLs hp)), 0, 0, continuousOn_const,
      continuousOn_const, fun z hz => ?_⟩
    by_cases hzt : z ∈ C.map.target
    · rw [extend, indicator_of_mem hzt]
      simpa using hf _ fun hm => hz.1 ⟨_, hm, C.map.right_inv hzt⟩
    · simp [C.extend_of_notMem f hzt]

/-- The sheet of the capping carries the circles. -/
theorem carriesCurves : Sheet.CarriesCurves C.map (range ∘ C.lower) (range ∘ C.upper)
    (range ∘ D.lower) (range ∘ D.upper) := by
  have key : ∀ {c : Fin D.size → Circle → D.Surface}, (∀ i, range (c i) ⊆ C.map.source) →
      ∀ q ∈ C.map.source, (q ∈ curveUnion (range ∘ c) ↔
        C.map q ∈ curveUnion (range ∘ fun i => C.map ∘ c i)) := fun {c} hc q hq => by
    simp only [curveUnion, mem_iUnion, Function.comp_apply, range_comp]
    refine ⟨fun ⟨i, hi⟩ => ⟨i, mem_image_of_mem _ hi⟩, ?_⟩
    rintro ⟨i, p, hp, he⟩
    exact ⟨i, C.map.injOn (hc i hp) hq he ▸ hp⟩
  exact ⟨key C.lower_mem_source, key C.upper_mem_source⟩

variable [Nonempty D.Surface]

omit [Nonempty D.Surface] in
/-- **The point measure of an extension** at the image of a point is that of the function. -/
theorem pointMeasureAt_extend {f : D.Surface → ℤ}
    (hf : ∀ x ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) x, f y = f x)
    (hf' : ∀ x ∈ offCurves (range ∘ C.lower) (range ∘ C.upper),
      ∀ y ∈ connectedComponentIn (offCurves (range ∘ C.lower) (range ∘ C.upper)) x,
        C.extend f y = C.extend f x) {p : D.Surface} (hp : p ∈ C.map.source) :
    pointMeasureAt (range ∘ C.lower) (range ∘ C.upper) (C.extend f) (C.map p) =
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p := by
  by_cases hc : IsCrossing (range ∘ D.lower) (range ∘ D.upper) p
  · have hc' := Sheet.isCrossing_apply C.carriesCurves hp hc
    obtain ⟨c, r, hr, hr1, hch, hsym⟩ := Sheet.exists_chart C.carriesCurves hp
      (Classical.choose_spec hc')
    obtain ⟨e₁, e₂, h₁, h₂, hflip⟩ :=
      CornerChart.exists_quarterFlip hf (Classical.choose_spec hc) hch
    have hval : ∀ j, f (quadrantPoint c j) = C.extend f (quadrantPoint (crossingChart hc') j) := by
      intro j
      have hm := CornerChart.middle_mem_sector j
      obtain ⟨hs, he⟩ := hsym _ (Manifold3.sector_subset_ball j hm)
      have h' := CornerChart.apply_eq_quadrantPoint hf' (Classical.choose_spec hc')
        (Manifold3.smul_mem_sector hm hr hr1)
      exact ((C.extend_map f hs).symm.trans (congrArg (C.extend f) he)).trans h' 
    rw [pointMeasureAt, pointMeasureAt, dif_pos hc, dif_pos hc']
    congr 1
    refine (Fintype.sum_bijective _ (IND.involutive_quarterFlip h₁ h₂).bijective _ _ fun j => ?_).symm
    exact congrArg Int.cast ((hflip j).trans (hval _))
  · rw [pointMeasureAt, pointMeasureAt, dif_neg hc, dif_neg]
    rintro ⟨c, hc'⟩
    obtain ⟨c', -, -, -, hch, -⟩ := Sheet.exists_chart C.carriesCurves hp hc'
    exact hc ⟨c', hch⟩

/-- **The domain of the image of a disc** with all points in the domain is the extension of that
of the disc. -/
theorem domain_image_eq {x y : D.SymProduct} {x' y' : SymmetricProductSpace C.Closed D.size}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace C.Closed D.size)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u)
    (hus : ∀ z, ∀ p ∈ points (u z), p ∈ C.map.source)
    (hv : ∀ z, v z = Stab.mapPoints D.size C.map (u z))
    (hu' : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) x' y' v)
    {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) f)
    {g : C.Closed → ℤ}
    (hg : IsDomain (range ∘ C.lower) (range ∘ C.upper) (Quot.mk _ ⟨v, hu'⟩) g)
    {q : C.Closed} (hq : q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper)) :
    g q = C.extend f q := by
  classical
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  set e := Stab.mapPoints D.size C.map
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hq
  by_cases hqt : q ∈ C.map.target
  swap
  · rw [C.extend_of_notMem f hqt]
    refine ((hg q hq 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hu' fun z hz => ?_)).symm
    rw [hv] at hz
    exact hqt ((e.map_source (hus z)) q hz)
  set p := C.map.symm q
  have hp : p ∈ C.map.source := C.map.map_target hqt
  have hpq : C.map p = q := C.map.right_inv hqt
  have hpo : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (Sheet.mem_offCurves_iff C.carriesCurves hp).2 (hpq.symm ▸ hq)
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hpo
  rw [show C.extend f q = f p by rw [← hpq]; exact C.extend_map f hp]
  -- the disc in the open subsurface
  set T : TopologicalSpace.Opens D.Surface := ⟨C.map.source, C.map.open_source⟩
  have hT : Nonempty T := ⟨⟨p, hp⟩⟩
  set v₀ := T.openPartialHomeomorphSubtypeCoe hT
  have hv₀ : v₀.target = C.map.source := by simp [v₀, T]
  set F₀ := Stab.mapPoints D.size v₀
  have hsrc : ∀ z, u z ∈ F₀.target := fun z a ha => hv₀.symm ▸ hus z a ha
  let u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace T D.size) :=
    ⟨fun z => F₀.symm (u z), F₀.continuousOn_symm.comp_continuous u.continuous hsrc⟩
  let F₁ : C(SymmetricProductSpace T D.size, D.SymProduct) :=
    ⟨SymmetricProductSpace.map Subtype.val,
      (continuousOn_map isOpen_univ continuous_subtype_val.continuousOn).comp_continuous
        continuous_id fun _ _ _ => mem_univ _⟩
  have hmc : Continuous (C.map ∘ (Subtype.val : T → D.Surface)) :=
    C.map.continuousOn.comp_continuous continuous_subtype_val fun a => a.2
  let F₂ : C(SymmetricProductSpace T D.size, SymmetricProductSpace C.Closed D.size) :=
    ⟨SymmetricProductSpace.map (C.map ∘ Subtype.val),
      (continuousOn_map isOpen_univ hmc.continuousOn).comp_continuous
        continuous_id fun _ _ _ => mem_univ _⟩
  have h₁ : F₁.comp u₀ = u := ContinuousMap.ext fun z => F₀.right_inv (hsrc z)
  have h₂ : F₂.comp u₀ = v := ContinuousMap.ext fun z => by
    rw [hv z, ← h₁]
    exact SymmetricProductSpace.ext (by
      simp [F₂, F₁, e, u₀, Stab.mapPoints, points_map, Multiset.map_map])
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (⟨p, hp⟩ : T) ∉ points (u₀ z) := fun z hz hm => by
    have hmem : p ∈ points (u z) := by
      rw [← h₁]
      exact Multiset.mem_map_of_mem Subtype.val hm
    rcases le_total 0 (z : ℂ).re with hre | hre
    · obtain ⟨P, hP, he'⟩ := hu.2.2.1 z hz hre
      obtain ⟨k, hk⟩ := mem_points_mk.1 (he'.symm ▸ hmem)
      exact hpa k (hk ▸ hP k)
    · obtain ⟨P, hP, he'⟩ := hu.2.2.2 z hz hre
      obtain ⟨k, hk⟩ := mem_points_mk.1 (he'.symm ▸ hmem)
      exact hpb k (hk ▸ hP k)
  obtain ⟨n, hn⟩ := exists_hasWindingAt (w := (⟨p, hp⟩ : T)) (u := u₀) fun z hz P hP k hk => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine hbd ⟨z, hz'⟩ hz ?_
    rw [diskExtension, dif_pos hz'] at hP
    rw [← hP]
    exact mem_points_mk.2 ⟨k, hk⟩
  have hchart : ∀ a : T, chartAt ℂ (⟨p, hp⟩ : T) a = chartAt ℂ p a.1 := fun a => rfl
  have hn₁ := Stab.hasWindingAt_comp (f := (Subtype.val : T → D.Surface)) (F := F₁) (R := 0)
    (q := ⟨p, hp⟩) (q' := p) (fun s => by rw [zero_add]; exact points_map _ s)
    (Multiset.notMem_zero _) (fun a => ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩) continuous_subtype_val.continuousAt
    (Eventually.of_forall fun a => (hchart a).symm) hbd hn
  rw [h₁] at hn₁
  have hfp := hn₁.unique (hasWindingAt_of_isDomain hu hf hpa hpb)
  set φ : ℂ → ℂ := chartAt ℂ q ∘ C.map ∘ (chartAt ℂ p).symm
  have hps : p ∈ (C.map ≫ₕ chartAt ℂ q).source :=
    ⟨hp, show C.map p ∈ (chartAt ℂ q).source by rw [hpq]; exact mem_chart_source ℂ q⟩
  have hat : C.map ≫ₕ chartAt ℂ q ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface :=
    Stab.trans_chart_mem_maximalAtlas he hes (IsManifold.chart_mem_maximalAtlas _)
  have hd := (ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p) hat
    (mem_chart_source ℂ p) hps).hasDerivAt
  have hd0 := ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas p) hat
    (mem_chart_source ℂ p) hps
  have hn₂ := Stab.hasWindingAt_comp_of_hasFDerivAt (f := C.map ∘ (Subtype.val : T → D.Surface))
    (F := F₂) (R := 0) (q := ⟨p, hp⟩) (q' := q)
    (fun s => by rw [zero_add]; exact points_map _ s) (Multiset.notMem_zero _)
    (fun a => ⟨fun h => Subtype.ext (C.map.injOn a.2 hp (h.trans hpq.symm)),
      fun h => h ▸ hpq⟩) hmc.continuousAt (φ := φ)
    (hd.hasFDerivAt.restrictScalars ℝ) ?_ ?_ hbd hn
  · rw [h₂, hfp] at hn₂
    exact (hasWindingAt_of_isDomain hu' hg hqa hqb).unique hn₂
  · exact det_restrictScalars_pos _ (by simpa using hd0)
  · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with a ha'
    rw [hchart]
    simp [φ, (chartAt ℂ p).left_inv ha']


/-- **The class on the closed surface.**  A disc with all points in the domain gives a class of
the same Maslov index; its domain is the old one on the image of the domain and zero outside. -/
theorem exists_class_image {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)
    (hus : ∀ z, ∀ p ∈ points (u z), p ∈ C.map.source) {μ : ℤ}
    (hμ : HasMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) x.1 y.1 u μ)
    {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1) f) :
    ∃ (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
        (C.generatorEquiv x).1 (C.generatorEquiv y).1) (g : C.Closed → ℤ),
      IsMaslovIndex (range ∘ C.lower) (range ∘ C.upper) φ μ ∧
        IsDomain (range ∘ C.lower) (range ∘ C.upper) φ g ∧
        ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), g q = C.extend f q := by
  classical
  obtain ⟨he, hes⟩ := C.contMDiffOn_omega
  set e := Stab.mapPoints D.size C.map
  set c := (C.generatorEquiv x).1
  obtain ⟨⟨hla, -, -, -⟩, ⟨hua, -, -, -⟩⟩ := C.torus_facts
  set v := Stab.pushDisk C.map c u
  have hv : ∀ z, v z = e (u z) := fun z => Stab.pushDisk_apply hus z
  have hu' : IsWhitneyDisk (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1 v :=
    ⟨fun z hz => (hv z).trans (congrArg e (hu.1 z hz)),
      fun z hz => (hv z).trans (congrArg e (hu.2.1 z hz)),
      fun z hz hre => hv z ▸ hla (hu.2.2.1 z hz hre),
      fun z hz hre => hv z ▸ hua (hu.2.2.2 z hz hre)⟩
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨v, hu'⟩ :
    WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x).1 (C.generatorEquiv y).1)
  exact ⟨_, g, ⟨v, hu', rfl, OneHandle.hasMaslovIndex_mapped he hes hus hv C.lower_mem_source
    C.upper_mem_source (fun k => by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩)
    (fun k => by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩) hμ⟩, hg,
    fun _ hq => C.domain_image_eq hu hus hv hu' hf hg hq⟩

end Capping

end Sutured.BalancedDiagram

end
