/-
Data for nearly symmetric structures carried to a capped balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.Sutured.CappedDiagram.Basic

/-!
# Data of a balanced diagram on its capped surface

Let the data `T` of a balanced diagram be standard at the tuples with a point outside the compact
set `K`.  On the surface capped off around `K` the marked points are the moved ones and the
basepoint; the open set consists of the moved tuples of the old one and of the tuples with a point
outside the image of `K`; the metric agrees with the old one on `K`.

## Main results

* `Sutured.BalancedDiagram.Capping.disjoint_closure_nearDiagonal`
* `Sutured.BalancedDiagram.Capping.meetsEveryRegion_marked`
* `Sutured.BalancedDiagram.Capping.isNearlySymmetric_capped`
-/

noncomputable section

open Set Filter Topology Function SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

namespace Sutured.BalancedDiagram.Capping

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} (C : D.Capping K)

instance : Nonempty C.Closed := ⟨C.base⟩

/-- The map into the closed surface is biholomorphic onto its image. -/
theorem contMDiffOn_omega :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω C.map C.map.source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω C.map.symm C.map.target :=
  ⟨StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn C.map.open_source
      C.isCapOff.mdifferentiableOn,
    StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn C.map.open_target
      C.isCapOff.mdifferentiableOn_symm⟩

/-- The open set of the data on the closed surface: the moved tuples of the old one and the tuples
with a point outside the image of `K`. -/
def nearDiagonal (V : Set D.SymProduct) : Set (SymmetricProductSpace C.Closed D.size) :=
  FloerAnalysis.Stab.mapPoints D.size C.map ''
      ((FloerAnalysis.Stab.mapPoints D.size C.map).source ∩ V) ∪
    {x | ∀ a ∈ points x, a ∈ C.map '' K}ᶜ

/-- The marked points of the data on the closed surface. -/
def marked (B : Set D.Surface) : Set C.Closed :=
  insert C.base (C.map '' (B ∩ C.map.source))

theorem isClosed_image (hK : IsCompact K) : IsClosed (C.map '' K) :=
  (hK.image_of_continuousOn (C.map.continuousOn.mono C.subset_source)).isClosed

/-- A tuple with all points in `K` is carried to one with all points in its image. -/
theorem mapPoints_mem_iff {x : D.SymProduct}
    (hx : x ∈ (FloerAnalysis.Stab.mapPoints D.size C.map).source) :
    (∀ a ∈ points (FloerAnalysis.Stab.mapPoints D.size C.map x), a ∈ C.map '' K) ↔
      ∀ a ∈ points x, a ∈ K := by
  change (∀ a ∈ points (SymmetricProductSpace.map C.map x), a ∈ C.map '' K) ↔ _
  simp only [points_map, Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun a ha => ⟨fun ⟨b, hb, hba⟩ =>
    C.map.injOn (C.subset_source hb) (hx a ha) hba ▸ hb, fun h => mem_image_of_mem _ h⟩

/-- An old tuple is in the new open set exactly when it was in the old one. -/
theorem mapPoints_mem_nearDiagonal_iff {V : Set D.SymProduct}
    (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ V) {x : D.SymProduct}
    (hx : x ∈ (FloerAnalysis.Stab.mapPoints D.size C.map).source) :
    FloerAnalysis.Stab.mapPoints D.size C.map x ∈ C.nearDiagonal V ↔ x ∈ V := by
  refine ⟨?_, fun h => Or.inl ⟨x, ⟨hx, h⟩, rfl⟩⟩
  rintro (⟨y, ⟨hy, hyV⟩, he⟩ | h)
  · exact (FloerAnalysis.Stab.mapPoints D.size C.map).injOn hy hx he ▸ hyV
  · rw [mem_compl_iff, mem_ofPred_eq, C.mapPoints_mem_iff hx] at h
    push Not at h
    exact hVK x h

theorem isOpen_nearDiagonal (hK : IsCompact K) {V : Set D.SymProduct} (hV : IsOpen V) :
    IsOpen (C.nearDiagonal V) := by
  refine ((FloerAnalysis.Stab.mapPoints D.size C.map).isOpen_image_source_inter hV).union ?_
  have h : {x : SymmetricProductSpace C.Closed D.size | ∀ a ∈ points x, a ∈ C.map '' K} =
      SymmetricProductSpace.mk '' univ.pi fun _ => C.map '' K := by
    ext x
    obtain ⟨p, rfl⟩ := mk_surjective x
    refine ⟨fun hp => ⟨p, fun k _ => hp _ (mem_points_mk.2 ⟨k, rfl⟩), rfl⟩, ?_⟩
    rintro ⟨q, hq, he⟩ a ha
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (he ▸ ha)
    exact hq k trivial
  rw [h]
  exact ((isCompact_univ_pi fun _ => (hK.image_of_continuousOn
    (C.map.continuousOn.mono C.subset_source))).image
      SymmetricProductSpace.mk.continuous).isClosed.isOpen_compl

/-- A tuple on the closed surface is old with all points in `K`, or lies in the new open set. -/
theorem exists_mapPoints_eq_or_mem (V : Set D.SymProduct)
    (x : SymmetricProductSpace C.Closed D.size) :
    x ∈ C.nearDiagonal V ∨ ∃ y ∈ (FloerAnalysis.Stab.mapPoints D.size C.map).source,
      (∀ a ∈ points y, a ∈ K) ∧ y ∉ V ∧ FloerAnalysis.Stab.mapPoints D.size C.map y = x := by
  by_cases hx : ∀ a ∈ points x, a ∈ C.map '' K
  · have ht : x ∈ (FloerAnalysis.Stab.mapPoints D.size C.map).target := fun a ha => by
      obtain ⟨b, hb, rfl⟩ := hx a ha
      exact C.map.map_source (C.subset_source hb)
    set y := (FloerAnalysis.Stab.mapPoints D.size C.map).symm x
    have hys := (FloerAnalysis.Stab.mapPoints D.size C.map).map_target ht
    have hyx : FloerAnalysis.Stab.mapPoints D.size C.map y = x :=
      (FloerAnalysis.Stab.mapPoints D.size C.map).right_inv ht
    by_cases hyV : y ∈ V
    · exact Or.inl (Or.inl ⟨y, ⟨hys, hyV⟩, hyx⟩)
    · exact Or.inr ⟨y, hys, (C.mapPoints_mem_iff hys).1 (by rwa [hyx]), hyV, hyx⟩
  · exact Or.inl (Or.inr hx)

/-- The new open set holds the diagonal. -/
theorem diagonal_subset_nearDiagonal {V : Set D.SymProduct}
    (hV : SymmetricProductSpace.mk '' {p : Fin D.size → D.Surface | ¬ Injective p} ⊆ V) :
    SymmetricProductSpace.mk '' {p : Fin D.size → C.Closed | ¬ Injective p} ⊆
      C.nearDiagonal V := by
  rintro _ ⟨p, hp, rfl⟩
  refine (C.exists_mapPoints_eq_or_mem V _).resolve_right ?_
  rintro ⟨y, hys, -, hyV, he⟩
  obtain ⟨q, rfl⟩ := mk_surjective y
  change SymmetricProductSpace.map C.map (SymmetricProductSpace.mk q) = _ at he
  rw [map_mk] at he
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff _ _).1 he
  refine hp (Injective.comp ?_ σ.injective)
  intro i j hij
  by_contra hne
  refine hyV (hV ⟨q, fun hq => hne ?_, rfl⟩)
  have hs : ∀ k, q k ∈ C.map.source := fun k => hys _ (mem_points_mk.2 ⟨k, rfl⟩)
  exact hq (C.map.injOn (hs i) (hs j) hij)

/-- The new open set holds the divisors of the new marked points. -/
theorem divisor_subset_nearDiagonal {V : Set D.SymProduct} {B : Set D.Surface}
    (hB : SymmetricProductSpace.mk '' {p : Fin D.size → D.Surface | ∃ k, p k ∈ B} ⊆ V) :
    SymmetricProductSpace.mk '' {p : Fin D.size → C.Closed | ∃ k, p k ∈ C.marked B} ⊆
      C.nearDiagonal V := by
  rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
  refine (C.exists_mapPoints_eq_or_mem V _).resolve_right ?_
  rintro ⟨y, hys, -, hyV, he⟩
  have hmem : p k ∈ points (SymmetricProductSpace.map C.map y) := by
    rw [show SymmetricProductSpace.map C.map y = _ from he]
    exact mem_points_mk.2 ⟨k, rfl⟩
  rw [points_map, Multiset.mem_map] at hmem
  obtain ⟨a, ha, hak⟩ := hmem
  rcases hk with hk | ⟨z, ⟨hzB, hzs⟩, hz⟩
  · exact C.base_notMem (hk ▸ hak ▸ C.map.map_source (hys a ha))
  · have haz : a = z := C.map.injOn (hys a ha) hzs (hak.trans hz.symm)
    obtain ⟨q, rfl⟩ := mk_surjective y
    obtain ⟨j, hj⟩ := mem_points_mk.1 ha
    exact hyV (hB ⟨q, ⟨j, by rw [hj, haz]; exact hzB⟩, rfl⟩)

/-- The closure of the new open set misses the torus of moved circles. -/
theorem disjoint_closure_torus {V : Set D.SymProduct}
    (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ V)
    {c : Fin D.size → Circle → D.Surface}
    (hc : ∀ i, range (c i) ⊆ C.map.source) (hd : Disjoint (closure V) (torus (range ∘ c))) :
    Disjoint (closure (C.nearDiagonal V)) (torus (range ∘ fun i => C.map ∘ c i)) := by
  set e := FloerAnalysis.Stab.mapPoints D.size C.map
  refine disjoint_right.2 ?_
  rintro _ ⟨p, hp, rfl⟩ hcl
  choose s hs using hp
  set q : Fin D.size → D.Surface := fun k => c k (s k)
  have hqs : SymmetricProductSpace.mk q ∈ e.source := fun a ha => by
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact hc k (mem_range_self _)
  have hqV : SymmetricProductSpace.mk q ∉ closure V := fun h =>
    disjoint_left.1 hd h ⟨q, fun k => mem_range_self _, rfl⟩
  have he : e (SymmetricProductSpace.mk q) = SymmetricProductSpace.mk p := by
    change SymmetricProductSpace.map C.map _ = _
    rw [map_mk]
    exact congrArg _ (funext hs)
  have ho : IsOpen (e '' (e.source ∩ (closure V)ᶜ)) :=
    e.isOpen_image_source_inter isClosed_closure.isOpen_compl
  obtain ⟨_, ⟨y, ⟨hys, hyV⟩, rfl⟩, hy⟩ :=
    mem_closure_iff.1 hcl _ ho ⟨_, ⟨hqs, hqV⟩, he⟩
  exact hyV (subset_closure ((C.mapPoints_mem_nearDiagonal_iff hVK hys).1 hy))

/-- The closure of the new open set misses both new tori. -/
theorem disjoint_closure_nearDiagonal {V : Set D.SymProduct}
    (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ V)
    (hd : Disjoint (closure V) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    Disjoint (closure (C.nearDiagonal V))
      (torus (range ∘ C.lower) ∪ torus (range ∘ C.upper)) :=
  disjoint_union_right.2 ⟨C.disjoint_closure_torus hVK C.lower_mem_source
      (hd.mono_right subset_union_left),
    C.disjoint_closure_torus hVK C.upper_mem_source (hd.mono_right subset_union_right)⟩

/-- The new marked points lie off the moved circles. -/
theorem disjoint_marked {B : Set D.Surface}
    (hB : Disjoint B (⋃ k, range (D.lower k) ∪ range (D.upper k))) :
    Disjoint (C.marked B) (⋃ k, (range ∘ C.lower) k ∪ (range ∘ C.upper) k) := by
  refine disjoint_left.2 ?_
  rintro _ (rfl | ⟨z, ⟨hzB, hzs⟩, rfl⟩) h <;> simp only [mem_iUnion, mem_union] at h
  · refine C.base_notMem_circles ?_
    simpa only [mem_union, mem_iUnion, exists_or, Function.comp_apply] using h
  · obtain ⟨k, ⟨s, hs⟩ | ⟨s, hs⟩⟩ := h <;> refine disjoint_left.1 hB hzB (mem_iUnion.2 ⟨k, ?_⟩)
    · exact Or.inl ⟨s, C.map.injOn (C.lower_mem_source k (mem_range_self s)) hzs hs⟩
    · exact Or.inr ⟨s, C.map.injOn (C.upper_mem_source k (mem_range_self s)) hzs hs⟩

/-- Marked points in every region give such points on the closed surface. -/
theorem meetsEveryRegion_marked {B : Set D.Surface}
    (hB : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) B) :
    MeetsEveryRegion (range ∘ C.lower) (range ∘ C.upper) (C.marked B) := by
  set U := ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k
  set U' := ⋃ k, (range ∘ C.lower) k ∪ (range ∘ C.upper) k
  have hUs : U ⊆ C.map.source :=
    iUnion_subset fun k => union_subset (C.lower_mem_source k) (C.upper_mem_source k)
  have hU' : U' = C.map '' U := by
    simp [U, U', lower, upper, range_comp, image_iUnion, image_union]
  intro y hy
  by_cases hb : C.base ∈ connectedComponentIn U'ᶜ y
  · exact ⟨C.base, mem_insert _ _, hb⟩
  set R' := connectedComponentIn U'ᶜ y
  have hcap : C.map.targetᶜ ⊆ U'ᶜ := by
    rw [hU']
    exact compl_subset_compl.2 (image_subset_iff.2 fun q hq => C.map.map_source (hUs hq))
  have hRt : R' ⊆ C.map.target := fun z hz => not_not.1 fun hzt => hb (by
    show C.base ∈ connectedComponentIn U'ᶜ y
    rw [connectedComponentIn_eq hz]
    exact C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn hzt hcap
      C.base_notMem)
  have hyt := hRt (mem_connectedComponentIn hy)
  set p := C.map.symm y
  have hps := C.map.map_target hyt
  have hpy : C.map p = y := C.map.right_inv hyt
  have hpU : p ∉ U := fun h => hy (by
    show y ∈ U'
    rw [hU']
    exact ⟨p, h, hpy⟩)
  obtain ⟨z, hzB, hz⟩ := hB p hpU
  have hRc : IsClosed (C.map '' U) := by
    refine (IsCompact.image_of_continuousOn ?_ (C.map.continuousOn.mono hUs)).isClosed
    exact D.isCompact_circles
  have key : connectedComponentIn Uᶜ p ⊆ C.map.source ∩ C.map ⁻¹' R' := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
      (C.map.continuousOn.isOpen_inter_preimage C.map.open_source ?_) ⟨p, ?_, hps, ?_⟩ ?_
    · rw [← hU'] at hRc
      have : LocallyConnectedSpace C.Closed := ChartedSpace.locallyConnectedSpace ℂ C.Closed
      exact hRc.isOpen_compl.connectedComponentIn
    · exact mem_connectedComponentIn hpU
    · rw [mem_preimage, hpy]
      exact mem_connectedComponentIn hy
    rintro q ⟨hq, hqc⟩
    have hqU : q ∉ U := connectedComponentIn_subset _ _ hqc
    have := mem_closure_iff_ultrafilter.1 hq
    obtain ⟨u, hu, huq⟩ := this
    obtain ⟨w, -, huw⟩ := isCompact_univ.ultrafilter_le_nhds (u.map C.map) (by simp)
    have hwR : w ∈ closure R' :=
      mem_closure_iff_ultrafilter.2
        ⟨u.map C.map, Ultrafilter.mem_map.2 (mem_of_superset hu inter_subset_right), huw⟩
    have hwU : w ∈ U'ᶜ → w ∈ R' := fun h => by
      have hsub : closure R' ∩ U'ᶜ ⊆ R' := by
        refine IsPreconnected.subset_connectedComponentIn ?_ ⟨subset_closure ?_, hy⟩
          inter_subset_right
        · exact isPreconnected_connectedComponentIn.subset_closure
            (fun z hz => ⟨subset_closure hz, connectedComponentIn_subset _ _ hz⟩) inter_subset_left
        · exact mem_connectedComponentIn hy
      exact hsub ⟨hwR, h⟩
    by_cases hqs : q ∈ C.map.source
    · have hw : w = C.map q := tendsto_nhds_unique (f := C.map) (l := (u : Filter D.Surface))
        huw ((C.map.continuousAt hqs).tendsto.mono_left huq)
      refine ⟨hqs, ?_⟩
      rw [mem_preimage, ← hw]
      refine hwU fun hwU' => hqU ?_
      rw [hU', hw] at hwU'
      obtain ⟨x, hx, hxe⟩ := hwU'
      exact C.map.injOn (hUs hx) hqs hxe ▸ hx
    · exfalso
      have hwt : w ∉ C.map.target := fun hwt => by
        have h1 : Tendsto (C.map.symm ∘ C.map) u (𝓝 (C.map.symm w)) :=
          (C.map.continuousAt_symm hwt).tendsto.comp huw
        have h2 : Tendsto (C.map.symm ∘ C.map) u (𝓝 q) := by
          refine (tendsto_id'.2 huq).congr' ?_
          filter_upwards [hu] with x hx
          exact (C.map.left_inv hx.1).symm
        exact hqs ((tendsto_nhds_unique h1 h2) ▸ C.map.map_target hwt)
      exact hwt (hRt (hwU (hcap hwt)))
  exact ⟨C.map z, mem_insert_of_mem _ ⟨z, ⟨hzB, (key hz).1⟩, rfl⟩, (key hz).2⟩

/-- **Data of a balanced diagram give data on the closed surface**: the constant complex structure
is nearly symmetric for them. -/
theorem isNearlySymmetric_capped (hK : IsCompact K) {B : Set D.Surface} {V : Set D.SymProduct}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    [Nonempty D.Surface]
    {J : EndomorphismField 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    (hJ : IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) B V g J)
    (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ V)
    (hd : Disjoint (closure V) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    ∃ g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : C.Closed => TangentSpace 𝓘(ℝ, ℂ) p,
      (∀ x ∈ K, ∀ v w : ℂ, g'.inner (C.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map x v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) C.map x w) = g.inner x v w) ∧
      ∃ J', IsNearlySymmetric (range ∘ C.lower) (range ∘ C.upper) (C.marked B) (C.nearDiagonal V)
        g' J' := by
  obtain ⟨⟨hBf, hBd, hVo, hVdiag, hVdiv, -, hg⟩, -⟩ := hJ
  obtain ⟨g', hg', hgg'⟩ := FloerAnalysis.Stab.exists_hermitianMetric_agreeing C.map
    C.contMDiffOn_omega.1 C.contMDiffOn_omega.2 g hg hK C.subset_source
  refine ⟨g', hgg', _, ⟨((hBf.inter_of_left _).image _).insert _, C.disjoint_marked hBd,
    C.isOpen_nearDiagonal hK hVo, C.diagonal_subset_nearDiagonal hVdiag,
    C.divisor_subset_nearDiagonal hVdiv,
    (C.disjoint_closure_nearDiagonal hVK hd).mono_left subset_closure, hg'⟩,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I
      (C.diagonal_subset_nearDiagonal hVdiag) g'⟩

end Sutured.BalancedDiagram.Capping
