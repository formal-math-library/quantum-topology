/-
The sheets of a branched cover over a sphere.
-/
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Lemmas.TopManifold.SubtypeChart
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The sheets over a branch sphere

Let a finite group act on an open set `U` of a Hausdorff space with orbits the fibres of a map to
a compact space `P`, proper over the complement of a closed set `R` and with constant isotropy over
a flat sphere `S`.  Over `S` the map is a finite covering, so off the points over one point of `S`
the preimage of `S` consists of finitely many flat planes, each closed in the rest of `U`.

## Main results

* `FarTopology.CG.mem_closure_compl_of_hasFlatChartAt`: a flat set has dense complement.
* `FarTopology.CG.exists_branchSheets`: the points and the planes.
-/

open Set Function Topology TopManifold

noncomputable section

namespace FarTopology.CG

/-- Near a flat point the complement of a set of positive codimension is dense. -/
theorem mem_closure_compl_of_hasFlatChartAt {X : Type*} [TopologicalSpace X] {n k : ℕ}
    (hk : k < n) {S : Set X} {x : X} (h : HasFlatChartAt n k S x) : x ∈ closure Sᶜ := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  refine mem_closure_iff.2 fun O hO hxO => ?_
  by_contra hne
  have hsub : ∀ y ∈ O, y ∈ S := fun y hy => not_not.1 fun hyS => hne ⟨y, hy, hyS⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨k, hk⟩ 1
  have hopen := Φ.isOpen_inter_preimage_symm hO
  have hc : Continuous fun c : ℝ => Φ x + c • v := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hc) 0
    ⟨by simpa using Φ.map_source hx, by simpa [Φ.left_inv hx] using hxO⟩
  have hpl : ∀ c : ℝ, |c| < ε → (Φ x) ⟨k, hk⟩ + c = 0 := fun c hc' => by
    have hm := hball (show c ∈ Metric.ball 0 ε by simpa using hc')
    have h2 := (mem_iff_of_image_source_inter_eq Φ hΦ (Φ.map_target hm.1)).1 (hsub _ hm.2)
    rw [Φ.right_inv hm.1] at h2
    simpa [v] using h2 ⟨k, hk⟩ le_rfl
  have h0 := hpl 0 (by simpa using hε)
  have h1 := hpl (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  linarith

variable {P Y H : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [TopologicalSpace Y]
  [T2Space Y] [Group H] [Finite H] [MulAction H Y] [ContinuousConstSMul H Y]

/-- **The points and the planes over a sphere.** -/
theorem exists_branchSheets {R S : Set P} (hR : IsClosed R) (hS : IsClosed S) (hRS : Disjoint S R)
    (hflatS : ∀ x ∈ S, HasFlatChartAt 4 2 S x) {U : Set Y}
    (hinv : ∀ c : H, ∀ y ∈ U, c • y ∈ U) (π : C(↥U, P)) (hπR : ∀ y, π y ∉ R)
    (hπG : ∀ (c : H) (y : ↥U) (h : c • (y : Y) ∈ U), π ⟨_, h⟩ = π y)
    (hfib : ∀ y y' : ↥U, π y = π y' → ∃ c : H, c • (y : Y) = y')
    (hproper : ∀ K : Set P, IsCompact K → K ⊆ Rᶜ → IsCompact (π ⁻¹' K))
    (hcover : (R ∪ S)ᶜ ⊆ range π)
    (hiso : ∀ (c : H) (y y' : ↥U), π y ∈ S → π y' ∈ S → c • (y : Y) = y → c • (y' : Y) = y')
    (t : H) (ht : ∀ y : ↥U, π y ∈ S → t • (y : Y) = y)
    (hflat : ∀ y : ↥U, π y ∈ S → HasFlatChartAt 4 2 (Subtype.val '' (π ⁻¹' S)) (y : Y))
    {s₀ : P} (hs₀ : s₀ ∈ S) {g : ℝ × ℝ → P} (hg : IsEmbedding g) (hgS : range g = S \ {s₀}) :
    ∃ (pts : Finset Y) (κ : Type) (_ : Fintype κ) (f : κ → ℝ × ℝ → Y),
      ↑pts ⊆ U ∧ (∀ x ∈ pts, t • x = x) ∧
      (∀ x ∈ pts, ∃ e : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ e.source) ∧
      (∀ i, IsEmbedding (f i)) ∧ (∀ i q, f i q ∈ U \ ↑pts) ∧
      (∀ i, closure (range (f i)) ∩ (U \ ↑pts) ⊆ range (f i)) ∧
      (∀ i q, HasFlatChartAt 4 2 (range (f i)) (f i q)) ∧
      Pairwise (Function.onFun Disjoint fun i => range (f i)) ∧
      (∀ i y, t • y ∈ range (f i) ↔ y ∈ range (f i)) ∧
      (U \ ↑pts) \ ⋃ i, range (f i) = Subtype.val '' (π ⁻¹' Sᶜ) := by
  classical
  -- the projection to the piece is open, closed and onto
  let π' : ↥U → ↥Rᶜ := fun y => ⟨π y, hπR y⟩
  have hπ'c : Continuous π' := π.continuous.subtype_mk _
  have : LocallyCompactSpace ↥Rᶜ := hR.isOpen_compl.locallyCompactSpace
  have hcl : IsClosedMap π' := (isProperMap_iff_isCompact_preimage.2 ⟨hπ'c, fun K hK => by
    have h := hproper _ (hK.image continuous_subtype_val) fun _ ⟨x, _, hx⟩ => hx ▸ x.2
    convert h using 1
    ext y
    exact ⟨fun hy => ⟨_, hy, rfl⟩, fun ⟨x, hx, he⟩ => by
      rwa [mem_preimage, show π' y = x from Subtype.ext he.symm]⟩⟩
    ).isClosedMap
  have hsurj : Surjective π' := fun x => by
    by_cases hx : (x : P) ∈ S
    · have hcls : x ∈ closure (Subtype.val ⁻¹' Sᶜ : Set ↥Rᶜ) := by
        rw [← hR.isOpen_compl.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
          continuous_subtype_val]
        exact mem_closure_compl_of_hasFlatChartAt (by norm_num) (hflatS x hx)
      have hsub : (Subtype.val ⁻¹' Sᶜ : Set ↥Rᶜ) ⊆ range π' := fun z hz => by
        obtain ⟨y, hy⟩ := hcover (show (z : P) ∈ (R ∪ S)ᶜ from fun h => h.elim z.2 hz)
        exact ⟨y, Subtype.ext hy⟩
      exact closure_minimal hsub hcl.isClosed_range hcls
    · obtain ⟨y, hy⟩ := hcover (show (x : P) ∈ (R ∪ S)ᶜ from fun h => h.elim x.2 hx)
      exact ⟨y, Subtype.ext hy⟩
  let φ : H → (↥U ≃ₜ ↥U) := fun c => (Homeomorph.smul c).subtype fun y =>
    ⟨hinv c y, fun h => by simpa using hinv c⁻¹ _ h⟩
  have hopen : IsOpenMap π' := fun O hO => by
    rw [← (hcl.isQuotientMap hπ'c hsurj).isOpen_preimage]
    have he : π' ⁻¹' (π' '' O) = ⋃ c : H, φ c '' O := by
      ext y
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨z, hz, hzy⟩
        obtain ⟨c, hc⟩ := hfib z y (congrArg Subtype.val hzy)
        exact ⟨c, z, hz, Subtype.ext hc⟩
      · rintro ⟨c, z, hz, rfl⟩
        exact ⟨z, hz, Subtype.ext (hπG c z _).symm⟩
    rw [he]
    exact isOpen_iUnion fun c => (φ c).isOpenMap O hO
  -- the covering over the sphere
  let πS : ↥(π ⁻¹' S) → ↥S := fun y => ⟨π y.1, y.2⟩
  have hπSc : Continuous πS := (π.continuous.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace ↥(π ⁻¹' S) :=
    isCompact_iff_compactSpace.1 (hproper S hS.isCompact hRS.subset_compl_right)
  have hπSo : IsOpenMap πS := fun O hO => by
    obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 (hopen O' hO')
    refine isOpen_induced_iff.2 ⟨V, hV, ?_⟩
    ext x
    have hxR : (x : P) ∈ Rᶜ := hRS.subset_compl_right x.2
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, hy, hyx⟩ := hVe.subset (show (⟨x, hxR⟩ : ↥Rᶜ) ∈ Subtype.val ⁻¹' V from hx)
      have hyx' : π y = x := congrArg Subtype.val hyx
      exact ⟨⟨y, show π y ∈ S from hyx' ▸ x.2⟩, hy, Subtype.ext hyx'⟩
    · rintro ⟨y, hy, rfl⟩
      exact hVe.symm.subset ⟨y.1, hy, rfl⟩
  have hπSl : IsLocalHomeomorph πS := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y => by
    have hsep : ∀ c : H, ∃ W : Set Y, IsOpen W ∧ (y.1 : Y) ∈ W ∧
        (c • (y.1 : Y) = y.1 ∨ ∀ z ∈ W, c • z ∉ W) := fun c => by
      by_cases hc : c • (y.1 : Y) = y.1
      · exact ⟨univ, isOpen_univ, trivial, Or.inl hc⟩
      · obtain ⟨W₁, W₂, h₁, h₂, hy₁, hy₂, hd⟩ := t2_separation hc
        exact ⟨(c • ·) ⁻¹' W₁ ∩ W₂, (h₁.preimage (continuous_const_smul c)).inter h₂, ⟨hy₁, hy₂⟩,
          Or.inr fun z hz hz' => disjoint_left.1 hd hz.1 hz'.2⟩
    choose W hWo hyW hW using hsep
    let N : Set ↥(π ⁻¹' S) := (fun z => (z.1 : Y)) ⁻¹' ⋂ c, W c
    have hN : IsOpen N := (isOpen_iInter_of_finite hWo).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
    refine ⟨N, hN.mem_nhds (mem_iInter.2 hyW), IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hπSc.comp continuous_subtype_val) (fun a b hab => ?_)
      (hπSo.comp hN.isOpenMap_subtype_val)⟩
    obtain ⟨c, hc⟩ := hfib a.1.1 b.1.1 (congrArg Subtype.val hab)
    have hfix : c • (y.1 : Y) = y.1 := (hW c).resolve_right fun h =>
      h _ (mem_iInter.1 a.2 c) (hc ▸ mem_iInter.1 b.2 c)
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    rw [← hc, hiso c y.1 a.1.1 y.2 a.1.2 hfix]
  have hfin : ∀ x : ↥S, (πS ⁻¹' {x}).Finite := fun x => by
    rcases (πS ⁻¹' {x}).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · simp [h]
    · refine Set.Finite.of_finite_image ((finite_range fun c : H => c • (a.1 : Y)).subset ?_)
        (f := fun z : ↥(π ⁻¹' S) => (z.1 : Y))
        (Subtype.val_injective.comp Subtype.val_injective).injOn
      rintro _ ⟨b, hb, rfl⟩
      exact hfib a.1 b.1 (congrArg Subtype.val (ha.trans hb.symm))
  have hcov : IsCoveringMap πS := isCoveringMap_iff_isCoveringMapOn_univ.2
    (hπSc.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => hfin x)
      hπSl.isLocalHomeomorphOn)
  -- the lifts of the plane
  have hgm : ∀ v, g v ∈ S ∧ g v ≠ s₀ := fun v => hgS.subset (mem_range_self v)
  let g' : C(ℝ × ℝ, ↥S) := ⟨fun v => ⟨g v, (hgm v).1⟩, hg.continuous.subtype_mk _⟩
  have hg' : IsOpenEmbedding g' := by
    refine ⟨hg.codRestrict _ _, ?_⟩
    convert (isClosed_singleton (x := (⟨s₀, hs₀⟩ : ↥S))).isOpen_compl using 1
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨v, rfl⟩ h
      exact (hgm v).2 (congrArg Subtype.val h)
    · obtain ⟨v, hv⟩ := hgS.superset ⟨x.2, fun h => hx (Subtype.ext h)⟩
      exact ⟨v, Subtype.ext hv⟩
  let κ := ↥(πS ⁻¹' {g' 0})
  choose F hF hFu using fun i : κ =>
    hcov.existsUnique_continuousMap_lifts g' 0 i.1 i.2
  have hFg : ∀ i v, πS (F i v) = g' v := fun i v => congrFun (hF i).2 v
  have hFsame : ∀ i j v w, F i v = F j w → i = j := fun i j v w h => by
    have hvw : v = w := hg'.injective (by rw [← hFg i v, ← hFg j w, h])
    have h' := hcov.eq_of_comp_eq (F i).continuous (F j).continuous
      ((hF i).2.trans (hF j).2.symm) v (hvw.symm ▸ h)
    refine Subtype.ext ?_
    rw [← (hF i).1, ← (hF j).1, h']
  have hFo : ∀ i, IsOpen (range (F i)) := fun i =>
    (IsLocalHomeomorph.of_comp (g := πS)
      (by rw [(hF i).2]; exact hg'.isLocalHomeomorph) hπSl (F i).continuous).isOpenMap.isOpen_range
  have hall : ∀ y : ↥(π ⁻¹' S), π y.1 ≠ s₀ → ∃ i v, F i v = y := fun y hy => by
    obtain ⟨v, hv⟩ := hgS.superset (show π y.1 ∈ S \ {s₀} from ⟨y.2, hy⟩)
    obtain ⟨G, ⟨hG0, hG⟩, -⟩ := hcov.existsUnique_continuousMap_lifts g' v y (Subtype.ext hv.symm)
    let i : κ := ⟨G 0, congrFun hG 0⟩
    refine ⟨i, v, ?_⟩
    rw [hFu i G ⟨rfl, hG⟩] at hG0
    exact hG0
  let f : κ → ℝ × ℝ → Y := fun i v => ((F i v).1 : Y)
  have : Finite κ := (hfin _).to_subtype
  let zero : Set Y := (fun z : ↥(π ⁻¹' S) => (z.1 : Y)) '' (πS ⁻¹' {⟨s₀, hs₀⟩})
  have hzero : zero.Finite := (hfin _).image _
  have hkeep : ∀ y : Y, (∃ z : ↥U, π z ∈ S ∧ (z : Y) = y) → t • y = y := by
    rintro _ ⟨z, hz, rfl⟩
    exact ht z hz
  have hpts : ∀ y : ↥U, (y : Y) ∈ hzero.toFinset ↔ π y = s₀ := fun y => by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨z, hz, he⟩
      obtain rfl : z.1 = y := Subtype.ext he
      exact congrArg Subtype.val hz
    · exact fun h => ⟨⟨y, show π y ∈ S from h ▸ hs₀⟩, Subtype.ext h, rfl⟩
  refine ⟨hzero.toFinset, κ, Fintype.ofFinite κ, f, ?_, ?_, ?_, fun i => ?_, fun i v => ?_,
    fun i => ?_, fun i v => ?_, fun i j hij => ?_, fun i y => ?_, ?_⟩
  · intro y hy
    rw [Set.Finite.coe_toFinset] at hy
    obtain ⟨z, -, rfl⟩ := hy
    exact z.1.2
  · intro y hy
    obtain ⟨z, -, rfl⟩ := hzero.mem_toFinset.1 hy
    exact ht z.1 z.2
  · intro y hy
    obtain ⟨z, -, rfl⟩ := hzero.mem_toFinset.1 hy
    obtain ⟨e, he, -⟩ := hflat z.1 z.2
    exact ⟨e, he⟩
  · refine (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp ?_
    exact IsEmbedding.of_comp (g := πS) (F i).continuous hπSc
      ((congrArg IsEmbedding (hF i).2).mpr hg'.isEmbedding)
  · exact ⟨(F i v).1.2, fun h => (hgm v).2
      ((congrArg Subtype.val (hFg i v)).symm.trans ((hpts _).1 h))⟩
  · rintro y ⟨hy, hyU, hyp⟩
    have hyS : π ⟨y, hyU⟩ ∈ S := by
      have h : (⟨y, hyU⟩ : ↥U) ∈ closure (π ⁻¹' S) := by
        rw [closure_subtype]
        refine closure_mono ?_ hy
        rintro _ ⟨v, rfl⟩
        exact ⟨(F i v).1, (F i v).2, rfl⟩
      rwa [(hS.preimage π.continuous).closure_eq] at h
    obtain ⟨j, w, hjw⟩ := hall ⟨⟨y, hyU⟩, hyS⟩ fun h => hyp ((hpts _).2 h)
    obtain ⟨O, hO, hOe⟩ := (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isOpen_iff.1 (hFo j)
    obtain ⟨_, hzO, v, rfl⟩ := mem_closure_iff.1 hy O hO
      (hOe.symm.subset ⟨w, hjw⟩ : (⟨⟨y, hyU⟩, hyS⟩ : ↥(π ⁻¹' S)) ∈ _)
    obtain ⟨w', hw'⟩ := hOe.subset (show F i v ∈ _ from hzO)
    obtain rfl := hFsame j i w' v hw'
    exact ⟨w, congrArg (fun z : ↥(π ⁻¹' S) => (z.1 : Y)) hjw⟩
  · obtain ⟨O, hO, hOe⟩ := (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isOpen_iff.1 (hFo i)
    refine (hflat (F i v).1 (F i v).2).of_inter_eq hO (hOe.symm.subset ⟨v, rfl⟩) ?_
    ext z
    constructor
    · rintro ⟨⟨z', hz', rfl⟩, hzO⟩
      obtain ⟨w, hw⟩ := hOe.subset (show (⟨z', hz'⟩ : ↥(π ⁻¹' S)) ∈ _ from hzO)
      exact ⟨⟨w, congrArg (fun z : ↥(π ⁻¹' S) => (z.1 : Y)) hw⟩, hzO⟩
    · rintro ⟨⟨w, rfl⟩, hzO⟩
      exact ⟨⟨(F i w).1, (F i w).2, rfl⟩, hzO⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    exact hij (hFsame i j v w (Subtype.ext (Subtype.ext hw.symm)))
  · constructor <;> intro hy
    · have h : t • (t • y) = t • y := by
        obtain ⟨v, hv⟩ := hy
        exact hkeep _ ⟨(F i v).1, (F i v).2, hv⟩
      rwa [MulAction.injective t h] at hy
    · obtain ⟨v, rfl⟩ := hy
      rw [hkeep _ ⟨(F i v).1, (F i v).2, rfl⟩]
      exact mem_range_self v
  · ext y
    simp only [mem_sdiff, mem_iUnion, not_exists, mem_image]
    constructor
    · rintro ⟨⟨hyU, hyp⟩, hyf⟩
      refine ⟨⟨y, hyU⟩, fun hyS => ?_, rfl⟩
      obtain ⟨i, v, hv⟩ := hall ⟨⟨y, hyU⟩, hyS⟩ fun h => hyp ((hpts ⟨y, hyU⟩).2 h)
      exact hyf i ⟨v, congrArg (fun z : ↥(π ⁻¹' S) => (z.1 : Y)) hv⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z.2, fun h => hz (((hpts z).1 h).symm ▸ hs₀)⟩, fun i ⟨v, hv⟩ => hz ?_⟩
      obtain rfl : (F i v).1 = z := Subtype.ext hv
      exact (F i v).2

end FarTopology.CG

end
