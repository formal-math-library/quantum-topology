import Canon.Other.Proofs.Lemmas.Knot.SeifertCollar.Chart
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Manifold.FirstHomology.Group
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Convex.Contractible

/-!
# A Seifert surface as a space

A Seifert surface is path connected and locally path connected, its points have arbitrarily small
simply connected open neighbourhoods, and its first homology is finitely generated.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace Topology
open Set Filter Metric

namespace Canon

namespace GenusRank

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Near a point where a map has surjective derivative, the preimage of a convex set has small
simply connected neighbourhoods of the point. -/
theorem exists_isSimplyConnected_of_submersion {s V : Set E} {G : E → P} {G' : E →L[ℝ] P} {C : Set P}
    {x : s} (hV : IsOpen V) (hxV : (x : E) ∈ V) (hG : HasStrictFDerivAt G G' x)
    (hsurj : G'.range = ⊤) (hC : Convex ℝ C) (hs : s ∩ V = {y ∈ V | G y ∈ C})
    {O : Set s} (hO : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  set Φ := hG.implicitToOpenPartialHomeomorph G G' hsurj
  have hxΦ : (x : E) ∈ Φ.source := hG.mem_implicitToOpenPartialHomeomorph_source hsurj
  obtain ⟨O', hO', hO's⟩ := (mem_nhds_subtype s x O).1 hO
  obtain ⟨O'', hO''sub, hO''o, hxO''⟩ := _root_.mem_nhds_iff.1 hO'
  set W := Φ.source ∩ (V ∩ O'') with hW
  have hWo : IsOpen W := Φ.open_source.inter (hV.inter hO''o)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (Φ.isOpen_image_of_subset_source hWo inter_subset_left)
    (Φ x) ⟨x, ⟨hxΦ, hxV, hxO''⟩, rfl⟩
  set W' := Φ.source ∩ Φ ⁻¹' ball (Φ x) r with hW'
  have hW'o : IsOpen W' := Φ.isOpen_inter_preimage isOpen_ball
  have hW'W : W' ⊆ W := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hball hy.2
    rwa [← Φ.injOn (inter_subset_left hz) hy.1 hzy]
  refine ⟨Subtype.val ⁻¹' W', fun y hy => hO's (hO''sub (hW'W hy).2.2),
    hW'o.preimage continuous_subtype_val, ⟨hxΦ, mem_ball_self hr⟩, ?_⟩
  set D : Set (P × G'.ker) := ball (Φ x) r ∩ Prod.fst ⁻¹' C
  have hD : Φ '' (s ∩ W') = D := by
    ext q
    constructor
    · rintro ⟨y, ⟨hys, hyW⟩, rfl⟩
      exact ⟨hyW.2, ((Set.ext_iff.1 hs y).1 ⟨hys, (hW'W hyW).2.1⟩).2⟩
    · rintro ⟨hq, hqC⟩
      obtain ⟨y, hy, rfl⟩ := hball hq
      exact ⟨y, ⟨((Set.ext_iff.1 hs y).2 ⟨hy.2.1, hqC⟩).1, hy.1, hq⟩, rfl⟩
  have : ContractibleSpace D :=
    ((convex_ball (Φ x) r).inter (hC.linear_preimage (LinearMap.fst ℝ P G'.ker))).contractibleSpace
      ⟨Φ x, mem_ball_self hr, ((Set.ext_iff.1 hs x).1 ⟨x.2, hxV⟩).2⟩
  let e : (Subtype.val ⁻¹' W' : Set s) ≃ₜ (s ∩ W' : Set E) :=
    { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (e.trans (Φ.homeomorphOfImageSubsetSource (fun y hy => hy.2.1) hD)).contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

end GenusRank

namespace SeifertSurface

variable {L : Link} (F : SeifertSurface L)

/-- Every point of a Seifert surface has arbitrarily small simply connected open neighbourhoods
in the surface. -/
theorem exists_isSimplyConnected_subset (x : F.carrier) {O : Set F.carrier} (hO : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  obtain ⟨V, hV, hxV, f, h, hf, hh, hcar, himg, hn, hw⟩ := F.exists_adapted_chart x.2
  have hfx := hf.contDiffAt (hV.mem_nhds hxV)
  have hhx := hh.contDiffAt (hV.mem_nhds hxV)
  have hfn := (hn x ⟨x.2, hxV⟩).1
  by_cases hL : (x : EuclideanSpace ℝ (Fin 3)) ∈ L.image
  · obtain ⟨w, hw1, hw2⟩ := hw x ⟨hL, hxV⟩
    refine GenusRank.exists_isSimplyConnected_of_submersion (G := fun y => (f y, h y))
      (C := {q : ℝ × ℝ | q.1 = 0 ∧ 0 ≤ q.2}) hV hxV
      ((hfx.hasStrictFDerivAt (by simp)).prodMk (hhx.hasStrictFDerivAt (by simp))) ?_ ?_
      (by rw [hcar]; rfl) hO
    · refine LinearMap.range_eq_top.2 fun q => ⟨(q.1 / fderiv ℝ f x (F.normal x)) • F.normal x +
        ((q.2 - q.1 / fderiv ℝ f x (F.normal x) * fderiv ℝ h x (F.normal x)) / fderiv ℝ h x w) • w,
        ?_⟩
      simp [hw1, hfn.ne', hw2.ne']
    · exact ((convex_singleton (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
        ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  · obtain ⟨-, hfx0, hhx0⟩ := (Set.ext_iff.1 hcar x).1 ⟨x.2, hxV⟩
    have hpos : 0 < h x := hhx0.lt_of_ne' fun h0 =>
      hL ((Set.ext_iff.1 himg x).2 ⟨hxV, hfx0, h0⟩).1
    have hV' : IsOpen (V ∩ h ⁻¹' Ioi 0) := hh.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
    refine GenusRank.exists_isSimplyConnected_of_submersion (G := f) (C := {0}) hV' ⟨hxV, hpos⟩
      (hfx.hasStrictFDerivAt (by simp)) ?_ (convex_singleton 0) ?_ hO
    · refine LinearMap.range_eq_top.2 fun q =>
        ⟨(q / fderiv ℝ f x (F.normal x)) • F.normal x, ?_⟩
      simp [hfn.ne']
    · ext y
      exact ⟨fun ⟨hy, hyV⟩ => ⟨hyV, ((Set.ext_iff.1 hcar y).1 ⟨hy, hyV.1⟩).2.1⟩,
        fun ⟨hyV, hy⟩ => ⟨((Set.ext_iff.1 hcar y).2 ⟨hyV.1, hy, (hyV.2 : 0 < h y).le⟩).1, hyV⟩⟩

/-- A Seifert surface is locally path connected. -/
instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace F.carrier :=
  locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun x u hu hxu => by
    obtain ⟨U, hUu, hU, hxU, hsc⟩ := F.exists_isSimplyConnected_subset x (hu.mem_nhds hxu)
    exact mem_of_superset (hU.mem_nhds hxU)
      (hsc.isPathConnected.subset_pathComponentIn hxU hUu)

/-- A Seifert surface is path connected. -/
instance instPathConnectedSpace : PathConnectedSpace F.carrier :=
  have := isConnected_iff_connectedSpace.1 F.isConnected
  PathConnectedSpace.of_locallyPathConnectedSpace

/-- The first homology of a Seifert surface is finitely generated. -/
theorem firstHomology_fg (x : F.carrier) :
    AddGroup.FG (AbelianizedFundamentalGroup F.carrier x) := by
  have : CompactSpace F.carrier := isCompact_iff_compactSpace.1 F.isCompact
  have : Group.FG (FundamentalGroup F.carrier x) :=
    fundamentalGroup_fg_of_compactSpace fun y O hO => F.exists_isSimplyConnected_subset y hO
  have : Group.FG (Abelianization (FundamentalGroup F.carrier x)) :=
    Group.fg_of_surjective (f := Abelianization.of) QuotientGroup.mk_surjective
  exact AddGroup.fg_iff_mul_fg.2 this

end SeifertSurface

end Canon
