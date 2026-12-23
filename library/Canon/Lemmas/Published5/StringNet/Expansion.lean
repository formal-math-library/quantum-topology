import Canon.Lemmas.Published5.StringNet.CollarChange
import Canon.Lemmas.Published5.StringNet.Spread

/-!
# Pushing a graph out of small boxes

In disjoint discs of a surface the rays from the centres straight up are the legs of graphs on the
surface without small boxes round the centres. A move of the surface that spreads the discs from
their centres pushes these graphs out of larger boxes, and keeps their classes.

## Main definitions

* `Published5.StringNet.straightLeg`, `Published5.StringNet.straightLegs`: the rays.
* `Published5.StringNet.outerPart`: the surface without the boxes.

## Main results

* `Published5.StringNet.isLegFamily_straightLegs`: the rays are the legs of a boundary value.
* `Published5.StringNet.exists_expansion`: the move of the surface.
-/

open CategoryTheory MonoidalCategory Set Function
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

universe w s v u a

namespace Published5.StringNet

variable {C : Type u} {S : Type s} {A : Type a} {h : A → ℂ → S} {r : ℝ}

/-- The ray from the centre of a disc straight up to its rim. -/
noncomputable def straightLeg (h : ℂ → S) (t : ℝ) : S :=
  h ⟨1 / 2, (1 + t) / 2⟩

/-- The rays from the centres of the discs straight up to their rims, with given colours. -/
noncomputable def straightLegs [Fintype A] (h : A → ℂ → S) (V : A → C) : List ((ℝ → S) × C) :=
  Finset.univ.toList.map fun a => (straightLeg (h a), V a)

/-- The surface without the closed boxes of half-width `r` round the centres of the discs. -/
def outerPart (h : A → ℂ → S) (r : ℝ) : Set S :=
  (⋃ a, h a '' centredBox squareCentre r)ᶜ

theorem centredBox_subset_openUnitSquare (hr : r < 1 / 2) :
    centredBox squareCentre r ⊆ openUnitSquare := fun z hz => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
  (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare))

include hd in
theorem isClosed_boxes [Finite A] (hr : r < 1 / 2) :
    IsClosed (⋃ a, h a '' centredBox squareCentre r) :=
  have := σ.t2Space
  isClosed_iUnion_of_finite fun a => ((isCompact_centredBox _ _).image_of_continuousOn
    ((continuousOn_disc (hd a)).mono ((centredBox_subset_openUnitSquare hr).trans
      openUnitSquare_subset))).isClosed

include hd hdis in
/-- The points of a disc in the outer part. -/
theorem mem_outerPart_iff (hr : r < 1 / 2) {a : A} {z : ℂ} (hz : z ∈ unitSquare) :
    h a z ∈ outerPart h r ↔ r < boxDist squareCentre z := by
  rw [outerPart, mem_compl_iff, mem_iUnion, ← not_le, not_iff_not]
  constructor
  · rintro ⟨b, w, hw, e⟩
    have hw' := openUnitSquare_subset (centredBox_subset_openUnitSquare hr hw)
    obtain rfl : b = a := by_contra fun hne =>
      disjoint_left.1 (hdis hne) (mem_image_of_mem _ hw') (e ▸ mem_image_of_mem _ hz)
    rw [← (hd b).injOn hw' hz e]
    exact mem_centredBox_iff.1 hw
  · exact fun hz => ⟨a, z, mem_centredBox_iff.2 hz, rfl⟩

variable [Fintype A]

include hd hdis in
/-- The rays are the legs of a boundary value. -/
theorem isLegFamily_straightLegs (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (V : A → C) :
    IsLegFamily (outerPart h r) (straightLegs h V) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (⟨1 / 2, (1 + t) / 2⟩ : ℂ) ∈ unitSquare := fun t ht =>
    ⟨⟨by norm_num, by norm_num⟩, by simp only; linarith [ht.1], by simp only; linarith [ht.2]⟩
  have hdist : ∀ t : ℝ, 0 ≤ t → boxDist squareCentre ⟨1 / 2, (1 + t) / 2⟩ = t / 2 := fun t ht => by
    simp only [boxDist]
    rw [sub_self, abs_zero, show (1 + t) / 2 - 1 / 2 = t / 2 by ring,
      abs_of_nonneg (by positivity), max_eq_right (by positivity)]
  have hopen : IsOpen (outerPart h r) := (isClosed_boxes hd hr.2).isOpen_compl
  refine ⟨hopen, List.pairwise_map.2 ((Finset.nodup_toList _).imp fun {a b} hab =>
    (hdis hab).mono ?_ ?_), fun p hp => ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem _ (hmem t ht)
  · rintro _ ⟨t, ht, rfl⟩
    exact mem_image_of_mem _ (hmem t ht)
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
  have hpl : IsPLPath (straightLeg (h a)) := by
    refine isPLMap_congr (isPLMap_comp_affine (hd a).isPLMap
      (AffineMap.lineMap squareCentre (⟨1 / 2, 1⟩ : ℂ)) fun t ht => ?_) fun t _ => ?_
    · convert hmem t ht using 1
      refine Complex.ext ?_ ?_ <;> simp [AffineMap.lineMap_apply_module] <;> ring
    · rw [straightLeg]
      refine congrArg (h a) (Complex.ext ?_ ?_) <;> simp [AffineMap.lineMap_apply_module] <;> ring
  refine ⟨hpl, fun s hs t ht e => ?_, .inr ?_⟩
  · have := congrArg Complex.im ((hd a).injOn (hmem s hs) (hmem t ht) e)
    simp only at this
    linarith
  · have hrev : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine .of_continuousOn (t := 1 - 2 * r) ((continuousOn_iff_continuous_domRestrict.2 hpl.1).comp
      (f := fun t => 1 - t) (by fun_prop) hrev) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        (fun t ht => ?_) fun t ht => ?_
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hr.1]⟩
      refine (mem_outerPart_iff hd hdis hr.2 (hmem _ (hrev t ht'))).2 ?_
      rw [hdist _ (hrev t ht').1]
      linarith [ht.2]
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1, hr.2], ht.2⟩
      have hW : IsOpen (h a '' interior (centredBox squareCentre r)) := isOpen_image_disc (hd a)
        isOpen_interior (interior_subset.trans (centredBox_subset_openUnitSquare hr.2))
      refine disjoint_left.1 (Disjoint.closure_right (t := outerPart h r) ?_ hW)
        (mem_image_of_mem _ (mem_interior_centredBox_iff.2 ?_))
      · exact disjoint_compl_right.mono_left ((image_mono interior_subset).trans
          (subset_iUnion (fun a => h a '' centredBox squareCentre r) a))
      · rw [hdist _ (hrev t ht').1]
        linarith [ht.1]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A move of the discs that keeps the ray straight up keeps the legs. -/
theorem mapData_straightLegs_agreeOutside {Φ : S → S} {F : ℂ → ℂ}
    (hΦ : ∀ a, ∀ z ∈ unitSquare, Φ (h a z) = h a (F z)) {ψ : ℝ ≃o ℝ} (h0 : ψ 0 = 0) (h1 : ψ 1 = 1)
    (hψ : ∀ t : ℝ, F ⟨1 / 2, (1 + t) / 2⟩ = ⟨1 / 2, (1 + ψ t) / 2⟩) (V : A → C) :
    (mapData Φ (strands (straightLegs h V))).AgreeOutside (strands (straightLegs h V)) ∅ := by
  have hleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, Φ (straightLeg (h a) t) = straightLeg (h a) (ψ t) :=
    fun a t ht => (hΦ a _ ⟨⟨by norm_num, by norm_num⟩, by simp only; linarith [ht.1],
      by simp only; linarith [ht.2]⟩).trans (congrArg (h a) (hψ t))
  rw [mapData_strands]
  constructor <;> refine strands_occursOutside_of_eqOn fun p hp a b ha hab hb _ => ?_
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    exact ⟨_, hq, rfl, ψ, fun t ht => (hleg i t ht).symm, h0 ▸ ψ.monotone ha, h1 ▸ ψ.monotone hb,
      fun _ => h0, fun _ => h1⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    have h0' : ψ.symm 0 = 0 := ψ.symm_apply_eq.2 h0.symm
    have h1' : ψ.symm 1 = 1 := ψ.symm_apply_eq.2 h1.symm
    refine ⟨_, List.mem_map_of_mem hp, rfl, ψ.symm, fun t ht => (hleg i _
      ⟨h0' ▸ ψ.symm.monotone ht.1, h1' ▸ ψ.symm.monotone ht.2⟩).trans
        (congrArg (straightLeg (h i)) (ψ.apply_symm_apply t)), h0' ▸ ψ.symm.monotone ha,
          h1' ▸ ψ.symm.monotone hb, fun _ => h0', fun _ => h1'⟩

variable {k : Type w} [Field k] [PivotalCategoryB C] [Linear k C]

variable (k) in
include hd hdis in
/-- A small push of the discs away from their centres, which keeps the class of every graph that
consists of the legs only in the boxes of half-width `r + ε`. -/
theorem exists_push (hC : IsUnitCentral C) (V : A → C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ℝ) (Φ : S ≃ₜ S), 1 < q ∧ IsSurfaceAut σ Φ ∧
      (∀ r < 3 / 16, ∀ a x, Φ x ∈ h a '' centredBox squareCentre r →
        x ∈ h a '' centredBox squareCentre (r / q)) ∧
      (mapData Φ (strands (straightLegs h V))).AgreeOutside (strands (straightLegs h V)) ∅ ∧
      ∀ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)), r + ε < 3 / 16 →
        ∀ Γ : GraphWithLegs σ (outerPart h r)
          ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩, (∃ K ⊆ outerPart h (r + ε),
          IsCompact K ∧ Γ.AgreeOutside (strands (straightLegs h V)) K) →
        ∃ Γ' : GraphWithLegs σ (outerPart h r)
          ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩,
          Γ'.toGraphData = mapData Φ Γ.toGraphData ∧
            SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  have := σ.t2Space
  set μ : ℝ := min (1 / 4) (ε / 3) with hμdef
  have hμ0 : 0 < μ := by positivity
  have hμ4 : |μ| ≤ 1 / 4 := by rw [abs_of_pos hμ0]; exact min_le_left _ _
  have hμε : μ ≤ ε / 3 := min_le_right _ _
  have hout : ∀ z ∉ openUnitSquare, 1 / 2 ≤ boxDist squareCentre z := fun z hz => by
    by_contra! h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem_centredBox_iff (r := boxDist squareCentre z)).2 le_rfl
    simp only at h1 h2 h3 h4
    exact hz ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the push
  let δ : ℂ → ℝ := fun z => μ * max 0 (3 / 8 + -1 * boxDist squareCentre z)
  have hδn : ∀ z, 0 ≤ δ z := fun z => mul_nonneg hμ0.le (le_max_left _ _)
  have hδ : IsTameFun (1 / 4) δ := ((IsTameFun.const 0).max (((isTameFun_boxDist
    squareCentre).const_mul (c := -1) (K' := 1) (by simp)).const_add (3 / 8))).const_mul (by
      simpa using hμ4)
  have hδz : ∀ z, 3 / 8 ≤ boxDist squareCentre z → δ z = 0 := fun z hz => by
    simp only [δ]
    rw [max_eq_left (by linarith), mul_zero]
  have hδ0 : ∀ z ∉ openUnitSquare, δ z = 0 := fun z hz => hδz z (by linarith [hout z hz])
  have hδμ : ∀ z, δ z ≤ μ * (3 / 8) := fun z => mul_le_mul_of_nonneg_left
    (max_le (by norm_num) (by linarith [boxDist_nonneg squareCentre z])) hμ0.le
  obtain ⟨F, hF, hFs⟩ := exists_isPlaneAut_spread hμ4 hδ hδ0
  obtain ⟨ψ, hψ0, hψ1, hψ⟩ := exists_orderIso_spread hμ4 hδ hδn hδ0
  obtain ⟨Φ, hΦ, hΦd, hΦf, -⟩ := exists_familyMove (C := C) k hd hdis hF
  have hΦL := mapData_straightLegs_agreeOutside hΦd hψ0 hψ1 (fun t => (hFs _).trans (hψ t)) V
  refine ⟨1 + μ, Φ, by linarith, hΦ, fun r hr a x hx => ?_, hΦL, fun {r} hr hrε Γ hΓ => ?_⟩
  · obtain ⟨w, hw, e⟩ := hx
    have hws : w ∈ unitSquare := openUnitSquare_subset (centredBox_subset_openUnitSquare
      (by linarith) hw)
    obtain ⟨z, rfl⟩ := F.surjective w
    have hz : z ∈ unitSquare := by
      have := hF.symm.mapsTo_unitSquare hws
      rwa [F.symm_apply_apply] at this
    refine ⟨z, mem_centredBox_iff.2 ?_, Φ.injective ((hΦd a z hz).trans e)⟩
    have hr' := mem_centredBox_iff.1 hw
    rw [hFs] at hr'
    have := boxDist_spread hμ0.le hδn (fun h => mul_le_mul_of_nonneg_left
      (le_max_of_le_right (by linarith)) hμ0.le) hr'
    rw [le_div_iff₀ (by linarith)]
    linarith
  -- the push away from the boxes
  obtain ⟨K, hK, hKc, hKΓ⟩ := hΓ
  let δ' : ℂ → ℝ := fun z => min (δ z) (max 0 (1 / 4 * (boxDist squareCentre z + -(r + ε / 2))))
  have hδ'n : ∀ z, 0 ≤ δ' z := fun z => le_min (hδn z) (le_max_left _ _)
  have hδ' : IsTameFun (1 / 4) δ' := hδ.min ((IsTameFun.const 0).max (((isTameFun_boxDist
    squareCentre).add_const (-(r + ε / 2))).const_mul (by norm_num)))
  have hδ'0 : ∀ z, δ z = 0 → δ' z = 0 := fun z hz =>
    le_antisymm ((min_le_left _ _).trans_eq hz) (hδ'n z)
  obtain ⟨F', hF', hFs'⟩ := exists_isPlaneAut_spread hμ4 hδ' fun z hz => hδ'0 z (hδ0 z hz)
  obtain ⟨ψ', hψ0', hψ1', hψ'⟩ := exists_orderIso_spread hμ4 hδ' hδ'n fun z hz => hδ'0 z (hδ0 z hz)
  obtain ⟨Φ', hΦ', hΦd', hΦf', hΦk⟩ := exists_familyMove (C := C) k hd hdis hF'
  have hΦL' := mapData_straightLegs_agreeOutside hΦd' hψ0' hψ1' (fun t => (hFs' _).trans (hψ' t)) V
  have hzero : ∀ z ∉ centredBox squareCentre (3 / 8) ∩ {z | r + ε / 2 ≤ boxDist squareCentre z},
      δ' z = 0 := fun z hz => by
    by_cases h : boxDist squareCentre z ≤ 3 / 8
    · have : boxDist squareCentre z < r + ε / 2 :=
        not_le.1 fun h' => hz ⟨mem_centredBox_iff.2 h, h'⟩
      exact le_antisymm ((min_le_right _ _).trans_eq (max_eq_left (by linarith))) (hδ'n z)
    · exact hδ'0 z (hδz z (by linarith))
  obtain ⟨Γ₁, e₁, h₁⟩ := hΦk (L := ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩)
    (fun a => exists_mk_eq_of_disp hC (hd a) (O := openUnitSquare \ centredBox squareCentre r)
      (isOpen_openUnitSquare.sdiff (isCompact_centredBox _ _).isClosed) sdiff_subset
      (fun z hz => (mem_outerPart_iff hd hdis hr.2 (openUnitSquare_subset hz.1)).2
        (not_le.1 fun h => hz.2 (mem_centredBox_iff.2 h)))
      ((isCompact_centredBox squareCentre (3 / 8)).inter_right
        (isClosed_le continuous_const (isTameFun_boxDist squareCentre).continuous))
      (fun z hz => ⟨centredBox_subset_openUnitSquare (by norm_num) hz.1, fun h => by
        have h1 : r + ε / 2 ≤ boxDist squareCentre z := hz.2
        linarith [mem_centredBox_iff.1 h]⟩)
      ((isTameFun_mul_sub hμ4 isTameFun_re).clamp hδ')
      ((isTameFun_mul_sub hμ4 isTameFun_im).clamp hδ')
      (fun z hz => by rw [hzero z hz, clampTo_zero_left])
      (fun z hz => by rw [hzero z hz, clampTo_zero_left]) hFs') Γ
  -- the two pushes differ only on the legs
  have key : (mapData Φ Γ.toGraphData).AgreeOutside Γ₁.toGraphData ∅ := by
    rw [e₁]
    refine mapData_agreeOutside_of_eqOn hΦ hΦ' Γ.toColouredGraph hKc (isClosed_boxes hd
      (by linarith : r + ε < 1 / 2)) (disjoint_left.2 fun x hx => hK hx) (fun x hx => ?_) hKΓ hΦL
        hΦL'
    by_cases hxd : ∃ a, x ∈ h a '' unitSquare
    · obtain ⟨a, z, hz, rfl⟩ := hxd
      have hz' := (mem_outerPart_iff hd hdis (by linarith : r + ε < 1 / 2) hz).1 hx
      rw [hΦd a z hz, hΦd' a z hz, hFs, hFs', spread, spread]
      have : δ' z = δ z := min_eq_left (le_max_of_le_right (by linarith [hδμ z]))
      simp only [disp, this]
    · push Not at hxd
      rw [hΦf x hxd, hΦf' x hxd]
  obtain ⟨K₁, hK₁, hKc₁, hL₁⟩ := Γ₁.agree
  let Γ' : GraphWithLegs σ (outerPart h r)
      ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩ :=
    { mapGraph hΦ (mapsTo_univ _ _) Γ.toColouredGraph with
      agree := ⟨K₁, hK₁, hKc₁, AgreeOutside.trans (agreeOutside_mono (empty_subset _) key) hL₁⟩ }
  refine ⟨Γ', rfl, h₁.trans ?_⟩
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
  · exact congrArg _ (GraphWithLegs.ext_toGraphData (graphData_eq_of_isEmpty _ _))
  have hU : IsOpen (outerPart h r) := (isClosed_boxes hd hr.2).isOpen_compl
  refine SpaceWithLegs.mk_eq_of_agreeOutside (hU.interior_eq.symm ▸ ?_) ⟨key.2, key.1⟩
  by_cases hx : x ∈ outerPart h r
  · exact ⟨x, hx⟩
  · obtain ⟨a, -⟩ := mem_iUnion.1 (not_not.1 hx)
    exact ⟨h a 0, (mem_outerPart_iff hd hdis hr.2 (by simp [unitSquare, Complex.mem_reProdIm])).2
      (hr.2.trans_le (hout 0 (by simp [openUnitSquare, Complex.mem_reProdIm])))⟩

variable (k) in
include hd hdis in
/-- **Graphs can be pushed out of small boxes**: there is a move of the surface that carries what
is outside the boxes of half-width `t` out of those of half-width `s`, keeps the legs, and keeps the
class of every graph that consists of the legs only in slightly larger boxes than it has to. -/
theorem exists_expansion (hC : IsUnitCentral C) (V : A → C) {t s ε : ℝ} (ht : 0 < t)
    (hs : s < 3 / 16) (hε : 0 < ε) : ∃ Φ : S ≃ₜ S, IsSurfaceAut σ Φ ∧
      MapsTo Φ (outerPart h t) (outerPart h s) ∧
      (mapData Φ (strands (straightLegs h V))).AgreeOutside (strands (straightLegs h V)) ∅ ∧
      ∀ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)), r + ε < 3 / 16 →
        ∀ Γ : GraphWithLegs σ (outerPart h r)
          ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩, (∃ K ⊆ outerPart h (r + ε),
          IsCompact K ∧ Γ.AgreeOutside (strands (straightLegs h V)) K) →
        ∃ Γ' : GraphWithLegs σ (outerPart h r)
          ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩,
          Γ'.toGraphData = mapData Φ Γ.toGraphData ∧
            SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' := by
  obtain ⟨q, φ, hq, hφ, hφb, hφL, hφk⟩ := exists_push hd hdis k hC V hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / t) hq
  have hmono : ∀ {a b : ℝ}, a ≤ b → ∀ i, h i '' centredBox squareCentre a ⊆
      h i '' centredBox squareCentre b := fun hab i => image_mono fun z hz =>
    mem_centredBox_iff.2 ((mem_centredBox_iff.1 hz).trans hab)
  suffices H : ∀ m : ℕ, ∃ Φ : S ≃ₜ S, IsSurfaceAut σ Φ ∧
      (∀ r < 3 / 16, ∀ a x, Φ x ∈ h a '' centredBox squareCentre r →
        x ∈ h a '' centredBox squareCentre (r / q ^ m)) ∧
      (mapData Φ (strands (straightLegs h V))).AgreeOutside (strands (straightLegs h V)) ∅ ∧
      ∀ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2)), r + ε < 3 / 16 →
        ∀ Γ : GraphWithLegs σ (outerPart h r)
          ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩, (∃ K ⊆ outerPart h (r + ε),
          IsCompact K ∧ Γ.AgreeOutside (strands (straightLegs h V)) K) →
        ∃ Γ' : GraphWithLegs σ (outerPart h r)
          ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩,
          Γ'.toGraphData = mapData Φ Γ.toGraphData ∧
            SpaceWithLegs.mk k Γ = SpaceWithLegs.mk k Γ' by
    obtain ⟨Φ, h1, h2, h3, h4⟩ := H n
    refine ⟨Φ, h1, fun x hx hx' => ?_, h3, h4⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx'
    refine hx (mem_iUnion.2 ⟨a, hmono ?_ a (h2 s hs a x ha)⟩)
    rw [div_lt_iff₀ ht] at hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  intro m
  induction m with
  | zero =>
    exact ⟨.refl S, .refl, fun r _ a x hx => by simpa using hx, agreeOutside_mono (empty_subset _)
      (mapData_straightLegs_agreeOutside (h := h) (Φ := id) (F := id) (fun _ _ _ => rfl)
        (ψ := .refl ℝ) rfl rfl (fun _ => rfl) V), fun hr _ Γ _ => ⟨Γ, rfl, rfl⟩⟩
  | succ m ih =>
    obtain ⟨Φ, h1, h2, h3, h4⟩ := ih
    refine ⟨Φ.trans φ, h1.trans hφ, fun r hr a x hx => ?_, ?_, fun {r} hr hrε Γ hΓ => ?_⟩
    · have hr' : r / q < 3 / 16 := by
        rw [div_lt_iff₀ (one_pos.trans hq)]
        linarith
      have := h2 _ hr' a x (hφb r hr a (Φ x) hx)
      rwa [div_div, ← pow_succ'] at this
    · have := AgreeOutside.mapData (φ := φ) h3
      rw [image_empty] at this
      exact AgreeOutside.trans this hφL
    · obtain ⟨Γ₁, e₁, k₁⟩ := h4 hr hrε Γ hΓ
      obtain ⟨K, hK, hKc, hKΓ⟩ := hΓ
      have hK' : Φ '' K ⊆ outerPart h (r + ε) := by
        rintro _ ⟨x, hx, rfl⟩ hx'
        obtain ⟨a, ha⟩ := mem_iUnion.1 hx'
        exact hK hx (mem_iUnion.2 ⟨a, hmono (div_le_self (by linarith [hr.1])
          (one_le_pow₀ hq.le)) a (h2 _ hrε a x ha)⟩)
      obtain ⟨Γ₂, e₂, k₂⟩ := hφk hr hrε Γ₁ ⟨Φ '' K, hK', hKc.image Φ.continuous, e₁ ▸
        AgreeOutside.trans (AgreeOutside.mapData hKΓ) (agreeOutside_mono (empty_subset _) h3)⟩
      exact ⟨Γ₂, by rw [e₂, e₁]; rfl, k₁.trans k₂⟩

end Published5.StringNet
