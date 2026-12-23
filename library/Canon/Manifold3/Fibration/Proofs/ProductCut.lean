import Canon.Manifold3.Fibration.Proofs.CutBall
import Canon.Manifold3.Fibration.Proofs.CutTreeMap
import Canon.Manifold3.Fibration.Proofs.CuttingProd
import Canon.Manifold3.Fibration.Proofs.ProductBand
import Canon.Manifold3.Fibration.Proofs.ProductDiscs
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.OfBand

/-!
# A manifold with smooth product strips is a product

Both ends carry the fundamental group, so cutting discs under the strips cut the manifold into a
simply connected piece, a ball, and cut the upper end into a disc.  The manifold and the product
of the surface with the interval are then balls with the same identifications, and the given map
of the boundaries extends.

## Main results

* `Manifold3.SmoothProductStrips.exists_homeomorph_prod`
-/

noncomputable section

open Set Function Topology Metric Canon
open scoped Manifold ContDiff unitInterval

namespace Manifold3

/-- Bands across a surface, numbered by `Fin k`. -/
private abbrev Band (k : ℕ) : Type := (Fin k × Icc (-1 : ℝ) 1) × Icc (-1 : ℝ) 1

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P] {k : ℕ}

/-- The middles of bands. -/
private def middles (β : Band k → P) : Set P := range fun a => β (a, ⟨0, by norm_num⟩)

/-- A continuous bijection of a compact space onto a Hausdorff one is a homeomorphism. -/
private theorem exists_homeomorph_eq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Z] {F : Y → Z} (hc : Continuous F) (hb : Bijective F) :
    ∃ H : Y ≃ₜ Z, ∀ y, H y = F y :=
  ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb), fun _ => rfl⟩

/-! ### Bands moved to another height -/

/-- A height in `[-1, 1]` is moved. -/
private def bend (s : ℝ) (t : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  projIcc (-1) 1 (by norm_num) ((t : ℝ) + s * (1 - |(t : ℝ)|))

private theorem coe_bend {s : ℝ} (hs : |s| < 1) (t : Icc (-1 : ℝ) 1) :
    (bend s t : ℝ) = t + s * (1 - |(t : ℝ)|) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  have ht : 0 ≤ 1 - |(t : ℝ)| := sub_nonneg.2 (abs_le.2 t.2)
  have hm1 := mul_le_mul_of_nonneg_right h1.le ht
  have hm2 := mul_le_mul_of_nonneg_right h2.le ht
  have := neg_abs_le (t : ℝ)
  have := le_abs_self (t : ℝ)
  rw [bend, projIcc_of_mem]
  constructor <;> linarith

private theorem bijective_bend {s : ℝ} (hs : |s| < 1) : Bijective (bend s) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hs
  constructor
  · intro a b h
    have h' := congrArg Subtype.val h
    rw [coe_bend hs, coe_bend hs] at h'
    refine Subtype.ext ?_
    rcases abs_cases (a : ℝ) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
      rcases abs_cases (b : ℝ) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [ha, hb] at h' <;> nlinarith
  · intro y
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (by fun_prop : ContinuousOn (fun t : ℝ => t + s * (1 - |t|)) (Icc (-1) 1))
      (show (y : ℝ) ∈ Icc ((-1 : ℝ) + s * (1 - |(-1 : ℝ)|)) (1 + s * (1 - |(1 : ℝ)|)) by simp)
    exact ⟨⟨t, ht⟩, Subtype.ext ((coe_bend hs _).trans e)⟩

/-- Cuts by the middles of bands are kept when the bands are moved. -/
private theorem shift_cut [T2Space P] [CompactSpace P] {β : Band k → P} (hβ : IsEmbedding β)
    (hopen : IsOpen (β '' {q | |(q.2 : ℝ)| < 1})) {s : ℝ} {η : Fin k → ℝ}
    (hη : ∀ j, η j ≠ 0 ∧ |s| + |η j| < 1) :
    ∃ β₂ : Band k → P, (∀ j (a t : Icc (-1 : ℝ) 1), ∃ h : s + η j * t ∈ Icc (-1 : ℝ) 1,
        β₂ ((j, a), t) = β ((j, a), ⟨_, h⟩)) ∧
      IsEmbedding β₂ ∧ IsOpen (β₂ '' {q | |(q.2 : ℝ)| < 1}) ∧
      (IsPathConnected (middles β)ᶜ → IsPathConnected (middles β₂)ᶜ) ∧
      ((∀ (x : P) (l : Path x x), (∀ t, l t ∉ middles β) → l.Homotopic (Path.refl x)) →
        ∀ (x : P) (l : Path x x), (∀ t, l t ∉ middles β₂) → l.Homotopic (Path.refl x)) := by
  classical
  have hbound : ∀ j (t : Icc (-1 : ℝ) 1), |s + η j * t| < 1 := fun j t => by
    refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt ?_ (hη j).2)
    rw [abs_mul]
    nlinarith [abs_le.2 t.2, abs_nonneg (η j), abs_nonneg (t : ℝ)]
  let mv : Band k → Band k := fun q => (q.1, projIcc (-1) 1 (by norm_num) (s + η q.1.1 * q.2))
  have hmvc : Continuous mv := by
    refine continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.add (.mul ?_ ?_)))
    exacts [(continuous_of_discreteTopology (f := η)).comp (continuous_fst.comp continuous_fst),
      continuous_subtype_val.comp continuous_snd]
  have hmv : ∀ q, ((mv q).2 : ℝ) = s + η q.1.1 * q.2 := fun q => by
    simp only [mv]
    rw [projIcc_of_mem _ (abs_le.1 (hbound _ _).le)]
  have hmvi : Injective mv := by
    rintro ⟨⟨i, a⟩, t⟩ ⟨⟨i', a'⟩, t'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Prod.fst h)
    have h2 := congrArg (fun q => (q.2 : ℝ)) h
    simp only [hmv] at h2
    obtain rfl : t = t' := Subtype.ext (mul_left_cancel₀ (hη i).1 (by linarith))
    rfl
  have hopen₂ : IsOpen (β ∘ mv '' {q | |(q.2 : ℝ)| < 1}) := by
    set U : Set (Band k) := {q | |(q.2 : ℝ) - s| < |η q.1.1|}
    have hU : IsOpen U := isOpen_lt (by fun_prop)
      (((continuous_of_discreteTopology (f := η)).comp
        (continuous_fst.comp continuous_fst)).abs)
    have hU' : mv '' {q | |(q.2 : ℝ)| < 1} = U := by
      refine subset_antisymm (image_subset_iff.2 fun q hq => ?_) fun q hq => ?_
      · show |((mv q).2 : ℝ) - s| < |η q.1.1|
        rw [hmv, add_sub_cancel_left, abs_mul]
        exact mul_lt_of_lt_one_right (abs_pos.2 (hη _).1) hq
      · have h : |((q.2 : ℝ) - s) / η q.1.1| < 1 := by
          rw [abs_div, div_lt_one (abs_pos.2 (hη _).1)]
          exact hq
        refine ⟨(q.1, ⟨_, abs_le.1 h.le⟩), h, Prod.ext rfl (Subtype.ext ?_)⟩
        rw [hmv]
        show s + η q.1.1 * (((q.2 : ℝ) - s) / η q.1.1) = q.2
        rw [mul_div_cancel₀ _ (hη _).1]
        ring
    obtain ⟨O, hO, hOU⟩ := hβ.isInducing.isOpen_iff.1 hU
    have hsub : ∀ q ∈ U, |(q.2 : ℝ)| < 1 := fun q hq => by
      have := abs_add_le ((q.2 : ℝ) - s) s
      rw [sub_add_cancel] at this
      linarith [show |(q.2 : ℝ) - s| < |η q.1.1| from hq, (hη q.1.1).2]
    rw [image_comp, hU']
    convert hopen.inter hO using 1
    rw [← hOU]
    refine subset_antisymm (image_subset_iff.2 fun q hq =>
      ⟨mem_image_of_mem _ (hsub q (hOU ▸ hq)), hq⟩) ?_
    rintro _ ⟨⟨q, -, rfl⟩, hq⟩
    exact mem_image_of_mem _ hq
  refine ⟨β ∘ mv, fun j a t => ⟨abs_le.1 (hbound j t).le, congrArg β (Prod.ext rfl
    (Subtype.ext (hmv _)))⟩, hβ.comp ((hmvc.isClosedEmbedding hmvi).isEmbedding), hopen₂, ?_⟩
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨j₀⟩⟩
  · have h : middles (β ∘ mv) = middles β := by
      refine subset_antisymm ?_ ?_ <;> rintro _ ⟨a, -⟩ <;> exact hk.elim a.1
    rw [h]
    exact ⟨id, id⟩
  have hs : |s| < 1 := by linarith [(hη j₀).2, abs_nonneg (η j₀)]
  -- the homeomorphism of the surface
  let Θ : P → P := fun p => if h : p ∈ range β then
    β ((h.choose).1, bend s (h.choose).2) else p
  have hΘβ : ∀ q, Θ (β q) = β (q.1, bend s q.2) := fun q => by
    have h : β q ∈ range β := mem_range_self q
    simp only [Θ, dif_pos h, hβ.injective h.choose_spec]
  have hΘo : ∀ p ∉ β '' {q | |(q.2 : ℝ)| < 1}, Θ p = p := fun p hp => by
    by_cases h : p ∈ range β
    · obtain ⟨q, rfl⟩ := h
      have hq : |(q.2 : ℝ)| = 1 :=
        le_antisymm (abs_le.2 q.2.2) (not_lt.1 fun hlt => hp (mem_image_of_mem _ hlt))
      rw [hΘβ]
      exact congrArg β (Prod.ext rfl (Subtype.ext (by rw [coe_bend hs, hq]; ring)))
    · exact dif_neg h
  have hbendc : Continuous (bend s) := by unfold bend; fun_prop
  have hΘc : Continuous Θ := by
    refine continuousOn_univ.1 (ContinuousOn.mono ?_ (fun p _ => em (p ∈ range β) |>.imp id
      fun h => (fun ⟨q, _, e⟩ => h ⟨q, e⟩ : p ∉ β '' {q | |(q.2 : ℝ)| < 1})))
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isCompact_range hβ.continuous).isClosed
      hopen.isClosed_compl
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((hβ.continuous.comp (continuous_fst.prodMk (hbendc.comp continuous_snd))).comp
        hβ.toHomeomorph.symm.continuous).congr fun p => ?_
      have e : β (hβ.toHomeomorph.symm p) = p :=
        congrArg Subtype.val (hβ.toHomeomorph.apply_symm_apply p)
      conv_rhs => rw [domRestrict_apply, ← e, hΘβ]
      rfl
    · exact continuousOn_id.congr fun p hp => hΘo p hp
  have hΘb : Bijective Θ := by
    have hr : ∀ {p}, Θ p ∈ range β → p ∈ range β := fun {p} h => by_contra fun hp => by
      simp only [Θ, dif_neg hp] at h
      exact hp h
    refine ⟨fun p p' h => ?_, fun p => ?_⟩
    · by_cases hp : p ∈ range β
      · obtain ⟨q, rfl⟩ := hp
        obtain ⟨q', rfl⟩ := hr (show Θ p' ∈ range β by rw [← h, hΘβ]; exact mem_range_self _)
        rw [hΘβ, hΘβ] at h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hβ.injective h)
        rw [show q = q' from Prod.ext h1 ((bijective_bend hs).1 (a₁ := q.2) (a₂ := q'.2) h2)]
      · have hp' : p' ∉ range β := fun ⟨q, e⟩ => hp (hr (by
          rw [h, ← e, hΘβ]; exact mem_range_self _))
        simpa only [Θ, dif_neg hp, dif_neg hp'] using h
    · by_cases hp : p ∈ range β
      · obtain ⟨⟨a, t⟩, rfl⟩ := hp
        obtain ⟨t', ht'⟩ := (bijective_bend hs).2 t
        exact ⟨β (a, t'), by rw [hΘβ, ht']⟩
      · exact ⟨p, dif_neg hp⟩
  let Θh : P ≃ₜ P := hΘc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Θ hΘb)
  have hmid : Θh '' middles β = middles (β ∘ mv) := by
    rw [middles, middles, ← range_comp]
    refine congrArg range (funext fun a =>
      (hΘβ _).trans (congrArg β (Prod.ext rfl (Subtype.ext ?_))))
    rw [coe_bend hs, hmv]
    simp
  refine ⟨fun h => ?_, fun h x l hl => ?_⟩
  · rw [← hmid, ← image_compl_eq Θh.bijective]
    exact h.image Θh.continuous
  · obtain ⟨y, rfl⟩ := Θh.surjective x
    let l' : Path y y := (l.map Θh.symm.continuous).cast (Θh.symm_apply_apply y).symm
      (Θh.symm_apply_apply y).symm
    have h' := (h _ l' fun t ht =>
      hl t (hmid.subset ⟨_, ht, Θh.apply_symm_apply _⟩)).map (Θh : C(P, P))
    have e1 : l'.map (Θh : C(P, P)).continuous = l :=
      Path.ext (funext fun t => Θh.apply_symm_apply (l t))
    exact e1 ▸ h'

variable [ChartedSpace (EuclideanHalfSpace 3) X] [ChartedSpace (EuclideanHalfSpace 2) P]

/-! ### The surface and the discs cut in the same way -/

/-- The line as the heights of a slab, keeping the order. -/
private def slabHeight : ℝ ≃o Ioo (-3 : ℝ) 3 :=
  (orderIsoIooNegOneOne ℝ).trans
    { toFun := fun t => ⟨3 * t, by linarith [t.2.1], by linarith [t.2.2]⟩
      invFun := fun t => ⟨t / 3, by linarith [t.2.1], by linarith [t.2.2]⟩
      left_inv := fun t => Subtype.ext (by simp)
      right_inv := fun t => Subtype.ext (by field_simp)
      map_rel_iff' := by
        intro a b
        exact mul_le_mul_iff_of_pos_left (by norm_num : (0 : ℝ) < 3) }

private theorem slabHeight_zero : slabHeight 0 = ⟨0, by norm_num⟩ :=
  Subtype.ext (by simp [slabHeight, orderIsoIooNegOneOne, Set.codRestrict])

/-- The collared set of a slab, with heights of the same sign. -/
private def frameCut {D : Set X} (Fr : CutFrame D) (hD : IsCompact D) : TwoSidedCut X where
  surface := D
  collar z := Fr.slab (z.1, slabHeight z.2)
  isCompact := hD
  isOpenEmbedding :=
    Fr.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap slabHeight.toHomeomorph.isOpenEmbedding)
  collar_zero z := by rw [slabHeight_zero]; exact Fr.slab_zero z

private theorem frameCut_range {D : Set X} (Fr : CutFrame D) (hD : IsCompact D) {y : X}
    (hy : y ∈ range Fr.slab) : y ∈ range (frameCut Fr hD).collar := by
  obtain ⟨⟨x, t⟩, rfl⟩ := hy
  exact ⟨(x, slabHeight.symm t), congrArg Fr.slab (Prod.ext rfl (slabHeight.apply_symm_apply t))⟩

private theorem frameCut_coord_pos_iff {D : Set X} (Fr : CutFrame D) (hD : IsCompact D) {y : X}
    (hy : y ∈ range (frameCut Fr hD).collar) :
    (0 < Fr.level y ↔ 0 < ((frameCut Fr hD).coord ⟨y, hy⟩).2) ∧
      (Fr.level y < 0 ↔ ((frameCut Fr hD).coord ⟨y, hy⟩).2 < 0) := by
  set w := (frameCut Fr hD).coord ⟨y, hy⟩
  have hc : Fr.slab (w.1, slabHeight w.2) = y := (frameCut Fr hD).collar_coord ⟨y, hy⟩
  have h0 : ((slabHeight 0 : Ioo (-3 : ℝ) 3) : ℝ) = 0 := congrArg Subtype.val slabHeight_zero
  rw [← hc, Fr.level_slab]
  have h1 := slabHeight.lt_iff_lt (x := 0) (y := w.2)
  have h2 := slabHeight.lt_iff_lt (x := w.2) (y := 0)
  rw [← Subtype.coe_lt_coe, h0] at h1 h2
  exact ⟨h1, h2⟩

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q]
  [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P] [T2Space P] [ConnectedSpace P]

omit [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P] in
/-- A system of discs and a system of bands that corresponds to it under a map which carries the
fundamental group cut alike. -/
private theorem cut_iff {D : Set X} (Fr : CutFrame D) (hD : IsCompact D) (f : C(P, X))
    (hbij : ∀ x y, Bijective fun γ : Path.Homotopic.Quotient x y => γ.map f)
    {b : Band k → P} (hb : IsEmbedding b) (hopen : IsOpen (b '' {q | |(q.2 : ℝ)| < 1}))
    (hmid : ∀ p, f p ∈ D ↔ p ∈ middles b) {x : Fin k → X}
    (hpiece : ∀ j a, f (b ((j, a), ⟨0, by norm_num⟩)) ∈ connectedComponentIn D (x j))
    (hx : ∀ j, x j ∈ D) (hdist : ∀ i j, x j ∈ connectedComponentIn D (x i) → i = j)
    (hcover : ∀ z ∈ D, ∃ j, x j ∈ connectedComponentIn D z)
    (hdisc : ∀ z ∈ D, Nonempty (connectedComponentIn D z ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hsign : ∀ j (t : Icc (-1 : ℝ) 1), f (b ((j, ⟨0, by norm_num⟩), t)) ∈ range Fr.slab ∧
      (0 < (t : ℝ) → 0 < Fr.level (f (b ((j, ⟨0, by norm_num⟩), t)))) ∧
      ((t : ℝ) < 0 → Fr.level (f (b ((j, ⟨0, by norm_num⟩), t))) < 0)) :
    IsPathConnected (middles b)ᶜ ∧
        (∀ (z : P) (l : Path z z), (∀ t, l t ∉ middles b) → l.Homotopic (Path.refl z)) ↔
      IsPathConnected Dᶜ ∧
        ∀ (z : X) (l : Path z z), (∀ t, l t ∉ D) → l.Homotopic (Path.refl z) := by
  have : LocallyPathConnectedSpace X := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : LocallyPathConnectedSpace P := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hlocP := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 2) (M := P)
  have hlocX := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := X)
  let A : TwoSidedCut P := .ofBand hb hopen
  let C := frameCut Fr hD
  have hA : A.surface = middles b := rfl
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, p₀ ∈ A.surfaceᶜ := by
    rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨j⟩⟩
    · exact ⟨Classical.arbitrary P, fun ⟨a, _⟩ => hk.elim a.1⟩
    · exact ⟨b ((j, ⟨0, by norm_num⟩), ⟨1, by norm_num⟩),
        TwoSidedCut.band_notMem_surface hb hopen one_ne_zero⟩
  have hS : MapsTo f A.surface C.surface := fun p hp => (hmid p).2 hp
  have hc : MapsTo f A.surfaceᶜ C.surfaceᶜ := fun p hp h => hp ((hmid p).1 h)
  -- the middles are connected
  have hseg : ∀ j a a', JoinedIn A.surface (b ((j, a), ⟨0, by norm_num⟩))
      (b ((j, a'), ⟨0, by norm_num⟩)) := by
    intro j a a'
    have : PathConnectedSpace (Icc (-1 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc (-1 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
    refine ((isPathConnected_range (f := fun a : Icc (-1 : ℝ) 1 =>
      b ((j, a), ⟨0, by norm_num⟩)) (hb.continuous.comp (by fun_prop))).joinedIn
        _ ⟨a, rfl⟩ _ ⟨a', rfl⟩).mono ?_
    rintro _ ⟨c, rfl⟩
    exact ⟨(j, c), rfl⟩
  have hcomp : ∀ z ∈ D, IsPathConnected (connectedComponentIn D z) := fun z hz => by
    obtain ⟨φ⟩ := hdisc z hz
    have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall _ _).isPathConnected ⟨0, by simp⟩)
    exact isPathConnected_iff_pathConnectedSpace.2
      (φ.symm.surjective.pathConnectedSpace φ.symm.continuous)
  have hnullC : ∀ (z : X) (l : Path z z), (∀ t, l t ∈ C.surface) →
      l.Homotopic (Path.refl z) := by
    intro z l hl
    obtain ⟨φ⟩ := hdisc z (l.source ▸ hl 0)
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    have := φ.toHomotopyEquiv.simplyConnectedSpace
    have hmem : ∀ t, l t ∈ connectedComponentIn D z := fun t =>
      (isPreconnected_range l.continuous).subset_connectedComponentIn ⟨0, l.source⟩
        (range_subset_iff.2 hl) (mem_range_self t)
    let z' : connectedComponentIn D z := ⟨z, mem_connectedComponentIn (l.source ▸ hl 0)⟩
    let l' : Path z' z' :=
      ⟨⟨fun t => ⟨l t, hmem t⟩, l.continuous.subtype_mk _⟩, Subtype.ext l.source,
        Subtype.ext l.target⟩
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn D z, X))
  have hjoin : ∀ p ∈ A.surface, ∀ q ∈ A.surface,
      JoinedIn C.surface (f p) (f q) → JoinedIn A.surface p q := by
    rintro _ ⟨⟨i, a⟩, rfl⟩ _ ⟨⟨j, a'⟩, rfl⟩ h
    obtain rfl : i = j := by
      refine hdist i j ?_
      obtain ⟨γ, hγ⟩ := h
      have h' : f (b ((j, a'), ⟨0, by norm_num⟩)) ∈
          connectedComponentIn D (f (b ((i, a), ⟨0, by norm_num⟩))) :=
        (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
          (range_subset_iff.2 hγ) ⟨1, γ.target⟩
      rw [← connectedComponentIn_eq (hpiece i a)] at h'
      rw [connectedComponentIn_eq h', ← connectedComponentIn_eq (hpiece j a')]
      exact mem_connectedComponentIn (hx j)
    exact hseg i a a'
  have hmeet : ∀ z ∈ C.surface, ∃ p ∈ A.surface, JoinedIn C.surface (f p) z := by
    intro z hz
    obtain ⟨j, hj⟩ := hcover z hz
    have h := hpiece j ⟨0, by norm_num⟩
    rw [← connectedComponentIn_eq hj] at h
    exact ⟨_, ⟨_, rfl⟩,
      ((hcomp z hz).joinedIn _ h _ (mem_connectedComponentIn hz)).mono
        (connectedComponentIn_subset _ _)⟩
  have hfib : ∀ p ∈ A.surface, ∃ q : A.surface, JoinedIn A.surface (q : P) p ∧
      ∃ (t : ℝ) (ht : 0 < t),
      ∃ hr : ∀ r ∈ Icc (-t) t, f (A.collar (q, r)) ∈ range C.collar,
        (C.coord ⟨_, hr t ⟨by linarith, le_rfl⟩⟩).2 *
          (C.coord ⟨_, hr (-t) ⟨le_rfl, by linarith⟩⟩).2 < 0 := by
    rintro _ ⟨⟨j, a⟩, rfl⟩
    set q : A.surface := ⟨b ((j, ⟨0, by norm_num⟩), ⟨0, by norm_num⟩), ⟨_, rfl⟩⟩
    have e : ∀ r : ℝ, A.collar (q, r) = b ((j, ⟨0, by norm_num⟩), openLevel r) := fun r =>
      TwoSidedCut.collar_ofBand hb hopen _ r
    have hr : ∀ r : ℝ, f (A.collar (q, r)) ∈ range C.collar := fun r =>
      (e r).symm ▸ frameCut_range Fr hD (hsign j _).1
    have hm : StrictMono fun t => (openLevel t : ℝ) := fun u v huv =>
      Subtype.coe_lt_coe.2 ((orderIsoIooNegOneOne ℝ).strictMono huv)
    have h0 : (openLevel 0 : ℝ) = 0 := congrArg Subtype.val openLevel_zero
    refine ⟨q, hseg j _ a, 1, one_pos, fun r _ => hr r, mul_neg_of_pos_of_neg
      ((frameCut_coord_pos_iff Fr hD (hr 1)).1.1 ?_)
      ((frameCut_coord_pos_iff Fr hD (hr (-1))).2.1 ?_)⟩
    · rw [e]
      exact (hsign j _).2.1 (h0.symm.trans_lt (hm one_pos))
    · rw [e]
      exact (hsign j _).2.2 ((hm (by norm_num : (-1 : ℝ) < 0)).trans_eq h0)
  have hsides := A.map_sides_of_collar C f hS hc hfib (x₀ := p₀)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨A.isPathConnected_compl_map C f hlocX hbij hS hc hsides hmeet hp₀ h1,
      A.loops_null_compl_map C f hlocP hlocX hbij hS hc hsides hjoin hnullC hmeet hp₀ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨A.isPathConnected_compl_of_map C f hlocP hlocX hbij hS hc hsides hjoin hnullC hp₀ h1,
      A.loops_null_compl_of_map C f hbij hc h2⟩

omit [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P] [T2Space P] [ConnectedSpace P] in
/-- Where discs with the middle lines of strips as trace meet the lower end and the side. -/
private theorem trace_eq {E : ProductEnds X P Q} {β : Band k → P} (S : SmoothProductStrips E β)
    (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1) {D : Set X} {s : ℝ}
    (hs : |s| < 1 / 4) {η : Fin k → ℝ} (hη : ∀ j, |η j| ≤ 1 / 8)
    (hcore : D ∩ S.core = ⋃ j, S.strip j '' {z | |z.re| ≤ 5 / 2 ∧ z.im = s}) {β₂ : Band k → P}
    (hβ₂eq : ∀ j (a t : Icc (-1 : ℝ) 1), ∃ h : s + η j * t ∈ Icc (-1 : ℝ) 1,
      β₂ ((j, a), t) = β ((j, a), ⟨_, h⟩))
    (hmem₂ : ∀ q, β₂ q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1) :
    (∀ j (a t : Icc (-1 : ℝ) 1), E.bottom (β₂ ((j, a), t)) = S.strip j ⟨a, s + η j * t⟩) ∧
      (∀ j (a t : Icc (-1 : ℝ) 1) (h : β₂ ((j, a), t) ∈ (𝓡∂ 2).boundary P) (u : I),
        E.side (⟨_, h⟩, u) = S.strip j ⟨(1 + (u : ℝ)) * a, s + η j * t⟩) ∧
      (∀ {j} {z : ℂ}, |z.re| ≤ 5 / 2 → z.im = s →
        S.strip j z ∈ connectedComponentIn D (S.strip j ⟨0, s⟩)) ∧
      (∀ p, E.bottom p ∈ D ↔ p ∈ middles β₂) ∧
      ∀ p u, E.side (p, u) ∈ D ↔ (p : P) ∈ middles β₂ := by
  have hs1 : |s| < 1 := by linarith
  have hdom : ∀ j (t : Icc (-1 : ℝ) 1) {r : ℝ}, |r| < 3 →
      (⟨r, s + η j * t⟩ : ℂ) ∈ stripDomain 3 1 := fun j t {r} hr => by
    refine ⟨hr, (abs_add_le _ _).trans_lt ?_⟩
    rw [abs_mul]
    nlinarith [abs_le.2 t.2, hη j, abs_nonneg (η j), abs_nonneg (t : ℝ)]
  have hbp : ∀ j (a t : Icc (-1 : ℝ) 1) (r : ℝ), projIcc (-1) 1 (by norm_num) r = a →
      bandPoint β j ⟨r, s + η j * t⟩ = β₂ ((j, a), t) := fun j a t r hr => by
    obtain ⟨h, e⟩ := hβ₂eq j a t
    simp only [bandPoint, hr, projIcc_of_mem _ h, e]
  have hbot : ∀ j (a t : Icc (-1 : ℝ) 1),
      E.bottom (β₂ ((j, a), t)) = S.strip j ⟨a, s + η j * t⟩ := fun j a t => by
    rw [S.strip_bottom j _ (hdom j t ((abs_le.2 a.2).trans_lt (by norm_num))) (abs_le.2 a.2),
      hbp j a t a (projIcc_val _ _)]
  have hsd : ∀ j (a t : Icc (-1 : ℝ) 1) (h : β₂ ((j, a), t) ∈ (𝓡∂ 2).boundary P) (u : I),
      E.side (⟨_, h⟩, u) = S.strip j ⟨(1 + (u : ℝ)) * a, s + η j * t⟩ := by
    intro j a t h u
    have ha := (hmem₂ _).1 h
    have hr : |(1 + (u : ℝ)) * a| = 1 + u := by
      rw [abs_mul, show |(a : ℝ)| = 1 from ha, mul_one, abs_of_nonneg (by linarith [u.2.1])]
    have e : bandPoint β j ⟨(1 + (u : ℝ)) * a, s + η j * t⟩ = β₂ ((j, a), t) := by
      refine hbp j a t _ (Subtype.ext ?_)
      rcases (abs_eq zero_le_one).1 (show |(a : ℝ)| = 1 from ha) with h1 | h1
      · rw [h1, mul_one, projIcc_of_right_le _ (by linarith [u.2.1])]
      · rw [h1, mul_neg_one, projIcc_of_le_left _ (by linarith [u.2.1])]
    rw [S.strip_side j _ (hdom j t (hr.trans_lt (by linarith [u.2.2]))) (by rw [e]; exact h) u hr]
    simp only [e]
  -- where the discs meet the boundary
  have hline : ∀ {j} {z : ℂ}, |z.re| ≤ 5 / 2 → z.im = s →
      S.strip j z ∈ connectedComponentIn D (S.strip j ⟨0, s⟩) := by
    intro j z hz him
    have hpc : IsPreconnected (S.strip j '' ((fun r : ℝ => (⟨r, s⟩ : ℂ)) '' Icc (-(5/2)) (5/2))) :=
      (isPreconnected_Icc.image _ (Continuous.continuousOn (by
        simp only [Complex.mk_eq_add_mul_I]; fun_prop))).image _
        ((S.continuousOn_strip j).mono (by
          rintro _ ⟨r, hr, rfl⟩
          exact ⟨show |r| < 3 by linarith [abs_le.2 hr], hs1⟩))
    refine hpc.subset_connectedComponentIn ⟨_, ⟨0, by norm_num, rfl⟩, rfl⟩ ?_
      ⟨z, ⟨z.re, abs_le.1 hz, by rw [← him]⟩, rfl⟩
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact (hcore.ge (mem_iUnion.2 ⟨j, ⟨r, s⟩, ⟨(abs_le.2 hr : |r| ≤ 5 / 2), rfl⟩, rfl⟩)).1
  have hzero : ∀ (j : Fin k) (r : ℝ), (⟨r, s + η j * ((⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) : ℝ)⟩ : ℂ)
      = ⟨r, s⟩ := fun j r => by simp
  have hbotD : ∀ p, E.bottom p ∈ D ↔ p ∈ middles β₂ := by
    refine fun p => ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, z, ⟨hz, him⟩, e⟩ :=
        mem_iUnion.1 (hcore.le ⟨h, S.bottom_subset (mem_range_self p)⟩)
      have hz3 : z ∈ stripDomain 3 1 := ⟨by linarith, show |z.im| < 1 by rw [him]; exact hs1⟩
      have hle : |z.re| ≤ 1 := (S.strip_mem_bottom_iff i z hz3).1 (e ▸ mem_range_self p)
      refine ⟨(i, ⟨z.re, abs_le.1 hle⟩), E.bottom_isEmbedding.injective ?_⟩
      rw [hbot, hzero, ← e]
      exact congrArg (S.strip i) (Complex.ext rfl him.symm)
    · rintro ⟨⟨j, a⟩, rfl⟩
      rw [hbot, hzero]
      exact connectedComponentIn_subset _ _
        (hline (z := ⟨a, s⟩) ((abs_le.2 a.2).trans (by norm_num)) rfl)
  have hsideD : ∀ p u, E.side (p, u) ∈ D ↔ (p : P) ∈ middles β₂ := by
    refine fun p u => ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, z, ⟨hz, him⟩, e⟩ :=
        mem_iUnion.1 (hcore.le ⟨h, S.side_subset (mem_range_self _)⟩)
      have hz3 : z ∈ stripDomain 3 1 := ⟨by linarith, show |z.im| < 1 by rw [him]; exact hs1⟩
      have hle := S.abs_re_le_of_strip_mem_side i z hz3 (e ▸ mem_range_self _)
      have hmid : β₂ ((i, projIcc (-1) 1 (by norm_num) z.re), ⟨0, by norm_num⟩) =
          bandPoint β i z := by
        rw [← hbp i _ _ z.re rfl, hzero]
        exact congrArg (bandPoint β i) (Complex.ext rfl him.symm)
      refine ⟨(i, projIcc (-1) 1 (by norm_num) z.re), hmid.trans ?_⟩
      rcases le_or_gt |z.re| 1 with h1 | h1
      · rw [S.strip_bottom i z hz3 h1] at e
        obtain rfl : u = 0 := E.side_mem_bottom _ ⟨_, e⟩
        exact E.bottom_isEmbedding.injective (e.trans (E.side_zero p))
      · have hb : bandPoint β i z ∈ (𝓡∂ 2).boundary P := by
          rw [bandPoint, hmem]
          rcases lt_abs.1 h1 with h | h
          · simp [projIcc_of_right_le _ h.le]
          · simp [projIcc_of_le_left _ (show z.re ≤ -1 by linarith)]
        rw [S.strip_side i z hz3 hb ⟨|z.re| - 1, by linarith, by linarith⟩ (by simp)] at e
        exact congrArg Subtype.val (congrArg Prod.fst (E.side_injective e))
    · rintro ⟨⟨j, a⟩, hp⟩
      have h : β₂ ((j, a), ⟨0, by norm_num⟩) ∈ (𝓡∂ 2).boundary P :=
        (congrArg (· ∈ (𝓡∂ 2).boundary P) hp).mpr p.2
      rw [show p = ⟨_, h⟩ from Subtype.ext hp.symm, hsd, hzero]
      refine connectedComponentIn_subset _ _ (hline (z := ⟨(1 + (u : ℝ)) * a, s⟩) ?_ rfl)
      show |(1 + (u : ℝ)) * a| ≤ 5 / 2
      rw [abs_mul, show |(a : ℝ)| = 1 from (hmem₂ _).1 h, mul_one,
        abs_of_nonneg (by linarith [u.2.1])]
      linarith [u.2.2]
  exact ⟨hbot, hsd, hline, hbotD, hsideD⟩

omit [IsManifold (𝓡∂ 3) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace P]
  [T2Space P] [ConnectedSpace P] in
/-- The boundary of the product goes onto that of the manifold by the bottom, the side and the
top after a homeomorphism that agrees with the side. -/
private theorem exists_boundaryMap (E : ProductEnds X P Q) (g : P ≃ₜ Q)
    (hg : ∀ p : ↥((𝓡∂ 2).boundary P), E.side (p, 1) = E.top (g p)) :
    ∃ f : P × I → X, IsClosed ((𝓡∂ 2).boundary P ×ˢ univ ∪ univ ×ˢ {0, 1} : Set (P × I)) ∧
      ContinuousOn f ((𝓡∂ 2).boundary P ×ˢ univ ∪ univ ×ˢ {0, 1}) ∧
      BijOn f ((𝓡∂ 2).boundary P ×ˢ univ ∪ univ ×ˢ {0, 1}) ((𝓡∂ 3).boundary X) ∧
      (∀ p, f (p, 0) = E.bottom p) ∧ (∀ (p : ↥((𝓡∂ 2).boundary P)) (u : I),
        f (p, u) = E.side (p, u)) ∧ ∀ p, f (p, 1) = E.top (g p) := by
  classical
  set F' : Set (P × I) := (𝓡∂ 2).boundary P ×ˢ univ ∪ univ ×ˢ {0, 1}
  let f : P × I → X := fun z => if h : z.1 ∈ (𝓡∂ 2).boundary P then E.side (⟨z.1, h⟩, z.2)
    else if z.2 = 0 then E.bottom z.1 else E.top (g z.1)
  have hf0 : ∀ p, f (p, 0) = E.bottom p := fun p => by
    by_cases h : p ∈ (𝓡∂ 2).boundary P
    · simp only [f, dif_pos h]; exact E.side_zero ⟨p, h⟩
    · simp [f, h]
  have hfs : ∀ (p : ↥((𝓡∂ 2).boundary P)) (u : I), f (p, u) = E.side (p, u) := fun p u =>
    dif_pos p.2
  have hf1 : ∀ p, f (p, 1) = E.top (g p) := fun p => by
    by_cases h : p ∈ (𝓡∂ 2).boundary P
    · rw [hfs ⟨p, h⟩ 1, hg]
    · simp [f, h]
  have hF' : ∀ z : P × I, z ∈ F' →
      z.2 = 0 ∨ z.2 = 1 ∨ z.1 ∈ (𝓡∂ 2).boundary P ∧ z.2 ≠ 0 ∧ z.2 ≠ 1 := fun z hz => by
    have : z.1 ∈ (𝓡∂ 2).boundary P ∨ z.2 = 0 ∨ z.2 = 1 := by simpa [F'] using hz
    tauto
  have hBc : IsClosed ((𝓡∂ 2).boundary P) :=
    (𝓡∂ 2).isClosed_boundary (M := P) (n := ∞) (by simp)
  have hF'c : IsClosed F' :=
    (hBc.prod isClosed_univ).union (isClosed_univ.prod ((finite_singleton _).insert _).isClosed)
  have hfc : ContinuousOn f F' := by
    rw [show F' = (𝓡∂ 2).boundary P ×ˢ univ ∪ (univ ×ˢ {0} ∪ univ ×ˢ {1}) by
      rw [← prod_union, singleton_union]]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod isClosed_singleton) (isClosed_univ.prod isClosed_singleton))
      (hBc.prod isClosed_univ) ((isClosed_univ.prod isClosed_singleton).union
        (isClosed_univ.prod isClosed_singleton))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (E.side.continuous.comp ((continuous_subtype_val.fst.subtype_mk fun z => z.2.1).prodMk
        continuous_subtype_val.snd : Continuous fun z : ↥((𝓡∂ 2).boundary P ×ˢ (univ : Set I)) =>
          ((⟨z.1.1, z.2.1⟩ : ↥((𝓡∂ 2).boundary P)), z.1.2))).congr fun z => ?_
      exact (hfs ⟨z.1.1, z.2.1⟩ z.1.2).symm
    · refine (E.bottom.continuous.comp continuous_fst).continuousOn.congr fun z hz => ?_
      obtain ⟨p, u⟩ := z
      obtain rfl : u = 0 := hz.2
      exact hf0 p
    · refine (E.top.continuous.comp (g.continuous.comp continuous_fst)).continuousOn.congr
        fun z hz => ?_
      obtain ⟨p, u⟩ := z
      obtain rfl : u = 1 := hz.2
      exact hf1 p
  have hB : (𝓡∂ 3).boundary X = manifoldBoundary 3 X :=
    (manifoldBoundary_eq_boundary (n := 3) (M := X)).symm
  have hbij : BijOn f F' ((𝓡∂ 3).boundary X) := by
    refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun y hy => ?_⟩
    · obtain ⟨p, u⟩ := z
      rcases hF' _ hz with rfl | rfl | ⟨hp, -, -⟩
      · rw [hf0]; exact E.bottom_mem_boundary p
      · rw [hf1]; exact E.top_mem_boundary _
      · rw [hfs ⟨p, hp⟩]; exact E.side_mem_boundary _
    · obtain ⟨p, u⟩ := z
      obtain ⟨q, v⟩ := w
      rcases hF' _ hz with rfl | rfl | ⟨hp, hp0, hp1⟩ <;>
        rcases hF' _ hw with rfl | rfl | ⟨hq, hq0, hq1⟩ <;>
        (try simp only [hf0, hf1] at h)
      · rw [E.bottom_isEmbedding.injective h]
      · exact (Set.disjoint_left.1 E.disjoint_ends ⟨p, h⟩ (mem_range_self _)).elim
      · rw [hfs ⟨q, hq⟩] at h
        exact absurd (E.side_mem_bottom _ ⟨p, h⟩) hq0
      · exact (Set.disjoint_left.1 E.disjoint_ends ⟨q, h.symm⟩ (mem_range_self _)).elim
      · rw [g.injective (E.top_isEmbedding.injective h)]
      · rw [hfs ⟨q, hq⟩] at h
        exact absurd (E.side_mem_top _ ⟨_, h⟩) hq1
      · rw [hfs ⟨p, hp⟩] at h
        exact absurd (E.side_mem_bottom _ ⟨q, h.symm⟩) hp0
      · rw [hfs ⟨p, hp⟩] at h
        exact absurd (E.side_mem_top _ ⟨_, h.symm⟩) hp1
      · rw [hfs ⟨p, hp⟩, hfs ⟨q, hq⟩] at h
        obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 (E.side_injective h)
        exact Prod.ext (congrArg Subtype.val h1) rfl
    · rcases E.boundary_eq.le hy with (⟨p, rfl⟩ | ⟨⟨p, u⟩, rfl⟩) | ⟨p, rfl⟩
      · exact ⟨(p, 0), by simp [F'], hf0 p⟩
      · exact ⟨(p, u), .inl ⟨p.2, trivial⟩, hfs p u⟩
      · exact ⟨(g.symm p, 1), by simp [F'], by rw [hf1, g.apply_symm_apply]⟩
  exact ⟨f, hF'c, hfc, hbij, hf0, hfs, hf1⟩

/-- Slabs of discs that cut the manifold down to a ball give a cutting map along their rims. -/
private theorem nonempty_cuttingMap_discs (hirr : IsIrreducible X) {D : Set X}
    (hD : IsSmoothTwoSidedSurface D) (Fr : CutFrame D)
    (hdisc : ∀ z ∈ D, Nonempty (connectedComponentIn D z ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {x : Fin k → X} (hstrip : ∀ j, x j ∈ D) (hxB : ∀ j, x j ∈ manifoldBoundary 3 X)
    (hdist : ∀ i j, x j ∈ connectedComponentIn D (x i) → i = j)
    (hcover : ∀ z ∈ D, ∃ j, x j ∈ connectedComponentIn D z)
    (hcut : IsPathConnected Dᶜ ∧
      ∀ (z : X) (l : Path z z), (∀ t, l t ∉ D) → l.Homotopic (Path.refl z))
    (hne : (manifoldBoundary 3 X).Nonempty)
    (hoff : IsPreconnected ((𝓡∂ 3).boundary X \
      ⋃ j, connectedComponentIn D (x j) ∩ (𝓡∂ 3).boundary X)) :
    Nonempty (CuttingMap (univ : Set X) ((𝓡∂ 3).boundary X)
      fun j => connectedComponentIn D (x j) ∩ (𝓡∂ 3).boundary X) := by
  classical
  have hB : (𝓡∂ 3).boundary X = manifoldBoundary 3 X :=
    (manifoldBoundary_eq_boundary (n := 3) (M := X)).symm
  let c : Fin k → Set X := fun j => connectedComponentIn D (x j) ∩ (𝓡∂ 3).boundary X
  let φ := fun j => (hdisc (x j) (hstrip j)).some
  let e : Fin k → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → X := fun j w =>
    Fr.slab (⟨(φ j).symm w.1, connectedComponentIn_subset _ _ ((φ j).symm w.1).2⟩,
      ⟨w.2, by linarith [w.2.2.1], by linarith [w.2.2.2]⟩)
  have hec : ∀ j, Continuous (e j) := fun j => Fr.isOpenEmbedding.continuous.comp
    (((continuous_subtype_val.comp ((φ j).symm.continuous.comp continuous_fst)).subtype_mk
      _).prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hei : ∀ {i j w w'}, e i w = e j w' → i = j ∧ w = w' := by
    intro i j w w' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Fr.isOpenEmbedding.injective h)
    have h1' := congrArg Subtype.val h1
    obtain rfl : i = j := by
      refine hdist i j ?_
      rw [connectedComponentIn_eq (show ((φ i).symm w.1 : X) ∈ _ from
        ((φ i).symm w.1).2), h1', ← connectedComponentIn_eq ((φ j).symm w'.1).2]
      exact mem_connectedComponentIn (hstrip j)
    exact ⟨rfl, Prod.ext ((φ i).symm.injective (Subtype.ext h1'))
      (Subtype.ext (congrArg Subtype.val h2 :))⟩
  have heB : ∀ j w, e j w ∈ (𝓡∂ 3).boundary X ↔ ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    intro j w
    rw [hB, Fr.slab_mem_boundary]
    show (((φ j).symm w.1 : connectedComponentIn D (x j)) : X) ∈ _ ↔ _
    rw [← (hD.component (x j)).mem_boundary_iff, ← mem_manifoldBoundary_closedBall_iff,
      ← image_manifoldBoundary (φ j).symm, (φ j).symm.injective.mem_set_image]
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have hX : IsTopologicalManifoldWithBoundary 3 X :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  have hslabs : SlabsInBody e univ ((𝓡∂ 3).boundary X) :=
    { isManifold := hX.of_homeomorph (Homeomorph.Set.univ X).symm
      isCompact := isCompact_univ
      boundary_eq := by
        rw [← image_manifoldBoundary (Homeomorph.Set.univ X).symm, image_image, hB]
        exact image_id' _
      isEmbedding := fun j => ((hec j).isClosedEmbedding fun w w' h => (hei h).2).isEmbedding
      range_subset := fun _ => subset_univ _
      mem_iff := heB
      disjoint := fun i j hij => disjoint_left.2 fun p ⟨w, hw⟩ ⟨w', hw'⟩ =>
        hij (hei (hw.trans hw'.symm)).1 }
  have hcompl : slabComplement e univ = Fr.cutCore := by
    rw [slabComplement, CutFrame.cutCore, ← compl_eq_univ_sdiff]
    refine congrArg _ (subset_antisymm (iUnion_subset fun j => ?_) ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw, rfl⟩
    · rintro _ ⟨⟨⟨y, hy⟩, t⟩, ht, rfl⟩
      obtain ⟨j, hj⟩ := hcover y hy
      have hyj : y ∈ connectedComponentIn D (x j) := by
        rw [← connectedComponentIn_eq hj]; exact mem_connectedComponentIn hy
      refine mem_iUnion.2 ⟨j, ((φ j) ⟨y, hyj⟩, ⟨t, abs_le.1 (le_of_lt ht)⟩), ht, ?_⟩
      simp only [e, Homeomorph.symm_apply_apply]
  obtain ⟨ψ⟩ := exists_cutCore_homeomorph_closedBall hirr hD Fr hdisc
    (fun y hy => by
      obtain ⟨j, hj⟩ := hcover y hy
      exact ⟨_, hj, hxB j⟩)
    hcut.1 hcut.2 hne
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  have hpre : IsPreconnected Fr.cutCore := isPreconnected_iff_preconnectedSpace.2
    (ψ.symm.surjective.denseRange.preconnectedSpace ψ.symm.continuous)
  refine hslabs.nonempty_cuttingMap (c := c) univ_nonempty (fun z hz => by
      rw [hcompl] at hz ⊢
      rw [hpre.connectedComponentIn hz]
      exact ⟨ψ⟩)
    hoff fun j => by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
        refine ⟨?_, (heB j w).2 hw⟩
        have e0 : e j w = ((φ j).symm w.1 : X) := by
          simp only [e, hw0]
          exact Fr.slab_zero _
        rw [e0]
        exact ((φ j).symm w.1).2
      · rintro y ⟨hy, hyB⟩
        have e0 : e j ((φ j) ⟨y, hy⟩, ⟨0, by norm_num⟩) = y := by
          simp only [e, Homeomorph.symm_apply_apply]
          exact Fr.slab_zero _
        exact ⟨_, ⟨(heB j _).1 (e0.symm ▸ hyB), rfl⟩, e0⟩

/-- **A manifold with smooth product strips over a system of bands that cuts the surface down to
a disc is the product.** -/
theorem SmoothProductStrips.exists_homeomorph_prod [IsManifold (𝓡∂ 2) ∞ Q] [CompactSpace Q]
    [T2Space Q] [ConnectedSpace Q] {E : ProductEnds X P Q}
    {β : Band k → P} (S : SmoothProductStrips E β) (hirr : IsIrreducible X)
    (hbd : ((𝓡∂ 2).boundary P).Nonempty) (hβ : IsEmbedding β)
    (hopen : IsOpen (β '' {q | |(q.2 : ℝ)| < 1}))
    (hmem : ∀ q, β q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1)
    (hconn : IsPathConnected (range fun a => β (a, ⟨0, by norm_num⟩))ᶜ)
    (hnull : ∀ (x : P) (l : Path x x), (∀ t, l t ∉ range fun a => β (a, ⟨0, by norm_num⟩)) →
      l.Homotopic (Path.refl x)) :
    ∃ H : P × I ≃ₜ X, (∀ p, H (p, 0) = E.bottom p) ∧
      (∀ (p : ↥((𝓡∂ 2).boundary P)) (t : I), H (p, t) = E.side (p, t)) ∧
      range (fun p => H (p, 1)) = range E.top := by
  classical
  obtain ⟨s, hs, D, hD, hdisc, hcover, hstrip, hdist, hcore⟩ := S.exists_discs hirr hβ hopen
  obtain ⟨Fr⟩ := hD.nonempty_cutFrame
  obtain ⟨η, β', hη, hβ', hopen', hmem', hend, hmid', hpiece', hsign', hlow⟩ :=
    S.exists_upperBand hs hmem hD hdisc hcover hstrip hdist hcore Fr
  obtain ⟨β₂, hβ₂eq, hβ₂, hopen₂, hconn₂, hnull₂⟩ := shift_cut hβ hopen (s := s) (η := η)
    fun j => ⟨(hη j).1, by linarith [(hη j).2]⟩
  replace hconn₂ := hconn₂ hconn
  replace hnull₂ := hnull₂ hnull
  have hmem₂ : ∀ q, β₂ q ∈ (𝓡∂ 2).boundary P ↔ |(q.1.2 : ℝ)| = 1 := by
    rintro ⟨⟨j, a⟩, t⟩
    obtain ⟨h, e⟩ := hβ₂eq j a t
    rw [e, hmem]
  obtain ⟨hbot, hsd, hline, hbotD, hsideD⟩ :=
    trace_eq S hmem hs (fun j => (hη j).2) hcore hβ₂eq hmem₂
  have hzero : ∀ (j : Fin k) (r : ℝ),
      (⟨r, s + η j * ((⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) : ℝ)⟩ : ℂ) = ⟨r, s⟩ := fun j r => by simp
  let x : Fin k → X := fun j => S.strip j ⟨0, s⟩
  have htopD : ∀ p, E.top p ∈ D ↔ p ∈ middles β' := fun p => by
    refine ⟨fun h => ?_, fun h => (hmid'.le (mem_image_of_mem _ h)).1⟩
    obtain ⟨p', hp', e⟩ := hmid'.ge ⟨h, mem_range_self p⟩
    exact E.top_isEmbedding.injective e ▸ hp'
  -- the cuts
  have hcutX : IsPathConnected Dᶜ ∧
      ∀ (z : X) (l : Path z z), (∀ t, l t ∉ D) → l.Homotopic (Path.refl z) := by
    refine (cut_iff Fr hD.1.isCompact E.bottom E.bottom_bijective hβ₂ hopen₂ hbotD
      (fun j a => ?_) hstrip hdist hcover hdisc fun j t => ?_).1 ⟨hconn₂, hnull₂⟩
    · rw [hbot, hzero]
      exact hline (z := ⟨a, s⟩) ((abs_le.2 a.2).trans (by norm_num)) rfl
    · rw [hbot]
      exact hlow j t
  obtain ⟨hconn', hnull'⟩ := (cut_iff Fr hD.1.isCompact E.top E.top_bijective hβ' hopen' htopD
    hpiece' hstrip hdist hcover hdisc fun j t => hsign' _).2 hcutX
  -- the map of the surfaces
  obtain ⟨μ, hμ⟩ := E.exists_endMap
  obtain ⟨g, hgβ, hgμ⟩ := exists_homeomorph_of_bands hβ₂ hopen₂ hmem₂ hbd hconn₂ hnull₂ hβ'
    hopen' hmem' hconn' hnull' μ fun q h => E.top_isEmbedding.injective (by
      obtain ⟨⟨j, a⟩, t⟩ := q
      rw [← hμ, hsd, hend j a t ((hmem₂ _).1 h)]
      norm_num)
  -- the map of the boundaries
  set F' : Set (P × I) := (𝓡∂ 2).boundary P ×ˢ univ ∪ univ ×ˢ {0, 1}
  obtain ⟨f, hF'c, hfc, hbij, hf0, hfs, hf1⟩ := exists_boundaryMap E g fun p => by rw [hμ, hgμ]
  have hF' : ∀ z : P × I, z ∈ F' →
      z.2 = 0 ∨ z.2 = 1 ∨ z.1 ∈ (𝓡∂ 2).boundary P ∧ z.2 ≠ 0 ∧ z.2 ≠ 1 := fun z hz => by
    have : z.1 ∈ (𝓡∂ 2).boundary P ∨ z.2 = 0 ∨ z.2 = 1 := by simpa [F'] using hz
    tauto
  have hgmid : ∀ p, g p ∈ middles β' ↔ p ∈ middles β₂ := by
    have h0 : |((⟨0, by norm_num⟩ : Icc (-1 : ℝ) 1) : ℝ)| ≤ 1 / 2 := by norm_num
    refine fun p => ⟨fun ⟨a, ha⟩ => ⟨a, g.injective ((hgβ _ h0).trans ha)⟩, ?_⟩
    rintro ⟨a, rfl⟩
    exact ⟨a, (hgβ _ h0).symm⟩
  have hfD : ∀ z ∈ F', f z ∈ D ↔ z.1 ∈ middles β₂ := by
    rintro ⟨p, u⟩ hz
    rcases hF' _ hz with rfl | rfl | ⟨hp, -, -⟩
    · rw [hf0]; exact hbotD p
    · rw [hf1, htopD]; exact hgmid p
    · rw [hfs ⟨p, hp⟩]; exact hsideD _ u
  let c' : Fin k → Set (P × I) := fun j => {z | ∃ a : Icc (-1 : ℝ) 1,
    z.1 = β₂ ((j, a), ⟨0, by norm_num⟩) ∧ (|(a : ℝ)| = 1 ∨ z.2 = 0 ∨ z.2 = 1)}
  have hc'F : ∀ {j z}, z ∈ c' j → z ∈ F' := by
    rintro j ⟨p, u⟩ ⟨a, ha, h | h⟩
    · exact .inl ⟨ha ▸ (hmem₂ _).2 h, trivial⟩
    · exact .inr ⟨trivial, h⟩
  have hin : ∀ {j z}, z ∈ c' j → f z ∈ connectedComponentIn D (x j) := by
    rintro j ⟨p, u⟩ hz
    have hzF := hc'F hz
    obtain ⟨a, rfl, -⟩ := hz
    rcases hF' _ hzF with rfl | rfl | ⟨hp, -, -⟩
    · rw [hf0, hbot, hzero]
      exact hline (z := ⟨a, s⟩) ((abs_le.2 a.2).trans (by norm_num)) rfl
    · rw [hf1, hgβ ((j, a), _) (by norm_num)]
      exact hpiece' j a
    · rw [hfs ⟨_, hp⟩, hsd, hzero]
      refine hline (z := ⟨(1 + (u : ℝ)) * a, s⟩) ?_ rfl
      show |(1 + (u : ℝ)) * a| ≤ 5 / 2
      rw [abs_mul, show |(a : ℝ)| = 1 from (hmem₂ _).1 hp, mul_one,
        abs_of_nonneg (by linarith [u.2.1])]
      linarith [u.2.2]
  let c : Fin k → Set X := fun j => connectedComponentIn D (x j) ∩ (𝓡∂ 3).boundary X
  have hfc' : ∀ j, f '' c' j = c j := fun j => by
    refine subset_antisymm (image_subset_iff.2 fun z hz => ⟨hin hz, hbij.mapsTo (hc'F hz)⟩) ?_
    rintro y ⟨hy, hyB⟩
    obtain ⟨⟨p, u⟩, hz, rfl⟩ := hbij.surjOn hyB
    obtain ⟨⟨i, a⟩, rfl⟩ : p ∈ middles β₂ :=
      (hfD _ hz).1 (connectedComponentIn_subset _ _ hy)
    have hz' : (β₂ ((i, a), ⟨0, by norm_num⟩), u) ∈ c' i := ⟨a, rfl, by
      rcases hF' _ hz with h | h | ⟨hp, -, -⟩
      exacts [.inr (.inl h), .inr (.inr h), .inl ((hmem₂ _).1 hp)]⟩
    obtain rfl : i = j := by
      refine (hdist j i ?_).symm
      rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq (hin hz')]
      exact mem_connectedComponentIn (hstrip i)
    exact mem_image_of_mem f hz'
  -- the slabs of the discs
  -- the boundary off the discs
  have hout : (𝓡∂ 3).boundary X \ ⋃ j, c j = f '' {z ∈ F' | z.1 ∉ middles β₂} := by
    ext y
    constructor
    · rintro ⟨hyB, hyc⟩
      obtain ⟨z, hz, rfl⟩ := hbij.surjOn hyB
      refine ⟨z, ⟨hz, fun hzm => hyc ?_⟩, rfl⟩
      obtain ⟨j, hj⟩ := hcover _ ((hfD z hz).2 hzm)
      refine mem_iUnion.2 ⟨j, ?_, hyB⟩
      rw [← connectedComponentIn_eq hj]
      exact mem_connectedComponentIn ((hfD z hz).2 hzm)
    · rintro ⟨z, ⟨hz, hzm⟩, rfl⟩
      refine ⟨hbij.mapsTo hz, fun h => ?_⟩
      obtain ⟨j, hj, -⟩ := mem_iUnion.1 h
      exact hzm ((hfD z hz).1 (connectedComponentIn_subset _ _ hj))
  obtain ⟨b, hb, hbm⟩ : ∃ b ∈ (𝓡∂ 2).boundary P, b ∉ middles β₂ := by
    obtain ⟨p, hp⟩ := hbd
    by_cases hpm : p ∈ middles β₂
    · obtain ⟨a, rfl⟩ := hpm
      refine ⟨β₂ (a, ⟨1, by norm_num⟩), (hmem₂ _).2 ((hmem₂ _).1 hp :), ?_⟩
      rintro ⟨a', h⟩
      have := congrArg (fun q : Band k => (q.2 : ℝ)) (hβ₂.injective h)
      norm_num at this
    · exact ⟨p, hp, hpm⟩
  have hsurf : IsPathConnected {z ∈ F' | z.1 ∉ middles β₂} := by
    have hends : ∀ u : I, u = 0 ∨ u = 1 → ∀ y ∉ middles β₂,
        JoinedIn {z ∈ F' | z.1 ∉ middles β₂} (y, u) (b, u) := fun u hu y hy => by
      refine ((hconn₂.image (f := fun z : P => (z, u)) (by fun_prop)).joinedIn _ ⟨y, hy, rfl⟩ _
        ⟨b, hbm, rfl⟩).mono ?_
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨.inr ⟨trivial, hu⟩, hz⟩
    have hvert : ∀ y ∈ (𝓡∂ 2).boundary P, y ∉ middles β₂ → ∀ u : I,
        JoinedIn {z ∈ F' | z.1 ∉ middles β₂} (y, u) (y, 0) := fun y hy hym u => by
      have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
        ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
      refine ((isPathConnected_univ.image (f := fun v : I => (y, v)) (by fun_prop)).joinedIn
        _ ⟨u, mem_univ _, rfl⟩ _ ⟨0, mem_univ _, rfl⟩).mono ?_
      rintro _ ⟨v, -, rfl⟩
      exact ⟨.inl ⟨hy, trivial⟩, hym⟩
    refine ⟨(b, 0), ⟨.inl ⟨hb, trivial⟩, hbm⟩, fun {z} hz => JoinedIn.symm ?_⟩
    obtain ⟨y, u⟩ := z
    rcases hF' _ hz.1 with rfl | rfl | ⟨hy, -, -⟩
    · exact hends 0 (.inl rfl) y hz.2
    · exact (hends 1 (.inr rfl) y hz.2).trans (hvert b hb hbm 1)
    · exact (hvert y hy hz.2 u).trans (hends 0 (.inl rfl) y hz.2)
  obtain ⟨cmX⟩ := nonempty_cuttingMap_discs hirr hD Fr hdisc hstrip (fun j => by
      rw [manifoldBoundary_eq_boundary]
      exact S.carrier_subset (S.mapsTo_strip j ⟨by norm_num, show |s| < 1 by linarith⟩))
    hdist hcover hcutX
    (by rw [manifoldBoundary_eq_boundary]; exact ⟨_, E.bottom_mem_boundary hbd.some⟩)
    (hout ▸ hsurf.isConnected.isPreconnected.image f (hfc.mono fun z hz => hz.1))
  obtain ⟨cmP⟩ := exists_cuttingMap_prod hbd β₂ hβ₂ hopen₂ hmem₂ hconn₂ hnull₂
  obtain ⟨Ψ, hΨc, hΨb, hΨf⟩ := CuttingMap.exists_extend cmX cmP
    ((𝓡∂ 3).isClosed_boundary (M := X) (n := ∞) (by simp)) hF'c hfc hbij hfc'
  have hΨ : Bijective Ψ := bijOn_univ.1 hΨb
  obtain ⟨H, hH⟩ := exists_homeomorph_eq (continuousOn_univ.1 hΨc) hΨ
  refine ⟨H, fun p => ?_, fun p u => ?_, ?_⟩
  · rw [hH, hΨf (by simp), hf0]
  · have hpu : ((p : P), u) ∈ F' := mem_union_left _ (mk_mem_prod p.2 (mem_univ u))
    rw [hH, hΨf hpu, hfs]
  simp only [hH]
  calc range (fun p => Ψ (p, 1)) = range (fun p => E.top (g p)) :=
        congrArg range (funext fun p => by rw [hΨf (by simp), hf1])
    _ = range E.top := g.surjective.range_comp E.top

end Manifold3

end
