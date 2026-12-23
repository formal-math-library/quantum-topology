import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Capping
import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Coordinates
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension

/-!
# The capped surface of a surface of finite type

If a surface is a closed topological surface without finitely many points, and bands are chosen
round its ends in coordinates that extend to plane charts of the closed surface at the points, then
the capped surface is homeomorphic to the closed surface.

## Main results

* `exists_endSystem`: the bands, in coordinates inside a given open set;
* `EndSystem.exists_capped_homeomorph`: the homeomorphism.
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {S : Type} [TopologicalSpace S] {V : Finset S}

namespace EndSystem

variable {h : F ≃ₜ ((V : Set S)ᶜ : Set S)} {c : ↥V → ℂ → S}

/-- The coordinates of the bands extend to the charts `c` at the removed points. -/
structure IsExtendedBy (D : EndSystem F ↥V) (h : F ≃ₜ ((V : Set S)ᶜ : Set S))
    (c : ↥V → ℂ → S) : Prop where
  isOpenEmbedding : ∀ v, IsOpenEmbedding (c v)
  apply_zero : ∀ v, c v 0 = v
  disjoint : Pairwise (Disjoint on fun v => range (c v))
  apply_coord : ∀ v z, (h (D.coord v z) : S) = c v z

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
lemma mem_endSet_iff {q : {z : ℂ // z ≠ 0} → F} {G : ℂ → ℂ} {s : Set ℂ} {v : ↥V}
    (hc0 : c v 0 = v) (hq : ∀ z, (h (q z) : S) = c v z) {x : F} :
    x ∈ endSet q G s ↔ (h x : S) ∈ c v '' (G '' s) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (hq z).symm⟩
  · rintro ⟨z, hz, hzx⟩
    have hz0 : z ≠ 0 := fun h0 => (h x).2 (by rw [← hzx, h0, hc0]; exact v.2)
    exact ⟨⟨z, hz0⟩, hz, h.injective (Subtype.ext ((hq ⟨z, hz0⟩).trans hzx))⟩

variable (D : EndSystem F ↥V) (hD : D.IsExtendedBy h c)

include hD in
/-- The capped surface is homeomorphic to the closed surface, by a homeomorphism that carries the
centres to the removed points and is the given one outside the open discs at the ends. -/
theorem exists_capped_homeomorph [T2Space F] [T2Space S] [Nonempty ↥V]
    [IsManifold (𝓡 2) ∞ F] : ∃ Θ : D.Capped ≃ₜ S,
      (∀ a : D.inner, (a : F) ∉ ⋃ v, endSet (D.coord v) (D.param v) (ball 0 1) →
        Θ (D.outer a) = h a) ∧ ∀ v, Θ (D.centre v) = v := by
  classical
  have := D.t2Space_capped
  set K : Set F := (⋃ v, endSet (D.coord v) (D.param v) (ball 0 1))ᶜ
  have : CompactSpace K := isCompact_iff_compactSpace.1 D.isCompact_core
  have hK : ∀ a : K, (a : F) ∈ D.inner := fun a => by
    by_cases ha : ∃ v, (a : F) ∈ endSet (D.coord v) (D.param v) (closedBall 0 1)
    · obtain ⟨v, hv⟩ := ha
      rw [IsEndBand.endSet_closedBall] at hv
      exact D.range_band_subset_inner v (image_subset_range _ _
        ((D.isEndBand v).image_core.ge (hv.resolve_left fun hb => a.2 (mem_iUnion_of_mem v hb))))
    · exact Or.inl (by simpa using ha)
  have hba : ∀ v, IsAnnularBand (𝓡 2) (D.band v) := fun v => (D.isEndBand v).isAnnularBand
  -- the circle of a disc, read in the chart
  have hne : ∀ z : sphere (0 : ℂ) 1, (z : ℂ) ≠ 0 := fun z h0 => by
    have := mem_sphere_zero_iff_norm.1 z.2
    simp [h0] at this
  have hs0 : ∀ z : ℂ, ‖z‖ = 1 → (planeBandCoord z).2 = 0 := fun z hz => by
    simp [planeBandCoord_snd, hz]
  have hedge : ∀ v (z : sphere (0 : ℂ) 1), ∃ w ∈ sphere (0 : ℂ) 1,
      c v (D.param v w) = h (D.band v (planeBandCoord z)) := fun v z => by
    have := (mem_endSet_iff (hD.apply_zero v) (hD.apply_coord v)).1
      ((D.isEndBand v).image_core.le ⟨_, hs0 z (mem_sphere_zero_iff_norm.1 z.2), rfl⟩)
    obtain ⟨_, ⟨w, hw, rfl⟩, hwz⟩ := this
    exact ⟨w, hw, hwz⟩
  choose κ hκ hκeq using hedge
  have hGi : ∀ v, InjOn (fun w => c v (D.param v w)) (closedBall 0 1) := fun v =>
    (hD.isOpenEmbedding v).injective.comp_injOn (D.isEndBand v).injOn
  have hGc : ∀ v, Continuous fun w : closedBall (0 : ℂ) 1 => c v (D.param v w) := fun v =>
    (hD.isOpenEmbedding v).continuous.comp (D.isEndBand v).continuousOn.domRestrict
  let κ' : ∀ v, sphere (0 : ℂ) 1 → sphere (0 : ℂ) 1 := fun v z => ⟨κ v z, hκ v z⟩
  have hκc : ∀ v, Continuous (κ' v) := fun v => by
    let e : sphere (0 : ℂ) 1 → S := fun w => c v (D.param v w)
    have hec : Continuous e := (hD.isOpenEmbedding v).continuous.comp
      ((D.isEndBand v).continuousOn.mono sphere_subset_closedBall).domRestrict
    have he : IsClosedEmbedding e := hec.isClosedEmbedding fun a b hab => Subtype.ext
      (hGi v (sphere_subset_closedBall a.2) (sphere_subset_closedBall b.2) hab)
    rw [he.isInducing.continuous_iff]
    refine (continuous_subtype_val.comp (h.continuous.comp ?_)).congr fun z => (hκeq v z).symm
    exact continuous_iff_continuousAt.2 fun z =>
      ((hba v).comp_planeBandCoord (hne z)).1.continuousAt.comp continuous_subtype_val.continuousAt
  have hκb : ∀ v, Bijective (κ' v) := fun v => by
    refine ⟨fun a b hab => ?_, fun w => ?_⟩
    · have hab' : (h (D.band v (planeBandCoord a)) : S) = h (D.band v (planeBandCoord b)) := by
        rw [← hκeq, ← hκeq, show κ v a = κ v b from congrArg Subtype.val hab]
      exact Subtype.ext ((hba v).injOn_comp_planeBandCoord (hne a) (hne b)
        (h.injective (Subtype.ext hab')))
    · have hG0 : D.param v w ≠ 0 :=
        (D.isEndBand v).apply_ne_zero (sphere_subset_closedBall w.2) (hne w)
      obtain ⟨x, (hx : x.2 = 0), hxw⟩ := (D.isEndBand v).image_core.ge
        ⟨⟨D.param v w, hG0⟩, ⟨w, w.2, rfl⟩, rfl⟩
      have hz : planeBandPoint x ∈ sphere (0 : ℂ) 1 := by
        simp [norm_planeBandPoint, hx]
      refine ⟨⟨planeBandPoint x, hz⟩, Subtype.ext (hGi v (sphere_subset_closedBall (hκ v _))
        (sphere_subset_closedBall w.2) ?_)⟩
      show c v (D.param v (κ v ⟨planeBandPoint x, hz⟩)) = _
      rw [hκeq, (hba v).comp_planeBandCoord_planeBandPoint, hxw, hD.apply_coord]
  let R : ↥V → ℂ ≃ₜ ℂ := fun v =>
    radialHomeomorph ((hκc v).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hκb v)))
  have hRn : ∀ v z, ‖R v z‖ = ‖z‖ := fun v z => norm_radialHomeomorph _ z
  have hR : ∀ v (z : sphere (0 : ℂ) 1), c v (D.param v (R v z)) = h (D.band v (planeBandCoord z)) :=
    fun v z => by
    rw [← hκeq, show R v z = κ v z from radialHomeomorph_coe _ z]
  -- the two maps from the pieces
  let u : ↥V × closedBall (0 : ℂ) 1 → D.Capped := fun p =>
    if hp : ‖(p.2 : ℂ)‖ < 1 then OpenGluing.right (gluingMap D) (discPoint p.1 hp)
    else D.outer ⟨D.band p.1 (planeBandCoord p.2), D.range_band_subset_inner _ (mem_range_self _)⟩
  let f : K ⊕ (↥V × closedBall (0 : ℂ) 1) → D.Capped :=
    Sum.elim (fun a => D.outer ⟨a, hK a⟩) u
  let g : K ⊕ (↥V × closedBall (0 : ℂ) 1) → S :=
    Sum.elim (fun a => (h a : S)) fun p => c p.1 (D.param p.1 (R p.1 p.2))
  have hu : ∀ v, Continuous fun z : closedBall (0 : ℂ) 1 => u (v, z) := fun v => by
    have hout : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ≠ 0 → u (v, z) =
        D.outer ⟨D.band v (planeBandCoord z), D.range_band_subset_inner _ (mem_range_self _)⟩ :=
      fun z hz => by
      by_cases hp : ‖(z : ℂ)‖ < 1
      · simp only [u, dif_pos hp]
        have hsrc : discPoint v hp ∈ (gluingMap D).source := by
          simpa [gluingMap_source, discCoord_discPoint] using hz
        refine (OpenGluing.left_eq_right_iff.2 ⟨hsrc, Subtype.ext ?_⟩).symm
        show D.band (index (discPoint v hp)) (planeBandCoord (discCoord _)) = _
        rw [index_discPoint, discCoord_discPoint]
      · simp only [u, dif_neg hp]
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases eq_or_ne (z : ℂ) 0 with hz | hz
    · have hlt : ∀ᶠ y : closedBall (0 : ℂ) 1 in 𝓝 z, ‖(y : ℂ)‖ < 1 :=
        continuous_subtype_val.norm.continuousAt.eventually_lt continuousAt_const (by simp [hz])
      let d : {y : closedBall (0 : ℂ) 1 // ‖(y : ℂ)‖ < 1} → D.Capped := fun y =>
        OpenGluing.right (gluingMap D) (discPoint v y.2)
      have hd : Continuous d := OpenGluing.isOpenEmbedding_right.continuous.comp
        (Continuous.subtype_mk (by fun_prop) _)
      refine ContinuousOn.continuousAt (s := {y : closedBall (0 : ℂ) 1 | ‖(y : ℂ)‖ < 1}) ?_ hlt
      rw [continuousOn_iff_continuous_domRestrict]
      exact hd.congr fun y => by simp only [d, u, domRestrict, dif_pos y.2]
    · have hev : ∀ᶠ y : closedBall (0 : ℂ) 1 in 𝓝 z, (y : ℂ) ≠ 0 :=
        continuous_subtype_val.continuousAt.eventually_ne hz
      refine ContinuousAt.congr ?_ (hev.mono fun y hy => (hout y hy).symm)
      refine OpenGluing.isOpenEmbedding_left.continuous.continuousAt.comp
        (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
      exact ((hba v).comp_planeBandCoord hz).1.continuousAt.comp continuous_subtype_val.continuousAt
  have hf : Continuous f := by
    refine continuous_sumElim.2 ⟨OpenGluing.isOpenEmbedding_left.continuous.comp
      (Continuous.subtype_mk continuous_subtype_val _), ?_⟩
    exact continuous_prod_of_discrete_left.2 hu
  have hRs : ∀ v (z : closedBall (0 : ℂ) 1), R v z ∈ closedBall (0 : ℂ) 1 := fun v z => by
    rw [mem_closedBall_zero_iff, hRn]; exact mem_closedBall_zero_iff.1 z.2
  have hg : Continuous g := by
    refine continuous_sumElim.2 ⟨continuous_subtype_val.comp
      (h.continuous.comp continuous_subtype_val), continuous_prod_of_discrete_left.2 fun v => ?_⟩
    exact (hGc v).comp (((R v).continuous.comp continuous_subtype_val).subtype_mk (hRs v))
  have hgs : Surjective g := fun s => by
    by_cases hs : ∃ v, s ∈ c v '' (D.param v '' closedBall 0 1)
    · obtain ⟨v, _, ⟨w, hw, rfl⟩, rfl⟩ := hs
      exact ⟨.inr (v, ⟨(R v).symm w, by
        rw [mem_closedBall_zero_iff, ← hRn v, (R v).apply_symm_apply]
        exact mem_closedBall_zero_iff.1 hw⟩), by simp [g]⟩
    · push Not at hs
      have hsV : s ∈ (V : Set S)ᶜ := fun hsV => hs ⟨s, hsV⟩
        ⟨0, ⟨0, mem_closedBall_self zero_le_one, (D.isEndBand _).apply_zero⟩, hD.apply_zero _⟩
      refine ⟨.inl ⟨h.symm ⟨s, hsV⟩, ?_⟩, by simp [g]⟩
      simp only [K, mem_compl_iff, mem_iUnion, not_exists]
      intro v hv
      have := (mem_endSet_iff (hD.apply_zero v) (hD.apply_coord v)).1 hv
      simp only [Homeomorph.apply_symm_apply] at this
      exact hs v (image_mono (image_mono ball_subset_closedBall) this)
  have hfs : Surjective f := fun x => by
    obtain ⟨a, rfl⟩ | ⟨b, hb, rfl⟩ := OpenGluing.exists_left_or_right x
    · by_cases ha : (a : F) ∈ K
      · exact ⟨.inl ⟨a, ha⟩, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, (a : F) ∈ endSet (D.coord v) (D.param v) (ball 0 1) := by
        simpa [K] using ha
      have hb : (a : F) ∈ range (D.band v) := by
        rcases a.2 with h' | h'
        · exact absurd (mem_iUnion_of_mem v (image_mono (preimage_mono
            (image_mono ball_subset_closedBall)) hv)) h'
        · obtain ⟨w, hw⟩ := mem_iUnion.1 h'
          rwa [D.eq_of_mem_range (D.endSet_subset_range v _ hv)
            ((D.isEndBand w).range_subset hw)]
      obtain ⟨x, hx⟩ := hb
      have hx0 : 0 < x.2 := by
        rcases lt_trichotomy x.2 0 with hlt | heq | hgt
        · exact absurd (hx.symm ▸ image_mono (preimage_mono (image_mono ball_subset_closedBall)) hv)
            (disjoint_left.1 (D.isEndBand v).disjoint_lower ⟨x, hlt, rfl⟩)
        · obtain ⟨⟨_, hw0⟩, ⟨w, hw, rfl⟩, hwa⟩ := hv
          obtain ⟨⟨_, _⟩, ⟨w', hw', rfl⟩, hw'a⟩ := (D.isEndBand v).image_core.le ⟨x, heq, rfl⟩
          have := (D.isEndBand v).injOn (ball_subset_closedBall hw)
            (sphere_subset_closedBall hw') (congrArg Subtype.val
              ((D.isEndCoordinate v).isOpenEmbedding.injective (hwa.trans (hw'a.trans hx).symm)))
          rw [← this, mem_sphere_zero_iff_norm] at hw'
          exact absurd hw' (mem_ball_zero_iff.1 hw).ne
        · exact hgt
      refine ⟨.inr (v, ⟨planeBandPoint x, mem_closedBall_zero_iff.2
        (norm_planeBandPoint_lt_one hx0).le⟩), ?_⟩
      simp only [f, u, Sum.elim_inr, dif_pos (norm_planeBandPoint_lt_one hx0)]
      exact (OpenGluing.left_eq_right_iff.2 ⟨by
        simp [gluingMap_source, discCoord_discPoint, planeBandPoint_ne_zero],
        Subtype.ext ((D.attach_discPoint v hx0).trans hx)⟩).symm
    · refine ⟨.inr (index b, ⟨discCoord b, mem_closedBall_zero_iff.2 (norm_discCoord_lt b).le⟩), ?_⟩
      simp only [f, u, Sum.elim_inr, dif_pos (norm_discCoord_lt b)]
      exact congrArg _ (discPoint_discCoord b)
  -- the two maps identify the same points
  have hrel : ∀ x y, f x = f y ↔ g x = g y := by
    have hin : ∀ v {z : closedBall (0 : ℂ) 1}, ‖(z : ℂ)‖ < 1 → ∀ a : K,
        f (.inr (v, z)) ≠ f (.inl a) ∧ g (.inr (v, z)) ≠ g (.inl a) := fun v z hz a => by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · simp only [f, u, Sum.elim_inr, Sum.elim_inl, dif_pos hz] at he
        obtain ⟨hs, hatt⟩ := OpenGluing.left_eq_right_iff.1 he.symm
        have hatt' : D.band (index (discPoint v hz)) (planeBandCoord (discCoord (discPoint v hz))) =
            (a : F) := congrArg Subtype.val hatt
        rw [index_discPoint, discCoord_discPoint] at hatt'
        simp only [gluingMap_source, mem_ofPred_eq, discCoord_discPoint] at hs
        refine a.2 (mem_iUnion_of_mem v ?_)
        rw [← hatt']
        exact (D.isEndBand v).image_upper ⟨_, planeBandCoord_pos hs hz, rfl⟩
      · refine a.2 (mem_iUnion_of_mem v ((mem_endSet_iff (hD.apply_zero v)
          (hD.apply_coord v)).2 ⟨_, ⟨R v z, ?_, rfl⟩, he⟩))
        rwa [mem_ball_zero_iff, hRn]
    have hbd : ∀ v {z : closedBall (0 : ℂ) 1}, ¬ ‖(z : ℂ)‖ < 1 →
        ∃ a : K, f (.inr (v, z)) = f (.inl a) ∧ g (.inr (v, z)) = g (.inl a) := fun v z hz => by
      have h1 : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2) (not_lt.1 hz)
      have hmem : D.band v (planeBandCoord z) ∈ K := by
        simp only [K, mem_compl_iff, mem_iUnion, not_exists]
        intro w hw
        have hv := (D.isEndBand v).image_core.le ⟨_, hs0 z h1, rfl⟩
        obtain rfl := D.eq_of_mem_range (D.endSet_subset_range v _ hv)
          (D.endSet_subset_range w _ hw)
        obtain ⟨p, ⟨a, ha, hap⟩, hpx⟩ := hv
        obtain ⟨p', ⟨b, hb, hbp⟩, hp'x⟩ := hw
        obtain rfl : p = p' := (D.isEndCoordinate v).isOpenEmbedding.injective (hpx.trans hp'x.symm)
        obtain rfl : a = b := (D.isEndBand v).injOn (sphere_subset_closedBall ha)
          (ball_subset_closedBall hb) (hap.trans hbp.symm)
        exact (mem_ball_zero_iff.1 hb).ne (mem_sphere_zero_iff_norm.1 ha)
      refine ⟨⟨_, hmem⟩, ?_, ?_⟩
      · simp only [f, u, Sum.elim_inr, Sum.elim_inl, dif_neg hz]
      · exact hR v ⟨z, mem_sphere_zero_iff_norm.2 h1⟩
    have hll : ∀ a b : K, f (.inl a) = f (.inl b) ↔ g (.inl a) = g (.inl b) := fun a b =>
      ⟨fun he => by
        rw [show a = b from Subtype.ext (congrArg Subtype.val (OpenGluing.left_injective
          (he : D.outer ⟨a, hK a⟩ = D.outer ⟨b, hK b⟩)) :)],
      fun he => by rw [show a = b from Subtype.ext (h.injective (Subtype.ext he))]⟩
    have hrr : ∀ v w {z z' : closedBall (0 : ℂ) 1}, ‖(z : ℂ)‖ < 1 → ‖(z' : ℂ)‖ < 1 →
        (f (.inr (v, z)) = f (.inr (w, z')) ↔ g (.inr (v, z)) = g (.inr (w, z'))) :=
      fun v w z z' hz hz' => by
      refine ⟨fun he => ?_, fun he => ?_⟩
      · simp only [f, u, Sum.elim_inr, dif_pos hz, dif_pos hz'] at he
        have he' := OpenGluing.right_injective he
        obtain rfl : v = w := by simpa [index_discPoint] using congrArg index he'
        obtain rfl : z = z' := Subtype.ext (by
          simpa [discCoord_discPoint] using congrArg discCoord he')
        rfl
      · change c v _ = c w _ at he
        obtain rfl : v = w := by_contra fun hne => disjoint_left.1 (hD.disjoint hne)
          ⟨_, rfl⟩ ⟨_, he.symm⟩
        obtain rfl : z = z' := Subtype.ext ((R v).injective (hGi v (hRs v z) (hRs v z') he))
        rfl
    rintro (a | ⟨v, z⟩) (b | ⟨w, z'⟩)
    · exact hll a b
    · by_cases hz : ‖(z' : ℂ)‖ < 1
      · exact iff_of_false (fun e => (hin w hz a).1 e.symm) fun e => (hin w hz a).2 e.symm
      · obtain ⟨b, hb₁, hb₂⟩ := hbd w hz
        rw [hb₁, hb₂]; exact hll a b
    · by_cases hz : ‖(z : ℂ)‖ < 1
      · exact iff_of_false (hin v hz b).1 (hin v hz b).2
      · obtain ⟨a, ha₁, ha₂⟩ := hbd v hz
        rw [ha₁, ha₂]; exact hll a b
    · by_cases hz : ‖(z : ℂ)‖ < 1 <;> by_cases hz' : ‖(z' : ℂ)‖ < 1
      · exact hrr v w hz hz'
      · obtain ⟨b, hb₁, hb₂⟩ := hbd w hz'
        rw [hb₁, hb₂]; exact iff_of_false (hin v hz b).1 (hin v hz b).2
      · obtain ⟨a, ha₁, ha₂⟩ := hbd v hz
        rw [ha₁, ha₂]
        exact iff_of_false (fun e => (hin w hz' a).1 e.symm) fun e => (hin w hz' a).2 e.symm
      · obtain ⟨a, ha₁, ha₂⟩ := hbd v hz
        obtain ⟨b, hb₁, hb₂⟩ := hbd w hz'
        rw [ha₁, ha₂, hb₁, hb₂]; exact hll a b
  let qf : C(_, D.Capped) := ⟨f, hf⟩
  have hq : IsQuotientMap qf := hf.isClosedMap.isQuotientMap hf hfs
  have hq' : IsQuotientMap (⟨g, hg⟩ : C(_, S)) := hg.isClosedMap.isQuotientMap hg hgs
  let Θ := hq.lift ⟨g, hg⟩ fun x y e => (hrel x y).1 e
  let Θ' := hq'.lift qf fun x y e => (hrel x y).2 e
  have h1 : ∀ x, Θ (f x) = g x := fun x =>
    DFunLike.congr_fun (hq.lift_comp ⟨g, hg⟩ fun x y e => (hrel x y).1 e) x
  have h2 : ∀ x, Θ' (g x) = f x := fun x =>
    DFunLike.congr_fun (hq'.lift_comp qf fun x y e => (hrel x y).2 e) x
  refine ⟨⟨⟨Θ, Θ', fun y => ?_, fun s => ?_⟩, Θ.continuous, Θ'.continuous⟩,
    fun a ha => h1 (.inl ⟨a, ha⟩), fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := hfs y
    rw [h1, h2]
  · obtain ⟨x, rfl⟩ := hgs s
    rw [h2, h1]
  · have hlt : ‖((⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ < 1 := by
      simp
    show Θ (D.centre v) = v
    have hf0 : f (.inr (v, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.centre v := by
      simp only [f, u, Sum.elim_inr, dif_pos hlt]
      rfl
    rw [← hf0, h1]
    show c v (D.param v (R v 0)) = v
    rw [norm_eq_zero.1 ((hRn v 0).trans norm_zero), (D.isEndBand v).apply_zero, hD.apply_zero]

end EndSystem

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [T2Space S] [CompactSpace S]

/-- A closed surface without finitely many points has bands round its ends in coordinates
extended by charts of the closed surface inside a given open set around the points. -/
theorem exists_endSystem (o : ManifoldOrientation (𝓡 2) F) (h : F ≃ₜ ((V : Set S)ᶜ : Set S))
    {O : Set S} (hO : IsOpen O) (hVO : (V : Set S) ⊆ O) :
    ∃ (D : EndSystem F ↥V) (c : ↥V → ℂ → S), D.IsExtendedBy h c ∧ ∀ v, range (c v) ⊆ O := by
  obtain ⟨c, q, hc, hc0, hcd, hq, hcO, hqc⟩ := exists_endCoordinates h hO hVO
  choose e G heG using fun v => exists_endBand o (hq v)
  refine ⟨{ coord := q, band := e, param := G, isEndCoordinate := hq, isEndBand := heG,
            disjoint := ?_, isCompact_core := ?_ }, c, ⟨hc, hc0, hcd, hqc⟩, hcO⟩
  · intro v w hvw
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
    exact disjoint_left.1 (hcd hvw) (mem_range_self (z : ℂ)) ⟨z', by rw [← hqc, ← hqc, hz]⟩
  · set W : Set S := ⋃ v, c v '' (G v '' ball 0 1) with hW
    have hsub : Wᶜ ⊆ (V : Set S)ᶜ := fun s hs hsV => hs (mem_iUnion.2
      ⟨⟨s, hsV⟩, 0, ⟨0, mem_ball_self one_pos, (heG _).apply_zero⟩, hc0 _⟩)
    have hWo : IsOpen W := isOpen_iUnion fun v => (hc v).isOpenMap _ (heG v).isOpen_image_ball
    have heq : (⋃ v, endSet (q v) (G v) (ball 0 1))ᶜ =
        h ⁻¹' (Subtype.val ⁻¹' Wᶜ) := by
      ext x
      simp only [hW, mem_compl_iff, mem_iUnion, mem_preimage,
        EndSystem.mem_endSet_iff (hc0 _) (hqc _)]
    rw [heq, h.isCompact_preimage]
    exact IsInducing.subtypeVal.isCompact_preimage' hWo.isClosed_compl.isCompact
      (by rw [Subtype.range_coe]; exact hsub)

end Canon

end
