/-
Lemmas on double covers branched along a subset.
-/
import Canon.Lemmas.BranchedCover.Connected
import Canon.Lemmas.Links3.Topology.SquareSection
import Canon.Manifold.BranchedDoubleCoverBall
import Canon.Published3.Topology.BranchedDoubleCover

/-!
# Branched double covers

* The map `(y, z) ↦ (y, z²)` is a double cover branched along `z = 0`
  (`Published3.BranchedDoubleCover.prod_sq`).
* The double covers of 3-dimensional spaces branched along curves are branched double covers
  (`Published3.BranchedDoubleCover.of_isDoubleBranchedCover`).
* The preimages of the neighbourhoods of a point of the branch set form a basis of neighbourhoods of
  the point over it (`Published3.BranchedDoubleCover.exists_preimage_subset`).
-/

namespace Published3.BranchedDoubleCover

open Set Topology SquareSection

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- A branched double cover is surjective. -/
theorem surjective (h : IsBranchedDoubleCover p B) : Function.Surjective p := fun x => by
  by_cases hx : x ∈ B
  · exact (h.2.2 x hx).1.exists
  · exact ⟨((h.2.1 x hx).fiberHomeomorph 0).1, ((h.2.1 x hx).fiberHomeomorph 0).2⟩

/-- The branch set is closed. -/
theorem isClosed (h : IsBranchedDoubleCover p B) : IsClosed B := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [(h.2.1 x hx).eventually] with y hy hyB
  obtain ⟨z, hz, hu⟩ := (h.2.2 y hyB).1
  have h1 : Nat.card (p ⁻¹' {y}) = 1 := by
    have : Unique (p ⁻¹' {y}) :=
      { default := ⟨z, hz⟩
        uniq := fun w => Subtype.ext (hu w w.2) }
    exact Nat.card_unique
  have h2 : Nat.card (p ⁻¹' {y}) = 2 := by simpa using hy.natCard_fiber
  omega

/-- The preimages of the neighbourhoods of a point of the branch set form a basis of neighbourhoods
of the point over it. -/
theorem exists_preimage_subset (h : IsBranchedDoubleCover p B) {y : M} (hy : p y ∈ B) {V : Set M}
    (hV : V ∈ 𝓝 y) : ∃ W ∈ 𝓝 (p y), p ⁻¹' W ⊆ V := by
  refine ⟨(p '' (interior V)ᶜ)ᶜ, ?_, fun z hz => ?_⟩
  · refine (h.1.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds ?_
    rintro ⟨z, hz, e⟩
    exact hz ((h.2.2 _ hy).1.unique rfl e ▸ mem_interior_iff_mem_nhds.2 hV)
  · by_contra hzV
    exact hz ⟨z, fun hi => hzV (interior_subset hi), rfl⟩

/-- A branched double cover is an open map. -/
theorem isOpenMap (h : IsBranchedDoubleCover p B) : IsOpenMap p := by
  refine IsOpenMap.of_nhds_le fun y => Filter.le_map fun V hV => ?_
  by_cases hx : p y ∈ B
  · obtain ⟨W, hW, hWV⟩ := exists_preimage_subset h hx hV
    refine Filter.mem_of_superset hW fun x hxW => ?_
    obtain ⟨z, rfl⟩ := surjective h x
    exact mem_image_of_mem p (hWV hxW)
  · obtain ⟨_, U, hxU, hU, -, H, hH⟩ := h.2.1 _ hx
    have hc : Continuous fun u : U => (H.symm (u, (H ⟨y, hxU⟩).2) : M) :=
      continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
    have he : H.symm (⟨p y, hxU⟩, (H ⟨y, hxU⟩).2) = ⟨y, hxU⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Prod.ext (Subtype.ext (hH ⟨y, hxU⟩).symm) rfl
    refine Filter.mem_of_superset (hU.isOpenMap_subtype_val.image_mem_nhds
      (hc.continuousAt.preimage_mem_nhds (t := V) (x := ⟨p y, hxU⟩) (by simpa [he] using hV))) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, hu, by rw [← hH, H.apply_symm_apply]⟩

/-- A continuous map over `X` between the coverings of the complement of the branch set extends to a
continuous map between the branched double covers. -/
theorem exists_extension {M' : Type*} [TopologicalSpace M'] {p' : M' → X}
    (h : IsBranchedDoubleCover p B) (h' : IsBranchedDoubleCover p' B)
    {ψ : ↥(p ⁻¹' Bᶜ) → ↥(p' ⁻¹' Bᶜ)} (hψ : Continuous ψ) (hψp : ∀ a, p' (ψ a) = p a) :
    ∃ F : M → M', Continuous F ∧ (∀ y, p' (F y) = p y) ∧ ∀ a : ↥(p ⁻¹' Bᶜ), F a = ψ a := by
  classical
  let F : M → M' := fun y =>
    if hy : p y ∈ B then (h'.2.2 _ hy).1.choose else (ψ ⟨y, hy⟩ : M')
  have hF1 (y) : p' (F y) = p y := by
    by_cases hy : p y ∈ B
    · simpa only [F, dif_pos hy] using (h'.2.2 _ hy).1.choose_spec.1
    · simpa only [F, dif_neg hy] using hψp ⟨y, hy⟩
  have hF2 (a : ↥(p ⁻¹' Bᶜ)) : F a = ψ a := by
    have ha : p a ∉ B := a.2
    simp only [F, dif_neg ha]
  refine ⟨F, continuous_iff_continuousAt.2 fun y => ?_, hF1, hF2⟩
  by_cases hy : p y ∈ B
  · intro V hV
    obtain ⟨W, hW, hWV⟩ := exists_preimage_subset h' (by rwa [hF1]) hV
    rw [hF1] at hW
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (h.1.continuous.continuousAt.preimage_mem_nhds hW) fun z hz => ?_
    exact hWV (by rwa [mem_preimage, hF1])
  · have h1 : ContinuousAt (F ∘ (Subtype.val : ↥(p ⁻¹' Bᶜ) → M)) ⟨y, hy⟩ := by
      rw [show F ∘ (Subtype.val : ↥(p ⁻¹' Bᶜ) → M) = fun a => (ψ a : M') from funext hF2]
      exact (continuous_subtype_val.comp hψ).continuousAt
    exact ((isClosed h).isOpen_compl.preimage
      h.1.continuous).isOpenEmbedding_subtypeVal.continuousAt_iff.1 h1

/-- The map `(y, z) ↦ (y, z²)` is a double cover branched along the set of the points `(y, 0)`. -/
theorem prod_sq (Y : Type*) [TopologicalSpace Y] [T2Space Y] :
    IsBranchedDoubleCover (fun q : Y × ℂ => (q.1, q.2 ^ 2)) {q | q.2 = 0} := by
  refine ⟨isProperMap_id.prodMap BranchedCover.isProperMap_sq,
    fun x hx => BranchedCover.isEvenlyCovered_prod_sq hx, ?_⟩
  rintro ⟨y, z⟩ (rfl : z = 0)
  refine ⟨⟨(y, 0), by simp, ?_⟩, fun U hU => ?_⟩
  · rintro ⟨y', z'⟩ h
    have h1 := congrArg Prod.fst h
    have h2 : z' ^ 2 = 0 := congrArg Prod.snd h
    exact Prod.ext h1 (by simpa using h2)
  · obtain ⟨r, hr, hrU⟩ := exists_circle (V := Prod.mk y ⁻¹' U)
      (ContinuousAt.preimage_mem_nhds (by fun_prop) hU)
    exact not_exists_section (p := fun q : Y × ℂ => (q.1, q.2 ^ 2)) hr (c := fun z => (y, (z : ℂ)))
      (by fun_prop) hrU continuous_snd.continuousOn fun q z h => (Prod.mk.inj h).2

/-- The double covers of 3-dimensional spaces branched along curves, which in charts are the map
`(z, t) ↦ (z², t)`, are branched double covers. -/
theorem of_isDoubleBranchedCover (h : Manifold3.IsDoubleBranchedCover p B) :
    IsBranchedDoubleCover p B := by
  refine ⟨BranchedCover.isProperMap_of_isDoubleBranchedCover h, h.1, fun b hb =>
    ⟨BranchedCover.existsUnique_of_mem h hb, fun U hU => ?_⟩⟩
  obtain ⟨e, e', hbs, hs, ht, hcomm, hB⟩ := BranchedCover.exists_charts_sq h hb
  have hV : (fun z : ℂ => (z, (e' b).2)) ⁻¹' (e'.symm ⁻¹' U ∩ e'.target) ∈ 𝓝 0 := by
    refine ContinuousAt.preimage_mem_nhds (by fun_prop) ?_
    rw [show ((0 : ℂ), (e' b).2) = e' b from Prod.ext ((hB b hbs).1 hb).symm rfl]
    refine Filter.inter_mem ?_ (e'.open_target.mem_nhds (e'.map_source hbs))
    exact (e'.continuousAt_symm (e'.map_source hbs)).preimage_mem_nhds (by rwa [e'.left_inv hbs])
  obtain ⟨r, hr, hrV⟩ := exists_circle hV
  have hpe (y) (z : Metric.sphere (0 : ℂ) r) (hy : p y = e'.symm (z, (e' b).2)) :
      y ∈ e.source := by
    rw [hs, mem_preimage, hy]
    exact e'.map_target (hrV z).1.2
  refine not_exists_section hr (c := fun z => e'.symm (z, (e' b).2))
    (e'.continuousOn_symm.comp_continuous (by fun_prop) fun z => (hrV z).1.2)
    (fun z => ⟨(hrV z).1.1, fun hzB => ?_⟩) (k := fun y => (e y).1) ?_ fun y z hy => ?_
  · have h1 := (hB _ (e'.map_target (hrV z).1.2)).1 hzB
    rw [e'.right_inv (hrV z).1.2] at h1
    exact (hrV z).2 h1
  · refine continuous_fst.comp_continuousOn (e.continuousOn.mono ?_)
    rintro y ⟨z, hy⟩
    exact hpe y z hy.symm
  · have h1 := hcomm y (hpe y z hy)
    rw [hy, e'.right_inv (hrV z).1.2] at h1
    exact (congrArg Prod.fst h1).symm

section Ball

open scoped Manifold ContDiff
open Metric

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 4) N]
  [IsManifold (𝓡∂ 4) 1 N] {o : Manifold.Orientation (𝓡∂ 4) N} {π : N → EuclideanSpace ℝ (Fin 4)}
  {F : Set (EuclideanSpace ℝ (Fin 4))}

/-- The smooth double covers of the 4-ball branched along properly embedded surfaces are branched
double covers of the ball. -/
theorem of_isBranchedDoubleCoverOfBall (h : Manifold.IsBranchedDoubleCoverOfBall o π F) :
    IsBranchedDoubleCover ((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).restrictPreimage π)
      {x | (x : EuclideanSpace ℝ (Fin 4)) ∈ F} := by
  obtain ⟨hT, hK, hπ, hrange, -, hev, -, hF⟩ := h
  have hpre : CompactSpace ↥(π ⁻¹' closedBall 0 1) :=
    isCompact_iff_compactSpace.1 (isClosed_closedBall.preimage hπ.continuous).isCompact
  refine ⟨hπ.continuous.restrictPreimage.isProperMap, fun x hx => hev x hx, fun b hb => ?_⟩
  obtain ⟨φ, -, hbs, hball, hFφ, e, -, hes, het, heq⟩ := hF b hb
  obtain ⟨-, h0, h2, h3⟩ := hFφ.subset ⟨b, ⟨hbs, hb⟩, rfl⟩
  obtain ⟨q₀, hq₀⟩ : (b : EuclideanSpace ℝ (Fin 4)) ∈ range π := hrange.symm ▸ b.2
  -- the points over `b` have the coordinates of `b`
  have key : ∀ q, π q = b → q ∈ e.source ∧ e.extend (𝓡∂ 4) q = φ b := fun q hq => by
    have hqs : q ∈ e.source := by
      rw [hes, mem_preimage, hq]
      exact hbs
    refine ⟨hqs, ?_⟩
    have hk := heq q hqs
    rw [hq] at hk
    generalize e.extend (𝓡∂ 4) q = w at hk
    rw [hk] at h2 h3
    simp [Manifold.IsBranchedDoubleCoverOfBall.normalSquare] at h2 h3
    have hw2 : w 2 = 0 := by rcases h3 with h | h <;> nlinarith
    have hw3 : w 3 = 0 := by rcases h3 with h | h <;> nlinarith
    rw [hk]
    ext i
    fin_cases i <;> simp [Manifold.IsBranchedDoubleCoverOfBall.normalSquare, hw2, hw3]
  refine ⟨⟨⟨q₀, by rw [mem_preimage, hq₀]; exact b.2⟩, Subtype.ext hq₀, fun q hq => ?_⟩,
    fun U hU => ?_⟩
  · have hq' := key q (congrArg Subtype.val hq)
    refine Subtype.ext ((e.extend (𝓡∂ 4)).injOn ?_ ?_ (hq'.2.trans (key q₀ hq₀).2.symm)) <;>
      rw [OpenPartialHomeomorph.extend_source]
    · exact hq'.1
    · exact (key q₀ hq₀).1
  · -- a small circle around the branch set in the coordinates `φ`
    obtain ⟨V, hV, hVU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    let m : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => !₂[φ b 0, φ b 1, z.re, z.im]
    have hm : Continuous m := by fun_prop
    let k : EuclideanSpace ℝ (Fin 4) → ℂ := fun v => (v 2 : ℂ) + v 3 * Complex.I
    have hk : Continuous k := by fun_prop
    have hm0 : m 0 = φ b := by
      ext i
      fin_cases i <;> simp [m, h2, h3]
    have hW : m ⁻¹' (φ.symm ⁻¹' V ∩ φ.target) ∈ 𝓝 0 := by
      refine hm.continuousAt.preimage_mem_nhds ?_
      rw [hm0]
      refine Filter.inter_mem ?_ (φ.open_target.mem_nhds (φ.map_source hbs))
      exact (φ.continuousAt_symm (φ.map_source hbs)).preimage_mem_nhds (by rwa [φ.left_inv hbs])
    obtain ⟨r, hr, hrW⟩ := exists_circle hW
    have hmb (z : sphere (0 : ℂ) r) : φ.symm (m z) ∈ closedBall 0 1 := by
      obtain ⟨x, ⟨hxs, hx⟩, hxm⟩ := hball.symm.subset ⟨(hrW z).1.2, h0⟩
      rwa [← hxm, φ.left_inv hxs]
    have hqe (q : ↥(π ⁻¹' closedBall 0 1)) (z : sphere (0 : ℂ) r) (hq : π q = φ.symm (m z)) :
        (q : N) ∈ (e.extend (𝓡∂ 4)).source := by
      rw [OpenPartialHomeomorph.extend_source, hes, mem_preimage, hq]
      exact φ.map_target (hrW z).1.2
    refine not_exists_section hr (c := fun z => ⟨φ.symm (m z), hmb z⟩)
      ((φ.continuousOn_symm.comp_continuous (by fun_prop) fun z => (hrW z).1.2).subtype_mk _)
      (fun z => ⟨hVU (hrW z).1.1, fun hzF => ?_⟩)
      (k := fun q => k (e.extend (𝓡∂ 4) q)) ?_ fun q z hq => ?_
    · have h1 := (hFφ.subset ⟨_, ⟨φ.map_target (hrW z).1.2, hzF⟩, rfl⟩).2.2
      rw [φ.right_inv (hrW z).1.2] at h1
      exact (hrW z).2 (Complex.ext h1.1 h1.2)
    · refine hk.comp_continuousOn ((e.continuousOn_extend (I := 𝓡∂ 4)).comp
        continuous_subtype_val.continuousOn ?_)
      rintro q ⟨z, hz⟩
      exact hqe q z (congrArg Subtype.val hz).symm
    · have h1 := heq q (by simpa using hqe q z (congrArg Subtype.val hq))
      rw [show π q = φ.symm (m z) from congrArg Subtype.val hq, φ.right_inv (hrW z).1.2] at h1
      have h2 : (z : ℂ).re = _ := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h1
      have h3 : (z : ℂ).im = _ := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h1
      refine Complex.ext ?_ ?_
      · rw [h2]
        simp [k, pow_two, Manifold.IsBranchedDoubleCoverOfBall.normalSquare]
      · rw [h3]
        simp [k, pow_two, Manifold.IsBranchedDoubleCoverOfBall.normalSquare]
        ring

end Ball

end Published3.BranchedDoubleCover
