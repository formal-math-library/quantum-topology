/-
What the bands about flat discs leave is the manifold cut along the discs.
-/
import Canon.Lemmas.Links5.Proofs.CutAlongDiscs.Collapse
import Canon.Lemmas.Links5.Proofs.CutAlongDiscs.Surface

/-!
# The complement of the bands and the manifold cut along the discs

`NormalSurfaces.Retriangulate.cutComplement V x` is what open bands about the flat discs of the
numbers `x` leave of the tetrahedra with the corner labels `V`.  Where the tetrahedra fill a
3-manifold, the flat discs are a properly embedded surface and this is the manifold cut along it in
the sense of `Manifold3.IsCutAlongSurface`, and of `Manifold3.IsCutAlong` if the surface is
two-sided.

## Main results

* `Links5.isCutAlongSurface_flatSet_iff`: cutting along the discs leaves what the bands leave.
* `Links5.isCutAlong_flatSet_of_isTwoSided`: so does removing a product neighbourhood.
-/

open Set Function Topology Filter NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy Manifold3

noncomputable section

namespace Links5

/-- If a space can be cut along `S`, a map from a compact space that is two-to-one over `S` and
one-to-one elsewhere cuts along `S` when the part off `S` is dense. -/
theorem isCutAlongSurface_of_dense {M X Y : Type*} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S : Set M} {π : X → M}
    {ρ : Y → M} (hπ : IsCutAlongSurface S π) (hρ : Continuous ρ) (hs : Surjective ρ)
    (hinj : InjOn ρ (ρ ⁻¹' S)ᶜ) (htwo : ∀ y ∈ S, (ρ ⁻¹' {y}).ncard = 2)
    (hd : Dense (ρ ⁻¹' S)ᶜ) : IsCutAlongSurface S ρ := by
  obtain ⟨hK, hX, hc, hsπ, hiπ, hb, h2, -⟩ := id hπ
  obtain ⟨f, hf, hfπ⟩ := IsCutAlongSurface.exists_continuous_over hX hc hb hρ hs hinj htwo
  have hsurj : Surjective f := by
    rw [← range_eq_univ, ← (isCompact_range hf).isClosed.closure_eq]
    refine (hd.mono fun y hy => ?_).closure_eq
    obtain ⟨x, hx⟩ := hsπ (ρ y)
    exact ⟨x, hinj (fun h => hy (by rwa [mem_preimage, hfπ, hx] at h)) hy ((hfπ x).trans hx)⟩
  have hfinj : Injective f := fun a b hab => by
    have he : π a = π b := by rw [← hfπ, ← hfπ, hab]
    by_cases ha : π a ∈ S
    · have himg : f '' (π ⁻¹' {π a}) = ρ ⁻¹' {π a} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact (hfπ x).trans hx
        · intro hy
          obtain ⟨x, rfl⟩ := hsurj y
          exact ⟨x, (hfπ x).symm.trans hy, rfl⟩
      have hfi : InjOn f (π ⁻¹' {π a}) := injOn_of_ncard_image_eq
        (by rw [himg, htwo _ ha, h2 _ ha])
        (finite_of_ncard_ne_zero (by rw [h2 _ ha]; exact two_ne_zero))
      exact hfi (mem_singleton _) he.symm hab
    · exact hiπ ha (show π b ∉ S from he ▸ ha) he
  have : T2Space X := hX.t2Space
  let e : X ≃ₜ Y := (Equiv.ofBijective f ⟨hfinj, hsurj⟩).toHomeomorphOfIsInducing
    (hf.isClosedEmbedding hfinj).isInducing
  exact hπ.of_homeomorph_over e.symm fun y => by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply]
    exact (hfπ x).symm

variable {d : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (d.1 + 1)}
  {x : Fin m × Fin 10 → ℕ}
  (hspace : tetrahedraSpace d = ⋃ t, (fun v : stdSimplex ℝ (Fin 4) => placeMap V t v) '' univ)
  (hx : IsLabelledNumbers V x)

include hspace in
/-- What the bands leave lies in the space. -/
theorem cutComplement_subset : cutComplement V x ⊆ tetrahedraSpace d := fun p hp => by
  obtain ⟨t, v, -, hv⟩ := mem_iUnion.1 hp
  exact hspace.superset (mem_iUnion.2 ⟨t, v, mem_univ _, hv⟩)

/-- What the bands leave is compact. -/
theorem isCompact_cutComplement : IsCompact (cutComplement V x) := by
  refine isCompact_iUnion fun t => IsCompact.image (IsClosed.isCompact ?_)
    ((placeMap V t).continuous_of_finiteDimensional.comp continuous_subtype_val)
  rw [isClosed_compl_iff, show flatBand x t {r | |r| < 1 / 4} = ⋃ (k : Fin 7) (j : ℕ)
      (_ : j < x (t, k.castLE (by norm_num))),
        {y : stdSimplex ℝ (Fin 4) | |discLevel x t k y - (j + 1)| < 1 / 4} by
    ext y
    simp [flatBand]]
  exact isOpen_iUnion fun k => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
    isOpen_lt ((continuous_discLevel x t k).sub continuous_const).abs continuous_const

include hspace hx in
/-- **Pushing the bands together cuts along the flat discs.** -/
theorem exists_isCutAlongSurface_flatSet
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) :
    ∃ π : cutComplement V x → tetrahedraSpace d,
      (∀ p, (π p : Fin (d.1 + 1) → ℝ) = collapse V x p) ∧ IsCutAlongSurface (flatSet V x) π := by
  have htet : ∀ q : tetrahedraSpace d, ∃ t, ∃ v : stdSimplex ℝ (Fin 4),
      placeMap V t v = (q : Fin (d.1 + 1) → ℝ) := fun q => by
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using q.2
    exact ⟨t, v, hv⟩
  have hsub := cutComplement_subset (x := x) hspace
  let π : cutComplement V x → tetrahedraSpace d := fun p =>
    ⟨collapse V x p, collapse_mem hx hspace (hsub p.2)⟩
  refine ⟨π, fun _ => rfl, ?_⟩
  have : CompactSpace (cutComplement V x) := isCompact_iff_compactSpace.1 isCompact_cutComplement
  have := hM.t2Space
  -- the preimages of a point near the discs
  have hfib : ∀ (q : tetrahedraSpace d) {w : Fin (d.1 + 1) → ℝ}, IsOffset V x w q →
      ∀ p : cutComplement V x, π p = q ↔ ∃ r, 1 / 4 ≤ |r| ∧ |r| < 1 / 2 ∧
        pinch r = ∑ i, (q : Fin (d.1 + 1) → ℝ) i * w i ∧ slide w q r = p := fun q w hw p => by
    rw [← collapse_eq_iff hx hspace (hsub p.2) q.2 hw, and_iff_right p.2]
    exact Subtype.ext_iff
  have hslide : ∀ (q : tetrahedraSpace d) {w : Fin (d.1 + 1) → ℝ}, IsOffset V x w q →
      ∀ r, 1 / 4 ≤ |r| → |r| < 1 / 2 → slide w q r ∈ cutComplement V x := fun q w hw r h1 h2 => by
    obtain ⟨t, v, hv⟩ := htet q
    obtain ⟨hw', u, hu⟩ := hw.isOffset_slide hx hv h2
    have hmem := hspace.superset (mem_iUnion.2 ⟨t, u, mem_univ _, hu⟩)
    rwa [hw'.mem_cutComplement_iff hx hspace hmem, (hw.isBetween hx hv).1.level_slide]
  have hfar : ∀ q : tetrahedraSpace d, (¬∃ w, IsOffset V x w (q : Fin (d.1 + 1) → ℝ)) →
      ∀ p : cutComplement V x, π p = q ↔ (p : Fin (d.1 + 1) → ℝ) = q := fun q hq p => by
    rw [← collapse_eq_iff_of_not hx hspace (hsub p.2) hq]
    exact Subtype.ext_iff
  have hnear : ∀ q ∈ flatSet V x, ∃ w, IsOffset V x w (q : Fin (d.1 + 1) → ℝ) ∧
      ∑ i, (q : Fin (d.1 + 1) → ℝ) i * w i = 0 := fun q hq => by
    obtain ⟨t, v, hband, hv⟩ := id hq
    obtain ⟨w, hw⟩ := exists_isOffset hx hspace
      (show v ∈ flatBand x t {r | |r| < 1 / 2} from hband.imp fun k h => h.imp fun j h =>
        ⟨h.1, by rw [mem_singleton_iff.1 h.2]; norm_num⟩)
    rw [hv] at hw
    exact ⟨w, hw, (mem_flatSet_iff hspace hx hw).1 hq⟩
  refine isCutAlongSurface_of_dense (isCutAlongSurface_pathClosure hspace hx hM) ?_ (fun q => ?_)
    (fun p hp p' hp' he => ?_) (fun q hq => ?_) fun p => ?_
  · exact ((continuous_collapse hx hspace).comp
      (continuous_subtype_val.subtype_mk fun p => hsub p.2)).subtype_mk _
  · by_cases h : ∃ w, IsOffset V x w (q : Fin (d.1 + 1) → ℝ)
    · obtain ⟨w, hw⟩ := h
      obtain ⟨t, v, hv⟩ := htet q
      obtain ⟨r, h1, h2, h3⟩ := exists_pinch_eq (hw.isBetween hx hv).2
      exact ⟨⟨_, hslide q hw r h1 h2⟩, (hfib q hw _).2 ⟨r, h1, h2, h3, rfl⟩⟩
    · exact ⟨⟨q, mem_cutComplement_of_not hx hspace q.2 h⟩, (hfar q h _).2 rfl⟩
  · by_cases h : ∃ w, IsOffset V x w (π p : Fin (d.1 + 1) → ℝ)
    · obtain ⟨w, hw⟩ := h
      obtain ⟨r, h1, h2, h3, h4⟩ := (hfib _ hw p).1 rfl
      obtain ⟨r', h1', h2', h3', h4'⟩ := (hfib _ hw p').1 he.symm
      have h0 : pinch r ≠ 0 := fun h0 =>
        hp ((mem_flatSet_iff hspace hx hw).2 (h3.symm.trans h0))
      rw [Subtype.ext_iff, ← h4, ← h4', eq_of_pinch_eq h1 h1' (h3.trans h3'.symm) h0]
    · exact Subtype.ext (((hfar _ h p).1 rfl).trans ((hfar _ h p').1 he.symm).symm)
  · obtain ⟨w, hw, h0⟩ := hnear q hq
    obtain ⟨t, v, hv⟩ := htet q
    have hb := (hw.isBetween hx hv).1
    have h4 : ∀ {r : ℝ}, |r| = 1 / 4 → |r| < 1 / 2 := fun h => h.trans_lt (by norm_num)
    have h1 : |(1 / 4 : ℝ)| = 1 / 4 := abs_of_pos (by norm_num)
    have h2 : |(-(1 / 4) : ℝ)| = 1 / 4 := (abs_neg _).trans h1
    refine ncard_eq_two.2 ⟨⟨_, hslide q hw (1 / 4) h1.ge (h4 h1)⟩,
      ⟨_, hslide q hw (-(1 / 4)) h2.ge (h4 h2)⟩, fun h => ?_, ?_⟩
    · have := congrArg (fun p : Fin (d.1 + 1) → ℝ => ∑ i, p i * w i) (Subtype.ext_iff.1 h)
      simp only [hb.level_slide] at this
      norm_num at this
    · ext p
      refine (hfib q hw p).trans ⟨fun ⟨r, hr, _, hs, hp⟩ => ?_, ?_⟩
      · rw [h0, pinch_eq_zero_iff hr] at hs
        rcases eq_or_eq_neg_of_abs_eq hs with rfl | rfl
        exacts [Or.inl (Subtype.ext hp.symm), Or.inr (Subtype.ext hp.symm)]
      · rintro (rfl | rfl)
        · exact ⟨_, h1.ge, h4 h1, h0.symm ▸ (pinch_eq_zero_iff h1.ge).2 h1, rfl⟩
        · exact ⟨_, h2.ge, h4 h2, h0.symm ▸ (pinch_eq_zero_iff h2.ge).2 h2, rfl⟩
  · by_cases hp : π p ∈ flatSet V x
    · obtain ⟨w, hw, h0⟩ := hnear _ hp
      obtain ⟨t, v, hv⟩ := htet (π p)
      have hb := (hw.isBetween hx hv).1
      obtain ⟨r, hr, hr2, hs, hrp⟩ := (hfib _ hw p).1 rfl
      rw [h0, pinch_eq_zero_iff hr] at hs
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨O, hO, hOU⟩ := (mem_nhds_induced _ _ _).1 hU
      have hcont : ContinuousAt (fun δ : ℝ => slide w (π p : Fin (d.1 + 1) → ℝ) (r * (1 + δ))) 0 :=
        (hb.continuousAt_slide (r * (1 + 0))).comp
          (f := fun δ : ℝ => ((π p : Fin (d.1 + 1) → ℝ), r * (1 + δ))) (by fun_prop)
      have hO' : O ∈ 𝓝 (slide w (π p : Fin (d.1 + 1) → ℝ) (r * (1 + 0))) := by
        rwa [add_zero, mul_one, hrp]
      obtain ⟨δ, hδ, hδ0, hδ1⟩ := (((hcont.eventually hO').filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
      have hrδ : |r * (1 + δ)| = (1 + δ) / 4 := by
        rw [abs_mul, hs, abs_of_pos (by linarith)]
        ring
      obtain ⟨hw', u, hu⟩ := hw.isOffset_slide hx hv (c := r * (1 + δ)) (by rw [hrδ]; linarith)
      refine ⟨⟨_, hslide _ hw (r * (1 + δ)) (by rw [hrδ]; linarith) (by rw [hrδ]; linarith)⟩,
        hOU hδ, fun hS => ?_⟩
      obtain ⟨h1, -, h3⟩ := hw'.collapse hx hu
      have h4 := h3.symm.trans ((mem_flatSet_iff hspace hx h1).1 hS)
      rw [hb.level_slide, pinch_eq_zero_iff (by rw [hrδ]; linarith), hrδ] at h4
      linarith
    · exact subset_closure hp

include hspace hx in
/-- **The manifold cut along the flat discs is what the bands leave**, up to a unique
homeomorphism over the manifold. -/
theorem isCutAlongSurface_flatSet_iff
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) {X : Type*} [TopologicalSpace X]
    {π : X → tetrahedraSpace d} :
    IsCutAlongSurface (flatSet V x) π ↔
      ∃ h : X ≃ₜ cutComplement V x, ∀ a, collapse V x (h a) = π a := by
  have := hM.t2Space
  obtain ⟨ρ, hρ, hcut⟩ := exists_isCutAlongSurface_flatSet hspace hx hM
  refine ⟨fun h => ?_, fun ⟨h, hh⟩ => hcut.of_homeomorph_over h fun a =>
    Subtype.ext ((hρ _).trans (hh a))⟩
  obtain ⟨h, hh, -⟩ := h.existsUnique_homeomorph hcut
  exact ⟨h, fun a => (hρ _).symm.trans (congrArg Subtype.val (hh a))⟩

include hspace hx in
/-- **Beside a choice of sides the bands are an open product neighbourhood of the discs.** -/
theorem isCutAlong_flatSet (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {ν : Fin m × Fin 7 × ℕ → Bool} (hν : IsEdgeSideChoice V x ν) :
    IsCutAlong (flatSet V x) (Subtype.val ⁻¹' cutComplement V x) := by
  obtain ⟨g, z, μ, i, hz, hμ, hi, hzx, hrange, hplace⟩ := exists_flatHalf hspace hM hx hν
  obtain ⟨h1, h2, -, -⟩ := band_symm_small (c := 1 / 4) (by norm_num)
  have hS : flatSet V x = i ⁻¹' flatSurface z g := by
    ext p
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
    rw [mem_preimage, ← hz.flatSlab_singleton,
      mem_flatSlab_iff_of_placeMap hz hzx hplace (by simp) (by simp) hv]
    exact ⟨fun ⟨u, w, hw, hu⟩ => (hx.mem_flatBand_iff (by simp) (by simp) (hv.trans hu.symm)).1 hw,
      fun h => ⟨t, v, h, hv⟩⟩
  have hcut : Subtype.val ⁻¹' cutComplement V x = i ⁻¹' (flatSlab g z {r | |r| < 1 / 4})ᶜ := by
    ext p
    obtain ⟨t, v, -, hv⟩ := by simpa only [hspace, mem_iUnion, mem_image] using p.2
    rw [mem_preimage, mem_preimage, mem_compl_iff,
      mem_flatSlab_iff_of_placeMap hz hzx hplace h1 h2 hv]
    refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨t, v, h, hv⟩⟩
    obtain ⟨u, w, hw, hu⟩ := mem_iUnion.1 h
    exact fun h => hw ((hx.mem_flatBand_iff h1 h2 (hv.trans hu.symm)).2 h)
  rw [hS, hcut]
  exact isCutAlong_preimage_flatSlab hz hμ hi hrange

/-- **A listed manifold cut along two-sided flat discs is what the bands leave.** -/
theorem isCutAlong_flatSet_of_isTwoSided {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hlab : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hx : IsLabelledNumbers V x)
    (h : IsTwoSided (flatSet V x)) :
    IsCutAlong (flatSet V x) (Subtype.val ⁻¹' cutComplement V x) := by
  obtain ⟨V₀, hlab₀, -, -, -, -, hspace⟩ := Haken.exists_cornerLabels hd
  obtain rfl : V = V₀ :=
    funext fun t => funext fun b => Fin.ext ((hlab t b).symm.trans (hlab₀ t b))
  obtain ⟨ν, hν⟩ := exists_isEdgeSideChoice_of_isTwoSided hd hlab hx h
  exact isCutAlong_flatSet hspace hx hM hν

end Links5
