import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Bridge.Proofs.Manifold3.InnermostDisc
import Canon.Lemmas.Links3.Proofs.Manifold3.ProperSurface
import Canon.Manifold3.Hierarchy.Proofs.First.SimplyConnectedTwoSided
import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.DiscProductRegion

/-!
# A disc and a disc in the boundary form a flat sphere

Let a properly embedded disc of a 3-manifold have the same rim as a disc in the boundary.  The two
discs form a sphere that touches the boundary, with a right angle along the rim.  In the manifold
with an open collar attached this sphere is locally flat: near the rim a bicollar of the first disc
and the attached collar give coordinates in which the sphere is a right angle times a line.

## Main results

* `Published3.Links.bicollar_mem_range_iff`: the disc in the boundary, seen in the bicollar.
* `Published3.Links.isProperSubmanifold_image_incl`: the two discs form a flat surface.
-/

noncomputable section

open Set Metric Topology

namespace Published3.Links

open Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- Let a bicollar of a disc stay, on its positive side over the rim, off a disc in the boundary
with the same rim.  Then its points on that disc are those over the rim at a level that is not
positive. -/
theorem bicollar_mem_range_iff [T2Space M] (hS : IsProperlyEmbeddedSurface S)
    (hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M)) {f g : planeDisc → M}
    (hf : IsEmbedding f) (hfS : range f = S) (hfb : ∀ p, f p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1)
    (hg : IsBoundaryDisc S g) (hfrim : f '' {p | ‖p.1‖ = 1} = discRim g)
    {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c) (hc0 : ∀ x : S, c (x, ⟨0, by simp⟩) = x)
    (hout : ∀ p : S × Ioo (-1 : ℝ) 1, (p.1 : M) ∈ manifoldBoundary 3 M → 0 < (p.2 : ℝ) →
      c p ∉ range g) (p : S × Ioo (-1 : ℝ) 1) :
    c p ∈ range g ↔ (p.1 : M) ∈ manifoldBoundary 3 M ∧ (p.2 : ℝ) ≤ 0 := by
  have hb := fun p => hS.bicollar_mem_boundary_iff hc p
  have hrim : ∀ q, g q ∈ S ↔ ‖q.1‖ = 1 := fun q => by
    rw [← mem_preimage, hg.preimage_eq]
    rfl
  refine ⟨fun h => ?_, fun ⟨hp, ht⟩ => ?_⟩
  · have hp := (hb p).1 (hg.range_subset h)
    exact ⟨hp, not_lt.1 fun ht => hout p hp ht h⟩
  rcases ht.eq_or_lt with h0 | h0
  · obtain ⟨x, t⟩ := p
    obtain rfl : t = ⟨0, by simp⟩ := Subtype.ext h0
    obtain ⟨q, hq⟩ := hfS.superset x.2
    rw [hc0, ← hq]
    exact image_subset_range _ _ (hfrim.subset ⟨q, (hfb q).1 (hq ▸ hp), rfl⟩)
  let T := manifoldBoundary 3 M
  let g' : planeDisc → T := fun p => ⟨g p, hg.range_subset (mem_range_self p)⟩
  have hg' : IsEmbedding g' := hg.isEmbedding.codRestrict T fun p =>
    hg.range_subset (mem_range_self p)
  let ι : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → planeDisc := inclusion sphere_subset_closedBall
  let fS : planeDisc → S := fun p => ⟨f p, hfS.subset (mem_range_self p)⟩
  let Jm : Set (Ioo (-1 : ℝ) 1) := {t | (t : ℝ) < 0}
  let band : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Jm → T := fun q =>
    ⟨c (fS (ι q.1), q.2), (hb _).2 ((hfb _).2 (mem_sphere_zero_iff_norm.1 q.1.2))⟩
  have hband : Continuous band := (hc.continuous.comp
    (((hf.continuous.comp ((continuous_inclusion sphere_subset_closedBall).comp
      continuous_fst)).subtype_mk _).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPathConnected_sphere
      (E := EuclideanSpace ℝ (Fin 2)) (by rw [← Module.finrank_eq_rank]; simp) 0
        zero_le_one).isConnected.isPreconnected
  have : PreconnectedSpace Jm := isPreconnected_iff_preconnectedSpace.1 <|
    IsInducing.subtypeVal.isPreconnected_image.1 (by
      convert isPreconnected_Ioo (a := (-1 : ℝ)) (b := 0)
      ext t
      exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨s.2.1, hs⟩,
        fun ht => ⟨⟨t, ht.1, by linarith [ht.2]⟩, ht.2, rfl⟩⟩)
  obtain ⟨q₁, hq₁⟩ := hfS.superset p.1.2
  have hq₁n : ‖q₁.1‖ = 1 := (hfb q₁).1 (hq₁ ▸ hp)
  have hpband : c p = band (⟨q₁.1, mem_sphere_zero_iff_norm.2 hq₁n⟩, ⟨p.2, h0⟩) :=
    congrArg c (Prod.ext (Subtype.ext hq₁.symm) rfl)
  have hW := (isOpen_image_openDisc hsur hg'.continuous hg'.injective).1
  rcases (isPreconnected_range hband).subset_or_subset hW
    (isCompact_range hg'.continuous).isClosed.isOpen_compl
    (disjoint_left.2 fun x hx hx' => hx' (image_subset_range _ _ hx)) (by
      rintro _ ⟨q, rfl⟩
      refine (em (band q ∈ range g')).imp ?_ id
      rintro ⟨r, hr⟩
      refine ⟨r, ((mem_closedBall_zero_iff.1 r.2).eq_or_lt).resolve_left fun h => ?_, hr⟩
      have hval : g r = c (fS (ι q.1), q.2) := congrArg Subtype.val hr
      have hq2 := hc.injective (hc0 ⟨_, hval ▸ (hrim r).2 h⟩)
      exact absurd (congrArg Subtype.val (Prod.ext_iff.1 hq2).2.symm)
        (show (q.2.1 : ℝ) < 0 from q.2.2).ne) with h | h
  · obtain ⟨r, -, hr⟩ := h ⟨_, rfl⟩
    rw [hpband, ← hr]
    exact ⟨r, rfl⟩
  -- otherwise no point of the disc near a rim point is inside
  exfalso
  obtain ⟨r₀, hr₀⟩ : ∃ q : planeDisc, ‖q.1‖ = 1 :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp⟩
  have hmem : g r₀ ∈ range c := ⟨(⟨g r₀, (hrim r₀).2 hr₀⟩, ⟨0, by simp⟩), hc0 _⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[<] 1, ∃ r : planeDisc, ‖r.1‖ < 1 ∧ g r ∈ range c := by
    let γ : ℝ → planeDisc := fun s => ⟨max 0 (min s 1) • r₀.1, by
      rw [mem_closedBall_zero_iff, norm_smul, hr₀, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _)⟩
    have hγ : Continuous γ := by fun_prop
    have h1 : γ 1 = r₀ := Subtype.ext (by simp [γ])
    have := ((hg.isEmbedding.continuous.comp hγ).tendsto 1).eventually
      (hc.isOpen_range.mem_nhds (by rw [Function.comp_apply, h1]; exact hmem))
    filter_upwards [this.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs1
    refine ⟨γ s, ?_, hs⟩
    show ‖max 0 (min s 1) • r₀.1‖ < 1
    rw [norm_smul, hr₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_lt one_pos (min_lt_of_left_lt hs1)
  obtain ⟨s, r, hr1, ⟨x, t⟩, hx⟩ := hev.exists
  have hxT : (x : M) ∈ manifoldBoundary 3 M :=
    (hb (x, t)).1 (hx ▸ hg.range_subset (mem_range_self r))
  rcases lt_trichotomy (t : ℝ) 0 with ht | ht | ht
  · obtain ⟨q, hq⟩ := hfS.superset x.2
    have hqn : ‖q.1‖ = 1 := (hfb q).1 (hq ▸ hxT)
    refine h ⟨(⟨q.1, mem_sphere_zero_iff_norm.2 hqn⟩, ⟨t, ht⟩), rfl⟩ ⟨r, Subtype.ext ?_⟩
    show g r = c (fS q, t)
    rw [← hx]
    exact congrArg c (Prod.ext (Subtype.ext hq.symm) rfl)
  · obtain rfl : t = ⟨0, by simp⟩ := Subtype.ext ht
    rw [hc0] at hx
    exact hr1.ne ((hrim r).1 (hx ▸ x.2))
  · exact hout _ hxT ht ⟨r, hx.symm⟩

/-- The homeomorphism of `ℝ³` that flattens a right angle. -/
def flattenAngle : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 0 + v 2, v 1, min (v 0) (-v 2)]
  invFun w := !₂[w 2 + max (w 0) 0, w 1, -(w 2 + max (-w 0) 0)]
  left_inv v := by
    ext i
    rcases le_total (v 0) (-v 2) with h | h
    · fin_cases i
      · simp [min_eq_left h, max_eq_right (by linarith : v 0 + v 2 ≤ 0)]
      · simp
      · simp [min_eq_left h, max_eq_left (by linarith : 0 ≤ -v 2 + -v 0)]
    · fin_cases i
      · simp [min_eq_right h, max_eq_left (by linarith : 0 ≤ v 0 + v 2)]
      · simp
      · simp [min_eq_right h, max_eq_right (by linarith : -v 2 + -v 0 ≤ 0)]
  right_inv w := by
    ext i
    rcases le_total (w 0) 0 with h | h
    · fin_cases i
      · simp [max_eq_right h, max_eq_left (by linarith : 0 ≤ -w 0)]
      · simp
      · simp [h]
    · fin_cases i
      · simp [max_eq_left h, max_eq_right (by linarith : -w 0 ≤ 0)]
      · simp
      · simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A subset that is a coordinate plane in a chart to `ℝ³` is flat there. -/
theorem hasFlatChartAt_of_forall {X : Type*} [TopologicalSpace X] {A : Set X} {x : X}
    (Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3))) (hx : x ∈ Φ.source)
    (h : ∀ p ∈ Φ.source, p ∈ A ↔ Φ p 2 = 0) : TopManifold.HasFlatChartAt 3 2 A x := by
  refine ⟨Φ, hx, ?_⟩
  ext v
  rw [mem_inter_iff, TopManifold.mem_coordPlane_three_two_iff]
  constructor
  · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩
    exact ⟨Φ.map_source hp, (h p hp).1 hpS⟩
  · rintro ⟨hv, h0⟩
    exact ⟨Φ.symm v, ⟨Φ.map_target hv, (h _ (Φ.map_target hv)).2 (by rwa [Φ.right_inv hv])⟩,
      Φ.right_inv hv⟩

/-- The swap of the first and the last coordinate of `ℝ³`. -/
def swapEnds : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 2, v 1, v 0]
  invFun v := !₂[v 2, v 1, v 0]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

open OpenCollarExtension in
/-- A disc and a disc in the boundary with the same rim form a flat surface in the manifold with an
open collar attached. -/
theorem isProperSubmanifold_image_incl [T2Space M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hS : IsProperlyEmbeddedSurface S)
    (hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M)) {f g : planeDisc → M}
    (hf : IsEmbedding f) (hfS : range f = S) (hfb : ∀ p, f p ∈ manifoldBoundary 3 M ↔ ‖p.1‖ = 1)
    (hg : IsBoundaryDisc S g) (hfrim : f '' {p | ‖p.1‖ = 1} = discRim g)
    {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c) (hc0 : ∀ x : S, c (x, ⟨0, by simp⟩) = x)
    (hout : ∀ p : S × Ioo (-1 : ℝ) 1, (p.1 : M) ∈ manifoldBoundary 3 M → 0 < (p.2 : ℝ) →
      c p ∉ range g) :
    TopManifold.IsProperSubmanifold 3 2 (incl 3 M '' (S ∪ range g)) := by
  have hScl : IsCompact S := hfS ▸ isCompact_range hf.continuous
  have hgc : IsCompact (range g) := isCompact_range hg.isEmbedding.continuous
  refine ⟨by norm_num, ((hScl.union hgc).image (incl 3 M).continuous).isClosed, ?_⟩
  have hmem : ∀ p : OpenCollarExtension 3 M, p ∈ incl 3 M '' (S ∪ range g) ↔
      p.1.2 = 0 ∧ p.1.1 ∈ S ∪ range g := fun p =>
    ⟨fun ⟨x, hx, hxp⟩ => hxp ▸ ⟨rfl, hx⟩,
      fun h => ⟨p.1.1, h.2, Subtype.ext (Prod.ext rfl h.1.symm)⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  left
  by_cases hxS : x ∈ S
  · -- a chart along the bicollar, with the corner flattened
    obtain ⟨d, hd⟩ := hS.isSurface.exists_chart ⟨x, hxS⟩
    have hj : IsOpenEmbedding (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ) :=
      isOpen_Ioo.isOpenEmbedding_subtypeVal
    have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
    have : Nonempty (S × Ioo (-1 : ℝ) 1) := ⟨(⟨x, hxS⟩, ⟨0, by simp⟩)⟩
    let C := hc.toOpenPartialHomeomorph c
    let P : OpenPartialHomeomorph (S × Ioo (-1 : ℝ) 1) (EuclideanHalfSpace 3) :=
      (d.prod (hj.toOpenPartialHomeomorph _)).transHomeomorph (halfSpaceProdLine (n := 2))
    let e : OpenPartialHomeomorph M (EuclideanHalfSpace 3) := C.symm.trans P
    have hCs : ∀ q, C.symm (c q) = q := fun q => C.left_inv (mem_univ q)
    have he : ∀ p ∈ e.source, ∃ q : S × Ioo (-1 : ℝ) 1, p = c q ∧ q.1 ∈ d.source ∧
        e p = halfSpaceProdLine (d q.1, (q.2 : ℝ)) := by
      rintro p ⟨⟨q, -, rfl⟩, hp⟩
      refine ⟨q, rfl, ?_, ?_⟩
      · have hp' : C.symm (c q) ∈ P.source := hp
        rw [hCs] at hp'
        exact hp'.1
      · show P (C.symm (c q)) = _
        rw [hCs]
        rfl
    have hxe : x ∈ e.source := by
      have hx0 : x = c (⟨x, hxS⟩, ⟨0, by simp⟩) := (hc0 ⟨x, hxS⟩).symm
      refine ⟨⟨_, mem_univ _, hx0.symm⟩, ?_⟩
      show C.symm x ∈ P.source
      rw [hx0, hCs]
      exact ⟨hd, mem_univ _⟩
    refine hasFlatChartAt_of_forall ((chart hM e (incl 3 M x)).transHomeomorph flattenAngle) hxe
      fun p hp => ?_
    obtain ⟨q, hpq, hqd, heq⟩ := he p.1.1 hp
    have h0 : (e p.1.1).1 0 = (d q.1).1 0 := by rw [heq, halfSpaceProdLine_apply_zero]
    have h2 : (e p.1.1).1 2 = q.2 := by
      rw [heq]
      exact Fin.snoc_last (α := fun _ : Fin 3 => ℝ) (q.2 : ℝ) (WithLp.ofLp (d q.1).1)
    have hqb : (q.1 : M) ∈ manifoldBoundary 3 M ↔ (d q.1).1 0 = 0 := by
      rw [← hS.mem_boundary_iff, OpenPartialHomeomorph.mem_manifoldBoundary_iff d hqd,
        mem_manifoldBoundary_halfSpace_iff]
    have hqS : c q ∈ S ↔ (q.2 : ℝ) = 0 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact (congrArg Subtype.val (Prod.ext_iff.1 (hc.injective (hc0 ⟨_, h⟩))).2).symm
      · obtain ⟨y, t⟩ := q
        obtain rfl : t = ⟨0, by simp⟩ := Subtype.ext h
        exact hc0 y ▸ y.2
    show p ∈ _ ↔ min (chart hM e (incl 3 M x) p 0) (-(chart hM e (incl 3 M x) p 2)) = 0
    rw [hmem, hpq, mem_union, hqS,
      bicollar_mem_range_iff hS hsur hf hfS hfb hg hfrim hc hc0 hout, hqb]
    have hv0 : chart hM e (incl 3 M x) p 0 = (d q.1).1 0 - p.1.2 := by
      show ((e p.1.1).1 - p.1.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = _
      simp [h0]
    have hv2 : chart hM e (incl 3 M x) p 2 = q.2 := by
      show ((e p.1.1).1 - p.1.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = _
      simp [h2]
    rw [hv0, hv2]
    have hd0 : 0 ≤ (d q.1).1 0 := (d q.1).2
    have hor : p.1.2 = 0 ∨ (d q.1).1 0 = 0 ∧ 0 ≤ p.1.2 := p.2.imp id fun h =>
      ⟨hqb.1 ((hS.bicollar_mem_boundary_iff hc q).1 (hpq ▸ h.1)), h.2⟩
    constructor
    · rintro ⟨h3, h4 | ⟨h4, h5⟩⟩
      · rw [h3, h4, sub_zero, neg_zero, min_eq_right hd0]
      · rw [h3, h4, sub_zero, min_eq_left (by linarith)]
    · intro h3
      rcases min_choice ((d q.1).1 0 - p.1.2) (-(q.2 : ℝ)) with h4 | h4
      · rw [h3] at h4
        have h5 : 0 ≤ -(q.2 : ℝ) := h3.ge.trans (min_le_right _ _)
        have h6 : p.1.2 = 0 := hor.elim id fun h => by linarith [h.1]
        exact ⟨h6, .inr ⟨by linarith, by linarith⟩⟩
      · rw [h3] at h4
        have h5 : 0 ≤ (d q.1).1 0 - p.1.2 := h3.ge.trans (min_le_left _ _)
        have h6 : p.1.2 = 0 := hor.elim id fun h => by linarith [h.1, h.2]
        exact ⟨h6, .inl (by linarith)⟩
  · -- a chart of the manifold in which the boundary lies on the disc
    obtain ⟨r, rfl⟩ := hx.resolve_left hxS
    let g' : planeDisc → manifoldBoundary 3 M := fun p => ⟨g p, hg.range_subset (mem_range_self p)⟩
    have hg' : IsEmbedding g' := hg.isEmbedding.codRestrict _ fun p =>
      hg.range_subset (mem_range_self p)
    obtain ⟨O, hO, hOg⟩ :=
      isOpen_induced_iff.1 (isOpen_image_openDisc hsur hg'.continuous hg'.injective).1
    have hr : ‖r.1‖ < 1 := (mem_closedBall_zero_iff.1 r.2).lt_of_ne fun h =>
      hxS ((congrArg (r ∈ ·) hg.preimage_eq).mpr h)
    obtain ⟨e₀, he₀⟩ := hM.exists_chart (g r)
    let e := e₀.restrOpen (O ∩ Sᶜ) (hO.inter hScl.isClosed.isOpen_compl)
    have hxe : g r ∈ e.source := ⟨he₀, hOg.superset ⟨r, hr, rfl⟩, hxS⟩
    refine hasFlatChartAt_of_forall ((chart hM e (incl 3 M (g r))).transHomeomorph swapEnds) hxe
      fun p hp => ?_
    have hp' : p.1.1 ∈ e.source := hp
    have hv : chart hM e (incl 3 M (g r)) p 0 = (e p.1.1).1 0 - p.1.2 := by
      show ((e p.1.1).1 - p.1.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = _
      simp
    have hb : p.1.1 ∈ manifoldBoundary 3 M ↔ (e p.1.1).1 0 = 0 := by
      rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hp', mem_manifoldBoundary_halfSpace_iff]
    have hpb : p.1.1 ∈ S ∪ range g ↔ p.1.1 ∈ manifoldBoundary 3 M := by
      refine ⟨fun h => hg.range_subset (h.resolve_left hp'.2.2), fun h => .inr ?_⟩
      obtain ⟨q, -, hq⟩ := hOg.subset (show (⟨p.1.1, h⟩ : manifoldBoundary 3 M) ∈ _ from hp'.2.1)
      exact ⟨q, congrArg Subtype.val hq⟩
    show p ∈ _ ↔ chart hM e (incl 3 M (g r)) p 0 = 0
    rw [hmem, hpb, hv, hb]
    have h0 : 0 ≤ (e p.1.1).1 0 := (e p.1.1).2
    refine ⟨fun h => by rw [h.1, h.2, sub_zero], fun h => ?_⟩
    rcases p.2 with h1 | ⟨h1, h2⟩
    · exact ⟨h1, by linarith⟩
    · have h3 := hb.1 h1
      exact ⟨by linarith, h3⟩

end Published3.Links
