import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryInjective
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Minimal
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Seam

/-!
# The colours of a lean carving are π₁-injective

A side of the band is the surface moved, so the sides of the band are injective on fundamental
groups. The boundary circles of a lean surface are injective in it, so in the manifold, and what
is left of the boundary of the manifold off their band is injective when the boundary is. No circle
of the seam misses the slabs, as it would die in a ball.

## Main results

* `Canon.Carving.IsLean.isPi1Injective_bandSides`
* `Canon.Carving.IsLean.isPi1Injective_outer`
* `Canon.Carving.IsLean.seam_meets_slab`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Carving

variable {W : Type} [TopologicalSpace W] {K : Carving W}

/-- The surface in the manifold. -/
private def core (K : Carving W) : C(K.surface, W) :=
  ⟨fun g => K.band (g, ⟨0, by norm_num⟩),
    K.isEmbedding_band.continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Any copy of the surface in the band is homotopic to the surface. -/
private theorem homotopic_core {A : Type*} [TopologicalSpace A] (K : Carving W)
    (f : C(A, K.surface × Icc (-1 : ℝ) 1)) :
    (K.core.comp (⟨fun a => (f a).1, by fun_prop⟩ : C(A, K.surface))).Homotopic
      ((⟨K.band, K.isEmbedding_band.continuous⟩ : C(_, W)).comp f) :=
  ⟨{ toFun := fun q => K.band ((f q.2).1, ⟨(q.1 : ℝ) * ((f q.2).2 : ℝ), abs_le.1 (by
        rw [abs_mul, abs_of_nonneg q.1.2.1]
        exact mul_le_one₀ q.1.2.2 (abs_nonneg _) (abs_le.2 (f q.2).2.2))⟩)
     continuous_toFun := K.isEmbedding_band.continuous.comp (by fun_prop)
     map_zero_left := fun a => congrArg (fun t => K.band ((f a).1, t)) (Subtype.ext (zero_mul _))
     map_one_left := fun a => congrArg (fun t => K.band ((f a).1, t))
       (Subtype.ext (one_mul _)) }⟩

variable [T2Space W] [CompactSpace W]

omit [T2Space W] [CompactSpace W] in
/-- The sides of the band of a carving are π₁-injective. -/
theorem IsLean.isPi1Injective_bandSides (_hW : IsTopologicalManifoldWithBoundary 3 W)
    (_hK : K.IsLean) : IsPi1Injective K.bandSides := by
  let A : Set (K.surface × Icc (-1 : ℝ) 1) := {q | |(q.2 : ℝ)| = 1}
  rw [show K.bandSides = range fun q : A => K.band q from
    (range_comp K.band Subtype.val).trans (by rw [Subtype.range_coe]; rfl) |>.symm]
  refine isPi1Injective_range (K.isEmbedding_band.comp IsEmbedding.subtypeVal) fun a l hl => ?_
  let π : C(A, K.surface) := ⟨fun q => q.1.1, by fun_prop⟩
  have hπ : (Path.Homotopic.Quotient.mk l).map π = .refl (π a) := by
    refine (fundamentalGroup_map_injective_iff _ _).1 (K.injective_core (π a)) _ ?_
    rw [← Path.Homotopic.Quotient.map_comp]
    refine map_eq_refl_of_homotopic (K.homotopic_core ⟨Subtype.val, continuous_subtype_val⟩) _ ?_
    exact Path.Homotopic.Quotient.eq.2 hl
  obtain ⟨G⟩ := Path.Homotopic.Quotient.eq.1 hπ
  let P : Set (Icc (-1 : ℝ) 1) := {t | |(t : ℝ)| = 1}
  have : Finite P := ((Set.toFinite (range faceLevel)).subset fun t (ht : |(t : ℝ)| = 1) =>
    (exists_eq_faceLevel ht).imp fun b hb => hb.symm).to_subtype
  have hconst : ∀ t, (l t).1.2 = a.1.2 := fun t =>
    (congrArg Subtype.val (PreconnectedSpace.constant (Y := P) inferInstance
      (f := fun w : I => (⟨(l w).1.2, (l w).2⟩ : P)) (by fun_prop) (x := t) (y := 0))).trans
      (congrArg (fun w : A => w.1.2) l.source)
  refine ⟨⟨⟨⟨fun p => ⟨(G p, a.1.2), a.2⟩, by fun_prop⟩, fun t => Subtype.ext (Prod.ext ?_ ?_),
    fun t => Subtype.ext (Prod.ext ?_ rfl)⟩, fun s t ht => Subtype.ext (Prod.ext ?_ ?_)⟩⟩
  · exact G.apply_zero t
  · exact (hconst t).symm
  · exact G.apply_one t
  · exact G.eq_fst s ht
  · exact (hconst t).symm

omit [T2Space W] [CompactSpace W] in
/-- In a lean carving the boundary of the surface is π₁-injective in the manifold. -/
private theorem IsLean.eq_refl_of_map_core (hK : K.IsLean) {g : manifoldBoundary 2 K.surface}
    (q : Path.Homotopic.Quotient g g)
    (hq : q.map (K.core.comp ⟨Subtype.val, continuous_subtype_val⟩) = .refl (K.core g.1)) :
    q = .refl g := by
  refine (fundamentalGroup_map_injective_iff _ _).1
    (K.isSurface.isPi1Injective_manifoldBoundary_two hK g) q ?_
  refine (fundamentalGroup_map_injective_iff _ _).1 (K.injective_core g.1) _ ?_
  rw [← Path.Homotopic.Quotient.map_comp]
  exact hq

/-- The boundary colour of a lean carving is π₁-injective when the boundary of the manifold is. -/
theorem IsLean.isPi1Injective_outer (hW : IsTopologicalManifoldWithBoundary 3 W)
    (hbd : IsPi1Injective (manifoldBoundary 3 W)) (hK : K.IsLean) :
    IsPi1Injective K.outer := by
  classical
  let ι : manifoldBoundary 2 K.surface → W := fun g => K.core g.1
  have hι : IsEmbedding ι :=
    K.isEmbedding_band.comp ((isEmbedding_prodMkLeft _).comp IsEmbedding.subtypeVal)
  let L : Set W := range ι
  have hL : IsPi1Injective L := isPi1Injective_range hι fun g l hl =>
    Path.Homotopic.Quotient.eq.1 (hK.eq_refl_of_map_core (.mk l) (Path.Homotopic.Quotient.eq.2 hl))
  have hLY : L ⊆ manifoldBoundary 3 W := by
    rintro _ ⟨g, rfl⟩
    exact (K.band_mem_boundary_iff _).2 g.2
  have : CompactSpace (manifoldBoundary 2 K.surface) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have hLc : IsClosed L := (isCompact_range hι.continuous).isClosed
  obtain ⟨_, _, _, hint⟩ := hW.isClosedTopologicalManifold_boundary
  have hY : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 W) :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hint
  let h := hι.toHomeomorph
  let Ω : Set (L × ℝ) := {p | |p.2| < 1}
  let c : Ω → K.surface × Icc (-1 : ℝ) 1 := fun p =>
    ((h.symm p.1.1).1, ⟨p.1.2, abs_le.1 (le_of_lt p.2)⟩)
  have hc : IsEmbedding c := by
    refine IsEmbedding.of_comp (g := fun q : K.surface × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)))
      (by fun_prop) (by fun_prop) ?_
    exact ((IsEmbedding.subtypeVal.comp h.symm.isEmbedding).prodMap IsEmbedding.id).comp
      IsEmbedding.subtypeVal
  let k : Ω → manifoldBoundary 3 W := fun p =>
    ⟨K.band (c p), (K.band_mem_boundary_iff _).2 (h.symm p.1.1).2⟩
  have hk : IsOpenEmbedding k := by
    refine ⟨(K.isEmbedding_band.comp hc).codRestrict _ _, ?_⟩
    convert (isClosed_body (K := K)).isOpen_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : manifoldBoundary 3 W → W)) using 1
    refine Subset.antisymm (range_subset_iff.2 fun p hp => ?_) fun y hy => ?_
    · exact absurd (band_mem_body_iff.1 hp) (ne_of_lt p.2)
    · obtain ⟨⟨g, t⟩, ht, hgy⟩ : (y : W) ∈ K.band '' {q | |(q.2 : ℝ)| < 1} := not_not.1 hy
      have hg : g ∈ manifoldBoundary 2 K.surface :=
        (K.band_mem_boundary_iff (g, t)).1 (hgy ▸ y.2)
      refine ⟨⟨(h ⟨g, hg⟩, t), ht⟩, Subtype.ext ?_⟩
      show K.band ((h.symm (h ⟨g, hg⟩)).1, _) = y
      rw [h.symm_apply_apply]
      exact hgy
  have hk₀ : ∀ s : L, (k ⟨(s, 0), show |(0 : ℝ)| < 1 by norm_num⟩ : W) = s := fun s =>
    congrArg Subtype.val (h.apply_symm_apply s)
  have hdiff : IsPi1Injective (manifoldBoundary 3 W \ L) :=
    isPi1Injective_sdiff_of_collar hLY (hLc.preimage continuous_subtype_val) hbd
      (hY.exists_simplyConnected_nhds_of_isOpenEmbedding IsOpenEmbedding.id) hL
      (isOpen_lt continuous_snd.abs continuous_const) (fun _ => show |(0 : ℝ)| < 1 by norm_num)
      (fun p hp r hr => show |r * p.2| < 1 by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hr.2) hp) hk hk₀
  -- push what is left to the sides
  set Z : Set W := manifoldBoundary 3 W \ L
  have hout : K.outer ⊆ Z := fun y hy => ⟨hy.1, fun ⟨g, hg⟩ => by
    have := band_mem_body_iff.1 (show K.band (g.1, ⟨0, by norm_num⟩) ∈ K.body from hg ▸ hy.2)
    norm_num at this⟩
  have hband : ∀ y : Z, (y : W) ∉ K.body →
      ∃ q, q.1 ∈ manifoldBoundary 2 K.surface ∧ (q.2 : ℝ) ≠ 0 ∧ K.band q = y := fun y hy => by
    obtain ⟨q, -, hq⟩ : (y : W) ∈ K.band '' {q | |(q.2 : ℝ)| < 1} := not_not.1 hy
    have hq₁ := (K.band_mem_boundary_iff q).1 (hq ▸ y.2.1)
    refine ⟨q, hq₁, fun h0 => y.2.2 ⟨⟨q.1, hq₁⟩, ?_⟩, hq⟩
    rw [← hq]
    exact congrArg (fun t => K.band (q.1, t)) (Subtype.ext h0.symm)
  let side : Bool → W → W := fun b y =>
    if h' : ∃ q, K.band q = y then K.band (h'.choose.1, faceLevel b) else y
  have hside : ∀ b q, side b (K.band q) = K.band (q.1, faceLevel b) := fun b q => by
    have h' : ∃ q', K.band q' = K.band q := ⟨q, rfl⟩
    show dite _ _ _ = _
    rw [dif_pos h', K.isEmbedding_band.injective h'.choose_spec]
  let r : Z → W := fun y =>
    if (y : W) ∈ K.body then y else
      if (y : W) ∈ K.band '' {q | 0 ≤ (q.2 : ℝ)} then side true y else side false y
  have hro : ∀ y, r y ∈ K.outer := fun y => by
    by_cases hy : (y : W) ∈ K.body
    · rw [show r y = y from if_pos hy]
      exact ⟨y.2.1, hy⟩
    · obtain ⟨q, hq, -, he⟩ := hband y hy
      have : ∀ b, side b y ∈ K.outer := fun b => by
        rw [← he, hside]
        exact ⟨(K.band_mem_boundary_iff _).2 hq, band_mem_body_iff.2 (abs_faceLevel b)⟩
      show ite _ _ (ite _ _ _) ∈ _
      rw [if_neg hy]
      split_ifs <;> exact this _
  let H : Bool → Set Z := fun b =>
    Subtype.val ⁻¹' (K.band '' {q | 0 ≤ (faceLevel b : ℝ) * q.2})
  have hHc : ∀ b, IsClosed (H b) := fun b =>
    (((isClosed_le continuous_const (by fun_prop)).isCompact).image
      K.isEmbedding_band.continuous).isClosed.preimage continuous_subtype_val
  have hrH : ∀ b, ∀ y ∈ H b, r y = side b y := by
    rintro b y ⟨q, hq, he⟩
    have hq₁ := (K.band_mem_boundary_iff q).1 (he ▸ y.2.1)
    have hne : (q.2 : ℝ) ≠ 0 := fun h0 => y.2.2 ⟨⟨q.1, hq₁⟩, by
      rw [← he]; exact congrArg (fun t => K.band (q.1, t)) (Subtype.ext h0.symm)⟩
    show ite _ _ (ite _ _ _) = _
    rw [← he, hside, hside, hside]
    have hq' : 0 ≤ (faceLevel b : ℝ) * q.2 := hq
    split_ifs with h₁ h₂
    · have := band_mem_body_iff.1 h₁
      refine congrArg (fun t => K.band (q.1, t)) (Subtype.ext ?_)
      cases b <;> rcases (abs_eq zero_le_one).1 this with h3 | h3 <;>
        simp [h3, faceLevel] at hq' ⊢ <;> linarith
    · rw [K.isEmbedding_band.injective.mem_set_image, mem_ofPred_eq] at h₂
      cases b <;> simp [faceLevel] at hq' ⊢
      exact absurd (le_antisymm hq' h₂) hne
    · rw [K.isEmbedding_band.injective.mem_set_image, mem_ofPred_eq, not_le] at h₂
      cases b <;> simp [faceLevel] at hq' ⊢
      linarith
  have hrc : Continuous r := by
    have hcov : (univ : Set Z) = Subtype.val ⁻¹' K.body ∪ (H true ∪ H false) := by
      refine (eq_univ_of_forall fun y => ?_).symm
      by_cases hy : (y : W) ∈ K.body
      · exact Or.inl hy
      obtain ⟨q, -, -, he⟩ := hband y hy
      rcases le_total 0 (q.2 : ℝ) with h0 | h0
      · exact Or.inr (Or.inl ⟨q, by simpa [faceLevel] using h0, he⟩)
      · exact Or.inr (Or.inr ⟨q, by simpa [faceLevel] using h0, he⟩)
    have hs : ∀ b, ContinuousOn r (H b) := fun b => by
      refine ContinuousOn.congr ?_ (hrH b)
      have hb : ContinuousOn (side b) (range K.band) := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine (K.isEmbedding_band.continuous.comp
          ((continuous_fst.comp K.isEmbedding_band.toHomeomorph.symm.continuous).prodMk
            continuous_const) : Continuous fun y : range K.band =>
              K.band ((K.isEmbedding_band.toHomeomorph.symm y).1, faceLevel b)).congr fun y => ?_
        obtain ⟨_, q, rfl⟩ := y
        show K.band ((K.isEmbedding_band.toHomeomorph.symm _).1, _) = side b (K.band q)
        rw [hside]
        exact congrArg (fun w => K.band (Prod.fst w, faceLevel b))
          (K.isEmbedding_band.toHomeomorph.symm_apply_apply q)
      exact hb.comp continuous_subtype_val.continuousOn fun y ⟨q, _, he⟩ => ⟨q, he⟩
    rw [← continuousOn_univ, hcov]
    exact ContinuousOn.union_of_isClosed
      (continuous_subtype_val.continuousOn.congr fun y hy => if_pos hy)
      ((hs true).union_of_isClosed (hs false) (hHc _) (hHc _))
      (isClosed_body.preimage continuous_subtype_val) ((hHc _).union (hHc _))
  let j : C(K.outer, Z) := ⟨Set.inclusion hout, continuous_inclusion _⟩
  intro x
  let r' : C(Z, K.outer) := ⟨fun y => ⟨r y, hro y⟩, hrc.subtype_mk _⟩
  have hj : Injective (FundamentalGroup.map j x) := by
    refine fundamentalGroup_map_injective_of_comp (g := r') ?_
    rw [show r'.comp j = ContinuousMap.id _ from
      ContinuousMap.ext fun y => Subtype.ext (if_pos y.2.2)]
    exact fundamentalGroup_map_id_injective x
  intro a b hab
  let v : C(Z, W) := ⟨Subtype.val, continuous_subtype_val⟩
  exact hj (hdiff (j x) ((fundamentalGroup_map_comp_apply v j x a).symm.trans
    (hab.trans (fundamentalGroup_map_comp_apply v j x b))))

omit [T2Space W] [CompactSpace W] in
/-- No circle of the seam of a lean carving misses the slabs. -/
theorem IsLean.seam_meets_slab (_hW : IsTopologicalManifoldWithBoundary 3 W) (hK : K.IsLean)
    {x : W} (hx : x ∈ K.seam) :
    (connectedComponentIn K.seam x ∩ ⋃ i, range (K.slab i)).Nonempty := by
  by_contra hne
  obtain ⟨⟨g, s⟩, ⟨hs, hg⟩, rfl⟩ := hx
  set x₀ : manifoldBoundary 2 K.surface := ⟨g, hg⟩
  obtain ⟨hA, ⟨ψ⟩⟩ := K.isSurface.boundary_circles.2 x₀
  let a : C(Circle, manifoldBoundary 2 K.surface) := ⟨fun z => (ψ.symm z).1, by fun_prop⟩
  let b : C(Circle, W) := ⟨fun z => K.band ((a z).1, s),
    K.isEmbedding_band.continuous.comp (by fun_prop)⟩
  have hbC : range b ⊆ connectedComponentIn K.seam (K.band (g, s)) :=
    (isPreconnected_range b.continuous).subset_connectedComponentIn
      ⟨ψ ⟨x₀, mem_connectedComponent⟩, by simp [b, a, x₀]⟩
      (range_subset_iff.2 fun z => ⟨((a z).1, s), ⟨hs, (a z).2⟩, rfl⟩)
  have hsb : connectedComponentIn K.seam (K.band (g, s)) ⊆ K.balls := fun y hy =>
    ⟨seam_subset_body (connectedComponentIn_subset _ _ hy), fun h =>
      hne ⟨y, hy, iUnion_mono (fun i => image_subset_range _ _) h⟩⟩
  have hxs : K.band (g, s) ∈ K.seam := ⟨(g, s), ⟨hs, hg⟩, rfl⟩
  have hx' : K.band (g, s) ∈ K.balls := hsb (mem_connectedComponentIn hxs)
  obtain ⟨e⟩ := K.nonempty_homeomorph_ball _ hx'
  set B := connectedComponentIn K.balls (K.band (g, s))
  have hbB : ∀ z, b z ∈ B := fun z => isPreconnected_connectedComponentIn
    |>.subset_connectedComponentIn (mem_connectedComponentIn hxs) hsb (hbC ⟨z, rfl⟩)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace B := e.contractibleSpace
  have hbn : b.Nullhomotopic :=
    ((id_nullhomotopic B).comp_left (⟨fun z => ⟨b z, hbB z⟩, by fun_prop⟩ : C(Circle, B))
      ).comp_right (⟨Subtype.val, continuous_subtype_val⟩ : C(B, W))
  obtain ⟨y, hy⟩ := hbn
  have han : a.Nullhomotopic := by
    refine nullhomotopic_of_injective _ a (K.isSurface.isPi1Injective_manifoldBoundary_two hK _) ?_
    refine nullhomotopic_of_injective K.core _ (K.injective_core _) ⟨y, ?_⟩
    exact (K.homotopic_core ⟨fun z => ((a z).1, s), by fun_prop⟩).trans hy
  -- the circle is a retract of the boundary of the surface
  classical
  let ρ : manifoldBoundary 2 K.surface → Circle := fun z =>
    if hz : z ∈ connectedComponent x₀ then ψ ⟨z, hz⟩ else 1
  have hρ : Continuous ρ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ connectedComponent x₀
    · refine ContinuousOn.continuousAt ?_ (hA.isOpen.mem_nhds hz)
      rw [continuousOn_iff_continuous_domRestrict]
      exact ψ.continuous.congr fun w => by
        show _ = dite _ _ _
        rw [dif_pos w.2]
    · refine (continuousAt_const (y := (1 : Circle))).congr
        (Filter.eventually_of_mem (hA.compl.isOpen.mem_nhds hz) fun w hw => ?_)
      show _ = dite _ _ _
      rw [dif_neg hw]
  have := Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (f := (⟨ρ, hρ⟩ : C(_, Circle)).comp a)
    (fun z => by simp [ρ, a, (ψ.symm z).2]) (han.comp_right _)
  exact one_ne_zero this

end Canon.Carving

end
