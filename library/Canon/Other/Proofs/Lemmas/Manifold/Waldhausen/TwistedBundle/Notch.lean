import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.InsertSlab
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.HalfDiscBand
import Canon.Other.Proofs.Lemmas.Topology.RadialExtension

/-!
# The notch of an essential half disc

An essential half disc spans a further slab. Where the slab meets the sides of the
band it lies along a band about an essential proper arc of the surface. This is all that the
surgery along the half disc uses.

## Main definitions

* `Canon.Carving.Notch`

## Main results

* `Canon.Carving.HalfDisc.IsEssential.nonempty_notch`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- A band about an arc. -/
def arcDomain : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-3) 3

namespace Carving

variable {W : Type} [TopologicalSpace W]

/-- A slab that runs along a band about an essential arc of the surface on one side
and in the boundary of the manifold otherwise. -/
structure Notch (K : Carving W) where
  /-- The side of the band. -/
  side : Bool
  /-- The band about the arc. -/
  arc : ℝ × ℝ → K.surface
  continuousOn_arc : ContinuousOn arc arcDomain
  injOn_arc : InjOn arc arcDomain
  arc_mem_boundary_iff : ∀ p ∈ arcDomain,
    arc p ∈ manifoldBoundary 2 K.surface ↔ p.1 = 0 ∨ p.1 = 1
  isOpen_arc : IsOpen (arc '' (Icc 0 1 ×ˢ Ioo (-3) 3))
  essential : ∀ η γ : Path (arc (0, 0)) (arc (1, 0)), (∀ t, γ t = arc (t, 0)) →
    (∀ t, η t ∈ manifoldBoundary 2 K.surface) → ¬ η.Homotopic γ
  /-- The slab. -/
  slab : Slab → W
  slabsInBody_cons :
    SlabsInBody (Fin.cons slab K.slab : Fin (K.numSlabs + 1) → Slab → W) K.body K.paint
  nonempty_homeomorph_cons : ∀ z ∈ slabComplement (Fin.cons slab K.slab) K.body,
    Nonempty (connectedComponentIn (slabComplement (Fin.cons slab K.slab) K.body) z ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- The square laid over the disc. -/
  disc : ℝ × ℝ → closedBall (0 : E2) 1
  continuousOn_disc : ContinuousOn disc discSquare
  bijOn_disc : BijOn disc discSquare univ
  norm_disc_eq_one_iff : ∀ p ∈ discSquare, ‖(disc p : E2)‖ = 1 ↔ p ∈ frontier discSquare
  slab_disc_lower : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, ∀ hs : s / 2 ∈ Icc (-1 : ℝ) 1,
    slab (disc (t, 1), ⟨s / 2, hs⟩) = K.band (arc (t, s), faceLevel side)
  slab_disc_upper : ∀ p ∈ frontier discSquare, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2) →
    ∀ r, slab (disc p, r) ∈ manifoldBoundary 3 W
  eq_disc_lower_of_mem_bandSides : ∀ w, slab w ∈ K.bandSides →
    ∃ t ∈ Icc (0 : ℝ) 1, w.1 = disc (t, 1)

namespace HalfDisc

variable [T2Space W] {K : Carving W} {H : K.HalfDisc}

/-- An essential half disc has a notch. -/
theorem IsEssential.nonempty_notch (hH : H.IsEssential) : Nonempty K.Notch := by
  classical
  obtain ⟨a, ρ, ha, haF, haL, hastr, hρc, hρb, hlow, hup⟩ := H.exists_band
  set r₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have hI : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  -- a segment across the band keeps the colour of its middle
  have hcol : ∀ u, (a (u, r₀) ∈ K.bandSides → ∀ r, a (u, r) ∈ K.bandSides) ∧
      (a (u, r₀) ∈ K.outer → ∀ r, a (u, r) ∈ K.outer) := fun u => by
    by_cases hu : a (u, r₀) ∈ K.seam
    · exact ⟨fun _ r => K.seam_subset_bandSides ((hastr u r).2 hu),
        fun _ r => K.seam_subset_outer ((hastr u r).2 hu)⟩
    set L := range fun r => a (u, r)
    have hLp : IsPreconnected L := isPreconnected_range (ha.continuous.comp (by fun_prop))
    have hL0 : a (u, r₀) ∈ L := ⟨r₀, rfl⟩
    have hne : L ∩ (K.outer ∩ K.bandSides) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨r, rfl⟩, hr⟩
      exact hu ((hastr u r).1 (bandSides_inter_outer.subset hr.symm))
    have hpart := isPreconnected_iff_subset_of_disjoint_closed.1 hLp _ _ K.isClosed_outer
      K.isCompact_bandSides.isClosed (range_subset_iff.2 fun r => haF (mem_range_self (u, r))) hne
    refine ⟨fun hb r => ?_, fun ho r => ?_⟩
    · rcases hpart with h | h
      · exact absurd (bandSides_inter_outer.subset ⟨hb, h hL0⟩) hu
      · exact h ⟨r, rfl⟩
    · rcases hpart with h | h
      · exact h ⟨r, rfl⟩
      · exact absurd (bandSides_inter_outer.subset ⟨h hL0, ho⟩) hu
  have hfr : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (t, (1 : ℝ)) ∈ frontier discSquare := fun ht =>
    mem_frontier_discSquare.2 ⟨⟨ht, by norm_num⟩, .inr (.inr (.inl rfl))⟩
  let lev : ℝ → Icc (-1 : ℝ) 1 := fun s => projIcc (-1) 1 (by norm_num) s
  have hlev : ∀ {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1), lev s = ⟨s, hs⟩ := fun hs => projIcc_of_mem _ hs
  -- the lower part of the band lies on one side of the band
  let X : ℝ × ℝ → W := fun p => a (ρ (p.1, 1), lev (p.2 / 4))
  have hXc : ContinuousOn X arcDomain := ha.continuous.comp_continuousOn
    ((hρc.comp (by fun_prop) fun p hp => hfr hp.1).prodMk (continuous_projIcc.comp
      (continuous_snd.div_const 4)).continuousOn)
  have hlev4 : ∀ {s : ℝ}, s ∈ Icc (-3 : ℝ) 3 → s / 4 ∈ Icc (-1 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hXi : InjOn X arcDomain := fun p hp q hq h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ha.injective h)
    have h3 := hρb.injOn (hfr hp.1) (hfr hq.1) h1
    rw [hlev (hlev4 hp.2), hlev (hlev4 hq.2), Subtype.mk.injEq] at h2
    exact Prod.ext (Prod.ext_iff.1 h3).1 (by linarith)
  have hmid : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → a (ρ (t, 1), r₀) = H.bandArc.extend t :=
    fun ht => hlow _ (hfr ht) rfl
  have hXb : ∀ p ∈ arcDomain, X p ∈ K.bandSides := fun p hp =>
    (hcol _).1 (by rw [hmid hp.1, Path.extend_apply _ hp.1]; exact (H.bandArc_mem _).2) _
  have hq : ∀ p, ∃ q : K.surface × Icc (-1 : ℝ) 1, p ∈ arcDomain →
      |(q.2 : ℝ)| = 1 ∧ K.band q = X p := fun p => by
    by_cases hp : p ∈ arcDomain
    · obtain ⟨q, hq, he⟩ := hXb p hp
      exact ⟨q, fun _ => ⟨hq, he⟩⟩
    · obtain ⟨q, -, -⟩ := K.seam_subset_bandSides H.source_mem
      exact ⟨q, fun h => absurd h hp⟩
  choose q hq using hq
  have hqc : ContinuousOn q arcDomain := by
    rw [K.isEmbedding_band.isInducing.continuousOn_iff]
    exact hXc.congr fun p hp => (hq p hp).2
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ arcDomain := by norm_num [arcDomain]
  obtain ⟨side, hside⟩ := exists_eq_faceLevel (hq _ h00).1
  have hlevel : ∀ p ∈ arcDomain, (q p).2 = faceLevel side := fun p hp => by
    by_contra hne
    obtain ⟨b, hb⟩ := exists_eq_faceLevel (hq p hp).1
    have hbs : b = !side := Bool.eq_not_of_ne fun e => hne (e ▸ hb)
    have hcs : ContinuousOn (fun p => ((q p).2 : ℝ)) arcDomain :=
      continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn hqc)
    have hconn : IsPreconnected arcDomain := isPreconnected_Icc.prod isPreconnected_Icc
    have hmem : (0 : ℝ) ∈ (fun p => ((q p).2 : ℝ)) '' arcDomain := by
      refine (hconn.image _ hcs).ordConnected.out (x := -1) (y := 1) ?_ ?_ (by norm_num)
      · cases side
        · exact ⟨_, h00, by simp [hside, faceLevel]⟩
        · exact ⟨p, hp, by simp [hb, hbs, faceLevel]⟩
      · cases side
        · exact ⟨p, hp, by simp [hb, hbs, faceLevel]⟩
        · exact ⟨_, h00, by simp [hside, faceLevel]⟩
    obtain ⟨p', hp', h0⟩ := hmem
    simpa [show ((q p').2 : ℝ) = 0 from h0] using (hq p' hp').1
  set arc : ℝ × ℝ → K.surface := fun p => (q p).1
  have hband : ∀ p ∈ arcDomain, K.band (arc p, faceLevel side) = X p := fun p hp => by
    rw [← hlevel p hp]
    exact (hq p hp).2
  have harcb : ∀ p ∈ arcDomain, arc p ∈ manifoldBoundary 2 K.surface ↔ p.1 = 0 ∨ p.1 = 1 := by
    intro p hp
    have h1 : X p ∈ K.seam ↔ a (ρ (p.1, 1), r₀) ∈ K.seam := hastr _ _
    rw [hmid hp.1, Path.extend_apply _ hp.1] at h1
    have h2 : X p ∈ K.seam ↔ arc p ∈ manifoldBoundary 2 K.surface := by
      rw [← hband p hp, seam, K.isEmbedding_band.injective.mem_set_image, mem_ofPred_eq,
        and_iff_right (abs_faceLevel side)]
    rw [← h2, h1]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hn
      rw [not_or] at hn
      exact H.bandArc_notMem_seam _ (fun e => hn.1 (congrArg Subtype.val e :))
        (fun e => hn.2 (congrArg Subtype.val e :)) h
    · rintro (h | h)
      · rw [show (⟨p.1, hp.1⟩ : I) = 0 from Subtype.ext h, H.bandArc.source]
        exact H.source_mem
      · rw [show (⟨p.1, hp.1⟩ : I) = 1 from Subtype.ext h, H.bandArc.target]
        exact H.target_mem
  have harci : InjOn arc arcDomain := fun p hp p' hp' h => hXi hp hp' <| by
    rw [← hband p hp, ← hband p' hp', h]
  have harcc : ContinuousOn arc arcDomain := continuous_fst.comp_continuousOn hqc
  have harcopen : IsOpen (arc '' (Icc 0 1 ×ˢ Ioo (-3) 3)) := by
    set sg : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
    let g : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 × ℝ → K.surface := fun x =>
      arc (((x.1 : EuclideanSpace ℝ (Fin 1)) 0 + 1) / 2, 3 * (sg x.2 : ℝ))
    have habs : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := fun v => by
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    have hball : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (x : EuclideanSpace ℝ (Fin 1)) 0 ∈ Icc (-1 : ℝ) 1 := fun x =>
      abs_le.1 (habs _ ▸ mem_closedBall_zero_iff.1 x.2)
    have hgd : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 × ℝ,
        (((x.1 : EuclideanSpace ℝ (Fin 1)) 0 + 1) / 2, 3 * (sg x.2 : ℝ)) ∈ arcDomain := fun x =>
      ⟨⟨by linarith [(hball x.1).1], by linarith [(hball x.1).2]⟩,
        by linarith [(sg x.2).2.1], by linarith [(sg x.2).2.2]⟩
    have hgi : Injective g := fun x y h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (harci (hgd x) (hgd y) h)
      refine Prod.ext (Subtype.ext (PiLp.ext fun i => ?_)) (sg.injective (Subtype.ext ?_))
      · rw [Fin.fin_one_eq_zero i]
        linarith
      · linarith
    have hB1 := isTopologicalManifoldWithBoundary_closedBall (n := 1)
    have hopen := (isOpenMap_of_injective_boundary hB1.prod_real K.isSurface
      (harcc.comp_continuous (by fun_prop) hgd) hgi fun x hx => by
        have hn := mem_manifoldBoundary_closedBall_iff.1
          ((hB1.mem_manifoldBoundary_prod_real_iff (p := x)).1 hx)
        rw [habs, abs_eq zero_le_one] at hn
        refine (harcb _ (hgd x)).2 ?_
        rcases hn with h | h <;> rw [h] <;> norm_num).isOpen_range
    suffices h : arc '' (Icc 0 1 ×ˢ Ioo (-3) 3) = range g by
      rw [h]
      exact hopen
    ext z
    constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      obtain ⟨y, hy⟩ := sg.surjective ⟨s / 3, by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨(⟨EuclideanSpace.single 0 (2 * t - 1), ?_⟩, y), ?_⟩
      · rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      · show arc _ = arc _
        rw [hy]
        congr 1
        exact Prod.ext (by simp) (by simp; ring)
    · rintro ⟨x, rfl⟩
      exact mem_image_of_mem arc ⟨(hgd x).1, by linarith [(sg x.2).2.1],
        by linarith [(sg x.2).2.2]⟩
  -- the slab
  set κ := Complex.orthonormalBasisOneI.repr
  let u2 : E2 → sphere (0 : ℂ) 1 := fun v =>
    if h : ‖v‖ = 1 then ⟨κ.symm v, by simp [h]⟩ else ⟨1, by simp⟩
  let a2 : E2 × ℝ → W := fun p => a (u2 p.1, lev p.2)
  have hu2 : ∀ v, ‖v‖ = 1 → κ (u2 v : ℂ) = v := fun v hv => by simp [u2, hv]
  have hdom : ∀ {p : E2 × ℝ}, p ∈ sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1 → ‖p.1‖ = 1 :=
    fun hp => mem_sphere_zero_iff_norm.1 hp.1
  obtain ⟨s, hs, hsa, hsb⟩ := K.slabsInBody'.exists_insert
    K.nonempty_homeomorph_ball (a := a2)
    (by
      refine ha.continuous.comp_continuousOn (ContinuousOn.prodMk ?_
        (continuous_projIcc.comp continuous_snd).continuousOn)
      rw [IsInducing.subtypeVal.continuousOn_iff]
      exact (κ.symm.continuous.comp continuous_fst).continuousOn.congr fun p hp => by
        simp [u2, hdom hp])
    (fun p hp p' hp' h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ha.injective h)
      rw [hlev hp.2, hlev hp'.2, Subtype.mk.injEq] at h2
      simp only at h1
      exact Prod.ext (by rw [← hu2 _ (hdom hp), ← hu2 _ (hdom hp'), h1]) h2)
    (fun p _ => haF (mem_range_self _))
    (fun p _ l w _ h => disjoint_left.1 (haL l) (mem_range_self _) ⟨w, h.symm⟩)
  obtain ⟨φ, hφQ, hφS⟩ := exists_homeomorph_discSquare
  have hφm : ∀ u : sphere (0 : ℂ) 1, φ.symm u ∈ frontier discSquare := fun u => by
    obtain ⟨p, hp, hpu⟩ := hφS.superset u.2
    rw [← hpu, φ.symm_apply_apply]
    exact hp
  have hcs : Continuous fun u : sphere (0 : ℂ) 1 => ρ (φ.symm u) :=
    hρc.comp_continuous (φ.symm.continuous.comp continuous_subtype_val) hφm
  have hbij : Bijective fun u : sphere (0 : ℂ) 1 => ρ (φ.symm u) := by
    refine ⟨fun u v h => Subtype.ext (φ.symm.injective (hρb.injOn (hφm u) (hφm v) h)), fun u => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hρb.surjOn (mem_univ u)
    exact ⟨⟨φ p, hφS ▸ mem_image_of_mem φ hp⟩, by simp⟩
  set τ := radialHomeomorph (hcs.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij))
  have hQ : ∀ {p}, p ∈ discSquare → φ p ∈ closedBall (0 : ℂ) 1 := fun hp =>
    hφQ ▸ mem_image_of_mem φ hp
  let disc : ℝ × ℝ → closedBall (0 : E2) 1 := fun p =>
    if h : p ∈ discSquare then ⟨κ (τ (φ p)), by simpa [τ] using hQ h⟩
    else ⟨0, mem_closedBall_self zero_le_one⟩
  have hdisc : ∀ p ∈ discSquare, (disc p : E2) = κ (τ (φ p)) := fun p hp => by
    simp [disc, dif_pos hp]
  have hfrQ : frontier discSquare ⊆ discSquare := fun p hp => (mem_frontier_discSquare.1 hp).1
  have hdrim : ∀ p ∈ frontier discSquare, (disc p : E2) = κ (ρ p : ℂ) := fun p hp => by
    rw [hdisc p (hfrQ hp)]
    refine congrArg κ ?_
    have := radialHomeomorph_coe (hcs.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij))
      ⟨φ p, hφS ▸ mem_image_of_mem φ hp⟩
    refine this.trans ?_
    show (ρ (φ.symm (φ p)) : ℂ) = _
    rw [φ.symm_apply_apply]
  have hnorm : ∀ p ∈ discSquare, ‖(disc p : E2)‖ = 1 ↔ p ∈ frontier discSquare := fun p hp => by
    rw [hdisc p hp, LinearIsometryEquiv.norm_map, norm_radialHomeomorph,
      ← mem_sphere_zero_iff_norm, ← hφS, φ.injective.mem_set_image]
  -- the slab on its rim
  have hrim : ∀ p ∈ frontier discSquare, ∀ r : Icc (-1 : ℝ) 1,
      s (disc p, r) = a (ρ p, lev ((r : ℝ) / 2)) := fun p hp r => by
    have hn := (hnorm p (hfrQ hp)).2 hp
    rw [hsa (disc p, r) hn]
    refine congrArg (fun u => a (u, _)) (Subtype.ext (κ.injective ?_))
    rw [hu2 _ hn, hdrim p hp]
  have hnp : ∀ v : E2, v ∈ sphere (0 : E2) 1 → ‖v‖ = 1 := fun v hv => mem_sphere_zero_iff_norm.1 hv
  refine ⟨{
    side := side
    arc := arc
    continuousOn_arc := harcc
    injOn_arc := harci
    arc_mem_boundary_iff := harcb
    isOpen_arc := harcopen
    essential := fun η γ hγ hη hh => ?_
    slab := s
    slabsInBody_cons := hs
    nonempty_homeomorph_cons := hsb
    disc := disc
    continuousOn_disc := ?_
    bijOn_disc := ?_
    norm_disc_eq_one_iff := hnorm
    slab_disc_lower := fun t ht v hv => ?_
    slab_disc_upper := fun p hp hu r => ?_
    eq_disc_lower_of_mem_bandSides := fun w hw => ?_ }⟩
  · -- essential
    refine hH ?_
    let m : C(K.surface, K.bandSides) := ⟨fun g => ⟨K.band (g, faceLevel side),
      mem_image_of_mem K.band (abs_faceLevel side)⟩,
      (K.isEmbedding_band.continuous.comp (by fun_prop)).subtype_mk _⟩
    have hm : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → (m (arc (t, 0)) : W) = H.bandArc.extend t :=
      fun {t} ht => by
      show K.band (arc (t, 0), faceLevel side) = _
      rw [hband _ ⟨ht, by norm_num⟩, ← hmid ht]
      show a (_, lev (0 / 4)) = _
      rw [zero_div, hlev (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]
    have h0 : (⟨H.source, H.bandArc.source ▸ (H.bandArc_mem 0).2⟩ : K.bandSides) = m (arc (0, 0)) :=
      Subtype.ext ((hm (left_mem_Icc.2 zero_le_one)).trans (by simp)).symm
    have h1 : (⟨H.target, H.bandArc.target ▸ (H.bandArc_mem 1).2⟩ : K.bandSides) = m (arc (1, 0)) :=
      Subtype.ext ((hm (right_mem_Icc.2 zero_le_one)).trans (by simp)).symm
    refine ⟨(η.map m.continuous).cast h0 h1, fun t => ?_, ?_⟩
    · exact mem_image_of_mem K.band ⟨abs_faceLevel side, hη t⟩
    · obtain ⟨F⟩ := Path.Homotopic.map hh m
      refine ⟨(F.cast rfl rfl).pathCast h0 h1 |>.cast rfl (Path.ext (funext fun t => ?_))⟩
      refine Subtype.ext ?_
      show (m (γ t) : W) = H.bandArc t
      rw [hγ t, hm t.2, Path.extend_apply _ t.2]
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact ((κ.continuous.comp (τ.continuous.comp φ.continuous)).continuousOn).congr hdisc
  · refine ⟨fun _ _ => mem_univ _, fun p hp p' hp' h => ?_, fun v _ => ?_⟩
    · refine φ.injective (τ.injective (κ.injective ?_))
      rw [← hdisc p hp, ← hdisc p' hp', h]
    · obtain ⟨p, hp, hpv⟩ := hφQ.superset (show τ.symm (κ.symm v) ∈ closedBall (0 : ℂ) 1 by
        rw [mem_closedBall_zero_iff, ← norm_radialHomeomorph _ (τ.symm _),
          show ‖τ (τ.symm (κ.symm v))‖ = ‖κ.symm (v : E2)‖ by rw [τ.apply_symm_apply],
          LinearIsometryEquiv.norm_map]
        exact mem_closedBall_zero_iff.1 v.2)
      refine ⟨p, hp, Subtype.ext ?_⟩
      rw [hdisc p hp, hpv, τ.apply_symm_apply, κ.apply_symm_apply]
  · rw [hrim _ (hfr ht), hband _ ⟨ht, by constructor <;> linarith [hv.1, hv.2]⟩]
    show a (_, lev (v / 2 / 2)) = a (_, lev (v / 4))
    congr 3
    ring
  · rw [hrim p hp r]
    exact ((hcol _).2 (by
      rw [hup p hp hu, Path.extend_apply _ (upperParam_cases hp hu).1]
      exact (H.outerArc_mem _).2) _).1
  · -- the slab meets the sides of the band over the lower edge alone
    have hn : ‖(w.1 : E2)‖ = 1 := by simpa using (hs.mem_iff 0 w).1 (Or.inr hw)
    have hn' := hw
    obtain ⟨z, r⟩ := w
    obtain ⟨p, hp, hpv⟩ : ∃ p ∈ discSquare, disc p = z := by
      obtain ⟨q, hq, hqv⟩ := hφQ.superset (show τ.symm (κ.symm z) ∈ closedBall (0 : ℂ) 1 by
        rw [mem_closedBall_zero_iff, ← norm_radialHomeomorph _ (τ.symm _),
          show ‖τ (τ.symm (κ.symm z))‖ = ‖κ.symm (z : E2)‖ by rw [τ.apply_symm_apply],
          LinearIsometryEquiv.norm_map]
        exact mem_closedBall_zero_iff.1 z.2)
      exact ⟨q, hq, Subtype.ext (by rw [hdisc q hq, hqv, τ.apply_symm_apply, κ.apply_symm_apply])⟩
    have hpf : p ∈ frontier discSquare := (hnorm p hp).1 (hpv ▸ hn)
    obtain ⟨⟨hp1, -⟩, hcase⟩ := mem_frontier_discSquare.1 hpf
    by_cases h1 : p.2 = 1
    · exact ⟨p.1, hp1, hpv.symm.trans (congrArg disc (Prod.ext rfl h1))⟩
    have hu : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 2 := by
      rcases hcase with h | h | h | h
      exacts [.inl h, .inr (.inl h), absurd h h1, .inr (.inr h)]
    exfalso
    rw [← hpv, hrim p hpf r] at hn'
    have hmid' : a (ρ p, r₀) = H.outerArc.extend (upperParam p) := hup p hpf hu
    obtain ⟨hI', h0', h1'⟩ := upperParam_cases hpf hu
    rw [Path.extend_apply _ hI'] at hmid'
    have hseam : a (ρ p, r₀) ∈ K.seam := (hastr _ _).1 (bandSides_inter_outer.subset
      ⟨hn', (hcol _).2 (by rw [hmid']; exact (H.outerArc_mem _).2) _⟩)
    rw [hmid'] at hseam
    refine H.outerArc_notMem_seam _ (fun e => ?_) (fun e => ?_) hseam
    · exact h1 (by rw [h0'.1 (congrArg Subtype.val e :)])
    · exact h1 (by rw [h1'.1 (congrArg Subtype.val e :)])

end HalfDisc

end Carving

end Canon

end
