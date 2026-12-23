/-
Isotopy of ribbon graphs given by curves and squares, and isotopy of their pictures.
-/
import Canon.Bridge.Proofs.CGP.Graph.Isotopy
import Canon.Bridge.Proofs.CGP.Picture.LiftGraph
import Canon.Bridge.Proofs.CGP.Picture.ShownLabel
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Bridge.Proofs.Skein.Ribbon.Isotopy
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Skein.RibbonSkein.Basic

/-!
# Isotopy of closed ribbon graphs

A closed ribbon graph in an oriented three-manifold may be given by framed curves and squares, and
isotopy by smooth families of them, or as a set of coloured points and coupons drawn through a
chart of space, and isotopy by ambient isotopies and by deformations of drawings.  The second form
is a picture of the first.  In a closed manifold every graph of either form has one of the other,
and two graphs are isotopic exactly if their pictures are.

## Main results

* `Published3.Links.ribbonGraph_isIsotopic_iff`: isotopy in the two forms agrees.
* `Published3.Links.ribbonClassEquiv`: so the isotopy classes are the same.
-/

universe v u

open CategoryTheory MonoidalCategory Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Canon (ClosedEmbeddedRibbonGraph CouponColour CouponLabel TangleEnd EmbeddedRibbonGraph
  IsPositiveFrame)
open RibbonSkein.OtherBridge
open RibbonSkein.EmbeddedRibbonGraph (Isotopic IsAmbientIsotopy IsDrawnIsotopy isDrawnIsotopy_iff)
open RibbonGraphB (Diagram Boundary InManifold unitSquare dirParam)
open RibbonGraphB.Diagram.Realisation (loopIndex edgeIndex)

namespace RibbonIsotopy

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- A label is determined by its lines of ends and its colour. -/
theorem label_ext {l l' : CouponLabel V (CouponColour V)} (hb : l.bottom = l'.bottom)
    (ht : l.top = l'.top) (h : labelArrow l = labelArrow l') : l = l' := by
  obtain ⟨s, t, f⟩ := l
  obtain ⟨s', t', f'⟩ := l'
  obtain rfl : s = s' := hb
  obtain rfl : t = t' := ht
  have h' : (lineObjIso s).hom ≫ f ≫ (lineObjIso t).inv =
      (lineObjIso s).hom ≫ f' ≫ (lineObjIso t).inv := Arrow.mk_injective _ _ h
  rw [cancel_epi, cancel_mono] at h'
  rw [h']

omit [MonoidalCategory V] [RightRigidCategory V] in
/-- There is no square in a manifold without points. -/
theorem isEmpty_square (M : Type*) [IsEmpty M] : IsEmpty ((unitSquare → M) × Arrow V) :=
  ⟨fun w => isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)⟩

/-- A smooth map of the plane into an open set around the unit square that fixes the square. -/
theorem exists_clamp {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hsub : unitSquare ⊆ W) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ EqOn ρ id unitSquare ∧ ∀ q, ρ q ∈ W := by
  obtain ⟨δ, hδ, hδW⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open hW hsub
  obtain ⟨ρ, hρ, hρid, hρmem⟩ := TangleB.Curve.exists_contDiff_clamp hδ
  refine ⟨fun q => (ρ q.1, ρ q.2), (hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd),
    fun q hq => Prod.ext (hρid _ hq.1) (hρid _ hq.2), fun q => hδW ?_⟩
  refine Metric.mem_cthickening_of_dist_le _
    ((projIcc (0 : ℝ) 1 zero_le_one (ρ q.1) : ℝ), (projIcc (0 : ℝ) 1 zero_le_one (ρ q.2) : ℝ))
    δ _ ⟨Subtype.prop _, Subtype.prop _⟩ ?_
  have key : ∀ x : ℝ, x ∈ Icc (-δ) (1 + δ) →
      dist x (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ≤ δ := fun x hx => by
    rw [coe_projIcc, Real.dist_eq, abs_le]
    rcases le_total x 0 with h | h <;> rcases le_total x 1 with h' | h' <;>
      simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right, zero_le_one] <;>
      constructor <;> linarith [hx.1, hx.2]
  exact max_le (key _ (hρmem _)) (key _ (hρmem _))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} {A B : InManifold V o}

/-- The colours of the diagram of a graph read in space are the labels of the graph. -/
theorem colourLabelling_lab (L : Lift φ T) (hT : IsUprightIn φ T) (c : Fin T.1.numCoupons) :
    (L.diagram hT).colourLabelling.lab c = T.1.label c :=
  label_ext (baseEnds_colouringOf T c false) (baseEnds_colouringOf T c true)
    (((L.diagram hT).labelArrow_colourLabelling c).trans (arrow_colouringOf T c))

/-- The identical change of the colour of a coupon, for the lines of ends mapped by the
identity. -/
def couponId {s t : List (TangleEnd V)} (f : CouponColour V s t) :
    CouponColour V (s.map (Prod.map id id)) (t.map (Prod.map id id)) :=
  cast (by rw [Prod.map_id, List.map_id, List.map_id]) f

theorem mapColours_couponId (l : CouponLabel V (CouponColour V)) :
    l.mapColours id couponId = l := by
  refine CouponLabel.ext ?_ ?_ (cast_heq _ _)
  · show l.bottom.map (Prod.map id id) = _
    rw [Prod.map_id, List.map_id]
  · show l.top.map (Prod.map id id) = _
    rw [Prod.map_id, List.map_id]

/-- The identity carries the embedded graph of a graph read in space onto the graph. -/
theorem isCarriedBy_embedded [T2Space M] (L : Lift φ T) (hT : IsUprightIn φ T)
    (R : (L.diagram hT).Realisation) :
    EmbeddedRibbonGraph.IsCarriedBy id (R.embedded (L.diagram hT).colourLabelling φ.isEmbeddingOn
      (L.support_subset_nhd hT) (not_isFree_graphOf T)).1 T.1 := by
  obtain ⟨eL, eE, eC, hL, hE, hC, h⟩ := L.isCarriedBy_embedded hT R id couponId
    (L.diagram hT).colourLabelling (fun _ => rfl) fun c =>
      (colourLabelling_lab L hT c).trans (mapColours_couponId _).symm
  exact ⟨eL, eE, eC, hL, hE, fun c => (mapColours_couponId _).symm.trans (hC c), h⟩

/-- **Graphs with one picture are isotopic.** -/
theorem isIsotopic_of_isPictureOf [T2Space M]
    (hC : ∀ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      ∃ φ : SpaceChart o, IsUprightIn φ S)
    (h : IsPictureOf T A) (h' : IsPictureOf T' A) : T.IsIsotopic T' := by
  obtain ⟨φ, hφ⟩ := hC T
  obtain ⟨φ', hφ'⟩ := hC T'
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hφ h
  obtain ⟨L', hL'⟩ := exists_lift_graph_eq hφ' h'
  obtain ⟨R⟩ := (L.diagram hφ).exists_realisation
  obtain ⟨R'⟩ := (L'.diagram hφ').exists_realisation
  have h1 := isCarriedBy_embedded L hφ R
  have h2 := isCarriedBy_embedded L' hφ' R'
  have h3 := Diagram.Realisation.isCarriedBy_of_image_eq (Λ' := (L.diagram hφ).colourLabelling)
    (Λ := (L'.diagram hφ').colourLabelling) id (fun _ => rfl) (fun _ => rfl)
    (fun c c' he ha => label_ext (he false) (he true)
      (((L'.diagram hφ').labelArrow_colourLabelling c).trans
        (ha.trans ((L.diagram hφ).labelArrow_colourLabelling c').symm)))
    R R' φ.isEmbeddingOn (L.support_subset_nhd hφ) (not_isFree_graphOf T) φ.preservesAt
    φ'.isEmbeddingOn (L'.support_subset_nhd hφ') (not_isFree_graphOf T') φ'.preservesAt
    (congrArg InManifold.figure (hL.trans hL'.symm))
  exact (Relation.EqvGen.symm _ _ (Canon.EmbeddedRibbonGraph.IsCarriedBy.isIsotopic h1)).trans _ _ _
    ((Canon.EmbeddedRibbonGraph.IsCarriedBy.isIsotopic h3).trans _ _ _
      (Canon.EmbeddedRibbonGraph.IsCarriedBy.isIsotopic h2))

/-- **The ends of a family of diagrams in an open set have graphs one step of isotopy apart.** -/
theorem exists_isotopyStep (G : Diagram.Family (Boundary.empty : Boundary V) Boundary.empty univ)
    {ψ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)} (hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3) ψ U)
    (hU : ∀ t, (G.diagram t (mem_univ t)).support ⊆ U) :
    ∃ (R₀ : (G.diagram 0 (mem_univ 0)).Realisation) (R₁ : (G.diagram 1 (mem_univ 1)).Realisation),
      ClosedEmbeddedRibbonGraph.IsotopyStep
        (R₀.embedded (G.diagram 0 (mem_univ 0)).colourLabelling hψ (hU 0)
          (Diagram.not_isFree_empty _))
        (R₁.embedded (G.diagram 1 (mem_univ 1)).colourLabelling hψ (hU 1)
          (Diagram.not_isFree_empty _)) := by
  obtain ⟨g, hgs, hg⟩ := G.exists_shearFamily
  obtain ⟨side, hside, hR⟩ := G.exists_sideFamily hgs hg
  choose R hRg hRs using hR
  have hS : ∀ r, ContDiff ℝ ∞ (G.strand r) := fun r =>
    contDiffOn_univ.1 (by simpa using G.strand_contDiffOn r)
  have hP : ∀ c, ContDiff ℝ ∞ (G.plaque c) := fun c =>
    contDiffOn_univ.1 (by simpa using G.plaque_contDiffOn c)
  -- the time is kept in the unit interval
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hτ0 : τ 0 = 0 := Real.smoothTransition.zero
  have hτ1 : τ 1 = 1 := Real.smoothTransition.one
  have hτI : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let band : Fin G.graph.ribbons → ℝ × ℝ → TangentBundle (𝓡 3) M := fun r p =>
    tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ψ ⟨G.strand r (τ p.1, dirParam (G.graph.dir r) p.2),
      side r (τ p.1, dirParam (G.graph.dir r) p.2)⟩
  have hband : ∀ r (J : Set (ℝ × ℝ)), (∀ p ∈ J, G.graph.annular r = true ∨
      dirParam (G.graph.dir r) p.2 ∈ Icc (0 : ℝ) 1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (band r) J := fun r J hJ => by
    have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => (τ p.1, dirParam (G.graph.dir r) p.2) :=
      (hτ.comp contDiff_fst).prodMk ((RibbonGraphB.contDiff_dirParam _).comp contDiff_snd)
    have h3 := ((hS r).comp hd).contMDiff.prodMk ((hside r).comp hd).contMDiff
    rw [chartedSpaceSelf_prod] at h3
    exact (EmbeddedRibbonGraph.contMDiffOn_tangentMap hψ.isOpen hψ.smooth).comp
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h3).contMDiffOn fun p hp =>
        hU (τ p.1) ((G.diagram (τ p.1) (mem_univ _)).strand_mem_support_or r (hJ p hp))
  have hbandR : ∀ s u, τ s = u → ∀ r t, (R u).band (𝓡 3) ψ r t = band r (s, t) := by
    rintro s _ rfl r t
    show tangentMap _ _ ψ ⟨G.strand r (τ s, dirParam _ t), (R (τ s)).side r (dirParam _ t)⟩ = _
    rw [hRs (τ s)]
    rfl
  -- the squares
  have hclamp : ∀ c, ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ EqOn ρ id unitSquare ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ q, G.plaque c (s, g c (s, ρ q), (ρ q).2) ∈ U := fun c => by
    have hc : Continuous fun p : ℝ × ℝ × ℝ => G.plaque c (p.1, g c p, p.2.2) :=
      (hP c).continuous.comp (continuous_fst.prodMk ((hgs c).continuous.prodMk
        (continuous_snd.comp continuous_snd)))
    obtain ⟨u, w, -, hw, hu, hsw, hsub⟩ := generalized_tube_lemma (isCompact_Icc (a := (0 : ℝ))
      (b := 1)) (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare)
      (hψ.isOpen.preimage hc) (fun p hp => hU p.1 (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _
        ((RibbonGraphB.bijOn_shear ((hg p.1).contDiff c) ((hg p.1).side c)
          ((hg p.1).pos c)).mapsTo hp.2)⟩)))
    obtain ⟨ρ, hρ, hid, hmem⟩ := exists_clamp hw hsw
    exact ⟨ρ, hρ, hid, fun s hs q => hsub (show (s, ρ q) ∈ u ×ˢ w from ⟨hu hs, hmem q⟩)⟩
  choose ρ hρ hρid hρU using hclamp
  let sq : Fin G.graph.coupons → ℝ × ℝ × ℝ → M := fun c p =>
    ψ (G.plaque c (τ p.1, g c (τ p.1, ρ c p.2), (ρ c p.2).2))
  have hsq : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (sq c) := fun c => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (τ p.1, ρ c p.2) :=
      (hτ.comp contDiff_fst).prodMk ((hρ c).comp contDiff_snd)
    exact hψ.smooth.comp_contMDiff ((hP c).comp ((hτ.comp contDiff_fst).prodMk
      (((hgs c).comp h1).prodMk (contDiff_snd.comp ((hρ c).comp contDiff_snd))))).contMDiff
      fun p => hρU c _ (hτI p.1) p.2
  have hsqR : ∀ s u, τ s = u → ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      (R u).coupon hψ (hU u) c q = sq c (s, q) := by
    rintro s _ rfl c q hq
    have hq' : q ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
    rw [(R (τ s)).coupon_eq hψ _ c hq', hRg (τ s)]
    show _ = ψ (G.plaque c (τ s, g c (τ s, ρ c q), (ρ c q).2))
    rw [hρid c hq']
    rfl
  have hdir : ∀ r : {r // G.graph.annular r = false}, ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      G.graph.annular r.1 = true ∨ dirParam (G.graph.dir r.1) p.2 ∈ Icc (0 : ℝ) 1 := fun r p hp =>
    Or.inr (RibbonGraphB.dirParam_mem_Icc hp.2)
  refine ⟨R 0, R 1, fun i => band (loopIndex (G.diagram 0 (mem_univ 0)) i).1,
    fun i => band (edgeIndex (G.diagram 0 (mem_univ 0)) i).1, sq,
    fun i => contMDiffOn_univ.1 (hband _ _ fun p _ =>
      Or.inl (loopIndex (G.diagram 0 (mem_univ 0)) i).2),
    fun i => hband _ _ (hdir (edgeIndex (G.diagram 0 (mem_univ 0)) i)), hsq, fun s => ?_,
    fun i t => ?_, fun i t _ => ?_, fun c q hq => ?_, ?_⟩
  · exact ⟨(R (τ s)).embedded (G.diagram (τ s) (mem_univ _)).colourLabelling hψ (hU (τ s))
      (Diagram.not_isFree_empty _), Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun i t => hbandR s _ rfl _ t, fun i t _ => hbandR s _ rfl _ t,
      hsqR s _ rfl⟩
  · exact (hbandR 0 0 hτ0 _ t).symm
  · exact (hbandR 0 0 hτ0 _ t).symm
  · exact (hsqR 0 0 hτ0 c q hq).symm
  · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i t => hbandR 1 1 hτ1 _ t, fun i t _ => hbandR 1 1 hτ1 _ t, hsqR 1 1 hτ1⟩

/-- **An injective immersion that keeps the orientation carries pictures to pictures.** -/
theorem isPictureOf_map {f : M → M} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) f x)) (ho : o.Preserves o f)
    (hAB : InManifold.IsImage f A B) (hA : IsPictureOf T A) :
    IsPictureOf (T.map hf hinj himm) B := by
  have hcurve : ∀ a t, (T.map hf hinj himm).1.curve a t = f (T.1.curve a t) := fun a t =>
    T.1.curve_map hf hinj himm a t
  have hvel : ∀ a, ∀ t ∈ T.1.domain a,
      ((T.map hf hinj himm).1.velocity a t : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) f (T.1.curve a t) (T.1.velocity a t) := fun a t ht =>
    T.1.velocity_map hf hinj himm a ht
  have hdom : ∀ a, (T.map hf hinj himm).1.domain a = T.1.domain a := by rintro (i | i) <;> rfl
  have hcol : ∀ a, (T.map hf hinj himm).1.strandColour a = T.1.strandColour a := by
    rintro (i | i) <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hAB.image_support
    rw [InManifold.support_eq_carrier, InManifold.support_eq_carrier, hA.carrier_eq] at h
    exact h.symm.trans (T.1.image_map hf hinj himm).symm
  · rw [hAB.2, hA.coupons_eq]
    ext w
    constructor
    · rintro ⟨w₀, ⟨c, hc, ρ, hρ, hρ'⟩, rfl⟩
      exact ⟨c, hc, ρ, fun q => congrArg f (hρ q), hρ'⟩
    · rintro ⟨c, hc, ρ, hρ, hρ'⟩
      exact ⟨((fun q : unitSquare => T.1.coupon c q) ∘ ρ, w.2), ⟨c, hc, ρ, fun q => rfl, hρ'⟩,
        Prod.ext (funext fun q => (hρ q).symm) rfl⟩
  · intro z' hz'
    rw [hAB.1] at hz'
    obtain ⟨z, hz, rfl⟩ := hz'
    obtain ⟨a, t, ht, r, hr, hz1, hz2, hz3, hz4⟩ := hA.exists_strand z hz
    refine ⟨a, t, (hdom a).symm ▸ ht, r, hr, ?_, ?_, hz3.trans (hcol a).symm, ?_⟩
    · exact (congrArg f hz1).trans (hcurve a t).symm
    · rw [hvel a t ht, ← hz1]
      exact (congrArg (mfderiv (𝓡 3) (𝓡 3) f z.1) hz2).trans (map_smul _ r _)
    · obtain ⟨hdim, hp⟩ := (o.preservesAt_iff_other o f z.1).1 (ho z.1)
      refine Eq.mp (congrArg (IsPositiveFrame _) (funext fun i => ?_)) ((hp _).1 hz4)
      simp only [Canon.frameMap, frame3]
      rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hdim i) =
        Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
      generalize Fin.cast finrank_euclideanSpace_fin i = k
      fin_cases k
      · rfl
      · refine ((congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : EuclideanSpace ℝ (Fin 3)))
          (T.1.band_map hf hinj himm a t)).trans ?_).symm
        show (mfderiv (𝓡 3) (𝓡 3) f (T.1.curve a t) (T.1.band a t).2 : EuclideanSpace ℝ (Fin 3)) = _
        rw [← hz1]
        rfl
      · rfl
  · intro a t ht r hr
    rw [hdom] at ht
    obtain ⟨n, hn⟩ := hA.strand_mem a t ht r hr
    refine ⟨mfderiv (𝓡 3) (𝓡 3) f (T.1.curve a t) n, ?_⟩
    rw [hAB.1]
    refine ⟨_, hn, RibbonGraphB.sigma_tangent_ext (hcurve a t).symm ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl (hcol a).symm)
    exact (map_smul _ r _).trans (congrArg (r • ·) (hvel a t ht).symm)

/-- Graphs whose pictures are the ends of a deformation inside one drawing are isotopic. -/
theorem isIsotopic_of_isDrawnIsotopy [T2Space M]
    (hC : ∀ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      ∃ φ : SpaceChart o, IsUprightIn φ S)
    (h : IsDrawnIsotopy A B) (hA : IsPictureOf T A) (hB : IsPictureOf T' B) :
    T.IsIsotopic T' := by
  obtain ⟨P, P', F, hn, hc, h0, h1, hs, rfl, rfl⟩ := isDrawnIsotopy_iff.1 h
  have hψ := (chartOfDrawing P).isEmbeddingOn
  have hU : ∀ t, (F.extend.diagram t (mem_univ t)).support ⊆ P.nhd := fun t =>
    hs (Real.smoothTransition t)
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have e0 : P.diagram = F.extend.diagram 0 (mem_univ 0) :=
    F.extend.eq_diagram _ (h0 ▸ show F.shapeAt 0 = F.shapeAt (Real.smoothTransition 0) by
      rw [Real.smoothTransition.zero])
  have e1 : P'.diagram = F.extend.diagram 1 (mem_univ 1) :=
    F.extend.eq_diagram _ (h1 ▸ show F.shapeAt 1 = F.shapeAt (Real.smoothTransition 1) by
      rw [Real.smoothTransition.one])
  obtain ⟨R₀, R₁, hstep⟩ := exists_isotopyStep F.extend hψ hU
  have key : ∀ (Q : InManifold.Drawing V o) (D : Diagram Boundary.empty Boundary.empty)
      (ψ : ℝ × ℝ × ℝ → M) (U : Set (ℝ × ℝ × ℝ)), Q.diagram = D → Q.chart = ψ → Q.nhd = U →
      ∀ (hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3) ψ U) (hD : D.support ⊆ U) (R : D.Realisation),
      IsPictureOf (R.embedded D.colourLabelling hψ hD D.not_isFree_empty) Q.graph := by
    rintro Q _ _ _ rfl rfl rfl hψ hD R
    exact isPictureOf_embedded Q R hψ
  exact (isIsotopic_of_isPictureOf hC hA (key P _ _ _ e0 rfl rfl hψ (hU 0) R₀)).trans _ _ _
    ((Relation.EqvGen.rel _ _ hstep).trans _ _ _
      (isIsotopic_of_isPictureOf hC (key P' _ _ _ e1 hc hn hψ (hU 1) R₁) hB))

/-- Graphs whose pictures are the ends of an ambient isotopy are isotopic. -/
theorem isIsotopic_of_isAmbientIsotopy [T2Space M]
    (hC : ∀ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      ∃ φ : SpaceChart o, IsUprightIn φ S) {Φ : ℝ → M → M}
    (h : IsAmbientIsotopy Φ A B) (hA : IsPictureOf T A) (hB : IsPictureOf T' B) :
    T.IsIsotopic T' := by
  obtain ⟨hΦ, h0, hdiff, hAB⟩ := h
  choose e he using hdiff
  obtain rfl : (fun t => ⇑(e t)) = Φ := funext he
  have ho := o.preserves_of_diffeomorph_family e hΦ (Diffeomorph.ext h0) 1
  have himm : ∀ s x, Injective (mfderiv (𝓡 3) (𝓡 3) (e s) x) := fun s x =>
    ((e s).mfderivToContinuousLinearEquiv (by simp) x).injective
  exact (ClosedEmbeddedRibbonGraph.isIsotopic_map T hΦ (fun s => (e s).injective) himm h0).trans
    _ _ _ (isIsotopic_of_isPictureOf hC (isPictureOf_map _ _ _ ho hAB hA) hB)

/-- Isotopy of closed graphs is isotopy of their pictures, if every closed graph is upright in a
chart of space. -/
theorem isIsotopic_iff_isotopic_of_upright [T2Space M]
    (hC : ∀ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      ∃ φ : SpaceChart o, IsUprightIn φ S)
    (hA : IsPictureOf T A) (hB : IsPictureOf T' B) : T.IsIsotopic T' ↔ Isotopic A B := by
  refine ⟨fun h => rel_of_isIsotopic (Relation.EqvGen.is_equivalence _)
    (fun P P' F hn hc h0 h1 hF =>
      (isDrawnIsotopy_iff.2 ⟨P, P', F, hn, hc, h0, h1, hF, rfl, rfl⟩).isotopic) hC h hA hB,
    fun h => ?_⟩
  induction h generalizing T T' with
  | rel A B h =>
    obtain ⟨Φ, h⟩ | h := h
    exacts [isIsotopic_of_isAmbientIsotopy hC h hA hB, isIsotopic_of_isDrawnIsotopy hC h hA hB]
  | refl A => exact isIsotopic_of_isPictureOf hC hA hB
  | symm A B _ ih => exact (ih hB hA).symm
  | trans A B C _ _ ih ih' =>
    obtain ⟨S, hS⟩ := exists_graph_isPictureOf B
    exact (ih hA hS).trans _ _ _ (ih' hS hB)

end RibbonIsotopy

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} {A B : InManifold V o}

variable (o T) in
/-- **Every closed graph in a closed manifold has a picture.** -/
theorem RibbonIsotopy.exists_picture : ∃ A : InManifold V o, IsPictureOf T A := by
  cases isEmpty_or_nonempty M
  · have := RibbonIsotopy.isEmpty_square (V := V) M
    refine ⟨InManifold.void o, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, fun z => ?_,
      fun e t => ?_⟩⟩
    exacts [isEmptyElim z.1, isEmptyElim (T.1.curve e t)]
  · obtain ⟨φ, hφ⟩ := exists_isUprightIn o T
    exact RibbonSkein.OtherBridge.exists_isPictureOf hφ

/-- **Closed ribbon graphs in a closed oriented three-manifold are isotopic exactly if their
pictures are.** -/
theorem ribbonGraph_isIsotopic_iff (hA : IsPictureOf T A) (hB : IsPictureOf T' B) :
    ClosedEmbeddedRibbonGraph.isotopySetoid V (CouponColour V) (𝓡 3) M T T' ↔ Isotopic A B := by
  cases isEmpty_or_nonempty M
  · have := RibbonIsotopy.isEmpty_square (V := V) M
    obtain rfl : A = B := InManifold.ext_figure (Subsingleton.elim _ _)
    refine iff_of_true (.rel _ _ (.of_hasPieces ?_)) (.refl _)
    have hl : ∀ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
        IsEmpty (Fin S.1.numLoops) ∧ IsEmpty (Fin S.1.numEdges) ∧ IsEmpty (Fin S.1.numCoupons) :=
      fun S => ⟨⟨fun i => isEmptyElim (S.1.loop i 0).proj⟩,
        ⟨fun i => isEmptyElim (S.1.edge i 0).proj⟩, ⟨fun c => isEmptyElim (S.1.coupon c 0)⟩⟩
    obtain ⟨_, _, _⟩ := hl T
    obtain ⟨_, _, _⟩ := hl T'
    exact ⟨.equivOfIsEmpty _ _, .equivOfIsEmpty _ _, .equivOfIsEmpty _ _, isEmptyElim, isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  · exact RibbonIsotopy.isIsotopic_iff_isotopic_of_upright (exists_isUprightIn o) hA hB

variable (V o) in
/-- The isotopy classes of closed ribbon graphs given by curves and squares are the isotopy classes
of ribbon graphs: a graph goes to its picture. -/
def ribbonClassEquiv :
    Quotient (ClosedEmbeddedRibbonGraph.isotopySetoid V (CouponColour V) (𝓡 3) M) ≃
      RibbonSkein.EmbeddedRibbonGraph.Class V o :=
  have h (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :=
    (RibbonIsotopy.exists_picture o T).choose_spec
  Equiv.ofBijective
    (Quotient.lift (fun T => .mk (RibbonIsotopy.exists_picture o T).choose)
      fun T T' e => Quotient.sound ((ribbonGraph_isIsotopic_iff (h T) (h T')).1 e))
    ⟨by
      rintro ⟨T⟩ ⟨T'⟩ e
      exact Quotient.sound ((ribbonGraph_isIsotopic_iff (h T) (h T')).2 (Quotient.exact e)), by
      rintro ⟨A⟩
      obtain ⟨T, hT⟩ := exists_graph_isPictureOf A
      exact ⟨⟦T⟧, Quotient.sound ((ribbonGraph_isIsotopic_iff (h T) hT).1 (.refl _))⟩⟩

/-- The class of a graph goes to the class of its picture. -/
theorem ribbonClassEquiv_mk (hA : IsPictureOf T A) :
    ribbonClassEquiv V o ⟦T⟧ = .mk A :=
  Quotient.sound ((ribbonGraph_isIsotopic_iff
    (RibbonIsotopy.exists_picture o T).choose_spec hA).1 (.refl _))

end Published3.Links
