/-
Ribbon graphs of a closed 3-manifold are isotopic exactly when they are pictures of isotopic
graphs given by curves and squares.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Isotopy
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PictureDrawing
import Canon.Lemmas.Links5.Proofs.Skein.DrawnIsotopy
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Skein.RibbonSkein.Basic

/-!
# Isotopy of ribbon graphs and of their pictures

A ribbon graph of an oriented closed 3-manifold is a figure, `RibbonGraphB.InManifold`; it is the
picture of closed graphs given by framed curves and squares, `Canon.ClosedEmbeddedRibbonGraph`.
Each side has its own notion of isotopy.  Two figures are isotopic when ambient isotopies and
deformations inside one drawing join them, two graphs when smooth families of curves and squares
do.  These are the same relation, and the isotopy classes correspond to each other.

## Main definitions

* `Links5.isotopyClassEquiv`: the isotopy classes correspond to each other.

## Main results

* `Links5.isIsotopic_of_isPictureOf`: graphs with one picture are isotopic.
* `Links5.isIsotopic_iff_isotopic`: graphs are isotopic exactly when their pictures are.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph)
open RibbonGraphB (InManifold)
open RibbonSkein.OtherBridge (IsPictureOf)
open RibbonSkein.EmbeddedRibbonGraph (Class IsAmbientIsotopy IsDrawnIsotopy Isotopic)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Map

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M} {A B : InManifold C o}

/-- A diffeomorphism that preserves the orientation carries a picture of a graph onto a picture of
the image of the graph. -/
theorem isPictureOf_map (hS : IsPictureOf S A) (e : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (he : o.Preserves o e)
    (himm : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) e x)) (hAB : InManifold.IsImage e A B) :
    IsPictureOf (S.map e.contMDiff e.injective himm) B := by
  have hcurve : ∀ a t, (S.map e.contMDiff e.injective himm).1.curve a t = e (S.1.curve a t) :=
    fun a t => S.1.curve_map e.contMDiff e.injective himm a t
  have hvel : ∀ a, ∀ t ∈ S.1.domain a,
      ((S.map e.contMDiff e.injective himm).1.velocity a t : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) e (S.1.curve a t) (S.1.velocity a t) := fun a t ht =>
    S.1.velocity_map e.contMDiff e.injective himm a ht
  have hdom : ∀ a, (S.map e.contMDiff e.injective himm).1.domain a = S.1.domain a := by
    rintro (i | i) <;> rfl
  have hcol : ∀ a, (S.map e.contMDiff e.injective himm).1.strandColour a = S.1.strandColour a := by
    rintro (i | i) <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← InManifold.support_eq_carrier, ← hAB.image_support, InManifold.support_eq_carrier,
      hS.carrier_eq]
    exact (S.1.image_map e.contMDiff e.injective himm).symm
  · rw [hAB.2, hS.coupons_eq]
    ext w
    constructor
    · rintro ⟨w₀, ⟨c, hc, ρ, hρ, hρ'⟩, rfl⟩
      exact ⟨c, hc, ρ, fun q => congrArg e (hρ q), hρ'⟩
    · rintro ⟨c, hc, ρ, hρ, hρ'⟩
      exact ⟨(e.symm ∘ w.1, w.2), ⟨c, hc, ρ, fun q => (congrArg e.symm (hρ q)).trans
        (e.symm_apply_apply _), hρ'⟩, Prod.ext (funext fun q => by simp) rfl⟩
  · rw [hAB.1]
    rintro _ ⟨⟨x, v, n, c⟩, hz, rfl⟩
    obtain ⟨a, t, ht, r, hr, hz1, hz2, hz3, hz4⟩ := hS.exists_strand _ hz
    obtain rfl : x = S.1.curve a t := hz1
    refine ⟨a, t, (hdom a).symm ▸ ht, r, hr, (hcurve a t).symm, ?_, hz3.trans (hcol a).symm, ?_⟩
    · refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
        (mfderiv (𝓡 3) (𝓡 3) e (S.1.curve a t) v : EuclideanSpace ℝ (Fin 3))) hz2).trans ?_
      rw [hvel a t ht]
      exact map_smul _ r _
    · obtain ⟨hdim, hp⟩ := (o.preservesAt_iff_other o e (S.1.curve a t)).1 (he _)
      refine Eq.mp (congrArg (Canon.IsPositiveFrame _) (funext fun i => ?_)) ((hp _).1 hz4)
      simp only [Canon.frameMap, RibbonSkein.OtherBridge.frame3]
      rw [show Fin.cast finrank_euclideanSpace_fin (Fin.cast hdim i) =
        Fin.cast finrank_euclideanSpace_fin i from Fin.ext rfl]
      generalize Fin.cast finrank_euclideanSpace_fin i = k
      fin_cases k
      · rfl
      · exact (congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : EuclideanSpace ℝ (Fin 3)))
          (S.1.band_map e.contMDiff e.injective himm a t)).symm
      · rfl
  · intro a t ht r hr
    rw [hdom] at ht
    obtain ⟨n, hn⟩ := hS.strand_mem a t ht r hr
    rw [hAB.1]
    refine ⟨mfderiv (𝓡 3) (𝓡 3) e (S.1.curve a t) n, _, hn,
      RibbonGraphB.sigma_tangent_ext (hcurve a t).symm (Prod.ext ?_ (Prod.ext rfl (hcol a).symm))⟩
    show (mfderiv (𝓡 3) (𝓡 3) e (S.1.curve a t) (r • S.1.velocity a t) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [hvel a t ht]
    exact map_smul _ r _

end Map

section Empty

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsEmpty M]

/-- In the manifold without points all graphs are isotopic: they are empty. -/
theorem isIsotopic_of_isEmpty (S T : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M) :
    S.IsIsotopic T := by
  have hL (S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M) : IsEmpty (Fin S.1.numLoops) :=
    ⟨fun i => isEmptyElim (S.1.loop i 0).proj⟩
  have hE (S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M) : IsEmpty (Fin S.1.numEdges) :=
    ⟨fun i => isEmptyElim (S.1.edge i 0).proj⟩
  have hC (S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M) :
      IsEmpty (Fin S.1.numCoupons) := ⟨fun c => isEmptyElim (S.1.coupon c 0)⟩
  have h (S' : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M) (l e c) :
      S'.1.HasPieces S.1 l e c :=
    ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, isEmptyElim,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  exact .rel _ _ ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    fun _ => ⟨S, h _ _ _ _⟩, isEmptyElim, isEmptyElim, isEmptyElim, h _ _ _ _⟩

variable {o : Manifold.Orientation (𝓡 3) M}

/-- In the manifold without points all figures agree: they are empty. -/
theorem inManifold_eq_of_isEmpty (A B : InManifold C o) : A = B :=
  InManifold.ext (Subsingleton.elim _ _) (ext fun z => isEmptyElim z.1)
    (ext fun w => isEmptyElim (w.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩))

end Empty

variable [BraidedCategory C] [Canon.RibbonCategory C]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {S T : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M} {A B : InManifold C o}

/-- **Graphs with one picture are isotopic.** -/
theorem isIsotopic_of_isPictureOf (hS : IsPictureOf S A) (hT : IsPictureOf T A) :
    S.IsIsotopic T := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact isIsotopic_of_isEmpty S T
  obtain ⟨Q, RQ, hQ, hcQ⟩ := RibbonSkein.OtherBridge.exists_drawing_isCarriedBy S hS
  obtain ⟨P, RP, hP, hcP⟩ := RibbonSkein.OtherBridge.exists_drawing_isCarriedBy T hT
  refine .trans _ _ _ hcQ.isIsotopic (.trans _ _ _ ?_ (.symm _ _ hcP.isIsotopic))
  refine (RQ.isCarriedBy_of_image_eq (Λ' := Q.diagram.colourLabelling)
    (Λ := P.diagram.colourLabelling) (F := id) (fun _ => rfl) (fun _ => rfl)
    (fun c c' hl ha => P.diagram.colourLabelling_lab_eq Q.diagram hl ha) RP Q.isEmbeddingOn
    Q.support_subset_nhd Q.diagram.not_isFree_empty Q.preservesAt_chart P.isEmbeddingOn
    P.support_subset_nhd P.diagram.not_isFree_empty P.preservesAt_chart ?_).isIsotopic
  exact Q.figure_graph.symm.trans ((congrArg _ (hQ.trans hP.symm)).trans P.figure_graph)

/-- Figures related by a deformation inside a drawing are pictures of isotopic graphs. -/
theorem isIsotopic_of_isDrawnIsotopy (h : IsDrawnIsotopy A B) (hS : IsPictureOf S A)
    (hT : IsPictureOf T B) : S.IsIsotopic T := by
  obtain ⟨⟨⟨D, N, ψ⟩, hP⟩, ⟨⟨D', N', ψ'⟩, hP'⟩, F, hn, hc, h0, h1, hF, rfl, rfl⟩ :=
    RibbonSkein.EmbeddedRibbonGraph.isDrawnIsotopy_iff.1 h
  obtain rfl : N' = N := hn
  obtain rfl : ψ' = ψ := hc
  obtain rfl : D = F.extend.diagram 0 (mem_univ 0) := F.extend.eq_diagram _ (by
    rw [← show F.diagram 0 _ = D from h0, F.shape_diagram]
    show F.shapeAt 0 = F.shapeAt (Real.smoothTransition 0)
    rw [Real.smoothTransition.zero])
  obtain rfl : D' = F.extend.diagram 1 (mem_univ 1) := F.extend.eq_diagram _ (by
    rw [← show F.diagram 1 _ = D' from h1, F.shape_diagram]
    show F.shapeAt 1 = F.shapeAt (Real.smoothTransition 1)
    rw [Real.smoothTransition.one])
  have hN : ∀ t, (F.extend.diagram t (mem_univ t)).support ⊆ N' := fun t => by
    rw [F.eq_diagram (D := F.extend.diagram t (mem_univ t))
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩ rfl]
    exact hF _ _
  set P : InManifold.Drawing C o := ⟨⟨_, N', ψ'⟩, hP⟩
  set P' : InManifold.Drawing C o := ⟨⟨_, N', ψ'⟩, hP'⟩
  obtain ⟨R₀, R₁, hstep⟩ := exists_isotopyStep_within F.extend P.diagram.colourLabelling
    P.isEmbeddingOn hN
  exact .trans _ _ _ (isIsotopic_of_isPictureOf hS
    (RibbonSkein.OtherBridge.isPictureOf_embedded P R₀ P.isEmbeddingOn)) (.trans _ _ _
      (.rel _ _ hstep) (isIsotopic_of_isPictureOf
        (RibbonSkein.OtherBridge.isPictureOf_embedded P' R₁ P'.isEmbeddingOn) hT))

/-- Figures related by an ambient isotopy are pictures of isotopic graphs. -/
theorem isIsotopic_of_isAmbientIsotopy {Φ : ℝ → M → M} (h : IsAmbientIsotopy Φ A B)
    (hS : IsPictureOf S A) (hT : IsPictureOf T B) : S.IsIsotopic T := by
  obtain ⟨hΦ, h0, hd, hAB⟩ := h
  choose e he using hd
  have himm : ∀ t x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Φ t) x) := fun t x => by
    rw [← he t]
    exact (((e t).isLocalDiffeomorph x).bijective_mfderiv (by simp)).1
  have hpres := o.preserves_of_diffeomorph_family e (by simpa only [he] using hΦ)
    (Diffeomorph.ext fun x => by rw [he, h0]; rfl) 1
  have h1 := ClosedEmbeddedRibbonGraph.isIsotopic_map S hΦ
    (fun t => by rw [← he t]; exact (e t).injective) himm h0
  have h2 := isPictureOf_map hS (e 1) hpres (fun x => by rw [he 1]; exact himm 1 x)
    (by rw [he 1]; exact hAB)
  refine .trans _ _ _ h1 (isIsotopic_of_isPictureOf (A := B) ?_ hT)
  convert h2 using 3
  exact (he 1).symm

/-- Isotopic figures are pictures of isotopic graphs. -/
theorem isIsotopic_of_isotopic (h : Isotopic A B) (hS : IsPictureOf S A) (hT : IsPictureOf T B) :
    S.IsIsotopic T := by
  induction h generalizing S T with
  | rel A B h =>
    rcases h with ⟨Φ, h⟩ | h
    · exact isIsotopic_of_isAmbientIsotopy h hS hT
    · exact isIsotopic_of_isDrawnIsotopy h hS hT
  | refl A => exact isIsotopic_of_isPictureOf hS hT
  | symm A B _ ih => exact .symm _ _ (ih hT hS)
  | trans A B D _ _ ih ih' =>
    obtain ⟨U, hU⟩ := RibbonSkein.OtherBridge.exists_graph_isPictureOf B
    exact .trans _ _ _ (ih hS hU) (ih' hU hT)

/-- **Graphs are isotopic exactly when their pictures are.** -/
theorem isIsotopic_iff_isotopic (hS : IsPictureOf S A) (hT : IsPictureOf T B) :
    S.IsIsotopic T ↔ Isotopic A B := by
  refine ⟨fun h => ?_, fun h => isIsotopic_of_isotopic h hS hT⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · exact inManifold_eq_of_isEmpty A B ▸ .refl A
  exact RibbonSkein.OtherBridge.rel_of_isIsotopic (Relation.EqvGen.is_equivalence _)
    (fun P P' F hn hc h0 h1 hF => (RibbonSkein.EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
      ⟨P, P', F, hn, hc, h0, h1, hF, rfl, rfl⟩).isotopic)
    (RibbonSkein.OtherBridge.exists_isUprightIn o) h hS hT

omit [BraidedCategory C] [Canon.RibbonCategory C] in
/-- Every graph has a picture. -/
theorem exists_isPictureOf (o : Manifold.Orientation (𝓡 3) M)
    (S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M) :
    ∃ A : InManifold C o, IsPictureOf S A := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨⟨∅, ∅, ∅, .inl ⟨rfl, rfl, rfl⟩⟩, Subsingleton.elim _ _,
      ext fun w => isEmptyElim (w.1 ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩),
      fun z => isEmptyElim z.1, fun e t => isEmptyElim (S.1.curve e t)⟩
  exact RibbonSkein.OtherBridge.exists_isPictureOf
    (RibbonSkein.OtherBridge.exists_isUprightIn o S).choose_spec

variable (C o) in
/-- **The isotopy classes correspond to each other**: the class of a graph given by curves and
squares goes to the class of its pictures. -/
def isotopyClassEquiv :
    Quotient (ClosedEmbeddedRibbonGraph.isotopySetoid C (CouponColour C) (𝓡 3) M) ≃ Class C o :=
  Equiv.ofBijective
    (Quotient.lift (fun S => Class.mk (exists_isPictureOf o S).choose) fun S T h =>
      Class.mk_eq_mk_iff.2 ((isIsotopic_iff_isotopic (exists_isPictureOf o S).choose_spec
        (exists_isPictureOf o T).choose_spec).1 h)) <| by
    constructor
    · rintro ⟨S⟩ ⟨T⟩ h
      exact Quotient.sound ((isIsotopic_iff_isotopic (exists_isPictureOf o S).choose_spec
        (exists_isPictureOf o T).choose_spec).2 (Class.mk_eq_mk_iff.1 h))
    · rintro ⟨A⟩
      obtain ⟨S, hS⟩ := RibbonSkein.OtherBridge.exists_graph_isPictureOf A
      exact ⟨Quotient.mk _ S, Class.mk_eq_mk_iff.2
        ((isIsotopic_iff_isotopic (exists_isPictureOf o S).choose_spec hS).1 (.refl S))⟩

/-- The class of a graph goes to the class of any of its pictures. -/
theorem isotopyClassEquiv_mk (hS : IsPictureOf S A) :
    isotopyClassEquiv C o (Quotient.mk _ S) = Class.mk A :=
  Class.mk_eq_mk_iff.2
    ((isIsotopic_iff_isotopic (exists_isPictureOf o S).choose_spec hS).1 (.refl S))

end Links5
