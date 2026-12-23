import Canon.Lemmas.Links3.Proofs.Diagram.Drawings
import Canon.Lemmas.Links3.Proofs.WRT.MarkedDiagrams
import Canon.Lemmas.Links3.Proofs.WRT.PairTubes
import Canon.Published3.QuantumInvariant.PairPresentation

/-!
# Presentations of a 3-manifold with a framed link: two versions that agree

Some proofs present a link `L` in a closed oriented 3-manifold, given by curves with vectors, by a
diagram with a set of components marked for surgery
(`Canon.ClosedOrientedManifold.IsLinkPresentedBy`); all components have the blackboard framing. The
official `Published3.IsPairPresentation` presents a framed link made of bands and allows any
integers as framings. With the writhes as framings, and for bands that thicken `L`, they agree.

The statement is about an official oriented code and its translation `Diagram.PD.toLinkDiagram`;
by `Published3.Links.toLinkDiagram_ofUnoriented` every planar code is such a translation.

## Main results

* `Published3.Links.MarkedDiagrams.isLinkPresentedBy_iff_isPairPresentation`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon Diagram WRT Set

namespace Published3.Links.MarkedDiagrams

/-- The component of a dart is the component of the strand through it. -/
theorem componentEquiv_componentOf_eq_componentAt {P : PD} (o : P.Orientation) (d : P.Dart) :
    P.componentEquiv o (P.componentOf d) = (P.toLinkDiagram o).componentAt (d.1, P.isOver d) := by
  obtain ⟨x, rfl⟩ := (P.slotDart o).surjective d
  rw [P.componentEquiv_componentOf, PD.isOver_slotDart]
  refine ((P.toLinkDiagram o).componentAt_visitOfSlot x).symm.trans
    (congrArg (P.toLinkDiagram o).componentAt (Prod.ext rfl ?_))
  obtain ⟨c, t⟩ := x
  fin_cases t <;> rfl

open Knot.Tube in
/-- The bands that surgery carries from the last components of a tube in space are presented by
every diagram of the whole link with the framing numbers of the tube. -/
theorem isLinkPresentedBy_gluedBand {k l : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + l)} (T : Knot.Tube K)
    {N : ClosedOrientedManifold 3} {ψ : SphereThree → N.carrier} {σ : Fin k → ℝ × ℂ → N.carrier}
    (g : (surgeryLink K).IsSurgeryGluing N.orientation T.surgeryTubes ψ σ) {D : LinkDiagram}
    (hF : K.toPeriodOne.IsGeneric)
    {strand : Fin D.numCrossings × Bool → Fin K.toPeriodOne.numComponents × ℝ}
    (hv : D.IsProjectionVia K.toPeriodOne strand) {e : D.Component ≃ Fin (k + l)}
    (he : ∀ v, e (D.componentAt v) = (strand v).1)
    (hf : ∀ i, T.toSpatial.framingNumber i = (K.toPeriodOne.blackboard hF.immersed).framingNumber i)
    {S : Finset D.Component} (hS : ∀ a, a ∈ S ↔ ∃ i : Fin k, e a = Fin.castAdd l i) :
    N.IsLinkPresentedBy (Skein.OtherBridge.bandLink (T.isBandFamily_gluedBand g).isBandGerm)
      D S := by
  let F : Canon.Link := K.toPeriodOne
  let eF : D.Component ≃ Fin F.numComponents := e
  let C : Finset (Fin F.numComponents) := S.map eF.toEmbedding
  have hC : C = Finset.univ.map (Fin.castAddEmb l) := Finset.ext fun i =>
    ⟨fun hi => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
      obtain ⟨j, hj⟩ := (hS a).1 ha
      exact Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj.symm⟩, fun hi => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map.2 ⟨e.symm (Fin.castAdd l j), (hS _).2 ⟨j, e.apply_symm_apply _⟩,
        e.apply_symm_apply _⟩⟩
  have hcard : C.card = k :=
    (congrArg Finset.card hC).trans ((Finset.card_map _).trans (Finset.card_fin k))
  have horder : ∀ j, C.orderEmbOfFin rfl j = (finCongr hcard j).castAdd l := fun j =>
    (congrFun (Finset.orderEmbOfFin_unique rfl (f := fun j => (finCongr hcard j).castAdd l)
      (fun j => (congrArg (_ ∈ ·) hC).mpr
        (Finset.mem_map_of_mem (Fin.castAddEmb l) (Finset.mem_univ _)))
      fun a b hab => hab) j).symm
  have hcurve : ∀ j t, AmbientIsotopy.refl.toFun 1 ((F.sublink C).curve j t) =
      (surgeryLink K).curve (finCongr hcard j) t := fun j t =>
    congrArg (fun i => F.curve i t) (horder j)
  have g' := g.pulled hcurve (Φ := Diffeomorph.refl (𝓡 3) SphereThree ∞) fun _ => rfl
  have hn : T.surgeryFramedLink.framingNumber ∘ finCongr hcard =
      fun j => (F.blackboard hF.immersed).framingNumber (C.orderEmbOfFin rfl j) :=
    _root_.funext fun j => (SpatialFramedLink.framingNumber_eq_of_curve_eq (fun _ => rfl)
      fun _ => rfl).trans ((hf (Fin.castAdd l (finCongr hcard j))).trans
        (congrArg (F.blackboard hF.immersed).framingNumber (horder j).symm))
  have ht := hn ▸ T.hasTubeFramings_surgeryTubes.pulledTube (e := finCongr hcard)
    (ψ := AmbientIsotopy.refl) (g := fun _ => CircleReparam.id) hcurve
  -- the bands with the blackboard framings
  have hq : ∀ x ∈ (surgeryLink K).imageᶜ, toSphereThree x ∉ (surgeryLink K).sphereImage :=
    fun x hx ⟨y, hy, hyx⟩ => hx (toSphereThree_injective hyx ▸ hy)
  have hl : ∀ x ∈ (surgeryLink K).imageᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x :=
    fun x hx => g.isLocalDiffeomorphAt_exterior hx
  obtain ⟨L', hLL', u, hL'⟩ := (Skein.OtherBridge.bandLink
      (T.isBandFamily_gluedBand g).isBandGerm).exists_isIsotopic_of_framings
    (surgeryLink K).isCompact_image.isClosed.isOpen_compl
    (fun x hx => (hl x hx).contMDiffAt.contMDiffWithinAt)
    (fun x hx y hy hxy => toSphereThree_injective (g.exterior_injective (hq x hx) (hq y hy) hxy))
    (fun x hx => ((hl x hx).mfderivToContinuousLinearEquiv (by simp)).injective)
    (K := F) (ι := Fin.natAdd k) (Fin.natAdd_injective l k)
    (fun j t => (congrArg (· ∈ (surgeryLink K).imageᶜ) (T.core _ _)).mp
      (T.toPeriodOne_natAdd_notMem j (t, 0)))
    (fun j => SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq T.toSpatial.isFraming
      (F.blackboard hF.immersed).isFraming (Fin.natAdd k j) (hf _))
    (T.band_bandLink_gluedBand g)
  have hnot : ∀ j : Fin l, e.symm (Fin.natAdd k j) ∉ S := fun j h => by
    obtain ⟨i, hi⟩ := (hS _).1 h
    have hv : k + (j : ℕ) = i := congrArg (fun x : Fin (k + l) => (x : ℕ))
      ((e.apply_symm_apply _).symm.trans hi)
    omega
  let ι : Fin l ≃ {a : D.Component // a ∉ S} :=
    Equiv.ofBijective (fun j => ⟨e.symm (Fin.natAdd k j), hnot j⟩)
      ⟨fun i j h => Fin.natAdd_injective l k (e.symm.injective (congrArg Subtype.val h)),
        fun ⟨a, ha⟩ => by
          obtain ⟨j, hj⟩ | ⟨j, hj⟩ : (∃ j, e a = Fin.castAdd l j) ∨ ∃ j, e a = Fin.natAdd k j := by
            induction h : e a using Fin.addCases with
            | left i => exact Or.inl ⟨i, rfl⟩
            | right j => exact Or.inr ⟨j, rfl⟩
          · exact absurd ((hS a).2 ⟨j, hj⟩) ha
          · exact ⟨j, Subtype.ext (e.symm_apply_eq.2 hj.symm)⟩⟩
  have hι : ∀ j, e (ι j) = Fin.natAdd k j := fun j => e.apply_symm_apply _
  refine ⟨F, hF, strand, eF, hv, he, _, _, _, ht, g', L', hLL', u.trans ι, fun j t => ?_⟩
  refine (hL' j t).trans (congrArg (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)) ?_)
  exact congrArg (fun i => (⟨F.curve i t, (F.blackboard hF.immersed).framing i t⟩ :
    TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) (hι (u j)).symm

variable {M : ClosedOrientedManifold 3} {P : PD} {o : P.Orientation}
  {S : Finset (P.toLinkDiagram o).Component} {L : Canon.FramedLink (𝓡 3) M.carrier}
  {Λ : Skein.FramedLink (𝓡 3) M.carrier}

/-- The strands of an oriented code that are placed on a link mark the code on a diagram of the link
with its components numbered anew. -/
theorem exists_isMarking_ofPeriodOne {n m : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (V : (P.toLinkDiagram o).Visits K.toPeriodOne) (π : Fin m ≃ Fin n) :
    ∃ (D : PlaneDiagram m) (comp : P.Dart → Fin m) (par : P.Dart → ℝ),
      D.IsProjectionOf (Knot.Link.ofPeriodOne K.toPeriodOne π) ∧ P.IsMarking o D comp par ∧
      ∀ d, π (comp d) = (V.strand (d.1, P.isOver d)).1 := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨π⟩
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne V.generic
  have hK : K.reindex π = Knot.Link.ofPeriodOne K.toPeriodOne π :=
    congrArg (Knot.Link.reindex · π) (Knot.Link.ofPeriodOne_toPeriodOne K).symm
  exact ⟨D.reindex π, _, _, hK ▸ hD.reindex π, (Links.isMarking_strand hD V).reindex π,
    fun d => π.apply_symm_apply _⟩

/-- A diagram that presents a pair in the sense of a proof presents it in the official sense. -/
theorem isPairPresentation_of_isLinkPresentedBy
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ)
    (h : M.IsLinkPresentedBy L (P.toLinkDiagram o) S) :
    IsPairPresentation P o (writhes P o) (marks P o S) M.carrier
      (Manifold.Orientation.ofOther M.orientation) Λ := by
  obtain ⟨F, hF, strand, e, hv, he, τ, ψ, σ, hτ, hg, L', hiso, ι, hι⟩ := h
  obtain ⟨n, K, rfl⟩ : ∃ (n : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      K.toPeriodOne = F := ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne F⟩
  obtain ⟨π, T, Λ₀, hπ, hΛ₀, hlink, hS, hband⟩ := exists_tube_of_blackboard hiso hF hτ hg
    (ι.trans (e.subtypeEquiv fun a => (Finset.mem_map' e.toEmbedding).not.symm)) hι
  obtain ⟨D, comp, par, hD, hm, hcomp⟩ := exists_isMarking_ofPeriodOne (hv.visits hF) π
  refine ⟨Λ₀, Quotient.exact (hΛ₀.symm.trans hL), _, _, ⟨_, fun y =>
    (K.toPeriodOne.blackboard hF.immersed).framingNumber (π y)⟩, T,
    (((P.componentEquiv o).trans e).trans π.symm), ψ, hlink, ⟨Equiv.bijective _, _, D, comp, par,
      .refl _, hD, hm, fun d => π.symm_apply_eq.2 ((congrArg e
        (componentEquiv_componentOf_eq_componentAt o d)).trans ((he _).trans (hcomp d).symm)),
      fun a => ?_⟩, fun a => ?_, hS, hband⟩
  · obtain ⟨D, hD⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne hF
    have h := (Links.isMarking_strand hD (hv.visits hF)).framingNumber_blackboard hD
      ((P.componentEquiv o).trans e) (fun d => (congrArg e
        (componentEquiv_componentOf_eq_componentAt o d)).trans (he _)) hF.immersed a
    exact h.symm.trans (congrArg (K.toPeriodOne.blackboard hF.immersed).framingNumber
      (π.apply_symm_apply _).symm)
  · rw [decide_eq_true_iff, ← Finset.mem_map' e.toEmbedding]
    refine (congrArg (· ∈ S.map e.toEmbedding) (π.apply_symm_apply _).symm).to_iff.trans
      ((hπ _).trans ⟨fun h => ⟨⟨_, h⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => ?_⟩)
    exact (congrArg Fin.val hi).trans_lt i.isLt

/-- A diagram that presents a pair in the official sense presents it in the sense of a proof. -/
theorem isLinkPresentedBy_of_isPairDiagram
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ)
    (h : IsPairDiagram P o (writhes P o) (marks P o S) M.carrier
      (Manifold.Orientation.ofOther M.orientation) Λ) :
    M.IsLinkPresentedBy L (P.toLinkDiagram o) S := by
  obtain ⟨k, l, K, T, D, comp, par, e, N, ψ, σ, g, hproj, hm, he, hc, hf, hN⟩ :=
    exists_gluedBand h hL
  obtain ⟨strand, hstrand, hv⟩ := hm.exists_isProjectionVia hproj
  refine hN _ _ (isLinkPresentedBy_gluedBand T g hproj.isGeneric_toPeriodOne hv
    (e := (P.componentEquiv o).symm.trans e) (fun v => ?_) (fun i => ?_) fun a => ?_)
  · obtain ⟨d, rfl⟩ : ∃ d : P.Dart, (d.1, P.isOver d) = v :=
      ⟨P.slotDart o (v.1, if v.2 then 1 else 0), Prod.ext rfl (by
        rw [PD.isOver_slotDart]; cases v.2 <;> rfl)⟩
    refine (congrArg e ((P.componentEquiv o).symm_apply_eq.2
      (componentEquiv_componentOf_eq_componentAt o d).symm)).trans ((he d).trans ?_)
    exact (congrArg Prod.fst (hstrand d)).symm
  · obtain ⟨a, rfl⟩ := e.surjective i
    exact (hf a).trans (hm.framingNumber_blackboard hproj e he _ a).symm
  · obtain ⟨a, rfl⟩ := (P.componentEquiv o).surjective a
    simpa using hc a

/-- **Presentations of a pair.** Let the framed link `Λ` in the closed oriented 3-manifold `M` be a
thickening of the link `L`, given by curves with vectors. A blackboard diagram whose components in
`S` are marked for surgery presents `(M, L)` in the sense of a proof in the library exactly when the
same code, with its writhes as framings and the same marks, presents `(M, Λ)` in the official
sense. -/
theorem isLinkPresentedBy_iff_isPairPresentation
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ) :
    M.IsLinkPresentedBy L (P.toLinkDiagram o) S ↔
      IsPairPresentation P o (writhes P o) (marks P o S) M.carrier
        (Manifold.Orientation.ofOther M.orientation) Λ :=
  ⟨isPairPresentation_of_isLinkPresentedBy hL, fun ⟨_, h, h₀⟩ =>
    isLinkPresentedBy_of_isPairDiagram (hL.trans (Quotient.sound h).symm) h₀⟩

end Published3.Links.MarkedDiagrams
