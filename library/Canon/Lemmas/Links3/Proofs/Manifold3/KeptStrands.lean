import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsBound
import Canon.Bridge.Proofs.Manifold3.YFiltration.Classes
import Canon.Lemmas.Checks.Proofs.IntegralDehnSurgery
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.Links3.Proofs.Kirby.Surgery
import Canon.Published3.Manifold3.SublinkSurgery

/-!
# Surgery along the kept strands of a closed braid

The proofs on Ohtsuki's filtration present the terms of the alternating sum of a framed link by a
braid `β` whose closure is the link: `Canon.BraidGroup.keepClass β φ t` is the class of homology
spheres given by surgery on the closure of the strands in `t`, with the framings `φ`, and `0` if
there is none.  For the strands of a sublink it is the official term
`Published3.IsSublinkSurgeryClass`.  The link may be any one in the 3-sphere that is isotopic to the
closure of the braid.

## Main results

* `Published3.Links.KeptStrands.isTubeSurgery_iff`: surgery along the tubes of a sublink in the
  3-sphere is surgery on the framed link in space.
* `Published3.Links.KeptStrands.keepClass_eq_single_iff`: so is the class of the kept strands.
* `Published3.Links.KeptStrands.isSublinkSurgeryClass_iff`: the two terms agree.
-/

open Canon Canon.BraidGroup Canon.BraidWord Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.KeptStrands

variable {n : ℕ} {β : Canon.BraidGroup n} {G : SpatialFramedLink} {f : Fin n → Fin G.numComponents}
  {C : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) G.numComponents}

/-- The 3-sphere as a closed oriented manifold. -/
abbrev sphereThree : BordismB.ClosedOrientedManifold 3 where
  carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3

/-- The curves of a framed link in space, as a link in the 3-sphere. -/
abbrev sphereLink (G : SpatialFramedLink) :
    Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) G.numComponents :=
  (Knot.Link.ofPeriodOne G.toLink (Equiv.refl _)).toSphere

/-- Surgery along the tubes of some components of a link in the 3-sphere is surgery on the framed
link of these components in space whose framing numbers are those of the tubes. -/
theorem isTubeSurgery_iff (hC : C.IsotopicB (sphereLink G)) (T : Knot.Tube C)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (s : Finset (Fin G.numComponents))
    {v : Fin (G.toLink.sublink s).numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hv : ∀ i, IsFraming ((G.toLink.sublink s).curve i) (v i)}
    (hn : ∀ a, SpatialFramedLink.framingNumber ⟨G.toLink.sublink s, v, hv⟩ a =
      (T.corePair (s.orderEmbOfFin rfl a)).sphereLinkingNumber 0 1)
    (W : BordismB.ClosedOrientedManifold 3) :
    Clasper.IsTubeSurgery (Manifold.sphereOrientation 3) (fun i : s => T i) W.orientation ↔
      SpatialFramedLink.IsSurgeryPresentation ⟨G.toLink.sublink s, v, hv⟩
        W.orientation.toOther := by
  let H : SpatialFramedLink := ⟨G.toLink.sublink s, v, hv⟩
  let K := (Knot.IntFramedLink.ofPeriodOne H (Equiv.refl (Fin s.card))).toSphere
  let K' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s.card :=
    ⟨C.sublink (s.orderEmbOfFin rfl).toEmbedding, K.framing⟩
  have hi : K'.IsotopicB K :=
    ⟨Equiv.refl _, fun _ => false, hC.sublink (s.orderEmbOfFin rfl).toEmbedding, fun _ => rfl⟩
  let T' : Knot.Tube K'.toLink := T.sublink (s.orderEmbOfFin rfl).toEmbedding
  have hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => hT _
  have hK : (fun i => K'.framing i - (T'.corePair i).sphereLinkingNumber 0 1) = fun _ => 0 :=
    funext fun i => sub_eq_zero.2 (hn i)
  rw [show SpatialFramedLink.IsSurgeryPresentation ⟨G.toLink.sublink s, v, hv⟩
        W.orientation.toOther ↔ _ from
    Surgery.isSurgeryPresentation_agreement H (Equiv.refl (Fin s.card)) W.orientation,
    show Kirby.IsSurgeryManifold K W.carrier W.orientation ↔
      Kirby.IsSurgeryManifold K' W.carrier W.orientation from
      ⟨fun h => Kirby.IsSurgery.of_isotopicB h hi.symm, fun h => Kirby.IsSurgery.of_isotopicB h hi⟩,
    Checks.IntegralDehnSurgery.isSurgeryManifold_iff hT', hK]
  refine ⟨fun h => ?_, fun h => ⟨s.card, (s.orderIsoOfFin rfl).toEquiv, _, T', fun _ => rfl, h⟩⟩
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery sphereThree T' hT'
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨D, hD⟩ := Clasper.IsTubeSurgery.diffeomorphic (κ := fun i : s => T i)
    ⟨s.card, (s.orderIsoOfFin rfl).toEquiv, _, T', fun _ => rfl, hN⟩ h
  exact FloerTheory.PoincareTopology.isOrientedDehnSurgery_of_diffeomorph hN D hD

/-- The strands of the components in `s` present the class `c` exactly when surgery on the framed
link of these components gives a homology sphere of this class. -/
theorem keepClass_eq_single_iff (hc : β.IsLabelledClosure G f) {φ : Fin n → ℤ}
    (s : Finset (Fin G.numComponents))
    {v : Fin (G.toLink.sublink s).numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {hv : ∀ i, IsFraming ((G.toLink.sublink s).curve i) (v i)}
    (hn : ∀ a p, s.orderEmbOfFin rfl a = f p →
      SpatialFramedLink.framingNumber ⟨G.toLink.sublink s, v, hv⟩ a = φ p)
    {c : Canon.HomologySphereClass} :
    keepClass β φ (fun p => decide (f p ∈ s)) = Finsupp.single c 1 ↔
      ∃ M : OrientedHomologySphere, SpatialFramedLink.IsSurgeryPresentation
        ⟨G.toLink.sublink s, v, hv⟩ M.orientation ∧ M.toClass = c := by
  let t : Fin n → Bool := fun p => decide (f p ∈ s)
  have hr : ∀ p, t p = true ↔ f p ∈ range (s.orderEmbOfFin rfl) := fun p => by
    simp [t, Finset.range_orderEmbOfFin]
  constructor
  · intro h
    obtain ⟨w, hw, cV, hcV, hlab⟩ := hc.exists_deletion
      ⟨G.toLink.sublink s, fun a => G.framing (s.orderEmbOfFin rfl a), fun _ => G.isFraming _⟩
      (s.orderEmbOfFin rfl).injective (fun _ => rfl) (fun _ => rfl) (keptSizes t)
      (fun p => by unfold keptSizes; cases t p <;> simp)
      (fun p => (by unfold keptSizes; cases t p <;> simp : keptSizes t p = 1 ↔ t p = true).trans
        (hr p))
    have hword : BraidGroup.ofWord (w.blockCable (keptSizes t)) = keepBraid (keptCount t) β t := by
      rw [← hw, keepBraid_ofWord w t le_rfl]
      exact ofWord_toWord fun _ => add_two_le_of_mem_blockLetters
    rw [hword] at hcV
    by_cases h' : ∃ c', IsClosureClass (keepBraid (keptCount t) β t) (keepValues φ t _) c'
    swap
    · exact absurd (h.symm.trans (closureClass_of_not h')) (by simp)
    obtain ⟨c', h'⟩ := h'
    obtain rfl : c' = c := Finsupp.single_left_injective one_ne_zero
      (h'.closureClass_eq.symm.trans h)
    obtain ⟨L, ν, hν, u, hu, g, M, hg, hφ, hM, rfl⟩ := h'
    obtain ⟨e, ψ, k, hk, he⟩ := hg.isIsotopicMatching hcV
    have hfr : ∀ a, SpatialFramedLink.framingNumber ⟨G.toLink.sublink s, v, hv⟩ (cV a) =
        SpatialFramedLink.framingNumber ⟨L, u, hu⟩ (g a) := fun a => by
      obtain ⟨p, hp, rfl⟩ := exists_keptPlace_eq (s := keptSizes t)
        (fun q => by unfold keptSizes; cases t q <;> simp) rfl a
      exact (hn _ p (hlab p hp)).trans ((keepValues_apply φ (p := p)
        (by cases h : t p <;> simp [keptSizes, h] at hp ⊢) _ rfl).symm.trans (hφ _).symm)
    have hiso : SpatialFramedLink.IsIsotopic ⟨L, u, hu⟩ ⟨G.toLink.sublink s, v, hv⟩ :=
      ⟨e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq (F := ⟨L, u, hu⟩)
        (G := ⟨G.toLink.sublink s, v, hv⟩) e ψ k hk fun i => by
          obtain ⟨a, rfl⟩ := hg.surjective i
          exact (congrArg _ (he a)).trans (hfr a)⟩
    exact ⟨M, hM.of_isIsotopicUnoriented hiso.symm.isIsotopicUnoriented, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    exact hc.keepClass_eq_single ⟨G.toLink.sublink s, v, hv⟩ (ι := s.orderEmbOfFin rfl)
      (s.orderEmbOfFin rfl).injective (fun _ => rfl) hr hn M hM

/-- **Surgery along a sublink.**  Let the framed link `G` in space be the closure of the braid `β`,
the strand at the position `p` lying on the component `f p`.  Let the link `C` in the 3-sphere be
isotopic to it, and let `T` be a tube of `C` that frames the component of each strand `p` by the
number `φ p`, for the components in `s`.  The class `c` is the term of the components in `s` exactly
when it is the class of the strands that lie on these components. -/
theorem isSublinkSurgeryClass_iff (hc : β.IsLabelledClosure G f) (hC : C.IsotopicB (sphereLink G))
    (T : Knot.Tube C) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {φ : Fin n → ℤ}
    (s : Finset (Fin G.numComponents))
    (hφ : ∀ p, f p ∈ s → (T.corePair (f p)).sphereLinkingNumber 0 1 = φ p)
    (c : Manifold3.HomologySphereClass) :
    IsSublinkSurgeryClass (M := sphereThree) T s c ↔
      keepClass β φ (fun p => decide (f p ∈ s)) =
        Finsupp.single (Manifold3.HomologySphereClass.otherEquiv c) 1 := by
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply (G.toLink.sublink s)
    fun a => (T.corePair (s.orderEmbOfFin rfl a)).sphereLinkingNumber 0 1
  rw [keepClass_eq_single_iff hc s (v := v) (hv := hv) fun a p h => (hn a).trans
    ((congrArg (fun i => (T.corePair i).sphereLinkingNumber 0 1) h).trans
      (hφ p (h ▸ s.orderEmbOfFin_mem rfl a)))]
  constructor
  · rintro ⟨W, hW, hS, rfl⟩
    exact ⟨OrientedHomologySphere.ofBundled W hW, (isTubeSurgery_iff hC T hT s hn W).1 hS, rfl⟩
  · rintro ⟨M, hM, hMc⟩
    exact ⟨BordismB.ClosedOrientedManifold.ofOther M.toClosedOrientedManifold,
      OrientedHomologySphere.isIntegralHomologySphere_ofOther M,
      (isTubeSurgery_iff hC T hT s hn _).2 hM,
      Manifold3.HomologySphereClass.otherEquiv.injective hMc.symm⟩

end Published3.Links.KeptStrands
