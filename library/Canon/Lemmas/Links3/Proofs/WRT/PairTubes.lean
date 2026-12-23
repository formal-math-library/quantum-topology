import Canon.Bridge.Proofs.BHMV.PairExistence

/-!
# Tubes of the diagrams of a 3-manifold with a framed link

A diagram of a closed oriented 3-manifold with a framed link in it is drawn from a link in space.
Tubes around all components of this link give the surgery and the framed link at once.

## Main results

In the namespace `Published3.Links.MarkedDiagrams`:

* `exists_gluedBand`: the tube of a diagram that presents a pair (`WRT.IsPairDiagram`).
* `exists_tube_of_blackboard`: the tube of a surgery with the blackboard framings.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Function Metric Canon WRT

namespace Published3.Links.MarkedDiagrams

/-- A framed diagram that presents a pair is the diagram of a link in space with a tube around it.
Surgery on the first tori gives a copy `N` of the manifold, and the bands in the other tori go to a
link in `N` all of whose diagrams present the link of the pair. -/
theorem exists_gluedBand {M : Canon.ClosedOrientedManifold 3}
    {P : Diagram.PD} {o : P.Orientation} {f : P.Component → ℤ} {c : P.Component → Bool}
    {Λ : Skein.FramedLink (𝓡 3) M.carrier}
    (h : IsPairDiagram P o f c M.carrier (Manifold.Orientation.ofOther M.orientation) Λ)
    {L : Canon.FramedLink (𝓡 3) M.carrier}
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ) :
    ∃ (k l : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + l)) (S : Knot.Tube K)
      (D : Diagram.PlaneDiagram (k + l)) (comp : P.Dart → Fin (k + l)) (par : P.Dart → ℝ)
      (e : P.Component ≃ Fin (k + l)) (N : Canon.ClosedOrientedManifold 3)
      (ψ : SphereThree → N.carrier) (σ : Fin k → ℝ × ℂ → N.carrier)
      (g : (Knot.Tube.surgeryLink K).IsSurgeryGluing N.orientation S.surgeryTubes ψ σ),
      D.IsProjectionOf K ∧ P.IsMarking o D comp par ∧ (∀ d, e (P.componentOf d) = comp d) ∧
      (∀ a, c a = true ↔ ∃ i : Fin k, e a = Fin.castAdd l i) ∧
      (∀ a, S.toSpatial.framingNumber (e a) = f a) ∧
      ∀ (D₀ : LinkDiagram) (S₀ : Finset D₀.Component),
        N.IsLinkPresentedBy
          (Skein.OtherBridge.bandLink (S.isBandFamily_gluedBand g).isBandGerm) D₀ S₀ →
        M.IsLinkPresentedBy L D₀ S₀ := by
  obtain ⟨k, l, Lk, T, e, g, hfr, hdia, hc, hS, hΛ⟩ := h
  obtain ⟨hbij, K, D, comp, par, hiso, hproj, hm, he, hfe⟩ := hdia
  -- the tube is moved into space
  obtain ⟨Φ₀, s, hs, S, hΦo, hSeq, hSlk⟩ := T.exists_toSphere_of_isotopicB hiso
  obtain ⟨b, hb⟩ := T.exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨b', hb'⟩ := (T.squeeze s hs).exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, hΞo, hΞ⟩ := (T.conjOn b).exists_diffeomorph_of_sphereLinkingNumber_eq
    ((T.squeeze s hs).conjOn b') hb hb' fun i => by
      rw [Knot.Tube.corePair_conjOn, Knot.Tube.corePair_conjOn]
      exact (T.corePair_squeeze_isotopicB s hs i).sphereLinkingNumber_eq 0 1
  let Θ := Ξ.trans Φ₀
  have hΘ : ∀ i, ∃ d, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Θ (T i (t, w)) = S.toSphere i (Knot.Tube.discConjIf d (t, w)) := by
    intro i
    refine ⟨xor (b i) (b' i), fun t w hw => ?_⟩
    show Φ₀ (Ξ (T i (t, w))) = _
    have h1 := hΞ i t (Knot.Tube.discConjIf (b i) (t, w)).2
    rw [hSeq]
    cases hbi : b i <;> cases hbi' : b' i <;>
      simp [Knot.Tube.conjOn_apply, hbi, hbi', Knot.Tube.discConjIf, Knot.Tube.discConj] at h1 ⊢ <;>
      exact h1 hw
  have hΘo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      Θ := fun x => by
    show Manifold.Orientation.PreservesAt _ _ (Φ₀ ∘ Ξ) x
    exact Manifold.Orientation.PreservesAt.comp (hΦo (Ξ x)) (hΞo x)
      (Φ₀.mdifferentiable (by simp) _) (Ξ.mdifferentiable (by simp) x)
  -- the surgery on the first tori and a gluing on the same tori
  let T₁ := T.relabel (Fin.castAddEmb l) fun _ => false
  let S₁ := (S.relabel (Fin.castAddEmb l) fun _ => false).toSphere
  have hS₁ : IsSurgeryOnTori (fun i => S₁ i) M.carrier
      (Manifold.Orientation.ofOther M.orientation) (g ∘ Θ.symm) :=
    IsSurgeryOnTori.of_diffeomorph (T := T₁) (T' := S₁) hS Θ hΘo fun i =>
      hΘ (Fin.castAdd l i)
  obtain ⟨N, ψ, σ, gN⟩ := S.isOpenTubeFamily_surgeryTubes.exists_isSurgeryGluing
  have : ConnectedSpace N.carrier := gN.connectedSpace
  have hN : IsSurgeryOnTori (fun i => S₁ i) N.carrier
      (Manifold.Orientation.ofOther N.orientation) ψ := by
    have h := gN.isSurgeryOnTori (Equiv.refl (Fin k))
    convert h using 1
    funext i q
    show Knot.stereoInv _ = Knot.stereoInv
      (S (Fin.castAdd l i) (2 * Real.pi * ((2 * Real.pi)⁻¹ * q.1), q.2))
    rw [mul_inv_cancel_left₀ (by positivity)]
    rfl
  let C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := ⋃ j : Fin l,
      S.toSphere (Fin.natAdd k j) '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hC : IsCompact C := isCompact_iUnion fun j => S.toSphere.isCompact_image_closedBall _ 1
  have hCT : Disjoint C S₁.closedTube := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨j, ⟨t, w⟩, -, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨i, ⟨t', w'⟩, -, he⟩ := mem_iUnion.1 hx'
    have hv : (i : ℕ) = k + j := congrArg (fun x : Fin (k + l) => (x : ℕ))
      (S.toSphere.injective (i := Fin.castAdd l i) (j := Fin.natAdd k j) he).1
    omega
  obtain ⟨Ψ, hΨo, hΨ⟩ := hS₁.exists_diffeomorph_eqOn hN hC hCT
  -- the link is carried to the glued bands
  have hband : ∀ (j : Fin l) (t r : ℝ), |r| ≤ 1 →
      Ψ (g (T (Fin.natAdd k j) (t, (r : ℂ)))) = ψ (S.toSphere (Fin.natAdd k j) (t, (r : ℂ))) := by
    intro j t r hr
    obtain ⟨d, hd⟩ := hΘ (Fin.natAdd k j)
    have h1 := hd t r (by simpa using hr)
    rw [show Knot.Tube.discConjIf d (t, (r : ℂ)) = (t, (r : ℂ)) by
      cases d <;> simp [Knot.Tube.discConjIf, Knot.Tube.discConj]] at h1
    rw [← hΨ _ (mem_iUnion.2 ⟨j, (t, (r : ℂ)), ⟨mem_univ _, by simpa using hr⟩, rfl⟩), ← h1]
    simp
  have hfam := S.isBandFamily_gluedBand gN
  let LN : Canon.FramedLink (𝓡 3) N.carrier := Skein.OtherBridge.bandLink hfam.isBandGerm
  let KN : Skein.FramedLink (𝓡 3) N.carrier := ⟨_, l, _, hfam, rfl⟩
  have himg : (KN : Set N.carrier) = Ψ '' (Λ : Set M.carrier) := by
    rw [hΛ, image_image]
    show Skein.bandSet (S.gluedBand ψ) = _
    ext x
    simp only [Skein.bandSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨j, t, r, hr, rfl⟩
      refine ⟨_, ⟨j, 2 * Real.pi * t, r, hr, rfl⟩, (hband j _ r hr).trans ?_⟩
      exact congrArg ψ (congrFun Knot.toSphereThree_eq_stereoInv _).symm
    · rintro ⟨_, ⟨j, t, r, hr, rfl⟩, rfl⟩
      refine ⟨j, (2 * Real.pi)⁻¹ * t, r, hr, Eq.trans ?_ (hband j t r hr).symm⟩
      show ψ (toSphereThree (S (Fin.natAdd k j) (2 * Real.pi * ((2 * Real.pi)⁻¹ * t), (r : ℂ)))) = _
      rw [mul_inv_cancel_left₀ (by positivity), Knot.toSphereThree_eq_stereoInv]
      rfl
  have himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) Ψ x) := fun x =>
    ((Ψ.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hiso : (L.map Ψ.contMDiff Ψ.injective himm).IsIsotopic LN := by
    refine Skein.OtherBridge.isIsotopic_of_linkClass_eq N.orientation finrank_euclideanSpace_fin ?_
    rw [Skein.OtherBridge.linkClass_map Ψ.contMDiff Ψ.injective hΨo himm
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hL,
      Skein.OtherBridge.linkClass_eq_germClass
        (Skein.OtherBridge.isGermOf_bandLink hfam.isBandGerm)]
    refine Eq.trans (congrArg _ (Skein.FramedLink.ext
      ((Skein.FramedLink.coe_map Ψ.contMDiff Ψ.injective hΨo Λ).trans himg.symm))) ?_
    exact (Skein.OtherBridge.germClass_eq_of_isBandFamily hfam KN rfl).symm
  refine ⟨k, l, K, S, D, comp, par, Equiv.ofBijective e hbij, N, ψ, σ, gN, hproj, hm, he, hc,
    fun a => (S.framingNumber_toSpatial _).trans ((hSlk _).trans ((hfr _).trans (hfe a).symm)),
    fun D₀ S₀ h₀ => ?_⟩
  refine (h₀.of_isIsotopic hiso).of_diffeomorph (φ := Ψ.symm) ?_ ?_
  · exact (Manifold.Orientation.preserves_ofOther_iff _ _ _).1
      fun x => hΨo.diffeomorph_symm x
  · rw [Canon.FramedLink.support_map, image_image]
    refine (image_congr fun v _ => ?_).trans (image_id _)
    rw [← tangentMap_comp_at v (Ψ.symm.mdifferentiable (by simp) _)
      (Ψ.mdifferentiable (by simp) _)]
    rw [show (Ψ.symm : N.carrier → M.carrier) ∘ Ψ = id
      from funext Ψ.symm_apply_apply, tangentMap_id]

open Skein.OtherBridge in
/-- Surgery on some components of a generic link, with their blackboard framings, carries the others
with theirs to a framed link `L`. Then a tube around all components, the surgery components first,
has the blackboard framings, the same surgery, and bands that go to a framed link of the class of
`L`. -/
theorem exists_tube_of_blackboard {M : Canon.ClosedOrientedManifold 3}
    {L L' : Canon.FramedLink (𝓡 3) M.carrier} (hiso : L.IsIsotopic L') {F : Canon.Link}
    (hF : F.IsGeneric) {C : Finset (Fin F.numComponents)}
    {τ : Fin (F.sublink C).numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    {ψ : SphereThree → M.carrier} {σ : Fin (F.sublink C).numComponents → ℝ × ℂ → M.carrier}
    (hτ : (F.sublink C).HasTubeFramings τ fun j =>
      (F.blackboard hF.immersed).framingNumber (C.orderEmbOfFin rfl j))
    (hg : (F.sublink C).IsSurgeryGluing M.orientation τ ψ σ)
    (ι : Fin L'.numComponents ≃ {i : Fin F.numComponents // i ∉ C})
    (hι : ∀ j t, L'.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
      ⟨F.curve (ι j).1 t, (F.blackboard hF.immersed).framing (ι j).1 t⟩) :
    ∃ (π : Fin (C.card + L'.numComponents) ≃ Fin F.numComponents)
      (T : Knot.Tube (Knot.Link.ofPeriodOne F π).toSphere) (Λ : Skein.FramedLink (𝓡 3) M.carrier),
      (∀ x, π x ∈ C ↔ (x : ℕ) < C.card) ∧
      linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ ∧
      (∀ x, (T.corePair x).sphereLinkingNumber 0 1 =
        (F.blackboard hF.immersed).framingNumber (π x)) ∧
      IsSurgeryOnTori (fun i : Fin C.card => T (Fin.castAdd _ i)) M.carrier
        (Manifold.Orientation.ofOther M.orientation) ψ ∧
      (Λ : Set M.carrier) = ψ '' Skein.bandSet fun (j : Fin L'.numComponents) (q : ℝ × ℝ) =>
        T (Fin.natAdd _ j) (q.1, (q.2 : ℂ)) := by
  classical
  let B : SpatialFramedLink := F.blackboard hF.immersed
  let τs : Fin C.card → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := τ
  obtain ⟨τa, c₀, hc₀, hτa, hvec⟩ := B.exists_hasTubeFramings_along
  obtain ⟨δ, ε, η, hδ, hε, hη, hin, hout⟩ :=
    Canon.Link.exists_hasTubeFramings_extend (F := F) (C := C) (f := B.framingNumber) (τ := τs)
      hτ (τa := τa) hτa
  -- the numbering: surgery components first
  have hmem : ∀ j, (ι j).1 ∉ C := fun j => (ι j).2
  have hπ : Bijective (Fin.addCases (fun i : Fin C.card => C.orderEmbOfFin rfl i)
      (fun j : Fin L'.numComponents => (ι j).1)) := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · induction x using Fin.addCases with
      | left i => induction y using Fin.addCases with
        | left i' => simp only [Fin.addCases_left] at h; rw [(C.orderEmbOfFin rfl).injective h]
        | right j =>
          simp only [Fin.addCases_left, Fin.addCases_right] at h
          exact absurd (h ▸ C.orderEmbOfFin_mem rfl i) (hmem j)
      | right j => induction y using Fin.addCases with
        | left i =>
          simp only [Fin.addCases_left, Fin.addCases_right] at h
          exact absurd (h.symm ▸ C.orderEmbOfFin_mem rfl i) (hmem j)
        | right j' =>
          simp only [Fin.addCases_right] at h
          rw [ι.injective (Subtype.ext h)]
    · by_cases hx : x ∈ C
      · exact ⟨Fin.castAdd _ ((C.orderIsoOfFin rfl).symm ⟨x, hx⟩), by
          simp only [Fin.addCases_left]
          exact congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨x, hx⟩)⟩
      · exact ⟨Fin.natAdd _ (ι.symm ⟨x, hx⟩), by simp⟩
  let π : Fin (C.card + L'.numComponents) ≃ Fin F.numComponents := Equiv.ofBijective _ hπ
  have hπl : ∀ i, π (Fin.castAdd _ i) = C.orderEmbOfFin rfl i := fun i => by simp [π]
  have hπr : ∀ j, π (Fin.natAdd _ j) = (ι j).1 := fun j => by simp [π]
  let S := Knot.Tube.ofPeriodOne hη.1 π
  have hsurg : S.surgeryTubes = fun i p => τs i (p.1, Canon.squeeze (δ i) p.2) :=
    funext fun i => ((Knot.Tube.toPeriodOne_ofPeriodOne hη.1 π (Fin.castAdd _ i)).trans
      (congrArg η (hπl i))).trans (hin i)
  have hgs := hg.shrink hδ
  have gN : (Knot.Tube.surgeryLink (Knot.Link.ofPeriodOne F π)).IsSurgeryGluing M.orientation
      S.surgeryTubes ψ (fun i p => σ i (p.1, Canon.squeeze (δ i) p.2)) := by
    refine Canon.Link.IsSurgeryGluing.of_curve_eq hgs ?_ hsurg
    funext i t
    show F.curve (π (Fin.castAdd _ i)) ((2 * Real.pi)⁻¹ * (2 * Real.pi * t)) = _
    rw [inv_mul_cancel_left₀ (by positivity), hπl]
  -- the bands are isotopic to the link
  have hfam := S.isBandFamily_gluedBand gN
  let LN : Canon.FramedLink (𝓡 3) M.carrier := bandLink hfam.isBandGerm
  have hnf : ∀ (j : Fin L'.numComponents) t,
      Canon.Link.normalField (L := (Knot.Link.ofPeriodOne F π).toPeriodOne) S.toPeriodOne 1
          (Fin.natAdd C.card j) t =
        (ε ((ι j).1) * c₀) • B.framing ((ι j).1) t := fun j t => by
    show fderiv ℝ (S.toPeriodOne (Fin.natAdd C.card j)) (t, 0) (0, 1) = _
    rw [show S.toPeriodOne (Fin.natAdd C.card j) = fun p => τa ((ι j).1)
        (p.1, Canon.squeeze (ε ((ι j).1)) p.2) from
      ((Knot.Tube.toPeriodOne_ofPeriodOne hη.1 π _).trans (congrArg η (hπr j))).trans
        (hout _ (hmem j))]
    refine (hτa.1.tubeVector_shrink hε _ t).trans ?_
    exact (congrArg (fun v => ε ((ι j).1) • v) (hvec _ t)).trans (smul_smul _ _ _)
  have hcurve : ∀ (j : Fin L'.numComponents) t,
      S.toPeriodOne (Fin.natAdd C.card j) (t, 0) = F.curve ((ι j).1) t := fun j t => by
    rw [Knot.Tube.toPeriodOne_ofPeriodOne, hπr]
    exact hη.1.core _ t
  have hrest : ∀ (j : Fin L'.numComponents) t, S.restLink.band j t =
      (⟨F.curve ((ι j).1) t, (ε ((ι j).1) * c₀) • B.framing ((ι j).1) t⟩ :
        TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := fun j t =>
    Bundle.TotalSpace.ext
      ((S.isOpenTubeFamily_toPeriodOne.core _ t).symm.trans (hcurve j t))
      (heq_of_eq (hnf j t))
  have hprojN : ∀ (j : Fin L'.numComponents) t, LN.curve j t = L'.curve j t := fun j t => by
    show (LN.band j t).proj = (L'.band j t).proj
    rw [S.band_bandLink_gluedBand gN j t, hrest, hι j t]
    rfl
  have hisoN : L.IsIsotopic LN := by
    refine hiso.trans _ _ _ (isIsotopic_of_image_interpolation
      (fun _ _ => BoundarylessManifold.isInteriorPoint) ?_
      fun (i : Fin L'.numComponents) s k t hst u hu => ?_)
    · ext x
      simp only [Canon.FramedLink.mem_image]
      exact ⟨fun ⟨j, t, h⟩ => ⟨j, t, (hprojN j t).trans h⟩,
        fun ⟨j, t, h⟩ => ⟨j, t, (hprojN j t).symm.trans h⟩⟩
    · replace hst := (hprojN i s).symm.trans hst
      obtain ⟨rfl, m, rfl⟩ := L'.isFramedLinkBand.injective i k s t hst
      have hper : L'.band i (s + m) = L'.band i s := by
        simpa using (L'.isFramedLinkBand.periodic i).int_mul m s
      have hfr' : framingVec L' i (s + m) = framingVec L' i s :=
        congrArg (fun p : TangentBundle (𝓡 3) M.carrier => (p.2 : EuclideanSpace ℝ (Fin 3))) hper
      have hbN : LN.band i s = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
          (⟨F.curve ((ι i).1) s, (ε ((ι i).1) * c₀) • B.framing ((ι i).1) s⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
        (S.band_bandLink_gluedBand gN i s).trans (congrArg _ (hrest i s))
      have hfr : framingVec LN i s = (ε ((ι i).1) * c₀) • framingVec L' i s := by
        refine (congrArg (fun p : TangentBundle (𝓡 3) M.carrier =>
          (p.2 : EuclideanSpace ℝ (Fin 3))) hbN).trans (Eq.trans ?_ (congrArg (fun p :
            TangentBundle (𝓡 3) M.carrier => (ε ((ι i).1) * c₀) •
              (p.2 : EuclideanSpace ℝ (Fin 3))) (hι i s)).symm)
        exact map_smul (mfderiv (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (F.curve ((ι i).1) s)) _ _
      have hpos : 0 < (1 - u) + u * (ε ((ι i).1) * c₀) := by
        rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0]; norm_num
        · have := mul_pos h0 (mul_pos (hε ((ι i).1)) hc₀)
          linarith [hu.2]
      have hcur : LN.curve i = L'.curve i := funext (hprojN i)
      rw [hfr', hfr, hcur, smul_smul, ← add_smul]
      have hind : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
          ![(Canon.curveVelocity (𝓡 3) (L'.curve i) s : EuclideanSpace ℝ (Fin 3)),
            framingVec L' i s] := L'.isFramedLinkBand.independent i s
      refine (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))).2
        fun a b hab => ?_
      rw [smul_smul] at hab
      have h2 := (LinearIndependent.pair_iff (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))).1
        hind _ _ hab
      exact ⟨h2.1, (mul_eq_zero.1 h2.2).resolve_right hpos.ne'⟩
  refine ⟨π, S.toSphere, ⟨_, _, _, hfam, rfl⟩, fun x => ?_, ?_, fun x => ?_, ?_, ?_⟩
  · induction x using Fin.addCases with
    | left i => exact iff_of_true (hπl i ▸ C.orderEmbOfFin_mem rfl i) i.isLt
    | right j => exact iff_of_false (hπr j ▸ hmem j) (by simp)
  · rw [linkClass_eq_of_isIsotopic hisoN,
      linkClass_eq_germClass (isGermOf_bandLink hfam.isBandGerm)]
    exact germClass_eq_of_isBandFamily hfam _ rfl
  · rw [Knot.Tube.sphereLinkingNumber_corePair_toSphere]
    exact (Knot.Tube.hasTubeFramings_iff hη.1 π B.framingNumber).1 hη x
  · convert hgs.isSurgeryOnTori (Equiv.refl (Fin C.card)) using 1
    funext i q
    exact congrArg Knot.stereoInv (congrFun ((congrArg η (hπl i)).trans (hin i)) _)
  · show Skein.bandSet (S.gluedBand ψ) = _
    ext x
    simp only [Skein.bandSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨j, t, r, hr, rfl⟩
      refine ⟨_, ⟨j, 2 * Real.pi * t, r, hr, rfl⟩, ?_⟩
      exact congrArg ψ (congrFun Knot.toSphereThree_eq_stereoInv _).symm
    · rintro ⟨_, ⟨j, t, r, hr, rfl⟩, rfl⟩
      refine ⟨j, (2 * Real.pi)⁻¹ * t, r, hr, ?_⟩
      show ψ (toSphereThree (S (Fin.natAdd _ j) (2 * Real.pi * ((2 * Real.pi)⁻¹ * t), (r : ℂ)))) = _
      rw [mul_inv_cancel_left₀ (by positivity), Knot.toSphereThree_eq_stereoInv]
      rfl

end Published3.Links.MarkedDiagrams
