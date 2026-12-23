import Canon.Other.Proofs.Lemmas.Knot.MoveFramed
import Canon.Other.Proofs.Lemmas.Manifold.Casson.GenericPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.CrossingLinking
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.CrossingSurface
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Reachable
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.TwistLinking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.CrossingChange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnknotSurgeryMove

/-!
# A switch as surgery on a knot with a thick surface

A full twist of a link through the disc of a circle is, for the surgered manifolds, a surgery with
coefficient `±1` on the circle, which lies in the first of them. At a crossing of a component with
itself the circle bounds a surface of genus one off the link.

## Main results

* `Canon.CassonHeegaard.exists_reciprocalSurgery_of_twist`
* `Canon.CassonHeegaard.eq_of_selfSwitch`
* `Canon.CassonHeegaard.eq_sphere_of_thickSurface`
-/

noncomputable section

open Set Function Canon.Link.IsOpenTubeFamily
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

/-- A positive embedding of an open set carries thick surfaces inside it along. -/
theorem IsThickSurface.comp {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {K : Set M}
    {e : (Circle × Circle) × ℝ → M} (h : IsThickSurface o K e) {U : Set M} (hU : IsOpen U)
    (he : ∀ p ∈ thickDomain, e p ∈ U) {ψ : M → N} (hi : InjOn ψ U)
    (hs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ U) (hp : ∀ x ∈ U, PreservesOrientationAt o o' ψ x) :
    IsThickSurface o' (ψ '' K) (ψ ∘ e) where
  injOn := hi.comp h.injOn he
  contMDiffOn := hs.comp h.contMDiffOn he
  orientation v hv := by
    obtain ⟨hd, hf⟩ := h.orientation v hv
    obtain ⟨hA, hA'⟩ := hp _ (he _ hv)
    refine ⟨hd, ?_⟩
    have hev : MDifferentiableAt (𝓡 3) (𝓡 3) (e ∘ thickCoord) v :=
      (isLocalDiffeomorphAt_comp_thickCoord h hv).1.mdifferentiableAt (by simp)
    have hcomp : differential (𝓡 3) (𝓡 3) ((ψ ∘ e) ∘ thickCoord) v =
        (differential (𝓡 3) (𝓡 3) ψ (e (thickCoord v))).comp
          (differential (𝓡 3) (𝓡 3) (e ∘ thickCoord) v) :=
      mfderiv_comp (g := ψ) v
        ((hs.contMDiffAt (hU.mem_nhds (he _ hv))).mdifferentiableAt (by simp)) hev
    rw [hcomp]
    exact (hA' _).1 hf
  image_boundary := by rw [image_comp, h.image_boundary]

/-- A twist of a framed link through the unit disc, where no component links the unit circle, is
a surgery with coefficient `±1` on a knot: the image of the circle in the manifold of the link. A
thick surface of the circle off the link is carried to one of the knot. -/
theorem exists_reciprocalSurgery_of_twist {G Q : SpatialFramedLink} {m : ℤ} (hm : m = 1 ∨ m = -1)
    (e₀ : Fin G.numComponents ≃ Fin Q.numComponents) (hw : ∀ k t, G.curve k t ∉ twistWall)
    (hQ : ∀ k t, Q.curve (e₀ k) t = fullTwist m (G.curve k t))
    (hQn : ∀ k, Q.framingNumber (e₀ k) = G.framingNumber k)
    (hu : ∀ k, IsUnit (G.framingNumber k))
    (hlk : ∀ i j (h : i ≠ j), G.toLink.linkingNumber h = 0)
    (h0 : ∀ k (hd : AreDisjointLoops HopfPair.horizontalCircle (G.curve k)), linkingNumber hd = 0)
    {s : (Circle × Circle) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hs : IsThickSurface (standardOrientation 3) (range HopfPair.horizontalCircle) s)
    (hoff : ∀ p ∈ thickDomain, s p ∉ G.toLink.image)
    {M N : OrientedHomologySphere} (hM : G.IsSurgeryPresentation M.orientation)
    (hN : Q.IsSurgeryPresentation N.orientation) :
    ∃ (M' N' : OrientedHomologySphere) (K : Set M'.carrier) (ε : ℤˣ)
      (e : (Circle × Circle) × ℝ → M'.carrier), IsThickSurface M'.orientation K e ∧
      IsReciprocalSurgery M'.orientation N'.orientation K ε ∧
      AreOrientedHomeomorphic M'.orientation M.orientation ∧
      AreOrientedHomeomorphic N'.orientation N.orientation := by
  have hm' : -m = 1 ∨ -m = -1 := by omega
  have hwQ : ∀ k t, Q.curve k t ∉ twistWall := fun k t => by
    obtain ⟨k, rfl⟩ := e₀.surjective k
    rw [hQ, fullTwist_mem_twistWall_iff]
    exact hw k t
  obtain ⟨J, -, e, hcirc, hframe, hsome⟩ := Q.exists_circle_added hm' hwQ
  have hfr := SpatialFramedLink.framingNumber_eq_of_circleField hm' hcirc hframe
  have hJQ : J.IsCircleTwistVia Q e (-m) :=
    ⟨(congrArg range (funext hcirc)).trans SurgeryExamples.range_horizontalCircle, hfr,
      fun k t => ⟨by rw [(hsome k t).1, fullTwist_mem_twistWall_iff]; exact hwQ k t,
        by rw [(hsome k t).1, fullTwist_fullTwist, neg_add_cancel, fullTwist_zero],
        by rw [(hsome k t).1, (hsome k t).2, fderiv_fullTwist_neg_apply _ (hwQ k t)]⟩⟩
  have hc : ∀ k, J.curve (e (some (e₀ k))) = G.curve k := fun k => funext fun t => by
    rw [(hsome _ t).1, hQ, fullTwist_fullTwist, neg_add_cancel, fullTwist_zero]
  have h0' : ∀ k (h : e none ≠ e (some (e₀ k))), J.toLink.linkingNumber h = 0 := fun k h => by
    have hd : AreDisjointLoops HopfPair.horizontalCircle (G.curve k) := by
      have := J.toLink.areDisjointLoops h
      rwa [funext hcirc, hc] at this
    refine (?_ : _ = linkingNumber hd).trans (h0 k hd)
    simp only [Link.linkingNumber, linkingNumber, funext hcirc, hc]
  have hlkJ : ∀ a b (h : a ≠ b), J.toLink.linkingNumber h = 0 := by
    intro a b h
    obtain ⟨a | a, rfl⟩ := e.surjective a <;> obtain ⟨b | b, rfl⟩ := e.surjective b
    · exact absurd rfl h
    · obtain ⟨k, rfl⟩ := e₀.surjective b
      exact h0' k h
    · obtain ⟨k, rfl⟩ := e₀.surjective a
      refine Eq.trans ?_ (h0' k h.symm)
      exact (linkingNumber_comm (J.toLink.areDisjointLoops h)).symm
    · obtain ⟨k, rfl⟩ := e₀.surjective a
      obtain ⟨l, rfl⟩ := e₀.surjective b
      refine (?_ : _ = G.toLink.linkingNumber (fun he : k = l => h (by rw [he]))).trans (hlk _ _ _)
      simp only [Link.linkingNumber, linkingNumber, hc]
  -- the other framings
  have hJn : ∀ k, J.framingNumber (e (some (e₀ k))) = G.framingNumber k := fun k => by
    have hne : e none ≠ e (some (e₀ k)) := e.injective.ne (by simp)
    have h1 := hJQ.linkingMatrix_eq (e₀ k) (e₀ k)
    simp only [SpatialFramedLink.linkingMatrix, dif_pos, dif_neg hne, h0' k hne, hQn, mul_zero,
      sub_zero] at h1
    exact h1.symm
  obtain ⟨M', K, hp⟩ := J.toLink.exists_isPairPresentation (e none)
    (update J.framingNumber (e none) 0) (update_self _ _ _) (fun a ha => by
      rw [update_of_ne ha]
      obtain ⟨_ | b, rfl⟩ := e.surjective a
      · exact absurd rfl ha
      · obtain ⟨k, rfl⟩ := e₀.surjective b
        rw [hJn]
        exact hu k) hlkJ
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = -m := by
    rcases hm with rfl | rfl
    exacts [⟨-1, rfl⟩, ⟨1, rfl⟩]
  obtain ⟨N', hr, hN'⟩ := hp.exists_isReciprocalSurgery ε
  rw [update_idem, hε, ← hfr, update_eq_self] at hN'
  have hpN : AreOrientedHomeomorphic N'.orientation N.orientation :=
    (hJQ.isUnknotSurgery hm').areOrientedHomeomorphic
      ⟨J, SpatialFramedLink.isIsotopicUnoriented_refl J, hN'⟩ hN
  obtain ⟨T, ψ, σ, hT, -, g, rfl⟩ := hp.gluing
  -- the components other than the circle are those of the link
  set C := J.toLink.otherComponents (e none) with hC
  have hmem : ∀ k, e (some (e₀ k)) ∈ C := fun k =>
    Finset.mem_erase.2 ⟨e.injective.ne (by simp), Finset.mem_univ _⟩
  let v : Fin G.numComponents → Fin (J.toLink.sublink C).numComponents := fun k =>
    (C.orderIsoOfFin rfl).symm ⟨_, hmem k⟩
  have hv : ∀ k, C.orderEmbOfFin rfl (v k) = e (some (e₀ k)) := fun k =>
    congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨_, hmem k⟩)
  have hvb : Bijective v := by
    refine ⟨fun k l h => ?_, fun a => ?_⟩
    · have := congrArg (C.orderEmbOfFin rfl) h
      rw [hv, hv] at this
      simpa using this
    · obtain ⟨_ | b, hb⟩ := e.surjective (C.orderEmbOfFin rfl a)
      · exact absurd hb.symm (Finset.ne_of_mem_erase (C.orderEmbOfFin_mem rfl a))
      · exact ⟨e₀.symm b, (C.orderEmbOfFin rfl).injective (by
          rw [hv, e₀.apply_symm_apply, hb])⟩
  let u := (Equiv.ofBijective v hvb).symm
  have H : ∀ a t, AmbientIsotopy.refl.toFun 1 ((J.toLink.sublink C).curve a t) =
      G.curve (u a) t := fun a t => by
    obtain ⟨k, rfl⟩ := hvb.2 a
    rw [show u (v k) = k from (Equiv.ofBijective v hvb).symm_apply_apply k, ← hc k, ← hv k]
    rfl
  have himg : (J.toLink.sublink C).image = G.toLink.image := by
    have := Link.image_eq_of_isotopy u AmbientIsotopy.refl (fun _ => CircleReparam.id) H
    simpa [AmbientIsotopy.refl] using this
  have hM' : G.IsSurgeryPresentation M'.orientation := by
    refine ⟨G, SpatialFramedLink.isIsotopicUnoriented_refl G, ?_⟩
    have hn : G.framingNumber = (fun a => update J.framingNumber (e none) 0
        (C.orderEmbOfFin rfl a)) ∘ u.symm := funext fun k => by
      show _ = update J.framingNumber (e none) 0 (C.orderEmbOfFin rfl (v k))
      rw [hv, update_of_ne (e.injective.ne (by simp)), hJn]
    rw [hn]
    exact ⟨_, _, _, (hT.sublink C).transport H,
      g.transport H (Diffeomorph.refl (𝓡 3) SphereThree ∞) fun _ => rfl⟩
  refine ⟨M', N', _, ε, (ψ ∘ toSphereThree) ∘ s, ?_, hr, hM'.areOrientedHomeomorphic hM, hpN⟩
  have hcore : coreCircle (sphereTube T (e none)) =
      toSphereThree '' range HopfPair.horizontalCircle := by
    rw [← range_comp, ← funext hcirc]
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨⟨t, w⟩, hp'⟩ := Link.surjective_tubeCover (z, (0 : ℂ))
      obtain rfl : w = 0 := congrArg Prod.snd hp'
      exact ⟨t, congrArg toSphereThree (by
        rw [← hp', Link.onSolidTorus_tubeCover (hT.1.periodic _), hT.1.core])⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(Link.tubeCover (t, 0)).1, congrArg toSphereThree (by
        rw [show ((Link.tubeCover (t, (0 : ℂ))).1, (0 : ℂ)) = Link.tubeCover (t, 0) from
          Prod.ext rfl rfl, Link.onSolidTorus_tubeCover (hT.1.periodic _), hT.1.core])⟩
  rw [hcore, ← image_comp]
  refine hs.comp (U := G.toLink.imageᶜ) G.toLink.isCompact_image.isClosed.isOpen_compl hoff
    (fun x hx y hy h => ?_) (fun x hx => ?_)
    fun x hx => g.preservesOrientationAt (himg.symm ▸ hx)
  · refine toSphereThree_injective (g.exterior_injective ?_ ?_ h)
    · exact fun ⟨z, hz, he⟩ => hx (himg ▸ toSphereThree_injective he ▸ hz)
    · exact fun ⟨z, hz, he⟩ => hy (himg ▸ toSphereThree_injective he ▸ hz)
  · refine (((g.exterior_localDiffeomorph _ fun ⟨z, hz, he⟩ =>
      hx (himg ▸ toSphereThree_injective he ▸ hz)).contMDiffAt).comp x
        (contMDiff_toSphereThree x)).contMDiffWithinAt

open LinkDiagram (switchVisit)

/-- **A switch is surgery on a knot with a thick surface.** A function of homology spheres
unchanged by oriented homeomorphisms and by such surgeries does not see a switch of a crossing of
one component with itself in a presentation by a link without linking and with framings `±1`. -/
theorem eq_of_selfSwitch {α : Type*} {F : OrientedHomologySphere → α}
    (hi : ∀ (M N : OrientedHomologySphere) (φ : M.carrier ≃ₜ N.carrier),
      IsTopologicallyOrientationPreserving M.orientation N.orientation φ → F M = F N)
    (hstep : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (ε : ℤˣ)
      (e : (Circle × Circle) × ℝ → M.carrier), IsThickSurface M.orientation K e →
        IsReciprocalSurgery M.orientation N.orientation K ε → F M = F N)
    {L L₂ : Link} {D : LinkDiagram} {x : Fin D.numCrossings} (V : D.Visits L)
    (V₂ : (D.switchCrossing x).Visits L₂) (hn : L₂.numComponents = L.numComponents)
    (hsh : ∀ j, L₂.shadow (Fin.cast hn.symm j) = L.shadow j)
    (hstr : ∀ y, (Fin.cast hn (V₂.strand y).1, (V₂.strand y).2) = V.strand (switchVisit x y))
    (hx : (V.strand (x, false)).1 = (V.strand (x, true)).1) {g : Fin L.numComponents → ℤ}
    (hu : ∀ j, IsUnit (g j)) (hlk : ∀ i j (h : i ≠ j), L.linkingNumber h = 0)
    {M N : OrientedHomologySphere} (hM : L.IsIntegralSurgery g M.orientation)
    (hN : L₂.IsIntegralSurgery (g ∘ Fin.cast hn) N.orientation) : F M = F N := by
  classical
  set i := (V.strand (x, false)).1 with hi'
  set t₀ := (V.strand (x, false)).2
  set u₀ := (V.strand (x, true)).2
  have hut : V.strand (x, true) = (i, u₀) := Prod.ext hx.symm rfl
  have hIco : ∀ y, (V.strand y).2 ∈ Ico (0 : ℝ) 1 := fun y => ((V.mem_range _).1 ⟨y, rfl⟩).1
  have hne : ¬SameParam (i, t₀) (i, u₀) := fun h => by
    have := V.injective ((L.eq_of_sameParam_of_mem (p := (i, t₀)) (q := (i, u₀)) (hIco _) (hIco _)
      h).trans hut.symm)
    simp at this
  have hmeet : L.shadow i t₀ = L.shadow i u₀ := by
    have := V.meets x
    rw [hut] at this
    exact this.symm
  obtain ⟨f, m, c, ψ, χ, hf, hp, hf₀, hfu, hfo, hth, hoff, hχ, hχo⟩ :=
    L.exists_twisted_switch V.generic i hne hmeet (σ := -1) (.inr rfl)
  -- the switched link carries the heights exchanged at the crossing
  set Fh : Fin L.numComponents → ℝ → ℝ := update (fun k t => L.curve k t 2) i f
  have hkeep : ∀ y z, y.1 ≠ x → L.shadow (V.strand y).1 (V.strand y).2 =
      L.shadow (V.strand z).1 (V.strand z).2 → y ≠ z →
      Fh (V.strand y).1 (V.strand y).2 = L.curve (V.strand y).1 (V.strand y).2 2 := by
    intro y z hy hs hyz
    rcases eq_or_ne (V.strand y).1 i with h | h
    · simp only [Fh, h, update_self]
      have hyi : V.strand y = (i, (V.strand y).2) := Prod.ext h rfl
      refine hfo _ (V.strand z) (fun h' => hyz (V.injective ?_)) (h ▸ hs) (fun h' => hy ?_)
        fun h' => hy ?_
      · exact L.eq_of_sameParam_of_mem (hIco y) (hIco z) (hyi ▸ h')
      · exact congrArg Prod.fst (V.injective (a₂ := (x, false)) (hyi.trans
          (L.eq_of_sameParam_of_mem (p := (i, (V.strand y).2)) (q := (i, t₀)) (hIco _) (hIco _)
            h')))
      · exact congrArg Prod.fst (V.injective (a₂ := (x, true)) ((hyi.trans
          (L.eq_of_sameParam_of_mem (p := (i, (V.strand y).2)) (q := (i, u₀)) (hIco _) (hIco _)
            h')).trans hut.symm))
    · simp only [Fh, update_of_ne h]
  have hsh' : ∀ k t, L₂.shadow k t = L.shadow (Fin.cast hn k) t := fun k t =>
    congrFun (hsh (Fin.cast hn k)) t
  obtain ⟨φ, hφ⟩ := L₂.exists_ambientIsotopy_withHeight (f := fun k => Fh (Fin.cast hn k))
    V₂.generic (fun k => by
      rcases eq_or_ne (Fin.cast hn k) i with h | h
      · simpa [Fh, h] using hf
      · simpa [Fh, update_of_ne h] using contDiff_euclidean.1 (L.smooth _) 2)
    (fun k t => by
      rcases eq_or_ne (Fin.cast hn k) i with h | h
      · simpa [Fh, h] using hp t
      · simp [Fh, update_of_ne h, L.periodic _ t])
    fun p q hp' hq' hs hlt => by
      have hpq : p ≠ q := fun e => hlt.ne (by rw [e])
      have hdp : ∀ {p q : Fin L₂.numComponents × ℝ}, p.2 ∈ Ico (0 : ℝ) 1 → q.2 ∈ Ico (0 : ℝ) 1 →
          L₂.shadow p.1 p.2 = L₂.shadow q.1 q.2 → p ≠ q → p ∈ range V₂.strand :=
        fun {p q} hp hq hs hne => (V₂.mem_range p).2
          ⟨hp, q, hq, fun h => hne (L₂.eq_of_sameParam_of_mem hq hp h).symm, hs.symm⟩
      obtain ⟨⟨d, b⟩, rfl⟩ := hdp hp' hq' hs hpq
      obtain ⟨⟨d', b'⟩, rfl⟩ := hdp hq' hp' hs.symm hpq.symm
      obtain ⟨hd', hb'⟩ : d' = d ∧ b' = !b := by
        have hm' : L₂.shadow (V₂.strand (d, b)).1 (V₂.strand (d, b)).2 =
            L₂.shadow (V₂.strand (d, !b)).1 (V₂.strand (d, !b)).2 := by
          cases b
          exacts [(V₂.meets d).symm, V₂.meets d]
        rcases V₂.generic.double _ _ (V₂.strand (d, !b)) hp' hq'
          ((V₂.mem_range _).1 ⟨_, rfl⟩).1 hs hm' with h | h | h
        · exact absurd h hpq
        · exact absurd (V₂.injective h) (by simp)
        · simpa using V₂.injective h
      subst d' b'
      obtain rfl : b = false := by
        cases b
        · rfl
        · exact absurd (V₂.higher d) hlt.not_gt
      show Fh (Fin.cast hn _) _ < Fh (Fin.cast hn _) _
      rw [show Fin.cast hn (V₂.strand (d, false)).1 = (V.strand (switchVisit x (d, false))).1 from
          congrArg Prod.fst (hstr (d, false)),
        show (V₂.strand (d, false)).2 = (V.strand (switchVisit x (d, false))).2 from
          congrArg Prod.snd (hstr (d, false)), Bool.not_false,
        show Fin.cast hn (V₂.strand (d, true)).1 = (V.strand (switchVisit x (d, true))).1 from
          congrArg Prod.fst (hstr (d, true)),
        show (V₂.strand (d, true)).2 = (V.strand (switchVisit x (d, true))).2 from
          congrArg Prod.snd (hstr (d, true))]
      rcases eq_or_ne d x with hd | hd
      · subst d
        simp only [switchVisit, if_true, Bool.not_false, Bool.not_true]
        rw [hut, show V.strand (x, false) = (i, t₀) from rfl]
        simp only [Fh, update_self, hf₀, hfu]
        have := V.higher x
        rw [hut] at this
        exact this
      · rw [show switchVisit x (d, false) = (d, false) from Prod.ext rfl (if_neg hd),
          show switchVisit x (d, true) = (d, true) from Prod.ext rfl (if_neg hd)]
        exact (hkeep (d, false) (d, true) hd (V.meets d).symm
            fun e => Bool.false_ne_true (congrArg Prod.snd e)).trans_lt ((V.higher d).trans_eq
          (hkeep (d, true) (d, false) hd (V.meets d)
            fun e => Bool.false_ne_true (congrArg Prod.snd e).symm).symm)
  -- framings
  obtain ⟨v, hv, hvg⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L g
  obtain ⟨v₂, hv₂, hvg₂⟩ :=
    SpatialFramedLink.exists_framingNumber_eq_apply L₂ (g ∘ Fin.cast hn)
  let G₀ : SpatialFramedLink := ⟨L, v, hv⟩
  let Q₀ : SpatialFramedLink := ⟨L₂, v₂, hv₂⟩
  have hmove : ∀ (A : SpatialFramedLink) (θ : AmbientIsotopy) k,
      (A.move θ).framingNumber k = A.framingNumber k := fun A θ k =>
    SpatialFramedLink.framingNumber_eq_of_isotopy (F := A) (G := A.move θ) (Equiv.refl _) θ
      (fun _ => .id) (fun _ _ => rfl) (fun j => ((A.move θ).isFraming j).homotopic_refl) k
  set G := G₀.move ψ
  set Q := Q₀.move (φ.trans χ)
  have hpos : IsCrossingPosition m G.toLink i t₀ u₀ c := by
    refine ⟨hth.sign, hth.pos, hth.small, hth.first, fun z hz => ?_, fun k t h1 h2 => ?_⟩
    · have := hth.second z hz
      rwa [show u₀ + c * (((-1 : ℤ) : ℝ) * z) / 16 = u₀ - c * z / 16 by push_cast; ring] at this
    · have hk : k = i := by_contra fun hk => hoff k hk t ⟨h1, h2⟩
      subst hk
      obtain ⟨j, hj⟩ := hth.meets t h1 h2
      refine ⟨rfl, j, hj.imp id fun hj => ?_⟩
      show t = u₀ - c * (L.move ψ).curve i t 2 / 16 + j
      exact hj.trans (by push_cast; ring)
  have hw : ∀ k t, G.curve k t ∉ twistWall := fun k t hw => by
    rcases eq_or_ne k i with rfl | hk
    · exact hth.notMem_twistWall t hw
    · exact hoff k hk t ⟨hw.1.le, hw.2.trans (by norm_num)⟩
  have hQ : ∀ k t, Q.curve (finCongr hn.symm k) t = fullTwist m (G.curve k t) := fun k t => by
    show χ.toFun 1 (φ.toFun 1 (L₂.curve (finCongr hn.symm k) t)) = _
    rw [hφ]
    have h0 := congrArg Prod.fst (hsh' (finCongr hn.symm k) t)
    have h1 := congrArg Prod.snd (hsh' (finCongr hn.symm k) t)
    simp only [Link.shadow, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] at h0 h1 ⊢
    rw [h0, h1]
    rcases eq_or_ne k i with rfl | hk
    · simp only [Fh, update_self]
      exact hχ t
    · simp only [Fh, update_of_ne hk]
      refine Eq.trans (congrArg (χ.toFun 1) ?_) (hχo k hk t)
      ext l
      fin_cases l <;> simp
  have hlkG : ∀ a b (h : a ≠ b), G.toLink.linkingNumber h = 0 := fun a b h =>
    (Link.linkingNumber_eq_of_isotopy (L := L) (L' := G.toLink) (Equiv.refl _) ψ
      (fun _ => CircleReparam.id) (fun _ _ => rfl) h).trans (hlk a b h)
  obtain ⟨s, hs, hsoff⟩ := hpos.exists_thickSurface
  obtain ⟨M', N', K, ε, e, he, hr, hM', hN'⟩ := exists_reciprocalSurgery_of_twist hth.sign
    (finCongr hn.symm) hw hQ
    (fun k => (hmove Q₀ _ _).trans ((hvg₂ _).trans ((congrArg g (Fin.ext rfl)).trans
      ((hvg k).symm.trans (hmove G₀ ψ k).symm))))
    (fun k => ((hmove G₀ ψ k).trans (hvg k)).symm ▸ hu k) hlkG hpos.linkingNumber_circle hs hsoff
    (M := M) (N := N)
    (SpatialFramedLink.IsSurgeryPresentation.of_isIsotopicUnoriented
      ⟨G₀, SpatialFramedLink.isIsotopicUnoriented_refl _,
        (show G₀.framingNumber = g from funext hvg) ▸ hM⟩
      (SpatialFramedLink.isIsotopic_move G₀ ψ).symm.isIsotopicUnoriented)
    (SpatialFramedLink.IsSurgeryPresentation.of_isIsotopicUnoriented
      ⟨Q₀, SpatialFramedLink.isIsotopicUnoriented_refl _,
        (show Q₀.framingNumber = g ∘ Fin.cast hn from funext hvg₂) ▸ hN⟩
      (SpatialFramedLink.isIsotopic_move Q₀ (φ.trans χ)).symm.isIsotopicUnoriented)
  obtain ⟨a, ha⟩ := hM'
  obtain ⟨b, hb⟩ := hN'
  exact ((hi _ _ a ha).symm.trans (hstep _ _ _ _ _ he hr)).trans (hi _ _ b hb)

/-- A function of homology spheres unchanged by oriented homeomorphisms and by surgeries on knots
with thick surfaces takes everywhere its value on the sphere. -/
theorem eq_sphere_of_thickSurface {α : Type*} {F : OrientedHomologySphere → α}
    (hi : ∀ (M N : OrientedHomologySphere) (φ : M.carrier ≃ₜ N.carrier),
      IsTopologicallyOrientationPreserving M.orientation N.orientation φ → F M = F N)
    (hstep : ∀ (M N : OrientedHomologySphere) (K : Set M.carrier) (ε : ℤˣ)
      (e : (Circle × Circle) × ℝ → M.carrier), IsThickSurface M.orientation K e →
        IsReciprocalSurgery M.orientation N.orientation K ε → F M = F N)
    (N : OrientedHomologySphere) : F N = F OrientedHomologySphere.sphere :=
  eq_sphere_of_selfSwitch hi (fun _ _ _ _ hn _ _ V V₂ _ hx hstr hsh hlk hu hM hN =>
    eq_of_selfSwitch hi hstep V V₂ hn hsh hstr hx hu hlk hM hN) N

end Canon.CassonHeegaard

end
