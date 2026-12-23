/-
Composites of the steps of the Floer groups over the integers, up to sign.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.SurfaceGroups
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.SurfaceUniqueness
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.LowerLoops
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Correspond

/-!
# Steps of the Floer groups over the integers

The Floer groups over the integers are read in a theory of bends, where the pairs of handlebodies of
the sides of the manifold with trivial signs have a functor of steps.  In it the isomorphism of each
step between two official vertices is a composite of steps.  All loops of steps are trivial there,
so a composite of official steps that leads back to the same vertex and system of orientations is
the identity or its negative.

## Main definitions

* `RefinedNotions.SignedNaturality.GroupReading.sideHom`: the group of a vertex in the object of its
  side.
* `RefinedNotions.SignedNaturality.GroupReading.IsSideComposite`: composites of steps of the sides.
* `RefinedNotions.SignedNaturality.GroupReading.IsAbsoluteComposite`: those that keep absolute signs.

## Main results

* `RefinedNotions.SignedNaturality.GroupReading.isSideComposite_of_isSignedStepMap`: official steps.
* `RefinedNotions.SignedNaturality.GroupReading.exists_isGroupoid`: composites of steps up to sign.
-/

noncomputable section

open CategoryTheory Set Metric FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface FarFloer.ContactIndependence StatementNotions
open StatementNotions.SignedFloerLimit
open scoped Manifold ContDiff Polynomial

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {M : ModelTheory signedPairs SignedGroup.{0}}
  {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

namespace GroupReading

variable (G : GroupReading s M) (H : HasSurfaceSystem .hat s)
  (hne : ∀ n : FloerVertex X .hat s, (n.diagram.spinGenerators s).Nonempty)
  (r : ∀ V : BasedSide X, VertexReading (vertexOver .hat s V))

variable (M) in
/-- The functor of steps of the pairs of the sides with trivial signs. -/
abbrev sideSteps : SideFunctor X SignedGroup.{0} :=
  (unsignedPairs ((pairReading .hat s).sideReading H hne r) M).steps

include hne in
/-- The diagram of a vertex is read on the based surface of its side. -/
theorem exists_sideChart (n : FloerVertex X .hat s) :
    ∃ d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ (r n.side).surface,
      IsDiagramPair s n.diagram d (r n.side).pair ∧
        n.diagram.inclusion ∘ d.symm = (r n.side).incl :=
  (r n.side).exists_isDiagramPair (δ := .id X)
    (pushesForward_of_isIsotopicToId (BasedDiffeomorphism.isIsotopicToId_id X) s)
    (BasedSide.ext ((image_id _).trans (congrArg BasedSide.carrier (side_vertexOver _).symm))) hne

/-- The group of a vertex in the object of its side. -/
def sideHom (ho : IsAbsoluteFor s o) : officialGroup n o ⟶ (sideSteps M H hne r).obj n.side :=
  G.homAll ho (P := .ofBodyPair (r n.side).pair) ⟨(exists_sideChart hne r n).choose_spec.1, rfl⟩

/-- The group of a vertex is a subobject. -/
theorem mono_sideHom (ho : IsAbsoluteFor s o) : Mono (G.sideHom H hne r ho) :=
  G.mono_homAll ho _

/-- Readings of one diagram on one surface with the same place in the manifold are equal. -/
theorem eq_of_comp_symm_eq {F : BasedSurface} {d d' : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    (h : n.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm) : d' = d :=
  Diffeomorph.ext fun x => by
    have h1 : d'.symm (d' x) = d.symm (d' x) :=
      n.diagram.isDiagram.complexStructure.isEmbedding.injective (congrFun h (d' x))
    rw [d'.symm_apply_apply] at h1
    exact (d.symm_apply_eq.1 h1.symm)

/-- The group of a vertex in the object of its side, in a given reading. -/
theorem sideHom_eq (ho : IsAbsoluteFor s o)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ (r n.side).surface}
    (h : IsDiagramPair s n.diagram d (r n.side).pair)
    (hd : n.diagram.inclusion ∘ d.symm = (r n.side).incl) :
    G.sideHom H hne r ho = G.homAll ho (P := .ofBodyPair (r n.side).pair) ⟨h, rfl⟩ := by
  obtain rfl : (exists_sideChart hne r n).choose = d :=
    eq_of_comp_symm_eq ((exists_sideChart hne r n).choose_spec.2.trans hd.symm)
  rfl

/-- **Diffeomorphisms of the manifold** act by readings of the diagram on the image of its side. -/
theorem sideHom_comp_carry (ho : IsAbsoluteFor s o) {δ : BasedDiffeomorphism X X}
    (hδ : δ.IsIsotopicToId) {V : BasedSide X} (hV : δ.toDiffeomorph '' n.side.carrier = V.carrier)
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ (r V).surface}
    (h : IsUnsignedPair s n.diagram d (.ofBodyPair (r V).pair))
    (hd : δ ∘ n.diagram.inclusion ∘ d.symm = (r V).incl) :
    G.sideHom H hne r ho ≫ ((sideSteps M H hne r).carry δ hδ hV).hom = G.homAll ho h := by
  let P := unsignedPairs ((pairReading .hat s).sideReading H hne r) M
  obtain ⟨g, hg⟩ := ((pairReading .hat s).sideReading H hne r).exists_diffeo δ hV
  obtain ⟨h₀, hd₀⟩ := (exists_sideChart hne r n).choose_spec
  obtain rfl : (exists_sideChart hne r n).choose.trans g.toDiffeomorph = d :=
    eq_of_comp_symm_eq (funext fun y => δ.toDiffeomorph.injective
      ((congrArg δ (congrFun hd₀ (g.symm y))).trans ((hg (g.symm y)).symm.trans
        ((congrArg (r V).incl (g.toDiffeomorph.apply_symm_apply y)).trans (congrFun hd y).symm))))
  refine (congrArg (G.sideHom H hne r ho ≫ Iso.hom ·) (P.carry_eq hδ hV hg)).trans ?_
  exact G.homAll_map ho g ⟨h₀, rfl⟩ (P.move_pair δ hδ hV g hg) h

/-- The isomorphism acts in the readings as the diffeomorphism `δ` of the manifold. -/
def ActsBy (δ : BasedDiffeomorphism X X) (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') :
    Prop :=
  ∀ {F : BasedSurface} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {P : SignedPair F} (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair s n'.diagram d' P),
    n'.diagram.inclusion ∘ d'.symm = δ ∘ n.diagram.inclusion ∘ d.symm →
      officialHom e ≫ G.homAll ho' h' = G.homAll ho h

/-- The isomorphism is a composite of steps between the sides. -/
def IsSideComposite (e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o') : Prop :=
  ∀ (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o'),
    ∃ c : (sideSteps M H hne r).obj n.side ≅ (sideSteps M H hne r).obj n'.side,
      (sideSteps M H hne r).IsCompositeOff (fun _ => True) ∅ c ∧
        officialHom e ≫ G.sideHom H hne r ho' = G.sideHom H hne r ho ≫ c.hom

/-- Isomorphisms that act as diffeomorphisms of the manifold are steps. -/
theorem ActsBy.isSideComposite {δ : BasedDiffeomorphism X X} (hδ : δ.IsIsotopicToId)
    (hn : n.side.image δ = n'.side) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : G.ActsBy δ e) : G.IsSideComposite H hne r e := fun ho ho' => by
  have hV := congrArg BasedSide.carrier hn
  obtain ⟨d, hd, hι⟩ := (r n'.side).exists_isDiagramPair (pushesForward_of_isIsotopicToId hδ s)
    (hn.trans (side_vertexOver _).symm) hne
  refine ⟨_, .carry δ hδ trivial trivial hV fun _ hx => hx.elim, ?_⟩
  rw [G.sideHom_comp_carry H hne r ho hδ hV ⟨hd, rfl⟩ hι]
  exact he ho ho' _ _ ((exists_sideChart hne r n').choose_spec.2.trans hι.symm)

/-- No step. -/
theorem isSideComposite_refl : G.IsSideComposite H hne r (.refl ℤ[X] (integralGroup n o)) :=
  fun _ _ => ⟨Iso.refl _, .refl _ trivial, (Category.id_comp _).trans (Category.comp_id _).symm⟩

variable {G H hne r}

/-- Steps backwards. -/
theorem IsSideComposite.symm {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (h : G.IsSideComposite H hne r e) : G.IsSideComposite H hne r e.symm := fun ho ho' => by
  obtain ⟨c, hc, he⟩ := h ho' ho
  have h1 : officialHom e.symm ≫ officialHom e = 𝟙 _ :=
    SignedGroup.map_eq_iff.2 (.inl fun x => (e.apply_symm_apply x).symm)
  refine ⟨c.symm, hc.symm, (Iso.comp_inv_eq c).2 ?_ |>.symm⟩
  rw [Category.assoc, ← he, ← Category.assoc, h1, Category.id_comp]

/-- Steps one after the other, when the system between them has the absolute signs. -/
theorem IsSideComposite.trans {n'' : FloerVertex X .hat s} {o'' : n''.diagram.Orientations}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    {e' : integralGroup n' o' ≃ₗ[ℤ[X]] integralGroup n'' o''} (h : G.IsSideComposite H hne r e)
    (h' : G.IsSideComposite H hne r e') (ho : IsAbsoluteFor s o → IsAbsoluteFor s o') :
    G.IsSideComposite H hne r (e.trans e') := fun h₁ h₂ => by
  obtain ⟨c, hc, he⟩ := h h₁ (ho h₁)
  obtain ⟨c', hc', he'⟩ := h' (ho h₁) h₂
  refine ⟨c ≪≫ c', hc.trans hc', ?_⟩
  have h1 : officialHom (e.trans e') = officialHom e ≫ officialHom e' := rfl
  rw [h1, Category.assoc, he', ← Category.assoc, he, Category.assoc, Iso.trans_hom]

/-- Diagrams that split the manifold into the same two parts have one side. -/
theorem image_id_side (h : n'.diagram.lowerBody = n.diagram.lowerBody) :
    n.side.image (.id X) = n'.side :=
  BasedSide.ext ((image_id _).trans (congrArg interior h.symm))

variable (G H hne r)

/-- **Changes of the analytic choices** are composites of steps between the sides. -/
theorem isSideComposite_of_isSignedPerturbation
    (hstep : ∀ {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'},
      Nontrivial (integralGroup n o) → IsSignedStepMap n n' o o' e →
        (IsAbsoluteFor s o ↔ IsAbsoluteFor s o'))
    (hN : Nontrivial (integralGroup n o)) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedPerturbation o o' e) : G.IsSideComposite H hne r e := by
  have hi := BasedDiffeomorphism.isIsotopicToId_id X
  induction he with
  | @count n J hJ o U hU e he =>
    have hside := image_id_side (n := n) (n' := { n with path := J, mem_generic := hJ }) rfl
    refine ActsBy.isSideComposite G H hne r hi hside ?_
    intro F ho ho' d d' P h h' hd
    obtain rfl : d' = d := eq_of_comp_symm_eq hd
    exact G.count_hom ho (he.mono (subset_univ U)) (h.map _)
  | unchanged small ho₁ e he =>
    have hk := small.isImageDiagram (right_mem_Icc.2 zero_le_one)
    obtain ⟨Φ, hΦ, hΦ'⟩ := ho₁.exists_isTransportedImage
    refine ActsBy.isSideComposite G H hne r hi (image_id_side (hk.2.1.symm.trans (image_id _))) ?_
    intro F ho ho' d d' P h h' hd
    exact G.unchanged_hom ho ho' small.areJoinedBySmallChanges hk hΦ hΦ' he (h.map _) (h'.map _)
      (congrArg (· ∘ (M.chart F).symm) hd)
  | trans e e' h h' ih ih' =>
    exact (ih hN).trans (ih' e.symm.toEquiv.nontrivial) (hstep hN (.perturbation e h)).1

/-- **Stabilisations** are bends between the sides, up to a diffeomorphism. -/
theorem isSideComposite_of_stabilisation {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J' : n'.diagram.StructurePath} (hs : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hK : K.IsGeneralPosition s) (hlong : IsLongNeck K ε s J')
    {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s)}
    (hm : IsSignedStabilisationMap K ε J' o o' m)
    {c : n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
    (hc : IsSignedStripCount o' J' n'.path c) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : e.toLinearMap = c ∘ₗ m) : G.IsSideComposite H hne r e := fun ho ho' => by
  obtain ⟨hg, hε, k, hp, hi, hm⟩ := hm
  obtain ⟨ψ, b, V, δ, hψ, hw, hV, hb, hbψ, hδ, hr⟩ := exists_isBendIn_placementBall hp
  have hU := side_vertexOver (f := .hat) (s := s) n.side
  have hV' := side_vertexOver (f := .hat) (s := s) V
  obtain ⟨L, u, β, d, d', hP, hd, hd', hl, hu, ho₁, hι, hι', hL, hu', hβ⟩ :=
    exists_placedHandle hne (r n.side) (r V) (by rwa [hU, hV']) hp hb hbψ
      (pushesForward_of_isIsotopicToId hδ s) hr hU.symm (hV.trans hV'.symm)
  rw [hV'] at hl hu
  let P := unsignedPairs ((pairReading .hat s).sideReading H hne r) M
  have hP' : (SignedPair.ofBodyPair (r n.side).pair |>.move β).bend L u =
      SignedPair.ofBodyPair (r V).pair := by
    rw [SignedPair.move_ofBodyPair, SignedPair.bend_ofBodyPair, hP]
  let φ : (sideSteps M H hne r).obj n.side ≅ (sideSteps M H hne r).obj V :=
    M.toBendTheory.map β rfl ≪≫ M.toBendTheory.bendIso L u _ ≪≫
      eqToIso (congrArg M.toBendTheory.obj hP')
  have hφ : (sideSteps M H hne r).IsBend ψ φ := ⟨L, u, β, hP', ⟨hl, hu, ho₁⟩, rfl⟩
  have hV₀ := congrArg BasedSide.carrier hV
  refine ⟨φ ≪≫ ((sideSteps M H hne r).carry δ hδ hV₀).symm,
    (SideFunctor.IsCompositeOff.bend trivial trivial hψ hw (disjoint_empty _) hφ).trans
      (SideFunctor.IsCompositeOff.carry δ hδ trivial trivial hV₀ fun _ hx => hx.elim).symm, ?_⟩
  have hbend : IsUnsignedPair s n'.diagram d'
      ((SignedPair.ofBodyPair (r n.side).pair |>.move β).bend L u) := hP'.symm ▸ ⟨hd', rfl⟩
  have h₁ := G.stabilisation_homAll ho ho' hp hg hs hK hlong hi hm hc he ⟨hd, rfl⟩ hbend hL hu' hβ
  have h₂ : ∀ {Q : SignedPair (r V).surface} (e : Q = .ofBodyPair (r V).pair)
      (h : IsUnsignedPair s n'.diagram d' Q),
      G.homAll ho' h ≫ (eqToIso (congrArg M.toBendTheory.obj e)).hom =
        G.homAll ho' (P := .ofBodyPair (r V).pair) ⟨hd', rfl⟩ := by
    rintro _ rfl h
    exact Category.comp_id _
  have h₃ := G.sideHom_comp_carry H hne r ho' hδ hV₀ ⟨hd', rfl⟩ hι'
  have h₄ : officialHom e ≫ G.homAll ho' (P := .ofBodyPair (r V).pair) ⟨hd', rfl⟩ =
      G.sideHom H hne r ho ≫ φ.hom := by
    rw [← h₂ hP' hbend, ← Category.assoc, h₁, G.sideHom_eq H hne r ho hd hι]
    exact (Category.assoc _ _ _).trans
      (congrArg (G.homAll ho (P := .ofBodyPair (r n.side).pair) ⟨hd, rfl⟩ ≫ ·)
        (Category.assoc _ _ _))
  exact ((Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    ((congrArg (officialHom e ≫ ·) h₃).trans h₄))).trans (Category.assoc _ _ _)

/-- **The isomorphisms of steps** are composites of steps between the sides. -/
theorem isSideComposite_of_isSignedStepMap
    (hstep : ∀ {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'},
      Nontrivial (integralGroup n o) → IsSignedStepMap n n' o o' e →
        (IsAbsoluteFor s o ↔ IsAbsoluteFor s o'))
    (hN : Nontrivial (integralGroup n o)) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsSignedStepMap n n' o o' e) : G.IsSideComposite H hne r e := by
  have hi := BasedDiffeomorphism.isIsotopicToId_id X
  induction he with
  | signs ε hε e he =>
    refine ActsBy.isSideComposite G H hne r hi (image_id_side rfl) ?_
    intro F ho ho' d d' P h h' hd
    obtain rfl : d' = d := eq_of_comp_symm_eq hd
    exact G.signs_hom ho ho' hε he (h.map _)
  | diffeomorphism δ hδ k hk Φ hΦ hi' e he =>
    refine ActsBy.isSideComposite G H hne r hδ (image_side_of_isImage ⟨k, hk⟩) ?_
    intro F ho ho' d d' P h h' hd
    exact G.diffeomorphism_hom ho ho' hδ hk hΦ hi' he (h.map _) (h'.map _)
      (congrArg (· ∘ (M.chart F).symm) hd)
  | perturbation e he => exact G.isSideComposite_of_isSignedPerturbation H hne r hstep hN he
  | upper σ e he =>
    refine ActsBy.isSideComposite G H hne r hi (image_id_side σ.bodies_eq.1) ?_
    intro F ho ho' d d' P h h' hd
    exact G.upper_hom ho ho' he (h.map _) (h'.map _) (congrArg (· ∘ (M.chart F).symm) hd)
  | lower σ e he =>
    refine ActsBy.isSideComposite G H hne r hi (image_id_side σ.bodies_eq.1) ?_
    intro F ho ho' d d' P h h' hd
    exact G.lower_hom ho ho' he (h.map _) (h'.map _) (congrArg (· ∘ (M.chart F).symm) hd)
  | stabilisation K hs hK ε J' _ hlong m hm c hc e he =>
    exact G.isSideComposite_of_stabilisation H hne r hs hK hlong hm hc he
  | symm e h ih => exact (ih e.toEquiv.nontrivial).symm

/-- Between nontrivial groups the isomorphism is a composite of steps between the sides, and both
systems have the absolute signs or none. -/
def IsAbsoluteComposite (i j : (n : FloerVertex X .hat s) × n.diagram.Orientations)
    (F : integralGroup i.1 i.2 ≃ₗ[ℤ[X]] integralGroup j.1 j.2) : Prop :=
  Nontrivial (integralGroup i.1 i.2) →
    (IsAbsoluteFor s i.2 ↔ IsAbsoluteFor s j.2) ∧ G.IsSideComposite H hne r F

/-- These isomorphisms form a groupoid. -/
theorem isGroupoid_isAbsoluteComposite : IsGroupoid (G.IsAbsoluteComposite H hne r) :=
  ⟨fun _ _ => ⟨.rfl, G.isSideComposite_refl H hne r⟩, fun {_ _ F} h _ =>
      have h := h F.toEquiv.nontrivial
      ⟨h.1.symm, h.2.symm⟩, fun {_ _ _ F _} h h' hN =>
      have h := h hN
      have h' := h' F.symm.toEquiv.nontrivial
      ⟨h.1.trans h'.1, h.2.trans h'.2 h.1.1⟩⟩

include G hne in
/-- **Composites of steps up to sign**: some groupoid of isomorphisms between the Floer groups over
the integers contains those of all steps, and from a group for a system with the absolute signs to
itself only the identity and its negative.  Nothing is asked of trivial groups. -/
theorem exists_isGroupoid (hM : M.toBendTheory.TowersAgree)
    (hpos : ∀ n : FloerVertex X .hat s, 0 < n.diagram.genus)
    (hstep : ∀ {n n' : FloerVertex X .hat s} {o : n.diagram.Orientations}
      {o' : n'.diagram.Orientations} {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'},
      Nontrivial (integralGroup n o) → IsSignedStepMap n n' o o' e →
        (IsAbsoluteFor s o ↔ IsAbsoluteFor s o')) :
    ∃ q : ∀ i j : (n : FloerVertex X .hat s) × n.diagram.Orientations,
      (integralGroup i.1 i.2 ≃ₗ[ℤ[X]] integralGroup j.1 j.2) → Prop, IsGroupoid q ∧
        (∀ {i j F}, IsSignedStepMap i.1 j.1 i.2 j.2 F → q i j F) ∧
          ∀ {i F}, (Nontrivial (integralGroup i.1 i.2) → IsAbsoluteFor s i.2) → q i i F →
            F = .refl _ _ ∨ F = .neg _ := by
  let H : HasSurfaceSystem .hat s := ⟨hpos, fun {n _ _ _} => IsSurfaceMap.areHomotopic (hpos n)⟩
  let r (V : BasedSide X) : VertexReading (vertexOver .hat s V) :=
    (nonempty_vertexReading (hpos _) (hne _)).some
  refine ⟨G.IsAbsoluteComposite H hne r, G.isGroupoid_isAbsoluteComposite H hne r,
    fun h hN => ⟨hstep hN h, G.isSideComposite_of_isSignedStepMap H hne r hstep hN h⟩,
    fun {i F} ho h => ?_⟩
  rcases subsingleton_or_nontrivial (integralGroup i.1 i.2) with _ | hN
  · exact .inl (LinearEquiv.ext fun _ => Subsingleton.elim _ _)
  replace ho := ho hN
  obtain ⟨c, hc, e⟩ := (h hN).2 ho ho
  obtain rfl :=
    (unsignedPairs ((pairReading .hat s).sideReading H hne r) M).isSimpleOff hM _ _ _ c hc
  have := G.mono_sideHom H hne r ho
  have e' : officialHom F = officialHom (.refl _ _) :=
    (cancel_mono (G.sideHom H hne r ho)).1 ((e.trans (Category.comp_id _)).trans
      (Category.id_comp _).symm)
  refine (SignedGroup.map_eq_iff.1 e').imp (fun h => LinearEquiv.ext fun x => (h x).symm) fun h =>
    LinearEquiv.ext fun x => ?_
  exact neg_eq_iff_eq_neg.1 (h x).symm

end GroupReading

end RefinedNotions.SignedNaturality
