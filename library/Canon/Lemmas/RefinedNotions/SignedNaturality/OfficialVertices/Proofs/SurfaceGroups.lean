/-
The Floer groups over the integers of a based manifold, read on all surfaces.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.GroupReading
import Canon.Lemmas.RefinedNotions.SignedNaturality.Sides.Proofs.UnsignedPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadComplexes

/-!
# Floer groups on all surfaces

When the Floer groups over the integers of a based manifold are read in a theory of bends over the
models, the group of each vertex is also a subobject of the object of its pair of handlebodies on
every other surface on which the diagram is read.  There stabilisations are bends.

## Main definitions

* `RefinedNotions.SignedNaturality.PlainReading.homAll`: the group of a vertex in the object of its
  pair.

## Main results

* `RefinedNotions.SignedNaturality.GroupReading.stabilisation_homAll`: stabilisations.
-/

noncomputable section

open CategoryTheory Set Metric FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface FarFloer.ContactIndependence StatementNotions
open scoped Manifold ContDiff Polynomial

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {F F' : BasedSurface}

/-- Diffeomorphisms carry the pair of a diagram along. -/
theorem IsUnsignedPair.map {D : AnalyticDiagram X.orientation}
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F} (h : IsUnsignedPair s D d P)
    (g : Diffeo F F') : IsUnsignedPair s D (d.trans g.toDiffeomorph) (P.move g) where
  toIsDiagramPair := h.toIsDiagramPair.map g
  sign_eq := (congrArg g.label h.sign_eq).trans
    (congrArg SignedPair.sign (SignedPair.move_ofBodyPair g P.chern))

variable {M : ModelTheory signedPairs SignedGroup.{0}} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o)

namespace PlainReading

variable (G : PlainReading s M)

/-- Diffeomorphisms between models. -/
theorem hom_mapModels {g g' : ℕ} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M.surface g}
    {P : SignedPair (M.surface g)} {P' : SignedPair (M.surface g')}
    (e : Diffeo (M.surface g) (M.surface g')) (h : IsUnsignedPair s n.diagram d P)
    (hP : P.move e = P') (h' : IsUnsignedPair s n.diagram (d.trans e.toDiffeomorph) P') :
    G.hom ho h ≫ (M.mapModels e hP).hom = G.hom ho h' := by
  obtain rfl := M.eq_of_diffeo e
  exact G.hom_map ho e h hP h'

/-- The group of a vertex in the object of its pair, on any surface. -/
def homAll {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}
    (h : IsUnsignedPair s n.diagram d P) : officialGroup n o ⟶ M.toBendTheory.obj P :=
  G.hom ho (h.map (M.chart F))

variable {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}

/-- The group of a vertex is a subobject. -/
theorem mono_homAll (h : IsUnsignedPair s n.diagram d P) : Mono (G.homAll ho h) :=
  G.mono_hom ho _

/-- Readings on a model, in the reading of the theory. -/
theorem homAll_read {g : ℕ} (e : Diffeo F (M.surface g)) (h : IsUnsignedPair s n.diagram d P)
    {Q : SignedPair (M.surface g)} (hQ : P.move e = Q)
    (h' : IsUnsignedPair s n.diagram (d.trans e.toDiffeomorph) Q) :
    G.homAll ho h ≫ (M.read e hQ).hom = G.hom ho h' := by
  have e' : (d.trans (M.chart F).toDiffeomorph).trans
      ((M.chart F).symm.trans e).toDiffeomorph = d.trans e.toDiffeomorph :=
    Diffeomorph.ext fun x => congrArg e ((M.chart F).toDiffeomorph.symm_apply_apply (d x))
  exact (G.hom_mapModels ho _ (h.map (M.chart F)) _ (e' ▸ h')).trans (by simp only [e'])

/-- Diffeomorphisms of the surface. -/
theorem homAll_map (e : Diffeo F F') (h : IsUnsignedPair s n.diagram d P) {P' : SignedPair F'}
    (hP : P.move e = P') (h' : IsUnsignedPair s n.diagram (d.trans e.toDiffeomorph) P') :
    G.homAll ho h ≫ (M.toBendTheory.map e hP).hom = G.homAll ho h' :=
  G.homAll_read ho (e.trans (M.chart F')) h
    ((signedPairs.move_trans e (M.chart F') P).trans (congrArg (SignedPair.move (M.chart F')) hP))
    (h'.map (M.chart F'))

end PlainReading

/-- **Stabilisations** are bends. -/
theorem GroupReading.stabilisation_homAll (G : GroupReading s M) (ho' : IsAbsoluteFor s o')
    {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
    {J' : n'.diagram.StructurePath} {k : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
    (hp : K.IsPlacedBy ε n'.diagram J' k) (hg : n'.diagram.genus = n.diagram.genus + 1)
    (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
    (hlong : IsLongNeck K ε s J') (hi : IsStabilisedOrientation K ε k o o')
    {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s)}
    (hm : IsInducedBySignedRelation (K.AppendsCrossing ε k) 1 o o' .hat n.path J'
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m)
    {c : n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
    (hc : IsSignedStripCount o' J' n'.path c) {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : e.toLinearMap = c ∘ₗ m) {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {P : SignedPair F}
    (hd : IsUnsignedPair s n.diagram d P) {L : Cut F'} {u : L.Dual} {β : Diffeo F L.base}
    (hd' : IsUnsignedPair s n'.diagram d' (SignedPair.bend L u (P.move β)))
    (hL : L.curve.range = d' '' (k '' (K.newPart ε '' range K.lowerCircle)))
    (hu : u.curve.range = d' '' (k '' (K.newPart ε '' range K.upperCircle)))
    (hβ : ∀ x ∉ K.chart.symm '' closedBall 0 1,
      β (d x) = L.cap.toFun (d' (k (K.oldPart ε x)))) :
    officialHom e ≫ G.homAll ho' hd' =
      G.homAll ho hd ≫ (M.toBendTheory.map β rfl).hom ≫ (M.toBendTheory.bendIso L u _).hom := by
  obtain ⟨g, f₁, h₁, hχ⟩ := M.exists_isChart L u
  have h2 : (SignedPair.bend L u (P.move β)).move f₁ =
      SignedPair.bend (M.cut g) (M.dual g) (((P.move β).move h₁).move (M.base g)) :=
    hχ.move_bend rfl
  have h3 := h2 ▸ hd'.map f₁
  have h4 : ∀ {A : Set K.Torus}, (d'.trans f₁.toDiffeomorph) '' (k '' (K.newPart ε '' A)) =
      f₁ '' (d' '' (k '' (K.newPart ε '' A))) := image_comp f₁ d' _
  have h5 := G.stabilisation_hom ho ho' hp hg hs hK hlong hi hm hc he ((hd.map β).map h₁) h3
    (by rw [h4, ← hL, hχ.induces.image_curve]) (by rw [h4, ← hu, hχ.image_dual]) fun x hx => by
      have h6 : d' (k (K.oldPart ε x)) ∉ L.curve.range := by
        rw [hL]
        rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, e⟩
        exact oldPart_ne_newPart hx (.inl hy) (k.injective (d'.injective e)).symm
      exact (congrArg (h₁.trans (M.base g)) (hβ x hx)).trans (hχ.induces.apply_toFun _ h6)
  have h6 := congrArg Iso.hom (hχ.bendIso_read (P := P.move β) rfl)
  have h7 := G.homAll_map ho β hd rfl (hd.map β)
  have h8 := G.homAll_read ho h₁ (hd.map β) rfl ((hd.map β).map h₁)
  have key : ∀ {A B C D E F : SignedGroup.{0}} {a : A ⟶ B} {m : B ⟶ C} {r : C ⟶ D}
      {b : D ⟶ E} {b' : C ⟶ F} {r' : F ⟶ E}, b' ≫ r' = r ≫ b →
      ((a ≫ m) ≫ r) ≫ b = (a ≫ m ≫ b') ≫ r' := fun h => by simp only [Category.assoc, h]
  refine (cancel_mono (M.read f₁ h2).hom).1 ((Category.assoc _ _ _).trans
    ((congrArg (fun i => officialHom e ≫ i) (G.homAll_read ho' f₁ hd' h2 h3)).trans (h5.trans ?_)))
  rw [← h8, ← h7]
  exact key h6

end RefinedNotions.SignedNaturality
