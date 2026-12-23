/-
The Floer groups over the integers of stabilised diagrams, in a theory of necks.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.PairModel
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.PlainReadings
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.StabilisedReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairStabilisations

/-!
# Floer groups and stabilisations

The Floer groups over the integers of the vertices of a based manifold are objects of a theory of
surfaces.  With a theory of necks a stabilised diagram is read on the surface with a torus in the
place of a disc, and the isomorphism of the stabilisation is the bend morphism.

## Main definition

* `RefinedNotions.SignedNaturality.StabilisedGroups.groupReading`: the reading in the model.

## Main result

* `RefinedNotions.SignedNaturality.StabilisedGroups.comp_hom`: the isomorphism of a stabilisation, in
  the objects of pairs.
-/

open CategoryTheory Set Metric FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer Bruschlinsky FarFloer.ContactIndependence StatementNotions
open FurtherProofs.FloerNaturality hiding vertexIso pairMap IsPairBend IsBend
open FloerTheory.NaturalityStabilisation BasedSurface
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Two squares and two triangles. -/
private theorem comp_eq_of_squares {C : Type*} [Category C] {A A' B B' U V W : C} {φ : A ⟶ A'}
    {x : A ⟶ B} {x' : A' ⟶ U} {g₀ : B ⟶ U} {σ : B ⟶ B'} {s : U ⟶ V} {g₁ : B' ⟶ V} {t : V ⟶ W}
    {s' : U ⟶ W} {y' : A' ⟶ W} {y : A ⟶ B'} (key : φ ≫ x' = x ≫ g₀) (e₁ : x' ≫ s' = y')
    (e₂ : x ≫ σ = y) (e₃ : g₀ ≫ s = σ ≫ g₁) (e₄ : s ≫ t = s') : φ ≫ y' = y ≫ g₁ ≫ t := by
  rw [← e₁, ← e₄, ← e₂, reassoc_of% key, Category.assoc, reassoc_of% e₃]

variable {X : BasedThreeManifold} [Fact (1 ≤ (3 : ℝ≥0∞))] {T : SurfaceTheory .hat SignedGroup.{0}}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Pairs with the trivial class of signs are carried to each other with their handlebodies. -/
theorem SignedPair.move_eq_of_chern {F F' : BasedSurface} {g : Diffeo F F'} {P : SignedPair F}
    {P' : SignedPair F'} (h : P.sign = signLabel P.chern.lower P.chern.upper 0)
    (h' : P'.sign = signLabel P'.chern.lower P'.chern.upper 0) (hg : P.chern.move g = P'.chern) :
    P.move g = P' := by
  have h₁ := label_signLabel g P.chern.lower P.chern.upper 0
  rw [map_zero, ← h] at h₁
  refine SignedPair.ext hg (h₁.trans ?_)
  rw [h', ← hg]
  rfl

variable {s : X.SpinClass} {n n' : FloerVertex X .hat s} {F F' : BasedSurface} {E : PointedDiagram}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {i : Fin E.k} {L₀ L N : NeckPlace E}
  {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
  {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {C : Cut F'} {e : C.Dual} {β : Diffeo F C.base}
  {hk : E.k = 1} {hd : F.IsReadOn (E.w i) d} {hd' : F'.IsReadOn (oldMap c (E.w i)) d'}
  {hC : C.curve.range = d' '' (newMap c '' range torusLower)}
  {he : e.curve.range = d' '' (newMap c '' range torusUpper)}
  {hβ : ∀ x ∉ (c.coord 0).source, β (d x) = C.cap.toFun (d' (oldMap c x))} {P : SignedPair F}
  {P' : SignedPair F'} {hP : SignedPair.bend C e (P.move β) = P'} {B : SurfaceNecks T}
  (G : StabilisedGroups B s) (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
  (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {o : n.diagram.Orientations}
  {o' : n'.diagram.Orientations} (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o')
  {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : n'.diagram.StructurePath} {k : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
  (hp : K.IsPlacedBy ε n'.diagram J' k) (hg : n'.diagram.genus = n.diagram.genus + 1)
  (hs : n.diagram.IsAdmissibleFor Flavour.minus s) (hK : K.IsGeneralPosition s)
  (hlong : IsLongNeck K ε s J') (hi : IsStabilisedOrientation K ε k o o')
  {m : n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s)}
  (hm : IsInducedBySignedRelation (K.AppendsCrossing ε k) 1 o o' .hat n.path J'
    (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) m)
  {b : n'.diagram.integralHomology o' J' .hat (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
    n'.diagram.integralHomology o' n'.path .hat (n'.diagram.spinGenerators s)}
  (hb : IsSignedStripCount o' J' n'.path b) {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
  (he₀ : e₀.toLinearMap = b ∘ₗ m) {t : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {t' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (h : IsUnsignedPair s n.diagram t P)
  (h' : IsUnsignedPair s n'.diagram t' P')
  (hlower : C.curve.range = t' '' (k '' (K.newPart ε '' range K.lowerCircle)))
  (hupper : e.curve.range = t' '' (k '' (K.newPart ε '' range K.upperCircle)))
  (hold : ∀ x ∉ K.chart.symm '' closedBall 0 1,
    β (t x) = C.cap.toFun (t' (k (K.oldPart ε x))))
  {v : PairVertex d i .hat P.chern} {v' : PairVertex (E := N.model hc) d' i .hat P'.chern}

namespace StabilisedGroups

include hL₀ hL hp hg hs hK hlong hi hm hb he₀ hlower hupper hold in
/-- The isomorphism of a stabilisation is a bend, for classes zero. -/
theorem comp_hom_zero {i₀ : IsClassOver c 0 0} {g₀}
    (hb₀ : B.IsBendOver L hk hd hd' hC he hβ hP i₀ v v' g₀) (hκ : P.IsSignClass d 0)
    (hκ' : P'.IsSignClass (D := N.model hc) d' 0) :
    officialHom e₀ ≫ G.hom (E := N.model hc) hk hd' ho' h' hκ' v' =
      G.hom hk hd ho h hκ v ≫ g₀ := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  swap
  · exact (isZero_officialGroup hne o).eq_of_src _ _
  have hd₀ : 0 < n.diagram.genus + 1 - 1 := genus_pos_of_diffeomorph (e := d) hk t
  have hd₁ : 0 < n'.diagram.genus + 1 - 1 := by omega
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  obtain ⟨N₂, g, hg₀, hs₂, hc₂, hq₂, hL', hdisc⟩ := exists_isMatched_chart (Z := K) hd hL₀ hd₀
    h.isReadOn
  -- the first reading, moved by the isotopy
  have hgP : P.move g = P := signedPairs.move_of_isTrivial _ hg₀ P
  have hgP' : BodyPair.move g P.chern = P.chern := congrArg SignedPair.chern hgP
  have ht₀ : IsUnsignedPair s n.diagram (t.trans g.toDiffeomorph) P := ⟨hgP' ▸ h.map g, h.sign_eq⟩
  have e₁ := G.hom_comp_signHom hk hd ho h hκ v hgP (d₁ := t.trans g.toDiffeomorph) (fun _ => rfl)
    ht₀ hκ v
  have e₂ := (T.signHom_of_isTrivial hk hd hκ hg₀ hgP v v).trans
    (congrArg Iso.hom ((T.on E i 0).vertexIso_self _ _ v))
  have hψ := hd.isOrientationPreservingOn ht₀.isReadOn
  have hm' : d.trans (t.trans g.toDiffeomorph).symm (E.w i) = n.diagram.basepoint :=
    (t.trans g.toDiffeomorph).toEquiv.symm_apply_eq.2
      (hd.map_point.trans ht₀.isReadOn.map_point.symm)
  have hE : E.d = n.diagram.genus + 1 - 1 := by
    have h1 := E.isOfType.genus_unique ((FloerTheory.AbsoluteGrading.isOfType_surface
      n.diagram).of_homeomorph (t.trans d.symm).toHomeomorph)
    have h2 := E.d_add_one
    omega
  have hQ := isSidedClass_isPairSetting hk hd (P := P.chern)
  have hS := ht₀.isCarriedSystem (hg := hd₀) hne hχ hk hd
  have hu := isGood_ownVertex hψ hk hm' hE hχ hS hQ n.isAdmissible hs hL' hq₂
  have huN := hu.shrunk hL
  have hQ' := isSidedClass_isPairSetting (E := N.model hc) (m := i) (P := P'.chern) hk hd'
  have hR' := hasReferences_isPairSetting (E := N.model hc) (m := i) (P := P'.chern) hk hd'
  obtain ⟨ψ', w, hw, hold', hlower', hupper', key⟩ := G.exists_stabilisation_comp ho ho' hp hg hs hK
    hlong hi hm hb he₀ (hd := hd₀) (hd' := hd₁) hQ' hR' hk hQ hψ hm' hE hχ hS ⟨hs₂, hc₂⟩ hL hL' huN
    (hb₀ _ hu huN)
  -- the second reading
  obtain ⟨ht₁, k', hkt, hkP, hact, hke⟩ := ht₀.exists_diffeo_stabilisation hc hd hd' hC he hβ hL
    (congrArg SignedPair.chern hP) hp h'.toIsDiagramPair hlower hupper hold hne hs₂ hL' hdisc
    hw.marking.orientation (hw.marking.basepoint i) hold' hlower' hupper'
  have hkP' := SignedPair.move_eq_of_chern h'.sign_eq h'.sign_eq hkP
  have ht₁' : IsUnsignedPair s n'.diagram (ψ'.symm.trans d') P' := ⟨ht₁, h'.sign_eq⟩
  have e₃ := G.hom_comp_signHom (E := N.model hc) hk hd' ho' h' hκ' v' hkP' (fun p => (hkt p).symm)
    ht₁' hκ' v'
  have e₄ := hb₀.comp_signHom hL₀ hL hgP hkP' hact hke hκ hκ hκ' hκ' hb₀
  rw [e₂] at e₁ e₄
  have hne' : (n'.diagram.spinGenerators s).Nonempty := by
    obtain ⟨T, hT⟩ := exists_generatorEquiv hp
    obtain ⟨x, hx⟩ := hne
    exact ⟨T x, (FurtherProofs.CrossingClass.mem_spinGenerators_iff_of_appendsCrossing hp s
      ((hT x (T x)).2 rfl)).1 hx⟩
  obtain ⟨χ', hχ'⟩ := exists_isChernFunction_inclusion n'.diagram s
  have hψ' : d'.trans (ψ'.symm.trans d').symm = ψ' :=
    Diffeomorph.ext fun x => congrArg ψ' (d'.symm_apply_apply x)
  have ha := (ht₀.isSystemMap (hg := hd₀) hne hχ hk hd hκ).agreeOn
  have ha' := (ht₁'.isSystemMap (E := N.model hc) (hg := hd₁) hne' hχ' hk hd' hκ').agreeOn
  have e₅ := ht₁'.ownHom_eq (E := N.model hc) T hk hd' hd₁ hne' hχ' hκ' (w := w) (hψ'.symm ▸ hw) v'
    (h₀ := ha')
  have e₆ := ht₀.ownHom_eq T hk hd hd₀ hne hχ hκ
    (isReadVertex_ownVertex hψ hk hm' hE hχ hS hQ n.isAdmissible) v (h₀ := ha)
  have e₇ := G.hom_eq (E := N.model hc) hk hd' ho' ht₁' hκ' v' hd₁ hne' hχ'
  have e₈ := G.hom_eq hk hd ho ht₀ hκ v hd₀ hne hχ
  have e₉ : ∀ {ψ₁} (_ : ψ₁ = ψ') (hw₁ : IsReadVertex n' ψ₁ w) h₁ h₂,
      T.carry (Q := N.model hc) (0 : Fin 1) i (κ := 0) (κ' := 0) (isCarried_ownPath hd₁ hk hw₁) h₁ =
        T.carry (Q := N.model hc) (0 : Fin 1) i (κ := 0) (κ' := 0)
          (isCarried_ownPath hd₁ hk hw) h₂ := by
    rintro _ rfl _ _ _
    rfl
  have h₀ : AgreeOn (P := AnalyticBridge.pointed n'.diagram hd₁) (Q := N.model hc) ψ'.symm
      (circleSpan n'.diagram.lower ⊓ circleSpan n'.diagram.upper) 0 0 := fun l _ => by
    rw [map_zero, map_zero, map_zero]
  have e₅' := e₅.trans (congrArg (· ≫ ((T.on (N.model hc) i 0).vertexIso hQ' hR' w v').hom)
    (e₉ hψ' (hψ'.symm ▸ hw) ha' h₀))
  have key₁ := (congrArg (fun z => officialHom e₀ ≫ (G.iso ho' hd₁).hom ≫ z) e₅').trans (key ha h₀)
  have := T.isIso_signHom (D := N.model hc) (E := N.model hc) hk hk hd' hd' hκ' hκ' hkP' v' v'
  exact comp_eq_comp_of_mono (key₁.trans (congrArg ((G.iso ho hd₀).hom ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g₀) e₆.symm)))) e₇
    (e₈.trans (e₁.symm.trans (Category.comp_id _))) e₃ (e₄.trans (Category.id_comp _))

include hL₀ hL hp hg hs hK hlong hi hm hb he₀ hlower hupper hold in
/-- **The isomorphism of a stabilisation is a bend** of the pairs of handlebodies. -/
theorem comp_hom {g} (hb' : B.IsPairBend L hk hd hd' hC he hβ hP v v' g) :
    officialHom e₀ ≫ G.hom (E := N.model hc) hk hd' ho' h' P'.isSignClass_signClass v' =
      G.hom hk hd ho h P.isSignClass_signClass v ≫ g := by
  obtain ⟨κ, i₁, hκ₁, g₁, hg₁, rfl⟩ := hb'
  have i₀ : IsClassOver c 0 0 := ⟨1, 1, cls_one, cls_one, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ := B.exists_isBendOver hk hd hd' hC he hβ hP hL₀ hL i₀ v v'
  have hκ : P.IsSignClass d 0 := ⟨0, h.sign_eq, map_zero _⟩
  have hκ' : P'.IsSignClass (D := N.model hc) d' 0 := ⟨0, h'.sign_eq, map_zero _⟩
  have key := G.comp_hom_zero hL₀ hL ho ho' hp hg hs hK hlong hi hm hb he₀ h h' hlower hupper hold
    hg₀ hκ hκ'
  have e₁ := G.hom_comp_signHom (E := N.model hc) hk hd' ho' h' hκ' v' P'.move_refl (d₁ := t')
    (fun _ => rfl) h' P'.isSignClass_signClass v'
  have e₂ := G.hom_comp_signHom hk hd ho h hκ v P.move_refl (d₁ := t) (fun _ => rfl) h
    P.isSignClass_signClass v
  have e₃ := hg₀.comp_signHom hL₀ hL P.move_refl P'.move_refl
    (Cut.actsAs_of_notMem (image_id _) isClosed_empty
      (fun x => let ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective x; ⟨q, hq, fun _ => id⟩)
      fun _ _ _ _ h => h) (image_id _) hκ P.isSignClass_signClass hκ' hκ₁ hg₁
  have e₄ := T.signHom_comp (D := N.model hc) (E := N.model hc) (G := N.model hc) hk hk hk hd' hd'
    hd' hκ' hκ₁ P'.isSignClass_signClass (g'' := .refl F') (fun _ => rfl) P'.move_refl P'.move_refl
    P'.move_refl v' v' v'
  exact comp_eq_of_squares key e₁ e₂ e₃ e₄

/-- **The Floer groups are read** in the model of pairs of handlebodies, with stabilisations. -/
def groupReading : GroupReading s B.pairModel where
  toPlainReading := G.plainReading B
  stabilisation_hom {g} _ _ _ _ ho ho' _ _ _ _ hp hg hs hK hlong hi _ hm _ hb _ he₀ _ _ P h h' hl hu
      hold := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 =>
      have hL := (modelStage g).exists_disc.choose_spec.choose_spec
      G.comp_hom hL.1 hL.2 ho ho' hp hg hs hK hlong hi hm hb he₀ h h' hl hu hold
        (B.exists_isStageBend (modelStage g) P).choose_spec

end StabilisedGroups

end RefinedNotions.SignedNaturality

end
