/-
The Floer groups over the integers of a based manifold, read in the model of pairs of handlebodies.
-/
import Canon.Lemmas.FloerTheory.Naturality.DiagramImage
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.PairModel
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.ReadGroups
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSteps

/-!
# The reading of the Floer groups

When the Floer groups of vertices are the objects of their paths over their own surfaces, they are
parts of the objects of their pairs of handlebodies over the model surfaces.  The isomorphisms of
steps on one surface are then identities, and diffeomorphisms act by their restrictions.

## Main definitions

* `RefinedNotions.SignedNaturality.OwnGroups.plainReading`: the reading in the model.
-/

open CategoryTheory Set FloerAnalysis FurtherTheory.FloerNaturality HeegaardFloer Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap pairModel
open BasedSurface FarFloer.ContactIndependence StatementNotions
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s} {F : BasedSurface}
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- The families of a triangle step are in general position. -/
theorem areFamilies_tripleData {D : AnalyticDiagram X.orientation} (τ : TripleData D)
    (hd : 0 < D.genus + 1 - 1) :
    AreFamilies (AnalyticBridge.pointed D hd) ![D.lower, D.upper, τ.third] :=
  areFamilies_curve (FloerTheory.TriangleEdges.triple τ hd) (i := 0) (j := 1) (by decide)

/-- A map of the surfaces over a map of the manifold is that of the readings. -/
theorem apply_eq_trans_symm {j : n.diagram.Surface → X.carrier}
    {k : n.diagram.Surface → n'.diagram.Surface} (hk : n'.diagram.inclusion ∘ k = j)
    (hd : n'.diagram.inclusion ∘ d'.symm = j ∘ d.symm) (p : n.diagram.Surface) :
    k p = (d.trans d'.symm) p :=
  n'.diagram.isDiagram.complexStructure.isEmbedding.injective ((congrFun hk p).trans
    ((congrArg j (d.symm_apply_apply p)).symm.trans (congrFun hd (d p)).symm))

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {T : SurfaceTheory .hat SignedGroup.{0}} (G : OwnGroups T s)
  {E : PointedDiagram} {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} (hk : E.k = 1)
  (he : F.IsReadOn (E.w m) e) {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  (ho : IsAbsoluteFor s o) (ho' : IsAbsoluteFor s o') {P : SignedPair F}
  (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair s n'.diagram d' P) {κ : H1 E.Surface}
  (hκ : P.IsSignClass e κ) (v : PairVertex e m .hat P.chern)

namespace OwnGroups

/-- **Equivalent systems of orientations.** -/
theorem signs_comp_hom {o₁ : n.diagram.Orientations} (ho₁ : IsAbsoluteFor s o₁)
    {ε : n.diagram.Generator → ℤˣ} (hε : DifferBySigns o o₁ (n.diagram.spinGenerators s) ε)
    {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o₁}
    (he₀ : IsInducedBySignedRelation (fun x y => x = y) ε o o₁ .hat n.path n.path
      (n.diagram.spinGenerators s) (n.diagram.spinGenerators s) e₀.toLinearMap) :
    officialHom e₀ ≫ G.hom hk he ho₁ h hκ v = G.hom hk he ho h hκ v := by
  refine G.comp_hom_of_nonempty hk he ho ho₁ h h hκ v fun hne _ => ?_
  have hd := genus_pos_of_diffeomorph (e := e) hk d
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  rw [← G.hom_eq hk he ho h hκ v hd hne hχ, ← G.hom_eq hk he ho₁ h hκ v hd hne hχ,
    ← Category.assoc, G.signs ho ho₁ hε he₀]

/-- **Changes of the path.** -/
theorem count_comp_hom {J : n.diagram.StructurePath} {hJ : J ∈ GenericPaths n.diagram}
    {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup { n with path := J, mem_generic := hJ } o}
    (he₀ : IsSignedStripCount o n.path J e₀.toLinearMap) :
    officialHom (n' := { n with path := J, mem_generic := hJ }) e₀ ≫
      G.hom (n := { n with path := J, mem_generic := hJ }) hk he ho h hκ v =
        G.hom hk he ho h hκ v := by
  let n₁ : FloerVertex X .hat s := { n with path := J, mem_generic := hJ }
  refine G.comp_hom_of_nonempty (n' := n₁) hk he ho ho h h hκ v fun hne _ => ?_
  have hd := genus_pos_of_diffeomorph (e := e) hk d
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have hQ := isSidedClass_spinTuples hd hχ
  have hR := hasReferences_spinTuples hd hχ
  have e₁ := T.vertexIso_comp_carryHom (h.isSystemMap (hg := hd) hne hχ hk he hκ) hQ hR
    (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) (ownSpinVertex hd hχ)
    (ownSpinVertex (n := n₁) hd hχ) v
  have hS := (hQ.isSided (ownSpinVertex hd hχ).isSetting).isDiscSetting (i := 0) (j := 1)
    (ha := isDiagramFamily_lower _) (hb := isDiagramFamily_upper _)
    (hx := (AnalyticBridge.pointed n.diagram hd).crosses) (by simp) (by simp)
  have e₂ := (T.on (AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) 0).vertexIso_eq_pathIso hQ hR
    (ownSpinVertex hd hχ) (ownPath n₁ hd) (hk := rfl) (hS := hS)
  rw [← G.hom_eq hk he ho h hκ v hd hne hχ, ← G.hom_eq (n := n₁) hk he ho h hκ v hd hne hχ,
    ← Category.assoc]
  refine (congrArg (· ≫ h.ownHom (n := n₁) T hk he hd hne hχ hκ v)
    (G.count ho he₀ (hk := rfl) (hS := hS))).trans
    ((Category.assoc _ _ _).trans (congrArg ((G.iso ho hd).hom ≫ ·) ?_))
  exact (congrArg (· ≫ h.ownHom (n := n₁) T hk he hd hne hχ hκ v) e₂).symm.trans e₁

/-- **Diffeomorphisms of the manifold.** -/
theorem diffeomorphism_comp_hom {δ : BasedDiffeomorphism X X} (hδ : δ.IsIsotopicToId)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk₀ : IsTransport δ.toDiffeomorph n.diagram n.path n'.diagram n'.path k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : ∀ x, Carries k x (Φ x)) (hi : IsImageOrientation Φ n.path n'.path o o')
    {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he₀ : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e₀.toLinearMap)
    (hd : n'.diagram.inclusion ∘ d'.symm = δ ∘ n.diagram.inclusion ∘ d.symm) :
    officialHom e₀ ≫ G.hom hk he ho' h' hκ v = G.hom hk he ho h hκ v := by
  have hg := genus_pos_of_diffeomorph (e := e) hk d
  have hg' := genus_pos_of_diffeomorph (e := e) hk d'
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have hm := apply_eq_trans_symm hk₀.1.2.2.2.1 hd
  have hq := isCarried_ownPath_of_isTransport (hd := hg) (hd' := hg')
    (h.isReadOn.isOrientationPreservingOn h'.isReadOn)
    (FloerTheory.Naturality.pushesForward_self hδ s) hk₀ hm
  refine G.comp_hom_of_isCarried hk he ho ho' h h' hκ v hχ (u := ownSpinVertex hg hχ) hq
    fun h₀ => ?_
  rw [CircleTheory.vertexIso_self]
  exact (G.diffeomorphism ho ho' hk₀ hΦ hi he₀ (fun p => (hm p).symm) hq (hκ := h₀)).trans
    (congrArg ((G.iso ho hg).hom ≫ ·) (Category.id_comp _).symm)

variable (hd : n'.diagram.inclusion ∘ d'.symm = n.diagram.inclusion ∘ d.symm)
include hd

/-- **Changes of the upper circles.** -/
theorem upper_comp_hom {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he₀ : IsSignedUpperMap σ o o' e₀.toLinearMap) :
    officialHom e₀ ≫ G.hom hk he ho' h' hκ v = G.hom hk he ho h hκ v := by
  have hg := genus_pos_of_diffeomorph (e := e) hk d
  have hg' := genus_pos_of_diffeomorph (e := e) hk d'
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have hm := apply_eq_trans_symm σ.inclusion_eq.1 hd
  have hF := areFamilies_tripleData σ.toTripleData hg
  have hl : (range fun i => range (n.diagram.inclusion ∘ n.diagram.lower i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hu : (range fun i => range (n.diagram.inclusion ∘ σ.third i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hG := isGuardedSetting_upper hχ hF rfl rfl rfl σ .refl .refl σ.isEquivalent rfl rfl hu
  have hQ := isSidedClass_spinTuples (s := s) hg hχ
  obtain ⟨q, hq⟩ := exists_isCarried_ownPath (hd := hg) (hd' := hg')
    (h.isReadOn.isOrientationPreservingOn h'.isReadOn) (funext hm ▸ σ.inclusion_eq.1)
    σ.bodies_eq.1 σ.bodies_eq.2
    (ha := hF.isDiagramFamily 0) (hb := hF.isDiagramFamily 2) (hx := hF.crosses 0 2 (by decide))
    hl hu (Z := ownSurface n hg) (κ := σ.surfaceEquiv) σ.holomorphic hm
  have e₁ := ((T.on (AnalyticBridge.pointed n.diagram hg) (0 : Fin 1) 0).isEdgeRelation_vertexIso hQ
    (hasReferences_spinTuples hg hχ)).upper (ownSpinVertex hg hχ) (hc₀ := σ.isEquivalent)
      (hs := hQ.pair hG (i := 0) (j := 2) (by decide) (by simp) (by simp)) q (hQ.isSided hG) hG
  exact G.comp_hom_of_isCarried hk he ho ho' h h' hκ v hχ hq fun _ => e₁ ▸
    G.upper ho ho' he₀ (fun p => (hm p).symm) (hQ.isSided hG) hq

/-- **Changes of the lower circles.** -/
theorem lower_comp_hom {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he₀ : IsSignedLowerMap σ o o' e₀.toLinearMap) :
    officialHom e₀ ≫ G.hom hk he ho' h' hκ v = G.hom hk he ho h hκ v := by
  have hg := genus_pos_of_diffeomorph (e := e) hk d
  have hg' := genus_pos_of_diffeomorph (e := e) hk d'
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have hm := apply_eq_trans_symm σ.inclusion_eq.1 hd
  have hF : AreFamilies (AnalyticBridge.pointed n.diagram hg)
      ![σ.third, n.diagram.lower, n.diagram.upper] := by
    have e₀ : ![σ.third, n.diagram.lower, n.diagram.upper] =
        ![n.diagram.lower, n.diagram.upper, σ.third] ∘ ![2, 0, 1] :=
      funext fun a => by fin_cases a <;> rfl
    exact e₀ ▸ (areFamilies_tripleData σ.toTripleData hg).comp (by decide) (by norm_num)
  have hl : (range fun i => range (n.diagram.inclusion ∘ σ.third i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.lower i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.lower_eq
  have hu : (range fun i => range (n.diagram.inclusion ∘ n.diagram.upper i)) =
      range fun i => range (n'.diagram.inclusion ∘ n'.diagram.upper i) := by
    simpa using FloerTheory.TriangleEdges.image_family_eq σ.inclusion_eq.1 σ.upper_eq
  have hG := isGuardedSetting_lower hχ hF rfl rfl rfl σ σ.isEquivalent .refl .refl hl rfl rfl
  have hQ := isSidedClass_spinTuples (s := s) hg hχ
  obtain ⟨q, hq⟩ := exists_isCarried_ownPath (hd := hg) (hd' := hg')
    (h.isReadOn.isOrientationPreservingOn h'.isReadOn) (funext hm ▸ σ.inclusion_eq.1)
    σ.bodies_eq.1 σ.bodies_eq.2
    (ha := hF.isDiagramFamily 0) (hb := hF.isDiagramFamily 2) (hx := hF.crosses 0 2 (by decide))
    hl hu (Z := ownSurface n hg) (κ := σ.surfaceEquiv) σ.holomorphic hm
  have e₁ := ((T.on (AnalyticBridge.pointed n.diagram hg) (0 : Fin 1) 0).isEdgeRelation_vertexIso hQ
    (hasReferences_spinTuples hg hχ)).lower (ownSpinVertex hg hχ) (hc₀ := σ.isEquivalent)
      (hs := hQ.pair hG (i := 0) (j := 2) (by decide) (by simp) (by simp)) q (hQ.isSided hG) hG
  exact G.comp_hom_of_isCarried hk he ho ho' h h' hκ v hχ hq fun _ => e₁ ▸
    G.lower ho ho' he₀ (fun p => (hm p).symm) (hQ.isSided hG) hq

/-- **Small changes of the complex structure** of the surface and of the path. -/
theorem unchanged_comp_hom (hs : AreJoinedBySmallChanges .hat s n.path n'.path)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk₀ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : IsIdentificationOver k Φ) (hi : IsTransportedImage Φ n.path n'.path o o')
    {e₀ : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he₀ : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e₀.toLinearMap) :
    officialHom e₀ ≫ G.hom hk he ho' h' hκ v = G.hom hk he ho h hκ v := by
  have hg := genus_pos_of_diffeomorph (e := e) hk d
  have hg' := genus_pos_of_diffeomorph (e := e) hk d'
  obtain ⟨χ, hχ⟩ := exists_isChernFunction_inclusion n.diagram s
  have hm := apply_eq_trans_symm hk₀.2.2.2.1 hd
  have ho₁ := h.isReadOn.isOrientationPreservingOn h'.isReadOn
  obtain ⟨q, hq⟩ := exists_isCarried_ownPath (hd := hg) (hd' := hg') ho₁
    (funext hm ▸ hk₀.2.2.2.1) (by simpa using hk₀.2.1.symm) (by simpa using hk₀.2.2.1.symm)
    (ha := isDiagramFamily_lower _) (hb := isDiagramFamily_upper _)
    (hx := (AnalyticBridge.pointed n.diagram hg).crosses) (by simpa using hk₀.2.2.2.2.1)
    (by simpa using hk₀.2.2.2.2.2.1) (Z := ⟨n'.diagram.Surface, d.trans d'.symm, ho₁⟩)
    (κ := .refl _) ⟨mdifferentiable_id, mdifferentiable_id⟩ fun _ => rfl
  let u : SpinVertex .hat s hg χ := { ownSpinVertex hg hχ with surface := _, path := q }
  refine G.comp_hom_of_isCarried hk he ho ho' h h' hκ v hχ (u := u) hq fun h₀ => ?_
  obtain ⟨g, h₁, h₂⟩ := G.unchanged ho ho' hs hk₀ hΦ hi he₀ (fun p => (hm p).symm) hq (hκ := h₀)
  have e₁ : ((T.on (AnalyticBridge.pointed n.diagram hg) (0 : Fin 1) 0).vertexIso
      (isSidedClass_spinTuples hg hχ) (hasReferences_spinTuples hg hχ) (ownSpinVertex hg hχ)
      u).hom = g := by
    refine (CircleTheory.vertexIso_hom_eq_iff _ _ _).2
      (.of_forall fun p H₁ H₂ _ _ Y ha hb hx t => ?_)
    have hy := H₂.choose.crosses 1 2 (by decide)
    obtain ⟨r⟩ : Nonempty (CirclePath (E := AnalyticBridge.pointed n.diagram hg)
      (spinTuples s n.diagram) (isDiagramFamily_lower _) hb hy (ownSurface n hg)) :=
        nonempty_pathDatum _ _
    obtain ⟨r'⟩ : Nonempty (CirclePath (E := AnalyticBridge.pointed n.diagram hg)
      (spinTuples s n.diagram) (isDiagramFamily_lower _) hb hy u.surface) := nonempty_pathDatum _ _
    exact CircleTheory.comp_potential_of_comp _ H₁ H₂ t r r' (h₂ H₁ r r')
  exact e₁ ▸ h₁

omit hd in
/-- **The Floer groups are read in the model** of pairs of handlebodies. -/
def plainReading (N : SurfaceNecks T) : PlainReading s N.pairModel where
  hom {g} _ _ ho _ P h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | g + 1 => G.hom (modelStage g).k_eq_one (modelStage g).isReadOn_chart ho h
      P.isSignClass_signClass ((modelStage g).vertex .hat P.chern)
  mono_hom {g} _ _ ho _ P h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.mono_hom _ _ ho h _ _
  hom_map {g} _ _ ho _ P P' _ h hP h' := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.hom_comp_signHom _ _ ho h P.isSignClass_signClass _ hP (fun _ => rfl) h'
      P'.isSignClass_signClass _
  signs_hom {g} _ _ _ ho ho' _ hε _ he _ P h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.signs_comp_hom _ _ ho h _ _ ho' hε he
  diffeomorphism_hom {g} _ _ _ _ ho ho' _ hδ _ hk _ hΦ hi _ he _ _ P h h' hd := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.diffeomorphism_comp_hom _ _ ho ho' h h' _ _ hδ hk hΦ hi he hd
  count_hom {g} _ _ ho _ _ _ he _ P h := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.count_comp_hom _ _ ho h _ _ he
  unchanged_hom {g} _ _ _ _ ho ho' hs _ hk _ hΦ hi _ he _ _ P h h' hd := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.unchanged_comp_hom _ _ ho ho' h h' _ _ hd hs hk hΦ hi he
  upper_hom {g} _ _ _ _ ho ho' _ _ he _ _ P h h' hd := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.upper_comp_hom _ _ ho ho' h h' _ _ hd he
  lower_hom {g} _ _ _ _ ho ho' _ _ he _ _ P h h' hd := match g with
    | 0 => (isEmpty_bodyPair.false P.chern).elim
    | _ + 1 => G.lower_comp_hom _ _ ho ho' h h' _ _ hd he

end OwnGroups

end RefinedNotions.SignedNaturality

end
