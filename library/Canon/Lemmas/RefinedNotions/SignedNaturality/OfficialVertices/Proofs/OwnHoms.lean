/-
The object of a vertex over its own surface, in those of its pair of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.SignClasses
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.GroupReading
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairReadings

/-!
# Vertices in the objects of pairs

A theory of surfaces has an object for the path of a vertex over its own surface.  When the surface
is read on a based surface, the object is a part of those of the pair of handlebodies there.

## Main definitions

* `RefinedNotions.SignedNaturality.ownSpinVertex`: the vertex over its own surface.
* `RefinedNotions.SignedNaturality.IsUnsignedPair.ownHom`: its object in those of the pair.

## Main results

* `RefinedNotions.SignedNaturality.IsUnsignedPair.isSystemMap`: the system of the vertex is carried to
  that of the pair.
* `RefinedNotions.SignedNaturality.IsUnsignedPair.ownHom_eq`: the morphism in a reading.
* `RefinedNotions.SignedNaturality.IsUnsignedPair.comp_ownHom`: the morphisms of two vertices.
* `RefinedNotions.SignedNaturality.IsUnsignedPair.ownHom_comp_signHom`: diffeomorphisms.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap
open BasedSurface
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {F : BasedSurface}
  {E : PointedDiagram} {e : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k}

section System

variable {B : AnalyticDiagram X.orientation} {hg : 0 < B.genus + 1 - 1}
  {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ} {d : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}
  {κ : H1 E.Surface}

/-- **The system of a structure** with the class zero is carried to that of the pair of
handlebodies. -/
theorem IsUnsignedPair.isSystemMap (h : IsUnsignedPair s B d P)
    (hne : (B.spinGenerators s).Nonempty) (hχ : IsChernFunction B.inclusion X.orientation s χ)
    (hk : E.k = 1) (he : F.IsReadOn (E.w m) e) (hκ : P.IsSignClass e κ) :
    IsSystemMap (P := AnalyticBridge.pointed B hg) (d.trans e.symm) (0 : Fin 1) 0 (spinTuples s B)
      (fun {_} => IsGuardedSetting χ (0 : Fin 1) B.lower B.upper) B.lower B.upper m κ
      (pairTuples e m P.chern) (IsPairSetting e m P.chern) (bodyCircles e m P.chern.lower)
      (bodyCircles e m P.chern.upper) where
  toIsCarriedSystem := h.isCarriedSystem hne hχ hk he
  one := rfl
  one' := hk
  orientation := h.isReadOn.isOrientationPreservingOn he
  basepoint := e.toEquiv.symm_apply_eq.2 (h.isReadOn.map_point.trans he.map_point.symm)
  d_eq := by
    have h1 := E.isOfType.genus_unique
      ((AnalyticBridge.pointed B hg).isOfType.of_homeomorph (d.trans e.symm).toHomeomorph)
    have h2 := E.d_add_one
    have h3 := (AnalyticBridge.pointed B hg).d_add_one
    have h4 : (AnalyticBridge.pointed B hg).k = 1 := rfl
    omega
  agreeOn := by
    intro L hL
    obtain ⟨κ₀, h₀, rfl⟩ := hκ
    have h₁ : (L.comp (pullback (d.toHomeomorph : C(B.Surface, F))), (0 : ℤ)) ∈ P.sign := by
      rw [h.sign_eq]
      exact ⟨⟨comp_pullback_mem_windings_of_isReadBy (D := AnalyticBridge.pointed B hg)
        h.lower hL.1, comp_pullback_mem_windings_of_isReadBy (D := AnalyticBridge.pointed B hg)
        h.upper hL.2⟩, by rw [map_zero]⟩
    rw [h₀] at h₁
    have e₁ : pullback ((d.trans e.symm).toHomeomorph : C(B.Surface, E.Surface))
        (pullback (e.toHomeomorph : C(E.Surface, F)) κ₀) =
          pullback (d.toHomeomorph : C(B.Surface, F)) κ₀ := by
      rw [← pullback_comp]
      exact congrArg (pullback · _) (ContinuousMap.ext fun x => e.apply_symm_apply _)
    rw [map_zero]
    exact e₁ ▸ h₁.2.symm

end System

section Own

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {n : FloerVertex X .hat s}

/-- The vertex `n` over its own surface. -/
abbrev ownSpinVertex (hd : 0 < n.diagram.genus + 1 - 1)
    {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ) : SpinVertex .hat s hd χ where
  lower := n.diagram.lower
  upper := n.diagram.upper
  isLower := isDiagramFamily_lower (AnalyticBridge.pointed n.diagram hd)
  isUpper := isDiagramFamily_upper (AnalyticBridge.pointed n.diagram hd)
  crosses := (AnalyticBridge.pointed n.diagram hd).crosses
  related_lower := .refl
  related_upper := .refl
  isSetting := isGuardedSetting_of_isAdmissibleFor hχ
    ⟨⟨isDiagramFamily_lower (AnalyticBridge.pointed n.diagram hd),
      isDiagramFamily_upper (AnalyticBridge.pointed n.diagram hd),
      (AnalyticBridge.pointed n.diagram hd).crosses⟩, .refl, .refl⟩ n.isAdmissible rfl rfl rfl
      rfl rfl
  surface := ownSurface n hd
  path := ownPath n hd

variable {C : Type u} [Category.{v} C] (T : SurfaceTheory .hat C) (hk : E.k = 1)
  (he : F.IsReadOn (E.w m) e) (hd : 0 < n.diagram.genus + 1 - 1)
  {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {P : SignedPair F}
  (h : IsUnsignedPair s n.diagram d P) (hne : (n.diagram.spinGenerators s).Nonempty)
  {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ) {κ : H1 E.Surface}
  (hκ : P.IsSignClass e κ)

namespace IsUnsignedPair

/-- **The object of a vertex** over its own surface, in that of its pair of handlebodies. -/
def ownHom (v : PairVertex e m .hat P.chern) :
    (T.on (AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) 0).obj (ownPath n hd) ⟶
      (T.on E m κ).complex v :=
  T.carryHom (h.isSystemMap (hg := hd) hne hχ hk he hκ) (isSidedClass_spinTuples hd hχ)
    (hasReferences_spinTuples hd hχ) (isSidedClass_isPairSetting hk he)
    (hasReferences_isPairSetting hk he) (ownSpinVertex hd hχ) v

/-- It is a monomorphism. -/
theorem mono_ownHom (v : PairVertex e m .hat P.chern) : Mono (h.ownHom T hk he hd hne hχ hκ v) :=
  T.mono_carryHom (h.isSystemMap (hg := hd) hne hχ hk he hκ) _ _ _ _ (ownSpinVertex hd hχ) v

/-- **The morphism in a reading.** -/
theorem ownHom_eq {w : PairVertex e m .hat P.chern} (hw : IsReadVertex n (e.trans d.symm) w)
    (v : PairVertex e m .hat P.chern) {h₀} : h.ownHom T hk he hd hne hχ hκ v =
      T.carry (0 : Fin 1) m (κ := 0) (κ' := κ) (isCarried_ownPath hd hk hw) h₀ ≫
        ((T.on E m κ).vertexIso (isSidedClass_isPairSetting hk he)
          (hasReferences_isPairSetting hk he) w v).hom := by
  have M := h.isSystemMap (hg := hd) hne hχ hk he hκ
  have e₁ := T.carryHom_eq_carryVertex M (isSidedClass_spinTuples hd hχ)
    (hasReferences_spinTuples hd hχ) (isSidedClass_isPairSetting hk he)
    (hasReferences_isPairSetting hk he) (v := ownSpinVertex hd hχ) (isCarried_ownPath hd hk hw)
  exact (T.carryHom_comp_vertexIso M _ _ _ _ (ownSpinVertex hd hχ) w v).symm.trans
    (congrArg (· ≫ ((T.on E m κ).vertexIso _ _ w v).hom) e₁)

/-- **The morphisms of two vertices.**  When circles on the surface of `n` have a path that is
carried to that of `n'`, the morphism of `n` is the identification with the object of these circles,
followed by the morphism of `n'`. -/
theorem comp_ownHom {n' : FloerVertex X .hat s} {hd' : 0 < n'.diagram.genus + 1 - 1}
    {d' : n'.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (h' : IsUnsignedPair s n'.diagram d' P)
    (hne' : (n'.diagram.spinGenerators s).Nonempty)
    {χ' : C(n'.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
    (hχ' : IsChernFunction n'.diagram.inclusion X.orientation s χ') {u : SpinVertex .hat s hd χ}
    (hu : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') (d.trans d'.symm) u.path (ownPath n' hd')) {h₀}
    (v : PairVertex e m .hat P.chern) :
    ((T.on (AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) 0).vertexIso
      (isSidedClass_spinTuples hd hχ) (hasReferences_spinTuples hd hχ) (ownSpinVertex hd hχ)
      u).hom ≫ T.carry (0 : Fin 1) (0 : Fin 1) (κ := 0) (κ' := 0) hu h₀ ≫
        h'.ownHom T hk he hd' hne' hχ' hκ v = h.ownHom T hk he hd hne hχ hκ v := by
  have M := h.isSystemMap (hg := hd) hne hχ hk he hκ
  obtain ⟨w, hw⟩ := h'.exists_isReadVertex hk he hne'
  have hc := isCarried_ownPath hd' hk hw
  have e₀ : d.trans e.symm = (d.trans d'.symm).trans (e.trans d'.symm).symm :=
    Diffeomorph.ext fun p => congrArg e.symm (d'.apply_symm_apply (d p)).symm
  have M' := M
  rw [e₀] at M'
  have e₁ := (T.carryHom_congr M (isSidedClass_spinTuples hd hχ) (hasReferences_spinTuples hd hχ)
    (isSidedClass_isPairSetting hk he) (hasReferences_isPairSetting hk he) M'
    (fun x => DFunLike.congr_fun e₀ x) (ownSpinVertex hd hχ) v).trans
      (T.carryHom_eq M' _ _ _ _ _ _ (hu.trans hc))
  have ha := (h'.isSystemMap (hg := hd') hne' hχ' hk he hκ).agreeOn
  have e₂ := T.carry_comp (m := (0 : Fin 1)) (m' := (0 : Fin 1)) (m'' := m) hu hc (hu.trans hc) h₀
    ha (M'.agreeOn.of_areEquivalentFamilies u.related_lower u.related_upper)
  refine Eq.trans (congrArg (CategoryStruct.comp _) ?_) e₁.symm
  rw [h'.ownHom_eq T hk he hd' hne' hχ' hκ hw v (h₀ := ha)]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ((T.on E m κ).vertexIso _ _ w v).hom) e₂)

/-- **Diffeomorphisms of based surfaces** change the reading. -/
theorem ownHom_comp_signHom {F' : BasedSurface} {D : PointedDiagram}
    {e' : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {m' : Fin D.k} (hk' : D.k = 1)
    (he' : F'.IsReadOn (D.w m') e') {g : Diffeo F F'} {P' : SignedPair F'} (hP : P.move g = P')
    {d' : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (hd' : ∀ p, d' p = g (d p))
    (h' : IsUnsignedPair s n.diagram d' P') {κ' : H1 D.Surface} (hκ' : P'.IsSignClass e' κ')
    (v : PairVertex e m .hat P.chern) (v' : PairVertex e' m' .hat P'.chern) :
    h.ownHom T hk he hd hne hχ hκ v ≫ T.signHom hk hk' he he' hκ hκ' hP v v' =
      h'.ownHom T hk' he' hd hne hχ hκ' v' :=
  T.carryHom_comp (h.isSystemMap (hg := hd) hne hχ hk he hκ) _
    (h'.isSystemMap (hg := hd) hne hχ hk' he' hκ') _ _ _ _ _ _ (fun x =>
      e'.injective ((e'.apply_symm_apply _).trans ((hd' x).trans
        ((congrArg g (e.apply_symm_apply (d x))).symm.trans (apply_pairMotion g _).symm))))
    (ownSpinVertex hd hχ) v v'

end IsUnsignedPair

end Own

end RefinedNotions.SignedNaturality

end
