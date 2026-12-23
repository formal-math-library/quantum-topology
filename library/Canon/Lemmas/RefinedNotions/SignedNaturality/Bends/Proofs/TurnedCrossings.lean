/-
Maps that add a crossing, and isotopies of the torus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CarriedCrossings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TurnedBends

/-!
# Crossings of other circles on the torus

A torus takes the place of a disc of a surface.  An isotopy of the torus with the disc at the
puncture at rest carries the coordinate circles to other ones, and their crossing to another
crossing.  With the morphism of the isotopy the map `x ↦ x × {p}` for the crossing `p` of the
coordinate circles becomes the map for the other crossing.

## Main results

* `RefinedNotions.SignedNaturality.isCarried_torusMotion`: the isotopy carries a path for the one
  circles to the same path for the other ones.
* `RefinedNotions.SignedNaturality.IsCrossingHom.comp_torusMotion`: the map for the other crossing.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.NeckTriangles
open Bruschlinsky RefinedNotions.SignedNecks
open FloerTheory.AbsoluteGrading (extendTorusMap_oldMap)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Complexes that are carried one after the other, with the signs of the composite. -/
theorem ClassComplex.IsCarriedBy.exists_hom_comp_hom {C C' C'' : ClassComplex}
    {ι : C.basis → C'.basis} {κ : C'.basis → C''.basis} {ε : C.basis → ℤˣ} {η : C'.basis → ℤˣ}
    (h : C.IsCarriedBy C' ι ε) (h' : C'.IsCarriedBy C'' κ η) {μ : C.basis → ℤˣ}
    (hμ : ∀ x, ε x * η (ι x) = μ x) : ∃ k : C.IsCarriedBy C'' (κ ∘ ι) μ,
      hom _ h.isMap ≫ hom _ h'.isMap = hom _ k.isMap := by
  obtain rfl : (fun x => ε x * η (ι x)) = μ := funext hμ
  exact ⟨h.trans h', h.hom_comp_hom h'⟩

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {m : Fin E.k} {a b : CircleFamily E}
  {σ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus} (hσ : IsTorusMotion σ)

/-- The images of the circles are those with the image of the last one, up to its parameter. -/
theorem isLastChange_torusMotion (ha : N.Misses a) {δ δ' : Circle → AngleTorus}
    (hδ : ∀ t, δ t ∉ (torusCoordinates.coord 0).source) (h : range δ' = σ '' range δ) :
    IsLastChange (d := E.d) (fun k => (N.torusMotion hc hσ).map ∘ N.addCircle hc a δ k)
      (N.addCircle hc a δ') := by
  have e := N.family_addCircle hc hσ ha hδ
  refine ⟨fun k => ?_, ?_⟩
  · exact (addCircle_castSucc _ _ k).trans ((addCircle_castSucc _ _ k).symm.trans
      (congrFun e k.castSucc).symm)
  · exact ((congrArg range (congrFun e (Fin.last E.d))).trans
      (N.range_addCircle hc a ((range_comp _ _).trans h.symm) _)).symm

/-- Maps to the circle that are one on the torus do not change. -/
theorem apply_torusMotion {u : C((N.model hc).Surface, Circle)}
    (hu : ∀ y ∉ (torusCoordinates.coord 0).source, u (newMap c y) = 1) (p : (N.model hc).Surface) :
    u ((N.torusMotion hc hσ).map p) = u p := by
  rcases mem_oldMap_target_or c p with hp | hp
  · exact congrArg u (extendTorusMap_oldMap hσ.eq_self hp)
  · obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap c).source, newMap c y = p :=
      ⟨_, (newMap c).map_target hp, (newMap c).right_inv hp⟩
    refine (congrArg u (extendTorusDiffeomorph_newMap hσ.eq_self hc.target hy)).trans ?_
    by_cases h : y ∈ (torusCoordinates.coord 0).source
    · rw [hσ.eq_self y h]
    · refine (hu _ fun h' => h ?_).trans (hu y h).symm
      rwa [σ.injective (hσ.eq_self (σ y) h')] at h'

variable {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} (hS' : DependsOnCircles S')
  (hX' : (N.torusMotion hc hσ).Carries m S' Q' a₀' b₀' S' Q' a₀' b₀') (hNa : N.Misses a)
  (hNb : N.Misses b) {α β : Circle → AngleTorus} (hα : range α = σ '' range torusLower)
  (hβ : range β = σ '' range torusUpper)
  {h₀ : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
  {h₁ : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
  {h₀₁ : CurveFamily.Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
  {h₀' : IsDiagramFamily (N.model hc) (N.addCircle hc a α)}
  {h₁' : IsDiagramFamily (N.model hc) (N.addCircle hc b β)}
  {h₀₁' : CurveFamily.Crosses (N.addCircle hc a α) (N.addCircle hc b β)}
  (ra : AreEquivalentFamilies ((N.model hc).w m) a₀' (N.addCircle hc a torusLower))
  (rb : AreEquivalentFamilies ((N.model hc).w m) b₀' (N.addCircle hc b torusUpper))

include hS' hX' ra rb in
/-- The generators for the one circles are those for the other ones. -/
theorem mem_iff_torusMotion (D : IsCarriedDiagram (withCircles h₀ h₁ h₀₁) (withCircles h₀' h₁' h₀₁')
    (N.torusMotion hc hσ).map) (x : (withCircles h₀ h₁ h₀₁).Generator) :
    (D.generatorEquiv x).1 ∈ S' (N.addCircle hc a α) (N.addCircle hc b β) ↔
      x.1 ∈ S' (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper) := by
  have e := (Conjugation.carries_iff_eq (N.torusMotion hc hσ).map.toHomeomorph _ _).1
    (D.carries_iff.2 (rfl : D.generatorEquiv x = _))
  have hs : S' ((N.torusMotion hc hσ).family (N.addCircle hc a torusLower))
      ((N.torusMotion hc hσ).family (N.addCircle hc b torusUpper)) =
        S' (N.addCircle hc a α) (N.addCircle hc b β) := by
    have hl : range (range ∘ (N.torusMotion hc hσ).family (N.addCircle hc a torusLower)) =
      range (range ∘ N.addCircle hc a α) := D.lower
    have hu : range (range ∘ (N.torusMotion hc hσ).family (N.addCircle hc b torusUpper)) =
      range (range ∘ N.addCircle hc b β) := D.upper
    exact (hS' ((N.torusMotion hc hσ).isDiagramFamily h₀) ((N.torusMotion hc hσ).isDiagramFamily h₁)
      h₀' h₁' ((N.torusMotion hc hσ).crosses h₀ h₁ h₀₁) hl hu).antisymm
        (hS' h₀' h₁' ((N.torusMotion hc hσ).isDiagramFamily h₀)
          ((N.torusMotion hc hσ).isDiagramFamily h₁) h₀₁' hl.symm hu.symm)
  rw [← e, ← hs]
  exact hX'.mem_iff h₀ h₁ h₀₁ ra rb _ x.2

include hNa hNb hα hβ in
/-- The circles and their images. -/
theorem isCarriedDiagram_torusMotion (hk : E.k = 1) : IsCarriedDiagram (withCircles h₀ h₁ h₀₁)
    (withCircles h₀' h₁' h₀₁') (N.torusMotion hc hσ).map := by
  have key {a a' : Fin (E.d + 1) → Circle → (N.model hc).Surface} (h : IsLastChange a a') :
      (range fun k => range (a k)) = range (range ∘ a') :=
    congrArg range (funext (Fin.lastCases h.range_last.symm fun k =>
      congrArg range (h.castSucc k).symm))
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  exact ⟨hk, hk, (N.torusMotion hc hσ).isOrientationPreservingOn, fun k k' =>
    (congrFun (N.torusMotion hc hσ).comp_w k).trans
      (congrArg (N.model hc).w (Subsingleton.elim (α := Fin E.k) k k')),
    key (isLastChange_torusMotion hσ hNa (fun t => (mk_notMem_torusCoord_source t).1) hα),
    key (isLastChange_torusMotion hσ hNb (fun t => (mk_notMem_torusCoord_source t).2) hβ)⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : MarkedSurface (N.model hc).Surface}
  {q : CirclePath (E := N.model hc) S' h₀ h₁ h₀₁ ((N.torusMotion hc hσ).marked X)}
  {q' : CirclePath (E := N.model hc) S' h₀' h₁' h₀₁' X}

include hS' hX' hNa hNb hα hβ ra rb in
/-- **The isotopy** carries a path for the coordinate circles to the same path for the others. -/
theorem isCarried_torusMotion {f : Flavour} (hQ' : IsSidedClass (E := N.model hc) m S' Q')
    (hs : Q' f ![N.addCircle hc a torusLower, N.addCircle hc b torusUpper] {0} {1})
    (hq : q.2.1 = q'.2.1) :
    IsCarried (P := N.model hc) (Q := N.model hc) (N.torusMotion hc hσ).map q q' := by
  have D := isCarriedDiagram_torusMotion (h₀ := h₀) (h₁ := h₁) (h₀₁ := h₀₁) (h₀' := h₀')
    (h₁' := h₁') (h₀₁' := h₀₁') hσ hNa hNb hα hβ (hQ'.isSided hs).choose_spec.one
  exact ⟨D, fun x => (mem_iff_torusMotion hσ hS' hX' ra rb D x).2,
    hQ'.isClassClosed (P := N.model hc) ⟨_, _, h₀, h₁, h₀₁, ra, rb, hs, _, q⟩, .refl _,
    ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl, hq ▸ D.intertwinesPaths q'.2.1⟩

include hS' hX' hNa hNb hα hβ ra rb in
/-- **Other circles on the torus**: with the morphism of the isotopy the map `x ↦ x × {p}` for the
crossing `p` of the coordinate circles is the map for the image of `p`. -/
theorem IsCrossingHom.comp_torusMotion {u : C(E.Surface, Circle)}
    {u' : C((N.model hc).Surface, Circle)}
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) {S : TupleSystem E}
    {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hx : CurveFamily.Crosses a b}
    {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
    (hq : IsCarried (P := N.model hc) (Q := N.model hc) (N.torusMotion hc hσ).map q q')
    (hκ : AgreeOn (P := N.model hc) (Q := N.model hc) (N.torusMotion hc hσ).map
      (circleSpan (N.addCircle hc a torusLower) ⊓ circleSpan (N.addCircle hc b torusUpper))
      (cls u') (cls u')) {g} (hg : IsCrossingHom m u u' (AngleTorus.mk 1 1) r q g) :
    IsCrossingHom m u u' (σ (AngleTorus.mk 1 1)) r q'
      (g ≫ circleCarry (P := N.model hc) (Q := N.model hc) m m hq hκ) := by
  obtain ⟨κ, hκ₁, hm, -⟩ := hq.path
  have hW : (u'.comp (X.map.symm.toHomeomorph : C(X.Carrier, (N.model hc).Surface))).comp
      (κ : C(((N.torusMotion hc hσ).marked X).Carrier, X.Carrier)) =
        u'.comp (((N.torusMotion hc hσ).marked X).map.symm.toHomeomorph :
          C(((N.torusMotion hc hσ).marked X).Carrier, (N.model hc).Surface)) :=
    ContinuousMap.ext fun p => by
      obtain ⟨p, rfl⟩ := ((N.torusMotion hc hσ).marked X).map.surjective p
      exact (congrArg u' ((congrArg X.map.symm (hm p)).trans (X.map.symm_apply_apply _))).trans
        ((apply_torusMotion hσ hu' p).trans (congrArg u'
          (((N.torusMotion hc hσ).marked X).map.symm_apply_apply p).symm))
  have e := isCarrySign_of_isLastChange (ha := h₀) (hb := h₁) (hx := h₀₁) (ha₁ := h₀')
    (hb₁ := h₁') (hx₁ := h₀₁') hq.diagram (W := u') (W₁ := u') hκ₁ hm
    (isLastChange_torusMotion hσ hNa (fun t => (mk_notMem_torusCoord_source t).1) hα)
    (isLastChange_torusMotion hσ hNb (fun t => (mk_notMem_torusCoord_source t).2) hβ)
    (hasLastPoint_marked hNa _) (δ := 1) fun φ => by
      rw [hW, Pi.one_apply, Pi.one_apply, one_mul, one_mul]
  obtain ⟨-, -, ι, hs, hι, k, rfl⟩ := hg
  refine ⟨⟨α, rfl⟩, ⟨β, rfl⟩, hq.diagram.member hq.mem ∘ ι, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨y, hy⟩ := hq.diagram.generatorEquiv.surjective v.1
    obtain ⟨x, hx⟩ := hs ⟨y, (mem_iff_torusMotion hσ hS' hX' ra rb hq.diagram y).1 (hy ▸ v.2)⟩
    exact ⟨x, Subtype.ext ((congrArg (hq.diagram.generatorEquiv ∘ Subtype.val) hx).trans hy)⟩
  · intro x
    obtain ⟨p, hp, hpx⟩ := x.1.2.1
    have h := (Conjugation.carries_iff_eq (N.torusMotion hc hσ).map.toHomeomorph _ _).1
      (hq.diagram.carries_iff.2 (rfl : hq.diagram.generatorEquiv (ι x).1 = _))
    have h' := symmetricHomeomorph_gluePoint hc.target hσ.eq_self (q := p) (fun i h => by
      obtain ⟨t, ht⟩ : ∃ t, a i t = p i := hp i
      exact hNa i t ((hc.mem_source _).1 (ht.symm ▸ h)).1) (mk_notMem_torusCoord_source 1).1
    rw [hpx] at h'
    exact h.symm.trans ((congrArg _ (hι x)).trans h')
  · have alg : ∀ s t : ℤˣ, s * (s * t * 1) = t := by decide
    obtain ⟨k', h⟩ := k.exists_hom_comp_hom (e.isCarriedBy hq m m) fun x => alg _ _
    exact ⟨k', (congrArg (CategoryStruct.comp _) (circleCarry_eq e)).trans h⟩

end RefinedNotions.SignedNaturality
