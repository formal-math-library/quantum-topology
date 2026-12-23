/-
The maps `x ↦ x × {p}` for the coordinate circles of the torus with other parameters.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.CrossingNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.ChangedMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CarriedCrossings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Transport.Proofs.StripChanges

/-!
# Coordinate circles with other parameters

A stabilised diagram has the coordinate circles of the torus as last circles.  The same circles with
other parameters give a diagram with the same generators and the same discs, whose signs differ by
signs of the generators.  So a map `x ↦ x × {p}` for the one diagram gives such a map for the other.

## Main results

* `RefinedNotions.SignedNaturality.hasNecks_of_range_eq`: the coordinate circles have such maps near a
  path when the same circles with other parameters have them.
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open HeegaardFloer.CurveFamily RefinedNotions.SignedNecks
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {a b : CircleFamily E}

/-- Another parameter of the last circle. -/
theorem isLastChange_addCircle_of_range_eq {δ δ' : Circle → AngleTorus}
    (h : range δ' = range δ) (a : CircleFamily E) :
    IsLastChange (d := E.d) (N.addCircle hc a δ) (N.addCircle hc a δ') :=
  ⟨fun k => (addCircle_castSucc _ _ k).trans (addCircle_castSucc _ _ k).symm,
    N.range_addCircle hc a h _⟩

variable {α β : Circle → AngleTorus} (hα : range α = range torusLower)
  (hβ : range β = range torusUpper)
  {h₀ : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
  {h₁ : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
  {h₀₁ : Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
  {h₀' : IsDiagramFamily (N.model hc) (N.addCircle hc a α)}
  {h₁' : IsDiagramFamily (N.model hc) (N.addCircle hc b β)}
  {h₀₁' : Crosses (N.addCircle hc a α) (N.addCircle hc b β)}

include hα hβ in
/-- The identity carries the diagram of the coordinate circles to that with other parameters. -/
theorem isCarriedDiagram_parameters (hk : E.k = 1) : IsCarriedDiagram (withCircles h₀ h₁ h₀₁)
    (withCircles h₀' h₁' h₀₁') (.refl _ _ _) := by
  have key {a a' : Fin (E.d + 1) → Circle → (N.model hc).Surface} (h : IsLastChange a a') :
      (range fun k => range (a k)) = range (range ∘ a') :=
    congrArg range (funext (Fin.lastCases h.range_last.symm fun k =>
      congrArg range (h.castSucc k).symm))
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  exact ⟨hk, hk, MOV.isOrientationPreservingOn_refl (N.model hc), fun k k' =>
    congrArg (N.model hc).w (Subsingleton.elim (α := Fin E.k) k k'),
    key (isLastChange_addCircle_of_range_eq hα a), key (isLastChange_addCircle_of_range_eq hβ b)⟩

/-- The generators are the same points. -/
theorem coe_generatorEquiv_parameters (D : IsCarriedDiagram (withCircles h₀ h₁ h₀₁)
    (withCircles h₀' h₁' h₀₁') (.refl _ _ _)) (x : (withCircles h₀ h₁ h₀₁).Generator) :
    (D.generatorEquiv x).1 = x.1 :=
  (carries_id_iff _ _).1 (D.carries_iff.2 rfl)

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {u : C(E.Surface, Circle)}
  {u' : C((N.model hc).Surface, Circle)} {S : TupleSystem E} (hNa : N.Misses a) (hNb : N.Misses b)
  {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b} {hx : Crosses a b}
  {Z : MarkedSurface E.Surface} {r : CirclePath S ha hb hx Z}
  {X : MarkedSurface (N.model hc).Surface}

include hNa hα hβ in
/-- **Other parameters of the coordinate circles**: the maps `x ↦ x × {p}` for these circles give
such maps for the coordinate circles. -/
theorem IsCrossingHom.exists_of_range_eq (hk : E.k = 1) {S' S'' : TupleSystem (N.model hc)}
    {q : CirclePath (E := N.model hc) S' h₀ h₁ h₀₁ X}
    {q' : CirclePath (E := N.model hc) S'' h₀' h₁' h₀₁' X} (hq : q.2.1 = q'.2.1)
    (hS : S'' (N.addCircle hc a α) (N.addCircle hc b β) =
      S' (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)) {p : AngleTorus} {g'}
    (hg : IsCrossingHom m u u' p r q' g') : ∃ g, IsCrossingHom m u u' p r q g := by
  have D := isCarriedDiagram_parameters (h₀ := h₀) (h₁ := h₁) (h₀₁ := h₀₁) (h₀' := h₀')
    (h₁' := h₁') (h₀₁' := h₀₁') hα hβ hk
  have e := isCarrySign_of_isLastChange (ha := h₀) (hb := h₁) (hx := h₀₁) (ha₁ := h₀')
    (hb₁ := h₁') (hx₁ := h₀₁') D (W := u') (W₁ := u') (κ := Homeomorph.refl X.Carrier)
    ⟨mdifferentiable_id, mdifferentiable_id⟩ (fun _ => rfl)
    (isLastChange_addCircle_of_range_eq hα a) (isLastChange_addCircle_of_range_eq hβ b)
    (hasLastPoint_marked hNa X) (δ := 1) fun φ => by
      rw [Pi.one_apply, Pi.one_apply, one_mul, one_mul]
      rfl
  have hD := coe_generatorEquiv_parameters D
  obtain ⟨-, -, ι, hs, hι, k, rfl⟩ := hg
  let θ : (circleComplex (E := N.model hc) u' m q).basis →
      (circleComplex (E := N.model hc) u' m q').basis := fun x => ⟨D.generatorEquiv x.1, by
    have := x.2
    show (D.generatorEquiv x.1).1 ∈ S'' _ _
    rwa [hD, hS]⟩
  let ρ : (circleComplex (E := N.model hc) u' m q').basis →
      (circleComplex (E := N.model hc) u' m q).basis := fun y => ⟨D.generatorEquiv.symm y.1, by
    have := y.2
    show (D.generatorEquiv.symm y.1).1 ∈ S' _ _
    rwa [← hD, Equiv.apply_symm_apply, ← hS]⟩
  have hρ : LeftInverse ρ θ := fun x => Subtype.ext (D.generatorEquiv.symm_apply_apply x.1)
  have hθ : LeftInverse θ ρ := fun y => Subtype.ext (D.generatorEquiv.apply_symm_apply y.1)
  have K := k.trans ((e.isCarriedBy_of_eq (E := N.model hc) m hq (ι := θ) (fun x => hD x.1)
    hθ.surjective).symm hρ hθ)
  have alg : ∀ s t : ℤˣ, s * (t * s * 1) = t := by decide
  have hK : ∀ x, _ = markedSign (withCircles h₀ h₁ h₀₁) X (ρ (ι x)).1 := fun x =>
    (congrArg (fun y => markedSign (withCircles h₀' h₁' h₀₁') X (ι x).1 *
      (markedSign (withCircles h₀ h₁ h₀₁) X (ρ (ι x)).1 *
        markedSign (withCircles h₀' h₁' h₀₁') X y * 1))
          (D.generatorEquiv.apply_symm_apply (ι x).1)).trans (alg _ _)
  exact ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩, ρ ∘ ι, hρ.surjective.comp hs, fun x =>
    ((hD _).symm.trans (congrArg Subtype.val (D.generatorEquiv.apply_symm_apply (ι x).1))).trans
      (hι x), Eq.mp (congrArg ((circleComplex u m r).IsCarriedBy _ (ρ ∘ ι)) (funext hK)) K, rfl⟩

include hα hβ in
/-- **The coordinate circles** have maps `x ↦ x × {p}` near a path when the same circles with other
parameters have them. -/
theorem hasNecks_of_range_eq (hk : E.k = 1) {A : AnalyticData (withCircles h₀' h₁' h₀₁')}
    {P : SurfacePath (withCircles h₀' h₁' h₀₁') X}
    (hP : (markedData (D := withCircles h₀' h₁' h₀₁') X A).IsPath P)
    (h : ∀ S' : TupleSystem (N.model hc), (∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      gluePoint (oldMap c) (x, newMap c (AngleTorus.mk 1 1)) ∈
        S' (N.addCircle hc a α) (N.addCircle hc b β) ↔ x ∈ S a b) →
      ∃ O ∈ 𝓝 P, ∀ q : LowPath (D := withCircles h₀' h₁' h₀₁') A 3
        {x | x.1 ∈ S' (N.addCircle hc a α) (N.addCircle hc b β)} X, q.1 ∈ O →
        IsSurfaceRegular (D := withCircles h₀' h₁' h₀₁') A q.1 → ∃ g,
          IsCrossingHom m u u' (AngleTorus.mk 1 1) r
            (⟨A, q⟩ : CirclePath (E := N.model hc) S' h₀' h₁' h₀₁' X) g) :
    (crossingMaps hc m u u').HasNecks hNa hNb r P := by
  have H := N.isDiagramFamily_addCircle hc ha hb hx hNa hNb
  have D := isCarriedDiagram_parameters (h₀ := H.1) (h₁ := H.2.1) (h₀₁ := H.2.2) (h₀' := h₀')
    (h₁' := h₁') (h₀₁' := h₀₁') hα hβ hk
  obtain ⟨A₀, hA₀, -⟩ := D.exists_data A
  refine ⟨A₀, hA₀ X P hP, fun S' hS' O hO => ?_⟩
  let S'' : TupleSystem (N.model hc) := fun _ _ =>
    S' (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)
  obtain ⟨O₁, hO₁, h⟩ := h S'' hS'
  obtain ⟨Q, hQO, hQ, -⟩ := exists_isSurfaceRegular_pair (D := withCircles h₀' h₁' h₀₁') hP hP
    (Filter.inter_mem hO hO₁)
  have hQ' := isPath_surfaceData_iff.1 hQ.path
  have hQl := isLowRegular_of_isRegularPath hQ (markedGenerator (withCircles h₀' h₁' h₀₁') X ''
    {x | x.1 ∈ S'' (N.addCircle hc a α) (N.addCircle hc b β)})
  have hl := isLowRegular_through (P := withCircles H.1 H.2.1 H.2.2)
    (Q := withCircles h₀' h₁' h₀₁') D.orientation D.d_eq D.lower D.upper (T := {x | x.1 ∈
      S' (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)})
    (fun x hx => ⟨_, mem_of_eq_of_mem (s := S' _ _) (coe_generatorEquiv_parameters D x) hx,
      D.carries_iff.2 rfl⟩) hQl
  obtain ⟨g, hg⟩ := h ⟨Q, hQ', hQl⟩ hQO.2 hQ
  exact ⟨⟨Q, hA₀ X Q hQ', hl⟩, hQO.1, IsCrossingHom.exists_of_range_eq (S' := S') (S'' := S'')
    (q := (⟨A₀, ⟨Q, hA₀ X Q hQ', hl⟩⟩ : CirclePath (E := N.model hc) S' H.1 H.2.1 H.2.2 X))
    (q' := (⟨A, ⟨Q, hQ', hQl⟩⟩ : CirclePath (E := N.model hc) S'' h₀' h₁' h₀₁' X)) hα hβ hNa hk
      rfl rfl hg⟩

end RefinedNotions.SignedNaturality
