/-
A diffeomorphism that fixes the circles carries the signed complexes to themselves.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.Proofs.HolomorphicMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths

/-!
# Diffeomorphisms that fix the circles

A diffeomorphism may fix all points of two families of circles.  If it carries a path of them to a
path over another marked surface, then the signed complexes of the two paths are equal, and the
morphism of the diffeomorphism is the identity.

## Main results

* `RefinedNotions.SignedNaturality.hasCarriedSigns_one`: circles that are carried with their
  parameters.
* `RefinedNotions.SignedNaturality.IsCarried.circleComplex_eq`: the complexes.
* `RefinedNotions.SignedNaturality.IsCarried.circleCarry_eq_eqToHom`: the morphism.
-/

open CategoryTheory Set HeegaardFloer.CurveFamily FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

section Twists

variable {S : Type*} [TopologicalSpace S] {d : ℕ} {a b : Fin d → Circle → S} {W W' : C(S, Circle)}
  {A : Set (Fin d → Circle → S)}

/-- Maps to the circle that agree on a family of circles are equal along its edges. -/
theorem edgeMap_eq_of_eqOn (h : a ∈ A → ∀ k t, W (a k t) = W' (a k t)) :
    EdgeSigns.edgeMap W A a = EdgeSigns.edgeMap W' A a := by
  by_cases ha : a ∈ A
  · rw [EdgeSigns.edgeMap, if_pos ha, EdgeSigns.edgeMap, if_pos ha]
    refine ContinuousMap.ext ?_
    rintro ⟨_, p, hp, rfl⟩
    refine (ClassExistence.productMap_mk W p).trans (Eq.trans ?_
      (ClassExistence.productMap_mk W' p).symm)
    refine Finset.prod_congr rfl fun k _ => ?_
    obtain ⟨t, ht⟩ := hp k
    exact ht ▸ h ha k t
  · rw [EdgeSigns.edgeMap, if_neg ha, EdgeSigns.edgeMap, if_neg ha]

/-- The character of discs depends on the values of the map on the circles that count. -/
theorem disc_classTwist_eq_of_eqOn {x y : Gen a b} (ha : a ∈ A → ∀ k t, W (a k t) = W' (a k t))
    (hb : b ∈ A → ∀ k t, W (b k t) = W' (b k t)) (φ : Cls a b x y) :
    (classTwist W A).disc φ = (classTwist W' A).disc φ :=
  congrArg₂ (EdgeSigns.discSign · · φ) (edgeMap_eq_of_eqOn ha) (edgeMap_eq_of_eqOn hb)

end Twists

section Circles

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'} {a b : Fin d → Circle → S} {a' b' : Fin d → Circle → S'}

/-- **Circles that are carried with their parameters** carry the signs without a change. -/
theorem hasCarriedSigns_one (H : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
    (ha : ∀ k t, a' k t = τ (a k t)) (hb : ∀ k t, b' k t = τ (b k t)) {W : C(S, Circle)}
    {W' : C(S', Circle)} {A : Set (Fin d → Circle → S)} {A' : Set (Fin d → Circle → S')}
    (hA : a ∈ A ↔ a' ∈ A') (hB : b ∈ A ↔ b' ∈ A') (hWa : a ∈ A → ∀ k t, W' (a' k t) = W (a k t))
    (hWb : b ∈ A → ∀ k t, W' (b' k t) = W (b k t)) :
    HasCarriedSigns τ a b (classTwist W A) 1 a' b' (classTwist W' A') := by
  obtain rfl : a' = fun k => τ ∘ a k := funext fun k => funext fun t => ha k t
  obtain rfl : b' = fun k => τ ∘ b k := funext fun k => funext fun t => hb k t
  have hα : CarriesCircles τ a fun k => τ ∘ a k := ⟨.refl _, fun k => range_comp _ _⟩
  have hβ : CarriesCircles τ b fun k => τ ∘ b k := ⟨.refl _, fun k => range_comp _ _⟩
  refine ⟨τ, rfl, H, ⟨isSmoothFamily_comp τ H.1, isSmoothFamily_comp τ H.2.1,
    crosses_comp τ H.1.1 H.2.1.1 H.2.2⟩, hα, hβ, fun x y φ J J' hJ hJ' hi r hr β hβ' => ?_⟩
  have e : (classTwist W' A').disc (hα.cls hβ x y φ) = (classTwist W A).disc φ :=
    (disc_classTwist_cls hα hβ hA hB φ).trans
      (disc_classTwist_eq_of_eqOn (fun h k t => hWa h k t) (fun h k t => hWb h k t) φ)
  rw [e, Int.units_mul_self]
  refine (sign_discOrientation_comp τ H.1 H.2.1 H.2.2 hJ hJ' hi hr β).trans ?_
  simp

end Circles

section Marked

variable {D : PointedDiagram} {Φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  (hl : ∀ i t, Φ (D.lower i t) = D.lower i t) (hu : ∀ i t, Φ (D.upper i t) = D.upper i t)
  {Z Z' : MarkedSurface D.Surface} {W : C(D.Surface, Circle)}

include hl hu in
/-- **A diffeomorphism that fixes the circles** needs no signs of the generators. -/
theorem isCarrySign_one {κ : Z.Carrier ≃ₜ Z'.Carrier}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (hm : ∀ p, κ (Z.map p) = Z'.map (Φ p)) : IsCarrySign D D Φ Z Z' W W 1 := by
  have hW : ∀ (X : MarkedSurface D.Surface) p,
      W.comp (X.map.symm.toHomeomorph : C(X.Carrier, D.Surface)) (X.map p) = W p := fun X p =>
    congrArg W (X.map.symm_apply_apply p)
  refine ⟨κ, hm, hasCarriedSigns_one (τ := ⟨κ.toEquiv,
    (Transport.contMDiff_omega hκ.1).of_le le_top, (Transport.contMDiff_omega hκ.2).of_le le_top⟩)
    ⟨⟨(markedDiagram D Z).isCurveFamily_lower,
      (markedDiagram D Z).contMDiff_lower⟩, ⟨(markedDiagram D Z).isCurveFamily_upper,
        (markedDiagram D Z).contMDiff_upper⟩, (markedDiagram D Z).crosses⟩
    (fun k t => ?_) (fun k t => ?_) (iff_of_true rfl rfl)
    (iff_of_false (upper_ne_lower _) (upper_ne_lower _))
    (fun _ k t => (hW Z' _).trans (hW Z _).symm) fun h => (upper_ne_lower _ h).elim⟩
  · exact ((hm _).trans (congrArg Z'.map (hl k t))).symm
  · exact ((hm _).trans (congrArg Z'.map (hu k t))).symm

include hl in
/-- It fixes the generators. -/
theorem generatorEquiv_eq_self (h : IsCarriedDiagram D D Φ) (x : D.Generator) :
    h.generatorEquiv x = x := by
  refine h.carries_iff.1 ?_
  obtain ⟨p, hp, hpx⟩ := x.2.1
  refine ⟨p, .refl _, hpx, ?_⟩
  rw [← hpx]
  refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
  obtain ⟨t, ht⟩ := hp k
  exact (congrArg Φ ht.symm).trans ((hl k t).trans ht)

end Marked

/-- Between complexes with one basis the identity gives the identity. -/
theorem ClassComplex.hom_eq_eqToHom {B : Type} {c c' : Setoid B}
    {δ δ' : (B →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)} {r r'}
    (e : (⟨B, c, δ, r⟩ : ClassComplex) = ⟨B, c', δ', r'⟩)
    (h : (⟨B, c, δ, r⟩ : ClassComplex).IsMap ⟨B, c', δ', r'⟩ LinearMap.id) :
    ClassComplex.hom _ h = eqToHom (congrArg ClassComplex.group e) := by
  obtain ⟨-, h₁, h₂⟩ := ClassComplex.mk.inj e
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  exact ClassComplex.hom_id h

section Paths

variable {P : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {S : TupleSystem P} {a b : CircleFamily P}
  {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b} {hx : Crosses a b}
  {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface} (hl : ∀ i t, Φ (a i t) = a i t)
  (hu : ∀ i t, Φ (b i t) = b i t) {Z Z' : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z}
  {r' : CirclePath S ha hb hx Z'} (h : IsCarried Φ r r') (W : C(P.Surface, Circle)) (m : Fin P.k)

include hl hu h in
/-- **The signed complexes are equal.** -/
theorem IsCarried.circleComplex_eq : circleComplex W m r = circleComplex W m r' := by
  obtain ⟨κ, hκ, hm, hi⟩ := h.path
  have hε := isCarrySign_one (D := withCircles ha hb hx) hl hu (W := W) hκ hm
  obtain ⟨κ', hm', H⟩ := hε
  obtain rfl : κ' = κ := funext_map (D := P) hm' hm
  have hc : ∀ x : (withCircles ha hb hx).Generator, Carries κ
      (markedGenerator (withCircles ha hb hx) Z x).1
      (markedGenerator (withCircles ha hb hx) Z' x).1 := fun x => by
    have := carries_markedGenerator h.diagram hm x
    rwa [generatorEquiv_eq_self (D := withCircles ha hb hx) hl] at this
  refine SignRule.discComplex_congr (fun x y => (H.joinedPoints_iff (hc x.1) (hc y.1)).symm)
    fun x y => ?_
  exact ((H.discCount_eq (isTamedPath_circlePath r) (isTamedPath_circlePath r') hi (hc x.1)
    (hc y.1) ((hm _).trans (congrArg Z'.map (h.diagram.basepoint m m)))).trans
      ((congrArg (· * _) (one_mul (1 : ℤ))).trans (one_mul _))).symm

include hl hu in
/-- **The morphism of the diffeomorphism** is the identity. -/
theorem IsCarried.circleCarry_eq_eqToHom
    (hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls W)) :
    circleCarry m m h hW =
      eqToHom (congrArg ClassComplex.group (h.circleComplex_eq hl hu W m)) := by
  obtain ⟨κ, hκ, hm, -⟩ := h.path
  have hε := isCarrySign_one (D := withCircles ha hb hx) hl hu (W := W) hκ hm
  have hc := hε.isCarriedBy h m m
  have e : signedChains (h.diagram.member h.mem) (fun x => (1 : ℤˣ)) =
      (LinearMap.id : ({x : (withCircles ha hb hx).Generator | x.1 ∈ S a b} →₀ ℤ) →ₗ[ℤ] _) :=
    Finsupp.lhom_ext fun x z => by
      rw [signedChains_single, Units.val_one, mul_one]
      exact congrArg (Finsupp.single · z)
        (Subtype.ext (generatorEquiv_eq_self (D := withCircles ha hb hx) hl h.diagram x.1))
  exact (circleCarry_eq hε).trans ((ClassComplex.hom_congr e (hf := hc.isMap)
    (hg := e ▸ hc.isMap)).trans (ClassComplex.hom_eq_eqToHom (h.circleComplex_eq hl hu W m) _))

end Paths

end RefinedNotions.SignedNaturality
