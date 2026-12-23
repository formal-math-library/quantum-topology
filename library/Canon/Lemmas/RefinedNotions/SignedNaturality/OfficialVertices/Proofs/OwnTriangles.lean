/-
Maps of Floer groups that have coefficients in the generators of other circles on one surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnSteps

/-!
# Maps of Floer groups that are read on one surface

The map of a triple of families of circles has its coefficients in the generators of two families
on the surface of the first diagram, and a diffeomorphism carries these to the generators of the
second diagram.  On the signed complexes of two vertices such a map is the morphism of the matrix on
the first surface, followed by the morphism of the diffeomorphism, provided that the matrix is that
of the coefficients up to signs of the generators.

## Main results

* `RefinedNotions.SignedNaturality.exists_officialHom_eq`: the morphism.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FarFloer.ContactIndependence StatementNotions
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
  {W : C(n.diagram.Surface, Circle)} {W' : C(n'.diagram.Surface, Circle)}
  {ε : n.diagram.Generator → ℤˣ} {ε' : n'.diagram.Generator → ℤˣ}

open Classical in
/-- **Maps of Floer groups that are read on one surface**: a matrix with values in the generators
of two other families of circles there, which a diffeomorphism carries to those of the target. -/
theorem exists_officialHom_eq
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
    {a b : CircleFamily (AnalyticBridge.pointed n.diagram hd)}
    {ha : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) a}
    {hb : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) b} {hx : Crosses a b}
    {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram) ha hb hx
      (ownSurface n hd)}
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (hΨ : ∀ p, Ψ p = k p)
    (hc : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) (hW)
    {ha' : IsSmoothFamily a} {hb' : IsSmoothFamily b} {𝒥 : Set n.diagram.StructurePath}
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J) (hj : AreJoinedPaths 𝒥)
    {oγ : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))}
    {J : n.diagram.StructurePath}
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : ∀ x, Carries k x (Φ x)) (hi : IsImageOrientation Φ J n'.path oγ o')
    (hS : ∀ (v : Gen a b) (y : n'.diagram.Generator), Carries k v.1 y.1 →
      (v.1 ∈ spinTuples s n.diagram a b ↔ y ∈ n'.diagram.spinGenerators s)) :
    ∃ r : Gen a b → ℤˣ,
      HasAbsoluteSigns ha' hb' hx oγ (classTwist W {a}) {v | v.1 ∈ spinTuples s n.diagram a b} r ∧
      ∀ {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
        {F : n.diagram.spinGenerators s → Gen a b → ℤ → ℤ}
        (_ : HasCoefficients (fun (x : n.diagram.spinGenerators s)
          (y : n'.diagram.spinGenerators s) m => ∑ᶠ v : Gen a b,
            if Carries k v.1 y.1.1 then F x v m else 0) e.toLinearMap)
        {f : (n.diagram.spinGenerators s →₀ ℤ) →ₗ[ℤ]
          ({v : (withCircles ha hb hx).Generator | v.1 ∈ spinTuples s n.diagram a b} →₀ ℤ)}
        (hf : (ownComplex hd W).IsMap (circleComplex (E := AnalyticBridge.pointed n.diagram hd) W
          (0 : Fin 1) q) f) (κ : ℤˣ)
        (_ : ∀ x v, f (Finsupp.single x 1) v = (κ * (ε x.1 * r v.1) : ℤˣ) * F x v.1 0),
        officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫ ClassComplex.hom f hf ≫
          circleCarry (P := AnalyticBridge.pointed n.diagram hd)
            (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
            hc hW := by
  obtain ⟨η, hη⟩ := hc.exists_isCarrySign hW
  obtain ⟨κ₀, hκ₀, H⟩ := id hη
  obtain rfl : κ₀ = k := funext fun p => (hκ₀ p).trans (hΨ p)
  obtain ⟨g, hg⟩ := H.exists_equiv
  have hη' : ∀ v : (withCircles ha hb hx).Generator,
      (η ∘ (markedGenerator (withCircles ha hb hx) (ownSurface n hd)).symm) v = η v := fun v =>
    congrArg η ((Equiv.symm_apply_eq _).2 (Subtype.ext (symmetricHomeomorph_refl v.1)).symm)
  have hr := (H.hasAbsoluteSigns_iff (ha := ha') (hb := hb') (hab := hx)
    (G := {v | v.1 ∈ spinTuples s n.diagram a b}) (ε := fun v => η v * ε' (g v)) hΦ hi h𝒥 hj
    (fun _ hJ => n'.diagram.isTamedPath hJ)
    (fun _ h₀ _ h₁ => exists_joiningPath n'.diagram (Nat.pos_of_ne_zero (by omega)) h₀ h₁)
    (ε' := ε') fun v y hv => ⟨hS v y hv, by
      rw [hη' v, ← mul_assoc, Int.units_mul_self, one_mul, (hg v y).1 hv]⟩).2 h'
  refine ⟨_, hr, fun {e F} he {f} hf κ hfe => ?_⟩
  have he' : InducesOnHomology (levelMap (fun (x : n.diagram.spinGenerators s)
    (y : n'.diagram.spinGenerators s) m => ∑ᶠ v : Gen a b,
      if Carries k v.1 y.1.1 then F x v m else 0) Flavour.hat.levels) e.toLinearMap := he
  rw [circleCarry_eq hη]
  refine Eq.trans ?_ (congrArg ((ownIso hd h).hom ≫ ·) (ClassComplex.hom_comp hf _).symm)
  refine officialHom_comp_ownIso hd h h' he' _ κ fun x y => ?_
  have hk : ∀ v : (withCircles ha hb hx).Generator, ∀ y : n'.diagram.Generator,
      Carries k v.1 y.1 ↔ hc.diagram.generatorEquiv v = y := fun v y =>
    (iff_of_eq (congrArg (Carries · v.1 y.1) (funext hΨ))).symm.trans hc.diagram.carries_iff
  obtain ⟨v, rfl⟩ : ∃ v, hc.diagram.member hc.mem v = y := by
    obtain ⟨v, hv⟩ := hc.diagram.generatorEquiv.surjective y.1
    exact ⟨⟨v, (hS v y.1 ((hk v y.1).2 hv)).2 y.2⟩, Subtype.ext hv⟩
  have e₁ : (∑ᶠ w : Gen a b, if Carries k w.1 (hc.diagram.member hc.mem v).1.1 then F x w 0
      else 0) = F x v.1 0 := (finsum_eq_single _ v.1 fun w hw => if_neg fun h => hw
    (hc.diagram.generatorEquiv.injective ((hk _ _).1 h))).trans (if_pos ((hk _ _).2 rfl))
  have e₂ : g v.1 = (hc.diagram.member hc.mem v).1 := (hg _ _).1 ((hk _ _).2 rfl)
  have e₃ : (η v.1 : ℤ) * η v.1 = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  refine (signedChains_apply (hc.diagram.injective_member hc.mem) _ _ v).trans
    ((congrArg (· * _) (hfe x v)).trans (Eq.trans ?_ (congrArg (_ * ·) e₁).symm))
  rw [e₂]
  push_cast
  linear_combination (κ * ε x.1 * ε' (hc.diagram.member hc.mem v).1 * F x v.1 0) * e₃

end RefinedNotions.SignedNaturality
