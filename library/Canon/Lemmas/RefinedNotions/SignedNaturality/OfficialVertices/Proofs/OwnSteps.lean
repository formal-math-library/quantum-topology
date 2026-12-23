/-
Changes of orientations and diffeomorphisms for the signed complexes of vertices.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnComplexes

/-!
# Steps of the signed complexes of vertices

The Floer groups over the integers of vertices are the homology of signed complexes.  A change to an
equivalent system of orientations is the identity of the complex, and a diffeomorphism is the
morphism that carries the signed discs.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.mul_eq_of_isImageOrientation`: images of systems
  with the absolute signs.
* `RefinedNotions.SignedNaturality.officialHom_of_differBySigns`: equivalent systems of orientations.
* `RefinedNotions.SignedNaturality.officialHom_of_isImageOrientation`: diffeomorphisms.
-/

open CategoryTheory Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open HeegaardFloer.ModuliTransport FarFloer.Sutured FarFloer.ContactIndependence
open FloerAnalysis.Orientation FarFloer.Signs FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Images of systems with the absolute signs**: the signs of the generators correspond under the
signs with which the discs are carried. -/
theorem HasCarriedSigns.mul_eq_of_isImageOrientation {S S' : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {d d' : ℕ} {a b : Fin d → Circle → S}
    {a' b' : Fin d' → Circle → S'} {χ : ClassCharacter S d} {χ' : ClassCharacter S' d'} {h : S → S'}
    {η : Gen a b → ℤˣ} (H : HasCarriedSigns h a b χ η a' b' χ') {ha : IsSmoothFamily a}
    {hb : IsSmoothFamily b} {hab : Crosses a b} {ha' : IsSmoothFamily a'} {hb' : IsSmoothFamily b'}
    {hab' : Crosses a' b'} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))}
    {o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b'))} {G : Set (Gen a b)}
    {G' : Set (Gen a' b')} {ε : Gen a b → ℤˣ} {ε' : Gen a' b' → ℤˣ}
    (ho : HasAbsoluteSigns ha hb hab o χ G ε) (ho' : HasAbsoluteSigns ha' hb' hab' o' χ' G' ε')
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯
      SymmetricProductSpace S' d'} (hΦ : ∀ x, Carries h x (Φ x))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
    (hi : IsImageOrientation Φ J J' o o')
    (hJ : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hJ' : IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J') {x y : Gen a b}
    {x' y' : Gen a' b'} (hx : x ∈ G) (hy : y ∈ G) (hx' : x' ∈ G') (hy' : y' ∈ G')
    (hxx : Carries h x.1 x'.1) (hyy : Carries h y.1 y'.1) (φ : Cls a b x y) :
    η x * (ε x * ε' x') = η y * (ε y * ε' y') := by
  obtain @⟨a', b', χ', τ, rfl, H₁, H₂, hα, hβ, hε⟩ := H
  have hcar : ∀ q q', Carries τ q q' → q' = Transport.symMap (d := d) τ q := fun q q' hq =>
    ((Conjugation.carries_iff_eq τ.toHomeomorph q q').1 hq).symm
  obtain rfl : Φ = realDiffeomorph (Transport.symMap (d := d) τ) :=
    Diffeomorph.ext fun q => hcar q _ (hΦ q)
  obtain rfl : x' = hα.gen hβ x := Subtype.ext (hcar _ _ hxx)
  obtain rfl : y' = hα.gen hβ y := Subtype.ext (hcar _ _ hyy)
  obtain ⟨F, hF⟩ := exists_framedTori ha.1 hb.1 hab ha.2 hb.2
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static
    (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2) hF x.2 y.2 φ 0
  obtain ⟨β, hb⟩ := hJ.exists_framing hF hr
  have hr' := isOver_pushRep hα.image_torus hβ.image_torus rfl rfl hr
  have hop := operator_imageRep hi.intertwines r
  have e₁ := hi.sign_eq (x' := hα.gen hβ x) (y' := hα.gen hβ y) φ _ r β hr hr' hb
  have e₂ := ho x hx y hy φ J hi.mem r β hr hb
  have e₃ := ho' _ hx' _ hy' _ J' hi.mem' (pushRep _ r) β hr' (hop.symm ▸ hb)
  have hK : EqOn (pullbackPath (realDiffeomorph (Transport.symMap τ)) J') J (Icc 0 1) :=
    fun s hs => funext fun q => ContinuousLinearMap.ext fun v => mfderiv_injective _ q
      ((intertwines_pullbackPath _ J' s q v).trans (hi.intertwines s hs q v).symm)
  have hK' := isTamedPath_congr hK.symm hJ
  have e₄ := hε φ hK' hJ' (intertwines_pullbackPath _ J') r hr β
    ((operator_congr_path hK r).symm ▸ hb)
  have e₅ := sign_congr_path (discOrientation H₁.1 H₁.2.1 H₁.2.2) hK.symm hJ hK' hr hb
  have e := (congrArg (_ * ·) (e₄.trans (congrArg (_ * ·) e₅))).symm.trans
    (e₃.symm.trans (e₁.trans e₂))
  rw [← mul_assoc, ← Units.val_mul] at e
  have h0 := (discOrientation H₁.1 H₁.2.1 H₁.2.2).sign_eq_one_or φ J r β hJ hr hb
  have alg : ∀ p q u v e f c c' : ℤˣ, p * q * c' * (u * v * (c * c')) = e * f * c →
    u * (e * p) = v * (f * q) := by decide
  exact alg _ _ _ _ _ _ _ _ (Units.ext (mul_right_cancel₀
    (by rcases h0 with h0 | h0 <;> simp [h0]) e))

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
  {W : C(n.diagram.Surface, Circle)} {W' : C(n'.diagram.Surface, Circle)}
  {ε : n.diagram.Generator → ℤˣ} {ε' : n'.diagram.Generator → ℤˣ}

/-- **Equivalent systems of orientations**: the identity of the signed complex. -/
theorem officialHom_of_differBySigns {o₁ : n.diagram.Orientations} {ε₁ η : n.diagram.Generator → ℤˣ}
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h₁ : IsAbsolute o₁ (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε₁)
    (hη : DifferBySigns o o₁ (n.diagram.spinGenerators s) η)
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n o₁}
    (he : IsInducedBySignedRelation (fun x y => x = y) η o o₁ .hat n.path n.path
      (n.diagram.spinGenerators s) (n.diagram.spinGenerators s) e.toLinearMap) :
    officialHom e ≫ (ownIso hd h₁).hom = (ownIso hd h).hom := by
  classical
  rw [ownIso_eq hd h₁ (h.of_differBySigns hη)]
  refine (officialHom_comp_ownIso hd h (h.of_differBySigns hη) he ClassComplex.isMap_id 1
    fun x y => ?_).trans ((congrArg _ (ClassComplex.hom_id _)).trans (Category.comp_id _))
  refine Finsupp.single_apply.trans ?_
  rw [signedPointCoefficient, Units.val_one, one_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, if_pos ⟨rfl, rfl⟩, ← Units.val_mul, ← Units.val_mul]
    exact congrArg Units.val ((by decide : ∀ a b : ℤˣ, 1 = a * (b * a) * b) _ _)
  · rw [if_neg hxy, if_neg fun h => hxy (Subtype.ext (Subtype.ext h.2)), mul_zero]

/-- **Diffeomorphisms** carry the signed discs. -/
theorem officialHom_of_isImageOrientation
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : ∀ x, Carries k x (Φ x)) (hi : IsImageOrientation Φ n.path n'.path o o')
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (hΨ : ∀ p, Ψ p = k p)
    (hc : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ (ownPath n hd) (ownPath n' hd')) {hW} :
    officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫
      circleCarry (P := AnalyticBridge.pointed n.diagram hd)
        (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
        hc hW := by
  classical
  obtain ⟨η, hη⟩ := hc.exists_isCarrySign hW
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤˣ, ∀ x : n.diagram.spinGenerators s, ∀ y : n'.diagram.spinGenerators s,
      Carries k x.1.1 y.1.1 → η x.1 = μ * (ε x.1 * ε' y.1) := by
    obtain ⟨κ, hκ, H⟩ := hη
    obtain rfl : κ = k := funext fun p => (hκ p).trans (hΨ p)
    by_cases hx : ∃ p : n.diagram.spinGenerators s × n'.diagram.spinGenerators s,
      Carries k p.1.1.1 p.2.1.1
    · obtain ⟨⟨x₀, y₀⟩, h₀⟩ := hx
      refine ⟨η x₀.1 * (ε x₀.1 * ε' y₀.1), fun x y hxy => ?_⟩
      obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators n.diagram x.2 x₀.2
      have := H.mul_eq_of_isImageOrientation h h' hΦ hi (isTamedPath_data hd n.mem_generic.1)
        (isTamedPath_data hd' n'.mem_generic.1) x.2 x₀.2 y.2 y₀.2 hxy h₀ φ
      have e : ∀ x, (η ∘ (markedGenerator (AnalyticBridge.pointed n.diagram hd)
          (ownSurface n hd)).symm) x = η x := fun x =>
        congrArg η ((Equiv.symm_apply_eq _).2 (markedGenerator_own hd x).symm)
      exact (by decide : ∀ a b c d : ℤˣ, a * b = c * d → a = c * d * b) _ _ _ _
        ((congrArg (· * _) (e x.1)).symm.trans (this.trans (congrArg (· * _) (e x₀.1))))
    · exact ⟨1, fun x y h => (hx ⟨(x, y), h⟩).elim⟩
  rw [circleCarry_eq hη]
  refine officialHom_comp_ownIso hd h h' he _ μ fun x y => ?_
  have hxy : Carries k x.1.1 y.1.1 ↔ hc.diagram.member hc.mem x = y :=
    (iff_of_eq (congrArg (Carries · x.1.1 y.1.1) (funext hΨ))).symm.trans
      (hc.diagram.carries_iff.trans
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  refine (DFunLike.congr_fun (signedChains_single _ _ _ _) y).trans
    (Finsupp.single_apply.trans ?_)
  rw [signedPointCoefficient, one_mul]
  by_cases h₀ : Carries k x.1.1 y.1.1
  · refine (if_pos (hxy.1 h₀)).trans ((congrArg Units.val (hμ x y h₀)).trans ?_)
    rw [if_pos ⟨rfl, h₀⟩]
    simp
  · exact (if_neg (hxy.not.1 h₀)).trans (by rw [if_neg fun h => h₀ h.2, mul_zero])

end RefinedNotions.SignedNaturality
