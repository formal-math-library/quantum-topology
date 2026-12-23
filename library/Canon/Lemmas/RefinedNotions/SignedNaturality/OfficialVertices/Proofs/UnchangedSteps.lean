/-
Small changes of the analytic choices for the signed complexes of vertices.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.FixedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TamedSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.CopiedSteps
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.JoinedChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.JoinedUpperHoms

/-!
# Small changes of vertices

Small changes of the complex structure of a Heegaard surface and of the path of a vertex leave the
signed complex unchanged.  So the isomorphism of the Floer groups over the integers is the identity
of the complex, followed by the diffeomorphism of the two surfaces.  The identity commutes with
changes of the upper circles.

## Main results

* `RefinedNotions.SignedNaturality.officialHom_of_circleComplex_eq`: paths with one signed complex.
* `RefinedNotions.SignedNaturality.exists_isJoined_ownPath`: the paths of the two vertices are joined.
* `RefinedNotions.SignedNaturality.exists_officialHom_eq_comp_circleCarry`: small changes.
-/

open CategoryTheory HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FarFloer.ContactIndependence FurtherTheory.FloerNaturality StatementNotions
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A map of complexes after the identity of two complexes with one basis. -/
theorem ClassComplex.exists_eqToHom_comp_hom {B : Type} {c c' : Setoid B}
    {δ δ' : (B →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ)} {r r'}
    (e : (⟨B, c, δ, r⟩ : ClassComplex) = ⟨B, c', δ', r'⟩) {C : ClassComplex}
    {f : (B →₀ ℤ) →ₗ[ℤ] (C.basis →₀ ℤ)} (hf : (⟨B, c', δ', r'⟩ : ClassComplex).IsMap C f) :
    ∃ hf' : (⟨B, c, δ, r⟩ : ClassComplex).IsMap C f,
      eqToHom (congrArg ClassComplex.group e) ≫ ClassComplex.hom _ hf = ClassComplex.hom _ hf' := by
  obtain ⟨-, h₁, h₂⟩ := ClassComplex.mk.inj e
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  exact ⟨hf, Category.id_comp _⟩

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} [Fact (1 ≤ (3 : ℝ≥0∞))]
  {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
  {W : C(n.diagram.Surface, Circle)} {W' : C(n'.diagram.Surface, Circle)}
  {ε : n.diagram.Generator → ℤˣ} {ε' : n'.diagram.Generator → ℤˣ}
  {Z : MarkedSurface (AnalyticBridge.pointed n.diagram hd).Surface}
  {q : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
    (isDiagramFamily_lower _) (isDiagramFamily_upper _)
    (AnalyticBridge.pointed n.diagram hd).crosses Z}

/-- **Small changes** of the complex structure and of the path, which leave the signed complex
unchanged. -/
theorem officialHom_of_circleComplex_eq
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (hΨ : ∀ p, Ψ p = k p)
    (hq : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd'))
    (hC : circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) (ownPath n hd) =
      circleComplex (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) q)
    {η : n.diagram.Generator → ℤˣ}
    (hη : IsCarrySign (ownDiagram n hd) (ownDiagram n' hd') Ψ Z (ownSurface n' hd') W W' η)
    {μ : ℤˣ} (hμ : ∀ x : n.diagram.spinGenerators s, ∀ y : n'.diagram.spinGenerators s,
      Carries k x.1.1 y.1.1 → η x.1 = μ * (ε x.1 * ε' y.1)) {hW} :
    officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫
      eqToHom (congrArg ClassComplex.group hC) ≫
        circleCarry (P := AnalyticBridge.pointed n.diagram hd)
          (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
          hq hW := by
  classical
  rw [circleCarry_eq hη]
  obtain ⟨hf, e'⟩ := ClassComplex.exists_eqToHom_comp_hom hC
    (hη.isCarriedBy hq (0 : Fin 1) (0 : Fin 1)).isMap
  refine (officialHom_comp_ownIso hd h h' he hf μ fun x y => ?_).trans (congrArg _ e').symm
  have hxy : Carries k x.1.1 y.1.1 ↔ hq.diagram.member hq.mem x = y :=
    (iff_of_eq (congrArg (Carries · x.1.1 y.1.1) (funext hΨ))).symm.trans
      (hq.diagram.carries_iff.trans
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  refine (DFunLike.congr_fun (signedChains_single _ _ _ _) y).trans
    (Finsupp.single_apply.trans ?_)
  rw [signedPointCoefficient, one_mul]
  by_cases h₀ : Carries k x.1.1 y.1.1
  · refine (if_pos (hxy.1 h₀)).trans ((congrArg Units.val (hμ x y h₀)).trans ?_)
    rw [if_pos ⟨rfl, h₀⟩]
    simp
  · exact (if_neg (hxy.not.1 h₀)).trans (by rw [if_neg fun h => h₀ h.2, mul_zero])

/-- **Small changes** join the path of a vertex to every path that is carried to that of the other
vertex. -/
theorem exists_isJoined_ownPath (hs : AreJoinedBySmallChanges .hat s n.path n'.path)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k)
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (hΨ : ∀ p, Ψ p = k p)
    (hq : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) :
    ∃ h₀ h₁, HatDatum.IsJoined (D := ownDiagram n hd) (m := (0 : Fin 1))
      (S := {x | x.1 ∈ spinTuples s n.diagram (AnalyticBridge.pointed n.diagram hd).lower
        (AnalyticBridge.pointed n.diagram hd).upper})
      ⟨ownSurface n hd, (ownPath n hd).1, (ownPath n hd).2.1, (ownPath n hd).2.2.1, h₀⟩
      ⟨Z, q.1, q.2.1, q.2.2.1, h₁⟩ := by
  have H := isDiagramMarking_refl (n := n.diagram) (hd := hd)
  have R := isDiagramMarking_refl (n := n'.diagram) (hd := hd')
  obtain ⟨κ, hκ, H'⟩ := exists_isDiagramMarking hk H
  obtain rfl : (Diffeomorph.refl 𝓘(ℝ, ℂ) n.diagram.Surface ∞).trans κ = Ψ :=
    Diffeomorph.ext fun p => (congrFun hκ p).trans (hΨ p).symm
  set S : Set (AnalyticBridge.pointed n.diagram hd).Generator := n.diagram.spinGenerators s
  obtain ⟨κ₁, hκ₁, hm, hi⟩ := hq.path
  have hc : IsCopy (Z := H'.surface) (H'.path n'.path) q.2.1 :=
    .of_intertwinesPaths (κ := κ₁.symm) ⟨hκ₁.2, hκ₁.1⟩
      (fun p => κ₁.symm_apply_eq.2 (hm p).symm)
      (((H'.intertwinesPaths n'.path).comp (R.intertwinesPaths_symm n'.path)
        (exists_diffeomorph_carries_of_mdifferentiable mdifferentiable_id mdifferentiable_id
          H'.points_eq) (exists_diffeomorph_carries_of_mdifferentiable mdifferentiable_id
            mdifferentiable_id R.points_eq.symm)).comp
        (hi.symm (exists_diffeomorph_carries_of_mdifferentiable hκ₁.1 hκ₁.2 hq.diagram.d_eq))
        (exists_diffeomorph_carries_of_mdifferentiable mdifferentiable_id mdifferentiable_id
          hq.diagram.d_eq)
        (exists_diffeomorph_carries_of_mdifferentiable hκ₁.2 hκ₁.1 hq.diagram.d_eq.symm))
  obtain ⟨h₀, h₁, hJ⟩ := isJoined_of_areJoinedBySmallChanges (m := (0 : Fin 1)) hs H H'
    (funext fun p => (congrArg n'.diagram.inclusion (congrFun hκ p)).trans
      (congrFun hk.2.2.2.1 p)) (S := S) (readsGenerators_refl fun x =>
      ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => (Subtype.ext hy : y.1 = x) ▸ y.2⟩) rfl
    (fun x hx y h => (isClassClosed_spinGenerators hd s x y h).1 hx)
    (FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd n.isAdmissible)
    (A := (ownPath n hd).1) (A' := (H'.vertexDatum S).1) (ownPath n hd).2.2.1
      (H'.vertexDatum S).2.2.1
  exact ⟨h₀, h₁.of_isCopy hc, hJ.trans (HatDatum.isJoined_of_isCopy _ _ h₁ hc)⟩

/-- **Small changes** of the analytic choices: the identity of one signed complex, which commutes
with changes of the upper circles, followed by the diffeomorphism of the surfaces. -/
theorem exists_officialHom_eq_comp_circleCarry
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
    (hs : AreJoinedBySmallChanges .hat s n.path n'.path)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : IsIdentificationOver k Φ) (hi : IsTransportedImage Φ n.path n'.path o o')
    {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}
    (he : IsInducedBySignedRelation (Carries k) 1 o o' .hat n.path n'.path
      (n.diagram.spinGenerators s) (n'.diagram.spinGenerators s) e.toLinearMap)
    {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (hΨ : ∀ p, Ψ p = k p)
    (hq : IsCarried (P := AnalyticBridge.pointed n.diagram hd)
      (Q := AnalyticBridge.pointed n'.diagram hd') Ψ q (ownPath n' hd')) {hW} :
    ∃ g, officialHom e ≫ (ownIso hd' h').hom = (ownIso hd h).hom ≫ g ≫
        circleCarry (P := AnalyticBridge.pointed n.diagram hd)
          (Q := AnalyticBridge.pointed n'.diagram hd') (W := W) (W' := W') (0 : Fin 1) (0 : Fin 1)
          hq hW ∧
      ∀ {c} {hc : IsDiagramFamily (AnalyticBridge.pointed n.diagram hd) c} {hx}
        (H : IsSided (E := AnalyticBridge.pointed n.diagram hd) (0 : Fin 1) .hat
          (spinTuples s n.diagram) ![n.diagram.lower, n.diagram.upper, c] {0} {1, 2}) {hk hS hord}
        (r : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
          (isDiagramFamily_lower _) hc hx (ownSurface n hd))
        (r' : CirclePath (E := AnalyticBridge.pointed n.diagram hd) (spinTuples s n.diagram)
          (isDiagramFamily_lower _) hc hx Z),
        g ≫ circleUpperHom (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) H q r' =
          circleUpperHom (E := AnalyticBridge.pointed n.diagram hd) W (0 : Fin 1) H
            (ownPath n hd) r ≫ (circleTransport (E := AnalyticBridge.pointed n.diagram hd) W
              (0 : Fin 1) hk hS hord r r').hom := by
  obtain ⟨h₀, h₁, hJ⟩ := exists_isJoined_ownPath (hd := hd) hs hk hΨ hq
  obtain ⟨hC, hU⟩ := exists_circleComplex_eq_of_isJoined (E := AnalyticBridge.pointed n.diagram hd)
    W rfl ⟨isClassClosed_spinGenerators hd s,
      FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor hd n.isAdmissible,
      fun h => absurd (show (-1 : ℤ) = 0 from h) (by decide)⟩ hJ
  obtain ⟨η, hη⟩ := hq.exists_isCarrySign hW
  obtain ⟨μ, hμ⟩ : ∃ μ : ℤˣ, ∀ x : n.diagram.spinGenerators s, ∀ y : n'.diagram.spinGenerators s,
      Carries k x.1.1 y.1.1 → η x.1 = μ * (ε x.1 * ε' y.1) := by
    by_cases hx : ∃ p : n.diagram.spinGenerators s × n'.diagram.spinGenerators s,
      Carries k p.1.1.1 p.2.1.1
    · obtain ⟨⟨x₀, y₀⟩, h₀⟩ := hx
      exact ⟨η x₀.1 * (ε x₀.1 * ε' y₀.1), fun x y hxy =>
        (by decide : ∀ a b c : ℤˣ, a * b = c → a = c * b) _ _ _
          (hη.mul_eq_of_isTransportedImage hΨ hk hΦ hi h h' x.2 x₀.2 hxy h₀)⟩
    · exact ⟨1, fun x y h => (hx ⟨(x, y), h⟩).elim⟩
  exact ⟨_, officialHom_of_circleComplex_eq h h' he hΨ hq hC hη hμ, hU⟩

end RefinedNotions.SignedNaturality
