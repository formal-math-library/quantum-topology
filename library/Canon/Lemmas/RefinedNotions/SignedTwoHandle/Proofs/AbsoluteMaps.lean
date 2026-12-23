/-
The maps of two-handles turned around over the integers, with the absolute signs.
-/
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.TwoHandleMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.Stabilisations
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.TurnedLabels

/-!
# Maps of two-handles turned around with the absolute signs

Every two-handle turned around has a map over the integers for which the systems of orientations of
both diagrams have the absolute signs in all structures.  Its coefficients are, up to one sign, the
numbers of triangles that these signs give.

## Main results

* `RefinedNotions.SignedNaturality.exists_absoluteTriangles`: systems of a triple with a top generator.
* `RefinedNotions.SignedNaturality.exists_isIntegralTwoHandleMap_absoluteSystem`: the map for the
  absolute system of the first diagram.
* `RefinedNotions.SignedNaturality.exists_isIntegralTwoHandleMap_absolute`: the map for given choices.
* `RefinedNotions.SignedNaturality.exists_isIntegralTwoHandleMap`: the map.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence FarFloer.Signs Supplements.ContactIndependence
open FloerTheory.TriangleLevels (signedDiscs)
open FurtherProofs.ContactClass (MatchCounts)
open FurtherProofs.FloerNaturality
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerAnalysis.AnalyticBridge (IsRegular)
open scoped Manifold ContDiff Polynomial ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

section Triples

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)

/-- **The absolute signs of a triple with a top generator.**  The systems of the first and last
corner are absolute, that of the middle one has the generator `top`, and the triangles with this
corner have their absolute signs up to one sign. -/
theorem exists_absoluteTriangles (hk : N.k = 1) (m : Fin N.k) (hadm : N.IsAdmissible)
    (hs : HasSubordinatePosition (N.curve j) (N.curve l) (N.w m) 1)
    {J : Fin n → Fin n → N.PathOn} (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) {top : N.Generator j l}
    {o₂ : TamedOrientations (N.pair j l hjl)} (htop : IsSignedTop Δ hjl m (J j l) top o₂) :
    ∃ (obc : TamedOrientations (N.pair j l hjl))
      (τ : TriangleOrientation (pairOrientation N hij) obc (pairOrientation N hil) (J i j) (J j l)
        (J i l) {K | IsTamedTriangleFamily (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
          (torus (range ∘ N.curve l)) K} ∅) (u : ℤˣ),
      IsIntegralTopGenerator (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) Δ.marked
        (V := Δ.nearDiagonal) (g := Δ.metric) (onData Δ hjl obc) (J j l)
          (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) ∧
      (∀ y k, signedDiscs (onData Δ hjl obc) (J j l) (N.w m) top y k = 0) ∧
      ∀ (K : N.FamilyOn) (x : N.Generator i j) (v : N.Generator i l)
        (t : Weighted.Triangle (N.curve i) (N.curve j) (N.curve l) K x top v),
        IsTamedTriangleFamily (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
          (torus (range ∘ N.curve l)) K →
        τ.triangleSign (x := x) (y := top) (v := v) K t.1.1 t.2.1 =
          u * (absoluteRule _ _).triangle t := by
  have hθ := (htop o₂ fun y φ J r _ _ b _ => (one_mul _).symm).1
  have hq := exists_isHatTop_of_hasSubordinatePosition (Δ := Δ) (hij := hjl) hk (hadm.pair hjl) hs
    hθ
  obtain ⟨q, hq, -⟩ := hq
  have hc := areCrossing_curve_triple (D := N) hij hjl hil
  have hJ := StatementNotions.isTamedPath_of_mem Δ hij h₁.path
  have hO := exists_triangleOrientation hc hJ (J j l) (J i l)
  obtain ⟨O, hO⟩ := hO
  have e₁ : ∀ a b c : ℤˣ, a * c = a * b * (b * c) := by decide
  let obc : TamedOrientations (N.pair j l hjl) := Orientation.twist (pairOrientation N hjl)
    (fun x y _ => q x * q y) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => e₁ _ _ _)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have hτ := StatementNotions.exists_triangleOrientation_signs O (p := 1) (q := q) (r := 1)
    (oab' := pairOrientation N hij) (obc' := obc) (oac' := pairOrientation N hil)
    (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => (one_mul _).symm)
  obtain ⟨τ, hτ⟩ := hτ
  have h := htop obc fun y φ => ?_
  · refine ⟨obc, τ, q top, h.1, h.2, fun K x v t hK => (hτ x top v t.1.1 K t.2.1).2.trans ?_⟩
    have e : (absoluteRule N.Surface N.d).triangle t =
        O.triangleSign (x := x) (y := top) (v := v) K t.1.1 t.2.1 :=
      absoluteRule_triangle hc (i := 0) (j := 1) (l := 2) (by decide) (by decide) O hJ hK hK t
        fun r β => hO t.1.1 K r β
    rw [e, Pi.one_apply, Pi.one_apply, one_mul, mul_one]
    rfl
  · have htor : top ∈ torsionGenerators N m j l :=
      (hθ.2.2.choose_spec.choose_spec.2.1 (top, ⟨0, mem_Iic.2 le_rfl⟩) (by simp)).1
    have hy := (isClassClosed_torsionGenerators m hjl top y ⟨φ⟩).1 htor
    have hδ := exists_absoluteRatio (isSmoothFamily_curve N j) (isSmoothFamily_curve N l)
      (N.transverse j l hjl) o₂ (fun _ h => h)
      (fun _ h₀ _ h₁ => exists_joiningPath_of_tamed h₀ h₁) φ
    obtain ⟨δ, hδ⟩ := hδ
    obtain ⟨F, hF⟩ := exists_framedTori (N.isCurveFamily_curve j) (N.isCurveFamily_curve l)
      (N.transverse j l hjl) (isSmoothFamily_curve N j).2 (isSmoothFamily_curve N l).2
    obtain ⟨-, R, r₀, -, hr₀, -⟩ := exists_isOver_static (hasFlatCharts_tori
      (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) (N.transverse j l hjl)
      (isSmoothFamily_curve N j).2 (isSmoothFamily_curve N l).2) hF top.2 y.2 φ 0
    have h₂ := StatementNotions.isTamedPath_of_mem Δ hjl hθ.1.1.1
    obtain ⟨b₀, hb₀⟩ := h₂.exists_framing hF hr₀
    obtain rfl := (hδ _ r₀ h₂ hr₀).unique (fun b hb => hq top htor y hy φ _ hθ.1.1.1 r₀ b hr₀ hb) h₂
      hr₀ hb₀
    exact fun I r hI hr b hb => ((one_mul _).trans ((hδ I r hI hr b hb).trans
      (congrArg (fun u : ℤˣ => (u : ℤ) * _) (mul_one _)))).symm

end Triples

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}

/-- **The map of a two-handle turned around for the absolute system** of the first diagram, for a
given path of the middle corner with a top generator over the integers and a given regular family
over the triangle.  The numbers of discs of the second diagram are the absolute ones of the last
corner, and the coefficients are, up to one sign, the absolute numbers of triangles. -/
theorem exists_isIntegralTwoHandleMap_absoluteSystem (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1} (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) {J₂ : D₀.StructurePath}
    (h₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {top : (triple σ.toTripleData hd).Generator 1 2}
    {o₂ : TamedOrientations ((triple σ.toTripleData hd).pair 1 2 (by decide))}
    (htop : IsSignedTop (tripleData σ.toTripleData hd) (by decide) 0 J₂ top o₂)
    {L : (triple σ.toTripleData hd).FamilyOn}
    (hL : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) 0 1 2 L) :
    ∃ (o : D.Orientations) (m : D₀.integralHomology (absoluteSystem D₀) J₀ Flavour.hat univ →ₗ[ℤ[X]]
        D.integralHomology o J Flavour.hat univ) (F : D₀.Generator → D.Generator → ℤ) (u : ℤˣ),
      (∀ t, IsAbsoluteFor t o) ∧
      MatchCounts σ.surfaceEquiv.1 univ D₀.basepoint D.basepoint σ.output J
        (onData (tripleData σ.toTripleData hd) (a := 0) (b := 2) (by decide)
          (pairOrientation (triple σ.toTripleData hd) (i := 0) (j := 2) (by decide))) o ∧
      IsIntegralTwoHandleMap σ (absoluteSystem D₀) o m ∧
      InducesOnHomology (levelMap (fun (x : (univ : Set D₀.Generator))
        (y : (univ : Set D.Generator)) (_ : ℤ) => F x.1 y.1) Flavour.hat.levels) m ∧
      ∀ x y (v : (triple σ.toTripleData hd).Generator 0 2), Carries σ.surfaceEquiv.1 v.1 y.1 →
        F x y = u * (absoluteRule _ _).triangles (D := triple σ.toTripleData hd) (i := 0) (j := 1)
          (l := 2) 0 L x top v ∧
        (F x y ≠ 0 → ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ 0 ∧
            IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ).Nonempty) ∧
        ({u | ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (∀ μ, IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ μ ↔
              μ = 0) ∧
            u ∈ triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ}.ncard = 1 →
          IsUnit (F x y)) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let N := triple σ.toTripleData hd
  let Δ : MultiAnalyticData N := tripleData σ.toTripleData hd
  have h₁ := (FurtherProofs.ContactClass.isRegularPath_turned σ hd hd' hJ₀ hJ).1
  have h₃ := (FurtherProofs.ContactClass.isRegularPath_turned σ hd hd' hJ₀ hJ).2
  have hadm := FurtherProofs.ContactClass.isAdmissible_triple σ hd
  have hs : HasSubordinatePosition (N.curve 1) (N.curve 2) (N.w 0) 1 :=
    FurtherProofs.ContactClass.hasSubordinatePosition_symm (N.isCurveFamily_curve 2).injective
      (fun i => ⟨(N.isCurveFamily_curve 1).continuous i, (N.isCurveFamily_curve 1).injective i⟩)
      σ.surfaceEquiv.2.2.2.2.1.2
  have hsys := exists_absoluteTriangles Δ h01 h12 h02 rfl 0 hadm hs
    (J := trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) h₁ htop
  obtain ⟨obc, τ, u, hθ, hcyc, hτ⟩ := hsys
  have hcomm := (convolve_levelCount_of_isRegularFamily Δ h01 h12 h02 rfl 0 hadm
    (J := trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) h₁ h₂ h₃ hL hcyc τ).2
  have hmap := exists_isIntegralTwoHandleMap_of_triangleOrientation σ hJ₀ hJ h₂ hθ hL hcomm
  obtain ⟨o, m, F, Φ, hm, hF, hval, hΦ, hi, hmatch⟩ := hmap
  refine ⟨o, m, F, u, fun t => (exists_hasAbsoluteSigns_iff_turned hΦ hi t).1
    ⟨1, fun _ _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm⟩, hmatch, hm, hF,
      fun x y v hv => ⟨(hval x y v hv).1.trans ?_, (hval x y v hv).2⟩⟩
  obtain ⟨-, T, -, hT⟩ := id hL
  exact levelCount_eq_mul_triangles Δ h01 h12 h02 (by norm_num) ENNReal.ofNat_ne_top
    (J := trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) h₁ h₂ h₃ hL τ rfl (absoluteRule _ _)
    (hasTriangleAntichain_of_isAdmissible hadm h01 h12 h02 x top v) fun t => hτ L x v t
      (triangleFamilies_subset Δ J₀ J₂ σ.output ⟨T, hT⟩)

/-- **The map of a two-handle turned around with the absolute signs**, for a given path of the
middle corner with a top generator over the integers and a given regular family over the triangle.
Its coefficients are, up to one sign, the absolute numbers of triangles. -/
theorem exists_isIntegralTwoHandleMap_absolute (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1} (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) {J₂ : D₀.StructurePath}
    (h₂ : (tripleData σ.toTripleData hd).IsRegularPath 3 1 2 (by decide) J₂)
    {top : (triple σ.toTripleData hd).Generator 1 2}
    {o₂ : TamedOrientations ((triple σ.toTripleData hd).pair 1 2 (by decide))}
    (htop : IsSignedTop (tripleData σ.toTripleData hd) (by decide) 0 J₂ top o₂)
    {L : (triple σ.toTripleData hd).FamilyOn}
    (hL : (tripleData σ.toTripleData hd).IsRegularFamily 3
      (trianglePaths (0 : Fin 3) 2 J₀ J₂ σ.output) 0 1 2 L) :
    ∃ (o₀ : D₀.Orientations) (o : D.Orientations)
      (m : D₀.integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
        D.integralHomology o J Flavour.hat univ) (F : D₀.Generator → D.Generator → ℤ) (u : ℤˣ),
      (∀ s, IsAbsoluteFor s o₀) ∧ (∀ t, IsAbsoluteFor t o) ∧ IsIntegralTwoHandleMap σ o₀ o m ∧
      InducesOnHomology (levelMap (fun (x : (univ : Set D₀.Generator))
        (y : (univ : Set D.Generator)) (_ : ℤ) => F x.1 y.1) Flavour.hat.levels) m ∧
      ∀ x y (v : (triple σ.toTripleData hd).Generator 0 2), Carries σ.surfaceEquiv.1 v.1 y.1 →
        F x y = u * (absoluteRule _ _).triangles (D := triple σ.toTripleData hd) (i := 0) (j := 1)
          (l := 2) 0 L x top v ∧
        (F x y ≠ 0 → ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ 0 ∧
            IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ).Nonempty) ∧
        ({u | ∃ ψ : (triple σ.toTripleData hd).TriClass (i := 0) (j := 1) x top v,
          IsTriangleMultiplicity D₀.basepoint ψ 0 ∧
            (∀ μ, IsTriangleIndex (range ∘ D₀.lower) (range ∘ D₀.upper) (range ∘ σ.third) ψ μ ↔
              μ = 0) ∧
            u ∈ triangleModuli 𝓘(ℝ, Fin (D₀.genus + 1 - 1) → ℂ) L ψ}.ncard = 1 →
          IsUnit (F x y)) := by
  have hmap := exists_isIntegralTwoHandleMap_absoluteSystem σ hJ₀ hJ h₂ htop hL
  obtain ⟨o, m, F, u, ho, -, h⟩ := hmap
  exact ⟨_, o, m, F, u, isAbsoluteFor_absoluteSystem, ho, h⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **Every two-handle turned around has a map with the absolute signs** at regular paths. -/
theorem exists_isIntegralTwoHandleMap (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    {hd : 0 < D₀.genus + 1 - 1} {hd' : 0 < D.genus + 1 - 1} (hJ₀ : IsRegular D₀ hd J₀)
    (hJ : IsRegular D hd' J) :
    ∃ (o₀ : D₀.Orientations) (o : D.Orientations)
      (m : D₀.integralHomology o₀ J₀ Flavour.hat univ →ₗ[ℤ[X]]
        D.integralHomology o J Flavour.hat univ),
      (∀ s, IsAbsoluteFor s o₀) ∧ (∀ t, IsAbsoluteFor t o) ∧ IsIntegralTwoHandleMap σ o₀ o m := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let N := triple σ.toTripleData hd
  obtain ⟨h₁, h₃⟩ := FurtherProofs.ContactClass.isRegularPath_turned σ hd hd' hJ₀ hJ
  have hs : HasSubordinatePosition (N.curve 1) (N.curve 2) (N.w 0) 1 :=
    FurtherProofs.ContactClass.hasSubordinatePosition_symm (N.isCurveFamily_curve 2).injective
      (fun i => ⟨(N.isCurveFamily_curve 1).continuous i, (N.isCurveFamily_curve 1).injective i⟩)
      σ.surfaceEquiv.2.2.2.2.1.2
  obtain ⟨J₂, top, o₂, h₂, htop⟩ := exists_signedTop (tripleData σ.toTripleData hd) (i := 0)
    (j := 1) (l := 2) (by decide) (by decide) (by decide) rfl 0
    (FurtherProofs.ContactClass.isAdmissible_triple σ hd) hs
  obtain ⟨L, hL⟩ := exists_trianglePaths (i := (0 : Fin 3)) (hil := by decide) h₁ h₂ h₃
  obtain ⟨o₀, o, m, -, -, ho₀, ho, hm, -⟩ :=
    exists_isIntegralTwoHandleMap_absolute σ hJ₀ hJ h₂ htop hL
  exact ⟨o₀, o, m, ho₀, ho, hm⟩

end RefinedNotions.SignedNaturality
