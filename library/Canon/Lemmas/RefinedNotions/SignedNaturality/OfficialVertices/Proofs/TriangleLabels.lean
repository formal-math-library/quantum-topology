/-
Systems of orientations with the absolute signs under changes of the upper or lower circles.
-/
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.SignedTops
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.AbsoluteSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceEdges.Proofs.StepSettings
import Canon.Lemmas.StatementNotions.SignedTriangleMap.InducedMaps
import Canon.StatementNotions.SignedStepMap

/-!
# Labels of systems of orientations under changes of circles

A change of the upper or lower circles has a signed count of triangles, for which the systems of
orientations of the two diagrams are coherent.  On two sides of the triangles such systems determine
that on the third side, so the one has the absolute signs exactly when the other has, if there are
triangles at all.  This is so when the count is an isomorphism of nontrivial groups.

## Main results

* `RefinedNotions.SignedNaturality.HasAbsoluteSigns.exists_one_iff`: twisted systems.
* `RefinedNotions.SignedNaturality.exists_one_iff_upper`,
  `RefinedNotions.SignedNaturality.exists_one_iff_lower`: the sides of triangles.
* `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_of_isSignedUpperMap`,
  `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_of_isSignedLowerMap`: changes of circles.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open Bruschlinsky FarFloer.Signs FarFloer.ContactIndependence StatementNotions
open FurtherProofs.FloerNaturality FloerTheory.TriangleEdges Supplements.TriangleRatio
open FurtherTheory.TriangleEdges (isRegularPath_upper isRegularPath_lower)
open scoped Manifold ContDiff Polynomial ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- A system that is the absolute one, twisted by a map to the circle, *has the absolute signs* if
and only if the map has even windings along the loops that both families have in common. -/
theorem HasAbsoluteSigns.exists_one_iff {D : PointedDiagram} (hk : D.k = 1)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper))}
    {ha : IsSmoothFamily D.lower} {hb : IsSmoothFamily D.upper} {G : Set D.Generator}
    {W : C(D.Surface, Circle)} {A : Set (Fin D.d → Circle → D.Surface)} {ε : D.Generator → ℤˣ}
    (h : HasAbsoluteSigns ha hb D.crosses o (classTwist W A) G ε) (haA : D.lower ∈ A)
    (hbA : D.upper ∉ A) (hG : G.Nonempty)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} (hJ : J ∈ 𝒥)
    (hJ' : IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J) :
    (∃ η, HasAbsoluteSigns ha hb D.crosses o 1 G η) ↔
      ∀ l ∈ windingSpan (range (range ∘ D.lower)) ⊓ windingSpan (range (range ∘ D.upper)),
        Even (l (cls W)) := by
  refine ⟨fun ⟨η, h'⟩ l hl => ?_, fun hW => ?_⟩
  · obtain ⟨x, hx⟩ := hG
    have := D.isOfType.compactSpace
    have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := by
      have := D.d_add_one
      exact (by omega : D.genus = D.d) ▸ D.isOfType
    have m : Fin D.k := ⟨0, by omega⟩
    have hlo := FloerTheory.AbsoluteGrading.isAttachingFamily_of_isDiagramFamily hk
      (FloerAnalysis.Isotopy.isDiagramFamily_lower D) m
    obtain ⟨p, rfl⟩ := exists_circleSum_eq (fun k => (hlo.1 k).isEmbedding) hl.1
    obtain ⟨φ, f, hf, hp⟩ := exists_loop_hasTurns hS hlo
      (FloerTheory.AbsoluteGrading.isAttachingFamily_of_isDiagramFamily hk
        (FloerAnalysis.Isotopy.isDiagramFamily_upper D) m) D.crosses x hl.2
    have e := h.disc_eq h' hJ hJ' hx hx φ
    rw [disc_classTwist_eq_of_hasTurns D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hf hp W
      haA hbA, Int.units_mul_self, Int.units_mul_self] at e
    exact (Int.negOnePow_eq_one_iff _).1 (mul_left_cancel e)
  · obtain ⟨μ, hμ⟩ := exists_disc_classTwist_of_even D.isCurveFamily_lower D.isCurveFamily_upper
      hW haA hbA
    exact ⟨ε * μ, h.mul_of_disc_eq fun φ => (hμ φ).trans (mul_one _).symm⟩

section Triangles

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  {𝒥ab 𝒥bc : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {G : Set (D.Generator i j)} {p : D.Generator i j → ℤˣ} {q : D.Generator j l → ℤˣ}
  {W : C(D.Surface, Circle)} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hab : Jab ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric) (hab' : Jab ∈ 𝒥ab)
  (hbc : Jbc ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric) (hbc' : Jbc ∈ 𝒥bc)
  (hac : Jac ∈ nearlySymmetricFor Δ.nearDiagonal Δ.metric) (hk : D.k = 1)
  (hA : ∀ x ∈ A, ∀ x' ∈ A, Nonempty (D.DiscClass x x'))
  (hB : ∀ y ∈ B, ∀ y' ∈ B, Nonempty (D.DiscClass y y'))
  (hC : ∀ v ∈ C, ∀ v' ∈ C, Nonempty (D.DiscClass v v'))
  (τ : TriangleOrientation oab obc oac Jab Jbc Jac (families Δ i j l Jab Jbc Jac) G)
  {x₀ : D.Generator i j} (hx₀ : x₀ ∈ A) {y₀ : D.Generator j l} (hy₀ : y₀ ∈ B)
  {v₀ : D.Generator i l} (hv₀ : v₀ ∈ C) (ψ₀ : D.TriClass x₀ y₀ v₀)
  (h𝒦 : (families Δ i j l Jab Jbc Jac).Nonempty)

include hab hab' hbc hbc' hac hk hA hB hC τ hx₀ hy₀ hv₀ ψ₀ h𝒦

/-- **Two related upper families**: the systems of both with the lower circles have the absolute
signs together, if that between them has. -/
theorem exists_one_iff_upper
    (hs : windingSpan (range (range ∘ D.curve j)) = windingSpan (range (range ∘ D.curve l)))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) oab (classTwist W {D.curve i}) A p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l hjl) obc 1 B q) :
    (∃ p, HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) oab 1 A p) ↔
        ∃ r, HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D l)
          (D.transverse i l hil) oac 1 C r := by
  have hj := upper_notMem (D.pair i j hij)
  have hl := upper_notMem (D.pair i l hil)
  have hq' := hq.of_disc_eq (χ' := classTwist W {D.curve i})
    (disc_classTwist_eq_one (iff_of_false hj hl))
  obtain ⟨e, he⟩ := exists_hasCornerLaw hij hjl hil hab hA τ
  obtain ⟨r, hr⟩ := exists_hasAbsoluteSigns_of_sided hij hjl hil hab hbc hac hab' hbc' hk hA hB hC
    (inf_le_left.trans hs.ge) τ hp hq' he hx₀ hy₀ hv₀ ψ₀ h𝒦
  refine (HasAbsoluteSigns.exists_one_iff (D := D.pair i j hij) hk hp rfl hj ⟨x₀, hx₀⟩ hab'
    (isTamedPath_of_mem Δ hij hab)).trans (Iff.trans (iff_of_eq ?_)
      (HasAbsoluteSigns.exists_one_iff (D := D.pair i l hil) hk hr rfl hl ⟨v₀, hv₀⟩ hac
        (isTamedPath_of_mem Δ hil hac)).symm)
  exact congrArg (fun P : Submodule ℤ _ =>
    ∀ κ ∈ windingSpan (range (range ∘ D.curve i)) ⊓ P, Even (κ (cls W))) hs

/-- **Two related lower families**: the systems of both with the upper circles have the absolute
signs together, if that between them has. -/
theorem exists_one_iff_lower
    (hs : windingSpan (range (range ∘ D.curve i)) = windingSpan (range (range ∘ D.curve j)))
    (hp : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) oab 1 A p)
    (hq : HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l hjl) obc (classTwist W {D.curve j}) B q) :
    (∃ q, HasAbsoluteSigns (isSmoothFamily_curve D j) (isSmoothFamily_curve D l)
      (D.transverse j l hjl) obc 1 B q) ↔
        ∃ r, HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D l)
          (D.transverse i l hil) oac 1 C r := by
  have hj : D.curve j ∈ ({D.curve i, D.curve j} : Set (Fin D.d → Circle → D.Surface)) :=
    mem_insert_of_mem _ (mem_singleton _)
  have hl' := upper_notMem (D.pair j l hjl)
  have hl : D.curve l ∉ ({D.curve i, D.curve j} : Set (Fin D.d → Circle → D.Surface)) := fun h =>
    h.elim (upper_notMem (D.pair i l hil)) hl'
  have hp' := hp.of_disc_eq (χ' := classTwist W {D.curve i, D.curve j})
    (disc_classTwist_eq_one (iff_of_true (mem_insert _ _) hj))
  have hq' := hq.of_disc_eq (χ' := classTwist W {D.curve i, D.curve j})
    (disc_classTwist_congr (iff_of_true hj (mem_singleton _)) (iff_of_false hl hl'))
  obtain ⟨e, he⟩ := exists_hasCornerLaw hij hjl hil hab hA τ
  obtain ⟨r, hr⟩ := exists_hasAbsoluteSigns_of_sided hij hjl hil hab hbc hac hab' hbc' hk hA hB hC
    (inf_le_right.trans (sup_le hs.le le_rfl)) τ hp' hq' he hx₀ hy₀ hv₀ ψ₀ h𝒦
  refine (HasAbsoluteSigns.exists_one_iff (D := D.pair j l hjl) hk hq rfl hl' ⟨y₀, hy₀⟩ hbc'
    (isTamedPath_of_mem Δ hjl hbc)).trans (Iff.trans (iff_of_eq ?_)
      (HasAbsoluteSigns.exists_one_iff (D := D.pair i l hil) hk hr (mem_insert _ _) hl ⟨v₀, hv₀⟩ hac
        (isTamedPath_of_mem Δ hil hac)).symm)
  exact congrArg (fun P : Submodule ℤ _ =>
    ∀ κ ∈ P ⊓ windingSpan (range (range ∘ D.curve l)), Even (κ (cls W))) hs.symm

end Triangles

section Coefficients

variable {d d' : ℕ} {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S] [TopologicalSpace S'] {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)} {τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G} {z : S}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {h : S → S'}
  {ε : ↥(torus a ∩ torus c) → ℤˣ} {y : SymmetricProductSpace S' d'} {n : ℤ}

/-- Triangles that are counted with a chain in the second corner have a class. -/
theorem exists_triangleClass_of_middleCoefficient_ne_zero
    {θ : ↥(torus b ∩ torus c) × ↥(Iic (0 : ℤ)) →₀ ℤ} {x : ↥(torus a ∩ torus b)}
    (h0 : middleCoefficient τ z K h θ ε x y n ≠ 0) : ∃ v : ↥(torus a ∩ torus c), ∃ q ∈ θ.support,
      Nonempty (TriangleClass (torus a) (torus b) (torus c) x.1 q.1.1 v.1) := by
  classical
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h0)
  obtain ⟨q, hq, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (right_ne_zero_of_mul (ite_ne_right_iff.1 hv).2)
  exact ⟨v, q, hq, not_isEmpty_iff.1 fun _ => right_ne_zero_of_mul hv (finsum_of_isEmpty _)⟩

/-- Triangles that are counted with a chain in the first corner have a class. -/
theorem exists_triangleClass_of_firstCoefficient_ne_zero
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} {x : ↥(torus b ∩ torus c)}
    (h0 : firstCoefficient τ z K h θ ε x y n ≠ 0) : ∃ v : ↥(torus a ∩ torus c), ∃ q ∈ θ.support,
      Nonempty (TriangleClass (torus a) (torus b) (torus c) q.1.1 x.1 v.1) := by
  classical
  obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h0)
  obtain ⟨q, hq, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (right_ne_zero_of_mul (ite_ne_right_iff.1 hv).2)
  exact ⟨v, q, hq, not_isEmpty_iff.1 fun _ => right_ne_zero_of_mul hv (finsum_of_isEmpty _)⟩

end Coefficients

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {e : integralGroup n o ≃ₗ[ℤ[X]] integralGroup n' o'}

/-- An isomorphism of nontrivial groups has a coefficient. -/
theorem exists_coefficient_ne_zero (hN : Nontrivial (integralGroup n o))
    {F : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ℤ}
    (he : HasCoefficients F e.toLinearMap) : ∃ x y n, F x y n ≠ 0 := by
  by_contra! h
  obtain rfl : F = fun _ _ _ => 0 := funext fun x => funext fun y => funext fun n => h x y n
  obtain ⟨a, ha⟩ := exists_ne (0 : integralGroup n o)
  exact ha (e.map_eq_zero_iff.1
    (LinearMap.congr_fun (InducesOnHomology.unique he inducesOnHomology_levelMap_zero) a))

variable [Fact (1 ≤ (3 : ℝ≥0∞))]
  (hg : 0 < n.diagram.genus) (hN : Nontrivial (integralGroup n o))

include hg hN

/-- **Changes of the upper circles** relate systems with the absolute signs. -/
theorem isAbsoluteFor_iff_of_isSignedUpperMap
    {σ : UpperTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (he : IsSignedUpperMap σ o o' e.toLinearMap) : IsAbsoluteFor s o ↔ IsAbsoluteFor s o' := by
  have hd : 0 < n.diagram.genus + 1 - 1 := hg
  obtain ⟨J₂, oβ, oγ, θ, τ, K, Φ, hθ, hK, -, hΦ, hi, hF⟩ := he
  obtain ⟨x, _, _, h0⟩ := exists_coefficient_ne_zero hN hF
  obtain ⟨v, q, hq, ⟨ψ⟩⟩ := exists_triangleClass_of_middleCoefficient_ne_zero h0
  obtain ⟨ε, hε, -⟩ := exists_isHatTop_zeroPart (D := triple σ.toTripleData hd)
    (Δ := tripleData σ.toTripleData hd) (m := 0) (i := 1) (j := 2) (l := 0) rfl
    (isHalfSetting_upper hd σ).side (by decide) (by decide) (by decide) hθ
  obtain ⟨hJ, hone, _, _, -, hθ', -⟩ := hθ
  have hx := fun x hx x' hx' => SpinClass.joined_of_mem_spinGenerators n.diagram (s := s) (x := x)
    (y := x') hx hx'
  obtain ⟨W, p, hp⟩ := exists_hasAbsoluteSigns (D := AnalyticBridge.pointed n.diagram hd)
    (A := AnalyticBridge.data n.diagram hd) (ha := (isSmoothFamily_diagram n.diagram).1)
    (hb := (isSmoothFamily_diagram n.diagram).2.1) rfl o hx
  refine Iff.trans ?_ (isAbsoluteFor_iff_of_isImageOrientation (D := upperOutput hd σ) hg
    (BasedDiffeomorphism.isIsotopicToId_id X) (isTransport_upperOutput hd σ) hΦ hi)
  exact exists_one_iff_upper (D := triple σ.toTripleData hd) (Δ := tripleData σ.toTripleData hd)
    (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide) σ.isNearlySymmetric.1
    n.mem_generic.1 hJ.1.1 hJ.1.1 σ.isNearlySymmetric.2 rfl hx
    (fun y hy y' hy' => ⟨(hone y y' hy hy').choose⟩)
    (fun v hv v' hv' => SpinClass.joined_of_mem_spinGenerators (upperOutput hd σ) hv hv') τ x.2
    (hθ' q hq).1 ((mem_spinGenerators_upper hd σ (hθ' q hq).1 ψ s).1 x.2) ψ ⟨K, hK⟩
    (windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent) hp hε

/-- **Changes of the lower circles** relate systems with the absolute signs. -/
theorem isAbsoluteFor_iff_of_isSignedLowerMap
    {σ : LowerTriangleStep .hat s n.diagram n.path n'.diagram n'.path}
    (he : IsSignedLowerMap σ o o' e.toLinearMap) : IsAbsoluteFor s o ↔ IsAbsoluteFor s o' := by
  have hd : 0 < n.diagram.genus + 1 - 1 := hg
  obtain ⟨J₂, oα, oγ, θ, τ, K, Φ, hθ, hK, -, hΦ, hi, hF⟩ := he
  obtain ⟨x, _, _, h0⟩ := exists_coefficient_ne_zero hN hF
  obtain ⟨v, q, hq, ⟨ψ⟩⟩ := exists_triangleClass_of_firstCoefficient_ne_zero h0
  obtain ⟨ε, hε, -⟩ := exists_isHatTop_zeroPart (D := triple σ.toTripleData hd)
    (Δ := tripleData σ.toTripleData hd) (m := 0) (i := 2) (j := 0) (l := 1) rfl
    (isHalfSetting_lower hd σ).side (by decide) (by decide) (by decide) hθ
  obtain ⟨hJ, hone, _, _, -, hθ', -⟩ := hθ
  have hx := fun x hx x' hx' => SpinClass.joined_of_mem_spinGenerators n.diagram (s := s) (x := x)
    (y := x') hx hx'
  obtain ⟨W, p, hp⟩ := exists_hasAbsoluteSigns (D := AnalyticBridge.pointed n.diagram hd)
    (A := AnalyticBridge.data n.diagram hd) (ha := (isSmoothFamily_diagram n.diagram).1)
    (hb := (isSmoothFamily_diagram n.diagram).2.1) rfl o hx
  refine Iff.trans ?_ (isAbsoluteFor_iff_of_isImageOrientation (D := lowerOutput hd σ) hg
    (BasedDiffeomorphism.isIsotopicToId_id X) (isTransport_lowerOutput hd σ) hΦ hi)
  exact exists_one_iff_lower (D := triple σ.toTripleData hd) (Δ := tripleData σ.toTripleData hd)
    (i := 2) (j := 0) (l := 1) (by decide) (by decide) (by decide) hJ.1.1 hJ.1.1
    σ.isNearlySymmetric.1 n.mem_generic.1 σ.isNearlySymmetric.2 rfl
    (fun y hy y' hy' => ⟨(hone y y' hy hy').choose⟩) hx
    (fun v hv v' hv' => SpinClass.joined_of_mem_spinGenerators (lowerOutput hd σ) hv hv') τ
    (hθ' q hq).1 x.2 ((mem_spinGenerators_lower hd σ (hθ' q hq).1 ψ s).1 x.2) ψ ⟨K, hK⟩
    (windingSpan_eq_of_areEquivalentFamilies σ.isEquivalent).symm hε hp

end RefinedNotions.SignedNaturality
