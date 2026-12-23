/-
Elements of different structures in the object of one pair of handlebodies.
-/
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.CircleReadings
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.ElementReadings
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TotalReadings

/-!
# Elements of different structures

The Floer groups of one diagram for two `Spin^c` structures can have their readings in the object of
one pair of handlebodies.  No generator has both structures, so the two groups have only zero in
common there.

## Main definition

* `RefinedNotions.SignedNaturality.SurfaceTheory.HasApartParts`: paths without common generators have
  only zero in common.

## Main result

* `RefinedNotions.SignedNaturality.eq_zero_of_point_eq`: elements of two structures with one reading.
-/

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality Bruschlinsky
open FurtherProofs.FloerNaturality hiding vertexIso pairMap pairModel
open BasedSurface StatementNotions
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Paths without common generators** have only zero in common in each path to which both are
carried. -/
def SurfaceTheory.HasApartParts {f : Flavour} (T : SurfaceTheory f SignedGroup.{0}) : Prop :=
  ∀ ⦃P Q : PointedDiagram⦄ (m : Fin P.k) (m' : Fin Q.k) ⦃κ : H1 P.Surface⦄ ⦃κ' : H1 Q.Surface⦄
    ⦃Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface⦄ ⦃S S₁ : TupleSystem P⦄ ⦃a b : CircleFamily P⦄
    ⦃ha : IsDiagramFamily P a⦄ ⦃hb : IsDiagramFamily P b⦄ ⦃hx : CurveFamily.Crosses a b⦄
    ⦃Z Z₁ : MarkedSurface P.Surface⦄ ⦃r : CirclePath S ha hb hx Z⦄ ⦃r₁ : CirclePath S₁ ha hb hx Z₁⦄
    ⦃S' : TupleSystem Q⦄ ⦃a' b' : CircleFamily Q⦄ ⦃ha' : IsDiagramFamily Q a'⦄
    ⦃hb' : IsDiagramFamily Q b'⦄ ⦃hx' : CurveFamily.Crosses a' b'⦄ ⦃Z' : MarkedSurface Q.Surface⦄
    ⦃r' : CirclePath S' ha' hb' hx' Z'⦄ (h : IsCarried Φ r r') (h₁ : IsCarried Φ r₁ r')
    (hκ : AgreeOn Φ (circleSpan a ⊓ circleSpan b) κ κ'),
    (∀ x : (withCircles ha hb hx).Generator, x.1 ∈ S a b → x.1 ∉ S₁ a b) →
      ∀ ⦃A : SignedGroup.{0}⦄ ⦃z : A ⟶ (T.on P m κ).obj r⦄ ⦃z₁ : A ⟶ (T.on P m κ).obj r₁⦄,
        z ≫ T.carry m m' h hκ = z₁ ≫ T.carry m m' h₁ hκ → ∃ h₀, z = SignedGroup.homMk 0 h₀

variable {X : BasedThreeManifold} {s t : X.SpinClass} {F : BasedSurface} {P : SignedPair F}
  {T : SurfaceTheory .hat SignedGroup.{0}} (B : SurfaceNecks T) (hT : T.HasApartParts)
  (G : OwnGroups T s) (G' : OwnGroups T t) {n : FloerVertex X .hat s}
  {ht : n.diagram.IsAdmissibleFor .hat t} {o o' : n.diagram.Orientations} (ho : IsAbsoluteFor s o)
  (ho' : IsAbsoluteFor t o') {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  (h : IsUnsignedPair s n.diagram d P) (h' : IsUnsignedPair t n.diagram d P) (hst : s ≠ t)
include hT hst

/-- **Elements of two structures** of one diagram that have one reading are zero. -/
theorem eq_zero_of_point_eq {x : integralGroup n o} {y : integralGroup (withClass n ht) o'}
    (hxy : (G.plainReading B).point ho h x =
      (G'.plainReading B).point (n := withClass n ht) ho' h' y) : x = 0 := by
  by_cases hne : (n.diagram.spinGenerators s).Nonempty
  swap
  · have := (isZero_officialGroup hne o).eq_of_tgt (SignedGroup.point x) (SignedGroup.point 0)
    simpa [eq_comm] using SignedGroup.point_eq_iff.1 this
  have hd : 0 < n.diagram.genus + 1 - 1 := h.genus_pos
  set E := AnalyticBridge.pointed n.diagram hd
  have he : F.IsReadOn (E.w (0 : Fin 1)) d := h.isReadOn
  obtain ⟨w, hw⟩ := h.exists_isReadVertex (E := E) rfl he hne
  have hw' := isReadVertex_of_marking (n := withClass n ht) rfl h'.toIsDiagramPair hw.marking
    hw.path
  have hv := isCarried_ownPath hd rfl hw
  have hv' := isCarried_ownPath (n := withClass n ht) hd rfl hw'
  have hκ : P.IsSignClass (D := E) d 0 := ⟨0, h.sign_eq, map_zero _⟩
  have h₀ : AgreeOn (P := E) (Q := E) (d.trans d.symm)
      (circleSpan E.lower ⊓ circleSpan E.upper) 0 0 := fun l _ => by
    rw [map_zero, map_zero, map_zero]
  have e := G.iso_comp_carry_comp_circleHom rfl he B ho h hκ (v := w) hv (h₀ := h₀)
  have e' := G'.iso_comp_carry_comp_circleHom (n := withClass n ht) rfl he B ho' h' hκ (v := w) hv'
    (h₀ := h₀)
  have := B.isIso_circleHom rfl he hκ w
  rw [PlainReading.point, PlainReading.point, ← e, ← e'] at hxy
  obtain ⟨h₁, e₁⟩ := hT 0 0 hv hv' h₀ (fun x hx hx' => hst
    ((SpinClass.existsUnique_mem_spinGenerators n.diagram x).unique hx hx'))
      (z := SignedGroup.point x ≫ (G.iso ho hd).hom)
      (z₁ := SignedGroup.point y ≫ (G'.iso (n := withClass n ht) ho' hd).hom)
      ((cancel_mono (B.circleHom rfl he hκ w)).1 (((Category.assoc _ _ _).trans
        (Category.assoc _ _ _)).trans (hxy.trans ((Category.assoc _ _ _).trans
          (Category.assoc _ _ _)).symm)))
  obtain ⟨f, hf, h₂⟩ := SignedGroup.exists_homMk (G.iso ho hd).hom
  have h₃ : ∀ k : ℤ, zmultiplesHom (integralGroup n o) 0 k = 0 := by simp
  have e₂ : SignedGroup.point x = SignedGroup.point 0 := (cancel_mono (G.iso ho hd).hom).1 <|
    e₁.trans <| h₂ ▸ SignedGroup.homMk_eq_iff.2
      ⟨1, Submonoid.one_mem _, fun k => (congrArg f (h₃ k)).trans (map_zero f)⟩
  simpa [eq_comm] using SignedGroup.point_eq_iff.1 e₂

end RefinedNotions.SignedNaturality
