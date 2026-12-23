/-
The refined values of a manifold as quotients by the values of the unknots.
-/
import Canon.Lemmas.Checks.BottomTangle.Proofs.LinkClosure
import Canon.Lemmas.Checks.ReshetikhinTuraev.Normalisation
import Canon.Lemmas.ReshetikhinTuraev.Proofs.LinkDiagramValue

/-!
# Refined values and the unknots

A framed link has one evaluation at most, with its components coloured by parts of the Kirby colour.
In a modular category the two Gauss sums are the evaluations of the unknots with framings `1` and
`-1` coloured by the whole Kirby colour. So the refined values of a manifold are the evaluations of
a surgery link divided by powers of those of the unknots.

## Main results

* `ReshetikhinTuraev.IsGradedEvaluation.unique`
* `ReshetikhinTuraev.isGradedEvaluation_unknot_iff`: the two unknots.
* `ReshetikhinTuraev.isStabilisedValue_iff_div_unknots`: the values of a manifold.
* `ReshetikhinTuraev.isStabilisedSpinValue_iff_div_unknots`,
  `ReshetikhinTuraev.isSpinRefinedValue_iff_div_unknots`: the values of a manifold with a
  generalised spin structure.
* `ReshetikhinTuraev.isCohomologyRefinedValue_iff_div_unknots`: those of a manifold with a class.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat HandleCalculus
open scoped Manifold ContDiff

namespace ReshetikhinTuraev

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A framed link coloured by parts of the Kirby colour has one evaluation at most. -/
theorem IsGradedEvaluation.unique (hθ : IsRibbon θ)
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) {G : Type*} {deg : SimpleClass C → G}
    {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {d : Fin m → G} {z z' : k} (h : IsGradedEvaluation k θ deg L d z)
    (h' : IsGradedEvaluation k θ deg L d z') : z = z' := by
  obtain ⟨-, -, -, -, -, -, _, _, -⟩ := id h
  obtain ⟨F, a, hF⟩ := exists_spatialModel L
  obtain ⟨T, hT⟩ := Checks.BottomTangle.exists_isNumberedDiagram (F.reverseComponents fun _ => true)
  exact ((isGradedEvaluation_iff_eq_colourEvaluation hθ h1 hF hT deg d z).1 h).trans
    ((isGradedEvaluation_iff_eq_colourEvaluation hθ h1 hF hT deg d z').1 h').symm

variable [IsAlgClosed k] [Fintype (SimpleClass C)]
  [Limits.HasBiproduct fun a : SimpleClass C => a.out] (hθ : IsModular k θ)
include hθ

open Knot in
/-- **The unknots**: in a modular category the unknots with framings `1` and `-1`, coloured by the
whole Kirby colour, have the two Gauss sums as their only evaluations. -/
theorem isGradedEvaluation_unknot_iff (z : k) :
    (IsGradedEvaluation k θ (fun _ => ()) ⟨unknot.toSphere, fun _ => 1⟩ (fun _ => ()) z ↔
      z = gaussSum k θ 1) ∧
    (IsGradedEvaluation k θ (fun _ => ()) ⟨unknot.toSphere, fun _ => -1⟩ (fun _ => ()) z ↔
      z = gaussSum k θ (-1)) := by
  obtain ⟨h₁, h₂⟩ := Checks.ReshetikhinTuraev.kirbySum_kinks hθ
  have hc {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
      braidClosureValue.gradedKirbySum k θ (fun a : SimpleClass C => a.out) (fun _ => ()) w
        (fun _ => ()) = braidClosureValue.kirbySum k θ (fun a : SimpleClass C => a.out) w :=
    Finset.sum_congr rfl fun _ _ => if_pos fun _ => rfl
  have h₁' : IsGradedEvaluation k θ (fun _ => ()) ⟨unknot.toSphere, fun _ => 1⟩ (fun _ => ())
      (gaussSum k θ 1) := ⟨2, _, _, fun _ => (), Braid.isFramedClosure_pos_kink, fun _ => rfl,
    inferInstance, inferInstance, h₁.symm.trans (hc _).symm⟩
  have h₂' : IsGradedEvaluation k θ (fun _ => ()) ⟨unknot.toSphere, fun _ => -1⟩ (fun _ => ())
      (gaussSum k θ (-1)) := ⟨2, _, _, fun _ => (), Braid.isFramedClosure_neg_kink, fun _ => rfl,
    inferInstance, inferInstance, h₂.symm.trans (hc _).symm⟩
  have h1 := hθ.1.1.unit_end
  exact ⟨⟨fun h => h.unique hθ.1.2 h1 h₁', fun h => h ▸ h₁'⟩,
    ⟨fun h => h.unique hθ.1.2 h1 h₂', fun h => h ▸ h₂'⟩⟩

open Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {G : Type*} [CommGroup G]
  (deg : SimpleClass C → G) {u₁ u₂ : k}
  (h₁ : IsGradedEvaluation k θ (fun _ => ()) ⟨unknot.toSphere, fun _ => 1⟩ (fun _ => ()) u₁)
  (h₂ : IsGradedEvaluation k θ (fun _ => ()) ⟨unknot.toSphere, fun _ => -1⟩ (fun _ => ()) u₂)
include h₁ h₂

/-- **Values of a 3-manifold**: let `u₁` and `u₂` be the evaluations of the unknots with framings
`1` and `-1`, coloured by the Kirby colour. The values `IsStabilisedValue` are those of the surgery
links, with every component in the Kirby colour, divided by `u₁ ^ b₁ * u₂ ^ b₂` for the numbers of
positive and negative eigenvalues of the linking matrix. -/
theorem isStabilisedValue_iff_div_unknots (z : k) : IsStabilisedValue k θ o z ↔
    ∃ (m : ℕ) (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (F : k), Kirby.IsSurgery L M o ∧ IsGradedEvaluation k θ (fun _ => ()) L (fun _ => ()) F ∧
        z = F / (u₁ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
          u₂ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  obtain rfl := (isGradedEvaluation_unknot_iff hθ u₁).1.1 h₁
  obtain rfl := (isGradedEvaluation_unknot_iff hθ u₂).2.1 h₂
  rfl

/-- **Values of generalised spin structures**: let `u₁` and `u₂` be the evaluations of the unknots
with framings `1` and `-1`, coloured by the Kirby colour. The values `IsStabilisedSpinValue` of a
3-manifold with a generalised spin structure `σ` are those of the surgery links, coloured by the
parts of the Kirby colour of the degrees `d i` that `σ` has on the meridians, divided by
`u₁ ^ b₁ * u₂ ^ b₂` for the numbers of positive and negative eigenvalues of the linking matrix. -/
theorem isStabilisedSpinValue_iff_div_unknots [ConnectedSpace M]
    {p₀ : Manifold.OrientedFrameBundle o} {c : G} (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (z : k) : IsStabilisedSpinValue k θ deg σ z ↔
      ∃ (m : ℕ) (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (d : Fin m → G)
        (F : k), Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, σ.IsMeridianValue g T i (d i)) ∧
          IsGradedEvaluation k θ deg L d F ∧
          z = F / (u₁ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
            u₂ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  obtain rfl := (isGradedEvaluation_unknot_iff hθ u₁).1.1 h₁
  obtain rfl := (isGradedEvaluation_unknot_iff hθ u₂).2.1 h₂
  rfl

/-- The values `IsSpinRefinedValue` for the scalar `1` are the same quotients. -/
theorem isSpinRefinedValue_iff_div_unknots [ConnectedSpace M]
    {p₀ : Manifold.OrientedFrameBundle o} {c : G} (σ : Manifold.GeneralisedSpinStructure o p₀ c)
    (z : k) : IsSpinRefinedValue k θ deg 1 σ z ↔
      ∃ (m : ℕ) (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (d : Fin m → G)
        (F : k), Kirby.IsSurgeryExterior L T M o g ∧ (∀ i, σ.IsMeridianValue g T i (d i)) ∧
          IsGradedEvaluation k θ deg L d F ∧
          z = F / (u₁ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
            u₂ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  rw [← isStabilisedSpinValue_iff_div_unknots hθ deg h₁ h₂ σ z]
  simp only [IsSpinRefinedValue, normalisedEvaluation, one_zpow, mul_one]
  rfl

/-- **Values of classes in the first cohomology**: for the scalar `1` the values
`IsCohomologyRefinedValue` of a 3-manifold with a class `h` are those of the surgery links, coloured
by the parts of the Kirby colour of the degrees `d i` that `h` has on the meridians, divided by
`u₁ ^ b₁ * u₂ ^ b₂` as for generalised spin structures. -/
theorem isCohomologyRefinedValue_iff_div_unknots {x₀ : M} (h : FundamentalGroup M x₀ →* G) (z : k) :
    IsCohomologyRefinedValue k θ deg 1 o h z ↔
      ∃ (m : ℕ) (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
        (T : Tube L.toLink) (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (d : Fin m → G)
        (F : k), Kirby.IsSurgeryExterior L T M o g ∧
          (∀ i, Kirby.IsMeridianClassValue h g T i (d i)) ∧ IsGradedEvaluation k θ deg L d F ∧
          z = F / (u₁ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
            u₂ ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia) := by
  obtain rfl := (isGradedEvaluation_unknot_iff hθ u₁).1.1 h₁
  obtain rfl := (isGradedEvaluation_unknot_iff hθ u₂).2.1 h₂
  simp only [IsCohomologyRefinedValue, normalisedEvaluation, one_zpow, mul_one]
  rfl

end ReshetikhinTuraev
