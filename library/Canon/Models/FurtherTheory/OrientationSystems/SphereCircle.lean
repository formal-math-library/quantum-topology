/-
The two classes of systems of orientations on a diagram of `S² × S¹`.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Difference
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleDiagram
import Canon.Models.FurtherTheory.OrientationSystems.SphereCircleMaps

/-!
# Systems of orientations on `S² × S¹`

On the diagram of genus one of `S² × S¹` with two crossings the difference of the bigons is dual to
the projection to the circle.  So two systems of orientations have exactly one difference, every
homomorphism of the maps to the circle is a difference, and there are two classes of systems.  The
basepoint may be any point off the curves, also one inside a bigon, where only the constant class
avoids it.

## Main results

* `FurtherTheory.OrientationSystems.SphereCircle.existsUnique_hasOrientationDifference`
* `FurtherTheory.OrientationSystems.SphereCircle.exists_hasOrientationDifference`
* `FurtherTheory.OrientationSystems.SphereCircle.areEquivalent_iff`
* `FurtherTheory.OrientationSystems.SphereCircle.card_quot_areEquivalent`
-/

open scoped Manifold ContDiff Topology Real
open Set hiding inclusion
open Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer.SphereCircleModel (Space)
open SphereCircleFinger (bigons offCircles inclusion)

noncomputable section

namespace FurtherTheory.OrientationSystems.SphereCircle

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

variable {z : AngleTorus} {hz : inclusion z ∈ offCircles} {or or₂ : (diagram hz).Orientations}
  {G : Set (diagram hz).Generator}

/-- **The difference of two systems**: its value at a map is the power, by the degree on a fibre, of
their ratio over a class whose domain is the difference of the bigons up to a constant. -/
theorem hasOrientationDifference_iff {x : (diagram hz).Generator} (hx : x ∈ G)
    {φ : DiskClass (diagram hz) x x} {c : ℤ} (hφ : IsDomain (range ∘ (diagram hz).lower)
      (range ∘ (diagram hz).upper) φ fun p => domain hz p + c) {δ : C(Space, Circle) →* ℤˣ} :
    AnalyticDiagram.HasOrientationDifference or or₂ G δ ↔
      ∀ θ, δ θ = ratio or or₂ φ ^ Circle.degree (θ.comp fibre) := by
  rw [OrientationSystems.hasOrientationDifference_iff (genus_pos hz), (inclusion_comp_curves hz).1,
    (inclusion_comp_curves hz).2]
  refine ⟨fun h θ => ?_, fun h y _ ψ P θ _ hψ hP => ?_⟩
  · set m := Circle.degree (θ.comp fibre)
    obtain ⟨ψ, k, hc, hψ⟩ := exists_class_of_isPeriodicDomain (genus_pos hz) x (isPeriodic_mul hz m)
    rw [← h x hx ψ (fun y => m * (bigons y - bigons (inclusion z)) + k) θ hc hψ
        (isDual_iff.2 ⟨k - m * bigons (inclusion z), fun y _ => by ring⟩),
      ratio_eq_prod (genus_pos hz) (isPeriodicBasis hz) (φ := fun _ => φ) (c := fun _ => c)
        (fun _ => hφ) (m := fun _ => m) (k := k) (by simpa only [Fin.sum_univ_one] using hψ),
      Fin.prod_univ_one]
  · obtain ⟨a, ha⟩ := isDual_iff.1 hP
    obtain ⟨φ', c', -, hφ'⟩ :=
      exists_class_of_isPeriodicDomain (genus_pos hz) y ((isPeriodicBasis hz).1 0)
    rw [h θ, ← ratio_eq_of_isDomain (genus_pos hz)
        ((nonempty_generator_and_diskClass hz).2 y x).some hφ' hφ (c := c' - c) fun p _ => by ring,
      ratio_eq_prod (genus_pos hz) (isPeriodicBasis hz) (φ := fun _ => φ') (c := fun _ => c')
        (fun _ => hφ') (m := fun _ => Circle.degree (θ.comp fibre))
        (k := a + Circle.degree (θ.comp fibre) * bigons (inclusion z)) fun p hp n => ?_,
      Fin.prod_univ_one]
    refine (hψ p hp n).trans (Eq.congr_right ?_)
    show P (inclusion p) = ∑ i : Fin 1, Circle.degree (θ.comp fibre) * domain hz p +
      (a + Circle.degree (θ.comp fibre) * bigons (inclusion z))
    rw [ha _ (offCircles_eq_image hz ▸ mem_image_of_mem _ hp), Fin.sum_univ_one, domain]
    ring

/-- **Two systems have exactly one difference.** -/
theorem existsUnique_hasOrientationDifference (hG : G.Nonempty)
    (or or₂ : (diagram hz).Orientations) :
    ∃! δ, AnalyticDiagram.HasOrientationDifference or or₂ G δ := by
  obtain ⟨x, hx⟩ := hG
  obtain ⟨φ, c, -, hφ⟩ :=
    exists_class_of_isPeriodicDomain (genus_pos hz) x ((isPeriodicBasis hz).1 0)
  exact ⟨signHom (ratio or or₂ φ), (hasOrientationDifference_iff hx hφ).2 fun _ => rfl,
    fun δ h => MonoidHom.ext ((hasOrientationDifference_iff hx hφ).1 h)⟩

/-- **Every homomorphism is the difference from a given system.** -/
theorem exists_hasOrientationDifference (or : (diagram hz).Orientations)
    (G : Set (diagram hz).Generator) (δ : C(Space, Circle) →* ℤˣ) :
    ∃ or₂, AnalyticDiagram.HasOrientationDifference or or₂ G δ := by
  obtain ⟨or₂, h⟩ := exists_orientations_of_basis (genus_pos hz) (isPeriodicBasis hz) or
    fun _ => δ projection
  refine ⟨or₂, fun x hx => ?_⟩
  obtain ⟨φ, c, -, hφ⟩ :=
    exists_class_of_isPeriodicDomain (genus_pos hz) x ((isPeriodicBasis hz).1 0)
  refine (hasOrientationDifference_iff hx hφ).2 (fun θ => ?_) x hx
  rw [h φ 0 c hφ, eq_signHom δ, signHom_projection]
  rfl

/-- **Equivalent systems are those with difference one.** -/
theorem areEquivalent_iff (hG : G.Nonempty) : (diagram hz).AreEquivalent or or₂ G ↔
    AnalyticDiagram.HasOrientationDifference or or₂ G 1 := by
  obtain ⟨x, hx⟩ := hG
  obtain ⟨φ, c, -, hφ⟩ :=
    exists_class_of_isPeriodicDomain (genus_pos hz) x ((isPeriodicBasis hz).1 0)
  rw [areEquivalent_iff_of_basis (genus_pos hz) (isPeriodicBasis hz) hx
      (fun y _ => (nonempty_generator_and_diskClass hz).2 x y) (φ := fun _ => φ) (c := fun _ => c)
      fun _ => hφ, hasOrientationDifference_iff hx hφ]
  refine ⟨fun h θ => by rw [h 0, one_zpow, MonoidHom.one_apply], fun h _ => ?_⟩
  have := h projection
  rw [MonoidHom.one_apply] at this
  exact (signHom_projection (ratio or or₂ φ)).symm.trans this.symm

/-- **There are two classes of systems.** -/
theorem card_quot_areEquivalent (hG : G.Nonempty) :
    Nat.card (Quot fun or or₂ : (diagram hz).Orientations => (diagram hz).AreEquivalent or or₂ G) =
      2 :=
  OrientationSystems.card_quot_areEquivalent (genus_pos hz) (isPeriodicBasis hz) hG
    fun x _ y _ => (nonempty_generator_and_diskClass hz).2 x y

/-- **Systems that are not equivalent**: their difference is `-1` at the projection. -/
theorem exists_not_areEquivalent (hG : G.Nonempty) (or : (diagram hz).Orientations) :
    ∃ or₂, AnalyticDiagram.HasOrientationDifference or or₂ G (signHom (-1)) ∧
      ¬ (diagram hz).AreEquivalent or or₂ G := by
  obtain ⟨or₂, h⟩ := exists_hasOrientationDifference or G (signHom (-1))
  refine ⟨or₂, h, fun he => ?_⟩
  have e := (existsUnique_hasOrientationDifference hG or or₂).unique h ((areEquivalent_iff hG).1 he)
  have := signHom_projection (-1)
  rw [e] at this
  exact absurd this (by decide)

end FurtherTheory.OrientationSystems.SphereCircle
