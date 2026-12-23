/-
The instantons of a cobordism of singular instanton homology in the two settings.
-/
import Canon.Lemmas.RefinedNotions.SobolevInstantons.Decay
import Canon.Lemmas.RefinedNotions.SobolevInstantons.GaugeRelation
import Canon.Lemmas.RefinedNotions.SobolevInstantons.SmoothGauge
import Canon.Lemmas.RefinedNotions.SobolevInstantons.SmoothRepresentatives

/-!
# The moduli spaces of instantons of Sobolev class

Kronheimer and Mrowka define the moduli spaces of a cobordism by solutions of Sobolev class up to
gauge transformations of determinant one.  Smooth solutions with exponential decay, up to smooth
isomorphisms, give the same moduli spaces.

## Main result

* `RefinedNotions.exists_bijective_smoothModuli`: the moduli spaces agree.
-/

open scoped Manifold ContDiff
open Set InstantonWeb FarTopology.Excision

noncomputable section

namespace RefinedNotions

variable {L L' : TwistedLink} [Nonempty L.Y] [Nonempty L'.Y] {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → W}
  {right : ℝ × L'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {X : CobordismData a b left right S₄ w₄ φ₄}
  {α : MarkedConnection a.atlas univ L.curve} {β : MarkedConnection b.atlas univ L'.curve}
  {c : MarkedConnection X.atlas univ w₄}

/-- **The moduli spaces agree.**  Let `α` and `β` be critical connections on the two ends of a
cobordism without closed components, and `c` any connection that tends to them exponentially.  Each
instanton from `α` to `β` on the bundle of `c` is a solution of class `L²₅`, each solution of this
class is carried to an instanton by a gauge transformation of determinant one, and two instantons
are isomorphic if such a transformation carries one to the other. -/
theorem exists_bijective_smoothModuli (hW : ∀ x : W, ¬IsCompact (connectedComponent x))
    (hα : α.form ∈ criticalForms a.metric a.perturbation α.spin)
    (hβ : β.form ∈ criticalForms b.metric b.perturbation β.spin)
    (hc : Supplements.IsBetween X.leftEnd X.rightEnd α β c) :
    ∃ f : SmoothModuli X α β c → SobolevModuli X α β c, Function.Bijective f ∧
      ∀ B, ∃ h, f (Quot.mk _ B) = Quot.mk _ ⟨B.1, h⟩ := by
  have h (B : {B // X.IsInstanton α β (c.withForm B)}) : IsSobolevInstanton X α β c B.1 :=
    isSobolevInstanton_of_isInstanton hc B.2
  have he := (equivalence_isGaugeBetween (c := c)).comap
    (Subtype.val : {B // IsSobolevInstanton X α β c B} → FrameOneForm X.atlas)
  refine ⟨Quot.map (fun B => ⟨B.1, h B⟩) fun B B' ⟨τ, hτ⟩ => ⟨τ, .of_isIso hτ⟩, ⟨?_, ?_⟩,
    fun B => ⟨h B, rfl⟩⟩
  · rintro ⟨B⟩ ⟨B'⟩ hB
    obtain ⟨τ, hτ⟩ := he.eqvGen_iff.1 (Quot.eqvGen_exact hB)
    exact Quot.sound ⟨τ, hτ.isIso⟩
  · rintro ⟨B, hB⟩
    obtain ⟨C, hC, hBC⟩ := hB.exists_isInstanton hW hα hβ hc
    exact ⟨Quot.mk _ ⟨C, hC⟩, (Quot.sound hBC).symm⟩

end RefinedNotions

end
