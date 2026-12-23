/-
Framed flat bundles over the quotients of the unit quaternions.
-/
import Canon.Gauge.FramedFlatBundle
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.Acyclic
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.FlatBundle
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.HolonomyMap
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.QuotientManifold

/-!
# Framed flat bundles over the quotients of the unit quaternions

For a finite subgroup `Γ` and a smooth map `u` that is multiplicative from `Γ`, the trivial bundle
over the quotient has a flat connection with holonomy `u`.

* `StatementNotions.Berger.flatBundle`, with its parallel lift `StatementNotions.Berger.parallelLift`.
* `StatementNotions.Berger.isAcyclic_flatBundle`: it is acyclic if `u` fixes no vector.
-/

open Metric Module Set Gauge
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

variable (Γ : Subgroup S3) [Finite Γ] {u : S3 → S3} (hu : IsHolonomyMap Γ u)

attribute [local instance] totalCharts isManifold_total

/-- The quotient has a flat connection with the given holonomy. -/
theorem exists_isDevelopment_quotient :
    ∃ Θ : (PrincipalBundle.trivial (quotientManifold Γ).carrier S3).flatConnections (𝓡 3) (𝓡 6)
        (isSmooth_total _), IsDevelopment Θ Γ u (toQuotient Γ) fun x =>
          totalCover hu.contMDiff (toQuotient Γ) ((x, 1) : S3 × S3) :=
  exists_isDevelopment (isLocalDiffeomorph_toQuotient Γ) (surjective_toQuotient Γ)
    (toQuotient_eq_iff Γ) hu.contMDiff hu.map_mul

/-- **The framed flat bundle** with holonomy `u`. -/
def flatBundle : FramedFlatBundle (𝓡 3) S3 where
  manifold := quotientManifold Γ
  framing := quotientFraming Γ
  isLocalFrameOn_framing := isLocalFrameOn_quotientFraming Γ
  dim := 6
  bundle := PrincipalBundle.trivial (quotientManifold Γ).carrier S3
  isSmooth := isSmooth_total _
  form := (exists_isDevelopment_quotient Γ hu).choose.1
  mem_connections := (exists_isDevelopment_quotient Γ hu).choose.2.1
  isFlat := (exists_isDevelopment_quotient Γ hu).choose.2.2

/-- The parallel lift of the sphere. -/
def parallelLift (x : S3) : (flatBundle Γ hu).bundle.E :=
  totalCover hu.contMDiff (toQuotient Γ) ((x, 1) : S3 × S3)

/-- The bundle is developed by its parallel lift. -/
theorem isDevelopment_parallelLift :
    IsDevelopment (hP := (flatBundle Γ hu).isSmooth)
      ⟨(flatBundle Γ hu).form, (flatBundle Γ hu).mem_connections, (flatBundle Γ hu).isFlat⟩
      Γ u (toQuotient Γ) (parallelLift Γ hu) :=
  (exists_isDevelopment_quotient Γ hu).choose_spec

/-- **The bundle is acyclic** when the holonomy fixes no vector. -/
theorem isAcyclic_flatBundle (h : ∀ a, (∀ γ ∈ Γ, turn (u γ) a = a) → a = 0) :
    IsAcyclic (hP := (flatBundle Γ hu).isSmooth)
      ⟨(flatBundle Γ hu).form, (flatBundle Γ hu).mem_connections, (flatBundle Γ hu).isFlat⟩ :=
  (isDevelopment_parallelLift Γ hu).isAcyclic h

end StatementNotions.Berger

end
