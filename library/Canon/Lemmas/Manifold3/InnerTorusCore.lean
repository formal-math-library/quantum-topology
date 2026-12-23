/-
The torus of radius 1/2 together with the core circle of the solid torus.
-/
import Canon.Manifold3.Incompressible
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.InnerTorus
import Canon.Lemmas.Manifold3.LoopContractible
import Canon.Lemmas.Surface.ContractibleCurveDisc
import Canon.Lemmas.Surface.CurveSchoenflies

/-!
# The torus of radius `1 / 2` with the core circle

In the solid torus `D² × S¹` the torus of radius `1 / 2` is compressed by a meridian disc.  Every
such disc crosses the core circle, so the union of the torus and the core satisfies the loop
condition: a disc that meets the union exactly in its boundary circle has its boundary on the
torus and misses the core, and the radial projection pushes it into the torus.

## Main statements

* `Surface.boundsDisk_range_of_forall_mem`: a curve of a subset `S` that is filled by a singular
  disc inside a part `A` of `S` bounds a disc in `S`, if the contractible curves of `A` bound
  discs.
* `Manifold3.InnerTorus.coreHomeomorph`: the core circle is a circle.
* `Manifold3.InnerTorus.boundsDisk_of_isContractibleCurve_union_core`: the contractible curves of
  the torus with the core bound discs.
* `Manifold3.InnerTorus.isLoopContractible_union_core`,
  `Manifold3.InnerTorus.isLoopIncompressible_union_core`: the loop condition for the torus with
  the core, in its homotopy form and as it is.
-/

open Topology

namespace Surface

/-- Let `A ⊆ S` be subsets of a space, and let the contractible curves of `A` bound discs in `A`.
If an embedded circle `γ` of `S` is the boundary loop of a continuous map `G` of the closed disc
into `S` all of whose values lie in `A`, then the circle bounds a disc in `S`. -/
theorem boundsDisk_range_of_forall_mem {M : Type*} [TopologicalSpace M] {A S : Set M}
    (hAS : A ⊆ S) (hA : ∀ D : Set A, IsContractibleCurve D → BoundsDisk D)
    {γ : C(Circle, S)} (hγ : IsEmbedding γ) (G : C(Metric.closedBall (0 : ℂ) 1, S))
    (hG : ∀ u : Circle, G (Circle.toClosedBall u) = γ u) (hGA : ∀ z, (G z : M) ∈ A) :
    BoundsDisk (Set.range γ) := by
  let G' : C(Metric.closedBall (0 : ℂ) 1, A) :=
    ⟨fun z => ⟨G z, hGA z⟩, (continuous_subtype_val.comp G.continuous).subtype_mk _⟩
  have hincl : ∀ u : Circle, Set.inclusion hAS (G'.comp Circle.toClosedBall u) = γ u :=
    fun u => Subtype.ext (congrArg Subtype.val (hG u))
  have hcomp : Set.inclusion hAS ∘ (G'.comp Circle.toClosedBall) = γ := funext hincl
  have hγ' : IsEmbedding (G'.comp Circle.toClosedBall) := by
    refine IsEmbedding.of_comp (G'.comp Circle.toClosedBall).continuous
      (continuous_inclusion hAS) ?_
    rw [hcomp]
    exact hγ
  obtain ⟨f, hf, hfC⟩ := hA _ ⟨G'.comp Circle.toClosedBall, hγ', rfl,
    Circle.nullhomotopic_of_extends_closedBall G'⟩
  refine ⟨Set.inclusion hAS ∘ f, (IsEmbedding.inclusion hAS).comp hf, ?_⟩
  rw [Set.image_comp, hfC, ← Set.range_comp, hcomp]

end Surface

namespace Manifold3

namespace InnerTorus

/-- The core circle `{0} × S¹` of the solid torus is the product of the circle with a point. -/
def coreHomeomorph : core ≃ₜ Circle × ({0} : Set ℝ) where
  toFun p := (p.1.2, ⟨0, rfl⟩)
  invFun q := ⟨(⟨0, Metric.mem_closedBall_self zero_le_one⟩, q.1), rfl⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext (Eq.symm p.2)) rfl)
  right_inv q := Prod.ext rfl (Subtype.ext (Eq.symm q.2.2))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A contractible simple closed curve of the union of the torus of radius `1 / 2` and the core
circle bounds a disc there: a null-homotopy of the curve stays in the torus or in the core. -/
theorem boundsDisk_of_isContractibleCurve_union_core {C : Set ↥(innerTorus ∪ core)}
    (hC : Surface.IsContractibleCurve C) : Surface.BoundsDisk C := by
  obtain ⟨γ, hγ, rfl, hn⟩ := hC
  obtain ⟨G, hG⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hn
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  rcases forall_mem_innerTorus_or_forall_mem_core (continuous_subtype_val.comp G.continuous)
    (fun z => (G z).2) with hT | hK
  · exact Surface.boundsDisk_range_of_forall_mem Set.subset_union_left
      (fun _ hD => hD.boundsDisk_of_homeomorph homeomorphTorus fun _ hE => hE.boundsDisk_torus)
      hγ G hG hT
  · exact Surface.boundsDisk_range_of_forall_mem Set.subset_union_right
      (fun _ hD => hD.boundsDisk_of_homeomorph coreHomeomorph
        fun _ hE => hE.boundsDisk_circle_prod Set.ordConnected_singleton)
      hγ G hG hK

/-- The union of the torus of radius `1 / 2` and the core circle satisfies the loop condition in
its homotopy form: a disc that meets the union exactly in its boundary circle has its boundary
on the torus and misses the core, so the radial projection pushes it into the torus; a boundary
on the core is filled by the projection to the core. -/
theorem isLoopContractible_union_core : IsLoopContractible (innerTorus ∪ core) := by
  intro d hd hS
  have hb : ∀ u : Circle, d (Circle.toClosedBall u) ∈ innerTorus ∪ core :=
    fun u => apply_toClosedBall_mem d hS u
  have hbz : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∀ A : Set (Metric.closedBall (0 : ℂ) 1 × Circle),
        (∀ u : Circle, d (Circle.toClosedBall u) ∈ A) → d z ∈ A := by
    intro z hz A hA
    have := hA (Circle.ofNormOne z hz)
    rwa [Circle.toClosedBall_ofNormOne] at this
  rcases forall_mem_innerTorus_or_forall_mem_core
    (hd.continuous.comp Circle.toClosedBall.continuous) hb with h | h
  · -- the boundary lies on the torus: the disc misses the core, project it radially
    have h0 : ∀ z, ((d z).1 : ℂ) ≠ 0 := by
      intro z hz0
      have hz : z ∈ d ⁻¹' (innerTorus ∪ core) := Or.inr hz0
      rw [hS] at hz
      have h2 : ‖((d z).1 : ℂ)‖ = 1 / 2 := hbz z hz _ h
      rw [hz0, norm_zero] at h2
      norm_num at h2
    refine ⟨fun z => radial (d z), continuous_radial_comp hd.continuous h0, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact Or.inl (radial_mem_innerTorus (h0 z))
    · exact radial_eq_self (hbz z hz _ h)
  · -- the boundary lies on the core: project the disc to the core
    refine ⟨fun z => toCore (d z), continuous_toCore.comp hd.continuous, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact Or.inr (toCore_mem_core _)
    · exact toCore_eq_self (hbz z hz _ h)

/-- The union of the torus of radius `1 / 2` and the core circle satisfies the loop condition:
the boundary circle of a disc that meets the union exactly in that circle bounds a disc in the
torus. -/
theorem isLoopIncompressible_union_core : IsLoopIncompressible (innerTorus ∪ core) :=
  isLoopContractible_union_core.isLoopIncompressible
    fun _ hC => boundsDisk_of_isContractibleCurve_union_core hC

end InnerTorus

end Manifold3
