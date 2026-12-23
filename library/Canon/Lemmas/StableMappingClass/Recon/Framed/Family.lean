/-
Holomorphic families of smooth curves over a ball, with their data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.Isomorphism

/-!
# Ball families and convergence of maps between their fibres

A ball family keeps the data whose existence `StableNodalCurve.IsBallFamily` asserts.  Maps
between fibres of two ball families tend to a map of two fixed fibres when in the total spaces
they carry points near a point of the first fixed fibre to points near its image.

## Main definitions

* `StableMappingClass.Recon.BallFamilyData g n d`: a family with its data.
* `StableMappingClass.Recon.TendsToMap`: convergence of maps between fibres.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- The unit ball of `ℂ^d`, the base of a ball family. -/
abbrev BallBase (d : ℕ) : Type :=
  ball (0 : Fin d → ℂ) 1

/-- The centre of the base. -/
abbrev ballCentre (d : ℕ) : BallBase d :=
  ⟨0, mem_ball_self one_pos⟩

/-- A holomorphic family of smooth curves over the unit ball of `ℂ^d`, with its data. -/
structure BallFamilyData (g n d : ℕ) where
  /-- The curves. -/
  curve : BallBase d → StableNodalCurve g n
  nodes_eq : ∀ b, (curve b).nodes = 0
  /-- The total space. -/
  total : Type
  [topologicalSpace : TopologicalSpace total]
  [t2Space : T2Space total]
  [chartedSpace : ChartedSpace (Fin (d + 1) → ℂ) total]
  [isManifold : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω total]
  /-- The projection. -/
  proj : total → Fin d → ℂ
  /-- The sections. -/
  sect : Fin n → (Fin d → ℂ) → total
  /-- The fibres. -/
  incl : ∀ b, (curve b).carrier → total
  range_proj : range proj ⊆ ball 0 1
  mdifferentiable_proj : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) proj
  surjective_mfderiv :
    ∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) proj x)
  isCompact_preimage : ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ ball 0 1 →
    IsCompact (proj ⁻¹' K)
  isSection_sect : ∀ j,
    MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (sect j) (ball 0 1) ∧
      ∀ b ∈ ball (0 : Fin d → ℂ) 1, proj (sect j b) = b
  isFibre_incl : ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (incl b) ∧ Injective (incl b) ∧
    (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (incl b) x)) ∧
    range (incl b) = proj ⁻¹' {(b : Fin d → ℂ)} ∧ ∀ j, incl b ((curve b).mark j) = sect j b

namespace BallFamilyData

variable {g n d : ℕ}

instance (B : BallFamilyData g n d) : TopologicalSpace B.total :=
  B.topologicalSpace

instance (B : BallFamilyData g n d) : T2Space B.total :=
  B.t2Space

instance (B : BallFamilyData g n d) : ChartedSpace (Fin (d + 1) → ℂ) B.total :=
  B.chartedSpace

instance (B : BallFamilyData g n d) : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω B.total :=
  B.isManifold

/-- The curves of a family with data are a ball family. -/
theorem isBallFamily (B : BallFamilyData g n d) : StableNodalCurve.IsBallFamily d B.curve :=
  ⟨B.nodes_eq, B.total, inferInstance, inferInstance, inferInstance, inferInstance, B.proj, B.sect,
    B.incl, B.range_proj, B.mdifferentiable_proj, B.surjective_mfderiv, B.isCompact_preimage,
    B.isSection_sect, B.isFibre_incl⟩

/-- Every ball family has data. -/
theorem exists_of_isBallFamily {C : BallBase d → StableNodalCurve g n}
    (h : StableNodalCurve.IsBallFamily d C) : ∃ B : BallFamilyData g n d, B.curve = C := by
  obtain ⟨h0, E, _, _, _, _, π, σ, i, hr, hπ, hs, hK, hσ, hi⟩ := h
  exact ⟨⟨C, h0, E, π, σ, i, hr, hπ, hs, hK, hσ, hi⟩, rfl⟩

/-- A fibre lies over its parameter. -/
theorem proj_incl (B : BallFamilyData g n d) (b : BallBase d) (x : (B.curve b).carrier) :
    B.proj (B.incl b x) = b :=
  (B.isFibre_incl b).2.2.2.1.subset (mem_range_self x)

/-- The projection is continuous. -/
theorem continuous_proj (B : BallFamilyData g n d) : Continuous B.proj :=
  B.mdifferentiable_proj.continuous

end BallFamilyData

variable {g n d d' : ℕ}

/-- Along `l` the maps `e k` of the fibre at `b k` into that at `b' k` **tend to** the map `f` of
the fibre at `b₀` into that at `b₀'`: in the total spaces they carry the points near a point of
the fibre at `b₀` to points near its image. -/
def TendsToMap (B : BallFamilyData g n d) (B' : BallFamilyData g n d') {α : Type*} (l : Filter α)
    {b : α → BallBase d} {b' : α → BallBase d'} {b₀ : BallBase d} {b₀' : BallBase d'}
    (e : ∀ k, (B.curve (b k)).carrier → (B'.curve (b' k)).carrier)
    (f : (B.curve b₀).carrier → (B'.curve b₀').carrier) : Prop :=
  ∀ x, ∀ V ∈ 𝓝 (B'.incl b₀' (f x)), ∃ N ∈ 𝓝 (B.incl b₀ x), ∀ᶠ k in l,
    ∀ y, B.incl (b k) y ∈ N → B'.incl (b' k) (e k y) ∈ V

end StableMappingClass.Recon
