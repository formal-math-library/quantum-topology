/-
A set which is two-coloured by the sign of a function meets every curve an even number of times.
-/
import Canon.Surface.Even
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.CurveFlat
import Canon.Lemmas.Surface.FinitePosition.Transverse
import Canon.Lemmas.Surface.TouchingPoint
import Canon.Lemmas.Topology.CircleSignChanges

/-!
# Even intersection numbers from a two-colouring

Let `α` be a subset of a Hausdorff space which is locally a line and is the zero set of a
continuous real function `σ` taking both signs near every point of `α`: the sign of `σ` colours
the complement of `α` with two colours which change across `α`.  Then the geometric intersection
number of `α` with a simple closed curve `β` is even as soon as it is finite.  Indeed a copy of
`β` which meets `α` in the least number of points crosses `α` at each of them, and the sign of
`σ` along the curve, which flips at every crossing, is the same after one turn.

In a space with planar charts every simple closed curve is locally a line, and two compact
locally flat sets have finite geometric intersection number.  So there a compact two-coloured
locally flat set has even intersection number with every simple closed curve, and a two-coloured
multicurve is an even diagram.

## Main results

* `Surface.exists_even_geometricIntersection_of_ne_top`: the geometric intersection number of a
  two-coloured locally flat set with a simple closed curve is even if it is finite.
* `Surface.IsMulticurve.geometricIntersection_ne_top`: a multicurve and a simple closed curve of
  a Hausdorff space with planar charts have finite geometric intersection number.
* `Surface.exists_even_geometricIntersection`: the even intersection number, in a space with
  planar charts.
* `Surface.IsMulticurve.isEvenDiagram_of_sign`: a two-coloured multicurve is an even diagram.
-/

open Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X]

/-- **Even intersection with a two-coloured set.**  Let `α` be locally a line and the zero set
of a continuous function `σ` which takes both signs near every point of `α`.  If a simple
closed curve `β` can be moved to meet `α` in finitely many points, then the geometric
intersection number of `α` and `β` is an even natural number: a copy of `β` with the least
number of common points crosses `α` at each of them, and the sign of `σ` along it flips at
every crossing. -/
theorem exists_even_geometricIntersection_of_ne_top [T2Space X] {α β : Set X}
    (hflat : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0})
    {σ : X → ℝ} (hσ : Continuous σ) (hzero : α = σ ⁻¹' {0})
    (hsign : ∀ p ∈ α, ∀ U ∈ 𝓝 p, (∃ x ∈ U, 0 < σ x) ∧ ∃ x ∈ U, σ x < 0)
    (hβ : IsSimpleClosedCurve β) (hfin : geometricIntersection α β ≠ ⊤) :
    ∃ n : ℕ, Even n ∧ geometricIntersection α β = n := by
  -- a copy of `β` with the least number of common points, as an injective loop
  obtain ⟨β', hiso, hcard⟩ := exists_isotopic_encard_inter_eq α β
  have hgi : geometricIntersection α β' = geometricIntersection α β :=
    (geometricIntersection_congr_right α hiso).symm
  obtain ⟨h, -, -, -, h1⟩ := hiso
  have hβ' : IsSimpleClosedCurve β' := h1 ▸ hβ.image (h 1).isEmbedding
  obtain ⟨γ₀, hγ₀, rfl⟩ := hβ'
  let γ : C(Circle, X) := ⟨γ₀, hγ₀.continuous⟩
  have hγ : Function.Injective γ := hγ₀.injective
  have hfin' : (α ∩ range γ).Finite := by
    rw [← Set.encard_ne_top_iff]
    exact hcard ▸ hfin
  -- the sign of `σ` changes along the loop at every common point
  have hchange : ∀ ζ, σ (γ ζ) = 0 →
      ∀ U ∈ 𝓝 ζ, (∃ x ∈ U, 0 < σ (γ x)) ∧ ∃ x ∈ U, σ (γ x) < 0 := by
    intro ζ hζ
    have hmem : γ ζ ∈ α := by rw [hzero]; exact hζ
    exact sign_changes_of_encard_inter_eq_geometricIntersection hγ hfin' (hcard.trans hgi.symm)
      (hflat _ hmem) Filter.univ_mem hσ.continuousOn (fun x _ => by rw [hzero]; rfl)
      (hsign _ hmem)
  -- the common points are the zeros of `σ` along the loop
  have himg : γ '' {ζ | σ (γ ζ) = 0} = α ∩ range γ := by
    rw [hzero, ← image_preimage_eq_inter_range]
    rfl
  have hfinZ : {ζ : Circle | σ (γ ζ) = 0}.Finite :=
    Set.Finite.of_finite_image (himg ▸ hfin') hγ.injOn
  have heven := TorusEven.even_ncard_zeros_of_sign_changes (hσ.comp γ.continuous) hfinZ hchange
  refine ⟨(α ∩ range γ).ncard, ?_, ?_⟩
  · rw [← himg, ncard_image_of_injective _ hγ]
    exact heven
  · rw [hfin'.cast_ncard_eq]
    exact hcard.symm

/-- In a Hausdorff space with planar charts the geometric intersection number of a multicurve
and a simple closed curve is finite, however wild the two curves are. -/
theorem IsMulticurve.geometricIntersection_ne_top [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {α β : Set X}
    (hα : IsMulticurve α) (hβ : IsSimpleClosedCurve β) : geometricIntersection α β ≠ ⊤ :=
  Surface.geometricIntersection_ne_top hα.isCompact (fun _ hp => hα.planarAt hX hp) hβ.isCompact
    fun _ hp => hβ.planarAt hX hp

/-- **Even intersection with a two-coloured set.**  In a Hausdorff space with planar charts let
`α` be compact, locally a line, and the zero set of a continuous function `σ` which takes both
signs near every point of `α`.  Then the geometric intersection number of `α` with every simple
closed curve is an even natural number. -/
theorem exists_even_geometricIntersection [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {α β : Set X}
    (hα : IsCompact α) (hflat : ∀ p ∈ α, MarkedSurface.PlanarAt α p {z | z.im = 0})
    {σ : X → ℝ} (hσ : Continuous σ) (hzero : α = σ ⁻¹' {0})
    (hsign : ∀ p ∈ α, ∀ U ∈ 𝓝 p, (∃ x ∈ U, 0 < σ x) ∧ ∃ x ∈ U, σ x < 0)
    (hβ : IsSimpleClosedCurve β) :
    ∃ n : ℕ, Even n ∧ geometricIntersection α β = n :=
  exists_even_geometricIntersection_of_ne_top hflat hσ hzero hsign hβ
    (Surface.geometricIntersection_ne_top hα hflat hβ.isCompact fun _ hp => hβ.planarAt hX hp)

/-- **A two-coloured multicurve is an even diagram.**  In a Hausdorff space with planar charts,
a multicurve which is the zero set of a continuous function taking both signs near each of its
points has even geometric intersection number with every simple closed curve. -/
theorem IsMulticurve.isEvenDiagram_of_sign [T2Space X]
    (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph X ℂ, x ∈ e.source) {α : Set X}
    (hα : IsMulticurve α) {σ : X → ℝ} (hσ : Continuous σ) (hzero : α = σ ⁻¹' {0})
    (hsign : ∀ p ∈ α, ∀ U ∈ 𝓝 p, (∃ x ∈ U, 0 < σ x) ∧ ∃ x ∈ U, σ x < 0) :
    IsEvenDiagram α :=
  ⟨hα, fun _ hβ => exists_even_geometricIntersection hX hα.isCompact
    (fun _ hp => hα.planarAt hX hp) hσ hzero hsign hβ⟩

end Surface
