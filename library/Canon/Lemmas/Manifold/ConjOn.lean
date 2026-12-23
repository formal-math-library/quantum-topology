/-
A map read in a chart of part of a space and extended by the identity.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Conjugation on a part of a space

Given a chart `χ` of a part `D` of a space, with inverse `χ'`, and a self-map `T` of the chart
space, `Function.conjOn D χ χ' T` is the map which is `χ' ∘ T ∘ χ` on `D` and the identity
elsewhere.  If `T` preserves the image `V` of the chart and is inverse to `T'` there, the maps
so obtained from `T` and `T'` are inverse to each other on the whole space.  For charts of an
open part of a normed space, the map is smooth on `D`, and smooth at every point away from a
closed set off which `T` is the identity in the chart.

A pair of mutually inverse maps of a normed space which preserve an open set `U` and are smooth
at its points is a diffeomorphism of the manifold `U`
(`Manifold.diffeomorphOpensOfInverse`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Function

section Basic

variable {α β : Type*} {D : Set α} {V : Set β} {χ : α → β} {χ' : β → α} {T T' : β → β}

open Classical in
/-- The map which is `χ' ∘ T ∘ χ` on the set `D` and the identity elsewhere: the self-map `T`
of the chart space, read in the chart `χ` of `D` whose inverse is `χ'`. -/
noncomputable def conjOn (D : Set α) (χ : α → β) (χ' : β → α) (T : β → β) : α → α :=
  D.piecewise (χ' ∘ T ∘ χ) id

/-- On the part `D` the conjugated map is `χ' ∘ T ∘ χ`. -/
theorem conjOn_of_mem {q : α} (h : q ∈ D) : conjOn D χ χ' T q = χ' (T (χ q)) := by
  classical exact Set.piecewise_eq_of_mem D _ _ h

/-- Off the part `D` the conjugated map is the identity. -/
theorem conjOn_of_notMem {q : α} (h : q ∉ D) : conjOn D χ χ' T q = q := by
  classical exact Set.piecewise_eq_of_notMem D _ _ h

/-- The conjugated map preserves the part `D` and its complement. -/
theorem conjOn_mem_iff (hχ : MapsTo χ D V) (hχ' : MapsTo χ' V D) (hT : MapsTo T V V) {q : α} :
    conjOn D χ χ' T q ∈ D ↔ q ∈ D := by
  by_cases h : q ∈ D
  · rw [conjOn_of_mem h]
    exact iff_of_true (hχ' (hT (hχ h))) h
  · rw [conjOn_of_notMem h]

/-- In the chart, the conjugated map is `T`. -/
theorem apply_conjOn (hχ : MapsTo χ D V) (hT : MapsTo T V V) (hr : RightInvOn χ' χ V) {q : α}
    (h : q ∈ D) : χ (conjOn D χ χ' T q) = T (χ q) := by
  rw [conjOn_of_mem h]
  exact hr (hT (hχ h))

/-- The conjugated map fixes the points of `D` whose chart image is fixed by `T`, and all points
outside `D`. -/
theorem conjOn_eq_self (hl : LeftInvOn χ' χ D) {q : α} (h : q ∈ D → T (χ q) = χ q) :
    conjOn D χ χ' T q = q := by
  by_cases hq : q ∈ D
  · rw [conjOn_of_mem hq, h hq]
    exact hl hq
  · exact conjOn_of_notMem hq

/-- If `T'` undoes `T` on the image of the chart, the conjugate of `T'` undoes the conjugate of
`T` everywhere. -/
theorem conjOn_conjOn (hχ : MapsTo χ D V) (hχ' : MapsTo χ' V D) (hT : MapsTo T V V)
    (hl : LeftInvOn χ' χ D) (hr : RightInvOn χ' χ V) (hTT' : ∀ v ∈ V, T' (T v) = v) (q : α) :
    conjOn D χ χ' T' (conjOn D χ χ' T q) = q := by
  by_cases h : q ∈ D
  · rw [conjOn_of_mem ((conjOn_mem_iff hχ hχ' hT).2 h), apply_conjOn hχ hT hr h,
      hTT' _ (hχ h)]
    exact hl h
  · rw [conjOn_of_notMem h, conjOn_of_notMem h]

end Basic

section Smooth

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {D C : Set E} {V : Set F} {χ : E → F} {χ' : F → E} {T : F → F} {n : WithTop ℕ∞}

/-- The conjugated map is smooth on the domain of the chart. -/
theorem contDiffOn_conjOn (hχ : MapsTo χ D V) (hT : MapsTo T V V) (hχs : ContDiffOn 𝕜 n χ D)
    (hχ's : ContDiffOn 𝕜 n χ' V) (hTs : ContDiff 𝕜 n T) :
    ContDiffOn 𝕜 n (conjOn D χ χ' T) D :=
  (hχ's.comp (hTs.comp_contDiffOn hχs) fun _ hq => hT (hχ hq)).congr fun _ hq =>
    conjOn_of_mem hq

/-- The conjugated map is smooth at the points of the open domain of the chart, and at the
points outside a closed set off which `T` is the identity in the chart. -/
theorem contDiffAt_conjOn (hD : IsOpen D) (hC : IsClosed C) (hχ : MapsTo χ D V)
    (hT : MapsTo T V V) (hl : LeftInvOn χ' χ D) (hχs : ContDiffOn 𝕜 n χ D)
    (hχ's : ContDiffOn 𝕜 n χ' V) (hTs : ContDiff 𝕜 n T)
    (hid : ∀ q ∈ D, q ∉ C → T (χ q) = χ q) {x : E} (hx : x ∈ D ∨ x ∉ C) :
    ContDiffAt 𝕜 n (conjOn D χ χ' T) x := by
  rcases hx with hx | hx
  · exact (contDiffOn_conjOn hχ hT hχs hχ's hTs).contDiffAt (hD.mem_nhds hx)
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hx] with q hq
    exact conjOn_eq_self hl fun hqD => hid q hqD hq

end Smooth

end Function

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two maps of a normed space which preserve an open set `U`, are inverse to each other on `U`
and smooth at the points of `U`, as a diffeomorphism of the manifold `U`. -/
def diffeomorphOpensOfInverse (U : TopologicalSpace.Opens E) (F F' : E → E)
    (hF : ∀ q ∈ U, F q ∈ U) (hF' : ∀ q ∈ U, F' q ∈ U) (hl : ∀ q ∈ U, F' (F q) = q)
    (hr : ∀ q ∈ U, F (F' q) = q) (hs : ∀ q ∈ U, ContDiffAt ℝ ∞ F q)
    (hs' : ∀ q ∈ U, ContDiffAt ℝ ∞ F' q) : U ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ U where
  toFun q := ⟨F q, hF q q.2⟩
  invFun q := ⟨F' q, hF' q q.2⟩
  left_inv q := Subtype.ext (hl q q.2)
  right_inv q := Subtype.ext (hr q q.2)
  contMDiff_toFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro q
    exact contMDiffAt_subtype_iff.2 (hs q q.2).contMDiffAt
  contMDiff_invFun := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro q
    exact contMDiffAt_subtype_iff.2 (hs' q q.2).contMDiffAt

/-- The diffeomorphism of an open set given by a map and its inverse is that map. -/
@[simp]
theorem diffeomorphOpensOfInverse_coe (U : TopologicalSpace.Opens E) (F F' : E → E)
    (hF : ∀ q ∈ U, F q ∈ U) (hF' : ∀ q ∈ U, F' q ∈ U) (hl : ∀ q ∈ U, F' (F q) = q)
    (hr : ∀ q ∈ U, F (F' q) = q) (hs : ∀ q ∈ U, ContDiffAt ℝ ∞ F q)
    (hs' : ∀ q ∈ U, ContDiffAt ℝ ∞ F' q) (q : U) :
    (diffeomorphOpensOfInverse U F F' hF hF' hl hr hs hs' q : E) = F q := rfl

/-- The inverse of the diffeomorphism of an open set given by a map and its inverse is the inverse
map. -/
@[simp]
theorem diffeomorphOpensOfInverse_symm_coe (U : TopologicalSpace.Opens E) (F F' : E → E)
    (hF : ∀ q ∈ U, F q ∈ U) (hF' : ∀ q ∈ U, F' q ∈ U) (hl : ∀ q ∈ U, F' (F q) = q)
    (hr : ∀ q ∈ U, F (F' q) = q) (hs : ∀ q ∈ U, ContDiffAt ℝ ∞ F q)
    (hs' : ∀ q ∈ U, ContDiffAt ℝ ∞ F' q) (q : U) :
    ((diffeomorphOpensOfInverse U F F' hF hF' hl hr hs hs').symm q : E) = F' q := rfl

end Manifold
