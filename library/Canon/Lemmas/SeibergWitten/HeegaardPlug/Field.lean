/-
Fields on a three-manifold that flow through a Heegaard surface.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Frame
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fields of the plug

A three-manifold with a Heegaard diagram has an exact field `v`, of length one off small handles,
with the following orbits. There are a closed orbit of length one and one of length `T`. Each curve
of the diagram has a zero of the field, at which the lines of its points begin or end. All other
closed orbits and lines from zero to zero are longer than a given number `L`, except the lines of
the points in which the lower and the upper curves meet.

The almost complex structure on the product with the line is a product, too: of a strip and the
Heegaard surface without the basepoint, and outside the plug of a strip and the plane. At the
basepoint, and at infinity in the plane, the surfaces end at the short orbit.

## Main definitions

* `SeibergWitten.HeegaardPlug.ExactField`: fields without divergence, which may have zeros.
* `SeibergWitten.HeegaardPlug.ExactField.IsFlatZero`: zeros in normal form.
* `SeibergWitten.HeegaardPlug.ExactField.IsProductAt`: points at which the structure is a product.
* `SeibergWitten.HeegaardPlug.PlugField`: the fields of the plug.
-/

open Complex Filter HeegaardFloer Manifold MeasureTheory Metric Module Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- A smooth field without divergence on an oriented three-manifold, in a positive orthonormal
frame, with a primitive of the two-form that belongs to it. The field may have zeros. -/
structure ExactField (o : Manifold.Orientation (𝓡 3) M) where
  /-- The frame. -/
  frame : Fin 3 → (x : M) → TangentSpace (𝓡 3) x
  /-- The components of the field. -/
  field : M → Fin 3 → ℝ
  /-- The primitive. -/
  form : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ
  isPositiveFrame : IsPositiveFrame o frame
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ field
  isSmoothForm : IsSmoothForm (𝓡 3) form
  extDeriv_apply (x : M) (a b : Fin 3 → ℝ) : extDeriv (𝓡 3) form x
    ![∑ k, a k • frame k x, ∑ k, b k • frame k x] = field x ⬝ᵥ (a ⨯₃ b)

namespace ExactField

variable (F : ExactField o)

theorem isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F.frame univ :=
  F.isPositiveFrame.isFrame

/-- The tangent vector with the components `a`. -/
def vector (a : Fin 3 → ℝ) (x : M) : TangentSpace (𝓡 3) x := ∑ k, a k • F.frame k x

/-- The value of the primitive on the field. -/
def density (x : M) : ℝ := F.form x fun _ => F.vector (F.field x) x

/-- The curve `γ` is a trajectory of the field. -/
def IsTrajectory (γ : ℝ → M) : Prop := IsMIntegralCurve γ fun x => F.vector (F.field x) x

/-- The point `f 0` is a zero of the field. In the coordinates `f` on the unit ball the metric is
flat, up to the factor `ρ` for lengths, and the field is `σ / 2` times `(w, -2 y)`. -/
structure IsFlatZero (σ ρ : ℝ) (f : OpenPartialHomeomorph (ℂ × ℝ) M) : Prop where
  isSmoothChart : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f
  source_eq : f.source = {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}
  mfderiv_apply (p : ℂ × ℝ) (hp : p ∈ f.source) (v : ℂ × ℝ) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p v = F.vector ![ρ * v.1.re, ρ * v.1.im, ρ * v.2] (f p)
  field_apply (p : ℂ × ℝ) (hp : p ∈ f.source) :
    F.field (f p) = (σ / 2) • ![p.1.re, p.1.im, -2 * p.2]

/-- Near the point `q` the map `f` from the product of the surface `S` and an interval runs along
the field, and `(w, p) ↦ (re w - h p, f (p, im w))` is holomorphic for the almost complex structure
on `ℝ × M` that is the left multiplication by the field. -/
structure IsProductAt (h : S → ℝ) (f : S × ℝ → M) (q : S × ℝ) : Prop where
  contMDiffAt : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ h q.1
  mfderiv_apply : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q ((0 : ℂ), (1 : ℝ)) =
    F.vector (F.field (f q)) (f q)
  leftMul_apply (w : ℂ) :
    let D (w : ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) := (-(show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) h q.1 w),
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q (w, (0 : ℝ)))
    leftMul F.isFrame F.field (f q) (D w) = D (I * w)

end ExactField

/-- An exact field on `M` that flows through the Heegaard surface `S` without the basepoint, from
the zeros at which the lines of the curves `a` begin to those at which the lines of the curves `b`
end. Off the set `thin` the structure is a product. The long closed orbit has the length `T`, and
there are no others of length at most `L`. -/
structure PlugField (o : Manifold.Orientation (𝓡 3) M) (ι : S → M) (a b : Fin g → Circle → S)
    (c : OpenPartialHomeomorph S ℂ) (thin : Set (S × ℝ)) (T L : ℝ) extends ExactField o where
  /-- The handles. Off them the field has length one. -/
  handles : Set M
  /-- The lines through the surface. -/
  page : OpenPartialHomeomorph (S × ℝ) M
  /-- The function `h` in the region `page`. -/
  height : S → ℝ
  /-- The lines outside the plug. -/
  back : OpenPartialHomeomorph (ℂ × ℝ) M
  /-- The function `h` in the region `back`. -/
  backHeight : ℂ → ℝ
  /-- The exponential of the complex time. -/
  winding : M → ℂ
  /-- The tube about the short orbit. -/
  short : LinearTube frame
  /-- The tube about the long orbit. -/
  long : LinearTube frame
  /-- The scale of the metric at the zeros. -/
  scale : ℝ
  /-- Coordinates at the zeros at which the lines of `a` begin. -/
  lower : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  /-- Coordinates at the zeros at which the lines of `b` end. -/
  upper : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  isClosed_handles : IsClosed handles
  dotProduct_self (x : M) (hx : x ∉ handles) : field x ⬝ᵥ field x = 1
  page_source : page.source = pageDomain a b {c.symm 0} (3 / 4) (9 / 4)
  isSmoothChart_page : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) page
  isProductAt_page (q : S × ℝ) (hq : q ∈ page.source) (ht : q ∉ thin) :
    toExactField.IsProductAt height page q
  page_apply (p : S) (hp : p ∉ c.symm '' closedBall 0 1) : page (p, 3 / 2) = ι p
  page_preimage_handles : page.source ∩ page ⁻¹' handles ⊆ thin
  vector_page (q : S × ℝ) (hq : q ∈ page.source) : ∃ k : ℝ, 0 < k ∧
    toExactField.vector (field (page q)) (page q) =
      k • mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) page q ((0 : ℂ), (1 : ℝ))
  height_eq_zero (p : S) (hp : p ∉ c.symm '' closedBall 0 1) : height p = 0
  tendsto_height : Tendsto height (𝓝[≠] c.symm 0) atBot
  back_source : back.source = {q | q.2 ∈ Ioo (1 / 2) (T + 1 / 2) ∧ (q.2 ≤ 5 / 2 → 1 < ‖q.1‖)}
  isSmoothChart_back : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) back
  isProductAt_back (q : ℂ × ℝ) (hq : q ∈ back.source) : toExactField.IsProductAt backHeight back q
  page_eq_back (w : ℂ) (h0 : w ≠ 0) (hw : ‖w‖ < 1) (t : ℝ) (ht : t ∈ Ioo (3 / 4) (9 / 4)) :
    page (c.symm w, t) = back (w⁻¹, t)
  contMDiff_winding : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ winding
  winding_eq_zero_iff (x : M) : winding x = 0 ↔ ∃ t, x = short (t, 0)
  winding_page (q : S × ℝ) (hq : q ∈ page.source) :
    winding (page q) = exp (2 * π / T * (height q.1 + q.2 * I))
  winding_back (q : ℂ × ℝ) (hq : q ∈ back.source) :
    winding (back q) = exp (2 * π / T * (backHeight q.1 + q.2 * I))
  winding_handles (x : M) (hx : x ∈ handles) :
    ∃ t ∈ Ioo (3 / 4 : ℝ) (9 / 4), winding x = exp (2 * π / T * (t * I))
  mem_page (x : M) (w : ℂ) (hw : w.im ∈ Ioo 1 2) (h : winding x = exp (2 * π / T * w)) :
    x ∈ page.target
  mem_back (x : M) (w : ℂ) (hw : w.im ∈ Ioo (5 / 2) (T + 1 / 2))
    (h : winding x = exp (2 * π / T * w)) : x ∈ back.target
  mfderiv_winding (x : M) (hx : x ∉ handles) (v : Fin 3 → ℝ) :
    (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) winding x (toExactField.vector (field x ⨯₃ v) x)) =
      I * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) winding x (toExactField.vector v x)) +
        2 * π / T * (field x ⬝ᵥ v) * winding x
  short_period : short.period = 1
  long_period : long.period = T
  field_short (p : ℝ × ℂ) (hp : ‖p.2‖ < short.radius) : field (short p) = ![1, 0, 0]
  field_long (p : ℝ × ℂ) (hp : ‖p.2‖ < long.radius) : field (long p) = ![1, 0, 0]
  short_shear (t : ℝ) : short.shear t = 0
  long_shear (t : ℝ) : long.shear t = 0
  short_rotation : ∃ k : ℤ, ∀ t, short.rotation t = 2 * π * (1 / T + k)
  long_rotation : ∃ k : ℤ, ∀ t, long.rotation t = 2 * π * (1 + k / T)
  scale_pos : 0 < scale
  isFlatZero_lower (i : Fin g) : toExactField.IsFlatZero 1 scale (lower i)
  isFlatZero_upper (i : Fin g) : toExactField.IsFlatZero (-1) scale (upper i)
  balls_subset (i : Fin g) : (lower i).target ∪ (upper i).target ⊆ handles
  eq_of_field_eq_zero (x : M) (hx : field x = 0) : ∃ i, x = lower i 0 ∨ x = upper i 0
  tendsto_lower (i : Fin g) (p : S) (hp : p ∈ range (a i)) :
    Tendsto (fun t => page (p, t)) (𝓝[>] 1) (𝓝 (lower i 0))
  tendsto_upper (i : Fin g) (p : S) (hp : p ∈ range (b i)) :
    Tendsto (fun t => page (p, t)) (𝓝[<] 2) (𝓝 (upper i 0))
  closed_orbits (γ : ℝ → M) (hγ : toExactField.IsTrajectory γ) (h0 : field (γ 0) ≠ 0) (t : ℝ)
    (ht : 0 < t) (h : γ t = γ 0) (hL : ∫ s in 0..t, toExactField.density (γ s) ≤ L) :
    ∃ s, γ 0 = short (s, 0) ∨ γ 0 = long (s, 0)
  lines (γ : ℝ → M) (hγ : toExactField.IsTrajectory γ) (h0 : field (γ 0) ≠ 0) (x y : M)
    (hx : Tendsto γ atBot (𝓝 x)) (hy : Tendsto γ atTop (𝓝 y)) (hx0 : field x = 0)
    (hy0 : field y = 0) (hL : ∫ s, toExactField.density (γ s) ≤ L) :
    ∃ i j, ∃ p ∈ range (a i) ∩ range (b j), page (p, 3 / 2) ∈ range γ
  exists_energy : ∃ K k : ℝ, 0 < k ∧ ∀ ε > 0, ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    ∀ x, ∀ v : Fin 3 → ℝ, v ⬝ᵥ v ≤ 1 →
      let l (v : Fin 3 → ℝ) : ℝ := form x (fun _ => toExactField.vector v x) +
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (toExactField.vector v x))
      |l v| ≤ K ∧ k * √(field x ⬝ᵥ field x) - ε ≤ l (field x)

end SeibergWitten.HeegaardPlug
