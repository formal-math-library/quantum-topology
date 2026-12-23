/-
A three-manifold as a sphere with a flow box replaced by the flow of a Heegaard diagram.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Edges

/-!
# The plug of a Heegaard diagram

Let `(S, a, b, z)` be a pointed Heegaard diagram of the three-manifold `M`. Outside a ball `M` has a
function, the time, whose levels are discs for times less than one, the surface `S` without a disc
at `z` for times between one and two, and again discs for times greater than two. So `M` is a
three-sphere in which this part, the plug, has been put in the place of a flow box.

An exact area form on the surface whose primitive has no periods along the curves extends to an
exact two-form on the plug that is positive on the levels. Its kernel is a line field. The lines of
the points of the upper curves `b i` end at a point at the time two, those of the points of the
lower curves `a i` begin at one at the time one, and all other lines run from the bottom to the top.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsAreaPrimitive`: these one-forms on the surface.
* `SeibergWitten.HeegaardPlug.pageDomain`: the times at which the line of a point exists.
* `SeibergWitten.HeegaardPlug.Plug`: the manifold with its time and one-form.
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The solid cylinder of radius `r` between the heights `s` and `t`. -/
def cylinder (r s t : ℝ) : Set (ℂ × ℝ) := closedBall 0 r ×ˢ Icc s t

/-- The open embedding `f` of an open set is smooth, and so is its inverse. -/
structure IsSmoothChart {E H E' H' A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] (f : OpenPartialHomeomorph A B) : Prop where
  contMDiffOn : ContMDiffOn I I' ∞ f f.source
  contMDiffOn_symm : ContMDiffOn I' I ∞ f.symm f.target

variable {M X S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}

/-- The differential of the one-form `μ` is an area form on the surface `S`, off the disc `‖c‖ ≤ 1`
about the basepoint, and `μ` has no periods along the curves. Near the disc `μ` is half the
imaginary part of `q̄ dq` for `q = 1 / c`. -/
structure IsAreaPrimitive (a b : Fin g → Circle → S) (c : OpenPartialHomeomorph S ℂ)
    (μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ) : Prop where
  isSmoothForm : IsSmoothForm 𝓘(ℝ, ℂ) μ
  extDeriv_pos (p : S) (hp : p ∉ c.symm '' closedBall 0 1) (v : ℂ) (hv : v ≠ 0) :
    0 < extDeriv 𝓘(ℝ, ℂ) μ p ![v, I * v]
  form_apply (w : ℂ) (hw : 1 < ‖w‖) (hw' : ‖w‖ < 2) (v : ℂ) :
    μ (c.symm w) (fun _ => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm w v) = -(v / w).im / (2 * ‖w‖ ^ 2)
  lower_eq_zero (i : Fin g) : FurtherProofs.TautFoliation.arcIntegral (a i) μ 0 (2 * π) = 0
  upper_eq_zero (i : Fin g) : FurtherProofs.TautFoliation.arcIntegral (b i) μ 0 (2 * π) = 0

/-- The pairs of a point of the surface outside `D` and a time in `(s, t)` at which the line of the
point has begun and not yet ended. -/
def pageDomain (a b : Fin g → Circle → S) (D : Set S) (s t : ℝ) : Set (S × ℝ) :=
  {q | q.1 ∉ D ∧ q.2 ∈ Ioo s t ∧ (q.2 ≤ 1 → ∀ i, q.1 ∉ range (a i)) ∧
    (2 ≤ q.2 → ∀ i, q.1 ∉ range (b i))}

/-- The plug: the part of `M` that replaces the flow box `β` of the sphere `X`, if the rest of `X`
is embedded in `M` by `f`. -/
def core (β : OpenPartialHomeomorph (ℂ × ℝ) X) (f : OpenPartialHomeomorph X M) : Set M :=
  (f '' (β '' cylinder 1 0 3)ᶜ)ᶜ

/-- The oriented three-manifold `M` is the sphere `X` with a plug in the place of the flow box `β`.
-/
structure Plug (o : Manifold.Orientation (𝓡 3) M) (ι : S → M) (a b : Fin g → Circle → S)
    (c : OpenPartialHomeomorph S ℂ) (μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ)
    (β : OpenPartialHomeomorph (ℂ × ℝ) X) where
  /-- The sphere without the middle of the box. -/
  outer : OpenPartialHomeomorph X M
  /-- The lines through the surface. -/
  strip : OpenPartialHomeomorph (S × ℝ) M
  /-- Coordinates at the points at which the lines of `a` begin. -/
  lower : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  /-- Coordinates at the points at which the lines of `b` end. -/
  upper : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M
  /-- The time. -/
  time : M → ℝ
  /-- The one-form. -/
  form : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ
  isSmoothChart_outer : IsSmoothChart (𝓡 3) (𝓡 3) outer
  outer_source : outer.source = (β '' cylinder (1 / 2) (1 / 2) (5 / 2))ᶜ
  isSmoothChart_strip : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) strip
  strip_source : strip.source = pageDomain a b (c.symm '' closedBall 0 1) (5 / 8) (19 / 8)
  strip_target : strip.target ⊆ interior (core β outer)
  mem_strip (x : M) (hx : x ∈ interior (core β outer)) (ht : time x ∈ Ioo 1 2) : x ∈ strip.target
  strip_apply (p : S) (hp : p ∉ c.symm '' closedBall 0 1) : strip (p, 3 / 2) = ι p
  strip_outer (w : ℂ) (hw : 1 < ‖w‖) (hw' : ‖w‖ < 2) (t : ℝ) (ht : t ∈ Ioo (5 / 8) (19 / 8)) :
    strip (c.symm w, t) = outer (β (w⁻¹, t))
  contMDiff_time : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ time
  time_strip (p : S × ℝ) (hp : p ∈ strip.source) : time (strip p) = p.2
  time_outer (p : ℂ × ℝ) (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) :
    time (outer (β p)) = p.2
  isSmoothForm : IsSmoothForm (𝓡 3) form
  extDeriv_strip (p : S × ℝ) (hp : p ∈ strip.source) :
    pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) strip (extDeriv (𝓡 3) form) p =
      pullback (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) Prod.fst (extDeriv 𝓘(ℝ, ℂ) μ) p
  form_outer (p : ℂ × ℝ) (hp : p ∈ cylinder 1 0 3 \ cylinder (1 / 2) (1 / 2) (5 / 2)) (v : ℂ × ℝ) :
    form (outer (β p)) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (outer ∘ β) p v) =
      (conj p.1 * v.1).im / 2
  isSmoothChart_lower (i : Fin g) : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (lower i)
  lower_source (i : Fin g) : 0 ∈ (lower i).source
  lower_target (i : Fin g) : (lower i).target ⊆ core β outer
  time_lower (i : Fin g) (p : ℂ × ℝ) (hp : p ∈ (lower i).source) :
    time (lower i p) = 1 + ‖p.1‖ ^ 2 - p.2 ^ 2
  form_lower (i : Fin g) (p : ℂ × ℝ) (hp : p ∈ (lower i).source) (v : ℂ × ℝ) :
    form (lower i p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (lower i) p v) =
      -(p.2 * (conj p.1 * v.1).im)
  tendsto_lower (i : Fin g) (p : S) (hp : p ∉ c.symm '' closedBall 0 1) :
    Tendsto (fun t => strip (p, t)) (𝓝[>] 1) (𝓝 (lower i 0)) ↔ p ∈ range (a i)
  isSmoothChart_upper (i : Fin g) : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (upper i)
  upper_source (i : Fin g) : 0 ∈ (upper i).source
  upper_target (i : Fin g) : (upper i).target ⊆ core β outer
  time_upper (i : Fin g) (p : ℂ × ℝ) (hp : p ∈ (upper i).source) :
    time (upper i p) = 2 + p.2 ^ 2 - ‖p.1‖ ^ 2
  form_upper (i : Fin g) (p : ℂ × ℝ) (hp : p ∈ (upper i).source) (v : ℂ × ℝ) :
    form (upper i p) (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (upper i) p v) =
      p.2 * (conj p.1 * v.1).im
  tendsto_upper (i : Fin g) (p : S) (hp : p ∉ c.symm '' closedBall 0 1) :
    Tendsto (fun t => strip (p, t)) (𝓝[<] 2) (𝓝 (upper i 0)) ↔ p ∈ range (b i)
  pos (x : M) (hx : x ∈ core β outer) (hl : ∀ i, x ≠ lower i 0) (hu : ∀ i, x ≠ upper i 0)
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    0 < ∑ k, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) time x (v k)) *
      extDeriv (𝓡 3) form x ![v (k + 1), v (k + 2)]

end SeibergWitten.HeegaardPlug
