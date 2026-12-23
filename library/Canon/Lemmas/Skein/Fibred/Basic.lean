/-
Fibre charts of a projection from a three-manifold to a surface, cores of framed links, and the
span of the framed links with given cores.
-/
import Canon.Skein.Module

/-!
# Links over a surface: fibre charts, cores, regular shadows

Let `p : M → F` be a map from an oriented three-manifold to a topological space which near every
interior point of `M` looks like the vertical projection of `ℝ³` to the plane.  This is the
situation of the thickened surface `F × ℝ` and of the `I`-bundles over a surface, and it is all
that is needed to speak of the shadow on `F` of a link in `M`, of its crossings, and of links
without crossings.

Framed links are followed through their cores only: the classes in the skein module of all the
framed links with given cores span a submodule, `Skein.Fibred.coreSpan`, and the statements about
moving links are statements about moving cores.

## Main definitions

* `Skein.Fibred.IsFibreChart o p e ψ`: the map `ψ : ℝ³ → M` is an oriented chart of `M` in which
  `p` is the vertical projection, read in the chart `e` of `F`.
* `Skein.Fibred.IsFibred o p`: every interior point of `M` lies in a fibre chart.
* `Skein.Fibred.IsCoreSystem I c`, `Skein.Fibred.IsCoreFamily I C`: systems of disjoint embedded
  closed curves in the interior of `M`, and smooth one-parameter families of them.
* `Skein.Fibred.coreSpan o R A c`: the span of the classes of the framed links with cores `c`.
* `Skein.Fibred.IsRegularOver o p c Q`: over the subset `Q` of `F` the shadows of the curves `c`
  are immersed and meet only in transversal double points.
* `Skein.Fibred.crossingSet p c`: the double points of the shadows.
* `Skein.Fibred.IsSimpleOver o p L`: the framed link `L` has cores whose shadows are disjoint
  embedded curves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The map `ψ : ℝ³ → M` is a **fibre chart** of the map `p : M → F` over the chart `e` of `F`:
the chart `e` maps its domain onto the whole plane; `ψ` is smooth, injective, at every point its
differential is a linear isomorphism carrying the standard orientation of `ℝ³` to the
orientation `o` of `M`, and its values are interior points of `M`; in these coordinates `p` is
the vertical projection, `p (ψ (x, y, z)) = e⁻¹ (x, y)`; and the image of `ψ` contains every
interior point of `M` that `p` sends into the domain of `e`, so that it is the union of the
whole fibres, in the interior of `M`, over the domain of `e`. -/
structure IsFibreChart (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) : Prop where
  /-- The chart of the base is onto the plane. -/
  target_eq : e.target = Set.univ
  /-- The chart is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ
  /-- The chart is an orientation preserving local diffeomorphism. -/
  preserves : (Manifold.Orientation.euclidean 3).Preserves o ψ
  /-- The chart is injective. -/
  injective : Function.Injective ψ
  /-- The chart takes its values in the interior of `M`. -/
  isInteriorPoint : ∀ q, I.IsInteriorPoint (ψ q)
  /-- In the chart, `p` is the vertical projection. -/
  proj : ∀ q, p (ψ q) = e.symm !₂[q 0, q 1]
  /-- The chart covers the fibres over the domain of `e`. -/
  mem_range : ∀ x, I.IsInteriorPoint x → p x ∈ e.source → x ∈ Set.range ψ

/-- The map `p : M → F` from the oriented three-manifold `M` is **fibred**: every interior point
of `M` lies in the image of a fibre chart. -/
def IsFibred (o : Manifold.Orientation I M) (p : M → F) : Prop :=
  ∀ x, I.IsInteriorPoint x → ∃ e ψ, IsFibreChart o p e ψ ∧ p x ∈ e.source

/-- The curves `c i : ℝ → M` form a **core system**: they are smooth closed curves of period `1`
with nowhere vanishing velocity, lying in the interior of `M`, and two of their points coincide
only on the same curve at parameters differing by an integer.  These are the systems of core
curves of the families of bands. -/
def IsCoreSystem (I : ModelWithCorners ℝ E H) {n : ℕ} (c : Fin n → ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c i)) ∧
  (∀ i s, c i (s + 1) = c i s) ∧
  (∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (c i) s)) ∧
  (∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k) ∧
  ∀ i s, I.IsInteriorPoint (c i s)

/-- The curves `C u i`, for `0 ≤ u ≤ 1`, form a smooth family of core systems: the maps
`(u, s) ↦ C u i s` are smooth and for every `u` in `[0, 1]` the curves `C u i` form a core
system. -/
def IsCoreFamily (I : ModelWithCorners ℝ E H) {n : ℕ} (C : ℝ → Fin n → ℝ → M) : Prop :=
  (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2) ∧
  ∀ u ∈ Set.Icc (0 : ℝ) 1, IsCoreSystem I (C u)

/-- The span, in the skein module of `M`, of the classes of the framed links with cores `c`: the
framed links swept out by the families of bands `b` whose centre lines are the curves `c i`,
with any framing. -/
def coreSpan (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    (c : Fin n → ℝ → M) : Submodule R (SkeinModule o R A) :=
  Submodule.span R {x | ∃ (b : Fin n → ℝ × ℝ → M) (L : FramedLink I M), IsBandFamily I b ∧
    (L : Set M) = bandSet b ∧ (∀ i s, b i (s, 0) = c i s) ∧ x = SkeinModule.mk o R A L}

/-- The class of a framed link lies in the span of the framed links with its cores. -/
theorem mk_mem_coreSpan (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    SkeinModule.mk o R A L ∈ coreSpan o R A fun i s => b i (s, 0) :=
  Submodule.subset_span ⟨b, L, hb, hL, fun _ _ => rfl, rfl⟩

/-- Over the subset `Q` of `F` the shadows under `p` of the curves `c i` are **regular**: read in
the base chart `e` of any fibre chart, at the parameters whose shadow lies in `Q` and in the
domain of `e`, the shadow `s ↦ e (p (c i s))` has nonzero velocity; where two different
parameter points have the same shadow the two velocities are linearly independent; and no three
different parameter points have the same shadow.  Parameters of one curve that differ by an
integer count as the same parameter point. -/
def IsRegularOver (o : Manifold.Orientation I M) (p : M → F) {n : ℕ} (c : Fin n → ℝ → M)
    (Q : Set F) : Prop :=
  (∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (c i s) ∈ Q → p (c i s) ∈ e.source →
    deriv (fun s => e (p (c i s))) s ≠ 0) ∧
  (∀ e ψ, IsFibreChart o p e ψ → ∀ i j s s', p (c i s) ∈ Q → p (c i s) ∈ e.source →
    p (c i s) = p (c j s') → ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) →
    LinearIndependent ℝ ![deriv (fun s => e (p (c i s))) s, deriv (fun s => e (p (c j s))) s']) ∧
  ∀ i j k s s' s'', p (c i s) ∈ Q → p (c i s) = p (c j s') → p (c j s') = p (c k s'') →
    (i = j ∧ ∃ m : ℤ, s' = s + m) ∨ (j = k ∧ ∃ m : ℤ, s'' = s' + m) ∨
      (i = k ∧ ∃ m : ℤ, s'' = s + m)

/-- The crossings of the shadows of the curves `c i`: the points of `F` which are the shadow of
two different parameter points. -/
def crossingSet (p : M → F) {n : ℕ} (c : Fin n → ℝ → M) : Set F :=
  {y | ∃ i j s s', p (c i s) = y ∧ p (c j s') = y ∧ ¬ (i = j ∧ ∃ k : ℤ, s' = s + k)}

/-- The framed link `L` is **simple over** `F`: it is swept out by a family of bands whose cores
have regular shadows without crossings, so that `p` maps the cores of `L` diffeomorphically onto
disjoint embedded closed curves of `F`. -/
def IsSimpleOver (o : Manifold.Orientation I M) (p : M → F) (L : FramedLink I M) : Prop :=
  ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
    IsRegularOver o p (fun i s => b i (s, 0)) Set.univ ∧
    crossingSet p (fun i s => b i (s, 0)) = ∅

end Skein.Fibred
