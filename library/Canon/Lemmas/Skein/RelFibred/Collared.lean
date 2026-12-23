/-
Zones of the collars of a relative band germ, clean germs, and systems of curves with the same
germs over a part of the surface.
-/
import Canon.Lemmas.Skein.RelFibred.Basic

/-!
# Zones, clean germs and germ correspondences

Let `p : W → F` be a fibred map from an oriented three-manifold to a surface with boundary, with
a section `s`, and let `χ i` be half-plane charts of the surface at which the rectangles of a
relative band germ are collared.  This file fixes the vocabulary in which relative band germs are
compared with each other and with closed band germs.

## Main definitions

* `Skein.RelFibred.zone χ δ`: the part of the surface under the collars of size `δ`.
* `Skein.RelFibred.IsClean p s χ δ b a`: over the zone the centre lines of the germ are the
  centre lines of the collars and nothing else.
* `Skein.RelFibred.IsGermOf`, `Skein.RelFibred.GermsOver`, `Skein.RelFibred.SameGermsOver`: near
  a parameter a system of curves is another system run through with other parameters; over a
  part of the surface every germ of the first system is a germ of the second; and conversely.
* `Skein.RelFibred.IsGermSystem`: systems of germs of bands along closed curves and arcs.
* `Skein.RelFibred.IsRegularGermOnOver`, `Skein.RelFibred.IsShadowDiagramOnOver`,
  `Skein.RelFibred.IsHalfTwistNumberOnOver`: regularity, shadow diagrams and the half-twist
  number of a system of closed curves and arcs over a part of the surface.

## Main results

* `Skein.RelFibred.zone_mono`, `Skein.RelFibred.SameGermsOver.symm`: the zones grow with their
  size, and having the same germs over a part of the surface is symmetric.
* `Skein.RelFibred.isRegularGermOnOver_univ`, `Skein.RelFibred.isShadowDiagramOnOver_univ`,
  `Skein.RelFibred.isHalfTwistNumberOnOver_univ`: over the whole surface the three notions are
  `Skein.RelFibred.IsRegularGermOn`, `Skein.RelFibred.IsShadowDiagramOn` and
  `Skein.RelFibred.IsHalfTwistNumberOn`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Zones -/

/-- The **zone** of size `δ` of the half-plane charts `χ i` of the surface: the points with
coordinates `(σ, t)`, `σ ≤ δ` and `|t| ≤ 1`, in one of the charts.  The collar bands of size `δ`
lie over it. -/
def zone {k : ℕ} (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (δ : ℝ) : Set F :=
  ⋃ i, (χ i).symm '' {z | z.1 0 ≤ δ ∧ |z.1 1| ≤ 1}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The zones grow with their size. -/
theorem zone_mono {k : ℕ} (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    {δ δ' : ℝ} (h : δ ≤ δ') : zone χ δ ⊆ zone χ δ' :=
  iUnion_mono fun _ => image_mono fun _ hz => ⟨hz.1.trans h, hz.2⟩

/-- The relative band germ `(b, a)` is **clean** over the zone of size `δ`: every point of a
centre line whose shadow lies in the zone is a point of the centre line of a collar, at depth at
most `δ`.  So no closed curve and no other part of a rectangle passes over the zone. -/
def IsClean (p : W → F) (s : F → W) {k : ℕ}
    (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (δ : ℝ) {n m : ℕ}
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) : Prop :=
  ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∈ zone χ δ →
    ∃ i, ∃ τ ∈ Icc (0 : ℝ) δ, relGerm b a x (σ, 0) = collarBand s (χ i) (τ, 0)

/-! ### Germ correspondences -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N N' : ℕ}

/-- Near the parameter `σ` of its curve `x` the system `g` **is a germ of** the system `g'` at
the parameter `σ'` of its curve `x'`: there `g x` is `g' x'` run through lengthwise by a smooth
change `θ` of the parameter with nonzero derivative, which takes `σ` to `σ'`, and transversally
by a smooth change `φ` of the parameter with nonzero derivative, which fixes `0`.  The equality
is asked along the transverse lines at the parameters near `σ`, near their centre points; at an
end of an arc only the parameters of the arc count. -/
def IsGermOf (g : Fin N → ℝ × ℝ → M) (per : Fin N → Bool) (x : Fin N) (σ : ℝ)
    (g' : Fin N' → ℝ × ℝ → M) (x' : Fin N') (σ' : ℝ) : Prop :=
  ∃ θ φ : ℝ → ℝ, ContDiffAt ℝ ∞ θ σ ∧ deriv θ σ ≠ 0 ∧ θ σ = σ' ∧ ContDiffAt ℝ ∞ φ 0 ∧
    deriv φ 0 ≠ 0 ∧ φ 0 = 0 ∧
    ∀ᶠ s in 𝓝[window per x] σ, ∀ᶠ t in 𝓝 (0 : ℝ), g x (s, t) = g' x' (θ s, φ t)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A system which near a parameter point of the strip is another system, run through with
smooth changes of the two parameters, is a germ of it there. -/
theorem IsGermOf.of_eventually {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool} {x : Fin N} {σ : ℝ}
    {g' : Fin N' → ℝ × ℝ → M} {x' : Fin N'} {σ' : ℝ} {θ φ : ℝ → ℝ} (hθ : ContDiffAt ℝ ∞ θ σ)
    (hθ' : deriv θ σ ≠ 0) (hθσ : θ σ = σ') (hφ : ContDiffAt ℝ ∞ φ 0) (hφ' : deriv φ 0 ≠ 0)
    (hφ0 : φ 0 = 0)
    (h : ∀ᶠ q in 𝓝[window per x ×ˢ univ] ((σ, 0) : ℝ × ℝ), g x q = g' x' (θ q.1, φ q.2)) :
    IsGermOf g per x σ g' x' σ' := by
  refine ⟨θ, φ, hθ, hθ', hθσ, hφ, hφ', hφ0, ?_⟩
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h
  exact h.curry

/-- **Over the subset `Ω` of the surface the germs of the system `g` are germs of the system
`g'`**: every parameter of a curve of `g` whose point lies over `Ω` is, as a germ, a parameter
of a curve of `g'`. -/
def GermsOver (p : M → F) (Ω : Set F) (g : Fin N → ℝ × ℝ → M) (per : Fin N → Bool)
    (g' : Fin N' → ℝ × ℝ → M) (per' : Fin N' → Bool) : Prop :=
  ∀ x, ∀ σ ∈ window per x, p (g x (σ, 0)) ∈ Ω →
    ∃ x', ∃ σ' ∈ window per' x', IsGermOf g per x σ g' x' σ'

/-- **Over the subset `Ω` of the surface the systems `g` and `g'` have the same germs**: the
germs of each over `Ω` are germs of the other. -/
def SameGermsOver (p : M → F) (Ω : Set F) (g : Fin N → ℝ × ℝ → M) (per : Fin N → Bool)
    (g' : Fin N' → ℝ × ℝ → M) (per' : Fin N' → Bool) : Prop :=
  GermsOver p Ω g per g' per' ∧ GermsOver p Ω g' per' g per

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Having the same germs over a subset is symmetric. -/
theorem SameGermsOver.symm {p : M → F} {Ω : Set F} {g : Fin N → ℝ × ℝ → M}
    {per : Fin N → Bool} {g' : Fin N' → ℝ × ℝ → M} {per' : Fin N' → Bool}
    (h : SameGermsOver p Ω g per g' per') : SameGermsOver p Ω g' per' g per :=
  ⟨h.2, h.1⟩

/-! ### Systems of germs -/

/-- The maps `g x` of the strip form a **system of germs** of bands along closed curves and
arcs, according to the flags `per`: the closed ones have period `1`; each map is smooth near
the points of its centre line, the ends of the arcs excepted; two parameters of centre lines
with the same point name the same point; and the points of the centre lines are interior
points, the ends of the arcs excepted.  Closed band germs and relative band germs are systems
of germs. -/
structure IsGermSystem (I : ModelWithCorners ℝ E H) (g : Fin N → ℝ × ℝ → M)
    (per : Fin N → Bool) : Prop where
  /-- The closed curves have period `1`. -/
  periodic : ∀ x, per x = true → ∀ s t, g x (s + 1, t) = g x (s, t)
  /-- The maps are smooth near the centre lines. -/
  contMDiffAt : ∀ x, ∀ σ ∈ window per x, per x = true ∨ σ ∈ Ioo (0 : ℝ) 1 →
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (g x) (σ, 0)
  /-- The centre lines are embedded and pairwise disjoint. -/
  sameParam : ∀ x y, ∀ σ ∈ window per x, ∀ σ' ∈ window per y, g x (σ, 0) = g y (σ', 0) →
    SameParam per x y σ σ'
  /-- The centre lines lie in the interior, except for the ends of the arcs. -/
  isInteriorPoint : ∀ x, ∀ σ ∈ window per x, per x = true ∨ σ ∈ Ioo (0 : ℝ) 1 →
    I.IsInteriorPoint (g x (σ, 0))

/-! ### Regularity and half-twist numbers over a part of the surface -/

/-- The system of germs `g`, closed or arcs according to the flags `per`, is **regular over the
subset `Q`** of the surface: the shadows of its centre lines are regular over `Q`, and its
vertical points over `Q` are simple zeros of the twist function in every fibre chart. -/
def IsRegularGermOnOver (o : Manifold.Orientation I M) (p : M → F) (g : Fin N → ℝ × ℝ → M)
    (per : Fin N → Bool) (Q : Set F) : Prop :=
  IsRegularOverOn o p (fun x s => g x (s, 0)) per Q ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ s ∈ window per x, p (g x (s, 0)) ∈ Q →
    p (g x (s, 0)) ∈ e.source → twistDet p e g x s = 0 → deriv (twistDet p e g x) s ≠ 0

/-- The link diagram `D` on the marked surface `(F, B)` is, **over the subset `U` of `F`**, a
shadow diagram of the curves `c x`, closed or arcs according to the flags `per`: the part of `D`
in `U` is the part in `U` of the shadows of the `c x`, and at every crossing of the shadows in
`U` the marked pair of opposite corners is the pair swept counterclockwise from the upper branch
to the lower branch, in any fibre chart.  Nothing is asked of `D` outside `U`. -/
def IsShadowDiagramOnOver (o : Manifold.Orientation I M) (p : M → F) (c : Fin N → ℝ → M)
    (per : Fin N → Bool) (U : Set F) {B : Set F} (D : SurfaceDiagram B) : Prop :=
  D.carrier ∩ U = {y | ∃ x, ∃ s ∈ window per x, p (c x s) = y} ∩ U ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ x y, ∀ s ∈ window per x, ∀ s' ∈ window per y,
    p (c x s) = p (c y s') → p (c x s) ∈ e.source → p (c x s) ∈ U → ¬ SameParam per x y s s' →
    chartHeight ψ (c y s') < chartHeight ψ (c x s) →
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      D.mark (p (c x s)) = ((fun q => q ∈ cornerSet e (fun t => e (p (c x t)))
        (fun t => e (p (c y t))) s s' η : F → Prop) : Filter.Germ (𝓝 (p (c x s))) Prop)

/-- The integer `h` is the **half-twist number over the subset `K`** of the surface of the
system of germs `g`, closed or arcs according to the flags `per`: the sum of the signs of its
vertical points whose shadow lies in `K`, each counted once. -/
def IsHalfTwistNumberOnOver (o : Manifold.Orientation I M) (p : M → F)
    (g : Fin N → ℝ × ℝ → M) (per : Fin N → Bool) (K : Set F) (h : ℤ) : Prop :=
  ∃ (V : Finset (Fin N × ℝ)) (σ : Fin N × ℝ → ℤ),
    (∀ x, x ∈ V ↔ x.2 ∈ countWindow per x.1 ∧ IsVerticalAt o p g x.1 x.2 ∧
      p (g x.1 (x.2, 0)) ∈ K) ∧
    (∀ x ∈ V, ∀ e ψ, IsFibreChart o p e ψ → p (g x.1 (x.2, 0)) ∈ e.source →
      σ x = twistSign p e ψ g x.1 x.2) ∧
    h = ∑ x ∈ V, σ x

variable {o : Manifold.Orientation I M} {p : M → F} {g : Fin N → ℝ × ℝ → M}
  {per : Fin N → Bool}

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Over the whole surface, regularity of a system of germs is its regularity. -/
theorem isRegularGermOnOver_univ :
    IsRegularGermOnOver o p g per univ ↔ IsRegularGermOn o p g per :=
  ⟨fun h => ⟨h.1, fun e ψ hψ x s hs hsrc h0 => h.2 e ψ hψ x s hs (mem_univ _) hsrc h0⟩,
    fun h => ⟨h.1, fun e ψ hψ x s hs _ hsrc h0 => h.2 e ψ hψ x s hs hsrc h0⟩⟩

/-- Over the whole surface, a shadow diagram of a system of curves is a shadow diagram of
it. -/
theorem isShadowDiagramOnOver_univ {c : Fin N → ℝ → M} {B : Set F} {D : SurfaceDiagram B} :
    IsShadowDiagramOnOver o p c per univ D ↔ IsShadowDiagramOn o p c per D :=
  ⟨fun h => ⟨by simpa using h.1, fun e ψ hψ x y s hs s' hs' hss hsrc hne hlt =>
      h.2 e ψ hψ x y s hs s' hs' hss hsrc (mem_univ _) hne hlt⟩,
    fun h => ⟨by rw [h.1], fun e ψ hψ x y s hs s' hs' hss hsrc _ hne hlt =>
      h.2 e ψ hψ x y s hs s' hs' hss hsrc hne hlt⟩⟩

/-- A shadow diagram over a subset is a shadow diagram over every smaller subset. -/
theorem IsShadowDiagramOnOver.mono {c : Fin N → ℝ → M} {B : Set F} {D : SurfaceDiagram B}
    {U V : Set F} (h : IsShadowDiagramOnOver o p c per U D) (hVU : V ⊆ U) :
    IsShadowDiagramOnOver o p c per V D := by
  refine ⟨?_, fun e ψ hψ x y s hs s' hs' hss hsrc hV hne hlt =>
    h.2 e ψ hψ x y s hs s' hs' hss hsrc (hVU hV) hne hlt⟩
  have h1 := h.1
  ext y
  constructor
  · rintro ⟨hy, hyV⟩
    have h2 : y ∈ {y | ∃ x, ∃ s ∈ window per x, p (c x s) = y} ∩ U :=
      h1 ▸ (⟨hy, hVU hyV⟩ : y ∈ D.carrier ∩ U)
    exact ⟨h2.1, hyV⟩
  · rintro ⟨hy, hyV⟩
    have h2 : y ∈ D.carrier ∩ U :=
      h1.symm ▸ (⟨hy, hVU hyV⟩ : y ∈ {y | ∃ x, ∃ s ∈ window per x, p (c x s) = y} ∩ U)
    exact ⟨h2.1, hyV⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Over the whole surface, the half-twist number of a system of germs is its half-twist
number. -/
theorem isHalfTwistNumberOnOver_univ {h : ℤ} :
    IsHalfTwistNumberOnOver o p g per univ h ↔ IsHalfTwistNumberOn o p g per h := by
  constructor
  · rintro ⟨V, σ, hV, hσ, rfl⟩
    exact ⟨V, σ, fun x => by simpa using hV x, hσ, rfl⟩
  · rintro ⟨V, σ, hV, hσ, rfl⟩
    exact ⟨V, σ, fun x => by simpa using hV x, hσ, rfl⟩

end Skein.RelFibred
