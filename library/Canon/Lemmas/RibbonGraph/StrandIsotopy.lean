/-
Isotopies of diagrams made of framed curves, given by smooth families of the curves.
-/
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# Isotopies along families of framed curves

A diagram whose ribbons are finitely many curves parametrised by the height, with constant
horizontal framing vectors, is isotopic to every diagram obtained by moving the curves and their
framings in a smooth family that stays embedded and is fixed near the two faces of the cube.

* `RibbonGraphB.strandPush`: the deformation of space that carries the curves of the start to
  the curves at time `u`; near the `i`-th curve it adds to a point the displacement of the curve
  at the height of the point and, in proportion to the coordinate of the point along the
  framing vector, the change of the framing.
* `RibbonGraphB.Diagram.exists_isotopic_of_curves`: the isotopy.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-- The coordinate of the point `q` of space along the horizontal vector `n`, measured from the
point of the curve `γ` whose parameter is the height of `q`. -/
def strandCoord (γ : ℝ → ℝ × ℝ × ℝ) (n q : ℝ × ℝ × ℝ) : ℝ :=
  ((q.1 - (γ q.2.2).1) * n.1 + (q.2.1 - (γ q.2.2).2.1) * n.2.1) / (n.1 ^ 2 + n.2.1 ^ 2)

/-- The coordinate along `n` vanishes on a curve parametrised by the height. -/
theorem strandCoord_self {γ : ℝ → ℝ × ℝ × ℝ} (n : ℝ × ℝ × ℝ) {τ : ℝ} (hγ : (γ τ).2.2 = τ) :
    strandCoord γ n (γ τ) = 0 := by
  simp [strandCoord, hγ]

/-- The coordinate along the horizontal vector `n` of the point `γ τ + ε • n`. -/
theorem strandCoord_add_smul {γ : ℝ → ℝ × ℝ × ℝ} {n : ℝ × ℝ × ℝ} (hn : n.2.2 = 0)
    (hn' : n.1 ^ 2 + n.2.1 ^ 2 ≠ 0) {τ : ℝ} (hγ : (γ τ).2.2 = τ) (ε : ℝ) :
    strandCoord γ n (γ τ + ε • n) = ε := by
  have h1 : (γ τ + ε • n).2.2 = τ := by
    simp [hγ, hn]
  rw [strandCoord, h1]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    add_sub_cancel_left]
  field_simp

/-- The coordinate along `n` from a smooth curve is a smooth function on space. -/
theorem contDiff_strandCoord {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) (n : ℝ × ℝ × ℝ) :
    ContDiff ℝ ∞ (strandCoord γ n) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => γ q.2.2 := hγ.comp contDiff_snd.snd
  exact (((contDiff_fst.sub h1.fst).mul contDiff_const).add
    ((contDiff_snd.fst.sub h1.snd.fst).mul contDiff_const)).div_const _

variable {ι : Type*} [Fintype ι]

/-- The displacement at the point `q` that belongs to the curve `γ₀` framed by `n` when it moves
to the curve `γ` framed by `ν`, the framing having been `ν₀`: the displacement of the curve at
the height of `q` and, in proportion to the coordinate of `q` along `n`, the change of the
framing at that height. -/
def strandShift (γ₀ γ ν₀ ν : ℝ → ℝ × ℝ × ℝ) (n q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (γ q.2.2 - γ₀ q.2.2) + strandCoord γ₀ n q • (ν q.2.2 - ν₀ q.2.2)

/-- The deformation of space, at the time `u`, that carries the curves `Γ i 0` with the framings
`N i 0` to the curves `Γ i u` with the framings `N i u`: every point is moved by the sum of the
displacements that belong to the curves, each cut off by the function `χ i`. -/
def strandPush (χ : ι → ℝ × ℝ × ℝ → ℝ) (Γ N : ι → ℝ → ℝ → ℝ × ℝ × ℝ) (n : ι → ℝ × ℝ × ℝ)
    (u : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  q + ∑ i, χ i q • strandShift (Γ i 0) (Γ i u) (N i 0) (N i u) (n i) q

variable {χ : ι → ℝ × ℝ × ℝ → ℝ} {Γ N : ι → ℝ → ℝ → ℝ × ℝ × ℝ} {n : ι → ℝ × ℝ × ℝ}

/-- The deformation is smooth in the time and the point together. -/
theorem contDiff_strandPush (hχ : ∀ i, ContDiff ℝ ∞ (χ i))
    (hΓ : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => Γ i z.1 z.2)
    (hN : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => N i z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => strandPush χ Γ N n z.1 z.2 := by
  refine contDiff_snd.add (ContDiff.sum fun i _ => ?_)
  have hh : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 := contDiff_snd.snd.snd
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Γ i z.1 z.2.2.2 :=
    (hΓ i).comp (contDiff_fst.prodMk hh)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Γ i 0 z.2.2.2 :=
    (hΓ i).comp (contDiff_const.prodMk hh)
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => N i z.1 z.2.2.2 :=
    (hN i).comp (contDiff_fst.prodMk hh)
  have h4 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => N i 0 z.2.2.2 :=
    (hN i).comp (contDiff_const.prodMk hh)
  have h5 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => strandCoord (Γ i 0) (n i) z.2 :=
    (contDiff_strandCoord ((hΓ i).comp (contDiff_const.prodMk contDiff_id)) (n i)).comp
      contDiff_snd
  exact ((hχ i).comp contDiff_snd).smul ((h1.sub h2).add (h5.smul (h3.sub h4)))

/-- At the time `0` the deformation is the identity. -/
theorem strandPush_zero (q : ℝ × ℝ × ℝ) : strandPush χ Γ N n 0 q = q := by
  simp [strandPush, strandShift]

/-- The deformation fixes every point at whose height no curve and no framing has moved. -/
theorem strandPush_of_eq {u : ℝ} {q : ℝ × ℝ × ℝ}
    (h : ∀ i, Γ i u q.2.2 = Γ i 0 q.2.2 ∧ N i u q.2.2 = N i 0 q.2.2) :
    strandPush χ Γ N n u q = q := by
  simp [strandPush, strandShift, (h _).1, (h _).2]

/-- The deformation fixes every point at which all the cut-off functions vanish. -/
theorem strandPush_of_cutoff {u : ℝ} {q : ℝ × ℝ × ℝ} (h : ∀ i, χ i q = 0) :
    strandPush χ Γ N n u q = q := by
  simp [strandPush, h]

/-- Near a point where the `i`-th cut-off function is `1` and the others vanish, or where no
curve and no framing has moved at the heights nearby, the deformation adds the displacement
that belongs to the `i`-th curve. -/
theorem eventually_strandPush_eq {u : ℝ} {q₀ : ℝ × ℝ × ℝ} (i : ι)
    (h : (∀ᶠ q in 𝓝 q₀, χ i q = 1 ∧ ∀ j, j ≠ i → χ j q = 0) ∨
      ∀ᶠ q in 𝓝 q₀, ∀ j, Γ j u q.2.2 = Γ j 0 q.2.2 ∧ N j u q.2.2 = N j 0 q.2.2) :
    ∀ᶠ q in 𝓝 q₀, strandPush χ Γ N n u q =
      q + strandShift (Γ i 0) (Γ i u) (N i 0) (N i u) (n i) q := by
  rcases h with h | h
  · filter_upwards [h] with q hq
    rw [strandPush, Finset.sum_eq_single i]
    · rw [hq.1, one_smul]
    · intro j _ hj
      rw [hq.2 j hj, zero_smul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · filter_upwards [h] with q hq
    rw [strandPush_of_eq hq]
    simp [strandShift, (hq i).1, (hq i).2]

/-- Under the hypothesis of `RibbonGraphB.eventually_strandPush_eq` at the point `Γ i 0 τ` of a
curve parametrised by the height, the deformation carries the `i`-th curve of the start to the
`i`-th curve at the time `u`, for all parameters near `τ`. -/
theorem eventually_strandPush_curve {u τ : ℝ} (i : ι) (hc : Continuous (Γ i 0))
    (hheight : ∀ τ, (Γ i 0 τ).2.2 = τ)
    (h : (∀ᶠ q in 𝓝 (Γ i 0 τ), χ i q = 1 ∧ ∀ j, j ≠ i → χ j q = 0) ∨
      ∀ᶠ q in 𝓝 (Γ i 0 τ), ∀ j, Γ j u q.2.2 = Γ j 0 q.2.2 ∧ N j u q.2.2 = N j 0 q.2.2) :
    ∀ᶠ τ' in 𝓝 τ, strandPush χ Γ N n u (Γ i 0 τ') = Γ i u τ' := by
  filter_upwards [hc.continuousAt.eventually (eventually_strandPush_eq (n := n) i h)] with τ' hτ'
  rw [hτ', strandShift, strandCoord_self (n i) (hheight τ'), zero_smul, add_zero, hheight τ']
  abel

/-- Under the same hypothesis, and if the deformation is differentiable, its derivative at the
point `Γ i 0 τ` carries the velocity of the `i`-th curve of the start to the velocity of the
`i`-th curve at the time `u`. -/
theorem fderiv_strandPush_deriv {u τ : ℝ} (i : ι)
    (hd : Differentiable ℝ (strandPush χ Γ N n u)) (hc : Differentiable ℝ (Γ i 0))
    (hheight : ∀ τ, (Γ i 0 τ).2.2 = τ)
    (h : (∀ᶠ q in 𝓝 (Γ i 0 τ), χ i q = 1 ∧ ∀ j, j ≠ i → χ j q = 0) ∨
      ∀ᶠ q in 𝓝 (Γ i 0 τ), ∀ j, Γ j u q.2.2 = Γ j 0 q.2.2 ∧ N j u q.2.2 = N j 0 q.2.2) :
    fderiv ℝ (strandPush χ Γ N n u) (Γ i 0 τ) (deriv (Γ i 0) τ) = deriv (Γ i u) τ := by
  rw [← deriv_comp_space (hd _) (hc _)]
  exact Filter.EventuallyEq.deriv_eq (eventually_strandPush_curve i hc.continuous hheight h)

/-- Under the same hypothesis, and if the deformation is differentiable, its derivative at the
point `Γ i 0 τ` carries the horizontal framing vector `n i` of the `i`-th curve of the start to
the framing vector of the `i`-th curve at the time `u`. -/
theorem fderiv_strandPush_framing {u τ : ℝ} (i : ι)
    (hd : Differentiable ℝ (strandPush χ Γ N n u)) (hheight : ∀ τ, (Γ i 0 τ).2.2 = τ)
    (hn : (n i).2.2 = 0) (hn' : (n i).1 ^ 2 + (n i).2.1 ^ 2 ≠ 0) (hN0 : N i 0 τ = n i)
    (h : (∀ᶠ q in 𝓝 (Γ i 0 τ), χ i q = 1 ∧ ∀ j, j ≠ i → χ j q = 0) ∨
      ∀ᶠ q in 𝓝 (Γ i 0 τ), ∀ j, Γ j u q.2.2 = Γ j 0 q.2.2 ∧ N j u q.2.2 = N j 0 q.2.2) :
    fderiv ℝ (strandPush χ Γ N n u) (Γ i 0 τ) (n i) = N i u τ := by
  -- the straight line through the point of the curve in the direction of the framing vector
  let c : ℝ → ℝ × ℝ × ℝ := fun ε => Γ i 0 τ + ε • n i
  have hc : HasDerivAt c (n i) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε • n i) (n i) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (n i)
    exact h1.const_add (Γ i 0 τ)
  have hc0 : c 0 = Γ i 0 τ := by simp [c]
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), strandPush χ Γ N n u (c ε) = Γ i u τ + ε • N i u τ := by
    have h1 : ∀ᶠ q in 𝓝 (c 0), strandPush χ Γ N n u q =
        q + strandShift (Γ i 0) (Γ i u) (N i 0) (N i u) (n i) q := by
      rw [hc0]
      exact eventually_strandPush_eq i h
    filter_upwards [hc.continuousAt.eventually h1] with ε hε
    have h2 : (c ε).2.2 = τ := by
      simp [c, hheight τ, hn]
    rw [hε, strandShift, h2, strandCoord_add_smul hn hn' (hheight τ), hN0]
    simp only [c, smul_sub]
    abel
  have h3 : deriv (fun ε => strandPush χ Γ N n u (c ε)) 0 = N i u τ := by
    rw [Filter.EventuallyEq.deriv_eq hev]
    have h4 : HasDerivAt (fun ε : ℝ => ε • N i u τ) (N i u τ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (N i u τ)
    exact (h4.const_add (Γ i u τ)).deriv
  rw [deriv_comp_space (hd _) hc.differentiableAt, hc.deriv, hc0] at h3
  exact h3

variable {C : Type u} [Category.{v} C]

/-- The image of the figure of a ribbon along a curve under a map of space that carries the
curve to a second curve and whose derivative carries the velocities of the first curve to the
velocities of the second and the framing vectors of the first to those of the second. -/
theorem curveFigure_map {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} (σ : ℝ) (X : C)
    (h1 : ∀ s ∈ Icc (0 : ℝ) 1, Θ (γ s) = γ' s)
    (h2 : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ Θ (γ s) (deriv γ s) = deriv γ' s)
    (h3 : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ Θ (γ s) (ν s) = ν' s) :
    (curveFigure γ ν σ X).map Θ = curveFigure γ' ν' σ X := by
  refine Prod.ext ?_ ?_
  · ext z
    constructor
    · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
      refine ⟨s, hs, a, ha, b, hb, e, ?_⟩
      simp only [map_add, map_smul, h1 s hs, h2 s hs, h3 s hs]
    · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
      refine ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, ?_⟩
      simp only [map_add, map_smul, h1 s hs, h2 s hs, h3 s hs]
  · simp [Figure.map, curveFigure]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- Isotopy along a family of framed curves. Let the figure of the diagram `D` be the union of
the ribbons along finitely many curves `Γ i 0`, each parametrised by the height and framed by
a constant horizontal vector `n i`. Let `Γ i u` and `N i u` be smooth families of curves and of
vector fields along them that start at these curves and framings and do not move near the two
ends. If at every time of `[0, 1]` the curves are embedded and pairwise disjoint for parameters
in `[0, 1]`, lie in the open cube for parameters in the open interval, and have framing vectors
independent of their velocities, then the union of the ribbons along the curves `Γ i 1` framed
by `N i 1`, with the same colours and directions, is the figure of a diagram, and `D` is
isotopic to it. -/
theorem Diagram.exists_isotopic_of_curves {A B : Boundary C} {ι : Type*} [Finite ι]
    (D : Diagram A B) (σ : ι → ℝ) (hσ : ∀ i, σ i ≠ 0) (X : ι → C)
    (Γ N : ι → ℝ → ℝ → ℝ × ℝ × ℝ) (hΓ : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => Γ i z.1 z.2)
    (hN : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => N i z.1 z.2)
    (hD : D.figure = ⨆ i, curveFigure (Γ i 0) (N i 0) (σ i) (X i))
    (hheight : ∀ i τ, (Γ i 0 τ).2.2 = τ) (n : ι → ℝ × ℝ × ℝ) (hn : ∀ i, (n i).2.2 = 0)
    (hN0 : ∀ i τ, N i 0 τ = n i)
    (hends : ∃ δ > 0, ∀ i u τ, (τ ≤ δ ∨ 1 - δ ≤ τ) → Γ i u τ = Γ i 0 τ ∧ N i u τ = N i 0 τ)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      Γ i u τ = Γ j u τ' → i = j ∧ τ = τ')
    (hind : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ τ ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![deriv (Γ i u) τ, N i u τ])
    (hcube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ τ ∈ Ioo (0 : ℝ) 1, Γ i u τ ∈ openCube) :
    ∃ D' : Diagram A B,
      D'.figure = (⨆ i, curveFigure (Γ i 1) (N i 1) (σ i) (X i)) ∧
      ∃ H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, D.IsIsotopy H D' := by
  classical
  cases nonempty_fintype ι
  obtain ⟨δ, hδ, hends⟩ := hends
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the middle parts of the curves of the start
  let K : ι → Set (ℝ × ℝ × ℝ) := fun i => Γ i 0 '' Icc (δ / 2) (1 - δ / 2)
  have hsub : Icc (δ / 2) (1 - δ / 2) ⊆ Ioo (0 : ℝ) 1 := fun τ hτ =>
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hΓ0 : ∀ i, ContDiff ℝ ∞ (Γ i 0) := fun i =>
    (hΓ i).comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ i, IsCompact (K i) := fun i => isCompact_Icc.image (hΓ0 i).continuous
  have hKK : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    rw [disjoint_left]
    rintro _ ⟨τ, hτ, rfl⟩ ⟨τ', hτ', h⟩
    exact hij (hinj 0 h01 i j τ (Ioo_subset_Icc_self (hsub hτ)) τ'
      (Ioo_subset_Icc_self (hsub hτ')) h.symm).1
  have hopen : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  have hKF : ∀ i, Disjoint (K i) (openCubeᶜ : Set (ℝ × ℝ × ℝ)) := by
    intro i
    rw [disjoint_compl_right_iff_subset]
    rintro _ ⟨τ, hτ, rfl⟩
    exact hcube 0 h01 i τ (hsub hτ)
  obtain ⟨χ, hχ, -, hχ1, hχF, hχ0, -⟩ := exists_contDiff_cutoffs hK hopen.isClosed_compl hKK hKF
  have hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => strandPush χ Γ N n z.1 z.2 :=
    contDiff_strandPush hχ hΓ hN
  have hHu : ∀ u, Differentiable ℝ (strandPush χ Γ N n u) := fun u =>
    (contDiff_slice hH u).differentiable (by simp)
  -- the framing vectors of the start are not zero
  have hn' : ∀ i, (n i).1 ^ 2 + (n i).2.1 ^ 2 ≠ 0 := by
    intro i h0
    have h1 : (n i).1 = 0 := by nlinarith [sq_nonneg (n i).1, sq_nonneg (n i).2.1]
    have h2 : (n i).2.1 = 0 := by nlinarith [sq_nonneg (n i).1, sq_nonneg (n i).2.1]
    have h3 : n i = 0 := Prod.ext h1 (Prod.ext h2 (hn i))
    have h4 := (hind 0 h01 i 0 h01).ne_zero 1
    rw [hN0, h3] at h4
    exact h4 rfl
  -- near each point of a curve one cut-off function is `1` and the others vanish, or nothing
  -- moves at the heights nearby
  have hloc : ∀ u i, ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ᶠ q in 𝓝 (Γ i 0 τ), χ i q = 1 ∧ ∀ j, j ≠ i → χ j q = 0) ∨
        ∀ᶠ q in 𝓝 (Γ i 0 τ), ∀ j, Γ j u q.2.2 = Γ j 0 q.2.2 ∧ N j u q.2.2 = N j 0 q.2.2 := by
    intro u i τ _
    by_cases hmid : τ ∈ Icc (δ / 2) (1 - δ / 2)
    · left
      have hmem : Γ i 0 τ ∈ K i := mem_image_of_mem _ hmid
      have h1 : ∀ᶠ q in 𝓝 (Γ i 0 τ), χ i q = 1 := (hχ1 i).filter_mono (nhds_le_nhdsSet hmem)
      have h2 : ∀ᶠ q in 𝓝 (Γ i 0 τ), ∀ j, j ≠ i → χ j q = 0 := by
        rw [Filter.eventually_all]
        intro j
        by_cases hj : j = i
        · exact Filter.Eventually.of_forall fun q h => absurd hj h
        · exact ((hχ0 j i hj).filter_mono (nhds_le_nhdsSet hmem)).mono fun q hq _ => hq
      exact h1.and h2
    · right
      rw [mem_Icc, not_and_or, not_le, not_le] at hmid
      rcases hmid with hlow | hhigh
      · have ho : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 < δ} :=
          isOpen_lt continuous_snd.snd continuous_const
        have hmem : Γ i 0 τ ∈ {q : ℝ × ℝ × ℝ | q.2.2 < δ} := by
          show (Γ i 0 τ).2.2 < δ
          rw [hheight]
          linarith
        filter_upwards [ho.mem_nhds hmem] with q hq j
        exact hends j u q.2.2 (Or.inl (le_of_lt hq))
      · have ho : IsOpen {q : ℝ × ℝ × ℝ | 1 - δ < q.2.2} :=
          isOpen_lt continuous_const continuous_snd.snd
        have hmem : Γ i 0 τ ∈ {q : ℝ × ℝ × ℝ | 1 - δ < q.2.2} := by
          show 1 - δ < (Γ i 0 τ).2.2
          rw [hheight]
          linarith
        filter_upwards [ho.mem_nhds hmem] with q hq j
        exact hends j u q.2.2 (Or.inr (le_of_lt hq))
  -- the points of the diagram are the points of the curves of the start
  have hDsnd : D.figure.2 = ∅ := by
    rw [hD, Prod.snd_iSup]
    simp [curveFigure]
  have hsupp : ∀ p ∈ D.support, ∃ i, ∃ τ ∈ Icc (0 : ℝ) 1, p = Γ i 0 τ := by
    intro p hp
    rcases D.mem_support_iff_figure.1 hp with ⟨z, hz, rfl⟩ | ⟨w, hw, -⟩
    · rw [hD, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, s, hs, a, -, b, -, e, rfl⟩ := hz
      exact ⟨i, s, hs, rfl⟩
    · rw [hDsnd] at hw
      exact absurd hw (notMem_empty _)
  -- the deformation on the curves
  have hon : ∀ u i, ∀ τ ∈ Icc (0 : ℝ) 1, strandPush χ Γ N n u (Γ i 0 τ) = Γ i u τ :=
    fun u i τ hτ => (eventually_strandPush_curve i (hΓ0 i).continuous (hheight i)
      (hloc u i τ hτ)).self_of_nhds
  have htan : ∀ u i, ∀ τ ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (strandPush χ Γ N n u) (Γ i 0 τ) (deriv (Γ i 0) τ) = deriv (Γ i u) τ :=
    fun u i τ hτ => fderiv_strandPush_deriv i (hHu u) ((hΓ0 i).differentiable (by simp))
      (hheight i) (hloc u i τ hτ)
  have hfr : ∀ u i, ∀ τ ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (strandPush χ Γ N n u) (Γ i 0 τ) (N i 0 τ) = N i u τ := by
    intro u i τ hτ
    rw [hN0]
    exact fderiv_strandPush_framing i (hHu u) (hheight i) (hn i) (hn' i) (hN0 i τ)
      (hloc u i τ hτ)
  have hfig : ∀ u, D.figure.map (strandPush χ Γ N n u) =
      ⨆ i, curveFigure (Γ i u) (N i u) (σ i) (X i) := by
    intro u
    rw [hD, Figure.map_iSup]
    exact iSup_congr fun i => curveFigure_map (σ i) (X i) (hon u i) (htan u i) (hfr u i)
  -- the hypotheses of `Diagram.isIsotopy_of_maps`
  have key : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (strandPush χ Γ N n t) D.support ∧
      (∃ δ > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ δ ∨ 1 - δ ≤ p.2.2) → strandPush χ Γ N n t p = p) ∧
      (∀ p ∈ D.support, p ∈ openCube → strandPush χ Γ N n t p ∈ openCube) ∧
      ∀ z ∈ D.figure.1, LinearIndependent ℝ ![fderiv ℝ (strandPush χ Γ N n t) z.1 z.2.1,
        fderiv ℝ (strandPush χ Γ N n t) z.1 z.2.2.1] := by
    intro t ht
    refine ⟨?_, ⟨δ, hδ, fun p hp => strandPush_of_eq fun i => hends i t p.2.2 hp⟩, ?_, ?_⟩
    · intro p hp p' hp' hpp'
      obtain ⟨i, τ, hτ, rfl⟩ := hsupp p hp
      obtain ⟨j, τ', hτ', rfl⟩ := hsupp p' hp'
      rw [hon t i τ hτ, hon t j τ' hτ'] at hpp'
      obtain ⟨rfl, rfl⟩ := hinj t ht i j τ hτ τ' hτ' hpp'
      rfl
    · intro p hp hpc
      obtain ⟨i, τ, hτ, rfl⟩ := hsupp p hp
      rw [hon t i τ hτ]
      have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by
        have := hpc.2
        rwa [hheight] at this
      exact hcube t ht i τ hτ'
    · intro z hz
      rw [hD, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, s, hs, a, ha, b, hb, e, rfl⟩ := hz
      simp only [map_add, map_smul, htan t i s hs, hfr t i s hs]
      have h1 := LinearIndependent.pair_iff.1 (hind t ht i s hs)
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      have h2 := h1 (x * (a * σ i) + y * e) (y * b) (by
        rw [← hxy]
        module)
      have hy : y = 0 := (mul_eq_zero.1 h2.2).resolve_right hb.ne'
      have hx : x = 0 := by
        have h3 := h2.1
        rw [hy, zero_mul, add_zero] at h3
        exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero ha.ne' (hσ i))
      exact ⟨hx, hy⟩
  have hout : ∀ t, ∀ p ∉ openCube, strandPush χ Γ N n t p = p := fun t p hp =>
    strandPush_of_cutoff fun i => (hχF i).self_of_nhdsSet p hp
  obtain ⟨hinj1, hface1, hcube1, hstrand1⟩ := key 1 h11
  have hE := D.isEmpty_coupons_of_figure hDsnd
  obtain ⟨D', hD'⟩ := D.exists_map (contDiff_slice hH 1) hinj1 hface1 hcube1 hstrand1
    (fun c => hE.elim c) (fun c => hE.elim c)
  exact ⟨D', hD'.trans (hfig 1), _, Diagram.isIsotopy_of_maps hH (fun p => strandPush_zero p) hout
    (fun t ht => ⟨(key t ht).1, (key t ht).2.1, (key t ht).2.2.1, (key t ht).2.2.2,
      fun c => hE.elim c, fun c => hE.elim c⟩) hD'⟩

end RibbonGraphB

end
