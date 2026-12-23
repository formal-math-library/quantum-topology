/-
The shadow diagram of a core system whose closed picture meets a window in graphs.
-/
import Canon.Lemmas.Diagram.TripleWindow
import Canon.Lemmas.Skein.Fibred.GraphCorners
import Canon.Lemmas.SurfaceDiagram.GraphPicture
import Canon.Lemmas.Skein.Fibred.ShadowUnique

/-!
# Shadow diagrams as graph pictures

Let the shadows of a core system, read in the base chart of a fibre chart and followed by a
linear automorphism of the plane which preserves determinants, meet a window in graphs of
functions of the first coordinate.  Then a shadow diagram of the core system is a graph picture
in this window, for the chart followed by the automorphism; the sign of two graphs at a common
point says which of the two strands is the higher one.

## Main results

* `Skein.Fibred.cornerSet_transLinear`: the pair of corners of two plane curves does not change
  when the chart and the two curves are followed by a linear automorphism of the plane which
  preserves determinants.
* `Skein.Fibred.IsShadowDiagram.mark_eq_of_linear_graphs`: the mark of a shadow diagram at a
  crossing of two branches which are graphs in the base chart followed by such an automorphism.
* `Skein.Fibred.IsShadowDiagram.isGraphPicture_of_isGraphWindow`: a shadow diagram whose closed
  picture meets a window in graphs is a graph picture.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- The pair of corners of two plane curves does not change when the chart and the two curves
are followed by a linear automorphism of the plane which preserves determinants. -/
theorem cornerSet_transLinear (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hS : ∀ a b, planeDet (S a) (S b) = planeDet a b)
    (γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)) (s₁ s₂ η : ℝ) :
    cornerSet (e.transHomeomorph S.toHomeomorph) (fun t => S (γ₁ t)) (fun t => S (γ₂ t))
      s₁ s₂ η = cornerSet e γ₁ γ₂ s₁ s₂ η := by
  have hd : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ),
      deriv (fun t => S (γ t)) s = S (deriv γ s) := fun γ s =>
    congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) (S.comp_fderiv (f := γ) (x := s))
  ext q
  simp only [cornerSet, mem_ofPred_eq, OpenPartialHomeomorph.transHomeomorph_source, hd, hS]
  refine and_congr_right fun _ => exists₂_congr fun a b => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have h : (e.transHomeomorph S.toHomeomorph) q = S (e q) := rfl
  rw [h, ← map_add, ← map_sub, S.injective.eq_iff]

variable {o : Manifold.Orientation I M} {p : M → F} {n : ℕ} {c : Fin n → ℝ → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The mark of a shadow diagram at a crossing of two graphs in a linearly changed chart, the
upper branch first.**  Let the shadows of two different parameter points of a core system with
regular shadows be the point `y`, the first being the upper one in a fibre chart over `e`, and
let the two branches, read in `e` followed by a linear automorphism `S` of the plane which
preserves determinants, run near these parameters along the graphs of `f₁` and `f₂`.  Then the
marked pair of corners of a shadow diagram at `y` is the set where `(y - f₁ x) * (y - f₂ x)`, in
the coordinates of `e` followed by `S`, has the sign of the slope of `f₁` minus the slope of
`f₂` at the crossing. -/
theorem IsShadowDiagram.mark_eq_of_linear_graphs_of_lt [IsManifold (𝓡∂ 2) ∞ F] (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ)
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D) (h : IsFibreChart o p e ψ)
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hS : ∀ a b, planeDet (S a) (S b) = planeDet a b)
    {i j : Fin n} {s s' : ℝ} {y : F} (hi : p (c i s) = y) (hj : p (c j s') = y)
    (hy : y ∈ e.source) (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k))
    (hup : chartHeight ψ (c j s') < chartHeight ψ (c i s)) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ 1 f₁ (e.transHomeomorph S.toHomeomorph y 0))
    (hf₂ : ContDiffAt ℝ 1 f₂ (e.transHomeomorph S.toHomeomorph y 0))
    (hg₁ : ∀ᶠ t in 𝓝 s, e.transHomeomorph S.toHomeomorph (p (c i t)) 1 =
      f₁ (e.transHomeomorph S.toHomeomorph (p (c i t)) 0))
    (hg₂ : ∀ᶠ t in 𝓝 s', e.transHomeomorph S.toHomeomorph (p (c j t)) 1 =
      f₂ (e.transHomeomorph S.toHomeomorph (p (c j t)) 0)) {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ : SignType.sign δ = SignType.sign (deriv f₁ (e.transHomeomorph S.toHomeomorph y 0) -
      deriv f₂ (e.transHomeomorph S.toHomeomorph y 0))) :
    D.mark y = ((fun q => 0 < δ * ((e.transHomeomorph S.toHomeomorph q 1 -
        f₁ (e.transHomeomorph S.toHomeomorph q 0)) * (e.transHomeomorph S.toHomeomorph q 1 -
        f₂ (e.transHomeomorph S.toHomeomorph q 0))) : F → Prop) :
      Filter.Germ (𝓝 y) Prop) := by
  subst hi
  have hs' : p (c j s') ∈ e.source := hj ▸ hy
  obtain ⟨η₀, hη₀, hm⟩ := hD.2 e ψ h i j s s' hj.symm hy hne hup
  have hv : ∀ (l : Fin n) (u : ℝ), p (c l u) ∈ e.source →
      deriv (fun t => S (e (p (c l t)))) u ≠ 0 := by
    intro l u hu
    have hd : deriv (fun t => S (e (p (c l t)))) u = S (deriv (fun t => e (p (c l t))) u) :=
      congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
        (S.comp_fderiv (f := fun t => e (p (c l t))) (x := u))
    rw [hd]
    exact fun h0 => hreg.1 e ψ h l u (mem_univ _) hu (S.injective (by rw [h0, map_zero]))
  have hsm : ∀ (l : Fin n) (u : ℝ), p (c l u) ∈ e.source →
      ∀ᶠ t in 𝓝 u, ContDiffAt ℝ ∞ (fun t => S (e (p (c l t)))) t := fun l u hu =>
    (h.eventually_contDiffAt_comp_core hp hc hu).mono fun t ht =>
      S.contDiff.contDiffAt.comp t ht
  obtain ⟨η₁, hη₁, hev⟩ := eventuallyEq_cornerSet_of_graphs
    (e := e.transHomeomorph S.toHomeomorph) (γ₁ := fun t => S (e (p (c i t))))
    (γ₂ := fun t => S (e (p (c j t)))) (hsm i s hy) (hsm j s' hs')
    hy rfl (by rw [hj]; rfl) (hv i s hy) (hv j s' hs') hf₁ hf₂ hg₁ hg₂ hδ0 hδ
  have h3 : 0 < min η₀ η₁ := lt_min hη₀ hη₁
  have hη : min η₀ η₁ / 2 ∈ Ioo 0 η₀ ∧ min η₀ η₁ / 2 ∈ Ioo 0 η₁ :=
    ⟨⟨by positivity, by linarith [min_le_left η₀ η₁]⟩,
      ⟨by positivity, by linarith [min_le_right η₀ η₁]⟩⟩
  rw [hm _ hη.1]
  have hev' := hev _ hη.2
  rw [cornerSet_transLinear e S hS] at hev'
  exact Filter.Germ.coe_eq.2 hev'

/-- **The mark of a shadow diagram at a crossing of two graphs in a linearly changed chart.**
Let the shadows of two different parameter points of a core system with regular shadows be the
point `y`, and let the two branches, read in the base chart `e` of a fibre chart followed by a
linear automorphism `S` of the plane which preserves determinants, run near these parameters
along the graphs of `f₁` and `f₂`.  Then the marked pair of corners of a shadow diagram at `y`
is the set where `(y - f₁ x) * (y - f₂ x)`, in the coordinates of `e` followed by `S`, has the
sign of the difference of the heights of the two points times the difference of the slopes of
the two graphs at the crossing. -/
theorem IsShadowDiagram.mark_eq_of_linear_graphs [IsManifold (𝓡∂ 2) ∞ F] (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ)
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D) (h : IsFibreChart o p e ψ)
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hS : ∀ a b, planeDet (S a) (S b) = planeDet a b)
    {i j : Fin n} {s s' : ℝ} {y : F} (hi : p (c i s) = y) (hj : p (c j s') = y)
    (hy : y ∈ e.source) (hne : ¬ (i = j ∧ ∃ k : ℤ, s' = s + k)) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiffAt ℝ 1 f₁ (e.transHomeomorph S.toHomeomorph y 0))
    (hf₂ : ContDiffAt ℝ 1 f₂ (e.transHomeomorph S.toHomeomorph y 0))
    (hg₁ : ∀ᶠ t in 𝓝 s, e.transHomeomorph S.toHomeomorph (p (c i t)) 1 =
      f₁ (e.transHomeomorph S.toHomeomorph (p (c i t)) 0))
    (hg₂ : ∀ᶠ t in 𝓝 s', e.transHomeomorph S.toHomeomorph (p (c j t)) 1 =
      f₂ (e.transHomeomorph S.toHomeomorph (p (c j t)) 0)) {δ : ℝ} (hδ0 : δ ≠ 0)
    (hδ : SignType.sign δ = SignType.sign ((chartHeight ψ (c i s) - chartHeight ψ (c j s')) *
      (deriv f₁ (e.transHomeomorph S.toHomeomorph y 0) -
        deriv f₂ (e.transHomeomorph S.toHomeomorph y 0)))) :
    D.mark y = ((fun q => 0 < δ * ((e.transHomeomorph S.toHomeomorph q 1 -
        f₁ (e.transHomeomorph S.toHomeomorph q 0)) * (e.transHomeomorph S.toHomeomorph q 1 -
        f₂ (e.transHomeomorph S.toHomeomorph q 0))) : F → Prop) :
      Filter.Germ (𝓝 y) Prop) := by
  have hprod : (chartHeight ψ (c i s) - chartHeight ψ (c j s')) *
      (deriv f₁ (e.transHomeomorph S.toHomeomorph y 0) -
        deriv f₂ (e.transHomeomorph S.toHomeomorph y 0)) ≠ 0 := by
    intro h0
    rw [h0, sign_zero] at hδ
    exact hδ0 (sign_eq_zero_iff.1 hδ)
  rcases lt_or_gt_of_ne (sub_ne_zero.1 (left_ne_zero_of_mul hprod)) with hlt | hgt
  · -- the second point is the upper one
    have hne' : ¬ (j = i ∧ ∃ k : ℤ, s = s' + k) := by
      rintro ⟨hji, k, hk⟩
      refine hne ⟨hji.symm, -k, ?_⟩
      rw [hk]
      push_cast
      ring
    have hδ' : SignType.sign δ =
        SignType.sign (deriv f₂ (e.transHomeomorph S.toHomeomorph y 0) -
          deriv f₁ (e.transHomeomorph S.toHomeomorph y 0)) := by
      rw [hδ, sign_mul, sign_neg (sub_neg.2 hlt),
        ← neg_sub (deriv f₂ (e.transHomeomorph S.toHomeomorph y 0)), Left.sign_neg]
      simp
    have key := hD.mark_eq_of_linear_graphs_of_lt hp hc hreg h S hS hj hi hy hne' hlt hf₂ hf₁
      hg₂ hg₁ hδ0 hδ'
    rw [key]
    exact Filter.Germ.coe_eq.2 (Eventually.of_forall fun q =>
      congrArg (fun t : ℝ => 0 < δ * t) (mul_comm _ _))
  · have hδ' : SignType.sign δ =
        SignType.sign (deriv f₁ (e.transHomeomorph S.toHomeomorph y 0) -
          deriv f₂ (e.transHomeomorph S.toHomeomorph y 0)) := by
      rw [hδ, sign_mul, sign_pos (sub_pos.2 hgt), one_mul]
    exact hD.mark_eq_of_linear_graphs_of_lt hp hc hreg h S hS hi hj hy hne hgt hf₁ hf₂ hg₁ hg₂
      hδ0 hδ'

/-- (GP) **A shadow diagram whose closed picture meets a window in graphs is a graph picture.**
Let `c` be a core system with regular shadows and `D` a shadow diagram of it.  Let `S` be a
linear automorphism of the plane which preserves determinants, and let `Z` be a system of closed
plane curves of period `2π` which is the closed picture of the shadows of `c` read in the chart
`e` followed by `S`: `Z l (2π s) = S (e (p (c l s)))` at the parameters whose shadow lies over
the closed disc of radius `ρ'` of the chart `e`, while at the other parameters
`S⁻¹ (Z l (2π s))` is outside this disc.  Let `Z` meet a window about `x`, which lies in the
image under `S` of the open disc, in the graphs of functions `f β`, the parameter boxes being
pairwise disjoint, such that at a common point of two graphs strictly inside the window the
graph with the larger index has the larger slope, and let `δ β β' ξ` be `1` if at the common
point over the abscissa `ξ` of the strands `β < β'` the strand `β'` is the higher one in the
fibre chart `ψ`, and `-1` otherwise.  Then `D` is the graph picture of the `f β` with the signs
`δ` in this window of the chart `e` followed by `S`. -/
theorem IsShadowDiagram.isGraphPicture_of_isGraphWindow [IsManifold (𝓡∂ 2) ∞ F]
    (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ)
    {D : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hS : ∀ a b, planeDet (S a) (S b) = planeDet a b)
    {Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hZper : ∀ l, Function.Periodic (Z l) (2 * Real.pi)) {ρ' : ℝ}
    (hin : ∀ l s, p (c l s) ∈ e.symm '' Metric.closedBall 0 ρ' →
      Z l (2 * Real.pi * s) = S (e (p (c l s))))
    (hout : ∀ l s, p (c l s) ∉ e.symm '' Metric.closedBall 0 ρ' →
      ρ' < ‖S.symm (Z l (2 * Real.pi * s))‖)
    {m : ℕ} {x : EuclideanSpace ℝ (Fin 2)} {κ : Fin m → Fin n} {τ : Fin m → ℝ} {w ℓ h : ℝ}
    {ς : Fin m → ℝ} {f : Fin m → ℝ → ℝ}
    (hwin : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - x 0| ≤ ℓ → |z 1 - x 1| ≤ h →
      ‖S.symm z‖ < ρ')
    (hgw : IsGraphWindow Z x κ τ w ℓ h ς f)
    (hdisj : ∀ β β', β ≠ β' →
      ¬ (κ β = κ β' ∧ ∃ k : ℤ, |τ β' + k * (2 * Real.pi) - τ β| ≤ 2 * w))
    (hslope : ∀ β β', β < β' → ∀ ξ, |ξ - x 0| < ℓ → f β ξ = f β' ξ →
      deriv (f β) ξ < deriv (f β') ξ)
    {δ : Fin m → Fin m → ℝ → ℝ}
    (hδ : ∀ β β', β < β' → ∀ t ∈ Icc (τ β - w) (τ β + w), ∀ t' ∈ Icc (τ β' - w) (τ β' + w),
      Z (κ β) t = Z (κ β') t' → |Z (κ β) t 0 - x 0| < ℓ →
      δ β β' (Z (κ β) t 0) = if chartHeight ψ (c (κ β) (t / (2 * Real.pi))) <
        chartHeight ψ (c (κ β') (t' / (2 * Real.pi))) then 1 else -1) :
    IsGraphPicture (e.transHomeomorph S.toHomeomorph) x ℓ h f δ D := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have he' : ∀ q, e.transHomeomorph S.toHomeomorph q = S (e q) := fun q => rfl
  have htar : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ e.target := fun v => by
    rw [hψ.target_eq]
    trivial
  -- a parameter point whose closed picture is a point of the window has this point as shadow
  have key : ∀ q ∈ e.source, |e.transHomeomorph S.toHomeomorph q 0 - x 0| ≤ ℓ →
      |e.transHomeomorph S.toHomeomorph q 1 - x 1| ≤ h → ∀ l t,
      Z l t = e.transHomeomorph S.toHomeomorph q → p (c l (t / (2 * Real.pi))) = q := by
    intro q hq h0 h1 l t hZ
    have ht : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ t hπ
    have hnorm : ‖e q‖ < ρ' := by
      have h2 := hwin _ h0 h1
      rwa [he', S.symm_apply_apply] at h2
    by_cases hmem : p (c l (t / (2 * Real.pi))) ∈ e.symm '' Metric.closedBall 0 ρ'
    · have h2 := hin l _ hmem
      rw [ht, hZ, he'] at h2
      obtain ⟨v, -, hv⟩ := hmem
      have h4 : p (c l (t / (2 * Real.pi))) ∈ e.source := by
        rw [← hv]
        exact e.map_target (htar v)
      exact (e.injOn hq h4 (S.injective h2)).symm
    · have h2 := hout l _ hmem
      rw [ht, hZ, he', S.symm_apply_apply] at h2
      exact absurd hnorm (not_lt.2 h2.le)
  refine ⟨hgw.contDiff, hgw.abs_lt, fun q hq h0 h1 => ⟨fun hqD => ?_, ?_⟩,
    fun i j hij ξ hξ hfij => ?_⟩
  · -- a point of the diagram in the window is on a graph
    rw [hD.1] at hqD
    obtain ⟨l, s, hs⟩ := hqD
    have hnorm : ‖e q‖ < ρ' := by
      have h2 := hwin _ h0 h1
      rwa [he', S.symm_apply_apply] at h2
    have hmem : p (c l s) ∈ e.symm '' Metric.closedBall 0 ρ' :=
      ⟨e q, mem_closedBall_zero_iff.2 hnorm.le, by rw [hs, e.left_inv hq]⟩
    have hZ : Z l (2 * Real.pi * s) = e.transHomeomorph S.toHomeomorph q := by
      rw [hin l s hmem, hs, he']
    obtain ⟨β, hl, k, hk⟩ := hgw.only l (2 * Real.pi * s) (by rw [hZ]; exact h0)
      (by rw [hZ]; exact h1)
    have hZ' : Z (κ β) (2 * Real.pi * s + k * (2 * Real.pi)) =
        e.transHomeomorph S.toHomeomorph q := by
      rw [← hl, (hZper l).int_mul k, hZ]
    have h2 := hgw.eq_graph β _ hk (by rw [hZ']; exact h0)
    rw [hZ'] at h2
    exact ⟨β, h2⟩
  · -- a point of a graph in the window is a point of the diagram
    rintro ⟨β, hβ⟩
    obtain ⟨t, ht, htξ⟩ := hgw.exists_eq β _ h0
    have h2 := hgw.eq_graph β t (Ioo_subset_Icc_self ht) (by rw [htξ]; exact h0)
    have hZ : Z (κ β) t = e.transHomeomorph S.toHomeomorph q := by
      ext k
      fin_cases k
      · exact htξ
      · show Z (κ β) t 1 = e.transHomeomorph S.toHomeomorph q 1
        rw [h2, htξ, hβ]
    rw [hD.1]
    exact ⟨κ β, t / (2 * Real.pi), key q hq h0 h1 (κ β) t hZ⟩
  · -- the mark at a common point of two graphs
    set z : EuclideanSpace ℝ (Fin 2) := !₂[ξ, f i ξ] with hz
    set y : F := (e.transHomeomorph S.toHomeomorph).symm z with hy
    have hys : y ∈ e.source := e.map_target (htar _)
    have hey : e.transHomeomorph S.toHomeomorph y = z := by
      have h2 : y = e.symm (S.symm z) := rfl
      rw [he', h2, e.right_inv (htar _), S.apply_symm_apply]
    have hz0 : z 0 = ξ := by simp [hz]
    have hz1 : z 1 = f i ξ := by simp [hz]
    have h0 : |e.transHomeomorph S.toHomeomorph y 0 - x 0| ≤ ℓ := by
      rw [hey, hz0]
      exact hξ.le
    have h1 : |e.transHomeomorph S.toHomeomorph y 1 - x 1| ≤ h := by
      rw [hey, hz1]
      exact (hgw.abs_lt i ξ hξ.le).le
    obtain ⟨t, ht, htξ⟩ := hgw.exists_eq i ξ hξ.le
    obtain ⟨t', ht', htξ'⟩ := hgw.exists_eq j ξ hξ.le
    have hg := hgw.eq_graph i t (Ioo_subset_Icc_self ht) (by rw [htξ]; exact hξ.le)
    have hg' := hgw.eq_graph j t' (Ioo_subset_Icc_self ht') (by rw [htξ']; exact hξ.le)
    have hZ : Z (κ i) t = z := by
      ext k
      fin_cases k
      · exact htξ.trans hz0.symm
      · show Z (κ i) t 1 = z 1
        rw [hg, htξ, hz1]
    have hZ' : Z (κ j) t' = z := by
      ext k
      fin_cases k
      · exact htξ'.trans hz0.symm
      · show Z (κ j) t' 1 = z 1
        rw [hg', htξ', hz1, hfij]
    have hps : p (c (κ i) (t / (2 * Real.pi))) = y := key y hys h0 h1 (κ i) t (hZ.trans hey.symm)
    have hps' : p (c (κ j) (t' / (2 * Real.pi))) = y :=
      key y hys h0 h1 (κ j) t' (hZ'.trans hey.symm)
    have hne : ¬ (κ i = κ j ∧ ∃ k : ℤ, t' / (2 * Real.pi) = t / (2 * Real.pi) + k) := by
      rintro ⟨hκ, k, hk⟩
      refine hdisj i j hij.ne ⟨hκ, -k, ?_⟩
      have hk' : t' = t + k * (2 * Real.pi) := by
        field_simp at hk
        linarith
      rw [abs_le]
      push_cast
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    -- the heights of the two strands
    have hhne : chartHeight ψ (c (κ i) (t / (2 * Real.pi))) ≠
        chartHeight ψ (c (κ j) (t' / (2 * Real.pi))) :=
      hψ.chartHeight_ne (hψ.mem_range _ (hc.2.2.2.2 _ _) (hps ▸ hys))
        (hψ.mem_range _ (hc.2.2.2.2 _ _) (hps' ▸ hys)) (hps.trans hps'.symm)
        fun heq => hne (hc.2.2.2.1 _ _ _ _ heq)
    have hδv := hδ i j hij t (Ioo_subset_Icc_self ht) t' (Ioo_subset_Icc_self ht')
      (hZ.trans hZ'.symm) (by rw [hZ, hz0]; exact hξ)
    rw [htξ] at hδv
    have hsl := hslope i j hij ξ hξ hfij
    -- near the two parameters the branches run along the graphs
    have hgr : ∀ β, ∀ u₀ ∈ Ioo (τ β - w) (τ β + w), Z (κ β) u₀ = z →
        ∀ᶠ u in 𝓝 (u₀ / (2 * Real.pi)), e.transHomeomorph S.toHomeomorph (p (c (κ β) u)) 1 =
          f β (e.transHomeomorph S.toHomeomorph (p (c (κ β) u)) 0) := by
      intro β u₀ hu₀ hZu
      have hpu : p (c (κ β) (u₀ / (2 * Real.pi))) = y :=
        key y hys h0 h1 (κ β) u₀ (hZu.trans hey.symm)
      have hcont : Continuous fun u => p (c (κ β) u) := hp.continuous_comp_core hc (κ β)
      have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ' ∩
          {v | |S v 0 - x 0| < ℓ}) := by
        refine Metric.isOpen_ball.inter (isOpen_lt ?_ continuous_const)
        exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          S.continuous).sub continuous_const).abs
      have hU : e.source ∩ e ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ρ' ∩
          {v | |S v 0 - x 0| < ℓ}) ∈ 𝓝 y := by
        refine inter_mem (e.open_source.mem_nhds hys)
          ((e.continuousAt hys).preimage_mem_nhds (hopen.mem_nhds ⟨?_, ?_⟩))
        · have h2 := hwin _ h0 h1
          rw [he', S.symm_apply_apply] at h2
          exact mem_ball_zero_iff.2 h2
        · show |S (e y) 0 - x 0| < ℓ
          rw [← he', hey, hz0]
          exact hξ
      have hmul : ContinuousAt (fun u : ℝ => 2 * Real.pi * u) (u₀ / (2 * Real.pi)) := by
        fun_prop
      have hbox : ∀ᶠ u in 𝓝 (u₀ / (2 * Real.pi)), 2 * Real.pi * u ∈ Ioo (τ β - w) (τ β + w) :=
        hmul.eventually (isOpen_Ioo.mem_nhds (by
          show 2 * Real.pi * (u₀ / (2 * Real.pi)) ∈ Ioo (τ β - w) (τ β + w)
          rw [mul_div_cancel₀ u₀ hπ]
          exact hu₀))
      filter_upwards [hbox, hcont.continuousAt.preimage_mem_nhds (by rw [hpu]; exact hU)]
        with u hu hUu
      obtain ⟨hus, hub, huℓ⟩ := hUu
      have hmem : p (c (κ β) u) ∈ e.symm '' Metric.closedBall 0 ρ' :=
        ⟨e (p (c (κ β) u)), Metric.ball_subset_closedBall hub, e.left_inv hus⟩
      have hZu' := hin (κ β) u hmem
      have h2 := hgw.eq_graph β _ (Ioo_subset_Icc_self hu) (by rw [hZu']; exact huℓ.le)
      rwa [hZu'] at h2
    have hey0 : e.transHomeomorph S.toHomeomorph y 0 = ξ := by rw [hey, hz0]
    have hδ0 : δ i j ξ ≠ 0 := by
      rw [hδv]
      split_ifs <;> norm_num
    have hδs : SignType.sign (δ i j ξ) = SignType.sign
        ((chartHeight ψ (c (κ i) (t / (2 * Real.pi))) -
          chartHeight ψ (c (κ j) (t' / (2 * Real.pi)))) *
        (deriv (f i) (e.transHomeomorph S.toHomeomorph y 0) -
          deriv (f j) (e.transHomeomorph S.toHomeomorph y 0))) := by
      rw [hey0, hδv]
      split_ifs with hlt
      · rw [sign_pos one_pos, sign_pos (mul_pos_of_neg_of_neg (sub_neg.2 hlt) (sub_neg.2 hsl))]
      · have hgt : chartHeight ψ (c (κ j) (t' / (2 * Real.pi))) <
            chartHeight ψ (c (κ i) (t / (2 * Real.pi))) :=
          lt_of_le_of_ne (not_lt.1 hlt) hhne.symm
        rw [sign_neg (by norm_num : (-1 : ℝ) < 0),
          sign_neg (mul_neg_of_pos_of_neg (sub_pos.2 hgt) (sub_neg.2 hsl))]
    exact hD.mark_eq_of_linear_graphs hp hc hreg hψ S hS hps hps' hys hne
      ((hgw.contDiff i).contDiffAt.of_le (by simp)) ((hgw.contDiff j).contDiffAt.of_le (by simp))
      (hgr i t ht hZ) (hgr j t' ht' hZ') hδ0 hδs

end Skein.Fibred
