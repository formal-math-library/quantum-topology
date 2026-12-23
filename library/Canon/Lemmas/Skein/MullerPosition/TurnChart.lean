/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.FreePoints
import Canon.Lemmas.Skein.Wall.StraightWindow
import Canon.Lemmas.Skein.Wall.HeightShear
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# Charts along free pieces of shadows

Along a short piece of a shadow free of double points there is a chart with true heights in
which the piece runs along the first axis and no other point of the cores lies over a rectangle
about it.  These are the windows in which full turns are traded for curls.

## Main definitions and results

* `Skein.KRel.turnRect e`: the rectangle `|x| ≤ 3`, `|y| ≤ 2` of a chart, on the surface.
* `Skein.KRel.IsTurnWindow`: such a chart.
* `Skein.KRel.exists_isTurnWindow`: it exists about every parameter of a free interval, inside
  any neighbourhood of the point.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n m : ℕ}

/-- The rectangle `|x| ≤ 3`, `|y| ≤ 2` of a chart, as a set of points of the surface. -/
def turnRect (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) : Set S :=
  e.symm '' {w | |w 0| ≤ 3 ∧ |w 1| ≤ 2}

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- A window for a turn about the parameter `s₀` of the core `k`: a chart with true heights in
which the shadow is `x ↦ (x, 0)` at the parameters `s₀ + ℓ x`, and over whose rectangle there is
no other point of the cores. -/
structure IsTurnWindow (o : Manifold.Orientation (𝓡∂ 2) S) (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) (k : Fin n ⊕ Fin m) (s₀ ℓ : ℝ)
    (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) : Prop where
  /-- It is a chart with true heights. -/
  wallChart : IsWallChart o {x | x ∈ e.source ∧ e x 0 = 0} e ψ
  /-- The scale is positive. -/
  len_pos : 0 < ℓ
  /-- The window is shorter than a period. -/
  len_lt : 8 * ℓ < 1
  /-- The window consists of inner parameters. -/
  inner : Icc (s₀ - 4 * ℓ) (s₀ + 4 * ℓ) ⊆ innerDom k
  /-- The shadow is straight in the window. -/
  straight : ∀ x ∈ Icc (-4 : ℝ) 4, coreShadow c a k (s₀ + ℓ * x) = e.symm !₂[x, 0]
  /-- Nothing else lies over the rectangle. -/
  alone : ∀ k', ∀ t ∈ coreDom (n := n) (m := m) k', coreShadow c a k' t ∈ turnRect e →
    ∃ x ∈ Icc (-3 : ℝ) 3, SameParam k' k t (s₀ + ℓ * x)

variable {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {o : Manifold.Orientation (𝓡∂ 2) S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The cores off an interval of one of them have compact shadow. -/
theorem IsTangleGerm.isCompact_shadow_off (hg : IsTangleGerm (𝓡∂ 2) X c a) (k : Fin n ⊕ Fin m)
    (α β : ℝ) :
    IsCompact (⋃ k', coreShadow c a k' '' {t | t ∈ Icc (0 : ℝ) 1 ∧
      ∀ z : ℤ, (k' = k ∧ (z = 0 ∨ k'.isLeft)) → t + z ∉ Ioo α β}) := by
  refine isCompact_iUnion fun k' => IsCompact.image_of_continuousOn ?_ ?_
  · refine isCompact_Icc.of_isClosed_subset ?_ fun t ht => ht.1
    simp only [ofPred_and, ofPred_forall]
    refine isClosed_Icc.inter (isClosed_iInter fun z => isClosed_iInter fun _ => ?_)
    exact (isOpen_Ioo.preimage (continuous_id.add continuous_const)).isClosed_compl
  · refine (hg.contMDiffOn_coreShadow k').continuousOn.mono fun t ht => ?_
    cases k' with
    | inl i => exact mem_univ t
    | inr j => exact ht.1

/-- **Windows exist.**  About every parameter in the interior of a free interval of a generic
shadow, inside every neighbourhood of its point, there is a window of arbitrarily small scale. -/
theorem exists_isTurnWindow [T2Space S] (hg : IsTangleGerm (𝓡∂ 2) X c a) {k : Fin n ⊕ Fin m}
    {α β s₀ ρ : ℝ} (hs₀ : s₀ ∈ Ioo α β) (hαβ : Icc α β ⊆ innerDom k)
    (himm : ∀ s ∈ Icc α β, shadowDeriv c a k s ≠ 0)
    (hfree : ∀ s ∈ Icc α β, ∀ k', ∀ t ∈ coreDom (n := n) (m := m) k',
      coreShadow c a k' t = coreShadow c a k s → SameParam k' k t s)
    {U : Set S} (hU : U ∈ 𝓝 (coreShadow c a k s₀)) (hρ : 0 < ρ) :
    ∃ (ℓ : ℝ) (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ),
      IsTurnWindow o c a k s₀ ℓ e ψ ∧ e.source ⊆ U ∧ 4 * ℓ ≤ ρ := by
  classical
  have hs₀' : s₀ ∈ innerDom k := hαβ (Ioo_subset_Icc_self hs₀)
  set γ : ℝ → S := coreShadow c a k with hγ
  obtain ⟨e₀, ψ₀, hψ₀, hh₀, hxe, hex, heU⟩ := Fibred.exists_isFibreChart_height (by simp) o
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2
      (hg.notMem_boundary_of_mem_innerDom hs₀')) hU
  have hW₀ : IsWallChart o {x | x ∈ e₀.source ∧ e₀ x 0 = 0} e₀ ψ₀ :=
    ⟨hψ₀, hh₀, fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩⟩
  -- the shadow in the chart
  set N : Set ℝ := Ioo α β ∩ γ ⁻¹' e₀.source with hN
  have hγc : ∀ s ∈ Icc α β, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ s := fun s hs =>
    hg.contMDiffAt_coreShadow (hαβ hs)
  have hNs : N ∈ 𝓝 s₀ := Filter.inter_mem (Ioo_mem_nhds hs₀.1 hs₀.2)
    ((hγc s₀ (Ioo_subset_Icc_self hs₀)).continuousAt.preimage_mem_nhds
      (e₀.open_source.mem_nhds hxe))
  have hesm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e₀ e₀.source :=
    hW₀.contMDiffOn_chart
  have hes : ∀ s ∈ N, ContDiffAt ℝ ∞ (fun r => e₀ (γ r)) s := fun s hs =>
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (f := γ) s
      (hesm.contMDiffAt (e₀.open_source.mem_nhds hs.2))
      (hγc s (Ioo_subset_Icc_self hs.1)))
  set v : EuclideanSpace ℝ (Fin 2) := deriv (fun r => e₀ (γ r)) s₀ with hv
  have hv0 : v ≠ 0 := by
    intro hz
    refine himm s₀ (Ioo_subset_Icc_self hs₀) ?_
    rw [shadowDeriv_eq_mfderiv hs₀']
    have hev : γ =ᶠ[𝓝 s₀] e₀.symm ∘ fun r => e₀ (γ r) :=
      Filter.mem_of_superset hNs fun r hr => (e₀.left_inv hr.2).symm
    rw [hev.mfderiv_eq, mfderiv_comp s₀
      ((hW₀.contMDiff_symm).mdifferentiable (by simp) _)
      ((hes s₀ (mem_of_mem_nhds hNs)).differentiableAt (by simp)).mdifferentiableAt,
      mfderiv_eq_fderiv]
    set T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 2) (𝓡∂ 2) e₀.symm (e₀ (γ s₀)) with hT
    show T (fderiv ℝ (fun r => e₀ (γ r)) s₀ 1) = 0
    rw [show fderiv ℝ (fun r => e₀ (γ r)) s₀ 1 = v from rfl, hz, map_zero]
  set D : ℝ := v 0 ^ 2 + v 1 ^ 2 with hD
  have hD0 : D ≠ 0 := fun h => hv0 (by
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), hD])
  -- the linear change of coordinates taking the first axis to the velocity
  set A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u => !₂[(v 0 * u 0 + v 1 * u 1) / D, (v 0 * u 1 - v 1 * u 0) / D] with hA
  set A' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => !₂[w 0 * v 0 - w 1 * v 1, w 0 * v 1 + w 1 * v 0] with hA'
  have hAA' : ∀ w, A (A' w) = w := fun w => by
    ext i
    fin_cases i <;> simp [hA, hA'] <;> rw [div_eq_iff hD0, hD] <;> ring
  have hA'A : ∀ u, A' (A u) = u := fun u => by
    ext i
    fin_cases i <;> simp [hA, hA'] <;> rw [div_mul_eq_mul_div, div_mul_eq_mul_div] <;>
      [rw [← sub_div]; rw [← add_div]] <;> rw [div_eq_iff hD0, hD] <;> ring
  have hco : ∀ i : Fin 2, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => w i :=
    fun i => contDiff_euclidean.1 contDiff_id i
  have hAs : ContDiff ℝ ∞ A := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact ((contDiff_const.mul (hco 0)).add (contDiff_const.mul (hco 1))).div_const D
    · exact ((contDiff_const.mul (hco 1)).sub (contDiff_const.mul (hco 0))).div_const D
  have hA's : ContDiff ℝ ∞ A' := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact ((hco 0).mul contDiff_const).sub ((hco 1).mul contDiff_const)
    · exact ((hco 0).mul contDiff_const).add ((hco 1).mul contDiff_const)
  set f : ℝ → EuclideanSpace ℝ (Fin 2) := fun r => A (e₀ (γ r)) with hf
  have hfs : ∀ s ∈ N, ContDiffAt ℝ ∞ f s := fun s hs =>
    ContDiffAt.comp (g := A) s hAs.contDiffAt (hes s hs)
  have hfd : deriv (fun r => f r 0) s₀ = 1 := by
    have hd := ((hes s₀ (mem_of_mem_nhds hNs)).differentiableAt (by simp)).hasDerivAt
    have hi : ∀ i : Fin 2, HasDerivAt (fun r => e₀ (γ r) i) (v i) s₀ := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp_hasDerivAt s₀ hd
    have h := (((hi 0).const_mul (v 0)).fun_add ((hi 1).const_mul (v 1))).div_const D
    rw [show (fun r => f r 0) =
      fun r => (v 0 * e₀ (γ r) 0 + v 1 * e₀ (γ r) 1) / D from funext fun r => by simp [hf, hA],
      HasDerivAt.deriv h]
    rw [div_eq_iff hD0, one_mul, hD]
    ring
  -- the radius on which the first coordinate is monotone
  have hgood : N ∩ {s | deriv (fun r => f r 0) s ≠ 0} ∈ 𝓝 s₀ := by
    refine Filter.inter_mem hNs ?_
    have hc : ContinuousAt (deriv fun r => f r 0) s₀ :=
      (((contDiffAt_euclidean.1 (hfs s₀ (mem_of_mem_nhds hNs)) 0).fderiv_right (m := 0)
        (by simp)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).continuousAt
    exact hc.eventually_ne (by rw [hfd]; exact one_ne_zero)
  obtain ⟨δ, hδ, hδball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hgood
  have hmemN : ∀ s, |s - s₀| ≤ δ → s ∈ N ∧ deriv (fun r => f r 0) s ≠ 0 := fun s hs =>
    hδball (by rwa [Metric.mem_closedBall, Real.dist_eq])
  obtain ⟨χ, G', hχ, hχid, hχδ, hGs, hG's, hG'G, hGG'⟩ :=
    exists_clamp_contDiff_inverse (g := fun r => f r 0) hδ
      (fun s hs => contDiffAt_euclidean.1 (hfs s (hmemN s hs).1) 0) fun s hs => (hmemN s hs).2
  set G : ℝ → ℝ := fun t => f (s₀ + χ t) 0 + deriv (fun r => f r 0) s₀ * (t - χ t) with hG
  set h : ℝ → ℝ := fun t => f (s₀ + χ t) 1 with hh
  have hhs : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := fun r => f r 1) t
      (contDiffAt_euclidean.1 (hfs _ (hmemN _ (by simpa using hχδ t)).1) 1)
      (contDiffAt_const.add hχ.contDiffAt)
  -- the scale
  set ℓ : ℝ := min (δ / 8) (min (ρ / 4) (1 / 16)) with hℓ
  have hℓ0 : 0 < ℓ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hℓδ : ℓ ≤ δ / 8 := min_le_left _ _
  have hℓρ : ℓ ≤ ρ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hℓ16 : ℓ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hxδ : ∀ x ∈ Icc (-4 : ℝ) 4, |ℓ * x| ≤ δ / 2 := fun x hx => by
    rw [abs_mul, abs_of_pos hℓ0]
    calc ℓ * |x| ≤ ℓ * 4 := mul_le_mul_of_nonneg_left (abs_le.2 hx) hℓ0.le
      _ ≤ δ / 2 := by linarith
  have hmem4 : ∀ x ∈ Icc (-4 : ℝ) 4, |s₀ + ℓ * x - s₀| ≤ δ := fun x hx => by
    rw [add_sub_cancel_left]
    linarith [hxδ x hx]
  set F : ℝ × ℝ → S := fun p => e₀.symm (A' !₂[G (ℓ * p.1), h (ℓ * p.1) + p.2]) with hF
  have hFax : ∀ x ∈ Icc (-4 : ℝ) 4, F (x, 0) = γ (s₀ + ℓ * x) := by
    intro x hx
    have hid := hχid _ (hxδ x hx)
    have hp : (!₂[G (ℓ * x), h (ℓ * x) + 0] : EuclideanSpace ℝ (Fin 2)) = f (s₀ + ℓ * x) := by
      ext i
      fin_cases i <;> simp [hG, hh, hid]
    show e₀.symm (A' _) = _
    rw [hp, hf, hA'A, e₀.left_inv (hmemN _ (hmem4 x hx)).1.2]
  -- the other shadows stay away from the axis
  set C : Set S := ⋃ k', coreShadow c a k' '' {t | t ∈ Icc (0 : ℝ) 1 ∧
      ∀ z : ℤ, (k' = k ∧ (z = 0 ∨ k'.isLeft)) → t + z ∉ Ioo (s₀ - 4 * ℓ) (s₀ + 4 * ℓ)} with hC
  have hCc : IsCompact C := hg.isCompact_shadow_off k _ _
  have hFc : Continuous F := by
    have hkc : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        (!₂[G (ℓ * p.1), h (ℓ * p.1) + p.2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · exact hGs.comp (contDiff_const.mul contDiff_fst)
      · exact (hhs.comp (contDiff_const.mul contDiff_fst)).add contDiff_snd
    exact hW₀.contMDiff_symm.continuous.comp (hA's.comp hkc).continuous
  obtain ⟨V₁, V₂, -, hV₂, h1, h2, hV⟩ := generalized_tube_lemma (isCompact_Icc (a := (-3 : ℝ))
    (b := 3)) (isCompact_singleton (x := (0 : ℝ))) (hCc.isClosed.isOpen_compl.preimage hFc) (by
    rintro ⟨x, y⟩ ⟨hx, rfl⟩ hmem
    have hx4 : x ∈ Icc (-4 : ℝ) 4 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hFax x hx4] at hmem
    obtain ⟨k', t, ⟨ht01, hoff⟩, he⟩ := mem_iUnion.1 hmem
    have ht : t ∈ coreDom (n := n) (m := m) k' := by
      cases k' with
      | inl i => exact mem_univ t
      | inr j => exact ht01
    obtain ⟨rfl, hs⟩ := hfree _ (Ioo_subset_Icc_self (hmemN _ (hmem4 x hx4)).1.1) k' t ht he
    have hin : s₀ + ℓ * x ∈ Ioo (s₀ - 4 * ℓ) (s₀ + 4 * ℓ) := by
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hℓ0.le,
        mul_le_mul_of_nonneg_left hx.2 hℓ0.le]
    rcases hs with rfl | ⟨hl, z, hz⟩
    · exact hoff 0 ⟨rfl, Or.inl rfl⟩ (by simpa using hin)
    · exact hoff z ⟨rfl, Or.inr hl⟩ (hz ▸ hin))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV₂ 0 (h2 rfl)
  set q : ℝ := r / 4 with hq
  have hq0 : 0 < q := by positivity
  -- the change of the base chart
  set K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w => A' !₂[G (ℓ * w 0), h (ℓ * w 0) + q * w 1] with hK
  set K' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u => !₂[G' (A u 0) / ℓ, (A u 1 - h (G' (A u 0))) / q] with hK'
  have hKs : ContDiff ℝ ∞ K := by
    refine hA's.comp ?_
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact hGs.comp (contDiff_const.mul (hco 0))
    · exact (hhs.comp (contDiff_const.mul (hco 0))).add (contDiff_const.mul (hco 1))
  have hA0 := (contDiff_euclidean.1 hAs 0)
  have hA1 := (contDiff_euclidean.1 hAs 1)
  have hK's : ContDiff ℝ ∞ K' := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact (hG's.comp hA0).div_const ℓ
    · exact (hA1.sub (hhs.comp (hG's.comp hA0))).div_const q
  have hGG : ∀ y, G (G' y) = y := hGG'
  have hG'G' : ∀ t, G' (G t) = t := hG'G
  have hKK' : ∀ w, K' (K w) = w := fun w => by
    ext i
    fin_cases i <;> simp [hK, hK', hAA', hG'G', hℓ0.ne', hq0.ne']
  have hK'K : ∀ u, K (K' u) = u := fun u => by
    have h' : (!₂[G (ℓ * K' u 0), h (ℓ * K' u 0) + q * K' u 1] : EuclideanSpace ℝ (Fin 2)) =
        A u := by
      ext i
      fin_cases i <;> simp [hK', mul_div_cancel₀ _ hℓ0.ne', mul_div_cancel₀ _ hq0.ne', hGG]
    show A' _ = u
    rw [h', hA'A]
  obtain ⟨τ, e, hτ, he⟩ := hψ₀.exists_comp_fibreShift hKs hK's hKK' hK'K
    (α := fun _ => 0) contDiff_const (β := 1) one_ne_zero
  set ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ :=
    fun q => ψ₀ (Fibred.fibreShift K (fun _ => 0) 1 !₂[q 0, τ * q 1, q 2]) with hψ
  have hsymm : ∀ w : EuclideanSpace ℝ (Fin 2), e.symm w = F (w 0, q * (τ * w 1)) := by
    intro w
    have h1 := he.proj !₂[w 0, w 1, 0]
    rw [hψ₀.proj] at h1
    have h2 : (!₂[(!₂[w 0, w 1, 0] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[w 0, w 1, 0] : EuclideanSpace ℝ (Fin 3)) 1] : EuclideanSpace ℝ (Fin 2)) = w := by
      ext i
      fin_cases i <;> simp
    rw [h2, Fibred.shadow_fibreShift] at h1
    rw [← h1]
    simp [hF, hK]
  refine ⟨ℓ, e, ψ, ⟨⟨he, fun p => ?_, fun x hx => ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩⟩, hℓ0,
    by linarith, fun s hs => ?_, fun x hx => ?_, fun k' t ht hmem => ?_⟩, fun x hx => ?_,
    by linarith⟩
  · show (ψ₀ _).2 = p 2
    rw [hh₀]
    simp [Fibred.fibreShift]
  · have hs' : |s - s₀| ≤ δ := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    exact hαβ (Ioo_subset_Icc_self (hmemN s hs').1.1)
  · rw [hsymm]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
    exact (hFax x hx).symm
  · obtain ⟨w, ⟨hw0, hw1⟩, hwe⟩ := hmem
    rw [hsymm] at hwe
    have hV2 : q * (τ * w 1) ∈ V₂ := hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_mul, hτ, one_mul, abs_of_pos hq0]
      nlinarith)
    have hnC : F (w 0, q * (τ * w 1)) ∉ C := hV ⟨h1 (abs_le.1 hw0), hV2⟩
    rw [hwe] at hnC
    -- the parameter comes from the window
    obtain ⟨s, hs, hsame⟩ :
        ∃ s ∈ Ioo (s₀ - 4 * ℓ) (s₀ + 4 * ℓ), SameParam k' k t s := by
      by_contra hcon
      push Not at hcon
      cases k' with
      | inr j =>
        refine hnC (mem_iUnion.2 ⟨Sum.inr j, t, ⟨ht, fun z hz hz' => ?_⟩, rfl⟩)
        obtain rfl : z = 0 := hz.2.resolve_right (by simp)
        exact hcon _ hz' ⟨hz.1, Or.inl (by simp)⟩
      | inl i =>
        refine hnC (mem_iUnion.2 ⟨Sum.inl i, Int.fract t,
          ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun z hz hz' => ?_⟩, ?_⟩)
        · exact hcon _ hz' ⟨hz.1, Or.inr ⟨rfl, z - ⌊t⌋, by push_cast; rw [Int.fract]; ring⟩⟩
        · rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hg.coreShadow_add_int (by rfl)]
    set x : ℝ := (s - s₀) / ℓ with hxdef
    have hsx : s = s₀ + ℓ * x := by rw [hxdef, mul_div_cancel₀ _ hℓ0.ne']; ring
    have hx4 : x ∈ Icc (-4 : ℝ) 4 := by
      constructor
      · rw [hxdef, le_div_iff₀ hℓ0]
        linarith [hs.1]
      · rw [hxdef, div_le_iff₀ hℓ0]
        linarith [hs.2]
    have hval : e.symm w = e.symm !₂[x, 0] := by
      rw [hsymm, hsymm, hwe]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
      rw [hFax x hx4, ← hsx]
      exact congrArg Prod.fst (hsame.core_eq hg)
    have hw : w = !₂[x, 0] :=
      e.symm.injOn (by rw [OpenPartialHomeomorph.symm_source, he.target_eq]; exact mem_univ _)
        (by rw [OpenPartialHomeomorph.symm_source, he.target_eq]; exact mem_univ _) hval
    have hwx : w 0 = x := by rw [hw]; simp
    exact ⟨x, abs_le.1 (hwx ▸ hw0), hsx ▸ hsame⟩
  · refine heU ?_
    rw [← e.left_inv hx, hsymm]
    exact hW₀.symm_mem_source _

end Skein.KRel
