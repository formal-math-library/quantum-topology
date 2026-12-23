/-
The window picture of a triple point of the shadows of a family of band germs.
-/
import Canon.Lemmas.Diagram.TripleWindow
import Canon.Lemmas.Skein.Fibred.ClosedPictureFamily
import Canon.Lemmas.Skein.Fibred.ClosedPictureRegular
import Canon.Lemmas.Skein.Fibred.GraphPictureShadow
import Canon.Lemmas.Skein.Fibred.LocalFamily
import Canon.Lemmas.Skein.Fibred.ShadowEvents
import Canon.Lemmas.SurfaceDiagram.TripleCrossing
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The window picture of a triple point

Let the shadows of the cores of a smooth family of band germs, which moves only over a disc of
the base chart of a fibre chart, have a nondegenerate triple point at the time `c`.  Near the
triple point the family is replaced by a hybrid, which is the germ of a time `b' > c` near the
point and the germ of a time `a' < c` away from it.  This file shows that, for `a'` and `b'`
close to `c`, shadow diagrams of the germ of the time `a'` and of the hybrid are graph pictures
of three strands in one window of a smooth chart: the setting of the third Reidemeister move
for three graphs.

* `Skein.Fibred.IsShadowDiagram.agreeOff_of_graphs`: shadow diagrams of two core systems which
  differ only at parameters whose shadows lie on graphs well inside a window agree outside the
  window.
* `Skein.Fibred.IsRegularOver.ne_of_isGraphWindow`: three graphs of a closed picture of regular
  shadows have no common point.
* `Skein.Fibred.IsTripleEvent.exists_isTripleCrossing_hybrid`: the window picture of a triple
  point.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

/-! ### A shear of the plane -/

/-- The shear `(x, y) ↦ (x + t y, y)` of the plane, as a linear automorphism. -/
def planeShear (t : ℝ) : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => !₂[z 0 + t * z 1, z 1]
      map_add' := fun a b => by
        ext k
        fin_cases k
        · simp only [PiLp.add_apply]
          show a 0 + b 0 + t * (a 1 + b 1) = a 0 + t * a 1 + (b 0 + t * b 1)
          ring
        · rfl
      map_smul' := fun r a => by
        ext k
        fin_cases k
        · simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
          show r * a 0 + t * (r * a 1) = r * (a 0 + t * a 1)
          ring
        · rfl
      invFun := fun z => !₂[z 0 - t * z 1, z 1]
      left_inv := fun z => by
        ext k
        fin_cases k
        · show z 0 + t * z 1 - t * z 1 = z 0
          ring
        · rfl
      right_inv := fun z => by
        ext k
        fin_cases k
        · show z 0 - t * z 1 + t * z 1 = z 0
          ring
        · rfl }

/-- The shear sends `(x, y)` to `(x + t y, y)`. -/
theorem planeShear_apply (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planeShear t z = !₂[z 0 + t * z 1, z 1] :=
  rfl

/-- A shear preserves the determinant of two vectors. -/
theorem planeDet_planeShear (t : ℝ) (a b : EuclideanSpace ℝ (Fin 2)) :
    planeDet (planeShear t a) (planeShear t b) = planeDet a b := by
  simp only [planeDet, planeShear_apply]
  show (a 0 + t * a 1) * b 1 - a 1 * (b 0 + t * b 1) = a 0 * b 1 - a 1 * b 0
  ring

/-- Finitely many nonzero vectors of the plane are all made non-vertical by one shear. -/
theorem exists_planeShear_apply_zero_ne_zero {B : Type*} [Finite B]
    (v : B → EuclideanSpace ℝ (Fin 2)) (hv : ∀ β, v β ≠ 0) :
    ∃ t : ℝ, ∀ β, planeShear t (v β) 0 ≠ 0 := by
  classical
  have hfin : {t : ℝ | ∃ β, v β 0 + t * v β 1 = 0}.Finite := by
    have h1 : {t : ℝ | ∃ β, v β 0 + t * v β 1 = 0} ⊆ range fun β => -(v β 0) / v β 1 := by
      rintro t ⟨β, hβ⟩
      have h1 : v β 1 ≠ 0 := by
        intro h1
        rw [h1, mul_zero, add_zero] at hβ
        apply hv β
        ext k
        fin_cases k
        · exact hβ
        · exact h1
      refine ⟨β, ?_⟩
      show -(v β 0) / v β 1 = t
      field_simp
      linarith
    exact (finite_range _).subset h1
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  refine ⟨t, fun β hβ => ht ⟨β, ?_⟩⟩
  rw [planeShear_apply] at hβ
  exact hβ

/-- A small window about the image `S x₀` of a point `x₀` of the closed disc of radius `r` under
a linear automorphism `S` of the plane is mapped by `S⁻¹` into the open disc of radius `r + 1`. -/
theorem exists_forall_norm_symm_lt
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {x₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hx₀ : ‖x₀‖ ≤ r) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - S x₀ 0| ≤ r₀ →
      |z 1 - S x₀ 1| ≤ r₀ → ‖S.symm z‖ < r + 1 := by
  set Ssymm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (S.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) with hSsymm
  set r₀ : ℝ := 1 / (2 * (‖Ssymm‖ + 1)) with hr₀def
  refine ⟨r₀, by positivity, fun z hz0 hz1 => ?_⟩
  have h1 : S.symm z = x₀ + Ssymm (z - S x₀) := by
    show S.symm z = x₀ + S.symm (z - S x₀)
    rw [map_sub, S.symm_apply_apply]
    abel
  have h2 : ‖z - S x₀‖ ≤ 2 * r₀ := by
    refine (norm_le_abs_add_abs (z - S x₀)).trans ?_
    have e0 : (z - S x₀) 0 = z 0 - S x₀ 0 := rfl
    have e1 : (z - S x₀) 1 = z 1 - S x₀ 1 := rfl
    rw [e0, e1]
    linarith
  have h3 : ‖Ssymm (z - S x₀)‖ ≤ ‖Ssymm‖ * (2 * r₀) :=
    (Ssymm.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  have h4 : ‖Ssymm‖ * (2 * r₀) < 1 := by
    rw [hr₀def]
    have h5 : 0 < ‖Ssymm‖ + 1 := by positivity
    have h6 : ‖Ssymm‖ * (2 * (1 / (2 * (‖Ssymm‖ + 1)))) = ‖Ssymm‖ / (‖Ssymm‖ + 1) := by
      field_simp
    rw [h6, div_lt_one h5]
    linarith
  rw [h1]
  calc ‖x₀ + Ssymm (z - S x₀)‖ ≤ ‖x₀‖ + ‖Ssymm (z - S x₀)‖ := norm_add_le _ _
    _ < r + 1 := by linarith

/-- Finitely many different real numbers are compared in the same way by all numbers close
enough to them. -/
theorem exists_forall_lt_iff_of_injective {B : Type*} [Finite B] {v : B → ℝ}
    (hv : Function.Injective v) :
    ∃ g : ℝ, 0 < g ∧ ∀ β β', β ≠ β' → ∀ a b : ℝ, |a - v β| < g → |b - v β'| < g →
      (a < b ↔ v β < v β') := by
  classical
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨1, one_pos, fun β => isEmptyElim β⟩
  set d : B × B → ℝ := fun q => if q.1 = q.2 then 1 else |v q.1 - v q.2| with hd
  have hdpos : ∀ q, 0 < d q := by
    intro q
    by_cases hq : q.1 = q.2
    · simp [hd, hq]
    · simp only [hd, if_neg hq]
      exact abs_pos.2 (sub_ne_zero.2 (hv.ne hq))
  obtain ⟨q₀, hq₀⟩ := Finite.exists_min d
  refine ⟨d q₀ / 2, half_pos (hdpos q₀), fun β β' hββ' a b ha hb => ?_⟩
  have h1 : d q₀ ≤ |v β - v β'| := by
    have h := hq₀ (β, β')
    simp only [hd, if_neg hββ'] at h
    exact h
  have ha' := abs_lt.1 ha
  have hb' := abs_lt.1 hb
  rcases lt_or_gt_of_ne (hv.ne hββ') with hlt | hgt
  · rw [abs_of_neg (sub_neg.2 hlt)] at h1
    exact ⟨fun _ => hlt, fun _ => by linarith⟩
  · rw [abs_of_pos (sub_pos.2 hgt)] at h1
    exact ⟨fun hab => by linarith, fun h => absurd h (not_lt.2 hgt.le)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Closed pictures, heights and diagrams which agree off a closed set -/

/-- **A point of a closed picture inside the disc is the shadow of its parameter point.**  Let
`Z` be a closed picture of the shadows of the curves `c`, read in the base chart `e` of a fibre
chart followed by a linear automorphism `S` of the plane, over the closed disc of radius `ρ'`.
If `S⁻¹ (Z l t)` lies in the open disc, then the shadow of `c l (t / 2π)` is the point with the
coordinates `Z l t` in the chart `e` followed by `S`. -/
theorem IsFibreChart.proj_eq_symm_of_closedPicture {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {ρ' : ℝ}
    (hin : ∀ l s, p (c l s) ∈ e.symm '' Metric.closedBall 0 ρ' →
      Z l (2 * Real.pi * s) = S (e (p (c l s))))
    (hout : ∀ l s, p (c l s) ∉ e.symm '' Metric.closedBall 0 ρ' →
      ρ' < ‖S.symm (Z l (2 * Real.pi * s))‖)
    {l : Fin n} {t : ℝ} (ht : ‖S.symm (Z l t)‖ < ρ') :
    p (c l (t / (2 * Real.pi))) ∈ e.source ∧
      p (c l (t / (2 * Real.pi))) = (e.transHomeomorph S.toHomeomorph).symm (Z l t) := by
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hts : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ t hpi
  by_cases hmem : p (c l (t / (2 * Real.pi))) ∈ e.symm '' Metric.closedBall 0 ρ'
  · have h1 := hin l _ hmem
    rw [hts] at h1
    have hsrc := (hψ.mem_symm_image_iff.1 hmem).1
    refine ⟨hsrc, ?_⟩
    rw [OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply, h1]
    show _ = e.symm (S.symm (S (e (p (c l (t / (2 * Real.pi)))))))
    rw [S.symm_apply_apply, e.left_inv hsrc]
  · have h1 := hout l _ hmem
    rw [hts] at h1
    exact absurd ht (not_lt.2 h1.le)

/-- **No point of a window lies on three graphs of a closed picture of regular shadows.**  Let
`Z` be a closed picture of the shadows of curves `c` with regular shadows, read in the base
chart of a fibre chart followed by a linear automorphism `S`, and let `Z` meet a window, which
lies in the image under `S` of the open disc of the closed picture, in the graphs of functions
`f β`, the parameter boxes being pairwise disjoint.  Then three different graphs have no common
point over the window. -/
theorem IsRegularOver.ne_of_isGraphWindow {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {n : ℕ} {c : Fin n → ℝ → M}
    (hreg : IsRegularOver o p c Set.univ)
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {ρ' : ℝ}
    (hin : ∀ l s, p (c l s) ∈ e.symm '' Metric.closedBall 0 ρ' →
      Z l (2 * Real.pi * s) = S (e (p (c l s))))
    (hout : ∀ l s, p (c l s) ∉ e.symm '' Metric.closedBall 0 ρ' →
      ρ' < ‖S.symm (Z l (2 * Real.pi * s))‖)
    {B : Type*} {x : EuclideanSpace ℝ (Fin 2)} {κ : B → Fin n} {τ : B → ℝ} {w ℓ h : ℝ}
    {ς : B → ℝ} {f : B → ℝ → ℝ}
    (hwin : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - x 0| ≤ ℓ → |z 1 - x 1| ≤ h →
      ‖S.symm z‖ < ρ')
    (hgw : IsGraphWindow Z x κ τ w ℓ h ς f)
    (hdisj : ∀ β β', β ≠ β' →
      ¬ (κ β = κ β' ∧ ∃ k : ℤ, |τ β' + k * (2 * Real.pi) - τ β| ≤ 2 * w))
    {β₀ β₁ β₂ : B} (h01 : β₀ ≠ β₁) (h12 : β₁ ≠ β₂) (h02 : β₀ ≠ β₂) {a : ℝ}
    (ha : |a - x 0| ≤ ℓ) (e01 : f β₀ a = f β₁ a) : f β₀ a ≠ f β₂ a := by
  intro e02
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- a parameter of the box of `β` whose shadow is the point of the graph of `f β₀` over `a`
  have key : ∀ β, f β a = f β₀ a → ∃ t ∈ Ioo (τ β - w) (τ β + w),
      p (c (κ β) (t / (2 * Real.pi))) =
        (e.transHomeomorph S.toHomeomorph).symm !₂[a, f β₀ a] := by
    intro β hβ
    obtain ⟨t, ht, hta⟩ := hgw.exists_eq β a ha
    have h1 := hgw.eq_graph β t (Ioo_subset_Icc_self ht) (by rw [hta]; exact ha)
    rw [hta, hβ] at h1
    have hz : Z (κ β) t = !₂[a, f β₀ a] := by
      ext k
      fin_cases k
      · exact hta
      · exact h1
    have h2 : ‖S.symm (Z (κ β) t)‖ < ρ' := by
      rw [hz]
      exact hwin _ ha (hgw.abs_lt β₀ a ha).le
    exact ⟨t, ht, by rw [(hψ.proj_eq_symm_of_closedPicture S hin hout h2).2, hz]⟩
  have hbox : ∀ β β', β ≠ β' → ∀ t ∈ Ioo (τ β - w) (τ β + w), ∀ t' ∈ Ioo (τ β' - w) (τ β' + w),
      ¬ (κ β = κ β' ∧ ∃ m : ℤ, t' / (2 * Real.pi) = t / (2 * Real.pi) + m) := by
    rintro β β' hββ' t ht t' ht' ⟨hκκ, m, hm⟩
    refine hdisj β β' hββ' ⟨hκκ, -m, ?_⟩
    have h1 : t' = t + m * (2 * Real.pi) := by
      have h2 : t' / (2 * Real.pi) * (2 * Real.pi) =
          (t / (2 * Real.pi) + m) * (2 * Real.pi) := by rw [hm]
      rw [div_mul_cancel₀ _ hpi.ne', add_mul, div_mul_cancel₀ _ hpi.ne'] at h2
      exact h2
    rw [abs_le]
    push_cast
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  obtain ⟨t₀, ht₀, hs₀⟩ := key β₀ rfl
  obtain ⟨t₁, ht₁, hs₁⟩ := key β₁ e01.symm
  obtain ⟨t₂, ht₂, hs₂⟩ := key β₂ e02.symm
  rcases hreg.2.2 (κ β₀) (κ β₁) (κ β₂) _ _ _ (mem_univ _) (hs₀.trans hs₁.symm)
    (hs₁.trans hs₂.symm) with h | h | h
  · exact hbox β₀ β₁ h01 _ ht₀ _ ht₁ h
  · exact hbox β₁ β₂ h12 _ ht₁ _ ht₂ h
  · exact hbox β₀ β₂ h02 _ ht₀ _ ht₂ h

/-- **Heights of core points near a time and a parameter.**  Near a time and a parameter at
which the core point of a smooth family of band germs lies in the image of a fibre chart, the
heights of the core points in the chart are close to the height there. -/
theorem IsGermFamily.exists_forall_abs_chartHeight_sub_lt {o : Manifold.Orientation I M}
    {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {c : ℝ} {l : Fin n} {s : ℝ}
    (hmem : G c l (s, 0) ∈ range ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ u s', |u - c| < η → |s' - s| < η →
      |chartHeight ψ (G u l (s', 0)) - chartHeight ψ (G c l (s, 0))| < ε := by
  set f : ℝ × ℝ → M := fun q => G q.1 l (q.2, 0) with hf
  have hfc : Continuous f := by
    have h1 : Continuous fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    exact (hG.1 l).continuous.comp h1
  have hmem' : f (c, s) ∈ range ψ := hmem
  have h1 : ContinuousAt (fun q => fibreInv ψ (f q) 2) (c, s) := by
    have h2 : ContinuousAt (fibreInv ψ) (f (c, s)) := (hψ.contMDiffAt_fibreInv hmem').continuousAt
    have h3 : ContinuousAt (fun q => fibreInv ψ (f q)) (c, s) :=
      ContinuousAt.comp (f := f) h2 hfc.continuousAt
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.comp h3
  have h2 : ContinuousAt (fun q => chartHeight ψ (f q)) (c, s) := by
    refine h1.congr ?_
    filter_upwards [hfc.continuousAt.preimage_mem_nhds (hψ.isOpen_range.mem_nhds hmem')] with q hq
    exact (hψ.chartHeight_eq hq).symm
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.1 h2 ε hε
  refine ⟨η, hη, fun u s' hu hs' => ?_⟩
  have h3 := hball (x := (u, s')) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hu hs')
  rwa [Real.dist_eq] at h3

variable [ChartedSpace (EuclideanHalfSpace 2) F]

/-- **Shadow diagrams which agree off a closed set.**  Let two core systems with regular shadows
agree near every parameter at which the shadow of one of them is not in the closed set `W`.
Then shadow diagrams of the two systems have the same curves and the same marks at the points
outside `W`. -/
theorem IsShadowDiagram.eq_off_of_eventuallyEq [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) {n : ℕ} {c c' : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c') (hreg : IsRegularOver o p c Set.univ)
    (hreg' : IsRegularOver o p c' Set.univ) {D D' : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p c D) (hD' : IsShadowDiagram o p c' D') {W : Set F}
    (hW : IsClosed W)
    (h : ∀ l s, (p (c l s) ∉ W ∨ p (c' l s) ∉ W) → c' l =ᶠ[𝓝 s] c l) {q : F} (hq : q ∉ W) :
    (q ∈ D.carrier ↔ q ∈ D'.carrier) ∧ D.mark q = D'.mark q := by
  refine ⟨?_, ?_⟩
  · rw [hD.1, hD'.1]
    constructor
    · rintro ⟨l, s, rfl⟩
      exact ⟨l, s, by rw [(h l s (Or.inl hq)).self_of_nhds]⟩
    · rintro ⟨l, s, rfl⟩
      exact ⟨l, s, by rw [(h l s (Or.inr hq)).self_of_nhds]⟩
  · refine (IsShadowDiagram.mark_eq_of_eventually_eq hp hc hc' hreg hreg' hD hD'
      (hW.isOpen_compl.mem_nhds hq) (fun i s hmem => ?_) (fun i s hmem => ?_)).symm
    · exact ⟨i, id, contDiffAt_id, by simp, h i s (Or.inr hmem)⟩
    · exact ⟨i, s, (h i s (Or.inl hmem)).self_of_nhds⟩

/-- **Shadow diagrams which agree outside a window.**  Let two core systems with regular shadows
agree near every parameter outside the closure of sets `P l` of parameters, and let `Z` and `Z'`
be closed pictures of their shadows, read in the base chart `e` of a fibre chart followed by a
linear automorphism `S`.  Let the window `|z 0 - x 0| ≤ ℓ`, `|z 1 - x 1| ≤ h` lie in the image
under `S` of the open disc of the closed pictures, and let at the parameters of the `P l` the
points of `Z` and of `Z'` lie over the smaller range `|z 0 - x 0| ≤ ℓ'`, `ℓ' < ℓ`, on the graphs
of finitely many continuous functions which over the window stay strictly inside its range of
heights.  Then shadow diagrams of the two systems agree outside the open window of the chart `e`
followed by `S`. -/
theorem IsShadowDiagram.agreeOff_of_graphs [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c c' : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    (hreg : IsRegularOver o p c Set.univ) (hreg' : IsRegularOver o p c' Set.univ)
    {D D' : SurfaceDiagram (∅ : Set F)} (hD : IsShadowDiagram o p c D)
    (hD' : IsShadowDiagram o p c' D')
    (S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    {Z Z' : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {ρ' : ℝ}
    (hin : ∀ l s, p (c l s) ∈ e.symm '' Metric.closedBall 0 ρ' →
      Z l (2 * Real.pi * s) = S (e (p (c l s))))
    (hout : ∀ l s, p (c l s) ∉ e.symm '' Metric.closedBall 0 ρ' →
      ρ' < ‖S.symm (Z l (2 * Real.pi * s))‖)
    (hin' : ∀ l s, p (c' l s) ∈ e.symm '' Metric.closedBall 0 ρ' →
      Z' l (2 * Real.pi * s) = S (e (p (c' l s))))
    (hout' : ∀ l s, p (c' l s) ∉ e.symm '' Metric.closedBall 0 ρ' →
      ρ' < ‖S.symm (Z' l (2 * Real.pi * s))‖)
    {x : EuclideanSpace ℝ (Fin 2)} {ℓ ℓ' h : ℝ} (hℓ : ℓ' < ℓ)
    (hwin : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - x 0| ≤ ℓ → |z 1 - x 1| ≤ h →
      ‖S.symm z‖ < ρ')
    {B : Type*} [Finite B] {f g : B → ℝ → ℝ} (hf : ∀ β, Continuous (f β))
    (hg : ∀ β, Continuous (g β)) (hfh : ∀ β ξ, |ξ - x 0| ≤ ℓ → |f β ξ - x 1| < h)
    (hgh : ∀ β ξ, |ξ - x 0| ≤ ℓ → |g β ξ - x 1| < h) {P : Fin n → Set ℝ}
    (hP : ∀ l, ∀ s ∈ P l,
      (|Z l (2 * Real.pi * s) 0 - x 0| ≤ ℓ' ∧
        ∃ β, Z l (2 * Real.pi * s) 1 = f β (Z l (2 * Real.pi * s) 0)) ∧
      |Z' l (2 * Real.pi * s) 0 - x 0| ≤ ℓ' ∧
        ∃ β, Z' l (2 * Real.pi * s) 1 = g β (Z' l (2 * Real.pi * s) 0))
    (hcc : ∀ l s, s ∉ closure (P l) → c' l =ᶠ[𝓝 s] c l) :
    AgreeOff (e.transHomeomorph S.toHomeomorph) x ℓ h D D' := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    e.transHomeomorph S.toHomeomorph with he'
  have he't : e'.target = univ := by
    rw [he', OpenPartialHomeomorph.transHomeomorph_target, hψ.target_eq, preimage_univ]
  -- a compact set strictly inside the window which contains the points of the two pictures
  set Wp : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0 - x 0| ≤ ℓ' ∧
    ((∃ β, z 1 = f β (z 0)) ∨ ∃ β, z 1 = g β (z 0))} with hWp
  have hWpwin : ∀ z ∈ Wp, |z 0 - x 0| < ℓ ∧ |z 1 - x 1| < h := by
    rintro z ⟨hz0, hz1⟩
    refine ⟨by linarith, ?_⟩
    rcases hz1 with ⟨β, hβ⟩ | ⟨β, hβ⟩
    · rw [hβ]
      exact hfh β _ (by linarith)
    · rw [hβ]
      exact hgh β _ (by linarith)
  have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hWpclosed : IsClosed Wp := by
    have h1 : Wp = {z | |z 0 - x 0| ≤ ℓ'} ∩
        ((⋃ β, {z | z 1 = f β (z 0)}) ∪ ⋃ β, {z | z 1 = g β (z 0)}) := by
      ext z
      simp only [hWp, mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion]
    rw [h1]
    refine (isClosed_le (continuous_abs.comp (hc0.sub continuous_const))
      continuous_const).inter ((isClosed_iUnion_of_finite fun β => ?_).union
      (isClosed_iUnion_of_finite fun β => ?_))
    · exact isClosed_eq hc1 ((hf β).comp hc0)
    · exact isClosed_eq hc1 ((hg β).comp hc0)
  have hWpcompact : IsCompact Wp := by
    refine (isCompact_closedBall x (ℓ + h)).of_isClosed_subset hWpclosed fun z hz => ?_
    have h1 := hWpwin z hz
    rw [mem_closedBall_iff_norm]
    refine (norm_le_abs_add_abs (z - x)).trans ?_
    have e0 : (z - x) 0 = z 0 - x 0 := rfl
    have e1 : (z - x) 1 = z 1 - x 1 := rfl
    rw [e0, e1]
    linarith [h1.1, h1.2]
  have hWclosed : IsClosed (e'.symm '' Wp) :=
    (hWpcompact.image_of_continuousOn (e'.continuousOn_symm.mono
      (by rw [he't]; exact subset_univ _))).isClosed
  -- the shadows of the parameters of the closure of the `P l` lie in its image
  have hshadow : ∀ l s, (Z l (2 * Real.pi * s) ∈ Wp → p (c l s) ∈ e'.symm '' Wp) ∧
      (Z' l (2 * Real.pi * s) ∈ Wp → p (c' l s) ∈ e'.symm '' Wp) := by
    intro l s
    have hts : 2 * Real.pi * s / (2 * Real.pi) = s := mul_div_cancel_left₀ s hpi.ne'
    constructor
    · intro hz
      have h1 := hWpwin _ hz
      have h2 := (hψ.proj_eq_symm_of_closedPicture S hin hout (hwin _ h1.1.le h1.2.le)).2
      rw [hts] at h2
      exact ⟨_, hz, h2.symm⟩
    · intro hz
      have h1 := hWpwin _ hz
      have h2 := (hψ.proj_eq_symm_of_closedPicture S hin' hout' (hwin _ h1.1.le h1.2.le)).2
      rw [hts] at h2
      exact ⟨_, hz, h2.symm⟩
  have hsupp : ∀ l, ∀ s ∈ closure (P l), p (c l s) ∈ e'.symm '' Wp ∧
      p (c' l s) ∈ e'.symm '' Wp := by
    intro l
    have hcl : IsClosed {s | p (c l s) ∈ e'.symm '' Wp ∧ p (c' l s) ∈ e'.symm '' Wp} :=
      (hWclosed.preimage (hp.1.continuous_comp_core hc l)).inter
        (hWclosed.preimage (hp.1.continuous_comp_core hc' l))
    refine closure_minimal (fun s hs => ?_) hcl
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hP l s hs
    exact ⟨(hshadow l s).1 ⟨h1, Or.inl h2⟩, (hshadow l s).2 ⟨h3, Or.inr h4⟩⟩
  intro q hq
  have hqW : q ∉ e'.symm '' Wp := by
    rintro ⟨z, hz, rfl⟩
    have hzt : z ∈ e'.target := by rw [he't]; exact mem_univ _
    have h1 := hWpwin z hz
    refine hq (e'.map_target hzt) ?_
    rw [e'.right_inv hzt]
    exact h1
  refine IsShadowDiagram.eq_off_of_eventuallyEq hp hc hc' hreg hreg' hD hD' hWclosed
    (fun l s hls => hcc l s fun hcon => ?_) hqW
  have h1 := hsupp l s hcon
  rcases hls with h2 | h2
  · exact h2 h1.1
  · exact h2 h1.2

/-! ### The window picture of a triple point -/

/-- **At a triple point the germ before the event and the hybrid germ are graph pictures of
three strands in one window.**  Let a smooth family of band germs move only over a disc of the
base chart `e` of a fibre chart and let the shadows of its cores have a nondegenerate triple
point at the time `c`, at the point `x₀ = e (p (G c i (s₁, 0)))` of the chart.  Then there is
`ρ > 0` such that for every slope function `σ` of period `1` on the parameter lines, with values
in `[0, 1]`, equal to `0` where the shadow of the core at the time `c` does not lie within `ρ`
of `x₀` in the chart, there is `δ > 0` such that for all times `c - δ < a' < c < b' < c + δ`:
if the cores at the time `a'` have regular shadows and the hybrid
`H l (s, t) = G (a' + (b' - a') σ l s) l (s, t)` is a band germ whose cores have regular
shadows, then a shadow diagram `Da'` of the cores at the time `a'` and a shadow diagram `DH` of
the cores of the hybrid are, in one window of a smooth chart of the surface with the domain of
`e`, graph pictures with
the same signs of three graphs which cross pairwise once, the crossing of the first two graphs
not over the crossing of the first and the third, and which agree near the two sides of the
window; the two diagrams agree outside the open window; and the signs are those of three
strands at three different heights: the sign of the first and the third graph is the sign of
the first two or the sign of the last two. -/
theorem IsTripleEvent.exists_isTripleCrossing_hybrid [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) {i j k : Fin n} {s₁ s₂ s₃ : ℝ}
    (hev : IsTripleEvent o p e (fun u i s => G u i (s, 0)) c i j k s₁ s₂ s₃) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ σ : Fin n → ℝ → ℝ,
      (∀ l, ContDiff ℝ ∞ (σ l)) → (∀ l s, σ l (s + 1) = σ l s) →
      (∀ l s, σ l s ∈ Set.Icc (0 : ℝ) 1) →
      (∀ l s, p (G c l (s, 0)) ∉ e.symm '' Metric.ball (e (p (G c i (s₁, 0)))) ρ → σ l s = 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
        IsRegularOver o p (fun l s => G a' l (s, 0)) Set.univ →
        IsBandGerm I (fun l (q : ℝ × ℝ) => G (a' + (b' - a') * σ l q.1) l q) →
        IsRegularOver o p (fun l s => G (a' + (b' - a') * σ l s) l (s, 0)) Set.univ →
        ∀ Da' DH : SurfaceDiagram (∅ : Set F),
          IsShadowDiagram o p (fun l s => G a' l (s, 0)) Da' →
          IsShadowDiagram o p (fun l s => G (a' + (b' - a') * σ l s) l (s, 0)) DH →
          ∃ (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
            (z₀ : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ r₂ : ℝ) (f g : Fin 3 → ℝ → ℝ)
            (d : Fin 3 → Fin 3 → ℝ) (a₀₁ a₀₂ a₁₂ b₀₁ b₀₂ b₁₂ : ℝ),
            IsSmoothChart (𝓡 2) e' ∧ e'.source = e.source ∧ r₀ < r₁ ∧
            {z | |z 0 - z₀ 0| ≤ r₁ ∧ |z 1 - z₀ 1| ≤ r₂} ⊆ e'.target ∧
            IsGraphPicture e' z₀ r₁ r₂ f (fun i j _ => d i j) Da' ∧
            IsGraphPicture e' z₀ r₁ r₂ g (fun i j _ => d i j) DH ∧
            AgreeOff e' z₀ r₁ r₂ Da' DH ∧
            (∀ i x, r₀ ≤ |x - z₀ 0| → |x - z₀ 0| ≤ r₁ → f i x = g i x) ∧
            IsTripleCrossing (z₀ 0) r₀ r₁ f a₀₁ a₀₂ a₁₂ ∧
            IsTripleCrossing (z₀ 0) r₀ r₁ g b₀₁ b₀₂ b₁₂ ∧ a₀₁ ≠ a₀₂ ∧ b₀₁ ≠ b₀₂ ∧
            (∀ i j, i < j → d i j = 1 ∨ d i j = -1) ∧ (d 0 2 = d 0 1 ∨ d 0 2 = d 1 2) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hC : IsCoreFamily I fun u l s => G u l (s, 0) := hG.isCoreFamily
  have hlocC : IsLocalCoreFamily p e r fun u l s => G u l (s, 0) := hloc.isLocalCoreFamily
  have hCc : IsCoreSystem I fun l s => G c l (s, 0) := hC.2 c hc01
  -- the three branches
  set κ₀ : Fin 3 → Fin n := ![i, j, k] with hκ₀
  set s₀ : Fin 3 → ℝ := ![s₁, s₂, s₃] with hs₀
  set y₀ : F := p (G c i (s₁, 0)) with hy₀
  set x₀ : EuclideanSpace ℝ (Fin 2) := e y₀ with hx₀
  have hy₀src : y₀ ∈ e.source := hev.mem_source
  have hsh : ∀ β, p (G c (κ₀ β) (s₀ β, 0)) = y₀ := by
    intro β
    fin_cases β
    · rfl
    · exact hev.proj_eq₁₂.symm
    · exact (hev.proj_eq₁₂.trans hev.proj_eq₂₃).symm
  have hsymm : ∀ {a b : Fin n} {u v : ℝ}, ¬ (a = b ∧ ∃ m : ℤ, v = u + m) →
      ¬ (b = a ∧ ∃ m : ℤ, u = v + m) := by
    rintro a b u v h ⟨hba, m, hm⟩
    exact h ⟨hba.symm, -m, by rw [hm]; push_cast; ring⟩
  have hne₀ : ∀ β β', β ≠ β' → ¬ (κ₀ β = κ₀ β' ∧ ∃ m : ℤ, s₀ β' = s₀ β + m) := by
    intro β β' hββ'
    fin_cases β <;> fin_cases β'
    · exact absurd rfl hββ'
    · exact hev.ne₁₂
    · exact hev.ne₁₃
    · exact hsymm hev.ne₁₂
    · exact absurd rfl hββ'
    · exact hev.ne₂₃
    · exact hsymm hev.ne₁₃
    · exact hsymm hev.ne₂₃
    · exact absurd rfl hββ'
  by_cases hfar : x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r
  swap
  · -- the triple point is away from the disc: it would persist
    have hstat : ∀ β, ∀ u ∈ Icc (0 : ℝ) 1, G u (κ₀ β) (s₀ β, 0) = G 0 (κ₀ β) (s₀ β, 0) := by
      intro β
      rcases hlocC (κ₀ β) (s₀ β) with h1 | h2
      · exact h1
      · exfalso
        have h3 : p (G c (κ₀ β) (s₀ β, 0)) ∈ e.symm '' Metric.closedBall 0 r := h2 c hc01
        rw [hsh β] at h3
        exact hfar (hψ.mem_symm_image_iff.1 h3).2
    refine ⟨1, one_pos, fun σ _ _ _ _ => ⟨min c (1 - c), lt_min hc.1 (sub_pos.2 hc.2),
      fun a' b' ha' ha'c hcb' hb' hrega _ _ Da' DH _ _ => ?_⟩⟩
    exfalso
    have ha'01 : a' ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [min_le_left c (1 - c)], by linarith [hc.2]⟩
    have heq : ∀ β, p (G a' (κ₀ β) (s₀ β, 0)) = y₀ := fun β => by
      rw [hstat β a' ha'01, ← hstat β c hc01, hsh β]
    rcases hrega.2.2 i j k s₁ s₂ s₃ (mem_univ _) ((heq 0).trans (heq 1).symm)
      ((heq 1).trans (heq 2).symm) with h | h | h
    · exact hev.ne₁₂ h
    · exact hev.ne₂₃ h
    · exact hev.ne₁₃ h
  -- the closed picture of the cores
  have hx₀r : ‖x₀‖ ≤ r := mem_closedBall_zero_iff.1 hfar
  have hy₀x₀ : e.symm x₀ = y₀ := e.left_inv hy₀src
  have hregc : IsRegularOver o p (fun l s => G c l (s, 0))
      (e.symm '' Metric.closedBall 0 r)ᶜ := by
    refine hev.isRegularOver.mono fun y hy hy' => hy ?_
    rw [mem_singleton_iff] at hy'
    rw [hy']
    exact ⟨x₀, hfar, hy₀x₀⟩
  obtain ⟨K, hKs, hKp, hKin, hKout, -, -⟩ :=
    hlocC.exists_closedPicture hp.1 hψ hC hc01 hregc (lt_add_one r)
  have hKc : ∀ u l, ContDiff ℝ ∞ (K u l) := fun u l =>
    (hKs l).comp (contDiff_const.prodMk contDiff_id)
  -- near the three parameters the closed picture is the shadow
  have hnear : ∀ β, ∀ᶠ s in 𝓝 (s₀ β),
      K c (κ₀ β) (2 * Real.pi * s) = e (p (G c (κ₀ β) (s, 0))) := by
    intro β
    have hcont : Continuous fun s => p (G c (κ₀ β) (s, 0)) :=
      hp.1.continuous_comp_core hCc (κ₀ β)
    have hopen : IsOpen (e.symm '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r + 1)) :=
      hψ.isOpen_symm_image Metric.isOpen_ball
    have hmem : p (G c (κ₀ β) (s₀ β, 0)) ∈
        e.symm '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r + 1) := by
      rw [hsh β]
      exact ⟨x₀, by rw [mem_ball_zero_iff]; linarith, hy₀x₀⟩
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with s hs
    exact hKin c hc01 (κ₀ β) s (image_mono Metric.ball_subset_closedBall hs)
  -- the velocities of the three branches
  set V : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun β => deriv (fun s => e (p (G c (κ₀ β) (s, 0)))) (s₀ β) with hV
  have hVK : ∀ β, V β = (2 * Real.pi) • deriv (K c (κ₀ β)) (2 * Real.pi * s₀ β) := fun β =>
    deriv_shadow_eq_of_eventually_eq (hnear β)
  have hVdet : ∀ β β', β ≠ β' → planeDet (V β) (V β') ≠ 0 := by
    intro β β' hββ'
    fin_cases β <;> fin_cases β'
    · exact absurd rfl hββ'
    · exact hev.planeDet_ne_zero₁₂
    · exact hev.planeDet_ne_zero₁₃
    · rw [planeDet_swap]
      exact neg_ne_zero.2 hev.planeDet_ne_zero₁₂
    · exact absurd rfl hββ'
    · exact hev.planeDet_ne_zero₂₃
    · rw [planeDet_swap]
      exact neg_ne_zero.2 hev.planeDet_ne_zero₁₃
    · rw [planeDet_swap]
      exact neg_ne_zero.2 hev.planeDet_ne_zero₂₃
    · exact absurd rfl hββ'
  have hV0 : ∀ β, V β ≠ 0 := by
    intro β hβ
    obtain ⟨β', hβ'⟩ : ∃ β' : Fin 3, β ≠ β' := by
      fin_cases β
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    exact hVdet β β' hβ' (by rw [hβ]; simp [planeDet])
  -- a shear after which no branch is vertical
  obtain ⟨t, ht⟩ := exists_planeShear_apply_zero_ne_zero V hV0
  set S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := planeShear t with hS
  have hSdet : ∀ a b, planeDet (S a) (S b) = planeDet a b := planeDet_planeShear t
  set K' : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u l τ => S (K u l τ) with hK'
  have hK's : ∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => K' q.1 l q.2 := fun l =>
    S.contDiff.comp (hKs l)
  have hK'p : ∀ u l, Function.Periodic (K' u l) (2 * Real.pi) := fun u l τ => by
    simp only [hK']
    rw [hKp u l τ]
  have hW : ∀ β, deriv (K' c (κ₀ β)) (2 * Real.pi * s₀ β) = (2 * Real.pi)⁻¹ • S (V β) := by
    intro β
    have hd : DifferentiableAt ℝ (K c (κ₀ β)) (2 * Real.pi * s₀ β) :=
      (hKc c (κ₀ β)).differentiable (by simp) _
    have h1 : deriv (K' c (κ₀ β)) (2 * Real.pi * s₀ β) =
        S (deriv (K c (κ₀ β)) (2 * Real.pi * s₀ β)) :=
      ((S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt
        _ hd.hasDerivAt).deriv
    rw [h1, hVK β, map_smul, smul_smul, inv_mul_cancel₀ hpi.ne', one_smul]
  -- the branches in the order of their slopes
  set slope : Fin 3 → ℝ := fun β => S (V β) 1 / S (V β) 0 with hslope
  have hslope_inj : Function.Injective slope := by
    intro β β' h
    by_contra hββ'
    have h1 : S (V β) 1 * S (V β') 0 = S (V β') 1 * S (V β) 0 :=
      (div_eq_div_iff (ht β) (ht β')).1 h
    refine hVdet β β' hββ' ?_
    rw [← hSdet, planeDet]
    linarith
  set π : Equiv.Perm (Fin 3) := Tuple.sort slope with hπ
  have hstrict : StrictMono (slope ∘ π) :=
    (Tuple.monotone_sort slope).strictMono_of_injective (hslope_inj.comp π.injective)
  set κ : Fin 3 → Fin n := fun β => κ₀ (π β) with hκ
  set τ : Fin 3 → ℝ := fun β => 2 * Real.pi * s₀ (π β) with hτdef
  have hv : ∀ β, deriv (K' c (κ β)) (τ β) 0 ≠ 0 := by
    intro β
    rw [hW (π β)]
    show (2 * Real.pi)⁻¹ * S (V (π β)) 0 ≠ 0
    exact mul_ne_zero (inv_ne_zero hpi.ne') (ht (π β))
  have hm : StrictMono fun β => deriv (K' c (κ β)) (τ β) 1 / deriv (K' c (κ β)) (τ β) 0 := by
    have h1 : (fun β => deriv (K' c (κ β)) (τ β) 1 / deriv (K' c (κ β)) (τ β) 0) =
        slope ∘ π := by
      funext β
      rw [hW (π β)]
      show (2 * Real.pi)⁻¹ * S (V (π β)) 1 / ((2 * Real.pi)⁻¹ * S (V (π β)) 0) = _
      rw [mul_div_mul_left _ _ (inv_ne_zero hpi.ne')]
      rfl
    rw [h1]
    exact hstrict
  have hτ : ∀ β, K' c (κ β) (τ β) = S x₀ := by
    intro β
    show S (K c (κ₀ (π β)) (2 * Real.pi * s₀ (π β))) = S x₀
    rw [(hnear (π β)).self_of_nhds, hsh (π β)]
  have hx : ∀ l τ', K' c l τ' = S x₀ → ∃ β, SameParam (κ β) l (τ β) τ' := by
    intro l τ' hl
    have h1 : K c l τ' = x₀ := S.injective hl
    have hts : 2 * Real.pi * (τ' / (2 * Real.pi)) = τ' := mul_div_cancel₀ τ' hpi.ne'
    have hmem : p (G c l (τ' / (2 * Real.pi), 0)) ∈ e.symm '' Metric.closedBall 0 (r + 1) := by
      by_contra hcon
      have h2 := hKout c hc01 l _ hcon
      rw [hts, h1] at h2
      linarith
    have h2 := hKin c hc01 l _ hmem
    rw [hts, h1] at h2
    have hsrc := (hψ.mem_symm_image_iff.1 hmem).1
    have h3 : p (G c l (τ' / (2 * Real.pi), 0)) = y₀ := by
      rw [← e.left_inv hsrc, ← h2, hy₀x₀]
    have key : ∀ β₀ : Fin 3, (l = κ₀ β₀ ∧ ∃ m : ℤ, τ' / (2 * Real.pi) = s₀ β₀ + m) →
        ∃ β, SameParam (κ β) l (τ β) τ' := by
      rintro β₀ ⟨hl₀, m, hm⟩
      refine ⟨π.symm β₀, ?_, -m, ?_⟩
      · show κ₀ (π (π.symm β₀)) = l
        rw [Equiv.apply_symm_apply, hl₀]
      · show 2 * Real.pi * s₀ (π (π.symm β₀)) - τ' = ((-m : ℤ) : ℝ) * (2 * Real.pi)
        rw [Equiv.apply_symm_apply, ← hts, hm]
        push_cast
        ring
    rcases hev.eq_of_proj_eq l _ h3 with h | h | h
    · exact key 0 h
    · exact key 1 h
    · exact key 2 h
  -- a window about the triple point which lies over the open disc of the closed picture
  obtain ⟨r₀, hr₀, hwin⟩ := exists_forall_norm_symm_lt S hx₀r
  -- the heights of the three branches over the triple point
  have hPr : ∀ β, G c (κ β) (s₀ (π β), 0) ∈ range ψ := fun β =>
    hψ.mem_range _ (hCc.2.2.2.2 (κ β) (s₀ (π β))) (by
      show p (G c (κ₀ (π β)) (s₀ (π β), 0)) ∈ e.source
      rw [hsh (π β)]
      exact hy₀src)
  set hgt : Fin 3 → ℝ := fun β => chartHeight ψ (G c (κ β) (s₀ (π β), 0)) with hhgt
  have hgt_ne : ∀ β β', β ≠ β' → hgt β ≠ hgt β' := by
    intro β β' hββ'
    refine hψ.chartHeight_ne (hPr β) (hPr β') ?_ ?_
    · show p (G c (κ₀ (π β)) (s₀ (π β), 0)) = p (G c (κ₀ (π β')) (s₀ (π β'), 0))
      rw [hsh (π β), hsh (π β')]
    · intro heq
      exact hne₀ (π β) (π β') (π.injective.ne hββ')
        (hCc.2.2.2.1 (κ₀ (π β)) (κ₀ (π β')) (s₀ (π β)) (s₀ (π β')) heq)
  obtain ⟨g, hg, hcmp⟩ := exists_forall_lt_iff_of_injective
    (fun β β' h => by_contra fun hne => hgt_ne β β' hne h : Function.Injective hgt)
  choose η hη hηprop using fun β =>
    hG.exists_forall_abs_chartHeight_sub_lt hψ (hPr β) hg
  set η₀ : ℝ := min (η 0) (min (η 1) (η 2)) with hη₀def
  have hη₀ : 0 < η₀ := lt_min (hη 0) (lt_min (hη 1) (hη 2))
  have hη₀le : ∀ β, η₀ ≤ η β := by
    intro β
    fin_cases β
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hw₀ : 0 < Real.pi * η₀ := mul_pos Real.pi_pos hη₀
  -- the window picture
  obtain ⟨w, ℓ, h, ρ, ς, hw, hww₀, hℓ, hℓr₀, hh, hhr₀, hρ, hς, hdisj, hσall⟩ :=
    Diagram.exists_triple_window hK's hK'p hτ hx hv hm hw₀ hr₀
  have hheights : ∀ u, |u - c| < η₀ → ∀ β, ∀ t ∈ Icc (τ β - w) (τ β + w),
      |chartHeight ψ (G u (κ β) (t / (2 * Real.pi), 0)) - hgt β| < g := by
    intro u hu β t ht
    refine hηprop β u (t / (2 * Real.pi)) (hu.trans_le (hη₀le β)) ?_
    have h1 : t / (2 * Real.pi) - s₀ (π β) = (t - τ β) / (2 * Real.pi) := by
      simp only [hτdef]
      field_simp
    have h2 : |t - τ β| ≤ Real.pi * η₀ := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    rw [h1, abs_div, abs_of_pos hpi, div_lt_iff₀ hpi]
    have h3 : Real.pi * η₀ ≤ Real.pi * η β :=
      mul_le_mul_of_nonneg_left (hη₀le β) Real.pi_pos.le
    have h4 : 0 < Real.pi * η β := mul_pos Real.pi_pos (hη β)
    linarith only [h2, h3, h4]
  have hwin' : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0 - S x₀ 0| ≤ ℓ → |z 1 - S x₀ 1| ≤ h →
      ‖S.symm z‖ < r + 1 := fun z h0 h1 => hwin z (h0.trans hℓr₀) (h1.trans hhr₀)
  -- the radius of the slope functions
  set Sn : ℝ := ‖(S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ with hSn
  have hSn0 : 0 ≤ Sn := norm_nonneg _
  set ρ₃ : ℝ := min (ρ / (Sn + 1)) 1 with hρ₃
  have hρ₃pos : 0 < ρ₃ := lt_min (by positivity) one_pos
  refine ⟨ρ₃, hρ₃pos, fun σ hσs hσp hσ01 hσ0 => ?_⟩
  set σ' : Fin n → ℝ → ℝ := fun l τ' => σ l (τ' / (2 * Real.pi)) with hσ'
  have hσ's : ∀ l, ContDiff ℝ ∞ (σ' l) := fun l => (hσs l).comp (contDiff_id.div_const _)
  have hσ'p : ∀ l, Function.Periodic (σ' l) (2 * Real.pi) := by
    intro l τ'
    simp only [hσ']
    rw [add_div, div_self hpi.ne', hσp]
  have hσ's' : ∀ l s, σ' l (2 * Real.pi * s) = σ l s := fun l s => by
    simp only [hσ']
    rw [mul_div_cancel_left₀ s hpi.ne']
  have hσ'0 : ∀ l τ', ρ ≤ dist (K' c l τ') (S x₀) → σ' l τ' = 0 := by
    intro l τ' hdist
    by_contra hne
    have hts : 2 * Real.pi * (τ' / (2 * Real.pi)) = τ' := mul_div_cancel₀ τ' hpi.ne'
    have hmem : p (G c l (τ' / (2 * Real.pi), 0)) ∈ e.symm '' Metric.ball x₀ ρ₃ := by
      by_contra hcon
      exact hne (hσ0 l _ hcon)
    obtain ⟨v, hv, hveq⟩ := hmem
    have hv' : ‖v - x₀‖ < ρ₃ := by rwa [mem_ball_iff_norm] at hv
    have hvball : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r + 1) := by
      rw [mem_closedBall_zero_iff]
      have h2 : ‖v‖ ≤ ‖v - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (v - x₀) x₀
      linarith [min_le_right (ρ / (Sn + 1)) 1]
    have h2 := hKin c hc01 l _ ⟨v, hvball, hveq⟩
    rw [hts, ← hveq, e.right_inv (by rw [hψ.target_eq]; exact mem_univ _)] at h2
    have h3 : dist (K' c l τ') (S x₀) < ρ := by
      show dist (S (K c l τ')) (S x₀) < ρ
      rw [h2, dist_eq_norm, ← map_sub]
      have h4 : ‖S (v - x₀)‖ ≤ Sn * ‖v - x₀‖ :=
        (S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).le_opNorm _
      have h5 : ‖v - x₀‖ < ρ / (Sn + 1) := lt_of_lt_of_le hv' (min_le_left _ _)
      have h6 : 0 < Sn + 1 := by positivity
      have h7 : ‖v - x₀‖ * (Sn + 1) < ρ := (lt_div_iff₀ h6).1 h5
      linarith only [h4, h7, norm_nonneg (v - x₀)]
    linarith
  obtain ⟨δ₁, hδ₁, hwinAll⟩ := hσall σ' hσ's hσ'p hσ'0
  refine ⟨min δ₁ (min η₀ (min c (1 - c))),
    lt_min hδ₁ (lt_min hη₀ (lt_min hc.1 (sub_pos.2 hc.2))),
    fun a' b' ha' ha'c hcb' hb' hrega hBG hregH Da' DH hDa' hDH => ?_⟩
  have hδδ₁ : min δ₁ (min η₀ (min c (1 - c))) ≤ δ₁ := min_le_left _ _
  have hδη₀ : min δ₁ (min η₀ (min c (1 - c))) ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : min δ₁ (min η₀ (min c (1 - c))) ≤ c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc' : min δ₁ (min η₀ (min c (1 - c))) ≤ 1 - c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hσoff, f, g', hgwf, hgwg, -, hσ0', hside, hFG⟩ := hwinAll a' b'
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
  have ha'01 : a' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the times of the hybrid
  have htime : ∀ l s, a' + (b' - a') * σ l s ∈ Icc a' b' := by
    intro l s
    have h1 := hσ01 l s
    have hab : 0 ≤ b' - a' := by linarith only [ha'c, hcb']
    have h2 := mul_nonneg hab h1.1
    have h3 := mul_le_mul_of_nonneg_left h1.2 hab
    exact ⟨by linarith only [h2], by linarith only [h3]⟩
  have htime01 : ∀ l s, a' + (b' - a') * σ l s ∈ Icc (0 : ℝ) 1 := fun l s =>
    ⟨by linarith [(htime l s).1], by linarith [(htime l s).2]⟩
  have htimeη : ∀ l s, |a' + (b' - a') * σ l s - c| < η₀ := fun l s => by
    rw [abs_lt]
    constructor <;> linarith [(htime l s).1, (htime l s).2]
  have ha'η : |a' - c| < η₀ := by
    rw [abs_lt]
    constructor <;> linarith
  have hca : IsCoreSystem I fun l s => G a' l (s, 0) := hC.2 a' ha'01
  have hcH : IsCoreSystem I fun l s => G (a' + (b' - a') * σ l s) l (s, 0) := hBG.isCoreSystem
  set e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)) :=
    e.transHomeomorph S.toHomeomorph with he'
  set δm : Fin 3 → Fin 3 → ℝ := fun β β' => if hgt β < hgt β' then 1 else -1 with hδm
  -- the two plane systems are closed pictures of the two core systems
  set ZH : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun l τ' => K' (a' + (b' - a') * σ' l τ') l τ' with hZH
  have hZHp : ∀ l, Function.Periodic (ZH l) (2 * Real.pi) := fun l τ' => by
    simp only [hZH]
    rw [hσ'p l τ', hK'p _ l τ']
  have hina : ∀ l s, p (G a' l (s, 0)) ∈ e.symm '' Metric.closedBall 0 (r + 1) →
      K' a' l (2 * Real.pi * s) = S (e (p (G a' l (s, 0)))) := fun l s hmem => by
    show S (K a' l (2 * Real.pi * s)) = _
    rw [hKin a' ha'01 l s hmem]
  have houta : ∀ l s, p (G a' l (s, 0)) ∉ e.symm '' Metric.closedBall 0 (r + 1) →
      r + 1 < ‖S.symm (K' a' l (2 * Real.pi * s))‖ := fun l s hmem => by
    show r + 1 < ‖S.symm (S (K a' l (2 * Real.pi * s)))‖
    rw [S.symm_apply_apply]
    exact hKout a' ha'01 l s hmem
  have hinH : ∀ l s, p (G (a' + (b' - a') * σ l s) l (s, 0)) ∈
      e.symm '' Metric.closedBall 0 (r + 1) →
      ZH l (2 * Real.pi * s) = S (e (p (G (a' + (b' - a') * σ l s) l (s, 0)))) :=
    fun l s hmem => by
      show S (K (a' + (b' - a') * σ' l (2 * Real.pi * s)) l (2 * Real.pi * s)) = _
      rw [hσ's', hKin _ (htime01 l s) l s hmem]
  have houtH : ∀ l s, p (G (a' + (b' - a') * σ l s) l (s, 0)) ∉
      e.symm '' Metric.closedBall 0 (r + 1) → r + 1 < ‖S.symm (ZH l (2 * Real.pi * s))‖ :=
    fun l s hmem => by
      show r + 1 < ‖S.symm (S (K (a' + (b' - a') * σ' l (2 * Real.pi * s)) l
        (2 * Real.pi * s)))‖
      rw [S.symm_apply_apply, hσ's']
      exact hKout _ (htime01 l s) l s hmem
  -- the two shadow diagrams are graph pictures in the window
  have hGPa : IsGraphPicture e' (S x₀) ℓ h f (fun β β' _ => δm β β') Da' := by
    refine hDa'.isGraphPicture_of_isGraphWindow hp.1 hψ hca hrega S hSdet (hK'p a') hina houta
      hwin' hgwf hdisj
      (fun β β' hββ' ξ hξ _ => (hFG f (Or.inl rfl)).1 β β' hββ' ξ hξ.le) ?_
    intro β β' hββ' t ht t' ht' _ _
    exact if_congr (hcmp β β' hββ'.ne _ _ (hheights a' ha'η β t ht)
      (hheights a' ha'η β' t' ht')).symm rfl rfl
  have hGPH : IsGraphPicture e' (S x₀) ℓ h g' (fun β β' _ => δm β β') DH := by
    refine hDH.isGraphPicture_of_isGraphWindow hp.1 hψ hcH hregH S hSdet hZHp hinH houtH
      hwin' hgwg hdisj
      (fun β β' hββ' ξ hξ _ => (hFG g' (Or.inr rfl)).1 β β' hββ' ξ hξ.le) ?_
    intro β β' hββ' t ht t' ht' _ _
    exact if_congr (hcmp β β' hββ'.ne _ _
      (hheights _ (htimeη (κ β) (t / (2 * Real.pi))) β t ht)
      (hheights _ (htimeη (κ β') (t' / (2 * Real.pi))) β' t' ht')).symm rfl rfl
  have he't : e'.target = univ := by
    rw [he', OpenPartialHomeomorph.transHomeomorph_target, hψ.target_eq, preimage_univ]
  -- the two diagrams agree outside the open window
  have hoff : AgreeOff e' (S x₀) ℓ h Da' DH := by
    refine hDa'.agreeOff_of_graphs hp hψ hca hcH hrega hregH hDH S hina houta hinH houtH
      (half_lt_self hℓ) hwin' (fun β => (hgwf.contDiff β).continuous)
      (fun β => (hgwg.contDiff β).continuous) hgwf.abs_lt hgwg.abs_lt
      (P := fun l => Function.support (σ l)) (fun l s hne => ?_) (fun l s hs => ?_)
    · have h1 : ¬ ∀ β, ¬ PlaneDiagram.OnArc (κ β) (τ β - w) (τ β + w) l (2 * Real.pi * s) := by
        intro hcon
        exact hne (by rw [← hσ's' l s]; exact hσoff l _ hcon)
      obtain ⟨β, hβ⟩ := not_forall.1 h1
      obtain ⟨hl, m, hm⟩ := not_not.1 hβ
      subst hl
      set t₁ : ℝ := 2 * Real.pi * s + m * (2 * Real.pi) with ht₁
      have hσt₁ : σ' (κ β) t₁ = σ (κ β) s := by
        rw [ht₁, (hσ'p (κ β)).int_mul m, hσ's']
      have hKt₁ : ∀ u, K' u (κ β) t₁ = K' u (κ β) (2 * Real.pi * s) := fun u => by
        rw [ht₁, (hK'p u (κ β)).int_mul m]
      have h2 := hσ0' β t₁ hm
      have h3 : ¬ (ℓ / 2 ≤ |K' a' (κ β) t₁ 0 - S x₀ 0| ∨
          ℓ / 2 ≤ |K' (a' + (b' - a') * σ' (κ β) t₁) (κ β) t₁ 0 - S x₀ 0|) := by
        intro hcon
        exact hne (by rw [← hσt₁]; exact h2 hcon)
      rw [not_or, not_le, not_le] at h3
      have h4 := hgwf.eq_graph β t₁ hm (h3.1.le.trans (half_le_self hℓ.le))
      have h5 := hgwg.eq_graph β t₁ hm (h3.2.le.trans (half_le_self hℓ.le))
      have hZt₁ : ZH (κ β) (2 * Real.pi * s) = K' (a' + (b' - a') * σ' (κ β) t₁) (κ β) t₁ := by
        show K' (a' + (b' - a') * σ' (κ β) (2 * Real.pi * s)) (κ β) (2 * Real.pi * s) = _
        rw [hKt₁, hσt₁, hσ's']
      refine ⟨⟨?_, β, ?_⟩, ?_, β, ?_⟩
      · rw [← hKt₁]
        exact h3.1.le
      · rw [← hKt₁]
        exact h4
      · rw [hZt₁]
        exact h3.2.le
      · rw [hZt₁]
        exact h5
    · have h2 : σ l =ᶠ[𝓝 s] 0 := notMem_tsupport_iff_eventuallyEq.1 hs
      filter_upwards [h2] with s' hs'
      show G (a' + (b' - a') * σ l s') l (s', 0) = G a' l (s', 0)
      rw [hs', Pi.zero_apply, mul_zero, add_zero]
  -- three graphs which cross pairwise once, at three different places
  have htc : ∀ F : Fin 3 → ℝ → ℝ, F = f ∨ F = g' → ∃ a₀₁ a₀₂ a₁₂ : ℝ,
      IsTripleCrossing (S x₀ 0) (ℓ / 2) ℓ F a₀₁ a₀₂ a₁₂ ∧ F 0 a₀₁ = F 1 a₀₁ ∧
        F 0 a₀₂ = F 2 a₀₂ := by
    intro F hF
    obtain ⟨hsl, hcr⟩ := hFG F hF
    obtain ⟨a₀₁, h01, e01, p01⟩ := hcr 0 1 (by decide)
    obtain ⟨a₀₂, h02, e02, p02⟩ := hcr 0 2 (by decide)
    obtain ⟨a₁₂, h12, e12, p12⟩ := hcr 1 2 (by decide)
    exact ⟨a₀₁, a₀₂, a₁₂, ⟨h01, h02, h12, p01, p02, p12,
      hsl 0 1 (by decide) a₀₁ (h01.le.trans (half_le_self hℓ.le)),
      hsl 0 2 (by decide) a₀₂ (h02.le.trans (half_le_self hℓ.le)),
      hsl 1 2 (by decide) a₁₂ (h12.le.trans (half_le_self hℓ.le))⟩, e01, e02⟩
  obtain ⟨a₀₁, a₀₂, a₁₂, htcf, hf01, hf02⟩ := htc f (Or.inl rfl)
  obtain ⟨b₀₁, b₀₂, b₁₂, htcg, hg01, hg02⟩ := htc g' (Or.inr rfl)
  have ha : a₀₁ ≠ a₀₂ := by
    intro heq
    rw [← heq] at hf02
    exact hrega.ne_of_isGraphWindow hψ S hina houta hwin' hgwf hdisj
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
      (htcf.abs_lt₀₁.le.trans (half_le_self hℓ.le)) hf01 hf02
  have hb : b₀₁ ≠ b₀₂ := by
    intro heq
    rw [← heq] at hg02
    exact hregH.ne_of_isGraphWindow hψ S hinH houtH hwin' hgwg hdisj
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
      (htcg.abs_lt₀₁.le.trans (half_le_self hℓ.le)) hg01 hg02
  have hδpm : ∀ β β' : Fin 3, β < β' → δm β β' = 1 ∨ δm β β' = -1 := by
    intro β β' _
    by_cases hlt : hgt β < hgt β'
    · exact Or.inl (if_pos hlt)
    · exact Or.inr (if_neg hlt)
  exact ⟨e', S x₀, ℓ / 2, ℓ, h, f, g', δm, a₀₁, a₀₂, a₁₂, b₀₁, b₀₂, b₁₂,
    (hp.2 e ψ hψ).transLinear S, by rw [he', OpenPartialHomeomorph.transHomeomorph_source],
    half_lt_self hℓ, by rw [he't]; exact subset_univ _, hGPa, hGPH,
    hoff, hside, htcf, htcg, ha, hb, hδpm,
    ite_height_lt_eq_or (hgt_ne 0 1 (by decide)) (hgt_ne 1 2 (by decide))⟩

end Skein.Fibred
