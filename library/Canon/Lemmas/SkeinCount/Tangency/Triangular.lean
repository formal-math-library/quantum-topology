/-
Triangular diffeomorphisms of space as changes of adapted coordinates.
-/
import Canon.Lemmas.SkeinCount.Adapted.AxialFamily

/-!
# Triangular maps of space

The maps `(x, y, z) ↦ (a x, n x * l y + m x, c z)` preserve the direction of the third axis, and
their Jacobian determinant is the product of the partial derivatives.

## Main results

* `SkeinsOnBranes.isAxialFamily_triangular`: smooth families of such maps are axial families.
-/

open Set Module
open scoped ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The map `(x, y, z) ↦ (a x, n x * l y + m x, c z)`. -/
def triangular (a n m l c : ℝ → ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a (v 0), n (v 0) * l (v 1) + m (v 0), c (v 2)]

/-- A linear triangular map. -/
def triangularDeriv (a n m c : ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  ContinuousLinearMap.pi ![a • ContinuousLinearMap.proj 0,
    m • ContinuousLinearMap.proj 0 + n • ContinuousLinearMap.proj 1, c • ContinuousLinearMap.proj 2]

theorem det_triangularDeriv (a n m c : ℝ) : (triangularDeriv a n m c).det = a * n * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three]
  simp [LinearMap.toMatrix'_apply, triangularDeriv]

theorem triangularDeriv_single (a n m c : ℝ) :
    triangularDeriv a n m c (Pi.single 2 1) = Pi.single 2 c := by
  funext i
  fin_cases i <;> simp [triangularDeriv]

theorem hasFDerivAt_triangular {a n m l c : ℝ → ℝ} {a' n' m' l' c' : ℝ} {v : Fin 3 → ℝ}
    (ha : HasDerivAt a a' (v 0)) (hn : HasDerivAt n n' (v 0)) (hm : HasDerivAt m m' (v 0))
    (hl : HasDerivAt l l' (v 1)) (hc : HasDerivAt c c' (v 2)) :
    HasFDerivAt (triangular a n m l c)
      (triangularDeriv a' (n (v 0) * l') (n' * l (v 1) + m') c') v := by
  have hv (i : Fin 3) : HasFDerivAt (fun v : Fin 3 → ℝ => v i)
      (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) v := hasFDerivAt_apply i v
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · exact (ha.comp_hasFDerivAt v (hv 0)).congr_fderiv (by ext w; simp [triangularDeriv])
  · refine (((hn.comp_hasFDerivAt v (hv 0)).mul (hl.comp_hasFDerivAt v (hv 1))).add
      (hm.comp_hasFDerivAt v (hv 0))).congr_fderiv ?_
    ext w
    simp [triangularDeriv]
    ring
  · exact (hc.comp_hasFDerivAt v (hv 2)).congr_fderiv (by ext w; simp [triangularDeriv])

/-- **Smooth families of triangular maps are axial families.** -/
theorem isAxialFamily_triangular {T : Set ℝ} {V W : ℝ → Set (Fin 3 → ℝ)} {a n m c : ℝ × ℝ → ℝ}
    {l : ℝ → ℝ} (hV : IsOpen {q : ℝ × (Fin 3 → ℝ) | q.1 ∈ T ∧ q.2 ∈ V q.1})
    (hs : ∀ t ∈ T, ∀ v ∈ V t, ContDiffAt ℝ ∞ a (t, v 0) ∧ ContDiffAt ℝ ∞ n (t, v 0) ∧
      ContDiffAt ℝ ∞ m (t, v 0) ∧ ContDiffAt ℝ ∞ l (v 1) ∧ ContDiffAt ℝ ∞ c (t, v 2))
    (hb : ∀ t ∈ T, BijOn (triangular (fun x => a (t, x)) (fun x => n (t, x)) (fun x => m (t, x)) l
      fun x => c (t, x)) (V t) (W t))
    (hd : ∀ t ∈ T, ∀ v ∈ V t, 0 < deriv (fun x => a (t, x)) (v 0) * (n (t, v 0) * deriv l (v 1)) *
      deriv (fun x => c (t, x)) (v 2)) :
    IsAxialFamily T V W fun t => triangular (fun x => a (t, x)) (fun x => n (t, x))
      (fun x => m (t, x)) l fun x => c (t, x) := by
  have hsl {K : ℝ × ℝ → ℝ} {t x : ℝ} (hK : ContDiffAt ℝ ∞ K (t, x)) :
      HasDerivAt (fun x => K (t, x)) (deriv (fun x => K (t, x)) x) x :=
    ((hK.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  have hD {t : ℝ} (ht : t ∈ T) {v : Fin 3 → ℝ} (hv : v ∈ V t) := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hs t ht v hv
    exact (hasFDerivAt_triangular (hsl h1) (hsl h2) (hsl h3)
      (h4.differentiableAt (by simp)).hasDerivAt (hsl h5)).fderiv
  refine ⟨hV, fun q hq => ContDiffAt.contDiffWithinAt ?_, hb, fun t ht v hv => ?_,
    fun t ht v hv => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hs q.1 hq.1 q.2 hq.2
    have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun q : ℝ × (Fin 3 → ℝ) => (q.1, q.2 i)) q :=
      contDiffAt_fst.prodMk ((contDiff_apply ℝ ℝ i).contDiffAt.comp q contDiffAt_snd)
    have e0 := ContDiffAt.comp q h1 (hc 0)
    have e1 := ((ContDiffAt.comp q h2 (hc 0)).mul (ContDiffAt.comp q h4 (hc 1).snd)).add
      (ContDiffAt.comp q h3 (hc 0))
    have e2 := ContDiffAt.comp q h5 (hc 2)
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    exacts [e0, e1, e2]
  · rw [hD ht hv, det_triangularDeriv]
    exact hd t ht v hv
  · exact ⟨_, by rw [hD ht hv, triangularDeriv_single]⟩

end SkeinsOnBranes
