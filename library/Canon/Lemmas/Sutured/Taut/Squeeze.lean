/-
An isotopy that moves the annuli of a sutured manifold into their interiors.
-/
import Canon.Lemmas.Sutured.CollarLift
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.ExtendBoundaryIsotopy
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Moving surfaces off `R(γ)`

A surface properly embedded in a sutured manifold with boundary in the annuli and tori may touch
`R(γ)` along the edges of the annuli.  An isotopy of the manifold, along the collars of the annuli
and a collar of the boundary, moves it off `R(γ)` and keeps the annuli and the tori all the time.

## Main results

* `Sutured.SuturedManifold.exists_collar_boundary`: the boundary has a closed collar.
* `Sutured.SuturedManifold.exists_isotopy_squeezing`: the isotopy.
-/

open scoped Manifold ContDiff
open Filter Function Set Topology unitInterval

noncomputable section

namespace Sutured

/-- The motion of the line that carries the edges `±1` to `±(1 - a / 3)` and rests outside
`[-3, 3]`. -/
def tighten (a s : ℝ) : ℝ := s - a / 2 * (max (-1) (min 1 s) - max (-1) (min 1 (s / 3)))

theorem continuous_tighten : Continuous (uncurry tighten) := by
  unfold tighten uncurry
  fun_prop

theorem tighten_zero (s : ℝ) : tighten 0 s = s := by simp [tighten]

theorem tighten_of_le {a s : ℝ} (h : 3 ≤ |s|) : tighten a s = s := by
  rcases le_abs.1 h with h | h
  · rw [tighten, min_eq_left (by linarith), min_eq_left (by linarith), sub_self, mul_zero, sub_zero]
  · rw [tighten, max_eq_left ((min_le_right _ _).trans (by linarith)),
      max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self, mul_zero, sub_zero]

/-- On the annulus the motion is a contraction. -/
theorem tighten_of_mem {a s : ℝ} (h : s ∈ Icc (-1 : ℝ) 1) : tighten a s = (1 - a / 3) * s := by
  rw [tighten, min_eq_right h.2, max_eq_right h.1, min_eq_right (by linarith [h.2]),
    max_eq_right (by linarith [h.1])]
  ring

theorem strictMono_tighten {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : StrictMono (tighten a) := by
  intro s t hst
  have h1 : max (-1) (min 1 (s / 3)) ≤ max (-1) (min 1 (t / 3)) := by gcongr
  have h2 : max (-1) (min 1 t) ≤ max (-1) (min 1 s) + (t - s) := by
    rcases le_total 1 s with h | h
    · rw [min_eq_left h, min_eq_left (h.trans hst.le)]
      linarith
    · rw [min_eq_right h]
      refine max_le ?_ ((min_le_right _ _).trans ?_)
      · linarith [le_max_left (-1) s]
      · linarith [le_max_right (-1) s]
  unfold tighten
  nlinarith

theorem bijective_tighten {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) : Bijective (tighten a) := by
  refine ⟨(strictMono_tighten ha ha').injective,
    (continuous_tighten.comp (Continuous.prodMk_right a)).surjective ?_ ?_⟩
  · exact tendsto_id.congr' ((eventually_ge_atTop 3).mono fun s hs =>
      (tighten_of_le (hs.trans (le_abs_self s))).symm)
  · exact tendsto_id.congr' ((eventually_le_atBot (-3)).mono fun s hs =>
      (tighten_of_le ((le_neg_of_le_neg hs).trans (neg_le_abs s))).symm)

namespace SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The boundary of a compact manifold has a closed collar. -/
theorem exists_collar_boundary :
    ∃ k : C((𝓡∂ 3).boundary M × I, M), IsClosedEmbedding k ∧ (∀ y, k (y, 0) = y) ∧
      (∀ y t, k (y, t) ∈ (𝓡∂ 3).boundary M → t = 0) ∧ IsOpen (k '' {p | (p.2 : ℝ) < 1}) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have h := TopManifold.exists_boundaryCollar
    (TopManifold.isTopologicalManifold_of_forall_exists_chart (n := 3) (X := M) fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩)
  rwa [TopManifold.boundary_eq_modelBoundary] at h

/-- **The annuli and tori move off `R(γ)`.**  An isotopy of the manifold from the identity, that
keeps the union of the annuli and tori, moves it off `R(γ)`. -/
theorem exists_isotopy_squeezing :
    ∃ F : I → M ≃ₜ M, (Continuous fun p : I × M => F p.1 p.2) ∧ (∀ x, F 0 x = x) ∧
      (∀ t, MapsTo (F t) (γ.annuli ∪ γ.tori) (γ.annuli ∪ γ.tori)) ∧
      ∀ x ∈ γ.annuli ∪ γ.tori, F 1 x ∉ γ.surfaceR := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hY : CompactSpace ((𝓡∂ 3).boundary M) :=
    isCompact_iff_compactSpace.1
      ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_collar_boundary (M := M)
  -- the isotopy of the boundary
  have hbij : ∀ t : I, Bijective (tighten t) := fun t => bijective_tighten t.2.1 t.2.2
  have hc : Continuous fun p : I × (𝓡∂ 3).boundary M => γ.collarLift (tighten p.1) p.2 :=
    γ.continuous_collarLift (G := fun t : I => tighten t)
      (continuous_tighten.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (K := 3) fun _ _ h => tighten_of_le h
  let f (t : I) : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M := Continuous.homeoOfEquivCompactToT2
    (f := ⟨γ.collarLift (tighten t), γ.collarLift (Equiv.ofBijective _ (hbij t)).symm,
      fun y => (γ.collarLift_collarLift _ _ y).trans (γ.collarLift_eq_self fun _ _ s _ =>
        (Equiv.ofBijective _ (hbij t)).symm_apply_apply s),
      fun y => (γ.collarLift_collarLift _ _ y).trans (γ.collarLift_eq_self fun _ _ s _ =>
        (Equiv.ofBijective _ (hbij t)).apply_symm_apply s)⟩)
    (hc.comp (Continuous.prodMk_right t))
  obtain ⟨F, hF, hF0, hFf, -⟩ := TopManifold.exists_isotopy_extending hk hk0 hop isClosed_empty
    (f := f) hc (fun y => γ.collarLift_eq_self fun _ _ s _ => tighten_zero s) fun _ _ h => h.elim
  have hcol : ∀ (t : I) i z s, s ∈ Icc (-1 : ℝ) 1 →
      F t (γ.collar i (z, s)) = γ.collar i (z, (1 - t / 3) * s) := fun t i z s hs => by
    rw [← tighten_of_mem hs]
    exact (hFf t (γ.collarToBoundary i (z, s))).trans
      (congrArg Subtype.val (γ.collarLift_apply _ i z s))
  have htor : ∀ t, ∀ x ∈ γ.tori, F t x = x := fun t x hx =>
    (hFf t ⟨x, γ.boundary_eq.superset (.inl (.inr hx))⟩).trans (congrArg Subtype.val
      (γ.collarLift_of_notMem _ fun i ⟨p, hp⟩ =>
        disjoint_left.1 (γ.disjoint_tori_collar i) hx ⟨p, congrArg Subtype.val hp⟩))
  refine ⟨F, hF, hF0, fun t x hx => ?_, fun x hx hR => ?_⟩
  · obtain hx | hx := hx
    · obtain ⟨i, ⟨z, s⟩, hs, rfl⟩ := mem_iUnion.1 hx
      rw [hcol t i z s hs]
      refine .inl (mem_iUnion.2 ⟨i, _, ?_, rfl⟩)
      have h1 : |(1 - (t : ℝ) / 3) * s| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith [t.2.2])]
        exact mul_le_one₀ (by linarith [t.2.1]) (abs_nonneg _) (abs_le.2 hs)
      exact abs_le.1 h1
    · rw [htor t x hx]
      exact .inr hx
  · obtain hx | hx := hx
    · obtain ⟨i, ⟨z, s⟩, hs, rfl⟩ := mem_iUnion.1 hx
      rw [hcol 1 i z s hs] at hR
      have h1 : |(1 - ((1 : I) : ℝ) / 3) * s| < 1 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        norm_num
        linarith [abs_le.2 hs]
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      exact hR.elim (fun h => h3.not_ge ((γ.mem_rPlus_iff i _).1 h))
        fun h => h2.not_ge ((γ.mem_rMinus_iff i _).1 h)
    · rw [htor 1 x hx] at hR
      exact disjoint_left.1 γ.disjoint_tori hx hR

end SuturedManifold

end Sutured
