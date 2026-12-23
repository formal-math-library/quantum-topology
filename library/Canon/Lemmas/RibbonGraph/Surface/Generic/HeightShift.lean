/-
Small shifts of the height by functions of the time and the point.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Shrink
import Canon.Lemmas.RibbonGraph.Surface.SpaceMapFamily
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Shifting the height

For functions `φ i` of the time and the point of `M × ℝ` with compact supports, the map
`RibbonGraphB.heightShift φ p t` adds `∑ i, p i * φ i (t, q)` to the height of the point `q`.
For small `p` it is a bijection of `M × ℝ` that keeps the orientation.

## Main definitions

* `RibbonGraphB.heightShift`: the shift.

## Main statements

* `RibbonGraphB.eventually_bijective_heightShift`: small shifts are orientation preserving
  bijections.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {n : ℕ}
  {φ : Fin n → ℝ × M × ℝ → ℝ}

/-- The shift of the height of the point `q` at the time `t` by `∑ i, p i * φ i (t, q)`. -/
def heightShift (φ : Fin n → ℝ × M × ℝ → ℝ) (p : Fin n → ℝ) (t : ℝ) (q : M × ℝ) : M × ℝ :=
  (q.1, q.2 + ∑ i, p i * φ i (t, q))

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- The shift by `0` is the identity. -/
theorem heightShift_zero (t : ℝ) (q : M × ℝ) : heightShift φ 0 t q = q := by
  simp [heightShift]

omit [ChartedSpace (ℝ × ℝ) M] in
/-- Where all the functions vanish the shift is the identity. -/
theorem heightShift_of_notMem {p : Fin n → ℝ} {t : ℝ} {q : M × ℝ}
    (h : (t, q) ∉ ⋃ i, tsupport (φ i)) : heightShift φ p t q = q := by
  simp only [mem_iUnion, not_exists] at h
  simp [heightShift, fun i => image_eq_zero_of_notMem_tsupport (h i)]

omit [ChartedSpace (ℝ × ℝ) M] in
/-- Near a point away from the supports the shift is the identity. -/
theorem eventually_heightShift_eq_self {t : ℝ} {q : M × ℝ}
    (h : (t, q) ∉ ⋃ i, tsupport (φ i)) :
    ∀ᶠ q' in 𝓝 q, ∀ p, heightShift φ p t q' = q' := by
  have hop : IsOpen (⋃ i, tsupport (φ i))ᶜ :=
    (isClosed_iUnion_of_finite fun i => isClosed_tsupport (φ i)).isOpen_compl
  filter_upwards [(Continuous.prodMk_right t).continuousAt.preimage_mem_nhds (hop.mem_nhds h)]
    with q' hq' p using heightShift_of_notMem hq'

variable (hφ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞ (φ i))

include hφ in
/-- The shift is smooth in the parameters, the time and the point together. -/
theorem contMDiff_heightShift :
    ContMDiff (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ((Fin n → ℝ) × ℝ) × M × ℝ => heightShift φ z.1.1 z.1.2 z.2) := by
  have hsum : ContMDiff (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      (fun z : ((Fin n → ℝ) × ℝ) × M × ℝ => ∑ i, z.1.1 i * φ i (z.1.2, z.2)) := by
    refine contMDiff_finsetSum fun i _ => ?_
    refine ContMDiff.mul ?_ ((hφ i).comp
      ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
    exact (ContDiff.contMDiff (f := fun z : (Fin n → ℝ) × ℝ => z.1 i) (by fun_prop)).comp
      contMDiff_fst
  exact (contMDiff_fst.comp contMDiff_snd).prodMk ((contMDiff_snd.comp contMDiff_snd).add hsum)

include hφ in
/-- The height along a vertical line of the shift has as derivative the Jacobian of the shift. -/
theorem det3_heightShift [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] (p : Fin n → ℝ) (t : ℝ) (q : M × ℝ) :
    det3 (spaceMapDeriv (heightShift φ p t) q (1, 0, 0))
      (spaceMapDeriv (heightShift φ p t) q (0, 1, 0))
      (spaceMapDeriv (heightShift φ p t) q (0, 0, 1)) =
      deriv (fun h => (heightShift φ p t (q.1, h)).2) q.2 := by
  have hsm : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (heightShift φ p t) :=
    (contMDiff_heightShift hφ).comp (contMDiff_const (c := (p, t))|>.prodMk contMDiff_id)
  have hline : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun h : ℝ => (q.1, h)) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 : ∀ v : ℝ × ℝ × ℝ, (spaceMapDeriv (heightShift φ p t) q v).1 = v.1 ∧
      (spaceMapDeriv (heightShift φ p t) q v).2.1 = v.2.1 := by
    intro v
    have e : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (heightShift φ p t y).1) q = ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ :=
      mfderiv_fst
    exact ⟨(congrArg (fun L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ => (L ((v.1, v.2.1), v.2.2)).1) e :),
      (congrArg (fun L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ => (L ((v.1, v.2.1), v.2.2)).2) e :)⟩
  have h3 : (spaceMapDeriv (heightShift φ p t) q (0, 0, 1)).2.2 =
      deriv (fun h => (heightShift φ p t (q.1, h)).2) q.2 := by
    have e := spaceDeriv_comp_space (Θ := heightShift φ p t) (g := fun h : ℝ => (q.1, h))
      (x := q.2) (hsm.mdifferentiableAt (by simp)) (hline.mdifferentiableAt (by simp)) 1
    have e1 : spaceDeriv (fun h : ℝ => (q.1, h)) q.2 1 = (0, 0, 1) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => (L 1).1)
          (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (c := q.1) (x := q.2)) :)
      · exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => (L 1).2)
          (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (c := q.1) (x := q.2)) :)
      · show fderiv ℝ (fun h : ℝ => h) q.2 1 = 1
        simp
    rw [e1, spaceMapCLM_apply] at e
    exact (congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) e).symm.trans fderiv_apply_one_eq_deriv
  simp only [det3, (h1 _).1, (h1 _).2, h3]
  ring

include hφ in
/-- Small shifts, by multiples in `[0, 1]` of small parameters, are bijections that keep the
orientation. -/
theorem eventually_bijective_heightShift [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
    (hsupp : ∀ i, IsCompact (tsupport (φ i))) :
    ∀ᶠ p in 𝓝 (0 : Fin n → ℝ), ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t,
      Bijective (heightShift φ (σ • p) t) ∧ ∀ q,
        0 < det3 (spaceMapDeriv (heightShift φ (σ • p) t) q (1, 0, 0))
          (spaceMapDeriv (heightShift φ (σ • p) t) q (0, 1, 0))
          (spaceMapDeriv (heightShift φ (σ • p) t) q (0, 0, 1)) := by
  set S : Set (ℝ × M × ℝ) := ⋃ i, tsupport (φ i) with hS
  have hSc : IsCompact S := isCompact_iUnion hsupp
  set G : (Fin n → ℝ) × ℝ → M × ℝ → M × ℝ := fun e q => heightShift φ e.1 e.2 q with hG
  have hGs : ContMDiffOn (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ((Fin n → ℝ) × ℝ) × M × ℝ => G z.1 z.2) univ :=
    (contMDiff_heightShift hφ).contMDiffOn
  have hpos : ∀ᶠ p in 𝓝 (0 : Fin n → ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ S,
      0 < det3 (spaceMapDeriv (G (x.1 • p, x.2.1)) x.2.2 (1, 0, 0))
        (spaceMapDeriv (G (x.1 • p, x.2.1)) x.2.2 (0, 1, 0))
        (spaceMapDeriv (G (x.1 • p, x.2.1)) x.2.2 (0, 0, 1)) := by
    refine (isCompact_Icc.prod hSc).eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun z : (Fin n → ℝ) × ℝ × ℝ × M × ℝ =>
        (((z.2.1 • z.1, z.2.2.1), z.2.2.2) : ((Fin n → ℝ) × ℝ) × M × ℝ) := by
      fun_prop
    refine (hc.tendsto ((0 : Fin n → ℝ), x)).eventually
      (eventually_det3_spaceMapDeriv_pos isOpen_univ hGs (mem_univ _) ?_)
    have e : G (x.1 • (0 : Fin n → ℝ), x.2.1) = id := funext fun q => by
      rw [hG, smul_zero]
      exact heightShift_zero _ q
    simp only [e, spaceMapDeriv_of_eventually_eq_id (Θ := id) (Eventually.of_forall fun _ => rfl)]
    norm_num [det3]
  filter_upwards [hpos] with p hp σ hσ t
  have hdet : ∀ q, 0 < det3 (spaceMapDeriv (heightShift φ (σ • p) t) q (1, 0, 0))
      (spaceMapDeriv (heightShift φ (σ • p) t) q (0, 1, 0))
      (spaceMapDeriv (heightShift φ (σ • p) t) q (0, 0, 1)) := by
    intro q
    by_cases hq : (t, q) ∈ S
    · exact hp (σ, t, q) ⟨hσ, hq⟩
    · rw [spaceMapDeriv_of_eventually_eq_id ((eventually_heightShift_eq_self hq).mono
        fun q' h => h _), spaceMapDeriv_of_eventually_eq_id ((eventually_heightShift_eq_self
        hq).mono fun q' h => h _), spaceMapDeriv_of_eventually_eq_id
        ((eventually_heightShift_eq_self hq).mono fun q' h => h _)]
      norm_num [det3]
  refine ⟨?_, hdet⟩
  obtain ⟨r, hr⟩ := (hSc.image (f := fun z : ℝ × M × ℝ => |z.2.2|) (by fun_prop)).bddAbove
  have hline : ∀ m : M, Bijective fun h => (heightShift φ (σ • p) t (m, h)).2 := fun m => by
    refine bijective_of_deriv_pos (fun h => (det3_heightShift hφ _ t (m, h)) ▸ hdet (m, h))
      (r := r + 1) fun h hh => ?_
    rw [heightShift_of_notMem fun hmem => ?_]
    have := hr (mem_image_of_mem _ hmem)
    linarith
  constructor
  · rintro ⟨m, h⟩ ⟨m', h'⟩ e
    obtain rfl : m = m' := congrArg Prod.fst e
    exact Prod.ext rfl ((hline m).1 (congrArg Prod.snd e))
  · rintro ⟨m, h⟩
    obtain ⟨h', hh'⟩ := (hline m).2 h
    exact ⟨(m, h'), Prod.ext rfl hh'⟩

end RibbonGraphB

end
