/-
The framed link of a knot and the cores of a state of null claspers.
-/
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.ClasperStates
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.IsPass
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.LinkingDegree
import Canon.Knot.IntFramed

/-!
# The framed link of a knot and the cores of a state

A knot off the cores of framed solid tori in the 3-sphere forms with them framed links, in which
every core has the linking number with any of its parallels as framing.  The states of `m` null
claspers are numbered by one enumeration of their `6 * m` solid tori, and the knot misses the
cores of every state.

## Main definitions

* `SkeinStructure.NullType.stateEnum`: the numbering.

## Main results

* `SkeinStructure.NullType.exists_tubeFraming`: the framings given by the parallels.
* `SkeinStructure.NullType.exists_coreLink`: the framed links of a knot and cores.
* `SkeinStructure.NullType.isOffCores_stateTubes`: the knot and the states.
-/

open Set Function
open scoped Manifold ContDiff unitInterval Topology
open Metric (sphere)

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The numbering of the `6 * m` solid tori of a state, the same for all states. -/
def stateEnum (m : ℕ) : Fin (6 * m) ≃ Fin m × Fin 3 × Bool :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]; ring)).symm

variable {ι : Type*} {κ : ι → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Curves of framed solid tori, no two of them the same, are the components of a link. -/
theorem exists_link_curves (h : IsFramedTubes (Manifold.sphereOrientation 3) κ) {n : ℕ}
    (idx : Fin n → ι) (w : Fin n → ℂ) (hw : ∀ j, ‖w j‖ < 1)
    (hinj : ∀ i j, idx i = idx j → w i = w j → i = j) :
    ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      ∀ j t, L j t = κ (idx j) (t, w j) := by
  have hball : ∀ j t, (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 ((t, w j) : ℝ × ℂ) :=
    fun j t => prod_mem_nhds Filter.univ_mem
      (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (hw j)))
  refine ⟨
    { toFun := fun j t => κ (idx j) (t, w j)
      contMDiff' := fun j => ?_
      periodic' := fun j t => h.periodic (idx j) t (hw j).le
      mfderiv_ne_zero' := fun j t => ?_
      injective' := fun i j s t hst => ?_ }, fun j t => rfl⟩
  · exact (h.2.1 (idx j)).comp_contMDiff (contDiff_id.prodMk contDiff_const).contMDiff
      fun t => ⟨mem_univ _, mem_closedBall_zero_iff.2 (hw j).le⟩
  · have hgd : HasFDerivAt (fun s : ℝ => (s, w j))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℂ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (w j) t)
    refine mfderiv_comp_ne_zero_of_preservesAt (g := fun s : ℝ => (s, w j))
      (h.2.2.1 (idx j) (t, w j) ⟨mem_univ _, mem_ball_zero_iff.2 (hw j)⟩)
      (((h.2.1 (idx j)).contMDiffAt (hball j t)).mdifferentiableAt (by simp))
      hgd.differentiableAt.mdifferentiableAt ?_
    rw [mfderiv_eq_fderiv, hgd.fderiv]
    intro h0
    have h1 : ((1 : ℝ), (0 : ℂ)) = 0 := DFunLike.congr_fun h0 (1 : ℝ)
    exact one_ne_zero (congrArg Prod.fst h1)
  · obtain ⟨h1, h2, h3⟩ := (h.apply_eq_iff (hw i).le (hw j).le).1 hst
    exact ⟨hinj i j h1 h2, exists_int_of_exp_mul_I_eq h3⟩

/-- **The framings given by the parallels**: all parallels of a solid torus have the same linking
number with its core. -/
theorem exists_tubeFraming (h : IsFramedTubes (Manifold.sphereOrientation 3) κ) :
    ∃ f : ι → ℤ, ∀ x (P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (w : ℂ),
      0 < ‖w‖ → ‖w‖ < 1 →
      (∀ t, P 0 t = κ x (t, 0)) → (∀ t, P 1 t = κ x (t, w)) →
        P.sphereLinkingNumber 0 1 = f x := by
  choose P₀ hP₀ using fun x => exists_link_curves h ![x, x] ![0, 1 / 2]
    (fun j => by fin_cases j <;> norm_num) fun i j _ hij => by
      fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨fun x => (P₀ x).sphereLinkingNumber 0 1, fun x P w hw0 hw1 hP0 hP1 => ?_⟩
  have hP₀0 : ∀ t, P₀ x 0 t = κ x (t, 0) := hP₀ x 0
  have hP₀1 : ∀ t, P₀ x 1 t = κ x (t, 1 / 2) := hP₀ x 1
  let v : I → ℂ := fun u => (((1 - (u : ℝ)) * ‖w‖ + u / 2 : ℝ) : ℂ) *
    Complex.exp ((((1 - (u : ℝ)) * Complex.arg w : ℝ) : ℂ) * Complex.I)
  have hr : ∀ u : I, 0 < (1 - (u : ℝ)) * ‖w‖ + u / 2 ∧
      (1 - (u : ℝ)) * ‖w‖ + u / 2 < 1 := fun u => by
    obtain ⟨h0, h1⟩ := u.2
    constructor <;> nlinarith
  have hvn : ∀ u, ‖v u‖ = (1 - (u : ℝ)) * ‖w‖ + u / 2 := fun u => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr u).1.le]
  have hv1 : ∀ u, ‖v u‖ ≤ 1 := fun u => by rw [hvn]; exact (hr u).2.le
  have hvc : Continuous fun p : I × ℝ => ((p.2, v p.1) : ℝ × ℂ) := by fun_prop
  refine sphereLinkingNumber_eq_of_homotopy P (P₀ x) (fun t => (hP0 t).trans (hP₀0 t).symm)
    (G := fun p => κ x (p.2, v p.1))
    ((h.2.1 x).continuousOn.comp_continuous hvc fun p =>
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (hv1 p.1)⟩)
    (fun u t => h.periodic x t (hv1 u)) ?_ ?_ ?_
  · rintro ⟨u, t⟩ ⟨s, hs⟩
    rw [hP0] at hs
    have := ((h.apply_eq_iff (by simp) (hv1 u)).1 hs).2.1
    have hn := hvn u
    rw [← this, norm_zero] at hn
    linarith [(hr u).1]
  · intro t
    rw [hP1 t]
    simp [v, Complex.norm_mul_exp_arg_mul_I]
  · intro t
    rw [hP₀1 t]
    simp [v]

/-- **The framed links of a knot and cores.**  A knot off the cores is the component `0` of a
framed link with any framings whose other components are the cores, in the given numbering. -/
theorem exists_coreLink (h : IsFramedTubes (Manifold.sphereOrientation 3) κ) {n : ℕ}
    (e : Fin n ≃ ι) {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsOffCores κ K) (fr : Fin (n + 1) → ℤ) :
    ∃ L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1),
      L.framing = fr ∧ L.toLink 0 = K 0 ∧ ∀ i t, L.toLink i.succ t = κ (e i) (t, 0) := by
  obtain ⟨C, hC⟩ := exists_link_curves h e (fun _ => 0) (fun _ => by simp)
    fun i j hij _ => e.injective hij
  have hne : ∀ s i t, K 0 s ≠ C i t := fun s i t he =>
    hK s (mem_iUnion.2 ⟨e i, t, ((hC i t).symm.trans he.symm)⟩)
  let T : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) :=
    { isManifold := K.isManifold
      t2Space := K.t2Space
      toFun := Fin.cases (K 0) fun i => C i
      contMDiff' := fun c => by
        cases c using Fin.cases with
        | zero => exact K.contMDiff 0
        | succ i => exact C.contMDiff i
      periodic' := fun c => by
        cases c using Fin.cases with
        | zero => exact K.periodic 0
        | succ i => exact C.periodic i
      mfderiv_ne_zero' := fun c t => by
        cases c using Fin.cases with
        | zero => exact K.mfderiv_ne_zero 0 t
        | succ i => exact C.mfderiv_ne_zero i t
      injective' := fun c d s t he => by
        cases c using Fin.cases with
        | zero =>
          cases d using Fin.cases with
          | zero => exact ⟨rfl, (K.injective he).2⟩
          | succ j => exact absurd he (hne s j t)
        | succ i =>
          cases d using Fin.cases with
          | zero => exact absurd he.symm (hne t i s)
          | succ j => exact ⟨congrArg Fin.succ (C.injective he).1, (C.injective he).2⟩ }
  exact ⟨⟨T, fr⟩, rfl, rfl, hC⟩

/-- **The knot misses the cores of every state.** -/
theorem isOffCores_stateTubes {m : ℕ} {U : Fin m → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {node : Fin m → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {leaf : Fin m → Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hU : ∀ i, node i '' nodeDomain ⊆ U i ∧ ∀ k, leaf i k '' leafDomain ⊆ U i)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ i t, K 0 t ∉ U i) (S : Finset (Fin m)) :
    IsOffCores (stateTubes node leaf S) K := by
  intro t hmem
  obtain ⟨x, s, hs⟩ := mem_iUnion.1 hmem
  have h := stateTube_mem (hU x.1).1 (hU x.1).2 (decide (x.1 ∈ S)) x.2 s
    (show ‖(0 : ℂ)‖ ≤ 1 by simp)
  exact hK x.1 t (hs ▸ h)

end SkeinStructure.NullType

end
