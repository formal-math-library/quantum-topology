/-
Open conditions on second-order jets are stable.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Open conditions on second-order jets

* `Riemannian.exists_forall_triple_prod_mem`: open conditions on a triple and a parameter are
  stable along compact sets.
* `Riemannian.exists_forall_jet_two_mem`: on a compact set, a neighbourhood of the value and the
  first two derivatives of a smooth map contains those of every map close to it in `C²`.

The target is an arbitrary normed space, so that the norms of the derivatives are never unfolded
for a particular space of tensors.
-/

open scoped ContDiff Topology
open Filter Set Metric

set_option maxSynthPendingDepth 5

namespace Riemannian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An open condition on a triple and a parameter that holds for a continuous family over a compact
set holds for all triples uniformly close to that family. -/
theorem exists_forall_triple_prod_mem {A B C Z : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C] [TopologicalSpace Z] {S : Set Z}
    (hS : IsCompact S) {f : Z → A × B × C} (hf : ContinuousOn f S) {W : Set ((A × B × C) × Z)}
    (hW : IsOpen W) (h : ∀ z ∈ S, (f z, z) ∈ W) :
    ∃ η > 0, ∀ z ∈ S, ∀ J : A × B × C, ‖J.1 - (f z).1‖ < η → ‖J.2.1 - (f z).2.1‖ < η →
      ‖J.2.2 - (f z).2.2‖ < η → (J, z) ∈ W := by
  let K : Set ((A × B × C) × Z) := (fun z => (f z, z)) '' S
  have hK : IsCompact K := hS.image_of_continuousOn (hf.prodMk continuousOn_id)
  have hev : ∀ᶠ δ in 𝓝 (0 : A × B × C), ∀ p ∈ K, (p.1 + δ, p.2) ∈ W := by
    refine hK.eventually_forall_of_forall_eventually fun p hp => ?_
    obtain ⟨z, hz, rfl⟩ := hp
    refine (((continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd).tendsto
      (0, (f z, z))).eventually (hW.mem_nhds ?_)
    simpa using h z hz
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨η, hη, fun z hz J h0 h1 h2 => ?_⟩
  have hmem := hsub (show J - f z ∈ ball 0 η from mem_ball_zero_iff.2
    (max_lt h0 (max_lt h1 h2))) (f z, z) ⟨z, hz, rfl⟩
  simpa using hmem

/-- If a set is a neighbourhood of the value and the first two derivatives of `g` at every point
of a compact set, it contains those of every map whose difference from `g` has small derivatives
up to the second. -/
theorem exists_forall_jet_two_mem {g : E → F} {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) {S : Set E} (hS : IsCompact S) (hSU : S ⊆ U)
    {W : Set (F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))}
    (h : ∀ x ∈ S, W ∈ 𝓝 (g x, fderiv ℝ g x, fderiv ℝ (fderiv ℝ g) x)) :
    ∃ η > 0, ∀ (G : E → F) (x : E) (V : Set E), x ∈ S → IsOpen V → x ∈ V → ContDiffOn ℝ ∞ G V →
      (∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun z => G z - g z) x‖ ≤ η) →
      (G x, fderiv ℝ G x, fderiv ℝ (fderiv ℝ G) x) ∈ W := by
  have hO : IsOpen (Prod.fst ⁻¹' interior W :
      Set ((F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F)) × E)) :=
    isOpen_interior.preimage continuous_fst
  obtain ⟨r, hr, hW⟩ := exists_forall_triple_prod_mem hS
    (f := fun x => (g x, fderiv ℝ g x, fderiv ℝ (fderiv ℝ g) x))
    ((hg.continuousOn.prodMk ((hg.continuousOn_fderiv_of_isOpen hU (by simp)).prodMk
      ((hg.fderiv_of_isOpen hU (m := ∞) (by simp)).continuousOn_fderiv_of_isOpen hU
        (by simp)))).mono hSU) hO
    fun x hx => mem_interior_iff_mem_nhds.2 (h x hx)
  refine ⟨r / 2, half_pos hr, fun G x V hx hV hxV hG hd => ?_⟩
  have hmem : V ∩ U ∈ 𝓝 x := (hV.inter hU).mem_nhds ⟨hxV, hSU hx⟩
  have h1 : ∀ z ∈ V ∩ U, fderiv ℝ (fun z => G z - g z) z = fderiv ℝ G z - fderiv ℝ g z :=
    fun z hz => fderiv_fun_sub ((hG.contDiffAt (hV.mem_nhds hz.1)).differentiableAt (by simp))
      ((hg.contDiffAt (hU.mem_nhds hz.2)).differentiableAt (by simp))
  have d0 := hd 0 zero_le
  have d1 := hd 1 one_le_two
  have d2 := hd 2 le_rfl
  rw [norm_iteratedFDeriv_zero] at d0
  rw [norm_iteratedFDeriv_one, h1 x ⟨hxV, hSU hx⟩] at d1
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
    EventuallyEq.fderiv_eq (eventually_of_mem hmem h1),
    fderiv_fun_sub (((hG.contDiffAt (hV.mem_nhds hxV)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp))
      (((hg.contDiffAt (hU.mem_nhds (hSU hx))).fderiv_right (m := ∞)
        (by simp)).differentiableAt (by simp))] at d2
  exact interior_subset (hW x hx _ (d0.trans_lt (half_lt_self hr)) (d1.trans_lt (half_lt_self hr))
    (d2.trans_lt (half_lt_self hr)))

end Riemannian
