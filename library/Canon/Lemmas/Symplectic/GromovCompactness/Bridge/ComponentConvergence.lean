/-
Convergence of reparametrised discs to disc and sphere components.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothConvergence.Calculus
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Components
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Convergence
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Corollaries

/-!
# Convergence to components

Curves on the half plane that converge off finitely many points are, read on the disc, maps that
converge in `C^∞` in charts off the images of the points and off `-1`; if they converge about
infinity too, also at `-1`.  Curves on the plane give the same on the sphere, in both coordinates.
The maps `f n` of the sphere that are read stand for reparametrisations of discs.

## Main results

* `Symplectic.GromovCompactness.TendstoSmoothlyOn.disc`, `TendstoSmoothlyOn.disc_closed`.
* `Symplectic.GromovCompactness.TendstoSmoothlyOn.sphere`, `TendstoSmoothlyOn.sphere_infty`.
-/

open Set Metric Filter FloerAnalysis Matrix
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInv_coe_of_ne)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set M} {e : M → W} {f : ℕ → OnePoint ℂ → M} {U : Set (ℝ × ℝ)}
  {v : ℕ → ℝ × ℝ → M} {w : ℝ × ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- The Cayley image of the point read at `z` is `z`. -/
theorem cayleyGL_smul_planePoint_mobiusMap {z : ℂ} (hz : z ≠ -1) :
    cayleyGL • planePoint (Complex.equivRealProdCLM (mobiusMap cayleyGL z)) =
      (z : OnePoint ℂ) := by
  rw [planePoint, ContinuousLinearEquiv.symm_apply_apply, coe_mobiusMap (by
    rw [denom_cayleyGL]; exact fun h => hz (eq_neg_of_add_eq_zero_left h)), cayleyGL_smul_smul]

/-- **A disc component.**  Where the curves converge, so do the maps of the disc, off `-1`. -/
theorem TendstoSmoothlyOn.disc (T : IsStripTarget (E := E) T₀ T₁ e)
    (hconv : TendstoSmoothlyOn e halfPlane U v w) (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w (U ∩ halfPlane))
    (hsm : ∀ z ∈ U ∩ halfPlane, ∃ N ∈ 𝓝 z, ∀ᶠ n in atTop,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v n) (N ∩ halfPlane))
    (hf : ∀ n, ∀ z ∈ halfPlane, v n z = f n (cayleyGL • planePoint z)) (q : M) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n (z : ℂ) => f n (z : OnePoint ℂ))
      (discOfHalfPlane w q) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z ≠ -1 ∧
        Complex.equivRealProdCLM (mobiusMap cayleyGL z) ∈ U} := by
  set h : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (mobiusMap cayleyGL z)
  have hd : DifferentiableOn ℂ (mobiusMap cayleyGL) {z | z ≠ -1} :=
    (differentiableOn_mobiusMap _).mono fun z hz => by
      rw [mem_ofPred_eq, denom_cayleyGL]; exact fun h => hz (eq_neg_of_add_eq_zero_left h)
  have hh : ContDiffOn ℝ ∞ h {z | z ≠ -1} :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.comp_contDiffOn
      (contDiffOn_real_of_differentiableOn isOpen_ne hd)
  have hside : ∀ z ∈ closedBall (0 : ℂ) 1, z ≠ -1 → h z ∈ halfPlane := fun z hz hz1 => by
    rw [mem_halfPlane_iff_re, ContinuousLinearEquiv.symm_apply_apply]
    exact (re_mobiusMap_cayleyGL hz1).1 hz
  have hconv' := hconv.manifold T (IsCurveSide.isSideSet (Or.inr rfl)) hU hw hsm
    (C₀ := closedBall (0 : ℂ) 1) (O := {z | z ≠ -1} ∩ h ⁻¹' U) (convex_closedBall _ _)
    isClosed_closedBall (by simp [interior_closedBall _ one_ne_zero])
    (hh.continuousOn.isOpen_inter_preimage isOpen_ne hU) isOpen_ne hh (fun z hz => hz.2.1)
    (fun z hz => ⟨hz.2.2, hside z hz.1 hz.2.1⟩)
  refine hconv'.congr_eventually (Eventually.of_forall fun n z hz => ?_) fun z hz => if_neg hz.2.1
  show f n (z : OnePoint ℂ) = v n (h z)
  rw [hf n _ (hside z hz.1 hz.2.1), cayleyGL_smul_planePoint_mobiusMap hz.2.1]

/-- **A disc component, also at `-1`**: if the curves converge about infinity too, the maps of
the disc converge off the images of the points. -/
theorem TendstoSmoothlyOn.disc_closed (T : IsStripTarget (E := E) T₀ T₁ e) {B : Finset (ℝ × ℝ)}
    (hconv : TendstoSmoothlyOn e halfPlane ((B : Set (ℝ × ℝ))ᶜ) v w)
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w halfPlane)
    (hsm : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v n) halfPlane)
    {v' : ℕ → ℝ × ℝ → M} {w' : ℝ × ℝ → M}
    (hconv' : TendstoSmoothlyOn e halfPlane (planeInv '' (B : Set (ℝ × ℝ)) \ {0})ᶜ v' w')
    (hw' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w' halfPlane)
    (hsm' : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v' n) halfPlane)
    (hf : ∀ n, ∀ z ∈ halfPlane, v n z = f n (cayleyGL • planePoint z))
    (hvv' : ∀ n x, x ≠ 0 → v' n x = v n (planeInv x))
    (hv0 : ∀ n, v' n 0 = f n ((-1 : ℂ) : OnePoint ℂ))
    (hww' : ∀ x, x ≠ 0 → w' x = w (planeInv x)) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n (z : ℂ) => f n (z : OnePoint ℂ))
      (discOfHalfPlane w (w' 0)) atTop
      {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
        ∀ b ∈ B, (z : OnePoint ℂ) ≠ cayleyGL • planePoint b} := by
  set S := {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧
    ∀ b ∈ B, (z : OnePoint ℂ) ≠ cayleyGL • planePoint b}
  set h : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (mobiusMap cayleyGL z)
  have hd : DifferentiableOn ℂ (mobiusMap cayleyGL) {z | z ≠ -1} :=
    (differentiableOn_mobiusMap _).mono fun z hz => by
      rw [mem_ofPred_eq, denom_cayleyGL]; exact fun h => hz (eq_neg_of_add_eq_zero_left h)
  have hh : ContDiffOn ℝ ∞ h {z | z ≠ -1} :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.comp_contDiffOn
      (contDiffOn_real_of_differentiableOn isOpen_ne hd)
  have hU : IsOpen ((B : Set (ℝ × ℝ))ᶜ) := B.finite_toSet.isClosed.isOpen_compl
  have hU' : IsOpen (planeInv '' (B : Set (ℝ × ℝ)) \ {0})ᶜ :=
    ((B.finite_toSet.image planeInv).sdiff).isClosed.isOpen_compl
  have hbad : ∀ z : ℂ, z ≠ -1 → ((∀ b ∈ B, (z : OnePoint ℂ) ≠ cayleyGL • planePoint b) ↔
      h z ∈ (B : Set (ℝ × ℝ))ᶜ) := fun z hz => by
    refine ⟨fun hb hmem => hb _ hmem (cayleyGL_smul_planePoint_mobiusMap hz).symm,
      fun hmem b hb he => hmem ?_⟩
    rw [← cayleyGL_smul_planePoint_mobiusMap hz] at he
    have he' : h z = b := Complex.equivRealProdCLM.symm.injective
      (OnePoint.coe_injective (MulAction.injective cayleyGL he))
    exact he' ▸ hb
  refine Manifold.TendstoSmoothlyOn.of_locally fun z hz => ?_
  rcases ne_or_eq z (-1) with hz1 | rfl
  · refine ⟨{z | z ≠ -1} ∩ h ⁻¹' (B : Set (ℝ × ℝ))ᶜ,
      hh.continuousOn.isOpen_inter_preimage isOpen_ne hU, ⟨hz1, (hbad z hz1).1 hz.2⟩, ?_⟩
    convert hconv.disc T hU (hw.mono inter_subset_right)
      (fun y _ => ⟨univ, univ_mem, Eventually.of_forall fun n => (hsm n).mono inter_subset_right⟩)
      hf (w' 0) using 1
    ext y
    exact ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, (hbad y hy.2.1).2 hy.2.2⟩, hy.2⟩⟩
  -- about `-1`
  set h' : ℂ → ℝ × ℝ := fun z => h (-z)
  have hh' : ContDiffOn ℝ ∞ h' {z | z ≠ 1} :=
    hh.comp contDiff_neg.contDiffOn fun y hy he => hy (neg_inj.1 he)
  set O : Set ℂ := {z | z ≠ 1} ∩ h' ⁻¹' (planeInv '' (B : Set (ℝ × ℝ)) \ {0})ᶜ
  have hside : ∀ y ∈ closedBall (0 : ℂ) 1, y ≠ 1 → h' y ∈ halfPlane := fun y hy hy1 => by
    rw [mem_halfPlane_iff_re, ContinuousLinearEquiv.symm_apply_apply]
    exact (re_mobiusMap_cayleyGL fun he => hy1 (neg_inj.1 he)).1 (by simpa using hy)
  have h0 : h' (-1) = 0 := by simp [h', h, mobiusMap_cayleyGL]
  refine ⟨O, hh'.continuousOn.isOpen_inter_preimage isOpen_ne hU',
    ⟨by norm_num, by rw [mem_preimage, h0]; exact fun hx => hx.2 rfl⟩, ?_⟩
  have hset : S ∩ O = closedBall (0 : ℂ) 1 ∩ O := by
    refine Subset.antisymm (inter_subset_inter_left _ fun y hy => hy.1) fun y hy => ⟨⟨hy.1, ?_⟩, hy.2⟩
    rcases eq_or_ne y (-1) with rfl | hy1
    · intro b hb he
      rw [← cayleyGL_smul_infty] at he
      exact OnePoint.coe_ne_infty _ (MulAction.injective cayleyGL he).symm
    · obtain ⟨hne, heq⟩ := planeInv_cayleyGL_neg hy1 hy.2.1
      exact (hbad y hy1).2 fun hmem => hy.2.2 ⟨⟨_, hmem, by
        show planeInv (h y) = _
        rw [show h y = planeInv (h' y) from heq.symm, planeInv_planeInv]⟩, hne⟩
  rw [hset]
  refine (hconv'.manifold T (IsCurveSide.isSideSet (Or.inr rfl)) hU' (hw'.mono inter_subset_right)
    (fun y _ => ⟨univ, univ_mem, Eventually.of_forall fun n => (hsm' n).mono inter_subset_right⟩)
    (convex_closedBall _ _) isClosed_closedBall (by simp [interior_closedBall _ one_ne_zero])
    (hh'.continuousOn.isOpen_inter_preimage isOpen_ne hU') isOpen_ne hh' (fun y hy => hy.2.1)
    (fun y hy => ⟨hy.2.2, hside y hy.1 hy.2.1⟩)).congr_eventually
    (Eventually.of_forall fun n y hy => ?_) fun y hy => ?_
  · show f n (y : OnePoint ℂ) = v' n (h' y)
    rcases eq_or_ne y (-1) with rfl | hy1
    · rw [h0, hv0]
    · obtain ⟨hne, heq⟩ := planeInv_cayleyGL_neg hy1 hy.2.1
      rw [hvv' n _ hne, show planeInv (h' y) = h y from heq, hf n _ ?_,
        cayleyGL_smul_planePoint_mobiusMap hy1]
      rw [mem_halfPlane_iff_re, ContinuousLinearEquiv.symm_apply_apply]
      exact (re_mobiusMap_cayleyGL hy1).1 hy.1
  · show discOfHalfPlane w (w' 0) y = w' (h' y)
    rcases eq_or_ne y (-1) with rfl | hy1
    · rw [h0]; exact if_pos rfl
    · obtain ⟨hne, heq⟩ := planeInv_cayleyGL_neg hy1 hy.2.1
      rw [hww' _ hne, show planeInv (h' y) = h y from heq]
      exact if_neg hy1

/-- **A sphere component**, in the coordinate `z`. -/
theorem TendstoSmoothlyOn.sphere (T : IsStripTarget (E := E) T₀ T₁ e)
    (hconv : TendstoSmoothlyOn e univ U v w) (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w U)
    (hsm : ∀ z ∈ U, ∃ N ∈ 𝓝 z, ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v n) N)
    (hf : ∀ n z, v n z = f n (planePoint z)) (q : M) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n (z : ℂ) => f n (z : OnePoint ℂ))
      (fun z : ℂ => sphereOfPlane w q (z : OnePoint ℂ)) atTop
      (Complex.equivRealProdCLM ⁻¹' U) := by
  have hconv' := hconv.manifold T (IsCurveSide.isSideSet (Or.inl rfl)) hU
    (by simpa using hw) (fun z hz => by simpa using hsm z hz.1)
    (C₀ := univ) (O := Complex.equivRealProdCLM ⁻¹' U) convex_univ isClosed_univ (by simp)
    (hU.preimage Complex.equivRealProdCLM.continuous) isOpen_univ
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.contDiffOn (subset_univ _)
    (fun z hz => ⟨hz.2, mem_univ _⟩)
  rw [univ_inter] at hconv'
  refine hconv'.congr_eventually (Eventually.of_forall fun n z _ => ?_) fun z _ => rfl
  show f n (z : OnePoint ℂ) = v n (Complex.equivRealProdCLM z)
  rw [hf, planePoint, ContinuousLinearEquiv.symm_apply_apply]

/-- **A sphere component**, in the coordinate `1 / z`, off `∞`. -/
theorem TendstoSmoothlyOn.sphere_infty (T : IsStripTarget (E := E) T₀ T₁ e)
    (hconv : TendstoSmoothlyOn e univ U v w) (hU : IsOpen U)
    (hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ w U)
    (hsm : ∀ z ∈ U, ∃ N ∈ 𝓝 z, ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (v n) N)
    (hf : ∀ n z, v n z = f n (planePoint z)) (q : M) :
    Manifold.TendstoSmoothlyOn 𝓘(ℝ, E) (fun n (z : ℂ) => f n (sphereInv (z : OnePoint ℂ)))
      (fun z : ℂ => sphereOfPlane w q (sphereInv (z : OnePoint ℂ))) atTop
      {z : ℂ | z ≠ 0 ∧ Complex.equivRealProdCLM z⁻¹ ∈ U} := by
  set h : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM z⁻¹
  have hh : ContDiffOn ℝ ∞ h {z | z ≠ 0} :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).contDiff.comp_contDiffOn
      (contDiffOn_inv ℝ)
  have hconv' := hconv.manifold T (IsCurveSide.isSideSet (Or.inl rfl)) hU
    (by simpa using hw) (fun z hz => by simpa using hsm z hz.1)
    (C₀ := univ) (O := {z | z ≠ 0} ∩ h ⁻¹' U) convex_univ isClosed_univ (by simp)
    (hh.continuousOn.isOpen_inter_preimage isOpen_ne hU) isOpen_ne
    hh (fun z hz => hz.2.1) (fun z hz => ⟨hz.2.2, mem_univ _⟩)
  rw [univ_inter] at hconv'
  refine hconv'.congr_eventually (Eventually.of_forall fun n z hz => ?_) fun z hz => ?_
  · show f n (sphereInv (z : OnePoint ℂ)) = v n (h z)
    rw [hf, planePoint, ContinuousLinearEquiv.symm_apply_apply, sphereInv_coe_of_ne hz.1]
  · show sphereOfPlane w q (sphereInv (z : OnePoint ℂ)) = w (h z)
    rw [sphereInv_coe_of_ne hz.1]
    rfl

end Symplectic.GromovCompactness
