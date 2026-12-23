/-
A parallel circle of a tube to which a surface is transverse.
-/
import Canon.Geometry.Manifold.Transversality
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.TwoCores.Generic
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Parallel circles to which a surface is transverse

By Sard's theorem the normal coordinates of a tube have arbitrarily small regular values along a
given smooth surface: the surface is transverse to the parallel circle with these coordinates.

## Main results

* `Skein.exists_normal_forall_surjective`: small regular values of the normal coordinates.
-/

open Set Function Metric
open scoped Manifold ContDiff Topology

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M}

/-- **A circle to which a surface is transverse.**  For a tube `π` and a smooth map `g` of the plane
to `M` there are arbitrarily small normal coordinates `w` such that the normal coordinates along `g`
have a surjective differential wherever they are equal to `w`. -/
theorem exists_normal_forall_surjective
    (hfib : ∀ x y, π x = π y ↔
      x - y ∈ AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z) {g : ℝ × ℝ → M}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : ℝ × ℝ, ‖w‖ < δ ∧ ∀ q, g q ∈ range π → tubeNormal π (g q) = w →
      Surjective (fderiv ℝ (fun q => tubeNormal π (g q)) q) := by
  obtain ⟨hU, hf⟩ := contDiffOn_tubeNormal_comp hfib hloc hg
  set f : ℝ × ℝ → ℝ × ℝ := fun q => tubeNormal π (g q) with hfdef
  have h0 := MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero MeasureTheory.Measure.addHaar
    (f := f) (s := {q | g q ∈ range π ∧ (fderiv ℝ f q).det = 0}) (f' := fderiv ℝ f)
    (fun q hq => (((hf q hq.1).contDiffAt (hU.mem_nhds hq.1)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) fun q hq => hq.2
  obtain ⟨w, hw, hwf⟩ : ∃ w ∈ ball (0 : ℝ × ℝ) δ,
      w ∉ f '' {q | g q ∈ range π ∧ (fderiv ℝ f q).det = 0} := by
    by_contra h
    push Not at h
    exact (measure_ball_pos MeasureTheory.Measure.addHaar (0 : ℝ × ℝ) hδ).ne'
      (MeasureTheory.measure_mono_null h h0)
  refine ⟨w, by simpa using hw, fun q hq hqw => ?_⟩
  have hdet : (fderiv ℝ f q).det ≠ 0 := fun h => hwf ⟨q, ⟨hq, h⟩, hqw⟩
  exact ((fderiv ℝ f q).toContinuousLinearEquivOfDetNeZero hdet).surjective

/-- A tangent vector at a point of a tube along which the normal coordinates do not change is a
multiple of the direction of the parallel circle. -/
theorem IsLatticeCover.exists_eq_smul_of_mfderiv_tubeNormal_eq_zero [IsManifold I ∞ M]
    (hE : Module.finrank ℝ E = 3)
    (hπ : IsLatticeCover I π
      (AddSubgroup.zmultiples (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (z : EuclideanSpace ℝ (Fin 3)) {v : E}
    (hv : mfderiv I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) (π z) v = 0) :
    ∃ r : ℝ, v = r • (show E from mfderiv (𝓡 3) I π z (EuclideanSpace.single 0 1)) := by
  have hfib := hπ.2.2.2
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := hπ.isLocalDiffeomorphAt hE
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := by
    rw [hE, finrank_euclideanSpace_fin]
  obtain ⟨p, hp⟩ : ∃ p : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) I π z p : E) = v :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
      (V := EuclideanSpace ℝ (Fin 3)) (V₂ := E) hdim
      (f := (mfderiv (𝓡 3) I π z).toLinearMap)).1 (hπ.2.1 z) v
  let N : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2)
  have hN : tubeNormal π ∘ π = N := funext fun y => tubeNormal_apply hfib y
  have h1 := mfderiv_comp z ((contMDiffAt_tubeNormal hfib hloc z).mdifferentiableAt (by simp))
    (hπ.1.mdifferentiableAt (by simp))
  rw [hN, mfderiv_eq_fderiv, N.fderiv] at h1
  have h2 : N p = 0 :=
    (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ => L p) h1).trans
      ((congrArg (mfderiv I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) (π z)) hp).trans hv)
  have h3 : p = p 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
    ext j
    fin_cases j
    · simp
    · simpa [N] using congrArg Prod.fst h2
    · simpa [N] using congrArg Prod.snd h2
  refine ⟨p 0, ?_⟩
  rw [← hp]
  exact (congrArg (mfderiv (𝓡 3) I π z) h3).trans (map_smul (mfderiv (𝓡 3) I π z) _ _)

/-- **A push to general position.**  Let `b` be a band of an oriented Hausdorff three-manifold, `S` a
closed set disjoint from its core and `g` a smooth surface.  There is a diffeotopy of `M` that fixes
the points of `S` and carries `g` to a surface transverse to the core. -/
theorem exists_diffeotopy_isTransverseOn [T2Space M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {b : ℝ × ℝ → M}
    (hb : IsBandFamily I fun _ : Fin 1 => b) {S : Set M} (hS : IsClosed S)
    (hSb : ∀ s, b (s, 0) ∉ S) {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g) :
    ∃ Φ : ℝ → M → M, IsInteriorDiffeotopy I Φ ∧ (∀ u, ∀ x ∈ S, Φ u x = x) ∧
      Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun q => Φ 1 (g q)) (fun y : ℝ => b (y, 0))
        univ := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨π, hπ, -, hπb, hπS⟩ := CoreTube.exists_isLatticeCover_tube o hE (hb.1 0)
    (hb.2.1 0) (fun s => hb.2.2.1 0 s 0 h0)
    (fun s s' h => (hb.2.2.2.1 0 0 s 0 s' 0 h0 h0 h).2.2) (fun s => hb.2.2.2.2 0 s 0 h0)
    hS.isOpen_compl hSb
  have hfib := hπ.2.2.2
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡 3) I ∞ π z := hπ.isLocalDiffeomorphAt hE
  obtain ⟨ε, hε, Φ, hΦ⟩ := hπ.exists_tubePush hE one_pos
  obtain ⟨w, hw, hreg⟩ := exists_normal_forall_surjective hfib hloc hg hε
  obtain ⟨hd, hid, hcore, -⟩ := hΦ w hw
  refine ⟨Φ w, hd, fun u x hx => hid u x fun h => hπS (image_subset_range _ _ h) hx,
    fun q _ y hqy => ?_⟩
  -- the core is the image of the first axis
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearMap.toSpanSingleton ℝ e₀
  have hι : (fun y : ℝ => b (y, 0)) = π ∘ ι := by
    funext y
    refine (hπb y).symm.trans (congrArg π ?_)
    ext j
    fin_cases j <;> simp [ι, e₀]
  have hπd : ∀ z, MDifferentiableAt (𝓡 3) I π z := fun z => hπ.1.mdifferentiableAt (by simp)
  have hΦd : ∀ x, MDifferentiableAt I I (Φ w 1) x := fun x =>
    (hd.contMDiff_apply 1).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g q := hg.mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) ι y := ι.differentiableAt.mdifferentiableAt
  have hTd : ∀ z, MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) (π z) := fun z =>
    (contMDiffAt_tubeNormal hfib hloc z).mdifferentiableAt (by simp)
  have hqy' : Φ w 1 (g q) = π (ι y) := hqy.trans (congrFun hι y)
  obtain ⟨⟨z, hz⟩, hqw⟩ := (hcore (g q)).1 ⟨ι y, ⟨by simp [ι, e₀], by simp [ι, e₀]⟩, hqy'.symm⟩
  refine ⟨(hΦd _).comp q hgd, by rw [hι]; exact (hπd _).comp y hιd, eq_top_iff.2 fun v _ => ?_⟩
  -- the image of the parallel circle is tangent to the core
  have hcirc : mfderiv I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) (π (ι y))
      (mfderiv I I (Φ w 1) (g q) (mfderiv (𝓡 3) I π z e₀)) = 0 := by
    have h1 : (Φ w 1 ∘ π) z = π (ι y) := by rw [comp_apply, hz, hqy']
    have h2 : MDifferentiableAt (𝓡 3) I (Φ w 1 ∘ π) z := (hΦd _).comp z (hπd z)
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) ((Φ w 1 ∘ π) z) := h1 ▸ hTd (ι y)
    have h4 := mfderiv_comp z h3 h2
    rw [mfderiv_comp z (hΦd _) (hπd z), h1, hz, mfderiv_eq_fderiv] at h4
    have h5 := HasFDerivAt.hasLineDerivAt
      (mdifferentiableAt_iff_differentiableAt.1 (h3.comp z h2)).hasFDerivAt e₀
    have h6 : (fun t : ℝ => (tubeNormal π ∘ Φ w 1 ∘ π) (z + t • e₀)) = fun _ => 0 := by
      funext t
      have h7 : Φ w 1 (π (z + t • e₀)) ∈
          π '' {p : EuclideanSpace ℝ (Fin 3) | p 1 = 0 ∧ p 2 = 0} := by
        refine (hcore _).2 ⟨mem_range_self _, ?_⟩
        rw [← hqw, ← hz, tubeNormal_apply hfib, tubeNormal_apply hfib]
        simp [e₀]
      obtain ⟨p, ⟨hp1, hp2⟩, hp⟩ := h7
      rw [comp_apply, comp_apply, ← hp, tubeNormal_apply hfib, hp1, hp2]
      rfl
    rw [HasLineDerivAt, h6] at h5
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ => L e₀) h4).symm.trans
      (h5.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ)))
  obtain ⟨r', hr'⟩ := hπ.exists_eq_smul_of_mfderiv_tubeNormal_eq_zero hE (ι y) hcirc
  -- a tangent vector is the sum of one of the surface and one of the parallel circle
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  let B : E →L[ℝ] E := mfderiv I I (Φ w 1) (g q)
  obtain ⟨v', hv'⟩ : ∃ v', B v' = v :=
    (LinearMap.injective_iff_surjective (f := (B : E →ₗ[ℝ] E))).1
      (hd.injective_mfderiv 1 hu1 (g q)) v
  obtain ⟨c, hc⟩ := hreg q ⟨z, hz⟩ hqw (mfderiv I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) (g q) v')
  have h8 := mfderiv_comp q (hz ▸ hTd z : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) (g q)) hgd
  rw [mfderiv_eq_fderiv] at h8
  obtain ⟨r, hr⟩ := hπ.exists_eq_smul_of_mfderiv_tubeNormal_eq_zero hE z
    (v := v' - (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I g q c)) (by
      rw [hz]
      refine (map_sub (mfderiv I 𝓘(ℝ, ℝ × ℝ) (tubeNormal π) (g q)) _ _).trans (sub_eq_zero.2 ?_)
      exact hc.symm.trans (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L c) h8))
  refine Submodule.mem_sup.2 ⟨_, ⟨c, rfl⟩, _, ⟨r * r', rfl⟩, ?_⟩
  have h9 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => Φ w 1 (g q)) q c : E) =
      B (mfderiv 𝓘(ℝ, ℝ × ℝ) I g q c) :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] E => L c) (mfderiv_comp q (hΦd _) hgd)
  have h10 : (mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => b (y, 0)) y (r * r') : E) =
      (r * r') • (show E from mfderiv (𝓡 3) I π (ι y) e₀) := by
    rw [hι]
    have h11 := congrArg (fun L : ℝ →L[ℝ] E => L (r * r')) (mfderiv_comp y (hπd (ι y)) hιd)
    refine h11.trans ?_
    rw [mfderiv_eq_fderiv, ι.fderiv]
    exact map_smul (mfderiv (𝓡 3) I π (ι y)) (r * r') e₀
  refine (congrArg₂ (fun x y : E => x + y) h9 h10).trans ?_
  rw [← hv', mul_smul, ← hr']
  have h12 : v' = (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I g q c) +
      r • (show E from mfderiv (𝓡 3) I π z e₀) := by
    rw [← hr]
    abel
  conv_rhs => rw [h12]
  exact ((map_add B _ _).trans (congrArg₂ _ rfl (map_smul B _ _))).symm

end Skein
