import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Transport
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Plane charts of a sphere with four marked points

Three points of the plane are carried to any three others by shears along the axes, composed with
a linear change. So a surface diffeomorphic to the sphere has, for any four marked points, a plane
chart.

## Main results

* `Canon.FourPuncturedSphere.exists_diffeomorph_image_eq`: three points go to `-1`, `0`, `1`;
* `Canon.FourPuncturedSphere.exists_isPlaneChart`: the chart.
-/

noncomputable section

open Set Metric Polynomial
open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

/-- A vertical shear by the values of a polynomial in the real part. -/
def shear (q : ℝ[X]) : ℂ ≃ₜ ℂ where
  toFun z := z + ((q.eval z.re : ℝ) : ℂ) * Complex.I
  invFun z := z - ((q.eval z.re : ℝ) : ℂ) * Complex.I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := continuous_id.add
    ((Complex.continuous_ofReal.comp (q.continuous.comp Complex.continuous_re)).mul continuous_const)
  continuous_invFun := continuous_id.sub
    ((Complex.continuous_ofReal.comp (q.continuous.comp Complex.continuous_re)).mul continuous_const)

/-- A shear is a diffeomorphism. -/
theorem shear_mem_diffeomorphismGroup (q : ℝ[X]) :
    shear q ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ := by
  have h : ContDiff ℝ ∞ fun z : ℂ => ((q.eval z.re : ℝ) : ℂ) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp
      ((q.contDiff_aeval ∞).comp Complex.reCLM.contDiff)).mul contDiff_const
  exact ⟨(contDiff_id.add h).contMDiff, (contDiff_id.sub h).contMDiff⟩

/-- Multiplication by a non-zero number, as a homeomorphism of the plane. -/
def turn (c : ℂ) (hc : c ≠ 0) : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ c hc

/-- Multiplication by a non-zero number is a diffeomorphism. -/
theorem turn_mem_diffeomorphismGroup {c : ℂ} (hc : c ≠ 0) :
    turn c hc ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ :=
  ⟨(contDiff_const.mul contDiff_id).contMDiff, (contDiff_const.mul contDiff_id).contMDiff⟩

/-- Three points with different real parts move vertically to any three heights. -/
theorem exists_shear {z : Fin 3 → ℂ} (hz : Function.Injective fun i => (z i).re) (y : Fin 3 → ℝ) :
    ∃ q : ℝ[X], ∀ i, shear q (z i) = ⟨(z i).re, y i⟩ := by
  refine ⟨Lagrange.interpolate Finset.univ (fun i => (z i).re) fun i => y i - (z i).im,
    fun i => ?_⟩
  have h : (Lagrange.interpolate Finset.univ (fun i => (z i).re)
      fun i => y i - (z i).im).eval (z i).re = y i - (z i).im :=
    Lagrange.eval_interpolate_at_node _ hz.injOn (Finset.mem_univ i)
  show z i + _ * Complex.I = _
  rw [h]
  apply Complex.ext <;> simp

/-- Three distinct points are carried to `-1`, `0`, `1` by a diffeomorphism of the plane. -/
theorem exists_diffeomorph_image_eq {z : Fin 3 → ℂ} (hz : Function.Injective z) :
    ∃ g ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ, ∀ i, g (z i) = ![-1, 0, 1] i := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, Function.Injective fun i => ((1 + a * Complex.I) * z i).re := by
    let bad : Finset ℝ := Finset.univ.image fun ij : Fin 3 × Fin 3 =>
      ((z ij.1).re - (z ij.2).re) / ((z ij.1).im - (z ij.2).im)
    obtain ⟨a, ha⟩ := bad.exists_notMem
    refine ⟨a, fun i j h => hz ?_⟩
    simp [Complex.mul_re] at h
    by_cases him : (z i).im - (z j).im = 0
    · exact Complex.ext (by linear_combination h + a * him) (sub_eq_zero.1 him)
    · exact absurd (Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, by
        rw [div_eq_iff him]; linear_combination h⟩) ha
  have hc : (1 + a * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI' : -Complex.I ≠ 0 := neg_ne_zero.2 hI
  obtain ⟨q₁, h₁⟩ := exists_shear ha fun i => ![1, 2, 3] i
  -- a quarter turn makes the heights the real parts
  let w : Fin 3 → ℂ := fun i => turn _ hI (shear q₁ (turn _ hc (z i)))
  have hw : ∀ i, (w i).re = -![1, 2, 3] i := fun i => by
    show (Complex.I * shear q₁ ((1 + a * Complex.I) * z i)).re = _
    rw [h₁ i]; simp
  have hwi : Function.Injective fun i => (w i).re := fun i j h => by
    simp only [hw] at h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  obtain ⟨q₂, h₂⟩ := exists_shear hwi fun i => ![-1, 0, 1] i
  let v : Fin 3 → ℂ := fun i => turn _ hI' (shear q₂ (w i))
  have hv : ∀ i, (v i).re = ![-1, 0, 1] i := fun i => by
    show (-Complex.I * shear q₂ (w i)).re = _
    rw [h₂ i]; simp
  have hvi : Function.Injective fun i => (v i).re := fun i j h => by
    simp only [hv] at h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  obtain ⟨q₃, h₃⟩ := exists_shear hvi fun _ => 0
  refine ⟨shear q₃ * turn _ hI' * shear q₂ * turn _ hI * shear q₁ * turn _ hc,
    mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (shear_mem_diffeomorphismGroup _)
      (turn_mem_diffeomorphismGroup _)) (shear_mem_diffeomorphismGroup _))
      (turn_mem_diffeomorphismGroup _)) (shear_mem_diffeomorphismGroup _))
      (turn_mem_diffeomorphismGroup _), fun i => ?_⟩
  show shear q₃ (v i) = _
  rw [h₃ i, hv]
  fin_cases i <;> apply Complex.ext <;> simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

/-- A surface diffeomorphic to the sphere has a plane chart for any four marked points. -/
theorem exists_isPlaneChart
    (Φ : M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {P : Finset M}
    (hP : P.card = 4) : ∃ ψ : ℂ → M, IsPlaneChart ψ P := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
  set C := chartAt (EuclideanSpace ℝ (Fin 2)) (-Φ p) with hC
  have hsrc : C.source = {Φ p}ᶜ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    show (stereographic' 2 (- -Φ p)).source = _
    rw [stereographic'_source, neg_neg]
  have htgt : C.target = univ := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact stereographic'_target _
  let L := Complex.orthonormalBasisOneI.repr
  let ψ₀ : ℂ → M := fun z => Φ.symm (C.symm (L z))
  have hrange : range ψ₀ = {p}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩ h
      have hm : C.symm (L z) ∈ C.source := C.map_target (htgt ▸ mem_univ _)
      rw [hsrc] at hm
      exact hm (by
        rw [mem_singleton_iff, ← show Φ.symm (C.symm (L z)) = p from h, Φ.apply_symm_apply])
    · intro hx
      have hm : Φ x ∈ C.source := by
        rw [hsrc]; exact fun h => hx (Φ.injective h)
      exact ⟨L.symm (C (Φ x)), by simp [ψ₀, C.left_inv hm]⟩
  obtain ⟨z, hz⟩ : ∃ z : Fin 3 → ℂ, Function.Injective z ∧
      ψ₀ '' range z = ((P.erase p : Finset M) : Set M) := by
    have hcard : (P.erase p).card = 3 := by rw [Finset.card_erase_of_mem hp, hP]
    let e := (P.erase p).equivFinOfCardEq hcard
    have hmem : ∀ i, (e.symm i : M) ∈ range ψ₀ := fun i => by
      rw [hrange]; exact (Finset.mem_erase.1 (e.symm i).2).1
    choose z hz using hmem
    refine ⟨z, fun i j h => e.symm.injective (Subtype.ext ?_), ?_⟩
    · rw [← hz i, ← hz j, h]
    · ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [hz]; exact (e.symm i).2
      · intro hx
        exact ⟨z (e ⟨x, hx⟩), ⟨_, rfl⟩, by rw [hz]; simp⟩
  obtain ⟨g, hg, hgz⟩ := exists_diffeomorph_image_eq hz.1
  let G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
    { toEquiv := g.symm.toEquiv, contMDiff_toFun := hg.2, contMDiff_invFun := hg.1 }
  let T : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    G.trans L.toContinuousLinearEquiv.toDiffeomorph
  have hCs : ContMDiff (𝓡 2) (𝓡 2) ∞ C.symm := by
    rw [← contMDiffOn_univ, ← htgt]; exact contMDiffOn_chart_symm
  refine ⟨fun w => Φ.symm (C.symm (T w)), ?_, ?_, fun w => ?_, p, ?_, ?_⟩
  · exact Φ.symm.contMDiff.comp (hCs.comp T.contMDiff)
  · refine Φ.symm.toHomeomorph.isOpenEmbedding.comp
      (Topology.IsOpenEmbedding.comp ?_ T.toHomeomorph.isOpenEmbedding)
    exact C.symm.isOpenEmbedding htgt
  · have h1 : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) C.symm (T w)) :=
      (mdifferentiable_chart _).symm.mfderiv_bijective
        (by rw [OpenPartialHomeomorph.symm_source, htgt]; trivial)
    have h2 : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) T w) :=
      (T.mfderivToContinuousLinearEquiv (by simp) w).bijective
    have h3 : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) Φ.symm (C.symm (T w))) :=
      (Φ.symm.mfderivToContinuousLinearEquiv (by simp) _).bijective
    have e : mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (fun w => Φ.symm (C.symm (T w))) w =
        (mfderiv (𝓡 2) (𝓡 2) Φ.symm (C.symm (T w))).comp
          ((mfderiv (𝓡 2) (𝓡 2) C.symm (T w)).comp (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) T w)) := by
      rw [← mfderiv_comp w (hCs.mdifferentiableAt (by simp)) (T.mdifferentiable (by simp) w)]
      exact mfderiv_comp w (g := Φ.symm) (Φ.symm.mdifferentiable (by simp) _)
        ((hCs.comp T.contMDiff).mdifferentiableAt (by simp))
    rw [e]
    exact h3.comp (h1.comp h2)
  · rw [← hrange]
    exact g.symm.surjective.range_comp ψ₀
  · have : g.symm '' (points : Set ℂ) = range z := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        simp [points] at hq
        rcases hq with rfl | rfl | rfl
        exacts [⟨0, g.injective (by simp [hgz])⟩, ⟨1, g.injective (by simp [hgz])⟩,
          ⟨2, g.injective (by simp [hgz])⟩]
      · rintro ⟨i, rfl⟩
        exact ⟨g (z i), by rw [hgz]; fin_cases i <;> simp [points], by simp⟩
    rw [show (fun w => Φ.symm (C.symm (T w))) = ψ₀ ∘ g.symm from rfl, image_comp, this, hz.2,
      ← Finset.coe_insert, Finset.insert_erase hp]

end Canon.FourPuncturedSphere

end
