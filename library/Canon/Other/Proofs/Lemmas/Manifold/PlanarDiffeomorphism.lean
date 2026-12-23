import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Complex.Basic

/-!
# Diffeomorphisms of space that keep a plane and fix a neighbourhood of infinity

A diffeomorphism of space that is the identity far away preserves orientations, and if it keeps
the plane `y = 0` it keeps the sense of turning in that plane: it takes a vector to the left of
another to one to the left of the image.

## Main results

* `Canon.isOrientationPreserving_of_eventually_eq_id`
* `Canon.verticalCross_differential_pos`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The oriented area spanned by two vectors in the plane `y = 0`, read in `x + iz`. -/
def verticalCross (v w : V) : ℝ := v 0 * w 2 - v 2 * w 0

/-- The framing parallel to the plane is to the left of a nonzero vector of the plane. -/
lemma verticalCross_planeFraming_pos {v : V} (h1 : v 1 = 0) (hv : v ≠ 0) :
    0 < verticalCross v (planeFraming v) := by
  have h : verticalCross v (planeFraming v) = v 0 * v 0 + v 2 * v 2 := by
    simp [verticalCross, planeFraming]
  rw [h]
  rcases eq_or_ne (v 0) 0 with h0 | h0
  · have h2 : v 2 ≠ 0 := fun h2 => hv (by ext k; fin_cases k <;> simp [h0, h1, h2])
    nlinarith [mul_self_pos.2 h2, mul_self_nonneg (v 0)]
  · nlinarith [mul_self_pos.2 h0, mul_self_nonneg (v 2)]

/-- Vectors of the plane with nonzero area are independent. -/
lemma linearIndependent_of_verticalCross_ne_zero {v w : V} (h : verticalCross v w ≠ 0) :
    LinearIndependent ℝ ![v, w] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h0 := congrArg (fun q : V => q 0) hab
  have h2 := congrArg (fun q : V => q 2) hab
  simp at h0 h2
  have ha : a * verticalCross v w = 0 := by
    unfold verticalCross; linear_combination w 2 * h0 - w 0 * h2
  have hb : b * verticalCross v w = 0 := by
    unfold verticalCross; linear_combination v 0 * h2 - v 2 * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right h, (mul_eq_zero.1 hb).resolve_right h⟩

variable {Φ : V ≃ₘ[ℝ] V}

/-- A diffeomorphism of space that is the identity far away preserves orientations. -/
theorem isOrientationPreserving_of_eventually_eq_id (hfar : ∀ᶠ p in cocompact V, Φ p = p) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) Φ := by
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.1 hfar
  obtain ⟨x, hx⟩ : (Kᶜ : Set V).Nonempty := nonempty_compl.2 hK.ne_univ
  exact fun y => ((preservesOrientationAt_id x).congr (f' := Φ)
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx)
        fun q hq => hKsub hq)).of_isPreconnected
    (s := univ) isPreconnected_univ (fun p _ => (Φ.contMDiff.of_le (by simp)).contMDiffAt)
    (fun p _ => bijective_differential (Φ.isLocalDiffeomorph p) (by simp)) (mem_univ _)
    (mem_univ y)

/-- A diffeomorphism of space that keeps the plane takes its vectors to its vectors. -/
lemma fderiv_apply_one_eq_zero (hplane : ∀ p : V, p 1 = 0 → Φ p 1 = 0) {p v : V} (hp : p 1 = 0)
    (hv : v 1 = 0) : fderiv ℝ Φ p v 1 = 0 := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((Φ.contMDiff.contDiff.differentiable (by simp) (p + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) hline)
  have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 := hasDerivAt_const _ _
  simpa using h.unique (h0.congr_of_eventuallyEq
    (.of_forall fun s => hplane _ (by simp [hp, hv])))

/-- A diffeomorphism of space that keeps the plane and is the identity far away keeps the left of
a vector of the plane. -/
theorem verticalCross_differential_pos (hplane : ∀ p : V, p 1 = 0 → Φ p 1 = 0)
    (hfar : ∀ᶠ p in cocompact V, Φ p = p) {p v w : V} (hp : p 1 = 0) (hv : v 1 = 0)
    (hw : w 1 = 0) (h : 0 < verticalCross v w) :
    0 < verticalCross (fderiv ℝ Φ p v) (fderiv ℝ Φ p w) := by
  let e₀ : V := EuclideanSpace.single 0 1
  let e₂ : V := EuclideanSpace.single 2 1
  set g : ℂ → ℝ := fun q => verticalCross (fderiv ℝ Φ (q.re • e₀ + q.im • e₂) e₀)
    (fderiv ℝ Φ (q.re • e₀ + q.im • e₂) e₂)
  have hbase : Continuous fun q : ℂ => q.re • e₀ + q.im • e₂ :=
    (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)
  have hd : Continuous fun q : ℂ => fderiv ℝ Φ (q.re • e₀ + q.im • e₂) :=
    (Φ.contMDiff.contDiff.continuous_fderiv (by simp)).comp hbase
  have hcoord : ∀ (u : V) (k : Fin 3),
      Continuous fun q : ℂ => fderiv ℝ Φ (q.re • e₀ + q.im • e₂) u k := fun u k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (hd.clm_apply continuous_const)
  have hgc : Continuous g :=
    ((hcoord _ 0).mul (hcoord _ 2)).sub ((hcoord _ 2).mul (hcoord _ 0))
  have hne : ∀ q, g q ≠ 0 := fun q hq => by
    set P := q.re • e₀ + q.im • e₂
    have hP : P 1 = 0 := by simp [P, e₀, e₂]
    set A := fderiv ℝ Φ P e₀
    set B := fderiv ℝ Φ P e₂
    have hA : A 1 = 0 := fderiv_apply_one_eq_zero hplane hP (by simp [e₀])
    have hB : B 1 = 0 := fderiv_apply_one_eq_zero hplane hP (by simp [e₂])
    have hinj : Injective (fderiv ℝ Φ P) := by
      have hb : Bijective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Φ P) :=
        (Φ.mfderivToContinuousLinearEquiv (by simp) P).bijective
      rw [mfderiv_eq_fderiv] at hb
      exact hb.1
    have hlin : LinearIndependent ℝ ![A, B] := by
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      have h' : fderiv ℝ Φ P (a • e₀ + b • e₂) = 0 := by rw [map_add, map_smul, map_smul]; exact hab
      have := hinj (h'.trans (map_zero _).symm)
      exact ⟨by simpa [e₀, e₂] using congrArg (fun u : V => u 0) this,
        by simpa [e₀, e₂] using congrArg (fun u : V => u 2) this⟩
    have hq' : A 0 * B 2 - A 2 * B 0 = 0 := hq
    have h2 := LinearIndependent.pair_iff.1 hlin (B 2) (-(A 2)) (by
      ext k
      fin_cases k <;> simp [hA, hB] <;> linarith)
    have h0 := LinearIndependent.pair_iff.1 hlin (B 0) (-(A 0)) (by
      ext k
      fin_cases k <;> simp [hA, hB] <;> linarith)
    refine hlin.ne_zero 0 (show A = 0 from ?_)
    ext k
    fin_cases k <;> simp [hA, neg_eq_zero.1 h0.2, neg_eq_zero.1 h2.2]
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.1 hfar
  obtain ⟨q₀, hq₀⟩ : ∃ q : ℂ, q.re • e₀ + q.im • e₂ ∉ K := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨(|R| + 1 : ℝ), fun hmem => ?_⟩
    have := mem_closedBall_zero_iff.1 (hR hmem)
    simp [e₀, e₂, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)] at this
    linarith [le_abs_self R]
  have hg0 : g q₀ = 1 := by
    have he : (Φ : V → V) =ᶠ[𝓝 (q₀.re • e₀ + q₀.im • e₂)] id :=
      eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hq₀) fun q hq => hKsub hq
    simp [g, he.fderiv_eq, verticalCross, e₀, e₂]
  have hpos : ∀ q, 0 < g q := fun q => by
    by_contra hn
    obtain ⟨z, hz⟩ := intermediate_value_univ q q₀ hgc
      ⟨not_lt.1 hn, by rw [hg0]; exact zero_le_one⟩
    exact hne z hz
  have hp' : ((⟨p 0, p 2⟩ : ℂ).re • e₀ + (⟨p 0, p 2⟩ : ℂ).im • e₂ : V) = p := by
    ext k; fin_cases k <;> simp [e₀, e₂, hp]
  have hvw : ∀ {u : V}, u 1 = 0 → u = u 0 • e₀ + u 2 • e₂ := fun {u} hu => by
    ext k; fin_cases k <;> simp [e₀, e₂, hu]
  have hg := hpos ⟨p 0, p 2⟩
  simp only [g, hp'] at hg
  have hmul : verticalCross (fderiv ℝ Φ p v) (fderiv ℝ Φ p w) =
      verticalCross v w * verticalCross (fderiv ℝ Φ p e₀) (fderiv ℝ Φ p e₂) := by
    rw [hvw hv, hvw hw]
    simp [verticalCross, e₀, e₂]
    ring
  rw [hmul]
  exact mul_pos h hg

end Canon

end
