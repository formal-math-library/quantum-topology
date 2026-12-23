/-
The result of an oriented surgery along a tube is unique up to orientation-preserving
diffeomorphism.
-/
import Canon.Knot.Tube
import Canon.Knot.Complement
import Canon.Manifold.Orientation
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Uniqueness of the result of an oriented surgery

A surgery along a tube `T` of a link `L` in a 3-manifold `Y` is described by gluing data in the
new manifold `M`: an open embedding `e` of the complement of `L`, and maps `h i` of `ℝ × ℂ`
which parametrize the new solid tori, such that `h i (t, exp (u + θ i))` is the image under `e`
of the point `T i (q i θ + s i t, exp (u + (p i θ + r i t) i))`, where `s i p i - q i r i = 1`.

This file shows that such data determine `M`: the cores of the new solid tori are exactly the
points which `e` misses, the image of `e` is dense, and two sets of data in Hausdorff manifolds
are related by an orientation-preserving diffeomorphism which commutes with the embeddings of the
complement.  The statements are about the bare maps and do not refer to a definition of surgery.

## Main results

* `Manifold3.SurgeryData.core_notMem_range`: the cores of the new solid tori miss the image
  of the complement.
* `Manifold3.SurgeryData.denseRange`: the image of the complement is dense.
* `Manifold3.SurgeryData.exists_diffeomorph`: uniqueness up to orientation-preserving
  diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.SurgeryData

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n}

/-- The point of the complement of the link which the gluing rule of a surgery with coefficient
`p / q`, completed by the integers `r` and `s`, attaches to the point `(t, exp (u + θ i))` of the
`i`-th new solid torus: the point `T i (q θ + s t, exp (u + (p θ + r t) i))` of the tube. -/
def gluePoint (T : Knot.Tube L) (i : Fin n) (p q r s : ℤ) (t u θ : ℝ) : L.complement :=
  ⟨T i ((q : ℝ) * θ + (s : ℝ) * t,
    Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)),
    T.mem_complement i _ (Complex.exp_ne_zero _)⟩

/-- The point of the ambient manifold underlying a gluing point. -/
theorem coe_gluePoint (T : Knot.Tube L) (i : Fin n) (p q r s : ℤ) (t u θ : ℝ) :
    (gluePoint T i p q r s t u θ : Y) = T i ((q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) := rfl

/-- Changing the completing integers `(r, s)` to `(r + k p, s + k q)` and the angle `θ` to
`θ - k t` does not change the gluing point. -/
theorem gluePoint_add_mul (T : Knot.Tube L) (i : Fin n) (p q r s k : ℤ) (t u θ : ℝ) :
    gluePoint T i p q (r + k * p) (s + k * q) t u (θ - k * t) = gluePoint T i p q r s t u θ := by
  apply Subtype.ext
  rw [coe_gluePoint, coe_gluePoint]
  have h1 : (q : ℝ) * (θ - k * t) + ((s + k * q : ℤ) : ℝ) * t = (q : ℝ) * θ + (s : ℝ) * t := by
    push_cast; ring
  have h2 : (p : ℝ) * (θ - k * t) + ((r + k * p : ℤ) : ℝ) * t = (p : ℝ) * θ + (r : ℝ) * t := by
    push_cast; ring
  rw [h1, h2]

/-- Two completions `(r, s)` and `(r', s')` of a pair `(p, q)` to an integral matrix of
determinant one differ by a multiple of `(p, q)`. -/
theorem exists_eq_add_mul {p q r s r' s' : ℤ} (h : s * p - q * r = 1) (h' : s' * p - q * r' = 1) :
    ∃ k : ℤ, r' = r + k * p ∧ s' = s + k * q := by
  refine ⟨s * (r' - r) - r * (s' - s), ?_, ?_⟩
  · linear_combination (r - r') * h + r * (h' - h)
  · linear_combination (s - s') * h + s * (h' - h)

/-- Every nonzero complex number is `exp (u + θ i)` for real numbers `u` and `θ`. -/
theorem exists_exp_eq {w : ℂ} (hw : w ≠ 0) :
    ∃ u θ : ℝ, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) = w :=
  ⟨Real.log ‖w‖, Complex.arg w, Complex.exp_log hw⟩

/-- The points `exp (u + θ i)` tend to zero as `u` tends to `-∞`. -/
theorem tendsto_exp_atBot (θ : ℝ) :
    Tendsto (fun u : ℝ => Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) atBot (𝓝 0) := by
  rw [Complex.tendsto_exp_nhds_zero_iff]
  have h : (fun u : ℝ => ((u : ℂ) + (θ : ℂ) * Complex.I).re) = fun u => u := by
    funext u
    simp
  rw [h]
  exact tendsto_id

section Data

variable {T : Knot.Tube L} {p q : Fin n → ℤ} {M : Type*}
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}

/-- The gluing rule, read from the new solid torus: the point `h i (t, exp (u + θ i))` is the
image under `e` of the gluing point. -/
theorem apply_exp
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (t u θ : ℝ) :
    h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      e (gluePoint T i (p i) (q i) (r i) (s i) t u θ) :=
  (hglue i _ t u θ rfl).symm

/-- The points of the new solid tori off the cores lie in the image of the complement. -/
theorem apply_mem_range
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (t : ℝ) {w : ℂ} (hw : w ≠ 0) : h i (t, w) ∈ range e := by
  obtain ⟨u, θ, rfl⟩ := exists_exp_eq hw
  exact ⟨_, (apply_exp hglue i t u θ).symm⟩

variable [TopologicalSpace M]

/-- The cores of the new solid tori do not meet the image of the complement: along a radius of
the solid torus the corresponding points of the complement run into the link. -/
theorem core_notMem_range (he : Topology.IsInducing e) (hh : ∀ i, Continuous (h i))
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (t : ℝ) : h i (t, 0) ∉ range e := by
  rintro ⟨y₀, hy₀⟩
  have h1 : Tendsto (fun u : ℝ => h i (t, Complex.exp ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)))
      atBot (𝓝 (h i (t, 0))) :=
    ((hh i).tendsto (t, 0)).comp (tendsto_const_nhds.prodMk_nhds (tendsto_exp_atBot 0))
  have h2 : Tendsto (fun u : ℝ => e (gluePoint T i (p i) (q i) (r i) (s i) t u 0))
      atBot (𝓝 (e y₀)) := by
    rw [hy₀]
    refine h1.congr fun u => ?_
    exact apply_exp hglue i t u 0
  have h3 : Tendsto (fun u : ℝ => gluePoint T i (p i) (q i) (r i) (s i) t u 0) atBot (𝓝 y₀) :=
    he.tendsto_nhds_iff.2 h2
  have h4 : Tendsto (fun u : ℝ => (gluePoint T i (p i) (q i) (r i) (s i) t u 0 : Y)) atBot
      (𝓝 (y₀ : Y)) := (continuous_subtype_val.tendsto y₀).comp h3
  have h5 : Tendsto (fun u : ℝ => (gluePoint T i (p i) (q i) (r i) (s i) t u 0 : Y)) atBot
      (𝓝 (T i ((q i : ℝ) * 0 + (s i : ℝ) * t, 0))) := by
    simp only [coe_gluePoint]
    exact ((T.continuous i).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_exp_atBot _))
  have h6 : (y₀ : Y) = T i ((q i : ℝ) * 0 + (s i : ℝ) * t, 0) := tendsto_nhds_unique h4 h5
  have h7 := (L.mem_complement (y₀ : Y)).1 y₀.2 i ((q i : ℝ) * 0 + (s i : ℝ) * t)
  rw [T.core] at h6
  exact h7 h6.symm

/-- The image of the complement is dense in the surgered manifold: the cores of the new solid
tori are limits of points of the image. -/
theorem denseRange (hh : ∀ i, Continuous (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    DenseRange e := by
  intro m
  have hm : m ∈ range e ∪ ⋃ i, range (h i) := by
    rw [hcov]
    exact mem_univ m
  rcases hm with hm | hm
  · exact subset_closure hm
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hm
    by_cases hw : w = 0
    · subst hw
      have h1 : Tendsto (fun u : ℝ => h i (t, Complex.exp ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)))
          atBot (𝓝 (h i (t, 0))) :=
        ((hh i).tendsto (t, 0)).comp (tendsto_const_nhds.prodMk_nhds (tendsto_exp_atBot 0))
      exact mem_closure_of_tendsto h1
        (Eventually.of_forall fun u => apply_mem_range hglue i t (Complex.exp_ne_zero _))
    · exact subset_closure (apply_mem_range hglue i t hw)

end Data

/-- The shear `(t, w) ↦ (t, exp (-k t i) w)` of `ℝ × ℂ`, which turns the disc coordinate `k`
times backwards along the core. -/
def shear (k : ℤ) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1, Complex.exp (-(((k : ℝ) * x.1 : ℝ) : ℂ) * Complex.I) * x.2)

/-- The shear is smooth. -/
theorem contDiff_shear (k : ℤ) : ContDiff ℝ ∞ (shear k) := by
  unfold shear
  refine contDiff_fst.prodMk (ContDiff.mul ?_ contDiff_snd)
  refine Complex.contDiff_exp.comp (ContDiff.mul ?_ contDiff_const)
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).neg

/-- The shear in exponential coordinates: it lowers the angle `θ` by `k t`. -/
theorem shear_exp (k : ℤ) (t u θ : ℝ) :
    shear k (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      (t, Complex.exp ((u : ℂ) + ((θ - k * t : ℝ) : ℂ) * Complex.I)) := by
  unfold shear
  refine Prod.ext rfl ?_
  simp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

section Two

variable {T : Knot.Tube L} {p q : Fin n → ℤ} {M M' : Type*}
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}
  {e' : L.complement → M'} {h' : Fin n → ℝ × ℂ → M'} {r' s' : Fin n → ℤ}

/-- Two sets of gluing data for the same surgery agree off the cores, up to the shear: a point
of a new solid torus of the first and its sheared point in the second come from the same point
of the complement. -/
theorem exists_eq_and_shear_eq
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hglue' : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s' i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r' i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e' y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {k : Fin n → ℤ} (hr : ∀ i, r' i = r i + k i * p i) (hs : ∀ i, s' i = s i + k i * q i)
    (i : Fin n) {x : ℝ × ℂ} (hx : x.2 ≠ 0) :
    ∃ y : L.complement, h i x = e y ∧ h' i (shear (k i) x) = e' y := by
  obtain ⟨t, w⟩ := x
  obtain ⟨u, θ, rfl⟩ := exists_exp_eq hx
  refine ⟨gluePoint T i (p i) (q i) (r i) (s i) t u θ, apply_exp hglue i t u θ, ?_⟩
  rw [shear_exp, apply_exp hglue' i t u (θ - k i * t), hr i, hs i, gluePoint_add_mul]

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']

/-- Given two sets of gluing data for the same surgery, the second one in a Hausdorff manifold,
there is a smooth map from the first surgered manifold to the second which commutes with the
embeddings of the complement of the link. -/
theorem exists_contMDiff_map [T2Space M'] (he : Topology.IsOpenEmbedding e)
    (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hbe : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e y))
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hes' : ContMDiff (𝓡 3) (𝓡 3) ∞ e')
    (hhs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h' i))
    (hdet' : ∀ i, s' i * p i - q i * r' i = 1)
    (hglue' : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s' i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r' i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e' y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ φ : M → M', (∀ y, φ (e y) = e' y) ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ φ := by
  choose k hr hs using fun i => exists_eq_add_mul (hdet i) (hdet' i)
  have hhc : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  have di : IsDenseInducing e := ⟨he.isInducing, denseRange hhc hcov hglue⟩
  have hsh : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun x => h' i (shear (k i) x)) := fun i =>
    (hhs' i).comp (contDiff_shear (k i)).contMDiff
  have G1 : ∀ y, di.extend e' (e y) = e' y := di.extend_eq hes'.continuous
  have G2 : ∀ i x, di.extend e' (h i x) = h' i (shear (k i) x) := by
    intro i x
    apply di.extend_eq_of_tendsto
    rw [tendsto_def]
    intro U hU
    have hV : (fun x => h' i (shear (k i) x)) ⁻¹' U ∈ 𝓝 x :=
      (hsh i).continuous.continuousAt.preimage_mem_nhds hU
    have hN : h i '' ((fun x => h' i (shear (k i) x)) ⁻¹' U) ∈ 𝓝 (h i x) := by
      rw [← Manifold.map_nhds_eq_of_bijective_mfderiv ((hhs i x).of_le (by simp)) (hbh i x)]
      exact image_mem_map hV
    refine mem_of_superset (preimage_mem_comap hN) ?_
    rintro y ⟨x', hx', hxy⟩
    have hw : x'.2 ≠ 0 := by
      intro h0
      apply core_notMem_range he.isInducing hhc hglue i x'.1
      refine ⟨y, ?_⟩
      rw [← hxy, ← h0]
    obtain ⟨y', hy1, hy2⟩ := exists_eq_and_shear_eq hglue hglue' hr hs i hw
    have hyy : y = y' := he.injective (hxy.symm.trans hy1)
    change e' y ∈ U
    rw [hyy, ← hy2]
    exact hx'
  refine ⟨di.extend e', G1, ?_⟩
  intro m
  have hm : m ∈ range e ∪ ⋃ i, range (h i) := by
    rw [hcov]
    exact mem_univ m
  rcases hm with ⟨y, rfl⟩ | hm
  · exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hes y) (hbe y) (hes' y)
      (Eventually.of_forall G1)
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hm
    exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (hhs i x) (hbh i x) (hsh i x)
      (Eventually.of_forall (G2 i))

/-- A map which preserves orientation at a point has bijective differential there. -/
theorem bijective_mfderiv_of_preservesAt {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {N N' : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
    [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' 1 N']
    {o : Manifold.Orientation I N} {o' : Manifold.Orientation I' N'} {f : N → N'} {x : N}
    (hf : o.PreservesAt o' f x) : Function.Bijective (mfderiv I I' f x) := by
  obtain ⟨A, hA, -⟩ := hf
  have h : (mfderiv I I' f x : TangentSpace I x → TangentSpace I' (f x)) = A :=
    funext fun v => (hA v).symm
  rw [h]
  exact A.bijective

/-- The result of an oriented surgery is unique.  Let two sets of gluing data for the surgery
with coefficients `p i / q i` along the tube `T` be given, in Hausdorff manifolds `M` and `M'`:
smooth open embeddings `e`, `e'` of the complement of the link, which preserve orientation, and
smooth maps `h i`, `h' i` of `ℝ × ℂ` with bijective differentials, which cover the manifolds
together with the embeddings and satisfy the gluing rule for some integers `r i`, `s i` and
`r' i`, `s' i`.  Then there is a diffeomorphism from `M` to `M'` which preserves orientation and
commutes with the embeddings of the complement. -/
theorem exists_diffeomorph [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M']
    [T2Space M] [T2Space M'] {oY : Manifold.Orientation (𝓡 3) Y}
    {oM : Manifold.Orientation (𝓡 3) M} {oM' : Manifold.Orientation (𝓡 3) M'}
    (he : Topology.IsOpenEmbedding e) (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (heo : ∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oM e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (he' : Topology.IsOpenEmbedding e') (hes' : ContMDiff (𝓡 3) (𝓡 3) ∞ e')
    (heo' : ∃ oU : Manifold.Orientation (𝓡 3) L.complement,
      oU.Preserves oY Subtype.val ∧ oU.Preserves oM' e')
    (hhs' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h' i))
    (hbh' : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h' i) x))
    (hcov' : (range e' ∪ ⋃ i, range (h' i)) = univ)
    (hdet' : ∀ i, s' i * p i - q i * r' i = 1)
    (hglue' : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s' i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r' i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e' y = h' i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M', oM.Preserves oM' φ ∧ ∀ y, φ (e y) = e' y := by
  obtain ⟨oU, hUY, hUM⟩ := heo
  obtain ⟨oU', hUY', hUM'⟩ := heo'
  have hoU : oU' = oU := by
    rw [Manifold.Orientation.eq_restrictOpens_of_preserves hUY,
      Manifold.Orientation.eq_restrictOpens_of_preserves hUY']
  rw [hoU] at hUM'
  have hbe : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e y) := fun y =>
    bijective_mfderiv_of_preservesAt (hUM y)
  have hbe' : ∀ y, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) e' y) := fun y =>
    bijective_mfderiv_of_preservesAt (hUM' y)
  obtain ⟨φ, hφe, hφs⟩ :=
    exists_contMDiff_map he hes hbe hhs hbh hcov hdet hglue hes' hhs' hdet' hglue'
  obtain ⟨ψ, hψe, hψs⟩ :=
    exists_contMDiff_map he' hes' hbe' hhs' hbh' hcov' hdet' hglue' hes hhs hdet hglue
  have hd : DenseRange e := denseRange (fun i => (hhs i).continuous) hcov hglue
  have hd' : DenseRange e' := denseRange (fun i => (hhs' i).continuous) hcov' hglue'
  have hψφ : ψ ∘ φ = id := by
    refine Continuous.ext_on hd (hψs.continuous.comp hφs.continuous) continuous_id ?_
    rintro _ ⟨y, rfl⟩
    simp [hφe, hψe]
  have hφψ : φ ∘ ψ = id := by
    refine Continuous.ext_on hd' (hφs.continuous.comp hψs.continuous) continuous_id ?_
    rintro _ ⟨y, rfl⟩
    simp [hφe, hψe]
  let Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M' :=
    { toFun := φ
      invFun := ψ
      left_inv := fun m => congrFun hψφ m
      right_inv := fun m => congrFun hφψ m
      contMDiff_toFun := hφs
      contMDiff_invFun := hψs }
  refine ⟨Φ, ?_, hφe⟩
  have hrange : range e ⊆ {x | oM.PreservesAt oM' φ x} := by
    rintro _ ⟨y, rfl⟩
    have h1 : oU.PreservesAt oM' (φ ∘ e) y := by
      have h2 : φ ∘ e = e' := funext hφe
      rw [h2]
      exact hUM' y
    exact (hUM y).of_comp_right h1 (hφs.mdifferentiableAt (by simp))
      (hes.mdifferentiableAt (by simp))
  intro m
  refine Manifold.Orientation.preservesAt_of_mem_closure ((hφs m).of_le (by simp)) ?_
    (closure_mono hrange (hd m))
  exact (Φ.mfderivToContinuousLinearEquiv (by simp) m).bijective

end Two

end Manifold3.SurgeryData
