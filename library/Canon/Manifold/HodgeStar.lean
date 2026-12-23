/-
The Hodge star of an oriented inner product space and of an oriented Riemannian manifold.
-/
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Canon.Manifold.Orientation

/-!
# The Hodge star

Let `W` be an oriented real inner product space of finite dimension `n`, with volume form `vol`.
The Hodge star turns an alternating form `α` of degree `k` on `W`, with values in any real normed
space `V`, into the alternating form `⋆α` of the complementary degree `l = n - k`:

`(⋆α) (v₁, …, vₗ) = (1 / k!) ∑ vol (e_{i₁}, …, e_{iₖ}, v₁, …, vₗ) • α (e_{i₁}, …, e_{iₖ})`,

the sum over all `k`-tuples of indices of an orthonormal basis `e`.  On an oriented Riemannian
manifold it is applied in every tangent space and gives the Hodge star of differential forms.

## Main definitions

* `ContinuousAlternatingMap.iteratedCurryLeft φ u`: the alternating map obtained from `φ` by
  fixing its first `k` arguments to be `u 0, …, u (k - 1)`.
* `Orientation.volumeFormL o h`: the volume form of `o` as a continuous alternating map.
* `Orientation.hodgeStar o l`: the Hodge star of the oriented inner product space `W`, a linear
  map from forms of degree `k` to forms of degree `l`.
* `Manifold.hodgeStar g o l`: the Hodge star of the Riemannian metric `g` and the orientation `o`
  of a manifold, a linear map from differential forms of degree `k` to those of degree `l`.
-/

open Module
open scoped Manifold ContDiff Bundle

noncomputable section

namespace ContinuousAlternatingMap

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The alternating map in `l` variables obtained from an alternating map `φ` in `l + k` variables
by fixing the first `k` of them: its value on `v₁, …, vₗ` is `φ (u 0, …, u (k - 1), v₁, …, vₗ)`.
It is the iterated interior product of `φ` with the vectors `u 0, …, u (k - 1)`. -/
def iteratedCurryLeft {l : ℕ} :
    {k : ℕ} → (W [⋀^Fin (l + k)]→L[ℝ] V) → (Fin k → W) → W [⋀^Fin l]→L[ℝ] V
  | 0, φ, _ => φ
  | _ + 1, φ, u => iteratedCurryLeft (φ.curryLeft (u 0)) (Fin.tail u)

end ContinuousAlternatingMap

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The volume form of an oriented inner product space of dimension `n` (Mathlib's
`Orientation.volumeForm`: the alternating form of degree `n` with value one on every positively
oriented orthonormal basis), as a continuous alternating map whose arguments are numbered by
`Fin m` for a number `m` equal to `n`. -/
def volumeFormL (o : Orientation ℝ W (Fin n)) {m : ℕ} (h : m = n) : W [⋀^Fin m]→L[ℝ] ℝ :=
  (o.volumeForm.domDomCongr (finCongr h.symm)).mkContinuous 1 fun v => by
    rw [one_mul, AlternatingMap.domDomCongr_apply, ← Equiv.prod_comp (finCongr h.symm)]
    exact o.abs_volumeForm_apply_le _

/-- The Hodge star of an oriented inner product space `W` of dimension `n`, as a linear map from
alternating forms of degree `k` on `W` with values in `V` to alternating forms of degree `l`.
When `l + k = n` it sends `α` to the form whose value on `v₁, …, vₗ` is
`(1 / k!) ∑ vol (e_{i₁}, …, e_{iₖ}, v₁, …, vₗ) • α (e_{i₁}, …, e_{iₖ})`, the sum over all
`k`-tuples `(i₁, …, iₖ)` of indices of an orthonormal basis `e` of `W` (Mathlib's
`stdOrthonormalBasis`; any orthonormal basis gives the same form), where `vol` is the volume form
of the orientation.  When `l + k ≠ n` it is zero. -/
def hodgeStar (o : Orientation ℝ W (Fin n)) {k : ℕ} (l : ℕ) :
    (W [⋀^Fin k]→L[ℝ] V) →ₗ[ℝ] (W [⋀^Fin l]→L[ℝ] V) where
  toFun α :=
    if h : l + k = n then
      (k.factorial : ℝ)⁻¹ • ∑ f : Fin k → Fin (finrank ℝ W),
        ((o.volumeFormL h).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
          (α (stdOrthonormalBasis ℝ W ∘ f))
    else 0
  map_add' α β := by
    split_ifs
    · ext v
      simp [Finset.sum_add_distrib, smul_add]
    · simp
  map_smul' c α := by
    split_ifs
    · ext v
      simp [Finset.smul_sum, smul_comm c]
    · simp

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Hodge star `⋆` of an oriented Riemannian manifold `M` of dimension `n`, with Riemannian
metric `g` and orientation `o`: the linear map from differential forms of degree `k` on `M` with
values in `V` to differential forms of degree `l` which, when `l + k = n`, applies at every point
`x` the Hodge star of the tangent space at `x`, an inner product space for `g` oriented by `o`.
For an orthonormal basis `e₁, …, eₙ` of the tangent space at `x` on which the volume form is one,
the value of `⋆η` at `x` on `e_{k+1}, …, eₙ` is the value of `η` at `x` on `e₁, …, eₖ`.

See more: standard textbooks
Convention: normalised by `α ∧ ⋆β = ⟨α, β⟩ vol`, so in dimension three `⋆dx = dy ∧ dz` and `⋆(dx ∧ dy) = dz` for oriented orthonormal coordinates; the degree `l` of the result is an argument and the map is zero unless `l + k` is the dimension of `M`. -/
def hodgeStar (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Orientation I M) {k : ℕ} (l : ℕ) :
    ((x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V) →ₗ[ℝ]
      ((x : M) → TangentSpace I x [⋀^Fin l]→L[ℝ] V) :=
  LinearMap.pi fun x =>
    letI : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    haveI : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
    haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
    (o.toFun x).hodgeStar l ∘ₗ LinearMap.proj x

end Manifold
