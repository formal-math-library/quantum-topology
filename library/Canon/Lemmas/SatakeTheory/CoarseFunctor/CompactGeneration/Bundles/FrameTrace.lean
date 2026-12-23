/-
The trace of the derivations of a family of torsors in a frame of sections.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.GoodConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.TwoFrames

/-!
# The trace form of a frame

The derivations of a family of torsors act on the sections of a twisted bundle.  In a frame of
sections their traces are a closed form of degree one on the Atiyah algebra: the connection form of
the determinant of the cohomology.

* `SatakeTheory.CoarseFunctor.frameTrace`: the trace form of a frame.
* `SatakeTheory.CoarseFunctor.IsMatrixOf.trace_eq`: its values.
* `SatakeTheory.CoarseFunctor.apply_det_bordered_infinityGram`: a semi-invariant function.
* `SatakeTheory.CoarseFunctor.exists_isUnit_frameTrace_sub`: the forms of two twists.
-/

noncomputable section

open Matrix
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
  {f : R →ₐ[k] R'} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {a a' : ℕ} {m m' : ℤ}
  {v : Fin a → T.P₀.rows c × T.P₁.rows c} {v' : Fin a' → T.P₀.rows c × T.P₁.rows c}
  {x y : Atiyah T} {N N' : Matrix (Fin a) (Fin a) R}

/-- Derivations have matrices in a frame. -/
theorem exists_isMatrixOf (hv : T.IsFrame c m v) (x : Atiyah T) : ∃ N, IsMatrixOf v x N := by
  choose N hN using fun i ↦ (hv.existsUnique _ (x.mapPair_mem_sections (hv.mem i))).exists
  exact ⟨Matrix.of N, fun i ↦ (hN i).symm⟩

namespace IsMatrixOf

/-- The matrix of a derivation in a frame is unique. -/
theorem unique (hN : IsMatrixOf v x N) (hN' : IsMatrixOf v x N') (hv : T.IsFrame c m v) : N = N' :=
  Matrix.ext fun i j ↦ congrFun (hv.eq_of_sum_eq ((hN i).symm.trans (hN' i))) j

/-- The matrix of a sum of derivations. -/
theorem add (hN : IsMatrixOf v x N) (hN' : IsMatrixOf v y N') : IsMatrixOf v (x + y) (N + N') :=
  fun i ↦ by
    have h : (x + y).mapPair (v i) = ∑ j, N i j • v j + ∑ j, N' i j • v j :=
      congrArg₂ (· + ·) (hN i) (hN' i)
    rw [← Finset.sum_add_distrib] at h
    exact h.trans (Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm)

/-- The matrix of a multiple of a derivation. -/
theorem smul (r : R) (hN : IsMatrixOf v x N) : IsMatrixOf v (r • x) (r • N) := fun i ↦ by
  have h : (r • x).mapPair (v i) = r • ∑ j, N i j • v j :=
    (x.smul_mapPair r (v i)).trans (congrArg _ (hN i))
  rw [Finset.smul_sum] at h
  exact h.trans (Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _)

/-- The matrix of a commutator of derivations. -/
theorem lie (hN : IsMatrixOf v x N) (hN' : IsMatrixOf v y N') :
    IsMatrixOf v ⁅x, y⁆ (N' * N - N * N' + N'.map x.base - N.map y.base) := fun i ↦ by
  have key {x y : Atiyah T} {N N' : Matrix (Fin a) (Fin a) R} (hN : IsMatrixOf v x N)
      (hN' : IsMatrixOf v y N') : x.mapPair (y.mapPair (v i)) =
        ∑ j, (N' * N + N'.map x.base) i j • v j := by
    rw [show y.mapPair (v i) = ∑ j, N' i j • v j from hN' i, map_sum]
    have hj (j : Fin a) : x.mapPair (N' i j • v j) =
        N' i j • ∑ l, N j l • v l + x.base (N' i j) • v j := by
      rw [← show x.mapPair (v j) = ∑ l, N j l • v l from hN j]
      exact x.mapPair_baseSMul _ _
    simp only [hj, Finset.sum_add_distrib, Matrix.add_apply, add_smul, Matrix.mul_apply,
      Finset.sum_smul, Finset.smul_sum, smul_smul, Matrix.map_apply]
    rw [Finset.sum_comm]
  rw [FamilyDerivation.lie_mapPair, key hN hN', key hN' hN, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm.trans ?_
  refine congrArg (· • v j) ?_
  show (N' * N) i j + N'.map x.base i j - ((N * N') i j + N.map y.base i j) =
    (N' * N) i j - (N * N') i j + N'.map x.base i j - N.map y.base i j
  abel

/-- The matrices of compatible derivations along a map of families. -/
theorem map {h : TwoChartTorsor.Hom f T T'} {x' : Atiyah T'} (hN : IsMatrixOf v x N)
    (hx : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h x') :
    IsMatrixOf (h.mapPair ∘ v) x' (N.map f) := fun i ↦ by
  have h₁ : x'.mapPair (h.mapPair (v i)) = h.mapPair (x.mapPair (v i)) :=
    congrArg (fun y : FamilyDerivation h ↦ y.mapPair (v i)) hx.symm
  refine h₁.trans ?_
  rw [hN i, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ h.mapPair_baseSMul _ _

end IsMatrixOf

/-- **The trace form of a frame.** -/
def frameTrace (hv : T.IsFrame c m v) : closedForms R (Atiyah T) where
  val :=
    { toFun x := (exists_isMatrixOf hv x).choose.trace
      map_add' x y := by
        rw [← Matrix.trace_add]
        exact congrArg _ ((exists_isMatrixOf hv (x + y)).choose_spec.unique
          ((exists_isMatrixOf hv x).choose_spec.add (exists_isMatrixOf hv y).choose_spec) hv)
      map_smul' r x := by
        rw [RingHom.id_apply, ← Matrix.trace_smul]
        exact congrArg _ ((exists_isMatrixOf hv (r • x)).choose_spec.unique
          ((exists_isMatrixOf hv x).choose_spec.smul r) hv) }
  property x y := by
    have h := (exists_isMatrixOf hv ⁅x, y⁆).choose_spec.unique
      ((exists_isMatrixOf hv x).choose_spec.lie (exists_isMatrixOf hv y).choose_spec) hv
    refine (congrArg Matrix.trace h).trans ?_
    rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self,
      zero_add]
    simp [Matrix.trace, Atiyah.lie_apply]

/-- The values of the trace form. -/
theorem IsMatrixOf.trace_eq (hN : IsMatrixOf v x N) (hv : T.IsFrame c m v) :
    N.trace = (frameTrace hv).1 x :=
  congrArg _ (hN.unique (exists_isMatrixOf hv x).choose_spec hv)

/-- The trace form is natural. -/
theorem map_frameTrace {h : TwoChartTorsor.Hom f T T'} (hv : T.IsFrame c m v)
    (hv' : T'.IsFrame c m (h.mapPair ∘ v)) {x' : Atiyah T'}
    (hx : FamilyDerivation.ofSource h x = FamilyDerivation.ofTarget h x') :
    f ((frameTrace hv).1 x) = (frameTrace hv').1 x' := by
  obtain ⟨N, hN⟩ := exists_isMatrixOf hv x
  rw [← hN.trace_eq hv, ← (hN.map hx).trace_eq hv']
  exact AddMonoidHom.map_trace f.toRingHom.toAddMonoidHom N

/-- **The bordered determinant of the pairing at infinity is semi-invariant**: derivations of the
family act on it by twice the trace form, for a border on which they act through the sections. -/
theorem apply_det_bordered_infinityGram {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    (τ : C.A₁ →ₗ[k] k) (hv : T.IsFrame c m v) {B ι : Type*} [CommRing B] [Algebra R B]
    [Fintype ι] [DecidableEq ι] (d : B →+ B) (hd : ∀ p q, d (p * q) = p * d q + q * d p)
    (hx : ∀ r, d (algebraMap R B r) = algebraMap R B (x.base r)) (hN : IsMatrixOf v x N)
    {W : Matrix ι (Fin a) B} (hW : ∀ l i, d (W l i) = ∑ j, algebraMap R B (N i j) * W l j) :
    d (bordered ((infinityGram hσ τ v).map (algebraMap R B)) W).det =
      2 * algebraMap R B ((frameTrace hv).1 x) *
        (bordered ((infinityGram hσ τ v).map (algebraMap R B)) W).det := by
  have h := apply_det_bordered d hd (N := N.map (algebraMap R B)) (W := W)
    (M := (infinityGram hσ τ v).map (algebraMap R B)) (fun i j ↦ ?_) fun l i ↦ ?_
  · rw [h, ← hN.trace_eq hv]
    exact congrArg (2 * · * _) (AddMonoidHom.map_trace (algebraMap R B).toAddMonoidHom N).symm
  · rw [Matrix.map_apply, hx, base_infinityGram hσ τ hN]
    simp [Matrix.mul_apply]
  · rw [hW]
    simp [Matrix.mul_apply, mul_comm]

/-- **The trace forms of two twists** of one family differ by half the logarithmic derivative of a
unit. -/
theorem exists_isUnit_frameTrace_sub [Infinite k] (hc : FDComod.IsComatrix (k := k) c)
    {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ) (hT : Function.Surjective (T.cech c m))
    (hv : T.IsFrame c m v) (hT' : Function.Surjective (T.cech c m')) (hv' : T.IsFrame c m' v') :
    ∃ g, IsUnit g ∧ ∀ x : Atiyah T,
      x.base g = 2 * ((frameTrace hv').1 x - (frameTrace hv).1 x) * g := by
  obtain ⟨g, hg, h⟩ := exists_isUnit_trace_sub hc hσ hT hv hT' hv'
  refine ⟨g, hg, fun x ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_isMatrixOf hv x
  obtain ⟨N', hN'⟩ := exists_isMatrixOf hv' x
  rw [h x N N' hN hN', hN.trace_eq hv, hN'.trace_eq hv']

end SatakeTheory.CoarseFunctor
