/-
The complexes with levels that belong to the data of monopole Floer theory.
-/
import Canon.Lemmas.MonopoleFloer.Levels.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Datum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Flow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame

/-!
# The complex of a datum

The degree of a pair is the spectral flow from its extended Hessian to that of a large constant
spinor without perturbation, which is invertible.  It is not invariant under gauge transformations,
and neither is the Chern-Simons-Dirac functional, but both change in proportion.  So a critical
class and an integer together have a value, and an affine function of this value is the level of the
class.

A perturbation is near that of a datum if both differ by little in square mean and if the zeros and
the extended Hessians there are near those of the datum.  For torsion classes there are reducible
zeros.  If their degrees are high, the monopoles of lower degrees have a complex of their own.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.HasFlow D T k`: the flow from the extended Hessian with
  the part `T` of order zero to large constant spinors.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegree D x k`: the degree of a pair.
* `FurtherProofs.MonopoleKnot.SliceDatum.value D x m`: the value of a pair and an integer.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsSmallChange D δ q`: the perturbation `q` is near that
  of `D`.
* `FurtherProofs.MonopoleKnot.SliceDatum.upTo D m`: only pairs of degree at most `m` are allowed.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex D d σ κ c K i`: the complex of a datum.
* `FurtherProofs.MonopoleKnot.SliceDatum.complexes D κ c m N R δ`: the complexes in degrees up to
  `m` for further perturbations smaller than `δ`.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.HasDegree.gaugeField`: gauge transforms.
-/

open scoped Quaternion
open Filter Manifold MonopoleFloer MeasureTheory FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum)

/-- The datum without perturbation. -/
def unperturbed : SliceDatum where
  __ := D
  perturbation := 0
  isTame := FramedSlice.isTame_zero (Y := ⟨D.Slice, D.frame, D.isLocalFrameOn⟩) D.contMDiff_field
    D.field_ne_zero

/-- The spectral flow from the operator with the part `T` of order zero to the extended Hessians at
large constant spinors, without perturbation, is `k`. -/
def HasFlow (T : Lp SpinorPair 2 (frameVolume D.frame) →L[ℝ] Lp SpinorPair 2 (frameVolume D.frame))
    (k : ℤ) : Prop :=
  ∀ᶠ t : ℝ in atTop, boundedFlow (SeibergWitten.jetValue D.isLocalFrameOn SpinorPair)
    (diracL D.isLocalFrameOn sliceSymbol _ isFrameChange_one) T
    (D.unperturbed.zeroPart (0, fun _ => (t : ℍ[ℝ]))) = k

/-- The pair `x` has the *degree* `k`: this is the flow from the extended Hessian at `x` to those at
large constant spinors. -/
def HasDegree (x : MonopoleFloer.Field D.Slice) (k : ℤ) : Prop :=
  D.HasFlow (D.zeroPart x) k

/-- The value of the functional at the pair `x`, zero at the pair zero, plus `m` times the amount by
which it changes under a gauge transformation that changes the degree by one. -/
def value (x : MonopoleFloer.Field D.Slice) (m : ℤ) : ℝ :=
  D.functional x - D.functional 0 + 2 * Real.pi ^ 2 * m

/-- The perturbation `q` is *near* that of the datum, up to `δ`: the difference is small in square
mean, and each zero of `q` is near one of the datum, up to a gauge transformation, and there the
difference has a small derivative. -/
structure IsSmallChange (δ : ℝ) (q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) :
    Prop where
  exists_fieldNorm_sub_le : ∃ c < δ, ∀ x, IsSmoothField x →
    fieldNorm D.frame 0 (q x - D.perturbation x) ≤
      c * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)
  exists_isStationary {x : MonopoleFloer.Field D.Slice}
    (hx : IsStationary D.isLocalFrameOn D.field q x) :
    ∃ x₀, IsStationary D.isLocalFrameOn D.field D.perturbation x₀ ∧ ∃ g ∈ gaugeGroup D.Slice,
      ∀ y, ‖(gaugeField D.isLocalFrameOn D.field g x - x₀).1 y‖ < δ ∧
        ‖(gaugeField D.isLocalFrameOn D.field g x - x₀).2 y‖ < δ
  exists_fieldDerivative_le {x : MonopoleFloer.Field D.Slice}
    (hx : IsStationary D.isLocalFrameOn D.field q x) :
    ∃ c < δ, ∀ h, IsSmoothField h →
      fieldNorm D.frame 0 (fieldDerivative (q - D.perturbation) ![h] x) ≤ c * fieldNorm D.frame 0 h

variable {D} {x : MonopoleFloer.Field D.Slice} {k l : ℤ}

theorem HasDegree.eq (h : D.HasDegree x k) (h' : D.HasDegree x l) : k = l := by
  obtain ⟨t, h, h'⟩ := (h.and h').exists
  exact h.symm.trans h'

/-- **The degree and the functional of a gauge transform.** -/
theorem HasDegree.gaugeField (h : D.HasDegree x k) (hx : IsSmoothField x) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) :
    ∃ l, D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l ∧
      D.value (gaugeField D.isLocalFrameOn D.field g x) l = D.value x k := by
  have hg' := isSmoothField_gaugeField
    (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
    hg hx
  have h1 := flow_gaugeField hg hx
  refine ⟨k - D.flow x (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x),
    h.mono fun t ht => ?_, ?_⟩
  · have := completeSpace_frameSobolevJets (V := SpinorPair) D.isLocalFrameOn
    rw [← ht, flow, ← boundedFlow_add
      (compactResolvent_diracL isCliffordSystem_sliceSymbol _ isFrameChange_one)
      (zeroPart_mem_symmOps hx) (zeroPart_mem_symmOps hg')
      (zeroPart_mem_symmOps (D := D.unperturbed) ⟨contMDiff_const, contMDiff_const⟩)]
    ring
  · simp only [value]
    push_cast
    linarith

theorem IsSmallChange.mono {δ δ' : ℝ} (h : δ ≤ δ')
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.IsSmallChange δ q) :
    D.IsSmallChange δ' q where
  exists_fieldNorm_sub_le :=
    hq.exists_fieldNorm_sub_le.imp fun _ => .imp_left fun h' => h'.trans_le h
  exists_isStationary hx := by
    obtain ⟨x₀, h0, g, hg, h1⟩ := hq.exists_isStationary hx
    exact ⟨x₀, h0, g, hg, fun y => ⟨(h1 y).1.trans_le h, (h1 y).2.trans_le h⟩⟩
  exists_fieldDerivative_le hx :=
    (hq.exists_fieldDerivative_le hx).imp fun _ => .imp_left fun h' => h'.trans_le h

theorem isSmallChange_perturbation {δ : ℝ} (hδ : 0 < δ) : D.IsSmallChange δ D.perturbation where
  exists_fieldNorm_sub_le := ⟨0, hδ, fun x _ => by simp [fieldNorm, derivNormSq]⟩
  exists_isStationary {x} hx := ⟨x, hx, _, const_mem_gaugeGroup norm_one, fun y => by
    simp [gaugeField_one, hδ]⟩
  exists_fieldDerivative_le {x} _ :=
    ⟨0, hδ, fun h _ => by simp [fieldNorm, derivNormSq, fieldDerivative]⟩

/-- The datum where only pairs of degree at most `m` are allowed, up to gauge transformations. -/
def upTo (D : SliceDatum) (m : ℤ) : SliceDatum where
  __ := D
  allowed := {x | ∃ g ∈ gaugeGroup D.Slice, ∃ k ≤ m,
    D.HasDegree (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x) k}
  gaugeField_mem g x hg := fun ⟨h, hh, k, hk, hx⟩ => by
    refine ⟨_, mul_mem_gaugeGroup (inv_mem_gaugeGroup hg) hh, k, hk, ?_⟩
    rwa [← gaugeField_gaugeField D.field_ne_zero hh (inv_mem_gaugeGroup hg),
      gaugeField_inv_gaugeField D.field_ne_zero hg]

/-- The complex `K` is that of the datum `D`: `i` makes its basis the critical classes, the
differential counts trajectories, and the action those which the section `σ` cuts out.  The level is
`κ` times the value of the functional, at the pairs of the class which have the given degree, plus
`c`. -/
structure IsComplex (D : SliceDatum) (d : D.OrientationData) {p : D.Slice}
    (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}) (κ c : ℝ) {N : ℕ}
    {R : Type*} [CommRing R] (K : LevelComplex N R) (i : K.Generator ≃ D.CriticalClass) : Prop where
  differential_apply (a b : K.Generator) :
    K.differential (.single a 1) b = integralRigid d (i a) (i b)
  action_apply (a b : K.Generator) : K.action (.single a 1) b = integralCut d σ (i a) (i b)
  degree_eq {a : K.Generator} {x : MonopoleFloer.Field D.Slice} {k : ℤ}
    (hx : (i a).IsRepresentedBy x) (hk : D.HasDegree x k) : K.degree a = k
  level_eq {a : K.Generator} {x : MonopoleFloer.Field D.Slice} {k : ℤ}
    (hx : (i a).IsRepresentedBy x) (hk : D.HasDegree x k) (l : ℤ) :
    K.level a l = κ * D.value x (k - l) + c

/-- The complexes in degrees up to `m` of the datum with further perturbations that are admissible
and smaller than `δ`. -/
def complexes (D : SliceDatum) (κ c : ℝ) (m : ℤ) (N : ℕ) (R : Type*) [CommRing R] (δ : ℝ) :
    Set (LevelComplex N R) :=
  {K | ∃ (q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (hq : IsTame D.isLocalFrameOn D.field q), D.IsSmallChange δ q ∧
    IsAdmissiblePerturbation D.isLocalFrameOn D.field q ∧
    let D' : SliceDatum := upTo { D with perturbation := q, isTame := hq } m
    D'.IsRegular ∧ ∃ (d : D'.OrientationData) (z : D'.Slice) (σ : _) (i : _),
      D'.IsComplex (p := z) d σ κ c K i}

theorem monotone_complexes (D : SliceDatum) (κ c : ℝ) (m : ℤ) (N : ℕ) (R : Type*) [CommRing R] :
    Monotone (D.complexes κ c m N R) := fun _ _ h _ ⟨q, hq, hn, h'⟩ => ⟨q, hq, hn.mono h, h'⟩

end FurtherProofs.MonopoleKnot.SliceDatum
