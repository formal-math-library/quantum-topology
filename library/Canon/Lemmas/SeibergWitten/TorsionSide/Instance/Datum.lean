/-
Regular data of the monopole equations on a manifold with torus ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.TorusEnd
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedFlat
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Basic
import Canon.SeibergWitten.Linearization
import Canon.SeibergWitten.TuraevClass

/-!
# Regular data on a manifold with torus ends

A datum is a positive frame and a field tangent to the tori of the ends, which up to a rotation
about the last field are the coordinate fields of linear coordinates of the ends in which the
periods along the second coordinate are dense, closed one-forms of integral periods which are
constant on the ends, a real class
whose form is that field on the ends, a strength `r`, perturbations and a reference configuration
which is the constant solution on the ends, such that every monopole of every structure is
non-degenerate.  Its zeros are the monopoles
up to conjugation; the class of a zero is half the difference between twice the degree of its
field and a centre.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.endMap`: an end in linear coordinates.
* `SeibergWitten.TorsionSide.TorusManifold.PreData`: data, in a basis of `H`.
* `SeibergWitten.TorsionSide.TorusManifold.Data`: regular data.
* `SeibergWitten.TorsionSide.TorusManifold.Data.Zero`: its monopoles up to conjugation.
* `SeibergWitten.TorsionSide.TorusManifold.Data.relClass`: their classes against a centre.
* `SeibergWitten.TorsionSide.TorusManifold.IsCentre`: the centres with integral differences.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

instance (P : TorusManifold) : MeasurableSpace P.carrier := borel _

instance (P : TorusManifold) : BorelSpace P.carrier := ⟨rfl⟩

instance (P : TorusManifold) : LocallyCompactSpace P.carrier :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) P.carrier

/-- A field of tangent vectors of a manifold with torus ends. -/
abbrev Field (P : TorusManifold) : Type :=
  (x : P.carrier) → TangentSpace (𝓡 3) x

/-- A two-form of a manifold with torus ends, pointwise. -/
abbrev TwoForm (P : TorusManifold) : Type :=
  (x : P.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ

/-- An end read in linear coordinates `A`: after `A` the first two coordinates go once round the
circles in a unit, and the last runs along the end. -/
def endMap (P : TorusManifold) (i : Fin P.numEnds) (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (y : Fin 3 → ℝ) : P.carrier :=
  P.endCollar i (A y)

/-- Data of the monopole equations, in a basis of first homology. -/
structure PreData (P : TorusManifold) {n : ℕ} (b : Basis (Fin n) ℤ P.H) where
  /-- The frame. -/
  frame : Fin 3 → P.Field
  /-- It is a global frame. -/
  isFrame : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ frame univ
  /-- It is positive. -/
  orientation_eq : ∀ x, ((isFrame.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x
  /-- The exhaustion, the coordinate along the ends where it is positive. -/
  exhaustion : P.carrier → ℝ
  /-- It is smooth. -/
  contMDiff_exhaustion : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ exhaustion
  /-- It is positive exactly on the outer halves of the ends. -/
  exhaustion_pos_iff : ∀ x, 0 < exhaustion x ↔ ∃ i p, 0 < p.2 ∧ P.torusEnd i p = x
  /-- There it is their coordinate. -/
  exhaustion_torusEnd : ∀ i p, 0 < p.2 → exhaustion (P.torusEnd i p) = p.2
  /-- The field on the ends. -/
  endField : P.Field
  /-- It is smooth without zeros. -/
  isEndField : IsEndField isFrame endField endField
  /-- The ends are flat up to rotation. -/
  isRotatedFlatRegion : IsRotatedFlatRegion isFrame endField {x | 0 < exhaustion x}
  /-- The coordinates of the ends. -/
  endCoord : Fin P.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)
  /-- They keep the coordinate along the ends. -/
  endCoord_two : ∀ i y, endCoord i y 2 = y 2
  /-- Their coordinate fields are the turned fields. -/
  mfderiv_endMap : ∀ i (y : Fin 3 → ℝ), 0 < y 2 → ∀ k,
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (endCoord i)) y (Pi.single k 1) =
      flatField isFrame endField k (P.endMap i (endCoord i) y)
  /-- The periods along the second coordinate are dense. -/
  dense_periods : ∀ i,
    Dense (range fun k : ℤ × ℤ => (endCoord i).symm ![(k.1 : ℝ), k.2, 0] 1)
  /-- Maps to the circle, one for each coordinate. -/
  circleMap : Fin n → P.carrier → ℂ
  /-- They are smooth. -/
  contMDiff_circleMap : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (circleMap j)
  /-- Their classes are the coordinates. -/
  isWindingHom_circleMap : ∀ j,
    IsWindingHom (circleMap j) ((b.coord j).toAddMonoidHom.comp P.classMap)
  /-- The real class. -/
  periods : Fin n → ℝ
  /-- On the ends its form is the field. -/
  angularForm_eq : ∀ x, 0 < exhaustion x → ∀ i,
    ∑ j, periods j * angularForm (𝓡 3) (circleMap j) x (fun _ => frame i x) =
      direction isFrame endField x i
  /-- On each end their forms are constant and horizontal. -/
  exists_angularForm_eq : ∀ i j, ∃ a : Fin 3 → ℝ, a 2 = 0 ∧
    ∀ (y : Fin 3 → ℝ), 0 < y 2 → ∀ k,
      angularForm (𝓡 3) (circleMap j) (P.endMap i (endCoord i) y)
        (fun _ => flatField isFrame endField k (P.endMap i (endCoord i) y)) = a k
  /-- The strength of the perturbation. -/
  strength : ℝ
  /-- It is positive. -/
  strength_pos : 0 < strength
  /-- The perturbations, one for each field. -/
  form : P.Field → P.TwoForm
  /-- Conjugate fields have one perturbation. -/
  form_conjugate : ∀ p q, IsConjugate isFrame p q → form p.1 = form q.1
  /-- With ends there is only one. -/
  form_eq : P.numEnds ≠ 0 → ∀ u, form u = form endField
  /-- They are smooth. -/
  isSmoothForm_form : ∀ u, IsSmoothForm (𝓡 3) (form u)
  /-- They are closed. -/
  integral_form : ∀ u (w : P.carrier → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ w → HasCompactSupport w →
    ∫ x, ∑ i : Fin 3, frameDeriv frame i w x * form u x ![frame (i + 1) x, frame (i + 2) x]
      ∂frameVolume frame = 0
  /-- Without ends they are in the chamber of the class. -/
  chamber : P.numEnds = 0 → ∀ u, IsEndField isFrame endField u →
    4 * Real.pi * ∑ j, periods j * IsTuraevClass.degree P.orientation isFrame (circleMap j) u <
      ∑ j, periods j * Manifold.integral (𝓡 3) P.orientation
        (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (circleMap j)) (form u))
  /-- Below each bound of the degree against the class there are finitely many. -/
  finite_form : ∀ c : ℝ, (form '' {u | IsEndField isFrame endField u ∧
    ∑ j, periods j * IsTuraevClass.degree P.orientation isFrame (circleMap j) u ≤ c}).Finite
  /-- The reference configuration. -/
  reference : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)
  /-- It is smooth. -/
  contMDiff_reference : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ reference
  /-- On the ends its spinor is constant. -/
  reference_spinor : ∀ x, 0 < exhaustion x →
    (reference x).1 = ((2 * Real.sqrt strength : ℝ) : ℍ[ℝ])
  /-- There it solves the equations. -/
  reference_equation : ∀ x, 0 < exhaustion x →
    seibergWittenAt isFrame endField (form endField) x
      (reference x, fun i => frameDeriv frame i reference x) = 0

/-- Regular data of the monopole equations, in a basis of first homology. -/
structure Data (P : TorusManifold) {n : ℕ} (b : Basis (Fin n) ℤ P.H) extends P.PreData b where
  /-- Every monopole is non-degenerate. -/
  regular : ∀ u f, IsEndField isFrame endField u →
    IsEndMonopole isFrame u (form u) reference f →
      ∀ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) isFrame),
        (∀ᵐ x ∂frameVolume frame,
          linearizationSymbol isFrame u x (f x).1 (f x).2 (J.1 x) = 0) → J = 0

namespace PreData

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- The exhaustion is proper. -/
theorem isCompact_le (R : ℝ) : IsCompact {x | d.exhaustion x ≤ R} := by
  have hK : IsCompact ((⋃ i, P.torusEnd i '' {p | 0 < p.2})ᶜ ∪
      ⋃ i, P.torusEnd i '' (univ ×ˢ Icc 0 R)) :=
    P.isCompact_compl.union (isCompact_iUnion fun i =>
      (isCompact_univ.prod isCompact_Icc).image (P.torusEnd i).continuous)
  refine hK.of_isClosed_subset (isClosed_le d.contMDiff_exhaustion.continuous continuous_const)
    fun x (hx : d.exhaustion x ≤ R) => ?_
  by_cases h : x ∈ ⋃ i, P.torusEnd i '' {p | 0 < p.2}
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    rw [d.exhaustion_torusEnd i p hp] at hx
    exact Or.inr (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, le_of_lt hp, hx⟩, rfl⟩)
  · exact Or.inl h

/-- An end in its coordinates is periodic. -/
theorem endMap_add_period (i : Fin P.numEnds) (k : ℤ × ℤ) (y : Fin 3 → ℝ) :
    P.endMap i (d.endCoord i) (y + (d.endCoord i).symm ![(k.1 : ℝ), k.2, 0]) =
      P.endMap i (d.endCoord i) y := by
  have h : ∀ (n : ℤ) (t : ℝ), Circle.exp (2 * Real.pi * (t + n)) = Circle.exp (2 * Real.pi * t) :=
    fun n t => Circle.exp_eq_exp.2 ⟨n, by ring⟩
  simp [endMap, endCollar, torusCover, h]

/-- On the ends the exhaustion is the last coordinate. -/
theorem exhaustion_endMap (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) :
    d.exhaustion (P.endMap i (d.endCoord i) y) = y 2 :=
  (d.exhaustion_torusEnd i _ (show 0 < d.endCoord i y 2 by rwa [d.endCoord_two])).trans
    (d.endCoord_two i y)

/-- The coordinates cover where the exhaustion is positive. -/
theorem exists_endMap_eq {x : P.carrier} (hx : 0 < d.exhaustion x) :
    ∃ i y, 0 < y 2 ∧ P.endMap i (d.endCoord i) y = x := by
  obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 hx
  obtain ⟨v, rfl⟩ := surjective_torusCover p
  refine ⟨i, (d.endCoord i).symm v, ?_, ?_⟩
  · have h := d.endCoord_two i ((d.endCoord i).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← h]
    exact hp
  · simp [endMap, endCollar]

/-- The field is tangent to the tori. -/
theorem direction_two : ∀ x, 0 < d.exhaustion x → direction d.isFrame d.endField x 2 = 0 :=
  d.isRotatedFlatRegion.direction_two

/-- On the ends the last field is the coordinate field along them. -/
theorem frameDeriv_exhaustion {x : P.carrier} (hx : 0 < d.exhaustion x) (i : Fin 3) :
    frameDeriv d.frame i d.exhaustion x = (Pi.single 2 1 : Fin 3 → ℝ) i := by
  obtain ⟨j, y, hy, rfl⟩ := d.exists_endMap_eq hx
  set n := direction d.isFrame d.endField (P.endMap j (d.endCoord j) y)
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ) d.exhaustion (P.endMap j (d.endCoord j) y)
  have hev : d.exhaustion ∘ P.endMap j (d.endCoord j) =ᶠ[nhds y] fun z => z 2 := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with z hz
    exact d.exhaustion_endMap j hz
  have hΦ : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap j (d.endCoord j)) y := by
    by_contra h
    have h2 := d.mfderiv_endMap j y hy 2
    rw [mfderiv_zero_of_not_mdifferentiableAt h, flatField_two] at h2
    exact (d.isFrame.linearIndependent (mem_univ _)).ne_zero 2 h2.symm
  have hcomp := (mfderiv_comp y (d.contMDiff_exhaustion.mdifferentiableAt (by simp)) hΦ).symm.trans
    (hev.mfderiv_eq.trans (mfderiv_eq_fderiv.trans (hasFDerivAt_apply 2 y).fderiv))
  have hk : ∀ k, D (flatField d.isFrame d.endField k (P.endMap j (d.endCoord j) y)) =
      (Pi.single k 1 : Fin 3 → ℝ) 2 := fun k =>
    (congrArg D (d.mfderiv_endMap j y hy k)).symm.trans
      (DFunLike.congr_fun hcomp (Pi.single k 1 : Fin 3 → ℝ))
  have hlin : ∀ k, ∑ l, axisTurn n k l * D (d.frame l (P.endMap j (d.endCoord j) y)) =
      (Pi.single k 1 : Fin 3 → ℝ) 2 := fun k => by
    rw [← hk k]
    simp only [flatField]
    exact ((map_sum D _ _).trans (Finset.sum_congr rfl fun l _ =>
      (map_smul D _ _).trans (smul_eq_mul _ _))).symm
  have h0 := hlin 0
  have h1 := hlin 1
  have h2 := hlin 2
  have hn : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have := d.isRotatedFlatRegion.sum_direction_sq _ hx
    rw [Fin.sum_univ_three, d.direction_two _ hx] at this
    simpa using this
  simp [axisTurn, Fin.sum_univ_three] at h0 h1 h2
  show D (d.frame i (P.endMap j (d.endCoord j) y)) = _
  fin_cases i <;> simp
  · linear_combination n 0 * h0 - n 1 * h1 - D (d.frame 0 (P.endMap j (d.endCoord j) y)) * hn
  · linear_combination n 1 * h0 + n 0 * h1 - D (d.frame 1 (P.endMap j (d.endCoord j) y)) * hn
  · exact h2

theorem abs_frameDeriv_eq (x : P.carrier) (hx : 0 < d.exhaustion x) (i : Fin 3) :
    |frameDeriv d.frame i d.exhaustion x| = if i = 2 then 1 else 0 := by
  rw [d.frameDeriv_exhaustion hx]
  fin_cases i <;> simp

end PreData

namespace Data

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- The monopoles of the datum up to conjugation. -/
abbrev Zero : Type :=
  EndZero d.isFrame d.endField d.form d.reference

/-- The degree of a field against the coordinate maps. -/
def degree (u : P.Field) (j : Fin n) : ℝ :=
  IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u

/-- The class of a field against a centre. -/
def fieldClass (m : P.H) (u : P.Field) : P.H :=
  ∑ j, round (d.degree u j - (b.coord j m : ℝ) / 2) • b j

/-- The field of a representative of a zero. -/
def zeroField (z : d.Zero) : P.Field :=
  (Quot.out z).1.1

/-- The class of a zero against a centre. -/
def relClass (m : P.H) (z : d.Zero) : P.H :=
  d.fieldClass m (d.zeroField z)

/-- The representative is a monopole of its field. -/
theorem isEndMonopole_out (z : d.Zero) :
    IsEndMonopole d.isFrame (d.zeroField z) (d.form (d.zeroField z)) d.reference
      (Quot.out z).1.2 :=
  (Quot.out z).2.2

/-- Its field is one of the structures. -/
theorem isEndField_zeroField (z : d.Zero) : IsEndField d.isFrame d.endField (d.zeroField z) :=
  (Quot.out z).2.1

end Data

/-- A class is a centre when twice the degree of every field of every datum differs from it by an
even class. -/
def IsCentre (P : TorusManifold) (m : P.H) : Prop :=
  ∀ {n : ℕ} (b : Basis (Fin n) ℤ P.H) (d : P.Data b) (u : P.Field),
    IsEndField d.isFrame d.endField u →
      ∀ j, ∃ k : ℤ, d.degree u j = (b.coord j m : ℝ) / 2 + k

/-- Against a centre the coordinates of the class of a field are exact. -/
theorem IsCentre.coord_fieldClass {P : TorusManifold} {m : P.H} (hm : P.IsCentre m) {n : ℕ}
    {b : Basis (Fin n) ℤ P.H} (d : P.Data b) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) (j : Fin n) :
    (b.coord j (d.fieldClass m u) : ℝ) = d.degree u j - (b.coord j m : ℝ) / 2 := by
  classical
  obtain ⟨k, hk⟩ := hm b d u hu j
  simp [Data.fieldClass, Basis.coord_apply, Finsupp.single_apply, hk]

end SeibergWitten.TorsionSide.TorusManifold

end
