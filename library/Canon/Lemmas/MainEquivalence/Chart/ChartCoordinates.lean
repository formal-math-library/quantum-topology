import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.MainEquivalence.Chart.ExponentialChart
import Canon.Lemmas.MainEquivalence.Chart.IsotropyFields
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates

/-!
# Coordinates of charts along exponentials

A chart of the stack of bundles along exponentials has the coordinates of weight zero, on which the
family of bundles with an action depends, and the coefficients of the exponentials. They vanish at
one point, with the given bundle.

## Main definitions

* `SatakeTheory.CoarseFunctor.ExponentialChart.coordinates`: all coordinates.
* `SatakeTheory.CoarseFunctor.ExponentialChart.origin`: the point where they vanish.
* `SatakeTheory.CoarseFunctor.ExponentialChart.toOrigin`: the bundle at this point.

## Main results

* `SatakeTheory.CoarseFunctor.ExponentialChart.isKodairaSpencer_toOrigin`: Kodaira–Spencer classes.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open DerivedGeometry (CoordinateSystem)

universe u

namespace SatakeTheory.CoarseFunctor.ExponentialChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T₀ : TwoChartTorsor H C k} {R : Type u} [CommRing R] [Algebra k R] {d n : ℕ}
  (V : ExponentialChart T₀ R d n)

/-- The coefficients of the exponentials as coordinates over the base. -/
def relativeCoordinates : CoordinateSystem R V.functions (Fin n) :=
  (CoordinateSystem.ofMvPolynomial (.refl (A₁ := MvPolynomial (Fin n) R))).localization
    (Submonoid.powers V.multiplier) V.functions

instance : Algebra.FormallySmooth R V.functions :=
  have : Algebra.FormallySmooth (MvPolynomial (Fin n) R) V.functions :=
    .of_isLocalization (Submonoid.powers V.multiplier)
  .comp R (MvPolynomial (Fin n) R) V.functions

/-- **The coordinates of the chart**: those of weight zero, then the coefficients of the
exponentials. -/
def coordinates : CoordinateSystem k V.functions (Fin (d + n)) :=
  (Spencer.compCoordinates V.base V.relativeCoordinates).reindex finSumFinEquiv

@[simp]
theorem coordinates_coord_castAdd (i : Fin d) :
    V.coordinates.coord (i.castAdd n) = algebraMap R V.functions (V.base.coord i) := by
  rw [coordinates, CoordinateSystem.reindex_coord, finSumFinEquiv_symm_apply_castAdd]
  rfl

@[simp]
theorem coordinates_coord_natAdd (i : Fin n) : V.coordinates.coord (i.natAdd d) = V.x i := by
  rw [coordinates, CoordinateSystem.reindex_coord, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The fields of the first coordinates extend those of the base. -/
theorem deriv_castAdd_algebraMap (i : Fin d) (r : R) : V.coordinates.deriv (i.castAdd n)
    (algebraMap R V.functions r) = algebraMap R V.functions (V.base.deriv i r) := by
  classical
  let D : Derivation k R V.functions := (V.coordinates.deriv (i.castAdd n)).compAlgebraMap R
  let E : Derivation k R V.functions := (Algebra.linearMap R V.functions).compDer (V.base.deriv i)
  have h : D = E := V.base.derivation_ext fun j ↦ by
    change V.coordinates.deriv (i.castAdd n) (algebraMap R V.functions (V.base.coord j)) =
      algebraMap R V.functions (V.base.deriv i (V.base.coord j))
    rw [← coordinates_coord_castAdd, CoordinateSystem.deriv_coord, CoordinateSystem.deriv_coord]
    simp [apply_ite (algebraMap R V.functions)]
  exact Derivation.congr_fun h r

/-- The fields of the other coordinates are constant on the base. -/
theorem deriv_natAdd_algebraMap (i : Fin n) (r : R) :
    V.coordinates.deriv (i.natAdd d) (algebraMap R V.functions r) = 0 := by
  classical
  have h : (V.coordinates.deriv (i.natAdd d)).compAlgebraMap R = 0 :=
    V.base.derivation_ext fun j ↦ by
      change V.coordinates.deriv (i.natAdd d) (algebraMap R V.functions (V.base.coord j)) = 0
      rw [← coordinates_coord_castAdd, CoordinateSystem.deriv_coord, if_neg]
      simp [Fin.ext_iff]
      omega
  exact Derivation.congr_fun h r

/-- The weights of the coordinates. -/
def weights : Fin (d + n) → ℤ := Fin.append 0 V.weight

@[simp]
theorem weights_castAdd (i : Fin d) : V.weights (i.castAdd n) = 0 := Fin.append_left _ _ i

@[simp]
theorem weights_natAdd (i : Fin n) : V.weights (i.natAdd d) = V.weight i := Fin.append_right _ _ i

/-- **The point of the chart** where all coordinates vanish. -/
def origin : V.functions →ₐ[k] k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers V.multiplier)
    (f := V.point.comp ((MvPolynomial.aeval (0 : Fin n → R)).restrictScalars k)) <| by
      rintro ⟨_, m, rfl⟩
      rw [map_pow]
      exact (IsUnit.pow m (V.point_multiplier ▸ isUnit_one))

theorem origin_mk (p : MvPolynomial (Fin n) R) : V.origin
    (algebraMap (MvPolynomial (Fin n) R) V.functions p) = V.point (MvPolynomial.aeval 0 p) :=
  IsLocalization.lift_eq ..

@[simp]
theorem origin_algebraMap (r : R) : V.origin (algebraMap R V.functions r) = V.point r := by
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R) V.functions, origin_mk,
    AlgHom.commutes]
  rfl

@[simp]
theorem origin_x (i : Fin n) : V.origin (V.x i) = 0 := by
  rw [x, origin_mk, MvPolynomial.aeval_X, Pi.zero_apply, map_zero]

/-- The coordinates generate the ideal of the point. -/
theorem ker_origin : RingHom.ker V.origin = Ideal.span (Set.range V.coordinates.coord) := by
  let I := Ideal.span (Set.range V.coordinates.coord)
  have hx (i : Fin n) : V.x i ∈ I := Ideal.subset_span ⟨i.natAdd d, by simp⟩
  have hr (r : R) (h : V.point r = 0) : algebraMap R V.functions r ∈ I := by
    have h : r ∈ Ideal.span (Set.range V.base.coord) := V.ker_point ▸ h
    refine Ideal.span_le (I := I.comap (algebraMap R V.functions)).2 ?_ h
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i.castAdd n, by simp⟩
  have h : (Ideal.Quotient.mk I) = (algebraMap k (V.functions ⧸ I)).comp V.origin.toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers V.multiplier)
      (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_)
    · have h₁ : algebraMap (MvPolynomial (Fin n) R) V.functions (.C r) =
          algebraMap R V.functions r := (IsScalarTower.algebraMap_apply ..).symm
      have h₂ := hr (r - algebraMap k R (V.point r)) (by simp)
      rw [map_sub, ← IsScalarTower.algebraMap_apply k R V.functions] at h₂
      refine (congrArg _ h₁).trans ((Ideal.Quotient.eq.2 h₂).trans ?_)
      exact congrArg (algebraMap k (V.functions ⧸ I))
        ((V.origin_algebraMap r).symm.trans (congrArg V.origin h₁.symm))
    · refine (Ideal.Quotient.eq_zero_iff_mem.2 (hx i)).trans ?_
      exact ((congrArg (algebraMap k (V.functions ⧸ I)) (V.origin_x i)).trans (map_zero _)).symm
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.2 ?_)
  · refine Ideal.Quotient.eq_zero_iff_mem.1 ((DFunLike.congr_fun h f).trans ?_)
    exact (congrArg (algebraMap k (V.functions ⧸ I)) hf).trans (map_zero _)
  · rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
    · rw [coordinates_coord_castAdd]
      exact (V.origin_algebraMap _).trans
        (show V.base.coord i ∈ RingHom.ker V.point from V.ker_point ▸ Ideal.subset_span ⟨i, rfl⟩)
    · rw [coordinates_coord_natAdd]
      exact V.origin_x i

/-- The bundle of the untwisted family at the point. -/
def totalToOrigin : TwoChartTorsor.Hom V.origin V.total T₀ :=
  (V.toTotal.exists_factor (χ := V.origin)
    (AlgHom.ext fun r ↦ (V.origin_algebraMap r).symm) V.toPoint).choose

theorem totalToOrigin_map_toTotal (a : V.family.P) :
    V.totalToOrigin.map (V.toTotal.map a) = V.toPoint.map a :=
  DFunLike.congr_fun (congrArg (fun z ↦ z.2.2) (V.toTotal.exists_factor (χ := V.origin)
    (AlgHom.ext fun r ↦ (V.origin_algebraMap r).symm) V.toPoint).choose_spec) a

theorem origin_fst_eq_zero (p : V.functions × nilpotentDerivations V.total.P)
    (hp : p ∈ List.ofFn fun i ↦ (V.x i, pushNilpotent V.toTotal.homOverlap (V.derivation i))) :
    V.origin p.1 = 0 := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
  exact V.origin_x i

/-- **The bundle at the point** of the chart where all coordinates vanish. -/
def toOrigin : TwoChartTorsor.Hom V.origin V.bundles T₀ :=
  V.totalToOrigin.ofTwist fun a ↦ (map_paramWord V.origin_fst_eq_zero (.zero V.total) a).1

variable {V}

/-- **Kodaira–Spencer classes at the point**: that of a field on the chart is the class of its part
on the base and the sum of the derivations, with the values on their coefficients. -/
theorem isKodairaSpencer_toOrigin {D : Derivation k R R} {D' : Derivation k V.functions V.functions}
    (hD : ∀ r, D' (algebraMap R V.functions r) = algebraMap R V.functions (D r))
    {θ : Module.End k T₀.P} (hθ : IsKodairaSpencer V.toPoint D θ) {η : Fin n → Module.End k T₀.P}
    (hη : ∀ i, η i ∈ verticalDerivations T₀.P)
    (hηV : ∀ i a, V.toPoint.map ((V.derivation i).1 a) = η i (V.toPoint.map a)) :
    IsKodairaSpencer V.toOrigin D' (θ + ∑ i, V.origin (D' (V.x i)) • η i) := by
  obtain ⟨hθ', e₀, e₁, h, he⟩ := isKodairaSpencer_iff.1 hθ
  obtain ⟨e₀', e₁', h', h₀, h₁⟩ := h.exists_extend V.toTotal hD
  obtain ⟨e₁'', h'', hr⟩ := h'.exists_twist (paramExp V.toTotal V.derivation V.x)
  have hv : θ + ∑ i, V.origin (D' (V.x i)) • η i ∈ verticalDerivations T₀.P :=
    add_mem hθ' (sum_mem fun i _ ↦ Submodule.smul_mem _ _ (hη i))
  refine isKodairaSpencer_iff.2 ⟨hv, e₀', e₁'', h'', fun a ↦ ?_⟩
  let q := V.totalToOrigin
  let δ (i : Fin n) : Module.End k V.total.P :=
    (pushNilpotent V.toTotal.homOverlap (V.derivation i)).1
  let ω : Module.End k V.total.P := e₀' - e₁' + ∑ i, paramHom V.total.P (D' (V.x i)) • δ i
  have hω : ω ∈ verticalDerivations V.total.P := add_mem h'.sub_mem (sum_mem fun i _ ↦ by
    have := IsTorsorDerivation.smul (D' (V.x i) ⊗ₜ[k] (1 : C.A))
      (pushNilpotent V.toTotal.homOverlap (V.derivation i)).2.1
    rwa [smul_zero] at this)
  have hqω (b : V.total.P) : q.map (ω b) = q.map (e₀' b - e₁' b) +
      ∑ i, paramHom T₀.P (V.origin (D' (V.x i))) * q.map (δ i b) := by
    have : ω b = e₀' b - e₁' b + ∑ i, paramHom V.total.P (D' (V.x i)) * δ i b := by
      simp [ω, LinearMap.sum_apply]
    rw [this, map_add, map_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_mul]
    exact congrArg (· * _) (q.homOverlap.apply_paramHom _)
  have hq (b : V.total.P) : q.map (ω b) = (θ + ∑ i, V.origin (D' (V.x i)) • η i) (q.map b) := by
    have h₂ := (show IsTorsorDerivation (AffineTorsor.Hom.id V.total.P) 0 ω from hω).postcomp
      (g' := q.homOverlap) (e := q.homOverlap) fun _ ↦ rfl
    have h₃ := (show IsTorsorDerivation (AffineTorsor.Hom.id T₀.P) 0 _ from hv).precomp
      (g := q.homOverlap) (e := q.homOverlap) fun _ ↦ rfl
    rw [LinearMap.comp_zero] at h₂
    rw [LinearMap.zero_comp] at h₃
    refine LinearMap.congr_fun (h₂.ext_of_apply V.toTotal.homOverlap h₃ fun a ↦ ?_) b
    show q.map (ω (V.toTotal.map a)) =
      (θ + ∑ i, V.origin (D' (V.x i)) • η i) (q.map (V.toTotal.map a))
    rw [hqω, h₀, h₁, ← map_sub, V.totalToOrigin_map_toTotal, V.totalToOrigin_map_toTotal, he,
      LinearMap.add_apply, LinearMap.sum_apply]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have h₄ : δ i (V.toTotal.map a) = V.toTotal.map ((V.derivation i).1 a) :=
      pushNilpotent_apply V.toTotal.homOverlap _ a
    rw [h₄, V.totalToOrigin_map_toTotal, hηV, LinearMap.smul_apply, Algebra.smul_def]
    exact congrArg (· * _) (paramHom_algebraMap T₀.P _)
  obtain ⟨b, rfl⟩ := ((paramExp V.toTotal V.derivation V.x).bijective fun _ ↦ rfl).2 a
  obtain ⟨h₂, h₃⟩ := map_paramWord (q := q) V.origin_fst_eq_zero h' b
  have h₄ : q.map (e₁'' ((paramExp V.toTotal V.derivation V.x).toAlgHom b)) = q.map (e₁' b) :=
    (congrArg q.map (hr b)).trans (map_paramWord V.origin_fst_eq_zero h' (e₁' b)).1
  refine (map_sub q.map _ _).trans ?_
  refine (congrArg₂ (· - ·) h₃ h₄).trans (Eq.trans ?_ (congrArg _ h₂.symm))
  rw [← hq, hqω, add_sub_right_comm, ← map_sub, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The classes of the fields of the first coordinates are those on the base. -/
theorem isKodairaSpencer_castAdd {i : Fin d} {θ : Module.End k T₀.P}
    (hθ : IsKodairaSpencer V.toPoint (V.base.deriv i) θ) :
    IsKodairaSpencer V.toOrigin (V.coordinates.deriv (i.castAdd n)) θ := by
  classical
  have h := isKodairaSpencer_toOrigin (V.deriv_castAdd_algebraMap i) hθ
    (fun i ↦ (pushNilpotent V.toPoint.homOverlap (V.derivation i)).2.1)
    fun i a ↦ (pushNilpotent_apply V.toPoint.homOverlap (V.derivation i) a).symm
  rwa [Finset.sum_eq_zero, add_zero] at h
  intro j _
  rw [← coordinates_coord_natAdd, CoordinateSystem.deriv_coord, if_neg, map_zero, zero_smul]
  simp [Fin.ext_iff]
  omega

/-- The classes of the fields of the other coordinates are the derivations that change the
gluing. -/
theorem isKodairaSpencer_natAdd {η : Fin n → Module.End k T₀.P}
    (hη : ∀ i, η i ∈ verticalDerivations T₀.P)
    (hηV : ∀ i a, V.toPoint.map ((V.derivation i).1 a) = η i (V.toPoint.map a)) (i : Fin n) :
    IsKodairaSpencer V.toOrigin (V.coordinates.deriv (i.natAdd d)) (η i) := by
  classical
  have h := isKodairaSpencer_toOrigin (D := 0) (D' := V.coordinates.deriv (i.natAdd d))
    (fun r ↦ by simp [deriv_natAdd_algebraMap]) (isKodairaSpencer_iff.2 ⟨zero_mem _, 0, 0,
      .zero V.family, by simp⟩) hη hηV
  simp only [← coordinates_coord_natAdd, CoordinateSystem.deriv_coord] at h
  simpa using h

end SatakeTheory.CoarseFunctor.ExponentialChart
