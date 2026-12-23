import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Examples.OrientedTorusDiagram
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.ToriSplitting
import Canon.Other.Proofs.Lemmas.Topology.CircleDegree
import Canon.Other.Proofs.Manifold.Casson.Heegaard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A marking of the genus-one splitting of the three-sphere

The Clifford torus separates the two standard solid tori. Its meridian and longitude mark the
splitting: they cross positively in the coordinates of the standard tube, the meridian is trivial
in the first solid torus and the longitude in the second.

## Main results

* `Canon.CassonHeegaard.GenusOne.marking`, and the values of its words.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff unitInterval commutatorElement

namespace Canon.CassonHeegaard.GenusOne

open Floer.Heegaard.Examples SolidTorus

/-- The first solid torus. -/
def inner : Set SphereThree := range standardTube

/-- The second solid torus. -/
def outer : Set SphereThree := range (planeSwap ∘ standardTube)

theorem isEmbedding_outer : IsEmbedding (planeSwap ∘ standardTube) :=
  planeSwap.isEmbedding.comp isTube_standardTube.isEmbedding

theorem inner_union_outer : inner ∪ outer = univ := by
  rw [inner, outer, ← knotExterior_standardTube, union_comm,
    isTube_standardTube.knotExterior_union_range]

theorem range_boundary : range (standardTube ∘ boundaryMap) = inner ∩ outer := by
  rw [range_comp, inner, outer, ← knotExterior_standardTube, inter_comm,
    isTube_standardTube.knotExterior_inter_range]
  rfl

/-- The surface is a torus, first the longitude and then the meridian. -/
def torusHomeomorph : Circle × Circle ≃ₜ ↥(inner ∩ outer) :=
  ((isTube_standardTube.isEmbedding.comp
    (continuous_boundaryMap.isClosedEmbedding
        boundaryMap_injective).isEmbedding).toHomeomorph).trans
    (Homeomorph.setCongr range_boundary)

/-- The inner coordinates of the first solid torus. -/
def innerHomeomorph : SolidTorus ≃ₜ inner := isTube_standardTube.isEmbedding.toHomeomorph

/-- The inner coordinates of the second solid torus. -/
def outerHomeomorph : SolidTorus ≃ₜ outer := isEmbedding_outer.toHomeomorph

theorem coe_torusHomeomorph (u : Circle × Circle) :
    (torusHomeomorph u : SphereThree) = standardTube (boundaryMap u) := rfl

/-- The base point. -/
def base : ↥(inner ∩ outer) := torusHomeomorph (1, 1)

theorem innerHomeomorph_symm_inclusion (u : Circle × Circle) :
    innerHomeomorph.symm (inclusion inter_subset_left (torusHomeomorph u)) = boundaryMap u := by
  rw [Homeomorph.symm_apply_eq]
  rfl

theorem outerHomeomorph_symm_inclusion (u : Circle × Circle) :
    outerHomeomorph.symm (inclusion inter_subset_right (torusHomeomorph u)) =
      boundaryMap u.swap := by
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext ((planeSwap_standardTube_boundaryMap u.2 u.1).symm)

/-- The longitude of a point of the surface. -/
def longitudeCoord : C(↥(inner ∩ outer), Circle) :=
  ⟨fun x => (torusHomeomorph.symm x).1, by fun_prop⟩

/-- The meridian of a point of the surface. -/
def meridianCoord : C(↥(inner ∩ outer), Circle) :=
  ⟨fun x => (torusHomeomorph.symm x).2, by fun_prop⟩

/-- The circle of the first solid torus. -/
def innerCoord : C(↥inner, Circle) := ⟨fun x => (innerHomeomorph.symm x).1, by fun_prop⟩

/-- The circle of the second solid torus. -/
def outerCoord : C(↥outer, Circle) := ⟨fun x => (outerHomeomorph.symm x).1, by fun_prop⟩

theorem longitudeCoord_base : longitudeCoord base = 1 := by simp [longitudeCoord, base]

theorem meridianCoord_base : meridianCoord base = 1 := by simp [meridianCoord, base]

theorem innerCoord_base : innerCoord (inclusion inter_subset_left base) = 1 := by
  simp [innerCoord, base, innerHomeomorph_symm_inclusion, boundaryMap]

theorem outerCoord_base : outerCoord (inclusion inter_subset_right base) = 1 := by
  simp [outerCoord, base, outerHomeomorph_symm_inclusion, boundaryMap]

/-- The degree of the image of a loop, from a lift. -/
theorem degree_mapOfEq {X : Type*} [TopologicalSpace X] {x : X} (F : C(X, Circle)) (h : F x = 1)
    (p : Path x x) {k : ℤ} (L : C(I, ℝ)) (hL : ∀ s, Circle.exp (L s) = F (p s))
    (hd : L 1 - L 0 = 2 * Real.pi * k) :
    Circle.degreeEquiv (FundamentalGroup.mapOfEq F h (FundamentalGroup.fromPath (.mk p))) =
      Multiplicative.ofAdd k := by
  rw [FundamentalGroup.mapOfEq_apply]
  exact Circle.degreeEquiv_of_lift (p := (p.map F.continuous).cast h.symm h.symm) L hL hd

/-- Loops with homotopic images in two factors of a product are homotopic. -/
theorem eq_of_mapOfEq_eq {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace B] {x : X} {a : A} {b : B} (f : C(X, A)) (k : C(X, B)) (r : C(A × B, X))
    (hr : ∀ y, r (f y, k y) = y) (hf : f x = a) (hk : k x = b) {γ δ : FundamentalGroup X x}
    (h₁ : FundamentalGroup.mapOfEq f hf γ = FundamentalGroup.mapOfEq f hf δ)
    (h₂ : FundamentalGroup.mapOfEq k hk γ = FundamentalGroup.mapOfEq k hk δ) : γ = δ := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
  induction δ using Path.Homotopic.Quotient.ind with
  | mk q =>
  rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at h₁ h₂
  obtain ⟨F⟩ := (Path.Homotopic.Quotient.eq.1 h₁ :
    ((p.map f.continuous).cast hf.symm hf.symm).Homotopic
      ((q.map f.continuous).cast hf.symm hf.symm))
  obtain ⟨G⟩ := (Path.Homotopic.Quotient.eq.1 h₂ :
    ((p.map k.continuous).cast hk.symm hk.symm).Homotopic
      ((q.map k.continuous).cast hk.symm hk.symm))
  have e : x = r (a, b) := by rw [← hf, ← hk, hr]
  refine Path.Homotopic.Quotient.eq.2 ?_
  have hp : ∀ s : Path x x, s =
      ((((s.map f.continuous).cast hf.symm hf.symm).prod
        ((s.map k.continuous).cast hk.symm hk.symm)).map r.continuous).cast e e := fun s =>
    Path.ext (funext fun t => (hr (s t)).symm)
  rw [hp p, hp q]
  exact ⟨((Path.Homotopic.prodHomotopy F G).map r).pathCast e e⟩

/-- The loop once round the meridian. -/
def meridianLoop : Path base base where
  toFun t := torusHomeomorph (1, Circle.exp (2 * Real.pi * (t : ℝ)))
  source' := by simp [base]
  target' := by simp [base]

/-- The longitude. -/
def longitudeLoop : Path base base where
  toFun t := torusHomeomorph (Circle.exp (2 * Real.pi * (t : ℝ)), 1)
  source' := by simp [base]
  target' := by simp [base]

theorem meridianLoop_apply (t : I) :
    meridianLoop t = torusHomeomorph (1, Circle.exp (2 * Real.pi * (t : ℝ))) := rfl

theorem longitudeLoop_apply (t : I) :
    longitudeLoop t = torusHomeomorph (Circle.exp (2 * Real.pi * (t : ℝ)), 1) := rfl

/-- The lift of a loop once round. -/
def onceLift : C(I, ℝ) := ⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩

theorem onceLift_diff : onceLift 1 - onceLift 0 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by simp [onceLift]

/-- The class of the meridian. -/
def meridian : FundamentalGroup ↥(inner ∩ outer) base :=
  FundamentalGroup.fromPath (.mk meridianLoop)

/-- The class of the longitude. -/
def longitude : FundamentalGroup ↥(inner ∩ outer) base :=
  FundamentalGroup.fromPath (.mk longitudeLoop)

/-- The degrees of a class of the surface along the meridian and the longitude. -/
def degrees : FundamentalGroup ↥(inner ∩ outer) base →* Multiplicative ℤ × Multiplicative ℤ :=
  ((Circle.degreeEquiv.toMonoidHom.comp
      (FundamentalGroup.mapOfEq meridianCoord meridianCoord_base)).prod
    (Circle.degreeEquiv.toMonoidHom.comp
      (FundamentalGroup.mapOfEq longitudeCoord longitudeCoord_base)))

theorem degrees_meridian : degrees meridian = (Multiplicative.ofAdd 1, 1) := by
  refine Prod.ext (degree_mapOfEq _ _ _ onceLift (fun s => ?_) onceLift_diff)
    (degree_mapOfEq _ _ _ (k := 0) (ContinuousMap.const I 0) (fun s => ?_) (by simp))
  · simp [onceLift, meridianLoop_apply, meridianCoord]
  · simp [meridianLoop_apply, longitudeCoord]

theorem degrees_longitude : degrees longitude = (1, Multiplicative.ofAdd 1) := by
  refine Prod.ext (degree_mapOfEq _ _ _ (k := 0) (ContinuousMap.const I 0) (fun s => ?_) (by simp))
    (degree_mapOfEq _ _ _ onceLift (fun s => ?_) onceLift_diff)
  · simp [longitudeLoop_apply, meridianCoord]
  · simp [onceLift, longitudeLoop_apply, longitudeCoord]

theorem injective_degrees : Function.Injective degrees := fun _ _ h =>
  eq_of_mapOfEq_eq longitudeCoord meridianCoord ⟨torusHomeomorph, torusHomeomorph.continuous⟩
    (fun y => torusHomeomorph.apply_symm_apply y) longitudeCoord_base meridianCoord_base
    (Circle.degreeEquiv.injective (congrArg Prod.snd h))
    (Circle.degreeEquiv.injective (congrArg Prod.fst h))

/-- Two generators of a free abelian group of rank two are standard generators of the torus. -/
theorem isStandardSurfaceGenerators_of_degrees :
    CharacterVariety.IsStandardSurfaceGenerators (fun _ : Fin 1 => meridian)
      fun _ => longitude := by
  set f := FreeGroup.lift fun p : Fin 1 × Fin 2 =>
    ![(fun _ : Fin 1 => meridian) p.1, (fun _ : Fin 1 => longitude) p.1] p.2 with hf
  let x : FreeGroup (Fin 1 × Fin 2) := FreeGroup.of (0, 0)
  let y : FreeGroup (Fin 1 × Fin 2) := FreeGroup.of (0, 1)
  have hd : ∀ m n : ℤ, degrees (f (x ^ m * y ^ n)) =
      (Multiplicative.ofAdd m, Multiplicative.ofAdd n) := fun m n => by
    have fx : f x = meridian := by simp [hf, x]
    have fy : f y = longitude := by simp [hf, y]
    rw [map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, fx, fy, degrees_meridian,
      degrees_longitude]
    simp [← ofAdd_zsmul]
  have hw : SurfaceWord.orientableWord 1 = ⁅x, y⁆ := by simp [SurfaceWord.orientableWord, x, y]
  have hrel : SurfaceWord.orientableWord 1 ∈ f.ker := by
    refine MonoidHom.mem_ker.2 (injective_degrees ?_)
    rw [hw, map_commutatorElement, map_commutatorElement, map_one]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  refine ⟨fun γ => ⟨x ^ (degrees γ).1.toAdd * y ^ (degrees γ).2.toAdd,
    injective_degrees (by rw [hd]; simp)⟩, le_antisymm (fun z hz => ?_) ?_⟩
  · let π := PresentedGroup.mk {SurfaceWord.orientableWord 1}
    have hc : Commute (π x) (π y) := by
      have := PresentedGroup.one_of_mem (rels := {SurfaceWord.orientableWord 1})
        (Set.mem_singleton _)
      rw [hw, map_commutatorElement] at this
      exact commutatorElement_eq_one_iff_commute.1 this
    have key : ∀ w, ∃ m n : ℤ, π w = π x ^ m * π y ^ n := fun w => by
      induction w using FreeGroup.induction_on with
      | C1 => exact ⟨0, 0, by simp⟩
      | of p =>
        obtain ⟨i, j⟩ := p
        obtain rfl := Subsingleton.elim i 0
        fin_cases j
        · exact ⟨1, 0, by simp [x]⟩
        · exact ⟨0, 1, by simp [y]⟩
      | inv_of p hp =>
        obtain ⟨m, n, e⟩ := hp
        refine ⟨-m, -n, ?_⟩
        rw [map_inv, e, mul_inv_rev, zpow_neg, zpow_neg]
        exact ((hc.zpow_zpow m n).inv_inv).eq.symm
      | mul u v hu hv =>
        obtain ⟨m, n, e⟩ := hu
        obtain ⟨m', n', e'⟩ := hv
        refine ⟨m + m', n + n', ?_⟩
        rw [map_mul, e, e', zpow_add, zpow_add, mul_assoc, ← mul_assoc (π y ^ n),
          ← (hc.zpow_zpow m' n).eq]
        group
    obtain ⟨m, n, e⟩ := key z
    have he : x ^ m * y ^ n * z⁻¹ ∈ Subgroup.normalClosure {SurfaceWord.orientableWord 1} := by
      rw [← PresentedGroup.mk_eq_one_iff]
      show π _ = 1
      simp [e]
    have hle : Subgroup.normalClosure {SurfaceWord.orientableWord 1} ≤ f.ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hrel)
    have h1 := hd m n
    have h2 : f (x ^ m * y ^ n * z⁻¹) = 1 := hle he
    rw [map_mul, map_inv, MonoidHom.mem_ker.1 hz, inv_one, mul_one] at h2
    rw [h2, map_one, Prod.ext_iff] at h1
    obtain ⟨hm, hn⟩ := h1
    simp only [Prod.fst_one, Prod.snd_one, eq_comm (a := (1 : Multiplicative ℤ)),
      ofAdd_eq_one] at hm hn
    simpa [hm, hn] using he
  · exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hrel)

/-! ## The two solid tori -/

/-- A loop round the circle of a solid torus generates, so the degree is an isomorphism. -/
theorem bijective_degree_mapOfEq {X : Type*} [TopologicalSpace X] (e : SolidTorus ≃ₜ X) {x : X}
    (h : (e.symm x).1 = 1) (γ : FundamentalGroup X x)
    (hγ : Circle.degreeEquiv (FundamentalGroup.mapOfEq
      ⟨fun y => (e.symm y).1, by fun_prop⟩ h γ) = Multiplicative.ofAdd 1) :
    Function.Bijective (Circle.degreeEquiv.toMonoidHom.comp
      (FundamentalGroup.mapOfEq (⟨fun y => (e.symm y).1, by fun_prop⟩ : C(X, Circle)) h)) := by
  have : ContractibleSpace ClosedDisc := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    (Metric.nonempty_closedBall.2 zero_le_one)
  refine ⟨fun α β hαβ => eq_of_mapOfEq_eq _ ⟨fun y => (e.symm y).2, by fun_prop⟩
    ⟨e, e.continuous⟩ (fun y => e.apply_symm_apply y) h rfl (Circle.degreeEquiv.injective hαβ)
    (Subsingleton.elim _ _), fun k => ⟨γ ^ k.toAdd, ?_⟩⟩
  rw [map_zpow, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hγ, ← ofAdd_zsmul]
  simp

/-- The free group on one letter as the integers. -/
def freeGroupEquiv : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
  MulEquiv.ofBijective (FreeGroup.lift fun _ => Multiplicative.ofAdd 1) <| by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun k => FreeGroup.of 0 ^ k.toAdd, fun w => ?_, fun k => by simp [← ofAdd_zsmul]⟩
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i => simp [Subsingleton.elim i 0]
    | inv_of i _ => simp [Subsingleton.elim i 0]
    | mul u v hu hv => simp only [map_mul, toAdd_mul, zpow_add, hu, hv]

theorem degree_inner_longitude :
    Circle.degreeEquiv (FundamentalGroup.mapOfEq innerCoord innerCoord_base
      (FundamentalGroup.map ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
        base longitude)) = Multiplicative.ofAdd 1 :=
  degree_mapOfEq _ _ (longitudeLoop.map (continuous_inclusion inter_subset_left)) onceLift
    (fun s => by simp [onceLift, innerCoord, longitudeLoop_apply, innerHomeomorph_symm_inclusion,
      boundaryMap]) onceLift_diff

theorem degree_inner_meridian :
    Circle.degreeEquiv (FundamentalGroup.mapOfEq innerCoord innerCoord_base
      (FundamentalGroup.map ⟨inclusion inter_subset_left, continuous_inclusion inter_subset_left⟩
        base meridian)) = Multiplicative.ofAdd 0 :=
  degree_mapOfEq _ _ (meridianLoop.map (continuous_inclusion inter_subset_left))
    (ContinuousMap.const I 0)
    (fun s => by simp [innerCoord, meridianLoop_apply, innerHomeomorph_symm_inclusion, boundaryMap])
    (by simp)

theorem degree_outer_longitude :
    Circle.degreeEquiv (FundamentalGroup.mapOfEq outerCoord outerCoord_base
      (FundamentalGroup.map
        ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ base longitude)) =
      Multiplicative.ofAdd 0 :=
  degree_mapOfEq _ _ (longitudeLoop.map (continuous_inclusion inter_subset_right))
    (ContinuousMap.const I 0)
    (fun s => by simp [outerCoord, longitudeLoop_apply, outerHomeomorph_symm_inclusion,
        boundaryMap])
    (by simp)

theorem degree_outer_meridian :
    Circle.degreeEquiv (FundamentalGroup.mapOfEq outerCoord outerCoord_base
      (FundamentalGroup.map
        ⟨inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ base meridian)) =
      Multiplicative.ofAdd 1 :=
  degree_mapOfEq _ _ (meridianLoop.map (continuous_inclusion inter_subset_right)) onceLift
    (fun s => by simp [onceLift, outerCoord, meridianLoop_apply, outerHomeomorph_symm_inclusion,
      boundaryMap]) onceLift_diff

/-- The group of the first solid torus is free on the longitude. -/
def freeInner : FreeGroup (Fin 1) ≃* FundamentalGroup ↥inner (inclusion inter_subset_left base) :=
  freeGroupEquiv.trans (MulEquiv.ofBijective _
    (bijective_degree_mapOfEq innerHomeomorph innerCoord_base _ degree_inner_longitude)).symm

/-- The group of the second solid torus is free on the meridian. -/
def freeOuter : FreeGroup (Fin 1) ≃* FundamentalGroup ↥outer (inclusion inter_subset_right base) :=
  freeGroupEquiv.trans (MulEquiv.ofBijective _
    (bijective_degree_mapOfEq outerHomeomorph outerCoord_base _ degree_outer_meridian)).symm

/-! ## The chart at the crossing -/

/-- A contraction of the first two coordinates to `|·| < π / 8`. -/
def squash (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.arctan (v 0) / 4, Real.arctan (v 1) / 4, v 2]

/-- The chart at the crossing. -/
def chart (v : EuclideanSpace ℝ (Fin 3)) : SphereThree := tubeCoord (squash v)

theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  have h : ∀ i, ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => u i := fun i =>
    contDiff_piLp_apply (p := 2)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [squash]
  · exact (Real.contDiff_arctan.comp (h 0)).div_const 4
  · exact (Real.contDiff_arctan.comp (h 1)).div_const 4
  · exact h 2

theorem hasFDerivAt_squash (v : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt squash (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      (Matrix.diagonal ![1 / (1 + v 0 ^ 2) / 4, 1 / (1 + v 1 ^ 2) / 4, 1]))) v := by
  have hp : ∀ i, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 3) => u i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v :=
    fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i <;> simp only [squash]
  · refine (((Real.hasDerivAt_arctan (v 0)).comp_hasFDerivAt v (hp 0)).mul_const
      (4 : ℝ)⁻¹).congr_fderiv ?_
    ext u
    simp [Matrix.mulVec_diagonal]
    ring
  · refine (((Real.hasDerivAt_arctan (v 1)).comp_hasFDerivAt v (hp 1)).mul_const
      (4 : ℝ)⁻¹).congr_fderiv ?_
    ext u
    simp [Matrix.mulVec_diagonal]
    ring
  · refine (hp 2).congr_fderiv ?_
    ext u
    simp [Matrix.mulVec_diagonal]

theorem det_fderiv_squash_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ squash v).toLinearMap := by
  rw [(hasFDerivAt_squash v).fderiv, LinearMap.coe_toContinuousLinearMap, Matrix.toEuclideanLin,
    Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal, Fin.prod_univ_three]
  simp
  positivity

theorem det_fderiv_spaceChart_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < LinearMap.det (fderiv ℝ (tubeSpaceCoord ∘ squash) v).toLinearMap := by
  rw [fderiv_comp v (contDiff_tubeSpaceCoord.differentiable (by simp) _)
    (contDiff_squash.differentiable (by simp) _)]
  show 0 < LinearMap.det ((fderiv ℝ tubeSpaceCoord (squash v)).toLinearMap ∘ₗ
    (fderiv ℝ squash v).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (det_fderiv_tubeSpaceCoord_pos _) (det_fderiv_squash_pos v)

theorem chart_eq : chart = toSphereThree ∘ (tubeSpaceCoord ∘ squash) :=
  funext fun v => (toSphereThree_tubeSpaceCoord (squash v)).symm

theorem eq_of_exp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b) (hab : |a - b| < 2 * Real.pi) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1
    (show Circle.exp (a - b) = 1 by rw [Circle.exp_sub, h, div_self'])
  rw [hm, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h1 : |(m : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
  have : m = 0 := by
    rw [← Int.cast_abs] at h1
    exact abs_eq_zero.1 (by have := abs_nonneg m; exact_mod_cast (show (|m| : ℤ) = 0 by
      have : |m| < 1 := by exact_mod_cast h1
      omega))
  simp [this] at hm
  linarith

theorem abs_squash_lt (v : EuclideanSpace ℝ (Fin 3)) :
    |squash v 0| < 1 / 2 ∧ |squash v 1| < 1 / 2 := by
  have h : ∀ x : ℝ, |Real.arctan x / 4| < 1 / 2 := fun x => by
    have := Real.arctan_lt_pi_div_two x
    have := Real.neg_pi_div_two_lt_arctan x
    have := Real.pi_le_four
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨by simpa [squash] using h (v 0), by simpa [squash] using h (v 1)⟩

theorem injective_chart : Function.Injective chart := fun v w h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (isOpenEmbedding_standardTubeMap.injective h)
  have hn := congrArg (fun z : ℂ => ‖z‖) h2
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp, Real.exp_eq_exp] at hn
  simp only [hn, mul_right_inj' (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'), Circle.coe_inj]
      at h2
  have key : ∀ i : Fin 3, i = 0 ∨ i = 1 → Circle.exp (2 * Real.pi * squash v i) =
      Circle.exp (2 * Real.pi * squash w i) → squash v i = squash w i := fun i hi e => by
    refine mul_left_cancel₀ Real.two_pi_pos.ne' (eq_of_exp_eq e ?_)
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
    refine mul_lt_of_lt_one_right Real.two_pi_pos ?_
    obtain ⟨a0, a1⟩ := abs_squash_lt v
    obtain ⟨b0, b1⟩ := abs_squash_lt w
    rcases hi with rfl | rfl <;> exact (abs_sub _ _).trans_lt (by linarith)
  have e0 := key 0 (Or.inl rfl) h2
  have e1 := key 1 (Or.inr rfl) h1
  simp [squash] at e0 e1 hn
  ext i
  fin_cases i
  · exact e0
  · exact e1
  · exact hn

theorem isOpenEmbedding_chart : IsOpenEmbedding chart := by
  rw [chart_eq]
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (chart_eq ▸ injective_chart)
    (isOpenEmbedding_toSphereThree.isOpenMap.comp ?_)
  · exact isOpenEmbedding_toSphereThree.continuous.comp
      (contDiff_tubeSpaceCoord.continuous.comp contDiff_squash.continuous)
  · have hd := fun v => (contDiff_tubeSpaceCoord.comp contDiff_squash).hasStrictFDerivAt
      (x := v) (by simp)
    exact isOpenMap_of_hasStrictFDerivAt_equiv (f' := fun v =>
      (fderiv ℝ (tubeSpaceCoord ∘ squash) v).toContinuousLinearEquivOfDetNeZero
        (det_fderiv_spaceChart_pos v).ne') fun v => by simpa using hd v

theorem isTopologicallyOrientationPreserving_chart :
    IsTopologicallyOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3)
      chart := by
  have hs : MDifferentiable (𝓡 3) (𝓡 3) squash :=
    (contDiff_squash.differentiable (by simp)).mdifferentiable
  have ht : MDifferentiable (𝓡 3) (𝓡 3) tubeCoord := contMDiff_tubeCoord.mdifferentiable (by simp)
  refine isTopologicallyOrientationPreserving_of_mdifferentiable (ht.comp hs) fun v => ?_
  have e : differential (𝓡 3) (𝓡 3) chart v =
      (differential (𝓡 3) (𝓡 3) tubeCoord (squash v)).comp (fderiv ℝ squash v) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp v (ht _) (hs v)
  rw [e]
  exact ((preservesOrientation_self_iff_det_pos _ _).2 (det_fderiv_squash_pos v)).comp
    (preservesOrientation_differential_tubeCoord (squash v))

theorem chart_mem_inner (v : EuclideanSpace ℝ (Fin 3)) : chart v ∈ inner ↔ v 2 ≤ 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have h := tubeSide_standardTube p
    rw [hp, chart, tubeSide_tubeCoord] at h
    have h' : Real.exp (squash v 2) ^ 2 ≤ 1 := by
      have := (div_nonpos_iff.1 h).resolve_left fun e => by
        have := Real.exp_pos (squash v 2); nlinarith [e.2]
      linarith [this.1]
    have : Real.exp (v 2) ≤ 1 := by
      simpa [squash] using (pow_le_one_iff_of_nonneg (Real.exp_pos _).le two_ne_zero).1 h'
    exact Real.exp_le_one_iff.1 this
  · intro h
    refine ⟨(Circle.exp (2 * Real.pi * squash v 1), ⟨_, mem_closedBall_zero_iff.2 ?_⟩), rfl⟩
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      Real.exp_le_one_iff]
    simpa [squash] using h

theorem chart_mem_outer (v : EuclideanSpace ℝ (Fin 3)) : chart v ∈ outer ↔ 0 ≤ v 2 := by
  constructor
  · rintro ⟨p, hp⟩
    have h := tubeSide_standardTube p
    rw [show standardTube p = planeSwap (chart v) by rw [← hp]; exact
        (planeSwap.symm_apply_apply _).symm,
      tubeSide_planeSwap, chart, tubeSide_tubeCoord, neg_nonpos] at h
    have h' : 1 ≤ Real.exp (squash v 2) ^ 2 := by
      have := (div_nonneg_iff.1 h).resolve_right fun e => by
        have := Real.exp_pos (squash v 2); nlinarith [e.2]
      linarith [this.1]
    have : 1 ≤ Real.exp (v 2) := by
      simpa [squash] using (one_le_pow_iff_of_nonneg (Real.exp_pos _).le two_ne_zero).1 h'
    exact Real.one_le_exp_iff.1 this
  · intro h
    rcases h.lt_or_eq with h | h
    · exact ((eq_univ_iff_forall.1 inner_union_outer) _).resolve_left fun e =>
        absurd ((chart_mem_inner v).1 e) (not_le.2 h)
    · have : chart v = torusHomeomorph (Circle.exp (2 * Real.pi * squash v 1),
          Circle.exp (2 * Real.pi * squash v 0)) := by
        simp [chart, tubeCoord, coe_torusHomeomorph, standardTube, boundaryMap, squash, ← h]
      rw [this]
      exact (torusHomeomorph _).2.2

theorem chart_single (s : ℝ) :
    chart (EuclideanSpace.single 0 s) =
        torusHomeomorph (1, Circle.exp (2 * Real.pi * (Real.arctan s / 4))) ∧
      chart (EuclideanSpace.single 1 s) =
        torusHomeomorph (Circle.exp (2 * Real.pi * (Real.arctan s / 4)), 1) := by
  constructor <;>
    simp [chart, tubeCoord, coe_torusHomeomorph, standardTube, boundaryMap, squash]

theorem injOn_exp_unit :
    InjOn (fun t : I => Circle.exp (2 * Real.pi * (t : ℝ))) {t | t ≠ 1} := by
  intro a ha b hb h
  refine Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne' (eq_of_exp_eq h ?_))
  rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  refine mul_lt_of_lt_one_right Real.two_pi_pos (abs_lt.2 ?_)
  have ha' : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 fun e => ha (Subtype.ext e)
  have hb' : (b : ℝ) < 1 := lt_of_le_of_ne b.2.2 fun e => hb (Subtype.ext e)
  constructor <;> linarith [a.2.1, b.2.1]

theorem exists_arctan_eq {t : ℝ} (ht : |t| < 1 / 8) :
    ∃ s, Real.arctan s / 4 = t ∧ (0 < t → 0 < s) ∧ (t < 0 → s < 0) := by
  have hπ := Real.two_le_pi
  have h1 : -(Real.pi / 2) < 4 * t := by linarith [(abs_lt.1 ht).1]
  have h2 : 4 * t < Real.pi / 2 := by linarith [(abs_lt.1 ht).2]
  refine ⟨Real.tan (4 * t), by rw [Real.arctan_tan h1 h2]; ring, fun h => ?_, fun h => ?_⟩
  · exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) h2
  · exact Real.tan_neg_of_neg_of_pi_div_two_lt (by linarith) h1

/-- The crossing of the meridian and the longitude. -/
theorem crossing : ∃ (φ : EuclideanSpace ℝ (Fin 3) → SphereThree) (p q : Path base base),
    IsOpenEmbedding φ ∧
    IsTopologicallyOrientationPreserving (standardOrientation 3) (ManifoldOrientation.sphere 3) φ ∧
    φ ⁻¹' inner = {v | v 2 ≤ 0} ∧ φ ⁻¹' outer = {v | 0 ≤ v 2} ∧ φ 0 = base ∧
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = meridian ∧
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) = longitude ∧
    InjOn p {t | t ≠ 1} ∧ InjOn q {t | t ≠ 1} ∧ range p ∩ range q = {base} ∧
    ∀ᶠ t : I in 𝓝[≠] 0,
      (∃ s > 0, (p t : SphereThree) = φ (EuclideanSpace.single 0 s)) ∧
      (∃ s < 0, (p (σ t) : SphereThree) = φ (EuclideanSpace.single 0 s)) ∧
      (∃ s > 0, (q t : SphereThree) = φ (EuclideanSpace.single 1 s)) ∧
      (∃ s < 0, (q (σ t) : SphereThree) = φ (EuclideanSpace.single 1 s)) := by
  refine ⟨chart, meridianLoop, longitudeLoop, isOpenEmbedding_chart,
    isTopologicallyOrientationPreserving_chart, Set.ext chart_mem_inner, Set.ext chart_mem_outer,
    ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [show (0 : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 0 by ext i; simp,
      (chart_single 0).1]
    simp [base]
  · intro a ha b hb h
    exact injOn_exp_unit ha hb (Prod.ext_iff.1 (torusHomeomorph.injective h)).2
  · intro a ha b hb h
    exact injOn_exp_unit ha hb (Prod.ext_iff.1 (torusHomeomorph.injective h)).1
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, meridianLoop.source⟩,
      ⟨0, longitudeLoop.source⟩⟩)
    rintro x ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have := torusHomeomorph.injective (hb : torusHomeomorph _ = torusHomeomorph _)
    obtain ⟨-, h2⟩ := Prod.ext_iff.1 this
    show torusHomeomorph _ = torusHomeomorph (1, 1)
    rw [show Circle.exp (2 * Real.pi * (a : ℝ)) = 1 from h2.symm]
  · have hnear : ∀ᶠ t : I in 𝓝[≠] 0, 0 < (t : ℝ) ∧ (t : ℝ) < 1 / 8 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_subtype_val.tendsto' (0 : I) 0 rfl (Iio_mem_nhds
            (by norm_num : (0 : ℝ) < 1 / 8)))]
        with t (ht : t ≠ 0) ht'
      exact ⟨lt_of_le_of_ne t.2.1 fun e => ht (Subtype.ext e.symm), ht'⟩
    filter_upwards [hnear] with t ⟨ht0, ht1⟩
    obtain ⟨s, hs, hs0, -⟩ := exists_arctan_eq (t := t) (by rw [abs_of_pos ht0]; exact ht1)
    obtain ⟨r, hr, -, hr0⟩ := exists_arctan_eq (t := -t)
        (by rw [abs_neg, abs_of_pos ht0]; exact ht1)
    have he : Circle.exp (2 * Real.pi * (σ t : ℝ)) = Circle.exp (2 * Real.pi * -(t : ℝ)) := by
      rw [unitInterval.coe_symm_eq, show 2 * Real.pi * (1 - (t : ℝ)) =
        2 * Real.pi * -(t : ℝ) + 2 * Real.pi by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
    refine ⟨⟨s, hs0 ht0, ?_⟩, ⟨r, hr0 (by linarith), ?_⟩, ⟨s, hs0 ht0, ?_⟩,
      ⟨r, hr0 (by linarith), ?_⟩⟩
    · rw [(chart_single s).1, hs, meridianLoop_apply]
    · rw [(chart_single r).1, hr, meridianLoop_apply, he]
    · rw [(chart_single s).2, hs, longitudeLoop_apply]
    · rw [(chart_single r).2, hr, longitudeLoop_apply, he]

/-- The marking of the genus-one splitting by the meridian and the longitude. -/
def marking : HeegaardMarking (ManifoldOrientation.sphere 3) 1 inner outer where
  splitting := isHeegaardSplitting_standardTori
  base := base
  a := fun _ => meridian
  b := fun _ => longitude
  generators := isStandardSurfaceGenerators_of_degrees
  crossing := fun _ _ => crossing
  freeLeft := freeInner
  freeRight := freeOuter

/-- The meridian dies in the first solid torus and the longitude in the second, and each is the
generator of the other. -/
theorem marking_words :
    marking.leftWord (0, 0) = 1 ∧ marking.leftWord (0, 1) = FreeGroup.of 0 ∧
      marking.rightWord (0, 0) = FreeGroup.of 0 ∧ marking.rightWord (0, 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine freeGroupEquiv.injective ?_
  · exact (freeGroupEquiv.apply_symm_apply _).trans (degree_inner_meridian.trans (by simp))
  · exact (freeGroupEquiv.apply_symm_apply _).trans (degree_inner_longitude.trans
      (by simp [freeGroupEquiv]))
  · exact (freeGroupEquiv.apply_symm_apply _).trans (degree_outer_meridian.trans
      (by simp [freeGroupEquiv]))
  · exact (freeGroupEquiv.apply_symm_apply _).trans (degree_outer_longitude.trans (by simp))

end Canon.CassonHeegaard.GenusOne
