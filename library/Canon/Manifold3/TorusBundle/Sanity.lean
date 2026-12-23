/-
Tests for torus bundles over the circle with monodromy in the modular group.
-/
import Canon.Manifold3.TorusBundle
import Canon.Lemmas.Manifold3.MappingTorus.Basic
import Canon.Lemmas.Manifold3.MappingTorus.Smooth
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.TorusBundle.Chirality
import Canon.Lemmas.TorusBundle.FirstHomology
import Canon.Lemmas.TorusBundle.Homeomorphic
import Canon.Lemmas.Manifold3.SphereQuotient
import Canon.Manifold.ModelChange
import Canon.Bordism.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Tests for torus bundles

* The automorphism of the torus: it is covered by the linear map of the plane, it has the
  expected values, it is multiplicative and preserves orientation.
* The gluing: `(x, 1)` is glued to `(A x, 0)`, and this is the only identification in the cylinder.
* Examples: the bundle of the identity is `T² × S¹`; every matrix has a closed oriented manifold
  as its bundle. Non-example: simply connected spaces, among them the 3-sphere.
* Conjugate matrices and inverse matrices have homeomorphic bundles, and the bundle of the
  inverse is the bundle with the opposite orientation.
* The first homology is `ℤ × coker (A - 1)`, with the values `ℤ` and `ℤ × ℤ/2`.
* The orientation and the direction of the gluing matter: for the quarter turn `S` the bundle is
  not `M_S` with the opposite orientation, and not `M_(S⁻¹)`.
-/

namespace Manifold3.TorusBundleSanity

open scoped Manifold ContDiff
open Matrix Matrix.SpecialLinearGroup Real

noncomputable section


/-- The point `(exp (2πis), exp (2πit))` of the torus. -/
def point (v : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp (2 * π * v.1), Circle.exp (2 * π * v.2))

/-- Value. The automorphism of `A` is covered by the linear map of the plane with the matrix
`A` acting on column vectors. -/
theorem torusAutomorphism_point (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (v : ℝ × ℝ) :
    torusAutomorphism A (point v) =
      point (A 0 0 * v.1 + A 0 1 * v.2, A 1 0 * v.1 + A 1 1 * v.2) := by
  have h : ∀ (n : ℤ) (x : ℝ), Circle.exp x ^ n = Circle.exp (n * x) := fun n x => by
    rw [← zsmul_eq_mul, Circle.exp_zsmul]
  change Torus.linMap _ _ _ _ _ = _
  simp only [point, Torus.linMap, h, ← Circle.exp_add, Prod.mk.injEq]
  constructor <;> congr 1 <;> ring

/-- The matrix with rows `(2, 1)` and `(1, 1)`, of trace `3`. -/
def catMap : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![2, 1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- Value. The matrix with rows `(2, 1)` and `(1, 1)` sends `(z, w)` to `(z² w, z w)`. -/
theorem torusAutomorphism_catMap (z w : Circle) :
    torusAutomorphism catMap (z, w) = (z ^ (2 : ℤ) * w, z * w) := by
  change Torus.linMap _ _ _ _ _ = _
  simp [Torus.linMap, catMap]

/-- Property. The automorphisms compose as the matrices multiply. -/
theorem torusAutomorphism_mul (A B : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : Circle × Circle) :
    torusAutomorphism (A * B) x = torusAutomorphism A (torusAutomorphism B x) := by
  change Torus.linMap _ _ _ _ x = Torus.linMap _ _ _ _ (Torus.linMap _ _ _ _ x)
  rw [Torus.linMap_comp]
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

/-- Property. The identity matrix acts as the identity. -/
theorem torusAutomorphism_one (x : Circle × Circle) :
    torusAutomorphism (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) x = x := by
  change Torus.linMap _ _ _ _ x = x
  simpa using congrFun Torus.linMap_one x

/-- The inverse matrix undoes the automorphism. -/
theorem torusAutomorphism_inv_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (x : Circle × Circle) : torusAutomorphism A⁻¹ (torusAutomorphism A x) = x := by
  rw [← torusAutomorphism_mul, inv_mul_cancel, torusAutomorphism_one]

/-- Property. A matrix of determinant one preserves the orientation of the torus. -/
theorem preserves_torusAutomorphism (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Surface.torusOrientation.Preserves Surface.torusOrientation (torusAutomorphism A) := by
  refine Surface.preserves_torusOrientation_linMap ?_
  have h := (Matrix.det_fin_two (A : Matrix (Fin 2) (Fin 2) ℤ)).symm.trans A.det_coe
  omega

/-! ### The gluing -/

/-- The class of a point of `T² × ℝ` in the torus bundle of `A`. -/
abbrev mk (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a : (Circle × Circle) × ℝ) :
    TorusBundle A :=
  MappingTorusB.mk _ a

/-- Value. In `M_A` the point `(x, t + 1)` is `(A x, t)`. -/
theorem mk_add_one (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : Circle × Circle) (t : ℝ) :
    mk A (x, t + 1) = mk A (torusAutomorphism A x, t) := by
  have h := MappingTorusB.mk_apply_add_one (torusAutomorphism A⁻¹).toHomeomorph
    (torusAutomorphism A x) t
  change MappingTorusB.mk (torusAutomorphism A⁻¹).toHomeomorph (x, t + 1) =
    MappingTorusB.mk (torusAutomorphism A⁻¹).toHomeomorph (torusAutomorphism A x, t)
  simpa [torusAutomorphism_inv_apply] using h

/-- Value. The end `(x, 1)` of the cylinder is glued to `(A x, 0)`, and nothing else is glued. -/
theorem mk_eq_mk_iff_of_mem_Icc (A : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    {x y : Circle × Circle} {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    mk A (x, t) = mk A (y, s) ↔ (x = y ∧ t = s) ∨
      (t = 1 ∧ s = 0 ∧ y = torusAutomorphism A x) ∨
      (t = 0 ∧ s = 1 ∧ x = torusAutomorphism A y) := by
  have h := (MappingTorusB.isPresentation_mk (torusAutomorphism A⁻¹).toHomeomorph)
    |>.apply_eq_iff_of_mem_Icc (x := x) (y := y) ht hs
  rw [show mk A (x, t) = mk A (y, s) ↔ _ from h]
  have hA : ∀ u v : Circle × Circle,
      v = (torusAutomorphism A⁻¹).toHomeomorph u ↔ u = torusAutomorphism A v := fun u v => by
    constructor <;> intro huv
    · rw [huv]
      change u = torusAutomorphism A (torusAutomorphism A⁻¹ u)
      rw [← torusAutomorphism_mul, mul_inv_cancel, torusAutomorphism_one]
    · rw [huv]
      exact (torusAutomorphism_inv_apply A v).symm
  simp only [hA]
  tauto

/-- Property. The cylinder `T² × [0, 1]` maps onto `M_A` by a quotient map. -/
theorem isQuotientMap_mk_restrict (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Topology.IsQuotientMap
      (fun a : (Circle × Circle) × Set.Icc (0 : ℝ) 1 => mk A (a.1, (a.2 : ℝ))) :=
  (MappingTorusB.isPresentation_mk _).isQuotientMap_restrict_Icc

/-- Example. The torus bundle of the identity is the three-torus. -/
theorem nonempty_homeomorph_one :
    Nonempty (TorusBundle (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ≃ₜ
      (Circle × Circle) × Circle) := by
  have h := MappingTorusB.isPresentation_prod_circle (Circle × Circle)
  have e : (torusAutomorphism (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹).toHomeomorph =
      Homeomorph.refl (Circle × Circle) := by
    ext1 x
    simpa using torusAutomorphism_one x
  change Nonempty (MappingTorusB (torusAutomorphism
    (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹).toHomeomorph ≃ₜ _)
  rw [e]
  exact ⟨(MappingTorusB.isPresentation_mk _).homeomorph h⟩

/-- Non-example. A simply connected space is no torus bundle. -/
theorem not_homeomorph_of_simplyConnected (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (Y : Type)
    [TopologicalSpace Y] [SimplyConnectedSpace Y] : ¬ Nonempty (TorusBundle A ≃ₜ Y) := by
  rintro ⟨e⟩
  exact (MappingTorusB.isPresentation_mk _).not_simplyConnectedSpace
    (e.toHomotopyEquiv.simplyConnectedSpace)

/-- Property. Conjugate matrices have homeomorphic torus bundles. -/
theorem nonempty_homeomorph_conj (A P : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Nonempty (TorusBundle (P * A * P⁻¹) ≃ₜ TorusBundle A) := by
  have e : (torusAutomorphism (P * A * P⁻¹)⁻¹).toHomeomorph =
      (torusAutomorphism P).toHomeomorph * (torusAutomorphism A⁻¹).toHomeomorph *
        (torusAutomorphism P).toHomeomorph⁻¹ := by
    ext1 x
    have hinv : (torusAutomorphism P).toHomeomorph⁻¹ x = torusAutomorphism P⁻¹ x := by
      apply (torusAutomorphism P).toHomeomorph.injective
      change torusAutomorphism P ((torusAutomorphism P).symm x) = _
      rw [(torusAutomorphism P).apply_symm_apply]
      change x = torusAutomorphism P (torusAutomorphism P⁻¹ x)
      rw [← torusAutomorphism_mul, mul_inv_cancel, torusAutomorphism_one]
    simp only [Homeomorph.mul_apply, hinv]
    change torusAutomorphism (P * A * P⁻¹)⁻¹ x =
      torusAutomorphism P (torusAutomorphism A⁻¹ (torusAutomorphism P⁻¹ x))
    rw [← torusAutomorphism_mul, ← torusAutomorphism_mul]
    congr 2
    group
  change Nonempty (MappingTorusB (torusAutomorphism (P * A * P⁻¹)⁻¹).toHomeomorph ≃ₜ
    MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph)
  rw [e]
  exact ⟨(MappingTorusB.isPresentation_mk _).homeomorph
    ((MappingTorusB.isPresentation_mk _).conj _)⟩

/-- Property. The bundles of a matrix and of its inverse are homeomorphic. -/
theorem nonempty_homeomorph_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Nonempty (TorusBundle A⁻¹ ≃ₜ TorusBundle A) := by
  have e : (torusAutomorphism A⁻¹⁻¹).toHomeomorph =
      (torusAutomorphism A⁻¹).toHomeomorph⁻¹ := by
    ext1 x
    apply (torusAutomorphism A⁻¹).toHomeomorph.injective
    change torusAutomorphism A⁻¹ (torusAutomorphism A⁻¹⁻¹ x) =
      torusAutomorphism A⁻¹ ((torusAutomorphism A⁻¹).symm x)
    rw [(torusAutomorphism A⁻¹).apply_symm_apply, inv_inv, torusAutomorphism_inv_apply]
  change Nonempty (MappingTorusB (torusAutomorphism A⁻¹⁻¹).toHomeomorph ≃ₜ
    MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph)
  rw [e]
  exact ⟨(MappingTorusB.isPresentation_mk _).homeomorph
    (MappingTorusB.isPresentation_mk _).inv⟩

/-- The matrix with rows `(1, 21)` and `(21, 442)`. -/
def steepA : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 21; 21, 442], by norm_num [Matrix.det_fin_two_of]⟩

/-- The matrix with rows `(106, 189)` and `(189, 337)`, of the same trace. -/
def steepB : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![106, 189; 189, 337], by norm_num [Matrix.det_fin_two_of]⟩

/-- Non-example. The space remembers the monodromy beyond its trace: these two are not
homeomorphic. -/
theorem not_homeomorph_steep : ¬ Nonempty (TorusBundle steepA ≃ₜ TorusBundle steepB) := by
  have h := _root_.TorusBundle.not_homeomorph_series 0
  rw [zero_add, pow_one, pow_one] at h
  exact h

/-- Property. The torus bundle is compact. -/
theorem compactSpace_torusBundle (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    CompactSpace (TorusBundle A) :=
  (MappingTorusB.isPresentation_mk (torusAutomorphism A⁻¹).toHomeomorph).compactSpace

/-- Property. The first homology, the abelianized fundamental group, of `M_A` is
`ℤ × coker (A - 1)`. -/
theorem firstHomology (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : TorusBundle A) :
    Nonempty (Abelianization (FundamentalGroup (TorusBundle A) x) ≃*
      Multiplicative (ℤ × ((Fin 2 → ℤ) ⧸
        ((A : Matrix (Fin 2) (Fin 2) ℤ) - 1).mulVecLin.toAddMonoidHom.range))) := by
  obtain ⟨e⟩ := _root_.TorusBundle.nonempty_abelianization_fundamentalGroup
    _root_.TorusBundle.isOpenQuotientMap_torusProj _root_.TorusBundle.torusProj_eq_iff
    (_root_.TorusBundle.torusAutomorphism_torusProj A⁻¹)
    (MappingTorusB.isPresentation_mk (torusAutomorphism A⁻¹).toHomeomorph) x
  rw [_root_.TorusBundle.monodromyDefect_inv] at e
  exact ⟨e⟩

/-- Value. The bundle of the matrix with rows `(2, 1)` and `(1, 1)` has first homology `ℤ`. -/
theorem firstHomology_catMap (x : TorusBundle catMap) :
    Nonempty (Abelianization (FundamentalGroup (TorusBundle catMap) x) ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := firstHomology catMap x
  have : Subsingleton ((Fin 2 → ℤ) ⧸
      ((catMap : Matrix (Fin 2) (Fin 2) ℤ) - 1).mulVecLin.toAddMonoidHom.range) := by
    refine ⟨fun a b => ?_⟩
    induction a using QuotientAddGroup.induction_on with | H a => ?_
    induction b using QuotientAddGroup.induction_on with | H b => ?_
    rw [QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨![(a - b) 1, (a - b) 0 - (a - b) 1], funext fun i => ?_⟩
    fin_cases i <;> simp [catMap]
    ring
  let u := uniqueOfSubsingleton (0 : (Fin 2 → ℤ) ⧸
    ((catMap : Matrix (Fin 2) (Fin 2) ℤ) - 1).mulVecLin.toAddMonoidHom.range)
  exact ⟨e.trans AddEquiv.prodUnique.toMultiplicative⟩

/-- The matrix with rows `(3, 1)` and `(2, 1)`, of trace `4`. -/
def fourTrace : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![3, 1; 2, 1], by norm_num [Matrix.det_fin_two_of]⟩

/-- Value. The bundle of the matrix with rows `(3, 1)` and `(2, 1)` has first homology
`ℤ × ℤ/2`, the torsion having the order `|det (A - 1)| = 2`. -/
theorem firstHomology_fourTrace (x : TorusBundle fourTrace) :
    Nonempty (Abelianization (FundamentalGroup (TorusBundle fourTrace) x) ≃*
      Multiplicative (ℤ × ZMod 2)) := by
  obtain ⟨e⟩ := firstHomology fourTrace x
  let ψ : (Fin 2 → ℤ) →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ => ℤ) 1)
  have hψ : Function.Surjective ψ := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨fun _ => n, rfl⟩
  have hker : ((fourTrace : Matrix (Fin 2) (Fin 2) ℤ) - 1).mulVecLin.toAddMonoidHom.range =
      ψ.ker := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      simp [ψ, fourTrace, Matrix.vecHead, Matrix.vecTail, show (2 : ZMod 2) = 0 from rfl]
    · intro hv
      obtain ⟨c, hc⟩ : (2 : ℤ) ∣ v 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 1) 2).1 hv
      refine ⟨![c, v 0 - 2 * c], funext fun i => ?_⟩
      fin_cases i <;> simp [fourTrace, hc] <;> ring
  exact ⟨e.trans ((AddEquiv.refl ℤ).prodCongr ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ))).toMultiplicative⟩

/-! ### Oriented torus bundles -/

section Oriented

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {A : Matrix.SpecialLinearGroup (Fin 2) ℤ} {o : Manifold.Orientation I M}
  {q : (Circle × Circle) × ℝ → M}

/-- Property. A projection onto `M_A` sends `(x, t + 1)` and `(A x, t)` to the same point. -/
theorem map_add_one (h : IsTorusBundleMap A o q) (x : Circle × Circle) (t : ℝ) :
    q (x, t + 1) = q (torusAutomorphism A x, t) := by
  have h' := h.isPresentation.apply_apply_add_one (torusAutomorphism A x) t
  simpa [torusAutomorphism_inv_apply] using h'

/-- Property. A projection carries the product orientation, torus first, to the orientation. -/
theorem map_preserves (h : IsTorusBundleMap A o q) :
    (Surface.torusOrientation.prod realLine).Preserves o q :=
  h.2.2

/-- Property. An oriented torus bundle has the space `TorusBundle A` underneath and is compact. -/
theorem homeomorph_and_compact (h : IsTorusBundle A o) :
    Nonempty (TorusBundle A ≃ₜ M) ∧ CompactSpace M := by
  obtain ⟨q, hq⟩ := h
  exact ⟨⟨(MappingTorusB.isPresentation_mk _).homeomorph hq.isPresentation⟩, hq.compactSpace⟩

/-- Property. An oriented torus bundle has first homology `ℤ × coker (A - 1)`. -/
theorem firstHomology_of_isTorusBundle (h : IsTorusBundle A o) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ℤ × ((Fin 2 → ℤ) ⧸
        ((A : Matrix (Fin 2) (Fin 2) ℤ) - 1).mulVecLin.toAddMonoidHom.range))) := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨e⟩ := _root_.TorusBundle.nonempty_abelianization_fundamentalGroup
    _root_.TorusBundle.isOpenQuotientMap_torusProj _root_.TorusBundle.torusProj_eq_iff
    (_root_.TorusBundle.torusAutomorphism_torusProj A⁻¹) hq.isPresentation x
  rw [_root_.TorusBundle.monodromyDefect_inv] at e
  exact ⟨e⟩

/-- Convention. The bundle of the inverse matrix is the bundle with the opposite orientation. -/
theorem inv_neg (h : IsTorusBundle A o) : IsTorusBundle A⁻¹ (-o) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨fun a => q (a.1, -a.2), ?_⟩
  have e : torusAutomorphism A⁻¹⁻¹ = (torusAutomorphism A⁻¹).symm := by
    ext1 x
    apply (torusAutomorphism A⁻¹).injective
    change torusAutomorphism A⁻¹ (torusAutomorphism A⁻¹⁻¹ x) =
      torusAutomorphism A⁻¹ ((torusAutomorphism A⁻¹).symm x)
    rw [(torusAutomorphism A⁻¹).apply_symm_apply, inv_inv, torusAutomorphism_inv_apply]
  unfold IsTorusBundleMap
  rw [e]
  exact hq.symm

end Oriented

/-- Example. Every matrix, in particular every hyperbolic one, has a closed oriented 3-manifold
as its torus bundle. -/
theorem exists_closedOrientedManifold (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ M : BordismB.ClosedOrientedManifold 3, IsTorusBundle A M.orientation := by
  have hrank : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  let L : ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq hrank
  let ψ : OpenPartialHomeomorph
      (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) ℝ)
      (EuclideanSpace ℝ (Fin 3)) := L.toHomeomorph.toOpenPartialHomeomorph
  have hψ : ContMDiffOn (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ψ ψ.source :=
    Manifold.contMDiffOn_of_model_eq (Φ := L) (U := Set.univ) L.continuous.continuousOn
      L.contDiff.contDiffOn (Set.subset_univ _) fun _ _ => rfl
  have hψ' : ContMDiffOn (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ ψ.symm ψ.target :=
    Manifold.contMDiffOn_of_model_eq (Φ := L.symm) (U := Set.univ)
      L.symm.continuous.continuousOn L.symm.contDiff.contDiffOn (Set.subset_univ _)
      fun _ _ => rfl
  have h : ∀ x : MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph,
      chartAt (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) ℝ) x x ∈
        ψ.source := fun _ => Set.mem_univ _
  have hM : IsManifold (𝓡 3) ∞ (Manifold.ModelChange ψ (MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph) h) :=
    Manifold.ModelChange.isManifold _ (𝓡 3) hψ hψ' _ h
  let d := Manifold.ModelChange.diffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) hψ hψ'
    (MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph) h
  let f := torusAutomorphism A⁻¹
  let q : (Circle × Circle) × ℝ → Manifold.ModelChange ψ (MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph) h :=
    d ∘ MappingTorusB.mk f.toHomeomorph
  have hp : MappingTorusB.IsPresentation f.toHomeomorph q :=
    (MappingTorusB.isPresentation_mk f.toHomeomorph).homeomorph_comp d.toHomeomorph
  have hloc : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q := fun a =>
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := Manifold.ModelChange ψ (MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph) h)
      (MappingTorusB.isLocalDiffeomorph_mk f a)
      (d.isLocalDiffeomorph (MappingTorusB.mk f.toHomeomorph a))
  have hor : ∃! o : Manifold.Orientation (𝓡 3) (Manifold.ModelChange ψ (MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph) h),
      (Surface.torusOrientation.prod realLine).Preserves o q := by
    refine Manifold.Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
      hloc hp.surjective fun a b hab => ?_
    obtain ⟨n, rfl⟩ := hp.apply_eq_iff.1 hab
    exact ⟨MappingTorusB.shift f.toHomeomorph n, rfl,
      Filter.Eventually.of_forall fun z => hp.apply_shift n z,
      ((MappingTorusB.contMDiff_shift f n) a).mdifferentiableAt (by simp),
      MappingTorusB.preserves_shift (preserves_torusAutomorphism A⁻¹) _ n a⟩
  obtain ⟨o, ho, -⟩ := hor
  exact ⟨{ carrier := Manifold.ModelChange ψ (MappingTorusB (torusAutomorphism A⁻¹).toHomeomorph) h
           orientation := o },
    q, isMappingTorusMap_iff.2 ⟨hp, hloc, ho⟩⟩

/-- The turning map `t ↦ exp (2πit)` carries the standard orientation of the line to the
counterclockwise orientation of the circle. -/
theorem preserves_exp_two_pi (t : ℝ) :
    realLine.PreservesAt Surface.circleOrientation (fun s : ℝ => Circle.exp (2 * π * s)) t :=
  Manifold.Orientation.PreservesAt.comp (g := Circle.exp) (f := fun s : ℝ => 2 * π * s)
    (Surface.preserves_circleExp (2 * π * t))
    (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos
      (by simpa using (hasDerivAt_id t).const_mul (2 * π)) (by positivity) _)
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
    ((differentiableAt_id.const_mul (2 * π)).mdifferentiableAt)

/-- The torus and the circle as a three-manifold, with its projection from `T² × ℝ`. -/
def threeTorusMap (a : (Circle × Circle) × ℝ) : (Circle × Circle) × Circle :=
  (a.1, Circle.exp (2 * π * a.2))

/-- Example, computed. The three-torus, with the product of the standard orientations, is the
bundle of the identity, as `IsTorusBundle` says, through `(x, t) ↦ (x, exp (2πit))`; with the
opposite orientation this map is no such projection. -/
theorem threeTorus_isTorusBundleMap :
    IsTorusBundle (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (Surface.torusOrientation.prod Surface.circleOrientation) ∧
    IsTorusBundleMap (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (Surface.torusOrientation.prod Surface.circleOrientation) threeTorusMap ∧
    ¬ IsTorusBundleMap (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (-(Surface.torusOrientation.prod Surface.circleOrientation)) threeTorusMap := by
  have e : (torusAutomorphism (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)⁻¹) =
      Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞ := by
    ext1 x
    simpa using torusAutomorphism_one x
  have hor : (Surface.torusOrientation.prod realLine).Preserves
      (Surface.torusOrientation.prod Surface.circleOrientation) threeTorusMap := fun a =>
    Manifold.Orientation.PreservesAt.prodMap (f := id) (g := fun s : ℝ => Circle.exp (2 * π * s))
      (Manifold.Orientation.preservesAt_id _ _) (preserves_exp_two_pi a.2) mdifferentiableAt_id
      (((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero).comp _
        ((differentiableAt_id.const_mul (2 * π)).mdifferentiableAt))
  have hmap : IsTorusBundleMap (1 : Matrix.SpecialLinearGroup (Fin 2) ℤ)
      (Surface.torusOrientation.prod Surface.circleOrientation) threeTorusMap := by
    refine isMappingTorusMap_iff.2 ⟨?_, ?_, hor⟩
    · rw [e]
      exact MappingTorusB.isPresentation_prod_circle (Circle × Circle)
    · exact (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞).isLocalDiffeomorph.prodMap
        (Manifold.isLocalDiffeomorph_circleExp_mul (by positivity))
  exact ⟨⟨_, hmap⟩, hmap,
    fun h => (hor (((1 : Circle), (1 : Circle)), 0)).not_neg (map_preserves h _)⟩

/-- The quarter turn, the matrix with rows `(0, -1)` and `(1, 0)`. -/
def quarterTurn : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![0, -1; 1, 0], by norm_num [Matrix.det_fin_two_of]⟩

/-- The inverse of the quarter turn has the rows `(0, 1)` and `(-1, 0)`. -/
theorem coe_quarterTurn_inv :
    ((quarterTurn⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, 1; -1, 0] := by
  change Matrix.adjugate !![0, -1; 1, 0] = _
  rw [Matrix.adjugate_fin_two]
  decide

/-- Property. The orientation of `M_S`, for the quarter turn `S`, is not that of `M_S` with the
orientation reversed: the bundle is chiral. -/
theorem not_isTorusBundle_quarterTurn_neg {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    (h : IsTorusBundle quarterTurn o) :
    ¬ IsTorusBundle quarterTurn (-o) ∧ ¬ IsTorusBundle quarterTurn⁻¹ o := by
  obtain ⟨q, hq⟩ := h
  have key : ¬ IsTorusBundle quarterTurn (-o) := fun ⟨q', hq'⟩ =>
    _root_.TorusBundle.not_isMappingTorusMap_neg coe_quarterTurn_inv
      (_root_.TorusBundle.torusAutomorphism_torusProj quarterTurn⁻¹) hq hq'
  refine ⟨key, fun h' => key ?_⟩
  simpa using inv_neg h'

/-- Value, fixing both conventions. When the quotient map onto the mapping torus of the
automorphism of `S⁻¹` carries torus times line, torus first, to `o`, the space with `o` is `M_S`;
it is neither `M_S` with the opposite orientation nor `M_(S⁻¹)`. -/
theorem exists_isTorusBundle_quarterTurn :
    ∃ o : Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (MappingTorusB (torusAutomorphism quarterTurn⁻¹).toHomeomorph),
      (Surface.torusOrientation.prod realLine).Preserves o
          (MappingTorusB.mk (torusAutomorphism quarterTurn⁻¹).toHomeomorph) ∧
        IsTorusBundle quarterTurn o ∧ ¬ IsTorusBundle quarterTurn (-o) ∧
        ¬ IsTorusBundle quarterTurn⁻¹ o := by
  obtain ⟨o, ho, -⟩ := MappingTorusB.existsUnique_orientation Surface.torusOrientation
    (torusAutomorphism quarterTurn⁻¹) (preserves_torusAutomorphism quarterTurn⁻¹) _
  have h : IsTorusBundle quarterTurn o :=
    ⟨_, isMappingTorusMap_iff.2
      ⟨MappingTorusB.isPresentation_mk _, MappingTorusB.isLocalDiffeomorph_mk _, ho⟩⟩
  exact ⟨o, ho, h, not_isTorusBundle_quarterTurn_neg h⟩

/-- Example. A closed oriented 3-manifold can be a torus bundle of one monodromy with one of its
orientations only. -/
theorem exists_closedOrientedManifold_chiral :
    ∃ M : BordismB.ClosedOrientedManifold 3,
      IsTorusBundle quarterTurn M.orientation ∧ ¬ IsTorusBundle quarterTurn (-M.orientation) :=
  let ⟨M, hM⟩ := exists_closedOrientedManifold quarterTurn
  ⟨M, hM, (not_isTorusBundle_quarterTurn_neg hM).1⟩

/-- Non-example. A simply connected oriented manifold, the 3-sphere for one, is no torus bundle,
whatever the matrix. -/
theorem not_isTorusBundle_of_simplyConnected {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SimplyConnectedSpace M]
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (o : Manifold.Orientation I M) :
    ¬ IsTorusBundle A o := fun h =>
  not_homeomorph_of_simplyConnected A M (homeomorph_and_compact h).1

/-- Non-example. The 3-sphere is no torus bundle. -/
theorem not_homeomorph_sphere (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ¬ Nonempty (TorusBundle A ≃ₜ Metric.sphere (0 : Quaternion ℝ) 1) :=
  have := Quaternion.simplyConnectedSpace_sphere
  not_homeomorph_of_simplyConnected A _

end

end Manifold3.TorusBundleSanity
