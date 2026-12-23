/-
Examples of universal coverings with developing maps: the sphere with three punctures, the
annulus and the simply connected surfaces.
-/
import Canon.Lemmas.Teichmuller.AnnulusShear
import Canon.Lemmas.Teichmuller.IdealAnnulus
import Canon.Lemmas.Teichmuller.IdealSquare
import Canon.Lemmas.Teichmuller.ShearHolonomy
import Canon.Lemmas.Teichmuller.SimplyConnectedExamples
import Canon.Lemmas.Teichmuller.SphereShear

/-!
# Universal coverings of the examples

The holonomy representation of shear parameters is read on the universal covering space of the
surface, with the action of its group of covering transformations.  This file provides these
data in the examples.

* The sphere with three punctures is covered by the upper half-plane, the group being the level
  two group `FareySet.Modular.sanov` of integral matrices; the class of a matrix in
  `PSL(2, ℝ)` is `Teichmuller.sanovHolonomy`.
* The annulus with one puncture on each boundary component is covered by a strip of triangles,
  on which the integers act by shifts; the strip is simply connected, and
  `Teichmuller.annulusHolonomy ℓ` sends the shift by `n` to the class of the dilation
  `z ↦ exp (ℓ n) z`.
* A simply connected surface is its own universal covering space, with a trivial group.
-/

open UpperHalfPlane Topology Surface Surface.IdealRealization
open scoped MatrixGroups

namespace Teichmuller

/-! ### The sphere with three punctures -/

open FareySet.Modular (sanov mem_sanov translation translation_mem)
open Hyperbolic.Pleated

/-- An integral matrix acts on the upper half-plane as the same matrix with real entries. -/
theorem sl2_int_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    γ • z = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ • z := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp

/-- The class in `PSL(2, ℝ)` of a matrix of the level two group: the holonomy of the complete
hyperbolic structure of the sphere with three punctures. -/
noncomputable def sanovHolonomy : sanov →* PSL(2, ℝ) :=
  (QuotientGroup.mk' _).comp
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).comp sanov.subtype)

/-- The holonomy of an element of the level two group is the class in `PSL(2, ℝ)` of its matrix with
real entries. -/
theorem sanovHolonomy_apply (γ : sanov) :
    sanovHolonomy γ =
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ : SL(2, ℤ)) : SL(2, ℝ)) :
        PSL(2, ℝ)) :=
  rfl

/-- An element of the level two group acts on the upper half-plane as its matrix with real
entries. -/
theorem sanov_smul_eq (γ : sanov) (z : ℍ) :
    γ • z = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (γ : SL(2, ℤ)) • z :=
  sl2_int_smul_eq (γ : SL(2, ℤ)) z

/-- The translation by `2`, with real entries. -/
theorem map_translation :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) translation :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, 2; 0, 1] := by
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [translation]

/-- The holonomy of the translation by `2`, the class of a parabolic matrix, is not trivial. -/
theorem sanovHolonomy_translation_ne_one :
    sanovHolonomy ⟨translation, translation_mem⟩ ≠ 1 := by
  intro h
  have h' : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) translation : SL(2, ℝ)) :
      PSL(2, ℝ)) = ((1 : SL(2, ℝ)) : PSL(2, ℝ)) := h
  rcases sl2_mk_eq_mk_iff.1 h' with e | e
  · have := congrFun (congrFun (congrArg (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ)) e)
      0) 1
    rw [map_translation] at this
    norm_num at this
  · have := congrFun (congrFun (congrArg (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ)) e)
      0) 1
    rw [map_translation] at this
    norm_num at this

/-- The matrix `z ↦ z / (2 z + 1)`, with real entries. -/
theorem map_parabolicZero :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) parabolicZero :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 2, 1] := by
  rw [Matrix.SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parabolicZero]

/-- The holonomies of the two parabolic generators of the level two group do not commute. -/
theorem sanovHolonomy_not_commute :
    sanovHolonomy ⟨translation, translation_mem⟩ *
        sanovHolonomy ⟨parabolicZero, parabolicZero_mem⟩ ≠
      sanovHolonomy ⟨parabolicZero, parabolicZero_mem⟩ *
        sanovHolonomy ⟨translation, translation_mem⟩ := by
  intro h
  rw [sanovHolonomy_apply, sanovHolonomy_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    at h
  have e : ∀ A B : SL(2, ℝ), (A * B : SL(2, ℝ)) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
    intro A B
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have t00 := congrFun (congrFun map_translation 0) 0
  have t01 := congrFun (congrFun map_translation 0) 1
  have t10 := congrFun (congrFun map_translation 1) 0
  have p00 := congrFun (congrFun map_parabolicZero 0) 0
  have p01 := congrFun (congrFun map_parabolicZero 0) 1
  have p10 := congrFun (congrFun map_parabolicZero 1) 0
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at t00 t01 t10 p00 p01 p10
  rcases sl2_mk_eq_mk_iff.1 h with h' | h'
  · have := congrArg (fun A : SL(2, ℝ) => A 0 0) h'
    simp only [e, t00, t01, t10, p00, p01, p10] at this
    norm_num at this
  · have := congrArg (fun A : SL(2, ℝ) => A 0 0) h'
    simp only [e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, t00, t01, t10, p00, p01,
      p10] at this
    norm_num at this

/-- The dilation `z ↦ exp 2 * z` is not a covering transformation of the upper half-plane over
the sphere with three punctures: it raises the point `i`, a highest point of its orbit under
the level two group. -/
theorem sphereProj_dil_smul_ne :
    (sphereProj : ℍ → IdealRealization sphereSide) (dil 1 • UpperHalfPlane.I) ≠
      (sphereProj : ℍ → IdealRealization sphereSide) UpperHalfPlane.I := by
  intro h
  obtain ⟨γ, hγ⟩ := isQuotientCoveringMap_sphereProjFun.apply_eq_iff_mem_orbit.1 h
  have hI : UpperHalfPlane.I ∈ sphereDomain := by
    constructor <;> simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have h1 := im_smul_le_of_mem hI γ.2
  have h2 : (dil 1 • UpperHalfPlane.I : ℍ).im = Real.exp 2 := by
    rw [← UpperHalfPlane.coe_im, dil_smul_coe, Complex.im_ofReal_mul, UpperHalfPlane.coe_im,
      UpperHalfPlane.I_im]
    norm_num
  have h3 : ((γ : SL(2, ℤ)) • UpperHalfPlane.I : ℍ) = dil 1 • UpperHalfPlane.I := hγ
  rw [h3, h2, UpperHalfPlane.I_im] at h1
  have := Real.add_one_le_exp (2 : ℝ)
  linarith

/-! ### The annulus -/

/-- Numbers on the edges of the annulus that are `1` on the edges `2` and `3` are `1` on the
boundary edges. -/
theorem annulus_eq_one_of_isBoundaryEdge {x : Fin 4 → ℝ} (h2 : x 2 = 1) (h3 : x 3 = 1)
    (e : Fin 4) (he : annulusTriangulation.IsBoundaryEdge e) : x e = 1 := by
  fin_cases e
  · exfalso
    obtain ⟨p, -, huniq⟩ := he
    have a := huniq (0, 1) rfl
    have b := huniq (1, 2) rfl
    exact absurd (a.trans b.symm) (by decide)
  · exfalso
    obtain ⟨p, -, huniq⟩ := he
    have a := huniq (0, 2) rfl
    have b := huniq (1, 0) rfl
    exact absurd (a.trans b.symm) (by decide)
  · exact h2
  · exact h3

/-- The shifts of the strip of triangles form the group of the covering transformations of the
strip over the annulus, written multiplicatively. -/
theorem isQuotientCoveringMap_annulusProj :
    IsQuotientCoveringMap annulusProj (Multiplicative ℤ) :=
  (isAddQuotientCoveringMap_cyclicProj annulusShift Fact.out).toMultiplicative

/-- The homomorphism that sends the shift by `n` of the strip of triangles to the class of the
dilation `z ↦ exp (ℓ n) z`: the holonomy of the hyperbolic structure of the annulus developed
with a core geodesic of length `ℓ`. -/
noncomputable def annulusHolonomy (ℓ : ℝ) : Multiplicative ℤ →* PSL(2, ℝ) :=
  zpowersHom PSL(2, ℝ) ((dil (ℓ / 2) : SL(2, ℝ)) : PSL(2, ℝ))

/-- The holonomy of the shift by `n` of the strip of triangles is the class in `PSL(2, ℝ)` of the
diagonal matrix `dil (ℓ * n / 2)`. -/
theorem annulusHolonomy_apply (ℓ : ℝ) (n : Multiplicative ℤ) :
    annulusHolonomy ℓ n =
      ((dil (ℓ * (Multiplicative.toAdd n : ℤ) / 2) : SL(2, ℝ)) : PSL(2, ℝ)) := by
  rw [annulusHolonomy, zpowersHom_apply, ← QuotientGroup.mk_zpow, dil_zpow]
  congr 2
  ring

/-! ### Simply connected surfaces -/

/-- A space is its own covering space, with a trivial group of covering transformations. -/
theorem isQuotientCoveringMap_id_of_subsingleton {X G : Type*} [TopologicalSpace X] [Group G]
    [Subsingleton G] [MulAction G X] : IsQuotientCoveringMap (id : X → X) G where
  toIsQuotientMap := IsQuotientMap.id
  continuous_const_smul γ := by
    rw [Subsingleton.elim γ 1]
    simpa using continuous_id'
  apply_eq_iff_mem_orbit {a b} := by
    constructor
    · rintro rfl
      exact MulAction.mem_orbit_self _
    · rintro ⟨γ, rfl⟩
      rw [Subsingleton.elim γ 1]
      simp
  disjoint a := ⟨Set.univ, Filter.univ_mem, fun γ _ => Subsingleton.elim γ 1⟩

end Teichmuller
