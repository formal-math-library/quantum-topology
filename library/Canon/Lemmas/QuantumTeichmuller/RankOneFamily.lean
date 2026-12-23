/-
Compatible families of representations on a line, from cusp maps.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.QuantumTeichmuller.Shadow.CentralScalar
import Canon.Lemmas.QuantumTeichmuller.Shadow.CuspMapParameters
import Canon.Lemmas.QuantumTorus.Presentation
import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily
import Canon.Lemmas.QuantumTeichmuller.SymmetryAction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Compatible families of representations on a line

At `q = 1` an equivariant injective cusp map gives, on a line, a family of representations of the
Chekhov–Fock algebras that is compatible under the coordinate changes: the generators act by the
shear-bend parameters.  For the sphere with three punctures,
whose group lies in the modular group, the inclusion of the cusps in the sphere at infinity is
such a map, and its parameters along the Farey triangulation are all `1`.

## Main results

* `FareySet.IdealTriangulation.exists_family_of_parameters`: the compatible family on a line with
  given parameters.
* `FareySet.IdealTriangulation.exists_rankOne_family`: the compatible family of a cusp map.
* `FareySet.IdealTriangulation.exists_algHom_map`: the identification of the algebras of a
  triangulation and of its image under a symmetry, at `q = 1`.
* `FareySet.Modular.exists_cuspMap`: the cusp map of a modular curve.
-/

open CentralFractionEval Hyperbolic Skein.QuantumTorus
open scoped MatrixGroups

noncomputable section

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A hom of the algebra at `q = 1` in which all generators act by `1` sends all monomials to
`1`. -/
theorem apply_e_eq_one {B : Type*} [Ring B] [Algebra ℂ B] (T : IdealTriangulation G p cusp ι)
    (ρ : T.InnerChekhovFock ℂ (1 : ℂˣ) →ₐ[ℂ] B)
    (h : ∀ i, ρ (e 1 T.edgeFormInner (Pi.single i 1)) = 1)
    (a : {i : ι // T.IsInnerEdge i} → ℤ) : ρ (e 1 T.edgeFormInner a) = 1 := by
  classical
  have hmul : ∀ a b, e (1 : ℂˣ) T.edgeFormInner a * e 1 T.edgeFormInner b =
      e 1 T.edgeFormInner (a + b) := fun a b => by
    rw [e_mul_e, one_zpow, Units.val_one, one_smul]
  let W : AddSubgroup ({i : ι // T.IsInnerEdge i} → ℤ) :=
    { carrier := {a | ρ (e 1 T.edgeFormInner a) = 1}
      add_mem' := fun {a b} ha hb => by
        show ρ _ = 1
        rw [← hmul, map_mul, show ρ _ = 1 from ha, show ρ _ = 1 from hb, one_mul]
      zero_mem' := by
        show ρ _ = 1
        rw [e_zero, map_one]
      neg_mem' := fun {a} ha => by
        show ρ _ = 1
        have h1 := congrArg ρ (hmul (-a) a)
        rwa [map_mul, show ρ (e 1 T.edgeFormInner a) = 1 from ha, mul_one, neg_add_cancel,
          e_zero, map_one] at h1 }
  have : Fintype {i : ι // T.IsInnerEdge i} := Fintype.ofFinite _
  show a ∈ W
  rw [show a = ∑ i, a i • (Pi.single i (1 : ℤ) : {i : ι // T.IsInnerEdge i} → ℤ) by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]]
  exact W.sum_mem fun i _ => W.zsmul_mem (h i) _

/-- **The family of given parameters.**  Non-zero numbers on the inner edges of all triangulations
that change by the coordinate changes at `q = 1` give a family of representations on `ℂ` in which
each generator acts by its number, any two of them compatible under the coordinate changes. -/
theorem exists_family_of_parameters (T₀ : IdealTriangulation G p cusp ι)
    {X : IdealTriangulation G p cusp ι → ι → ℂ} (hX0 : ∀ T h, T.IsInnerEdge h → X T h ≠ 0)
    (hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
      1 + X T i ≠ 0 ∧ X T' i = (X T i)⁻¹ ∧ ∀ h, T.IsInnerEdge h → h ≠ i →
        X T' h * (1 + (X T i)⁻¹) ^ T.cornerCount i h = X T h * (1 + X T i) ^ T.cornerCount h i)
    (hre : ∀ (T : IdealTriangulation G p cusp ι) (α : Equiv.Perm ι) (h : ι),
      (T.reindex α).IsInnerEdge h → X (T.reindex α) h = X T (α h)) :
    ∃ (Θ : ∀ T T' : IdealTriangulation G p cusp ι,
        T'.InnerFractionAlgebra ℂ (1 : ℂˣ) ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ (1 : ℂˣ))
      (hom : ∀ T : IdealTriangulation G p cusp ι,
        T.InnerChekhovFock ℂ (1 : ℂˣ) →ₐ[ℂ] Module.End ℂ ℂ),
      IsCoordinateChange 1 Θ ∧
      (∀ (T : IdealTriangulation G p cusp ι) (h : ι) (hh : T.IsInnerEdge h),
        hom T (InnerChekhovFock.gen 1 T h hh) = X T h • 1) ∧
      ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (hi : T'.IsInnerEdge i),
        ∃ P Q : T.InnerChekhovFock ℂ (1 : ℂˣ), Q ≠ 0 ∧ IsUnit (hom T Q) ∧
          Θ T T' (T'.innerFractionGen 1 i hi) = toFractionField 1 T.edgeFormInner P *
            (toFractionField 1 T.edgeFormInner Q)⁻¹ ∧
          hom T' (InnerChekhovFock.gen 1 T' i hi) = hom T P * Ring.inverse (hom T Q) := by
  classical
  obtain ⟨Θ, hΘ⟩ := IdealTriangulation.exists_isCoordinateChange G p cusp ι ℂ (1 : ℂˣ)
  have : Fintype {i : ι // T₀.IsInnerEdge i} := Fintype.ofFinite _
  let u : {i : ι // T₀.IsInnerEdge i} → (Module.End ℂ ℂ)ˣ := fun i =>
    Units.map (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom (Units.mk0 _ (hX0 T₀ i.1 i.2))
  obtain ⟨ρ₀, hρ₀⟩ := exists_algHom_single (1 : ℂˣ) T₀.edgeFormInner
    (fun a b => T₀.edgeFormInner_swap a b) u (fun i j => by
      rw [one_zpow, Units.val_one, one_smul]
      exact Algebra.commute_algebraMap_left _ _)
  obtain ⟨hom, -, hgood, hcomp, -⟩ := hΘ.exists_compatible_family (N := 1) (k := ℂ) (V := ℂ)
    (by simp) (by simp) odd_one X hX0 hflip hre T₀ ρ₀ (fun W _ => eq_bot_or_eq_top W)
    (fun h hh => by
      rw [pow_one]
      exact (hρ₀ ⟨h, hh⟩).trans (Algebra.algebraMap_eq_smul_one _))
  refine ⟨Θ, hom, hΘ, fun T h hh => pow_one (hom T _) ▸ (hgood T).2 h hh, fun T T' i hi => ?_⟩
  obtain ⟨P, Q, -, hu, hx, hM⟩ := hcomp T T' (InnerChekhovFock.gen 1 T' i hi)
  have hQ : Q ≠ 0 := fun e => not_isUnit_zero (map_zero (hom T) ▸ e ▸ hu)
  refine ⟨P, Q, hQ, hu, (eq_mul_inv_iff_mul_eq₀ (toFractionField_ne_zero hQ)).2 hx, ?_⟩
  rw [← hM, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]

/-- **The family on a line.**  At `q = 1` an equivariant injective cusp map gives a family of
representations on `ℂ` in which each generator acts by its shear-bend parameter, any two of them
compatible under the coordinate changes. -/
theorem exists_rankOne_family (T₀ : IdealTriangulation G p cusp ι) {z : C → OnePoint ℂ}
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c)) (hinj : Function.Injective z) :
    ∃ (X : IdealTriangulation G p cusp ι → ι → ℂ)
      (Θ : ∀ T T' : IdealTriangulation G p cusp ι,
        T'.InnerFractionAlgebra ℂ (1 : ℂˣ) ≃ₐ[ℂ] T.InnerFractionAlgebra ℂ (1 : ℂˣ))
      (hom : ∀ T : IdealTriangulation G p cusp ι,
        T.InnerChekhovFock ℂ (1 : ℂˣ) →ₐ[ℂ] Module.End ℂ ℂ),
      IsCoordinateChange 1 Θ ∧
      (∀ (T : IdealTriangulation G p cusp ι) (h : ι) (v₁ v₂ v₃ v₄ : C),
        T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
          X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) ∧
      (∀ T h, T.IsInnerEdge h → X T h ≠ 0) ∧
      (∀ (T : IdealTriangulation G p cusp ι) (h : ι) (hh : T.IsInnerEdge h),
        hom T (InnerChekhovFock.gen 1 T h hh) = X T h • 1) ∧
      ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι) (hi : T'.IsInnerEdge i),
        ∃ P Q : T.InnerChekhovFock ℂ (1 : ℂˣ), Q ≠ 0 ∧ IsUnit (hom T Q) ∧
          Θ T T' (T'.innerFractionGen 1 i hi) = toFractionField 1 T.edgeFormInner P *
            (toFractionField 1 T.edgeFormInner Q)⁻¹ ∧
          hom T' (InnerChekhovFock.gen 1 T' i hi) = hom T P * Ring.inverse (hom T Q) := by
  obtain ⟨X, hX, hX0, hflip, hre⟩ :=
    exists_squareRatio_family (p := p) (cusp := cusp) (ι := ι)
      (shearBendRatio_smul_of_equivariant hz) hinj
  obtain ⟨Θ, hom, hΘ, hρ, hc⟩ := exists_family_of_parameters T₀ hX0 hflip hre
  exact ⟨X, Θ, hom, hΘ, hX, hX0, hρ, hc⟩

/-- At `q = 1` an algebra map sends the generators of a triangulation to the generators of its
image under a symmetry of the Farey set. -/
theorem exists_algHom_map (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    ∃ A : T.InnerChekhovFock ℂ (1 : ℂˣ) →ₐ[ℂ] (T.map φ).InnerChekhovFock ℂ (1 : ℂˣ),
      ∀ (i : ι) (hi : T.IsInnerEdge i) (hi' : (T.map φ).IsInnerEdge i),
        A (InnerChekhovFock.gen 1 T i hi) = InnerChekhovFock.gen 1 (T.map φ) i hi' := by
  classical
  have : Fintype {i : ι // T.IsInnerEdge i} := Fintype.ofFinite _
  let u : {i : ι // T.IsInnerEdge i} → ((T.map φ).InnerChekhovFock ℂ (1 : ℂˣ))ˣ := fun i =>
    eUnit 1 (T.map φ).edgeFormInner
      (Pi.single ⟨i.1, (isInnerEdge_smul_iff φ T i.1).2 i.2⟩ 1)
  obtain ⟨A, hA⟩ := exists_algHom_single (1 : ℂˣ) T.edgeFormInner
    (fun a b => T.edgeFormInner_swap a b) u (fun i j => by
      rw [one_zpow, Units.val_one, one_smul]
      change e _ _ _ * e _ _ _ = e _ _ _ * e _ _ _
      rw [e_mul_e, e_mul_e, one_zpow, one_zpow, add_comm])
  exact ⟨A, fun i hi hi' => hA ⟨i, hi⟩⟩

end IdealTriangulation

namespace Modular

/-- **The cusp map of a modular curve.**  For a subgroup of the modular group, the inclusion of
the cusps in the sphere at infinity is injective and equivariant for the inclusion of the group in
`PSL(2, ℂ)`, and sends `∞` to `∞` and the rational cusps to their numbers. -/
theorem exists_cuspMap (Γ : Subgroup SL(2, ℤ)) :
    ∃ (z : Cusp → OnePoint ℂ) (r : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      Function.Injective z ∧ (∀ (g : Γ) c, z (g • c) = pslBoundary (r g) (z c)) ∧
      z infty = OnePoint.infty ∧ (∀ q : ℚ, z (ofRat q) = ((q : ℂ) : OnePoint ℂ)) ∧
      ∀ g : Γ, r g = QuotientGroup.mk
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (g : SL(2, ℤ))) := by
  let z : Cusp → OnePoint ℂ := fun x =>
    WithTop.recTopCoe (C := fun _ => OnePoint ℂ) OnePoint.infty (fun q : ℚ => ((q : ℂ) : OnePoint ℂ))
      x
  have hz1 : z infty = OnePoint.infty := rfl
  have hz2 : ∀ q : ℚ, z (ofRat q) = ((q : ℂ) : OnePoint ℂ) := fun q => rfl
  refine ⟨z, (QuotientGroup.mk' _).comp
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ)).comp Γ.subtype), ?_, ?_, hz1, hz2,
    fun g => rfl⟩
  · intro x y h
    induction x using cusp_cases with
    | hp =>
      induction y using cusp_cases with
      | hp => rfl
      | hv s =>
        rw [hz1, hz2] at h
        exact absurd h (OnePoint.infty_ne_coe _)
    | hv q =>
      induction y using cusp_cases with
      | hp =>
        rw [hz1, hz2] at h
        exact absurd h (OnePoint.coe_ne_infty _)
      | hv s =>
        rw [hz2, hz2] at h
        exact congrArg ofRat (Rat.cast_injective (OnePoint.coe_injective h))
  · rintro ⟨g, hg⟩ c
    have hvec : ∀ a b : ℤ, z (ofVec (a, b)) =
        if (b : ℂ) = 0 then OnePoint.infty else (((a : ℂ) / (b : ℂ) : ℂ) : OnePoint ℂ) := by
      intro a b
      by_cases hb : b = 0
      · rw [ofVec_of_eq_zero (u := (a, b)) hb, hz1, if_pos (Int.cast_eq_zero.2 hb)]
      · rw [ofVec_of_ne_zero (u := (a, b)) hb, hz2, if_neg (Int.cast_ne_zero.2 hb)]
        simp
    rw [Subgroup.mk_smul, smul_def]
    change z (ofVec (act g (vec c))) =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) g) • z c
    simp only [act]
    rw [hvec]
    induction c using cusp_cases with
    | hp =>
      rw [hz1, vec_infty, OnePoint.smul_infty_eq_ite]
      simp
    | hv q =>
      rw [hz2, vec_ofRat, OnePoint.smul_some_eq_ite]
      have hd : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
      have hq : (q : ℂ) * q.den = q.num := by
        rw [Rat.cast_def, div_mul_cancel₀ _ hd]
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
        Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom]
      push_cast
      rw [← hq]
      have hf : (g 1 0 : ℂ) * ((q : ℂ) * q.den) + (g 1 1 : ℂ) * q.den =
          ((g 1 0 : ℂ) * q + g 1 1) * q.den := by ring
      have hg' : (g 0 0 : ℂ) * ((q : ℂ) * q.den) + (g 0 1 : ℂ) * q.den =
          ((g 0 0 : ℂ) * q + g 0 1) * q.den := by ring
      rw [hf, hg']
      simp only [mul_eq_zero, hd, or_false]
      split_ifs
      · rfl
      · rw [mul_div_mul_right _ _ hd]

end Modular

end FareySet

end
