/-
A representation of the polynomial core of the sphere with three punctures at a cube root of unity.
-/
import Canon.Lemmas.FareySet.FareyTriangulation
import Canon.Lemmas.QuantumTeichmuller.SquareShadow

/-!
# The sphere with three punctures at a cube root of unity

The adjacency matrix of the Farey triangulation of the sphere with three punctures vanishes.  At a
primitive cube root of unity `ω` the value `ω ^ 2` at the three generators spreads to a
representation of the polynomial core on a line with shadow the inclusion of the group of the
sphere in `PSL(2, ℂ)`, in which the element of the surface acts by `1` and that of a puncture,
on two edges, by `ω`.

## Main results

* `FareySet.Modular.exists_sphereCore`: the representation.
-/

open CentralFractionEval Hyperbolic Skein.QuantumTorus
open scoped MatrixGroups

noncomputable section

namespace FareySet

open IdealTriangulation

namespace Modular

/-- The inclusion of the cusps in the sphere at infinity has all parameters `1` along the Farey
triangulation of the sphere with three punctures. -/
theorem squareRatio_thricePuncturedSphere_eq_one {z : Cusp → OnePoint ℂ}
    (hzi : z infty = OnePoint.infty) (hzq : ∀ q : ℚ, z (ofRat q) = ((q : ℂ) : OnePoint ℂ))
    {X : ModelTriangulation sanov Cusp (Fin 3) → Fin 3 → ℂ}
    (hX : ∀ T h v₁ v₂ v₃ v₄, T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some h →
      X T h = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)) (i : Fin 3) :
    X thricePuncturedSphere i = 1 := by
  have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hneg : sphereLabel (ofRat (-1)) (ofRat 0) = some 0 ∧
      sphereLabel infty (ofRat (-1)) = some 1 := by
    constructor <;> rw [sphereLabel_eq_some] <;> simp only [vec_infty, vec_ofRat] <;> decide
  have e : ∀ {x y : Cusp} {j}, sphereLabel x y = some j → thricePuncturedSphere.IsEdge s(y, x) :=
    fun h => isEdge_of_sphereLabel ((sphereLabel_symm _ _).trans h)
  rcases key i with rfl | rfl | rfl
  · rw [hX _ _ _ _ _ _ isLiftedSquare_thricePuncturedSphere sphereLabel_zero_one, hzi, hzq, hzq,
      hzq]
    norm_num [shearBendRatio, idealBracket, homogeneousCoord]
  · have hsq : thricePuncturedSphere.IsLiftedSquare (ofRat 0) (ofRat 1) (ofRat 2) infty :=
      ⟨sbtw_ofRat (by norm_num) (by norm_num), (sbtw_infty_ofRat (by norm_num)).cyclic_right,
        isEdge_of_sphereLabel sphereLabel_zero_one, isEdge_of_sphereLabel sphereLabel_one_two,
        e sphereLabel_infty_two, isEdge_of_sphereLabel sphereLabel_infty_zero,
        e sphereLabel_infty_one⟩
    rw [hX _ _ _ _ _ _ hsq ((sphereLabel_symm _ _).trans sphereLabel_infty_one), hzi, hzq, hzq,
      hzq]
    norm_num [shearBendRatio, idealBracket, homogeneousCoord]
  · have hsq : thricePuncturedSphere.IsLiftedSquare (ofRat (-1)) (ofRat 0) (ofRat 1) infty :=
      ⟨sbtw_ofRat (by norm_num) (by norm_num), (sbtw_infty_ofRat (by norm_num)).cyclic_right,
        isEdge_of_sphereLabel hneg.1, isEdge_of_sphereLabel sphereLabel_zero_one,
        e sphereLabel_infty_one, isEdge_of_sphereLabel hneg.2, e sphereLabel_infty_zero⟩
    rw [hX _ _ _ _ _ _ hsq ((sphereLabel_symm _ _).trans sphereLabel_infty_zero), hzi, hzq, hzq,
      hzq]
    norm_num [shearBendRatio, idealBracket, homogeneousCoord]

/-- **The sphere with three punctures at a primitive cube root of unity**: an irreducible
representation of the polynomial core on a line, cubes of whose generators act by the parameters
of the inclusion of the cusps, whose element of the surface acts by `1` along every triangulation
and whose element of the puncture at `∞` acts by `ω` along the Farey triangulation. -/
theorem exists_sphereCore {ω : ℂˣ} (hω : IsPrimitiveRoot (ω : ℂ) 3) :
    ∃ (ρ : CoreRepresentation sanov (modelProj sanov Cusp (Fin 3))
        (modelCusp sanov Cusp (Fin 3)) (Fin 3) ω ℂ)
      (z : Cusp → OnePoint ℂ)
      (r : sanov →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      (∀ g : sanov, r g = QuotientGroup.mk
        (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (g : SL(2, ℤ)))) ∧
      Function.Injective z ∧ (∀ g c, z (g • c) = pslBoundary (r g) (z c)) ∧
      ρ.IsIrreducible ∧
      (∀ T i (hi : T.IsInnerEdge i) v₁ v₂ v₃ v₄, T.IsLiftedSquare v₁ v₂ v₃ v₄ →
        T.label s(v₂, v₄) = some i → ρ.hom T (InnerChekhovFock.gen ω T i hi) ^ 3 =
          shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃) • 1) ∧
      (∀ T, ρ.hom T (T.surfaceElement ω) = 1) ∧
      ρ.hom thricePuncturedSphere (thricePuncturedSphere.cuspElement ω infty) = (ω : ℂ) • 1 := by
  classical
  obtain ⟨z, r, hinj, hz, hzi, hzq, hr⟩ := exists_cuspMap sanov
  have hin : ∀ (T : ModelTriangulation sanov Cusp (Fin 3)) i, T.IsInnerEdge i :=
    fun T i _ _ hab => exists_sbtw_of_ne (T.isEdge_of_label_eq_some hab).ne
  obtain ⟨Θ, hΘ⟩ := IdealTriangulation.exists_isCoordinateChange sanov
    (modelProj sanov Cusp (Fin 3)) (modelCusp sanov Cusp (Fin 3)) (Fin 3) ℂ ω
  obtain ⟨X, hX, hX0, hflip, hre⟩ :=
    exists_squareRatio_family (p := modelProj sanov Cusp (Fin 3))
      (cusp := modelCusp sanov Cusp (Fin 3)) (ι := Fin 3)
      (shearBendRatio_smul_of_equivariant hz) hinj
  have hone := squareRatio_thricePuncturedSphere_eq_one hzi hzq hX
  have h3 : (ω : ℂ) ^ 3 = 1 := hω.pow_eq_one
  have : Fintype {i : Fin 3 // thricePuncturedSphere.IsInnerEdge i} := Fintype.ofFinite _
  let w : (Module.End ℂ ℂ)ˣ := Units.map (algebraMap ℂ (Module.End ℂ ℂ) : ℂ →* _) (ω ^ 2)
  have hform : ∀ a b, thricePuncturedSphere.edgeFormInner a b = 0 := fun a b => by
    simp [edgeFormInner_apply, edgeForm, adjacency_thricePuncturedSphere]
  obtain ⟨ρ₀, hρ₀⟩ := exists_algHom_single ω thricePuncturedSphere.edgeFormInner
    (fun a b => thricePuncturedSphere.edgeFormInner_swap a b) (fun _ => w)
    (fun i j => by simp [hform])
  have hw : (w : Module.End ℂ ℂ) = (ω : ℂ) ^ 2 • 1 := by
    simp [w, Algebra.algebraMap_eq_smul_one, smul_pow]
  have hg : ∀ i hi, ρ₀ (InnerChekhovFock.gen ω thricePuncturedSphere i hi) = (ω : ℂ) ^ 2 • 1 :=
    fun i hi => (hρ₀ ⟨i, hi⟩).trans hw
  have hpow : ∀ i hi, ρ₀ (InnerChekhovFock.gen ω thricePuncturedSphere i hi) ^ 3 =
      X thricePuncturedSphere i • 1 := fun i hi => by
    rw [hg, smul_pow, one_pow, hone, ← pow_mul, pow_mul', h3, one_pow]
  have hsq : IsPrimitiveRoot ((ω : ℂ) ^ 2) 3 := hω.pow_of_coprime 2 (by norm_num)
  obtain ⟨hom, h0, hgood, hcomp, -⟩ := hΘ.exists_compatible_family (N := 3) (k := ℂ)
    (V := ℂ) hsq h3 (by decide) X hX0 hflip hre thricePuncturedSphere ρ₀
    (fun U _ => eq_bot_or_eq_top U) hpow
  refine ⟨⟨hom, Θ, hΘ, fun T T' i hi => ?_⟩, z, r, hr, hinj, hz,
    ⟨inferInstance, fun U _ => eq_bot_or_eq_top U⟩, ?_, fun T => ?_, ?_⟩
  · obtain ⟨a, c, -, hu, hx, hM⟩ := hcomp T T' (InnerChekhovFock.gen ω T' i hi)
    have hc : c ≠ 0 := by
      rintro rfl
      exact not_isUnit_zero (map_zero (hom T) ▸ hu)
    have hc' : toFractionField ω T.edgeFormInner c ≠ 0 := fun e =>
      hc (toFractionField_injective (e.trans (map_zero _).symm))
    refine ⟨a, c, hc, hu, ?_, ?_⟩
    · exact (mul_inv_cancel_right₀ hc' _).symm.trans (congrArg (· * _) hx)
    · rw [← hM, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · intro T i hi v₁ v₂ v₃ v₄ hq hl
    change hom T _ ^ 3 = _
    rw [← hX T i v₁ v₂ v₃ v₄ hq hl]
    exact (hgood T).2 i hi
  · change hom T (e ω T.edgeFormInner 1) = 1
    rw [hΘ.map_one_weight_eq hcomp hin thricePuncturedSphere T, h0]
    have he : e ω thricePuncturedSphere.edgeFormInner 1 =
        InnerChekhovFock.gen ω thricePuncturedSphere 0 (hin _ 0) *
          InnerChekhovFock.gen ω thricePuncturedSphere 1 (hin _ 1) *
          InnerChekhovFock.gen ω thricePuncturedSphere 2 (hin _ 2) := by
      simp only [InnerChekhovFock.gen, e_mul_e, hform, zpow_zero, Units.val_one, one_smul]
      congr 1
      funext ⟨i, hi⟩
      fin_cases i <;> simp
    rw [he, map_mul, map_mul, hg, hg, hg, smul_mul_smul_comm, smul_mul_smul_comm, one_mul,
      one_mul, ← pow_add, ← pow_add, show 2 + 2 + 2 = 3 * 2 from rfl, pow_mul, h3, one_pow,
      one_smul]
  · change hom thricePuncturedSphere _ = _
    have horb : ∀ {x : Cusp}, kind (vec x) ≠ kind (vec infty) →
        x ∉ MulAction.orbit sanov infty := by
      rintro _ h ⟨g, rfl⟩
      exact h (by simp only [Subgroup.smul_def, kind_vec_smul g.2])
    have hk : ∀ x : ℚ, x = 0 ∨ x = 1 → kind (vec (ofRat x)) ≠ kind (vec infty) := by
      rintro x (rfl | rfl) <;> simp only [vec_infty, vec_ofRat] <;> decide
    have he : thricePuncturedSphere.cuspElement ω infty =
        InnerChekhovFock.gen ω thricePuncturedSphere 1 (hin _ 1) *
          InnerChekhovFock.gen ω thricePuncturedSphere 2 (hin _ 2) := by
      simp only [InnerChekhovFock.gen, e_mul_e, hform, zpow_zero, Units.val_one, one_smul,
        cuspElement]
      congr 1
      funext ⟨i, hi⟩
      fin_cases i
      · simp [thricePuncturedSphere.cuspEndCount_eq infty
          ((thricePuncturedSphere_label _ _).trans sphereLabel_zero_one),
          horb (hk 0 (Or.inl rfl)), horb (hk 1 (Or.inr rfl))]
      · simp [thricePuncturedSphere.cuspEndCount_eq infty
          ((thricePuncturedSphere_label _ _).trans sphereLabel_infty_one),
          MulAction.mem_orbit_self, horb (hk 1 (Or.inr rfl))]
      · simp [thricePuncturedSphere.cuspEndCount_eq infty
          ((thricePuncturedSphere_label _ _).trans sphereLabel_infty_zero),
          MulAction.mem_orbit_self, horb (hk 0 (Or.inl rfl))]
    rw [h0, he, map_mul, hg, hg, smul_mul_smul_comm, one_mul, ← pow_add,
      show 2 + 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]

end Modular

end FareySet

end
