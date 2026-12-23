/-
The flat unit of a semisimple theory determines the translation.
-/
import Canon.Lemmas.FurtherNotions.GiventalAction.Projectors
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Classification
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Proofs.Classification
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly

/-!
# The flat unit determines the translation

A semisimple theory with flat unit `1` arises from its part of degree zero by exactly one
`R`-matrix and one translation `T(z)`, and `T(z) = z(1 - R⁻¹(z)1)`.

Route: a linear term of `T` would scale the projectors; the first difference of two such pairs is
seen on the smooth curves with two points.

## Main results

* `RMatrix.exists_isRMatrixAction_iff`: the `R`-matrix and the translation of a theory.
-/

open Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon FurtherTheory.Translation FurtherNotions.GiventalAction

noncomputable section

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

namespace StableMappingClass.Recon

/-- The form `ω_{g,3}` of a semisimple theory is nondegenerate. -/
theorem eq_zero_of_tqftValue_snoc {F : UnitalCohFT M V} (f : Frame F) (g : ℕ) {u : V}
    (h : ∀ v w, f.tqftValue g (Fin.snoc ![v, w] u) = 0) : u = 0 := by
  refine f.coord.injective (funext fun a => ?_)
  have h' := h (f.basis a) (f.basis a)
  simp only [Frame.tqftValue, Fin.prod_univ_castSucc (n := 2), Fin.snoc_castSucc, Fin.snoc_last,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, f.coord_basis, ite_mul, one_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
  rw [map_zero, Pi.zero_apply]
  exact (mul_eq_zero.1 h').resolve_left (zpow_ne_zero _ (f.theta_ne_zero a))

/-- **A semisimple theory determines the `R`-matrix and the translation** by which it arises from
its part of degree zero, if the translation starts in degree two. -/
theorem rMatrix_translation_unique (F : UnitalCohFT M V) (hF : F.IsSemisimple)
    {R R' : RMatrix F.pairing} {T T' : ℕ → V} (hT : ∀ j < 2, T j = 0) (hT' : ∀ j < 2, T' j = 0)
    {Θ Θ' : M.ClassFamily V}
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)))
    (hΘ' : M.IsTranslation T' (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
    (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F.omega g n))) :
    R = R' ∧ T = T' := by
  have hM := F.isDeligneMumford
  have H := intersectionFacts_of_isDeligneMumford hM
  have hfree : HasFreeClasses M := hasFreeClasses_of_gluingCalculus
    (fun _ => forgetFacts_of_isDeligneMumford) (fun _ => gluingBaseChange_of_isDeligneMumford)
    (fun _ => gluingCalculus_of_isDeligneMumford) M hM
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hF
  suffices h : ∀ k, R.invCoeff k = R'.invCoeff k ∧ T (k + 1) = T' (k + 1) from
    ⟨rMatrix_ext_invCoeff fun k => (h k).1, funext fun k => by
      rcases k with _ | k
      · rw [hT 0 two_pos, hT' 0 two_pos]
      · exact (h k).2⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨by rw [invCoeff_zero, invCoeff_zero], by rw [hT 1 one_lt_two, hT' 1 one_lt_two]⟩
  obtain ⟨G, hst, hkG, κ, hκ, hind⟩ := hfree.exists_independent hM hk
  have key (v w : V) := hind _ _ _ (pullback_firstDifference f H hT hT' hΘ hΩ hΘ' hΩ' hk
    (fun j hj => (ih j hj).1) (fun j hj => by
      rcases j with _ | j
      · rw [hT 0 two_pos, hT' 0 two_pos]
      · exact (ih j (by omega)).2) hst hkG hκ v w)
  exact ⟨sub_eq_zero.1 (LinearMap.ext fun v => eq_zero_of_tqftValue_two f G fun w => (key v w).1),
    sub_eq_zero.1 (eq_zero_of_tqftValue_snoc f G fun v w => (key v w).2.2)⟩

end StableMappingClass.Recon

namespace RMatrix

/-- An `R`-matrix keeps the classes on `M(0, 3)`. -/
theorem apply_zero_three {η : LinearMap.BilinForm ℂ V} {hη : η.Nondegenerate} {R : RMatrix η}
    {Θ Ω : M.ClassFamily V} (H : IntersectionFacts M) (hΩ : M.IsRMatrixAction hη R Θ Ω)
    (v : Fin 3 → V) : Ω 0 3 v = Θ 0 3 v := by
  have h : 2 < 2 * 0 + 3 := by norm_num
  obtain ⟨β, hβ, hv⟩ := hΩ 0 3 h v _ (Module.finBasis ℂ V)
  have hw : (smoothGraph 0 3 h).weight = 1 := by simp [StableGraph.weight, smoothGraph]
  rw [hv, Fintype.sum_eq_single (smoothGraph 0 3 h) fun Γ hΓ => absurd (eq_smoothGraph h Γ (by
      have := Γ.bounds
      omega)) hΓ, hw, Rat.cast_one, one_smul,
    H.eq_of_isPushforward_smoothGraph h v (hβ (smoothGraph 0 3 h))]
  have : Unique (Fin 3 → Fin (3 * 0 + 3 - 2)) := inferInstanceAs (Unique (Fin 3 → Fin 1))
  rw [Fintype.sum_unique]
  simp [psiProduct, invCoeff_zero]

/-- The value of a sphere with three points at multiples of a projector. -/
theorem tqftValue_projector (F : UnitalCohFT M V) [PathConnectedSpace (M.space 0 3)] {r : ℕ}
    (P : Module.Basis (Fin r) ℂ V) (hP : ∀ i j, F.mul (P i) (P j) = if i = j then P i else 0)
    (i : Fin r) (s : ℂ) : (frameOfProjectors F P hP).tqftValue 0 (fun _ : Fin 3 => s • P i) =
      F.pairing (P i) (P i) * s ^ 3 := by
  have e (a : Fin r) : P.equivFun (s • P i) a = if i = a then s else 0 := by
    rw [map_smul, Pi.smul_apply, P.equivFun_self, smul_eq_mul, mul_ite, mul_one, mul_zero]
  show ∑ a, F.pairing (P a) (P a) ^ (1 - ((0 : ℕ) : ℤ)) * ∏ _j : Fin 3, P.equivFun (s • P i) a = _
  simp [e]

/-- The translation has no linear term: it would scale the projectors. -/
theorem translation_one_eq_zero (F : UnitalCohFT M V) (hF : F.IsSemisimple) (R : RMatrix F.pairing)
    {T : ℕ → V} {Θ : M.ClassFamily V}
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n))) :
    T 1 = 0 := by
  have H := intersectionFacts_of_isDeligneMumford F.isDeligneMumford
  have := H.pathConnectedSpace_zero_three
  obtain ⟨e, he⟩ := hF
  let P : Module.Basis _ ℂ V := (Pi.basisFun ℂ _).map e.symm
  have hP (i j) : F.mul (P i) (P j) = if i = j then P i else 0 := e.injective <| by
    have heP (i) : e (P i) = Pi.single i 1 := by simp [P]
    rw [he, apply_ite e, heP, heP, map_zero, ← Pi.single_mul_left, one_mul, Pi.single_apply]
    split_ifs <;> simp
  have hc := (exists_isTranslation_degreeZero_iff F P hP (a := -T) (by simp [hΘ.2.1])).1
    ⟨Θ, by rwa [neg_neg]⟩
  obtain ⟨F', hF', hP', hS⟩ := exists_isTranslation_projectors F P hP hc
  have hS1 : ∑ i, P.coord i ((-T) 1) • P i = -T 1 := P.sum_repr _
  rw [hS1] at hS
  have h1 := (isTranslation_add_iff (T := fun k => if k = 1 then 0 else T k) (fun k hk => by
    interval_cases k <;> simp [hΘ.2.1]) hS Θ).2 (by
      convert hΘ using 1
      ext k
      by_cases hk : k = 1 <;> simp [hk])
  let c (i) : ℂ := 1 + P.coord i ((-T) 1)
  have hu (i) : IsUnit (c i) := (hc i).isUnit
  let P' := P.isUnitSMul hu
  have hP'' (i) : P' i = c i • P i := P.isUnitSMul_apply hu i
  let f' := frameOfProjectors F' P' fun i j => by simp only [hP'', c, hP']
  have h3 (v : Fin 3 → V) : (frameOfProjectors F P hP).tqftValue 0 v = f'.tqftValue 0 v := by
    refine FurtherTheory.CohFT.smul_one_injective (X := M.space 0 3) ?_
    have h4 := degreePart_translation_zero H f' (fun k hk => by
      interval_cases k <;> simp [hΘ.2.1]) h1 (by norm_num : 2 < 2 * 0 + 3) v
    rw [← apply_zero_three H hΩ, degreePart_zero] at h4
    exact (H.hasTQFTValues _ 0 3 (by norm_num) v).symm.trans h4
  refine P.ext_elem fun i => ?_
  have hPi : P i = (c i)⁻¹ • P' i := by rw [hP'', inv_smul_smul₀ (hc i)]
  have h4 := h3 fun _ => (1 : ℂ) • P i
  rw [tqftValue_projector, one_smul, hPi, tqftValue_projector, hF', hP''] at h4
  have h5 := pairing_projector_self_ne_zero F P hP i
  have h6 : c i ≠ 0 := hc i
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
  field_simp at h4
  simpa [c] using h4

/-- **The flat unit determines the translation.**  A semisimple theory with flat unit `1` is
`R(Tω)`, where `ω` is its part of degree zero, for exactly one `R`-matrix and one translation, and
`T(z) = z(1 - R⁻¹(z)1)`. -/
theorem exists_isRMatrixAction_iff (F : UnitalCohFT M V) (hF : F.IsSemisimple) :
    ∃ R : RMatrix F.pairing, ∀ (R' : RMatrix F.pairing) (T : ℕ → V),
      (∃ Θ, M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction F.pairing_nondegenerate R' Θ fun g n => ⇑(F.omega g n)) ↔
      R' = R ∧ T = R.translationCoeff F.unit := by
  obtain ⟨R, Θ, hΘ, hΩ⟩ := (exists_rMatrix_of_gluingCalculus
    (fun _ => forgetFacts_of_isDeligneMumford) (fun _ => gluingBaseChange_of_isDeligneMumford)
    fun _ => gluingCalculus_of_isDeligneMumford).2 M F.isDeligneMumford V F hF
  refine ⟨R, fun R' T => ⟨fun ⟨Θ', hΘ', hΩ'⟩ => rMatrix_translation_unique F hF (fun j hj => ?_)
    (fun _ => translationCoeff_of_lt_two R F.unit) hΘ' hΩ' hΘ hΩ, ?_⟩⟩
  · interval_cases j
    exacts [hΘ'.2.1, translation_one_eq_zero F hF R' hΘ' hΩ']
  · rintro ⟨rfl, rfl⟩
    exact ⟨Θ, hΘ, hΩ⟩

end RMatrix
