/-
Theories with one pairing and unit which agree in genus zero.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Translation

/-!
# Theories agreeing in genus zero

The product and so the idempotents of a theory are read in genus zero.  Hence two theories with
one pairing and unit which agree there, one of them semisimple, have the same classes of degree
zero in every genus, and a translate of the one topological theory is one of the other.

## Main results

* `StableMappingClass.Recon.isSemisimple_of_omega_zero_three_eq`: the second is semisimple.
* `StableMappingClass.Recon.degreeZero_omega_eq`: the same classes of degree zero.
* `StableMappingClass.Recon.exists_action_of_agree`: both as actions on one topological theory.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F F' : UnitalCohFT M V}

/-- The three point numbers are read from the classes on `M(0, 3)`. -/
theorem threePoint_eq_of_omega_eq (h3 : F.omega 0 3 = F'.omega 0 3) :
    F'.threePoint = F.threePoint := by
  rw [UnitalCohFT.threePoint, UnitalCohFT.threePoint, h3]

/-- The coordinates of a theory serve one agreeing with it in genus zero. -/
def Frame.transfer (f : Frame F) (hp : F'.pairing = F.pairing) (hu : F'.unit = F.unit)
    (h3 : F.omega 0 3 = F'.omega 0 3) : Frame F' where
  rank := f.rank
  coord := f.coord
  theta := f.theta
  theta_ne_zero := f.theta_ne_zero
  pairing_eq u w := by rw [hp]; exact f.pairing_eq u w
  threePoint_eq u w x := by rw [threePoint_eq_of_omega_eq h3]; exact f.threePoint_eq u w x
  coord_unit a := by rw [hu]; exact f.coord_unit a

/-- **Semisimplicity is read in genus zero.** -/
theorem isSemisimple_of_omega_zero_three_eq (hF : F.IsSemisimple) (hp : F'.pairing = F.pairing)
    (h3 : F.omega 0 3 = F'.omega 0 3) : F'.IsSemisimple := by
  obtain ⟨e, he⟩ := hF
  refine ⟨e, fun u w => ?_⟩
  have hmul : F'.mul u w = F.mul u w := by
    refine (LinearMap.BilinForm.toDual F.pairing F.pairing_nondegenerate).injective ?_
    refine LinearMap.ext fun x => ?_
    rw [UnitalCohFT.mul, UnitalCohFT.mul, LinearMap.BilinForm.toDual_def,
      LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.apply_toDual_symm_apply,
      threePoint_eq_of_omega_eq h3, ← hp, LinearMap.BilinForm.apply_toDual_symm_apply]
  rw [hmul, he]

variable (H : IntersectionFacts M)

include H

/-- **The classes of degree zero agree in every genus.** -/
theorem degreeZero_omega_eq (hF : F.IsSemisimple) (hp : F'.pairing = F.pairing)
    (hu : F'.unit = F.unit) (h3 : F.omega 0 3 = F'.omega 0 3) (g n : ℕ) (h : 2 < 2 * g + n) :
    F'.degreeZero.omega g n = F.degreeZero.omega g n := by
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hF
  exact MultilinearMap.ext fun v =>
    (H.hasTQFTValues (Frame.transfer f hp hu h3) g n h v).trans (H.hasTQFTValues f g n h v).symm

omit H

/-- An action for an equal pairing is an action. -/
theorem exists_action_of_eq {η η' : LinearMap.BilinForm ℂ V} (e : η' = η) (hη : η.Nondegenerate)
    (hη' : η'.Nondegenerate) (one : V) {ω Θ Ω : M.ClassFamily V} {R : RMatrix η'}
    (hΘ : M.IsTranslation (R.translationCoeff one) ω Θ) (hΩ : M.IsRMatrixAction hη' R Θ Ω) :
    ∃ S : RMatrix η, M.IsTranslation (S.translationCoeff one) ω Θ ∧
      M.IsRMatrixAction hη S Θ Ω := by
  subst e
  exact ⟨R, hΘ, hΩ⟩

include H

/-- **Both theories as actions on one topological theory.** -/
theorem exists_action_of_agree (hF : F.IsSemisimple) (hp : F'.pairing = F.pairing)
    (hu : F'.unit = F.unit) (h3 : F.omega 0 3 = F'.omega 0 3)
    (hrec : ∀ G : UnitalCohFT M V, G.IsSemisimple → ∃ (R : RMatrix G.pairing)
      (Θ : M.ClassFamily V),
      M.IsTranslation (R.translationCoeff G.unit) (fun g n => ⇑(G.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction G.pairing_nondegenerate R Θ (fun g n => ⇑(G.omega g n))) :
    ∃ (R R' : RMatrix F.pairing) (Θ Θ' : M.ClassFamily V),
      M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) ∧
      M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ' ∧
        M.IsRMatrixAction F.pairing_nondegenerate R' Θ' (fun g n => ⇑(F'.omega g n)) := by
  obtain ⟨R, Θ, hΘ, hΩ⟩ := hrec F hF
  obtain ⟨R', Θ', hΘ', hΩ'⟩ := hrec F' (isSemisimple_of_omega_zero_three_eq hF hp h3)
  rw [hu] at hΘ'
  obtain ⟨S, hΘ'', hΩ''⟩ := exists_action_of_eq hp F.pairing_nondegenerate F'.pairing_nondegenerate
    F.unit (FurtherNotions.GiventalAction.isTranslation_congr (fun g n hs =>
      congrArg DFunLike.coe (degreeZero_omega_eq H hF hp hu h3 g n hs)) (fun _ _ _ => rfl) hΘ') hΩ'
  exact ⟨R, S, Θ, Θ', hΘ, hΩ, hΘ'', hΩ''⟩

end StableMappingClass.Recon
