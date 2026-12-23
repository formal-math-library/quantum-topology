import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRingDimension
import Canon.Other.Proofs.Lemmas.CharacterVariety.CoordinatePoints
import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Reducible
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SurfaceGroupReduced
import Canon.Other.Proofs.Lemmas.CharacterVariety.ZeroDimensional
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Reducible characters of surface groups are singular

The character variety of a closed orientable surface of genus `g ≥ 2` has dimension `6 g - 6` and
more than `6 g - 6` independent tangent vectors at every reducible character. So a regular point of
it is the character of an irreducible representation.

## Main results

* `IsIrreducible.of_isRegularLocalRing`: a representation at a regular point is irreducible.
* `exists_isIrreducible_of_isRegularLocalRing`: every regular point has one.
-/

noncomputable section

open Matrix
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety

open Canon.SurfaceWord (orientableWord)

open Tangent

universe u

variable {G : Type u} [Group G]

/-- The character of a reducible representation is `λ + λ⁻¹` for a homomorphism `λ` to `ℂˣ`. -/
theorem IsReducible.exists_character_eq {ρ : G →* SL(2, ℂ)} (h : IsReducible ρ) :
    ∃ l : G →* ℂˣ, ∀ g, character ρ g = (l g : ℂ) + (l g : ℂ)⁻¹ := by
  obtain ⟨P, hP⟩ := exists_conj_upperTriangular h
  set τ := (MulAut.conj P).toMonoidHom.comp ρ with hτ
  have hdet : ∀ g, (τ g).1 0 0 * (τ g).1 1 1 = 1 := fun g => by
    have h := (τ g).2
    rw [Matrix.det_fin_two, hP g, mul_zero, sub_zero] at h
    exact h
  let l : G →* ℂˣ :=
    { toFun := fun g => ⟨(τ g).1 0 0, (τ g).1 1 1, hdet g, by rw [mul_comm]; exact hdet g⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun g k => Units.ext (by
        show (τ (g * k)).1 0 0 = (τ g).1 0 0 * (τ k).1 0 0
        simp [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hP k]) }
  refine ⟨l, fun g => ?_⟩
  have htr : (τ g).1.trace = character ρ g := by
    rw [hτ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
    rfl
  rw [← htr, Matrix.trace_fin_two, ← Units.val_inv_eq_inv_val]
  rfl

/-- Tangent vectors correspond under an isomorphism of groups. -/
private def tangentVectorsCongr {H : Type*} [Group H] (e : G ≃* H) (t : G → ℂ) :
    tangentVectors t ≃ₗ[ℂ] tangentVectors (t ∘ e.symm) where
  toFun d := ⟨d.1 ∘ e.symm, comp_mem_tangentVectors e.symm.toMonoidHom d.2⟩
  invFun d := ⟨d.1 ∘ e, by
    simpa [Function.comp_assoc] using comp_mem_tangentVectors e.toMonoidHom d.2⟩
  left_inv d := by ext x; simp
  right_inv d := by ext x; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A reducible character of a surface group of genus at least two has more tangent vectors than
the character variety has dimensions. -/
theorem lt_finrank_tangentVectors_of_reducible {g : ℕ} (hg : 2 ≤ g)
    (e : G ≃* PresentedGroup {orientableWord g}) (l : G →* ℂˣ) {t : G → ℂ}
    (ht : t = fun x => (l x : ℂ) + (l x : ℂ)⁻¹) (hfin : Module.Finite ℂ (tangentVectors t)) :
    6 * g - 6 < Module.finrank ℂ (tangentVectors t) := by
  subst ht
  rw [(tangentVectorsCongr e _).finrank_eq]
  have hfin' := Module.Finite.equiv (tangentVectorsCongr e fun x => (l x : ℂ) + (l x : ℂ)⁻¹)
  let lK : PresentedGroup {orientableWord g} →* ℂˣ := l.comp e.symm.toMonoidHom
  change 6 * g - 6 < Module.finrank ℂ (tangentVectors fun x => (lK x : ℂ) + (lK x : ℂ)⁻¹)
  have : Module.Finite ℂ (tangentVectors fun x => (lK x : ℂ) + (lK x : ℂ)⁻¹) := hfin'
  have hcard : Fintype.card (Fin g × Fin 2) = 2 * g := by simp [mul_comm]
  by_cases hc : ∀ i, lK (PresentedGroup.of i) ^ 2 = 1
  · have hsq : ∀ x, lK x ^ 2 = 1 := DFunLike.congr_fun (PresentedGroup.ext
      (φ := (powMonoidHom 2).comp lK) (ψ := 1) fun i => by simpa using hc i)
    refine lt_of_lt_of_le ?_ (choose_le_finrank_tangentVectors_of_sq_eq_one ?_ lK hsq)
    · rw [hcard, Nat.choose_two_right, Nat.add_sub_cancel]
      have h₂ : (2 * g + 1) * (2 * g) = 4 * (g * g) + 2 * g := by ring
      rw [h₂, show 4 * (g * g) + 2 * g = 2 * (2 * (g * g) + g) by ring,
        Nat.mul_div_cancel_left _ two_pos]
      obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
      rw [show (k + 2) * (k + 2) = k * k + 4 * k + 4 by ring]
      omega
    · simp [orientableWord, map_list_prod, List.map_ofFn, commutatorElement_def,
        Function.comp_def, List.prod_eq_one]
  · push Not at hc
    obtain ⟨p, hp⟩ := hc
    refine lt_of_lt_of_le ?_ (le_finrank_tangentVectors_of_sq_ne_one lK p hp)
    rw [hcard]
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 2 := ⟨g - 2, by omega⟩
    rw [show 2 * (k + 2) - 2 = 2 * k + 2 by omega]
    have : (2 * k + 2) * (2 * k + 2) = 4 * (k * k) + 8 * k + 4 := by ring
    omega

/-- A representation whose character is a regular point of the character variety of a closed
orientable surface of genus at least two is irreducible. -/
theorem IsIrreducible.of_isRegularLocalRing {g : ℕ} (hg : 2 ≤ g)
    (e : G ≃* PresentedGroup {orientableWord g}) (ρ : G →* SL(2, ℂ))
    (m : Ideal (coordinateRing G)) [m.IsPrime]
    (hm : m = RingHom.ker (evalPoint ρ))
    (hreg : IsRegularLocalRing (Localization.AtPrime m)) : IsIrreducible ρ := fun hred => by
  have : Group.FG G := Group.fg_of_surjective (f := e.symm.toMonoidHom.comp
    (PresentedGroup.mk {orientableWord g})) (e.symm.surjective.comp (PresentedGroup.mk_surjective
        _))
  have : IsReduced (characterRing G) :=
    Relator.isReduced_characterRing_of_surfaceGroup (.inr (.inl ⟨g, ⟨e⟩⟩))
  have : IsDomain (characterRing G) :=
    isDomain_characterRing_of_free_or_orientableWord (.inr ⟨g, ⟨e⟩⟩)
  obtain ⟨E, -⟩ := exists_equiv_coordinateRing (G := G)
  have : Algebra.FiniteType ℂ (coordinateRing G) :=
    (finiteType_characterRing (G := G)).equiv E
  have : IsNoetherianRing (coordinateRing G) :=
    Algebra.FiniteType.isNoetherianRing ℂ (coordinateRing G)
  have : IsDomain (coordinateRing G) := E.symm.toMulEquiv.isDomain _
  have htr : Algebra.trdeg ℂ (coordinateRing G) ≤ (6 * g - 6 : ℕ) := le_of_eq <| by
    rw [← E.trdeg_eq, trdeg_characterRing_of_mulEquiv e.symm
      (trdeg_characterRing_orientableWord hg)]
  have hdim := spanFinrank_maximalIdeal_le_of_isRegularLocalRing htr m (hp := hreg)
  obtain ⟨hfin, hle⟩ : Module.Finite ℂ (tangentVectors (character ρ)) ∧
      Module.finrank ℂ (tangentVectors (character ρ)) ≤
        Submodule.spanFinrank (IsLocalRing.maximalIdeal (Localization.AtPrime m)) :=
    finrank_tangentVectors_le (point ρ) m fun f => hm ▸ Iff.rfl
  obtain ⟨l, hl⟩ := hred.exists_character_eq
  have hmany := lt_finrank_tangentVectors_of_reducible hg e l (funext hl) hfin
  omega

/-- A regular point of the character variety of a closed orientable surface of genus at least two
is the character of an irreducible representation. -/
theorem exists_isIrreducible_of_isRegularLocalRing {g : ℕ} (hg : 2 ≤ g)
    (e : G ≃* PresentedGroup {orientableWord g}) (m : MaximalSpectrum (coordinateRing G))
    (hreg : IsRegularLocalRing (Localization.AtPrime m.asIdeal)) :
    ∃ ρ : G →* SL(2, ℂ), IsIrreducible ρ ∧ m.asIdeal = RingHom.ker (evalPoint ρ) := by
  have : Group.FG G := Group.fg_of_surjective (f := e.symm.toMonoidHom.comp
    (PresentedGroup.mk {orientableWord g})) (e.symm.surjective.comp (PresentedGroup.mk_surjective
        _))
  have : IsReduced (characterRing G) :=
    Relator.isReduced_characterRing_of_surfaceGroup (.inr (.inl ⟨g, ⟨e⟩⟩))
  obtain ⟨E, -⟩ := exists_equiv_coordinateRing (G := G)
  have : Algebra.FiniteType ℂ (coordinateRing G) :=
    (finiteType_characterRing (G := G)).equiv E
  obtain ⟨φ, hφ⟩ := exists_algHom_le_ker (k := ℂ) m.isMaximal.ne_top
  obtain ⟨⟨χ, ρ, rfl⟩, hχ⟩ := exists_character_of_algHom φ
  have hm : m.asIdeal = RingHom.ker (evalPoint ρ) :=
    (m.isMaximal.eq_of_le (RingHom.ker_ne_top φ) fun x hx => RingHom.mem_ker.2 (hφ x hx)).trans
      (Ideal.ext fun f => by rw [RingHom.mem_ker, RingHom.mem_ker, hχ f]; rfl)
  exact ⟨ρ, IsIrreducible.of_isRegularLocalRing hg e ρ m.asIdeal hm hreg, hm⟩

end Canon.CharacterVariety

end
