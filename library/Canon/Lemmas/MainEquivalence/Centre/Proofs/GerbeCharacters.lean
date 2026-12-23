import Canon.Lemmas.MainEquivalence.Centre.Proofs.GerbeAction
import Canon.Lemmas.MainEquivalence.Centre.Proofs.HalfTwistedCentre
import Canon.Lemmas.MainEquivalence.Centre.Proofs.PointCrystals

/-!
# Characters of central points and signs on half-twisted crystals

Central points and signs act on the crystals on the gerbe of square roots of a line on the stack of
bundles. The half-twisted crystals on which the central points act by a character are the crystals
on which central points and signs act by this character times the sign.

## Main definitions and results

* `SatakeTheory.MainEquivalence.signedCharacter`: the character.
* `SatakeTheory.MainEquivalence.crystalAction_ofHalfTwisted`: half-twisted crystals have it.
* `SatakeTheory.MainEquivalence.exists_ofHalfTwisted_iso`: crystals that have it are half-twisted.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
  ClassicalLanglands DerivedGeometry LanglandsStatement
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X F G : Over (Spec (CommRingCat.of k))}
  [GrpObj F] [GrpObj G] {j : F ⟶ G} [IsMonHom j] (hj : IsCentralPoint j)
  {L : StackLine (bunStack X G)} (hL : ∀ z, bunCentre hj z ∈ lineStabiliser L)
  (χ : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) →* kˣ)

/-- A character of the central points, times the sign. -/
def signedCharacter : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) × ℤˣ →* kˣ where
  toFun g := χ g.1 * Units.map (Int.castRingHom k).toMonoidHom g.2
  map_one' := by simp
  map_mul' g h := by
    rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
    exact mul_mul_mul_comm _ _ _ _

variable {χ} {M : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}

omit [CharZero k] in
/-- The sign `-1` acts by the involution of the gerbe. -/
theorem signCentre_neg_one : signCentre L (-1) = gerbeCentre L :=
  if_neg (t := 1) (by decide : (-1 : ℤˣ) ≠ 1)

/-- The signs act on crystals on which the involution of the gerbe is minus one. -/
theorem crystalAction_signCentre (hM : involutionClass L M.as.as = -𝟙 M) (ε : ℤˣ) :
    (crystalAction _ (signCentre L ε)).app M =
      ((Units.map (Int.castRingHom k).toMonoidHom ε : kˣ) : k) • 𝟙 M := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [map_one, map_one, map_one, Units.val_one, one_smul]
    rfl
  · rw [signCentre_neg_one]
    refine hM.trans ((neg_one_smul k (𝟙 M)).symm.trans (congrArg (· • 𝟙 M) ?_))
    simp

/-- **Central points and signs act on half-twisted crystals** with a character by the character and
the sign. -/
theorem crystalAction_ofHalfTwisted {N : StableHomotopy (isStableCategory_halfTwisted L)}
    (hN : ∀ z, (centralAction hj hL z).app N = (χ z : k) • 𝟙 N) (g) :
    (crystalAction _ (gerbeAction hj hL g)).app ((ofHalfTwisted L).obj N) =
      (signedCharacter χ g : k) • 𝟙 _ := by
  obtain ⟨z, ε⟩ := g
  have h₁ : (crystalAction _ (rootCentre L ⟨bunCentre hj z, hL z⟩)).app ((ofHalfTwisted L).obj N) =
      (χ z : k) • 𝟙 _ := by
    refine (map_crystalCentre_app ⟨bunCentre hj z, hL z⟩ N).symm.trans
      ((congrArg (ofHalfTwisted L).map (hN z)).trans ?_)
    rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]
  have h₂ := crystalAction_signCentre (M := (ofHalfTwisted L).obj N)
    ((mem_halfTwisted_iff_eq_neg L ((ofHalfTwisted L).obj N)).1 N.as.as.2) ε
  have h : gerbeAction hj hL (z, ε) = rootCentre L ⟨bunCentre hj z, hL z⟩ * signCentre L ε := rfl
  rw [h, map_mul, CatCenter.mul_app, h₁, h₂, Linear.smul_comp, Category.id_comp, smul_smul]
  rfl

/-- **Crystals on which central points and signs act** by a character and the sign are
half-twisted. -/
theorem exists_ofHalfTwisted_iso
    (hM : ∀ g, (crystalAction _ (gerbeAction hj hL g)).app M = (signedCharacter χ g : k) • 𝟙 M) :
    ∃ N, Nonempty ((ofHalfTwisted L).obj N ≅ M) ∧
      ∀ z, (centralAction hj hL z).app N = (χ z : k) • 𝟙 N := by
  have h₀ (z) : gerbeAction hj hL (z, 1) = rootCentre L ⟨bunCentre hj z, hL z⟩ :=
    (congrArg (rootCentre L ⟨bunCentre hj z, hL z⟩ * ·) (map_one (signCentre L))).trans (mul_one _)
  have h₁ : gerbeAction hj hL (1, -1) = gerbeCentre L :=
    (congrArg (· * signCentre L (-1)) (map_one ((rootCentre L).comp
      ((bunCentre hj).codRestrict _ hL)))).trans ((one_mul _).trans signCentre_neg_one)
  have h₂ : involutionClass L M.as.as = -𝟙 M := by
    refine (congrArg (fun b => (crystalAction _ b).app M) h₁).symm.trans ((hM (1, -1)).trans ?_)
    simp [signedCharacter]
  let N : StableHomotopy (isStableCategory_halfTwisted L) :=
    SSet.hoObj ⟨M.as.as, (mem_halfTwisted_iff_eq_neg L M).2 h₂⟩
  refine ⟨N, ⟨Iso.refl _⟩, fun z => (ofHalfTwisted L).map_injective ?_⟩
  refine (map_crystalCentre_app ⟨bunCentre hj z, hL z⟩ N).trans
    ((congrArg (fun b => (crystalAction _ b).app M) (h₀ z)).symm.trans ((hM (z, 1)).trans ?_))
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id, signedCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, map_one, mul_one]
  rfl

end SatakeTheory.MainEquivalence

end
