/-
The Jones projections of a subfactor planar algebra and of a Jones tower.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsDictionary
import Canon.Lemmas.PlanarAlgebra.JonesRelations
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Presentation
import Canon.PlanarAlgebra.PlanarHom
import Canon.Subfactor.RenormalizedProjection
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# Jones projections of planar algebras and of Jones towers

A subfactor planar algebra on shaded spaces has Jones projections, `δ⁻¹` times the tangle with a cap
and a cup on its last two strings. A Jones tower has renormalised Jones projections, `δ` times the
projections of the tower. Both belong to the same tangle: it is `δ` times the Jones projection in
the planar algebra, and the renormalised Jones projection in the planar algebra of the tower. So a
homomorphism from the first planar algebra to the second takes `δ` times the Jones projection to the
renormalised one.

## Main results

* `SharedLemmasB.JonesProjections.presentation_jonesE`: the value of the tangle in the planar algebra.
* `SharedLemmasB.JonesProjections.tower_jonesE`: its value in the planar algebra of a tower.
* `SharedLemmasB.JonesProjections.loopParameter_eq`: a homomorphism forces the loop parameters to
  agree.
* `SharedLemmasB.JonesProjections.map_jonesProjection`: the comparison along a homomorphism.
-/

namespace SharedLemmasB.JonesProjections

open ShadedPlanar PlanarEmbedding PlanarAlgebraB Subfactor

universe u v

section Planar

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- In a subfactor planar algebra the tangle with a cap and a cup on its last two strings is `δ`
times the Jones projection. -/
theorem presentation_jonesE (h : IsSubfactor O δ) (m : ℕ) :
    (subfactorCalculus h).presentation.toFun (m + 2)
        (MonoidAlgebra.of ℂ _ (TangleB.jonesE (m + 2) (m + 1))) =
      (δ : ℂ) • boxEquiv h (m + 2) (O.jonesProjection m) := by
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast h.pos_delta.ne'
  refine SubfactorCalculus.EndBox.ext ?_
  rw [SubfactorCalculus.presentation_of, SubfactorCalculus.val_valHom, map_smul, val_boxEquiv,
    towerSingle_jonesProjection h, smul_smul, mul_inv_cancel₀ hδ, one_smul,
    show TangleB.jonesE (m + 2) (m + 1) = TangleB.ofWord (L := (subfactorCalculus h).EndBox)
      [PlanarAlgebraB.Slice.cup m, PlanarAlgebraB.Slice.cap m] _ from
        dif_pos ⟨by omega, by omega⟩,
    StarCalculus.tangleVal_ofWord]
  have hc := (subfactorCalculus h).cap_idn_eq_cup (s := false) (le_refl m)
  rw [Nat.add_sub_cancel] at hc
  exact congrArg ((subfactorCalculus h).cup m) hc

end Planar

section Tower

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {δ : ℝ} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}

/-- In the planar algebra of a Jones tower the tangle with a cap and a cup on two neighbouring
strings is the renormalised Jones projection. -/
theorem tower_jonesE (hJ : IsJonesTower N M T e tr) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
    {k i : ℕ} (hi : 1 ≤ i) (hik : i + 1 ≤ k) :
    (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = renormalizedProjection hJ i := by
  have hδ : jonesDelta N M = δ := by
    rw [jonesDelta, hΦ.1.2.2.2, ENNReal.toReal_ofReal (sq_nonneg δ), Real.sqrt_sq hΦ.1.2.2.1.le]
  rw [hΦ.2.2.2.1 k i hi hik, ← hδ]
  rfl

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ' : ℝ} (h : IsSubfactor O δ') (hJ : IsJonesTower N M T e tr)
  (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
  {Γ : ∀ k, (subfactorCalculus h).EndBox k →ₗ[ℂ] relativeCommutant (T 0) (T k)}
  (hΓ : (subfactorCalculus h).presentation.IsPlanarHom Φ Γ)

include hJ hΦ hΓ in
/-- A homomorphism from a subfactor planar algebra to the planar algebra of a Jones tower forces the
two loop parameters to agree. -/
theorem loopParameter_eq : δ' = δ := by
  have hE := hΦ.2.2.2.1 2 1 le_rfl le_rfl
  have h1 := hΓ.2 2 (TangleB.jonesE 2 1)
  have h2 := hΓ.2 2 (TangleB.jonesE 2 1 * TangleB.jonesE 2 1)
  rw [TangleB.relabel_jonesE] at h1
  have h3 := Presentation.IsSpherical.toFun_jonesE_mul_self
    (subfactorCalculus h).presentation_isSpherical (subfactorCalculus h).presentation_isPlanar
    (k := 2) (j := 0) le_rfl
  rw [(subfactorCalculus h).presentation_loopParameter] at h3
  rw [TangleB.relabel_mul, TangleB.relabel_jonesE, map_mul (MonoidAlgebra.of ℂ _),
    map_mul ((subfactorCalculus h).presentation.toFun 2), h3, map_smul, h1,
    map_mul (MonoidAlgebra.of ℂ _), map_mul (Φ.toFun 2)] at h2
  have h4 : (δ' : ℂ) • ((δ : ℂ) • e 1) = ((δ : ℂ) • e 1) * ((δ : ℂ) • e 1) := by
    rw [← hE]
    exact congrArg (Subtype.val : relativeCommutant (T 0) (T 2) → B) h2
  rw [smul_mul_smul_comm, hJ.isAlgebraic.e_mul_self 0, smul_smul] at h4
  have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast hΦ.1.2.2.1.ne'
  exact_mod_cast mul_right_cancel₀ hδ (smul_left_injective ℂ (hJ.isAlgebraic.e_ne_zero 0) h4)

include hΦ hΓ in
/-- **Jones projections.** A homomorphism of planar algebras from a subfactor planar algebra on
shaded spaces to the planar algebra of a Jones tower takes the Jones projection, multiplied by the
loop parameter, to the renormalised Jones projection. -/
theorem map_jonesProjection (m : ℕ) :
    (δ : ℂ) • (Γ (m + 2) (boxEquiv h (m + 2) (O.jonesProjection m)) : B) =
      renormalizedProjection hJ (m + 1) := by
  rw [← tower_jonesE hJ hΦ (k := m + 2) (by omega) (by omega), ← loopParameter_eq h hJ hΦ hΓ]
  have h1 := hΓ.2 (m + 2) (TangleB.jonesE (m + 2) (m + 1))
  rw [TangleB.relabel_jonesE, presentation_jonesE, map_smul] at h1
  rw [← h1]
  rfl

end Tower

end SharedLemmasB.JonesProjections
