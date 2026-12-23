/-
Cocycles on regions with values across the faces of the tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.RegionPotential
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.DualExact

/-!
# Values across the changes of the tetrahedron

Let a value be given on every step of a region across the change of the tetrahedron, none on the
steps across the other two sides, and a value on every trace for crossing it.  When the values
agree round every crossing of a trace with a side and round every point, they are the differences
of a function of the regions on an exact surface, as its dual is exact.

## Main results

* `NormalSurfaces.Haken.Naming.exists_sheetPotential`: the function of the regions.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)
  {H : Type} [Group H]

/-- **A function of the regions with given changes across the faces of the tetrahedra**: `e` on
the steps there, `lam` on the traces, `Φ` round the points. -/
theorem exists_sheetPotential
    (hx' : IsExactSurface (endPerm x) (sidePerm x) (g.sheetPerm hx))
    (lam e : CellFlag x → ℕ → H) (Φ : CellFlag x → H)
    (hside : ∀ φ j, Surrounds φ N.piece N.point j → Surrounds φ N.piece N.point (j + 1) →
      (φ.sideFlip.corner = φ.corner → lam φ.sideFlip j = lam φ j) ∧
      (φ.sideFlip.corner ≠ φ.corner → lam φ.sideFlip (2 * N.total φ - 1 - j) = (lam φ j)⁻¹))
    (hend : ∀ φ j, Surrounds φ N.piece N.arc j → Surrounds φ N.piece N.arc (j + 1) →
      lam φ.endFlip j = lam φ j)
    (hsquare : ∀ φ j, Surrounds φ N.arc N.point j → Surrounds φ N.arc N.point (j + 1) →
      lam φ j * e φ (j + 1) = e φ j * lam (g.sheetFlip hx φ) j)
    (he : ∀ φ, e φ.endFlip (flagHeight N.arc φ) = e φ (flagHeight N.arc φ))
    (hΦ : ∀ φ, Φ φ.sideFlip = Φ φ)
    (hΦe : ∀ φ, e φ (flagHeight N.point φ) = (Φ φ)⁻¹ * Φ (g.sheetFlip hx φ)) :
    ∃ q : CellFlag x → ℕ → H,
      (∀ φ h, Surrounds φ N.piece N.arc h → q φ.endFlip h = q φ h) ∧
      (∀ φ h, Surrounds φ N.piece N.point h →
        q φ.sideFlip (sideHeight φ (N.total φ) h) = q φ h) ∧
      (∀ φ h, Surrounds φ N.arc N.point h → q (g.sheetFlip hx φ) h = q φ h * e φ h) ∧
      ∀ φ j, q φ (j + 1) = q φ j * lam φ j := by
  let Λ : CellFlag x → ℕ → ℕ → H := fun φ => crossings (lam φ)
  let F : CellFlag x → H := fun φ =>
    Φ φ * Λ φ (flagHeight N.point φ) (flagHeight N.piece φ)
  have hrow : ∀ φ {a b}, Surrounds φ N.arc N.point a → Surrounds φ N.arc N.point b →
      Λ φ a b * e φ b = e φ a * Λ (g.sheetFlip hx φ) a b := fun φ a b ha hb =>
    crossings_mul_eq fun j hj hj' => hsquare φ j (surrounds_levels ha hb hj hj').1
      (surrounds_levels ha hb hj hj').2
  -- the difference along the side from a piece, read at the height of the arc
  have hdiff : ∀ φ, (F φ)⁻¹ * F (g.sheetFlip hx φ) =
      Λ φ (flagHeight N.piece φ) (flagHeight N.arc φ) * e φ (flagHeight N.arc φ) *
        Λ (g.sheetFlip hx φ) (flagHeight N.arc φ)
          (flagHeight N.piece (g.sheetFlip hx φ)) := fun φ => by
    have h := N.flagHeight_arc_sheetFlip φ
    have hr := hrow φ (surrounds_self φ N.arc N.point).1 (surrounds_self φ N.arc N.point).2
    have e' : e φ (flagHeight N.arc φ) = Λ φ (flagHeight N.arc φ) (flagHeight N.point φ) *
        e φ (flagHeight N.point φ) *
          Λ (g.sheetFlip hx φ) (flagHeight N.point φ) (flagHeight N.arc φ) := by
      rw [hr, mul_assoc, crossings_mul, crossings_self, mul_one]
    show (Φ φ * Λ φ _ _)⁻¹ *
      (Φ (g.sheetFlip hx φ) * Λ (g.sheetFlip hx φ) _ _) = _
    rw [h.2, mul_inv_rev, inv_crossings, e', hΦe]
    simp only [Λ]
    rw [← crossings_mul (lam φ) (flagHeight N.piece φ) (flagHeight N.arc φ)
        (flagHeight N.point φ),
      ← crossings_mul (lam (g.sheetFlip hx φ)) (flagHeight N.point φ) (flagHeight N.arc φ)
        (flagHeight N.piece (g.sheetFlip hx φ))]
    simp only [mul_assoc]
  have hF₁ : ∀ φ, F (sidePerm x φ) = F φ := fun φ => by
    obtain ⟨h₁, h₂⟩ := N.flagHeight_piece_sideFlip φ
    show Φ φ.sideFlip * Λ φ.sideFlip (flagHeight N.point φ.sideFlip)
      (flagHeight N.piece φ.sideFlip) = Φ φ * _
    rw [hΦ, h₁, h₂]
    exact congrArg (_ * ·) (N.crossings_sideFlip hside (surrounds_self φ N.piece N.point).2
      (surrounds_self φ N.piece N.point).1)
  have hcross : ∀ φ, Λ φ.endFlip (flagHeight N.piece φ) (flagHeight N.arc φ) =
      Λ φ (flagHeight N.piece φ) (flagHeight N.arc φ) := fun φ =>
    crossings_congr fun j hj hj' =>
      hend φ j (surrounds_levels (surrounds_self φ N.piece N.arc).1
        (surrounds_self φ N.piece N.arc).2 hj hj').1
        (surrounds_levels (surrounds_self φ N.piece N.arc).1
          (surrounds_self φ N.piece N.arc).2 hj hj').2
  have hF₂ : ∀ φ, (F (endPerm x φ))⁻¹ * F (g.sheetPerm hx (endPerm x φ)) =
      (F φ)⁻¹ * F (g.sheetPerm hx φ) := fun φ => by
    have hcomm : (g.sheetFlip hx φ).endFlip = g.sheetFlip hx φ.endFlip :=
      (g.isFlagSurface hx).comm φ
    simp only [endPerm_apply, sheetPerm_apply]
    rw [hdiff, hdiff, (N.flagHeight_piece_endFlip φ).1, (N.flagHeight_piece_endFlip φ).2,
      hcross, he, ← hcomm, (N.flagHeight_piece_endFlip (g.sheetFlip hx φ)).1]
    have h := congrArg (·⁻¹) (hcross (g.sheetFlip hx φ))
    simp only [Λ, inv_crossings, (N.flagHeight_arc_sheetFlip φ).1] at h
    rw [show Λ (g.sheetFlip hx φ).endFlip = crossings (lam (g.sheetFlip hx φ).endFlip) from rfl, h]
  obtain ⟨P, hP₁, hP₀, hP⟩ := hx'.dual (g.isFlagSurface hx) H F hF₁ hF₂
  simp only [sidePerm_apply, sheetPerm_apply, endPerm_apply] at hP₁ hP₀ hP
  refine ⟨fun φ h => P φ * Λ φ (flagHeight N.piece φ) h, fun φ h hh => ?_, fun φ h hh => ?_,
    fun φ h hh => ?_, fun φ j => ?_⟩
  · beta_reduce
    rw [hP₀, (N.flagHeight_piece_endFlip φ).1]
    refine congrArg (_ * ·) (crossings_congr fun j hj hj' => ?_)
    have hl := surrounds_levels (surrounds_self φ N.piece N.arc).1 hh hj hj'
    exact hend φ j hl.1 hl.2
  · beta_reduce
    rw [hP₁, (N.flagHeight_piece_sideFlip φ).1]
    exact congrArg (_ * ·) (N.crossings_sideFlip hside (surrounds_self φ N.piece N.point).1 hh)
  · have hr := hrow φ (surrounds_self φ N.arc N.point).1 hh
    have hP' : P (g.sheetFlip hx φ) = P φ * ((F φ)⁻¹ * F (g.sheetFlip hx φ)) := by
      rw [← hP φ, mul_inv_cancel_left]
    beta_reduce
    rw [hP', hdiff]
    simp only [Λ] at hr ⊢
    simp only [mul_assoc, crossings_mul]
    rw [← hr, ← mul_assoc (crossings (lam φ) _ _), crossings_mul]
  · show P φ * Λ φ _ (j + 1) = P φ * Λ φ _ j * lam φ j
    rw [mul_assoc, ← crossings_succ (lam φ) j, crossings_mul]

end NormalSurfaces.Haken.Naming
