/-
The Thurston norm is subadditive.
-/
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.ChiMinus
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.GeneralPosition
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SheetMul
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SideMap
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothDualSurface

/-!
# Subadditivity of the Thurston norm

Two classes of a compact oriented 3-manifold have least dual surfaces that are regular fibres of
smooth maps to the circle.  Put in general position in a side model, their double curve sum is a
regular fibre of a map in the class of the product, of complexity at most the sum.

## Main results

* `Manifold3.exists_dualSurface_le`: the norm is attained.
* `Manifold3.thurstonNormOfHom_mul_le`: `x(φ + ψ) ≤ x(φ) + x(ψ)`.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff unitInterval

namespace Manifold3

open DoubleSum Canon.Sutured

variable {N : Type} [TopologicalSpace N] {x₀ : N}

/-- A norm of at most `m` is shown by a dual surface of complexity at most `m`. -/
theorem exists_dualSurface_le {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {m : ℕ}
    (h : thurstonNormOfHom φ ≤ m) :
    ∃ (S : Set N) (c : ℕ), IsDualSurface φ S ∧ Surface.HasChiMinus S c ∧ c ≤ m := by
  by_contra! hno
  have hlow : ((m + 1 : ℕ) : ℕ∞) ≤ thurstonNormOfHom φ :=
    le_iInf₂ fun S c => le_iInf₂ fun hS hc => by exact_mod_cast hno S c hS hc
  have : m + 1 ≤ m := by exact_mod_cast hlow.trans h
  omega

variable [T2Space N] [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **Subadditivity** (Thurston).  The norm of a sum of two classes of a compact oriented
3-manifold is at most the sum of their norms. -/
theorem thurstonNormOfHom_mul_le (o : Manifold.Orientation (𝓡∂ 3) N)
    (φ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ) :
    thurstonNormOfHom (φ * ψ) ≤ thurstonNormOfHom φ + thurstonNormOfHom ψ := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o φ)
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 (thurstonNormOfHom_ne_top_of_compact o ψ)
  rw [← ha, ← hb]
  obtain ⟨S, c, hS, hc, hca⟩ := exists_dualSurface_le ha.ge
  obtain ⟨T, d, hT, hd, hdb⟩ := exists_dualSurface_le hb.ge
  obtain ⟨f, hf, hfr, hfw, -, hfc⟩ := hS.exists_smooth hc
  obtain ⟨g, hg, hgr, hgw, -, hgc⟩ := hT.exists_smooth hd
  obtain ⟨X, _, _, _, _, _, _, h, s, r, Φ, Ψ, hm, hor, hΦ, hΦn, hΦf, hΨ, hΨn, hΨg⟩ :=
    exists_isSideModel_pair o hf hg
  have hΦs := hm.isSideSheet hΦ hΦn hΦf hfr
  have hΨs := hm.isSideSheet hΨ hΨn hΨg hgr
  obtain ⟨w, -, hcross, ⟨e⟩⟩ := hΦs.exists_isCrossing hΨs one_pos
  obtain ⟨u, hu, hP, hPE⟩ := exists_sheet_mul hor hcross
    (.of_hasChiMinus (hfc.of_homeomorph (hm.sheetHomeomorph hΦf).symm))
    (.of_hasChiMinus ((hgc.of_homeomorph (hm.sheetHomeomorph hΨg).symm).of_homeomorph e))
  have hθ : Continuous fun y => w + u (s y) :=
    continuous_const.add (hu.continuous.comp hm.contMDiff.continuous)
  let G : C(N, Circle) := ⟨fun y => f y * g y * Circle.exp (2 * π * (w + u (s y))),
    (f.continuous.mul g.continuous).mul (Circle.exp.continuous.comp (hθ.const_mul _))⟩
  have hG : ∀ y, turn (fun x => Φ x * turn Ψ (fun _ => w) x) u (s y) = (G y : ℂ) := fun y => by
    show Φ (s y) * (Ψ (s y) * _) * _ = ((f y * g y * _ : Circle) : ℂ)
    rw [hΦf, hΨg, mul_add, Circle.exp_add]
    simp only [Circle.coe_mul]
    ring
  have hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (G y : ℂ) := by
    rw [← funext hG]
    exact hP.contMDiff.comp hm.contMDiff
  have hGr : ∀ y, G y = 1 → ∃ v : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint y → v 0 = 0) ∧ Circle.angularSpeed (𝓡∂ 3) G y v ≠ 0 :=
    fun y hy => by
      obtain ⟨v, hv0, hv⟩ := hm.regular_fibre hG hP hy
      exact ⟨v, hv0, by rw [angularSpeed_eq_mfderiv_im hy]; exact hv⟩
  have hhom : (f * g).Homotopic G :=
    ⟨{ toFun := fun p : I × N => f p.2 * g p.2 * Circle.exp (p.1 * (2 * π * (w + u (s p.2))))
       continuous_toFun := ((f.continuous.comp continuous_snd).mul
         (g.continuous.comp continuous_snd)).mul (Circle.exp.continuous.comp
           ((continuous_subtype_val.comp continuous_fst).mul
             ((hθ.const_mul _).comp continuous_snd)))
       map_zero_left := fun y => by simp
       map_one_left := fun y => by simp [G] }⟩
  have hGw : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (G x₀) (FundamentalGroup.map G x₀ γ) = (φ * ψ) γ := fun γ => by
    rw [← Circle.windingNumber_eq_of_homotopic_maps hhom, Circle.windingNumber_mul_apply,
      MonoidHom.mul_apply, hfw, hgw]
  obtain ⟨k, hk, hle⟩ := exists_thurstonNormOfHom_le_of_regular o hGs 1 hGr hGw
  refine hle.trans ?_
  have : k ≤ c + d := hPE.le_of_hasChiMinus hP.isCompact_sheet
    (hk.of_homeomorph (hm.sheetHomeomorph (f := G) hG).symm)
  exact_mod_cast this.trans (add_le_add hca hdb)

end Manifold3

end
