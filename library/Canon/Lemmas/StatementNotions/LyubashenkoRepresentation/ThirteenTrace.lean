import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ThirteenTorus
import Mathlib.LinearAlgebra.Trace

/-!
# The twist and its inverse are not projectively conjugate

For the modular category of `ℤ/3` the twist of the coend acts on the points of the coend with the
eigenvalues `1, 3, 3` and its inverse with `1, 9, 9`, so no multiple of one is conjugate to the
other.

## Main results

* `StatementNotions.actionThirteen_twist_ne_conj_inv`
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

namespace StatementNotions

open TensorCat TensorCat.VecG Lyubashenko.Graded

attribute [local instance] fact_prime_thirteen

/-- An automorphism of order three with the trace `7` whose inverse has the trace `6` is not
projectively conjugate to its inverse. -/
theorem mk_ne_conj_inv {V : Type*} [AddCommGroup V] [Module (ZMod 13) V] {t : V ≃ₗ[ZMod 13] V}
    (h3 : t ^ 3 = 1) (h7 : LinearMap.trace (ZMod 13) V t = 7)
    (h6 : LinearMap.trace (ZMod 13) V (t⁻¹ : V ≃ₗ[ZMod 13] V) = 6)
    (x : LinearEquiv.ProjGenLinGroup (ZMod 13) V) :
    (QuotientGroup.mk t : LinearEquiv.ProjGenLinGroup (ZMod 13) V) ≠
      x * (QuotientGroup.mk t)⁻¹ * x⁻¹ := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  intro h
  obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1
    (h : (QuotientGroup.mk t : LinearEquiv.ProjGenLinGroup (ZMod 13) V) =
      QuotientGroup.mk (g * t⁻¹ * g⁻¹))
  have hc' : ((g * t⁻¹ * g⁻¹ : V ≃ₗ[ZMod 13] V) : V →ₗ[ZMod 13] V) = (c : ZMod 13) • t :=
    LinearMap.ext hc
  have h1 := congrArg (LinearMap.trace (ZMod 13) V) hc'
  rw [show ((g * t⁻¹ * g⁻¹ : V ≃ₗ[ZMod 13] V) : V →ₗ[ZMod 13] V) = g.conj (t⁻¹ : V ≃ₗ[ZMod 13] V)
    from rfl, LinearMap.trace_conj', h6, map_smul, h7, smul_eq_mul] at h1
  have h2 : ∀ v, (g * t⁻¹ * g⁻¹) ^ 3 • v = (c : ZMod 13) ^ 3 • (t ^ 3) v := fun v => by
    simp only [pow_succ, pow_zero, one_mul]
    change (g * t⁻¹ * g⁻¹) ((g * t⁻¹ * g⁻¹) ((g * t⁻¹ * g⁻¹) v)) = _ • t (t (t v))
    rw [hc, hc, hc]
    simp [smul_smul, Units.smul_def, mul_assoc]
  have h4 : (g * t⁻¹ * g⁻¹) ^ 3 = 1 := by rw [conj_pow, inv_pow, h3]; group
  have h5 : ∀ v : V, v = (c : ZMod 13) ^ 3 • v := fun v => by
    have := h2 v
    rw [h4, h3] at this
    exact this
  have h8 : (c : ZMod 13) ^ 3 = -1 :=
    (show ∀ x : ZMod 13, 6 = x * 7 → x ^ 3 = -1 by decide) _ h1
  have h9 : ∀ v : V, v = 0 := fun v => by
    have h10 : (2 : ZMod 13) • v = 0 := by
      rw [two_smul]
      nth_rw 1 [h5 v]
      rw [h8, neg_one_smul, neg_add_cancel]
    exact (smul_eq_zero.1 h10).resolve_left (by decide)
  have h11 : (t : V →ₗ[ZMod 13] V) = 0 := LinearMap.ext fun v => h9 _
  rw [h11, map_zero] at h7
  exact absurd h7 (by decide)

/-- The coordinates of a point of the coend. -/
def pointsThirteen :
    (𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen)) ⟶ thirteenCoend ⊗ 𝟙_ _) ≃ₗ[ZMod 13]
      (Multiplicative (ZMod 3) → ZMod 13) where
  toFun v g := mat v PUnit.unit ((g, PUnit.unit) : Multiplicative (ZMod 3) × PUnit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ofMat (Y := thirteenCoend ⊗ 𝟙_ _)
    (Matrix.of fun (_ : PUnit) (p : Multiplicative (ZMod 3) × PUnit) => w p.1)
    fun _ _ h => absurd (mul_one (1 : Multiplicative (ZMod 3))).symm h
  left_inv _ := hom_ext fun _ _ => rfl
  right_inv _ := rfl

/-- The action of a diagonal automorphism has the sum of its entries as its trace. -/
theorem trace_diagonal {z : thirteenCoend ≅ thirteenCoend} {s : Multiplicative (ZMod 3) → ZMod 13}
    (hz : ∀ g h : Multiplicative (ZMod 3), mat z.hom g h = if g = h then s g else 0) :
    LinearMap.trace (ZMod 13) _ (Linear.homCongr (ZMod 13)
      (Iso.refl (𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen)))) (z ▷ᵢ 𝟙_ _)).toLinearMap =
        ∑ g, s g := by
  rw [← LinearMap.trace_conj' _ pointsThirteen,
    show pointsThirteen.conj _ = (Matrix.diagonal s).toLin' from LinearMap.ext fun v => ?_,
    Matrix.trace_toLin'_eq, Matrix.trace_diagonal]
  funext g
  change mat ((𝟙 _ ≫ pointsThirteen.symm v) ≫ z.hom ▷ 𝟙_ _) PUnit.unit _ = _
  rw [Category.id_comp, mat_comp_apply, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have h : ∀ p : Multiplicative (ZMod 3) × PUnit.{1}, mat (z.hom ▷ 𝟙_ _) p (g, PUnit.unit) =
      if p.1 = g then s p.1 else 0 := fun p => (mat_whiskerRight _ _ _ _).trans
    ((if_pos (Subsingleton.elim (α := PUnit.{1}) _ _)).trans (hz _ _))
  change ∑ p : Multiplicative (ZMod 3) × PUnit.{1}, _ = _
  refine (Finset.sum_congr rfl fun p _ => congrArg (v p.1 * ·) (h p)).trans ?_
  simp [Fintype.sum_prod_type, mul_comm]

/-- **The twist of the coend is not projectively conjugate to its inverse** on the points. -/
theorem actionThirteen_twist_ne_conj_inv (x : LinearEquiv.ProjGenLinGroup (ZMod 13)
    (𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen)) ⟶ thirteenCoend ⊗ 𝟙_ _)) :
    actionThirteen (coendTwistIso cyclicThirteen) ≠
      x * (actionThirteen (coendTwistIso cyclicThirteen))⁻¹ * x⁻¹ := by
  have h3 : (coendTwistIso cyclicThirteen).hom ≫ (coendTwistIso cyclicThirteen).hom ≫
      (coendTwistIso cyclicThirteen).hom = 𝟙 _ := by
    rw [coendTwistIso, monoIso_hom, mono_comp_mono, mono_comp_mono, id_eq_mono]
    exact mono_congr (fun _ => rfl) (by decide)
  refine mk_ne_conj_inv (LinearEquiv.ext fun v => ?_)
    ((trace_diagonal (mat_coendTwistIso cyclicThirteen)).trans (by decide)) ?_ x
  · simp only [pow_succ, pow_zero, one_mul, LinearEquiv.mul_apply, Linear.homCongr_apply,
      whiskerRightIso_hom, Iso.refl_inv, Category.id_comp, Category.assoc, ← comp_whiskerRight, h3]
    exact (congrArg _ (id_whiskerRight _ _)).trans (Category.comp_id v)
  · refine ((congrArg _ (LinearMap.ext fun v => ?_)).trans
      (trace_diagonal (z := (coendTwistIso cyclicThirteen).symm)
        (s := fun g => ((cyclicThirteen.1.2 g g)⁻¹ : (ZMod 13)ˣ)) fun _ _ => rfl)).trans (by decide)
    change 𝟙 _ ≫ v ≫ _ = (𝟙 _ ≫ v) ≫ _
    simp

end StatementNotions

end
