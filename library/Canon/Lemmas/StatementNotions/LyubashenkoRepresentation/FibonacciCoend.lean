import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.FusionMat.FibonacciModular
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.SimpleLeg
import Canon.Lemmas.TensorCat.MugerCenterSimple

/-!
# The coend of the Fibonacci category

The Fibonacci category over the complex numbers has trivial Müger centre, and the twist of its
coend `F = ∫ X ⊗ X∨` is not the identity, because `F` contains the simple object `τ`.

## Main results

* `StatementNotions.Fibonacci.hasTrivialMugerCenter`
* `StatementNotions.Fibonacci.twist_coend_ne_id`
* `StatementNotions.Fibonacci.exists_comp_whiskerLeft_twist_ne`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat FSymbol.Fibonacci

namespace StatementNotions.Fibonacci

/-- The simple object `τ`. -/
abbrev tau : Fib complexDatum := (Fib.realization complexDatum).X 1

/-- The primitive tenth root of unity has no even power `1` below the tenth. -/
theorem zeta_pow_ne_one : zeta ^ 4 ≠ 1 ∧ zeta ^ 12 ≠ 1 := by
  have h5 := pow_five_eq_neg_one zeta_cyclotomic
  have hz := zeta_cyclotomic
  constructor
  · intro h
    have h1 : zeta = -1 := by linear_combination h5 - zeta * h
    rw [h1] at hz
    norm_num at hz
  · intro h
    have h2 : zeta ^ 2 = 1 := by linear_combination h - zeta ^ 2 * (zeta ^ 5 - 1) * h5
    have h3 : 3 - 2 * zeta = 0 := by linear_combination hz - (zeta ^ 2 - zeta + 2) * h2
    have h4 : (5 : ℂ) = 0 := by linear_combination 4 * h2 + (3 + 2 * zeta) * h3
    norm_num at h4

/-- A morphism to `τ` that is fixed by the twist vanishes. -/
theorem eq_zero_of_comp_twist {Z : Fib complexDatum} {f : Z ⟶ tau}
    (h : f ≫ (Fib.twist complexDatum zeta zeta_cyclotomic).hom.app tau = f) : f = 0 := by
  rw [Fib.twist_app_obj, Linear.comp_smul] at h
  have h1 : (zeta ^ 4 - 1) • f = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    simpa [Fib.twistUnit] using h
  exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 zeta_pow_ne_one.1)

/-- The Fibonacci category has trivial Müger centre. -/
theorem hasTrivialMugerCenter : HasTrivialMugerCenter (Fib complexDatum) := by
  have := Fib.isFusion complexDatum
  have : Simple (𝟙_ (Fib complexDatum)) :=
    (Fib.realization complexDatum).simple (Fib.realization_generates complexDatum) 0
  let R := Fib.realization complexDatum
  refine (hasTrivialMugerCenter_iff_forall_simple ℂ).2 fun X hX hT => ?_
  obtain ⟨s, ⟨e⟩⟩ := R.exists_iso_of_simple (Fib.realization_generates complexDatum) X
  obtain rfl | rfl : s = 0 ∨ s = 1 := by clear e; revert s; decide
  · exact ⟨e.symm⟩
  · have h1 : (β_ tau tau).hom ≫ (β_ tau tau).hom = 𝟙 _ :=
      centralizer_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ hT tau trivial
    have h2 : R.v 1 1 0 ≫ (β_ tau tau).hom = zeta ^ 6 • R.v 1 1 0 :=
      (Fib.realization_v_braiding complexDatum zeta zeta_cyclotomic rfl 1 1 0).trans (by
        simp [rSymbol, fusion, R])
    have h3 : R.v 1 1 0 = zeta ^ 12 • R.v 1 1 0 := by
      conv_lhs => rw [← Category.comp_id (R.v 1 1 0), ← h1, reassoc_of% h2, Linear.smul_comp, h2,
        smul_smul, ← pow_add]
    have h4 : (zeta ^ 12 - 1) • R.v 1 1 0 = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
    have h5 := R.v_w 1 1 0 (by decide)
    rw [(smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 zeta_pow_ne_one.2), Limits.zero_comp] at h5
    exact absurd ((R.coeff_zero 0).symm.trans ((congrArg (R.coeff 0) h5).trans (R.coeff_id 0)))
      zero_ne_one

/-- **The twist of the coend is not the identity.** -/
theorem twist_coend_ne_id [LeftRigidCategory (Fib complexDatum)] {F : Fib complexDatum}
    {i : ∀ X : Fib complexDatum, X ⊗ (ᘁX : Fib complexDatum) ⟶ F}
    (hF : IsDualCoend (𝟭 (Fib complexDatum)) F i) :
    (Fib.twist complexDatum zeta zeta_cyclotomic).hom.app F ≠ 𝟙 F := by
  intro h
  let R := Fib.realization complexDatum
  obtain ⟨r, hr⟩ := exists_leg_retraction R.homOrthogonal
    (fun s f => ⟨R.coeff s f, R.eq_coeff_smul s f⟩)
    (FSymbol.Realization.Generates.nonempty_decomposition R
      (Fib.realization_generates complexDatum)) hF 1
  let θ : ∀ X : Fib complexDatum, X ⟶ X := fun X =>
    (Fib.twist complexDatum zeta zeta_cyclotomic).hom.app X
  have hn : ∀ {X Y : Fib complexDatum} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f := fun f =>
    (Fib.twist complexDatum zeta zeta_cyclotomic).hom.naturality f
  have h1 : θ (tau ⊗ (ᘁtau : Fib complexDatum)) = 𝟙 _ := by
    have h2 := hn (i tau)
    rw [show θ F = 𝟙 F from h, Category.comp_id] at h2
    calc θ (tau ⊗ (ᘁtau : Fib complexDatum)) = θ _ ≫ i tau ≫ r := by
          rw [hr]; exact (Category.comp_id _).symm
      _ = 𝟙 _ := by rw [← Category.assoc, ← h2]; exact hr
  let e := tensorRightHomEquiv tau (ᘁtau : Fib complexDatum) tau tau
  have h3 : e.symm (R.v 1 1 1) = 0 := eq_zero_of_comp_twist (by
    refine (hn _).trans ?_
    rw [h1, Category.id_comp])
  have h4 : R.v 1 1 1 = 0 := by
    rw [← e.apply_symm_apply (R.v 1 1 1), h3]
    simp [e, tensorRightHomEquiv]
  have h5 := R.v_w 1 1 1 (by decide)
  rw [h4, Limits.zero_comp] at h5
  exact zero_ne_one ((R.coeff_zero 1).symm.trans ((congrArg (R.coeff 1) h5).trans (R.coeff_id 1)))

/-- **A point of `F ⊗ F` that the twist of the second factor moves.** -/
theorem exists_comp_whiskerLeft_twist_ne [LeftRigidCategory (Fib complexDatum)]
    {F : Fib complexDatum} {i : ∀ X : Fib complexDatum, X ⊗ (ᘁX : Fib complexDatum) ⟶ F}
    (hF : IsDualCoend (𝟭 (Fib complexDatum)) F i) :
    ∃ v : 𝟙_ (Fib complexDatum) ⟶ F ⊗ F ⊗ 𝟙_ (Fib complexDatum),
      v ≫ F ◁ (Fib.twist complexDatum zeta zeta_cyclotomic).hom.app (F ⊗ 𝟙_ _) ≠ v := by
  let R := Fib.realization complexDatum
  let θ : ∀ X : Fib complexDatum, X ⟶ X := fun X =>
    (Fib.twist complexDatum zeta zeta_cyclotomic).hom.app X
  have hn : ∀ {X Y : Fib complexDatum} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f := fun f =>
    (Fib.twist complexDatum zeta zeta_cyclotomic).hom.naturality f
  obtain ⟨D⟩ := FSymbol.Realization.Generates.nonempty_decomposition R
    (Fib.realization_generates complexDatum) F
  obtain ⟨j, hj⟩ : ∃ j, D.idx j = 1 := by
    by_contra! hj
    refine twist_coend_ne_id hF ?_
    have h0 : ∀ j, θ (R.X (D.idx j)) = 𝟙 _ := fun j => by
      have h1 : D.idx j = 0 := by have := hj j; omega
      rw [h1]
      exact (Fib.twist_app_obj complexDatum zeta_cyclotomic 0).trans (by simp [Fib.twistUnit, R])
    change θ F = 𝟙 F
    rw [← Category.id_comp (θ F), ← D.total, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, hn, h0, Category.id_comp]
  let a : tau ⟶ F := D.incl 1 ⟨j, hj⟩
  let b : F ⟶ tau := D.proj 1 ⟨j, hj⟩
  have hab : a ≫ b = 𝟙 _ := (D.incl_proj 1 _ _).trans (if_pos rfl)
  let v : R.X 0 ⟶ F ⊗ F ⊗ 𝟙_ (Fib complexDatum) := R.v 1 1 0 ≫ (a ⊗ₘ (a ≫ (ρ_ F).inv))
  refine ⟨v, fun h => ?_⟩
  have h1 : v ≫ F ◁ θ (F ⊗ 𝟙_ _) = zeta ^ 4 • v := by
    have h2 : θ tau = zeta ^ 4 • 𝟙 tau :=
      (Fib.twist_app_obj complexDatum zeta_cyclotomic 1).trans (by simp [Fib.twistUnit])
    have h3 : ∀ (c : ℂ) (g : tau ⟶ F ⊗ 𝟙_ (Fib complexDatum)), (a ⊗ₘ (c • g)) = c • (a ⊗ₘ g) :=
      fun c g => by simp [MonoidalCategory.tensorHom_def]
    simp only [v]
    rw [Category.assoc, tensorHom_comp_whiskerLeft, hn, h2, Linear.smul_comp, Category.id_comp, h3,
      Linear.comp_smul]
  have h3 : v = 0 := by
    have h4 : (zeta ^ 4 - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_eq_zero]; exact h
    exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 zeta_pow_ne_one.1)
  have h4 : R.v 1 1 0 = v ≫ (b ⊗ₘ ((ρ_ F).hom ≫ b)) := by
    simp only [v, Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_assoc, hab]
    exact (Category.comp_id _).symm.trans (congrArg _ (id_tensorHom_id _ _).symm)
  have h5 := R.v_w 1 1 0 (by decide)
  rw [h4, h3, Limits.zero_comp, Limits.zero_comp] at h5
  exact zero_ne_one ((R.coeff_zero 0).symm.trans ((congrArg (R.coeff 0) h5).trans (R.coeff_id 0)))

end StatementNotions.Fibonacci

end
