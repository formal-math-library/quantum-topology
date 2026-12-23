import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PoleOperators
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushSteps
import Canon.Lemmas.CategoryTheory.Triangulated.TensorCoordinates

/-!
# Coefficients of maps from operators with poles

A functor on the D-modules on a curve, like the fibre at a point, carries the differential operators
near the point to an object with vectors dual to the powers of a coordinate.  These vectors give the
coefficients of maps out of its values at the operators with poles.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsPowerBasis`: vectors dual to the powers of a function.
* `SatakeTheory.CoarseFunctor.poleCoef`: the coefficients.

## Main results

* `SatakeTheory.CoarseFunctor.isPowerBasis_map_iff`: such vectors after an equivalence.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.bijective_poleCoef`: maps are determined by their
  coefficients.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.poleCoef_comp_gluedMap`: operators change the coefficients.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.poleCoef_comp_hom`: the coefficients of functions.
-/

universe w u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open ClassicalLanglands (ringRes_self)
open DerivedGeometry LaurentSeries

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  {Φ : DModule X ⥤ D} {u : D}

/-- A function on an affine open as a map from the operators to the functions there. -/
abbrev timesFunction {W : X.left.Opens} (hW : IsAffineOpen W) (f : Γ(X.left, W)) :
    extendOperators hW ⟶ (extendAffine hW).obj (DModule.structureSheaf X) :=
  timesSectionHom hW hW le_rfl (M := DModule.structureSheaf X) f

/-- **Vectors dual to the powers of a function** `s` on an affine open, in the value of a functor at
the operators there: an operator acts by the coefficients of its values at the powers. -/
structure IsPowerBasis {W : X.left.Opens} (hW : IsAffineOpen W) (Φ : DModule X ⥤ D)
    (σ : Γ(X.left, W) →+* PowerSeries k) (s : Γ(X.left, W))
    (δ : ℕ → (u ⟶ Φ.obj (extendOperators hW))) : Prop where
  bijective (Q : D) :
    Function.Bijective fun (g : Φ.obj (extendOperators hW) ⟶ Q) j => δ j ≫ g
  comp_map (P : OperatorsOn W) (j N : ℕ)
    (hN : ∀ b ≥ N, (σ (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j = 0) :
    δ j ≫ Φ.map (timesOperator hW hW le_rfl P) =
      ∑ b ∈ Finset.range N, (σ (P.1 ⟨W, le_rfl⟩ (s ^ b))).coeff j • δ b
  comp_one (j : ℕ) : δ j ≫ Φ.map (timesFunction hW 1) = 0 ↔ j ≠ 0

section Transport

variable {D' : Type*} [Category* D'] [Preadditive D'] [Linear k D'] {W : X.left.Opens}
  {hW : IsAffineOpen W} {σ : Γ(X.left, W) →+* PowerSeries k} {s : Γ(X.left, W)}
  {δ : ℕ → (u ⟶ Φ.obj (extendOperators hW))}

/-- Equivalences keep vectors dual to the powers of a function. -/
theorem isPowerBasis_map_iff {T : D ⥤ D'} [T.IsEquivalence] [T.Additive] [T.Linear k]
    {Φ' : DModule X ⥤ D'} (τ : Φ ⋙ T ≅ Φ') {u' : D'} (e : u' ≅ T.obj u) :
    IsPowerBasis hW Φ' σ s (fun j => e.hom ≫ T.map (δ j) ≫ τ.hom.app _) ↔
      IsPowerBasis hW Φ σ s δ := by
  let hT := Functor.FullyFaithful.ofFullyFaithful T
  let γ (M : DModule X) : (u ⟶ Φ.obj M) ≃ₗ[k] (u' ⟶ Φ'.obj M) :=
    { toEquiv := hT.homEquiv.trans (e.symm.homCongr (τ.app M))
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  have h {M : DModule X} (f : extendOperators hW ⟶ M) (j) :
      (e.hom ≫ T.map (δ j) ≫ τ.hom.app _) ≫ Φ'.map f = γ M (δ j ≫ Φ.map f) := by
    change _ = e.hom ≫ T.map (δ j ≫ Φ.map f) ≫ τ.hom.app M
    simp only [Category.assoc, ← τ.hom.naturality, T.map_comp, Functor.comp_map]
  have hQ (Q : D) : (Function.Bijective fun (g : Φ'.obj (extendOperators hW) ⟶ T.obj Q) j =>
      (e.hom ≫ T.map (δ j) ≫ τ.hom.app _) ≫ g) ↔
        Function.Bijective fun (g : Φ.obj (extendOperators hW) ⟶ Q) j => δ j ≫ g := by
    let β : (Φ.obj (extendOperators hW) ⟶ Q) ≃ (Φ'.obj (extendOperators hW) ⟶ T.obj Q) :=
      hT.homEquiv.trans ((τ.app _).homCongr (Iso.refl _))
    let ρ : (ℕ → (u ⟶ Q)) ≃ (ℕ → (u' ⟶ T.obj Q)) :=
      Equiv.piCongrRight fun _ => hT.homEquiv.trans (e.symm.homCongr (Iso.refl _))
    rw [← β.bijective.of_comp_iff, ← ρ.bijective.of_comp_iff' fun (g : _ ⟶ Q) j => δ j ≫ g]
    exact iff_of_eq (congrArg Function.Bijective (funext fun g => funext fun j => by simp [β, ρ]))
  refine ⟨fun hδ => ⟨fun Q => (hQ Q).1 (hδ.bijective _), fun P j N hN => (γ _).injective ?_,
    fun j => ?_⟩, fun hδ => ⟨fun Q => ?_, fun P j N hN => ?_, fun j => ?_⟩⟩
  · rw [← h, hδ.comp_map P j N hN, map_sum]
    exact Finset.sum_congr rfl fun b _ => (map_smul (γ _) _ _).symm
  · rw [← hδ.comp_one, h, EmbeddingLike.map_eq_zero_iff]
  · let i := T.objObjPreimageIso Q
    convert! (Equiv.piCongrRight fun _ => i.homToEquiv).bijective.comp
      (((hQ _).2 (hδ.bijective _)).comp i.symm.homToEquiv.bijective) using 3
    simp
  · rw [h, hδ.comp_map P j N hN, map_sum]
    exact Finset.sum_congr rfl fun b _ => map_smul (γ _) _ _
  · rw [← hδ.comp_one, h, EmbeddingLike.map_eq_zero_iff]

end Transport

section Functions

variable {W : X.left.Opens} {hW : IsAffineOpen W} {σ : Γ(X.left, W) →+* PowerSeries k}
  {s : Γ(X.left, W)} {δ : ℕ → (u ⟶ Φ.obj (extendOperators hW))} (hδ : IsPowerBasis hW Φ σ s δ)
  (hσ : σ s = PowerSeries.X)

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
include hσ in
theorem coeff_functionOperator (f : Γ(X.left, W)) (j b : ℕ) :
    (σ ((functionOperator W f).1 ⟨W, le_rfl⟩ (s ^ b))).coeff j =
      if b ≤ j then (σ f).coeff (j - b) else 0 := by
  rw [functionOperator_apply, map_mul, map_pow, hσ, PowerSeries.coeff_mul_X_pow']

include hδ hσ in
/-- The coefficients of a function. -/
theorem IsPowerBasis.comp_function (f : Γ(X.left, W)) (j : ℕ) :
    δ j ≫ Φ.map (timesFunction hW f) = (σ f).coeff j • δ 0 ≫ Φ.map (timesFunction hW 1) := by
  have e : timesFunction hW f =
      timesOperator hW hW le_rfl (functionOperator W f) ≫ timesFunction hW 1 := by
    refine Eq.trans (congrArg _ ?_) (timesOperator_comp_timesSectionHom hW hW hW le_rfl le_rfl
      (M := DModule.structureSheaf X) (functionOperator W f) (1 : Γ(X.left, W))).symm
    rw [ringRes_self]
    exact ((functionOperator_apply f 1).trans (mul_one f)).symm
  rw [e, Φ.map_comp, ← Category.assoc, hδ.comp_map _ j (j + 1) fun b hb => by
    rw [coeff_functionOperator hσ, if_neg (by omega)], Preadditive.sum_comp,
    Finset.sum_eq_single_of_mem 0 (by simp) fun b _ hb => by
      rw [Linear.smul_comp, (hδ.comp_one b).2 hb, smul_zero],
    Linear.smul_comp, coeff_functionOperator hσ, if_pos (Nat.zero_le j), Nat.sub_zero]

end Functions

variable {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  {s : Γ(X.left, W₁)} (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s)
  [∀ n : ℤ, IsIso (Φ.map (gluedSnd h₀ h₁ (polePower hs n)))]

/-- **The coefficient of degree `i`** of maps from the operators with zeros of order at least `n`,
that is with functions with poles of order at most `n` as values. -/
def poleCoef (δ : ℕ → (u ⟶ Φ.obj (extendOperators h₁))) (n i : ℤ) :
    u ⟶ Φ.obj (glued h₀ h₁ (polePower hs (-n))) :=
  if -n ≤ i then δ (i + n).toNat ≫ inv (Φ.map (gluedSnd h₀ h₁ (polePower hs (-n)))) else 0

variable (δ : ℕ → (u ⟶ Φ.obj (extendOperators h₁)))

omit [Linear k D] in
theorem poleCoef_eq_zero {n i : ℤ} (hi : i < -n) : poleCoef h₀ h₁ hs δ n i = 0 :=
  if_neg (not_le.2 hi)

omit [Linear k D] in
theorem poleCoef_comp_snd {n i : ℤ} {j : ℕ} (h : i + n = j) :
    poleCoef h₀ h₁ hs δ n i ≫ Φ.map (gluedSnd h₀ h₁ (polePower hs (-n))) = δ j := by
  rw [poleCoef, if_pos (by omega), h, Int.toNat_natCast, Category.assoc]
  exact (congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)

variable {δ} {σ : Γ(X.left, W₁) →+* PowerSeries k} (hδ : IsPowerBasis h₁ Φ σ s δ)

include hδ

/-- **Operators change the coefficients** of maps by the coefficients of their values at the powers
of the coordinate. -/
theorem IsPowerBasis.poleCoef_comp_gluedMap {n l d : ℤ} (hl : n + d = l) {P₀ : OperatorsOn W₀}
    {P₁ : OperatorsOn W₁} (e : resOperators inf_le_left P₀ * polePower hs (-n) =
      polePower hs (-l) * resOperators inf_le_right P₁) {m : ℤ → ℤ → k}
    (hm : ∀ j b : ℕ, (σ (P₁.1 ⟨W₁, le_rfl⟩ (s ^ b))).coeff j =
      if b ≤ j then m (j - l) (b - n) else 0) (i : ℤ) :
    poleCoef h₀ h₁ hs δ l i ≫ Φ.map (gluedMap h₀ h₁ e) =
      ∑ j ∈ Finset.Icc (-n) (i + d), m i j • poleCoef h₀ h₁ hs δ n j := by
  obtain hi | hi := lt_or_ge i (-l)
  · rw [poleCoef_eq_zero _ _ _ _ hi, zero_comp, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + l by omega)
  rw [← cancel_mono (Φ.map (gluedSnd h₀ h₁ (polePower hs (-n)))), Category.assoc, ← Φ.map_comp,
    gluedMap_snd, Φ.map_comp, ← Category.assoc]
  refine (congrArg (· ≫ _) (poleCoef_comp_snd h₀ h₁ hs δ hj)).trans ?_
  rw [hδ.comp_map P₁ j (j + 1) fun b hb => by rw [hm, if_neg (by omega)], Preadditive.sum_comp]
  refine Finset.sum_nbij' (fun b => (b : ℤ) - n) (fun c => (c + n).toNat) (fun b hb => ?_)
    (fun c hc => ?_) (fun b _ => by omega) (fun c hc => ?_) fun b hb => ?_
  · rw [Finset.mem_range] at hb
    rw [Finset.mem_Icc]
    omega
  · rw [Finset.mem_Icc] at hc
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_Icc] at hc
    omega
  · rw [Finset.mem_range] at hb
    rw [Linear.smul_comp, hm, if_pos (by omega), show (j : ℤ) - l = i by omega]
    exact congrArg _ (poleCoef_comp_snd h₀ h₁ hs δ (sub_add_cancel _ _)).symm

variable (hσ : σ s = PowerSeries.X)

include hσ

/-- Smaller bounds for the poles have the same coefficients. -/
theorem IsPowerBasis.poleCoef_comp_map {n m : ℤ} (h : -m ≤ -n) (i : ℤ) :
    poleCoef h₀ h₁ hs δ m i ≫ Φ.map (gluedMap h₀ h₁ (polePower_mul hs h)) =
      poleCoef h₀ h₁ hs δ n i := by
  have e := hδ.poleCoef_comp_gluedMap h₀ h₁ hs (add_sub_cancel n m) (polePower_mul hs h)
    (m := fun i j => if i = j then 1 else 0) (fun j b => ?_) i
  · refine e.trans ?_
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_Icc]
    split_ifs with hi
    · rfl
    · exact (poleCoef_eq_zero h₀ h₁ hs δ (by omega)).symm
  · rw [coeff_functionOperator hσ, map_pow, hσ]
    by_cases hb : b ≤ j
    · rw [if_pos hb, if_pos hb, PowerSeries.coeff_X_pow]
      exact if_congr (by omega) rfl rfl
    · rw [if_neg hb, if_neg hb]

/-- The coefficients of functions on the neighbourhood of the point. -/
theorem IsPowerBasis.poleCoef_comp_function (n i : ℤ) (f : Γ(X.left, W₁)) :
    poleCoef h₀ h₁ hs δ n i ≫ Φ.map (gluedSnd h₀ h₁ (polePower hs (-n)) ≫ timesFunction h₁ f) =
      (σ f : k⸨X⸩).coeff (i + n) • δ 0 ≫ Φ.map (timesFunction h₁ 1) := by
  rw [PowerSeries.coeff_coe]
  split_ifs with hi
  · rw [poleCoef_eq_zero _ _ _ _ (by omega), zero_comp, zero_smul]
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hi)
    rw [Φ.map_comp, ← Category.assoc, hj]
    exact (congrArg (· ≫ _) (poleCoef_comp_snd h₀ h₁ hs δ hj)).trans (hδ.comp_function hσ f j)

/-- The coefficients of the powers of the coordinate. -/
theorem IsPowerBasis.poleCoef_comp_pow (n l : ℤ) (i : ℕ) :
    poleCoef h₀ h₁ hs δ n l ≫ Φ.map (gluedSnd h₀ h₁ (polePower hs (-n)) ≫
      timesFunction h₁ (s ^ i)) = if l + n = i then δ 0 ≫ Φ.map (timesFunction h₁ 1) else 0 := by
  refine (hδ.poleCoef_comp_function h₀ h₁ hs hσ n l (s ^ i)).trans ?_
  rw [map_pow, hσ, PowerSeries.coeff_coe, PowerSeries.coeff_X_pow]
  by_cases h : l + n = i
  · rw [if_pos h, if_neg (by omega), if_pos (by omega)]
    exact one_smul _ _
  · rw [if_neg h]
    refine (congrArg (· • _) ?_).trans (zero_smul k _)
    split_ifs <;> first | rfl | omega

omit hσ

/-- **Maps are determined by their coefficients**, which are arbitrary. -/
theorem IsPowerBasis.bijective_poleCoef (n : ℤ) (Q : D) : Function.Bijective
    fun (g : Φ.obj (glued h₀ h₁ (polePower hs (-n))) ⟶ Q) (i : ULift.{w} ℕ) =>
      poleCoef h₀ h₁ hs δ n (i.down - n) ≫ g := by
  let e := asIso (Φ.map (gluedSnd h₀ h₁ (polePower hs (-n))))
  have h (g : Φ.obj (glued h₀ h₁ (polePower hs (-n))) ⟶ Q) (i : ℕ) :
      δ i ≫ e.inv ≫ g = poleCoef h₀ h₁ hs δ n (i - n) ≫ g := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) ((Iso.comp_inv_eq _).2 ?_))
    exact (poleCoef_comp_snd h₀ h₁ hs δ (sub_add_cancel _ _)).symm
  have := (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl _)).bijective.comp
    ((hδ.bijective Q).comp e.symm.homFromEquiv.symm.bijective)
  convert! this using 3 with g i
  exact (h g i.down).symm

section Hom

variable [AlgebraicGeometry.IsIntegral X.left] [Nonempty W₀] [Nonempty W₁]
  [Nonempty (W₀ ⊓ W₁ : X.left.Opens)] {E : X.left.functionField →+* k⸨X⸩}
  (hE : ∀ f, E (X.left.germToFunctionField W₁ f) = σ f) (hW : W₀ ⊔ W₁ = ⊤) {n : ℤ}
  {g₀ : (glued h₀ h₁ (polePower hs (-n))).obj.val.obj (op W₀)}
  {g₁ : (glued h₀ h₁ (polePower hs (-n))).obj.val.obj (op W₁)}
  (hg₀ : (gluedFst h₀ h₁ (polePower hs (-n))).hom.val.app (op W₀) g₀ = (1 : OperatorsOn (W₀ ⊓ W₀)))
  (hg₁ : (gluedSnd h₀ h₁ (polePower hs (-n))).hom.val.app (op W₁) g₁ = (1 : OperatorsOn (W₁ ⊓ W₁)))

include hσ hE hW hg₀ hg₁ in
/-- **The coefficients of maps to the functions** are those of the function on the complement of the
point. -/
theorem IsPowerBasis.poleCoef_comp_hom
    (l : glued h₀ h₁ (polePower hs (-n)) ⟶ DModule.structureSheaf X) (i : ℤ) :
    poleCoef h₀ h₁ hs δ n i ≫ Φ.map (l ≫ extendUnit h₁ _) =
      (E (X.left.germToFunctionField W₀ (poleFunction h₀ h₁ hs g₀ l))).coeff i •
        δ 0 ≫ Φ.map (timesFunction h₁ 1) := by
  obtain ⟨l', hl₀, hl₁⟩ := exists_glued_hom h₀ h₁ hW _ _
    (resHom_app_eq h₀ h₁ (σ := polePower hs (-n)) (Units.isUnit _) hg₀ hg₁ l)
  have e : l' = l := glued_hom_ext_of_generators h₀ h₁ (Units.isUnit _) hg₀ hg₁ hW
    (app_eq_of_comp_extendUnit h₀ hg₀ hl₀) (app_eq_of_comp_extendUnit h₁ hg₁ hl₁)
  subst e
  obtain ⟨m₁, hm₁, h⟩ : ∃ m₁ : Γ(X.left, W₁),
      l' ≫ extendUnit h₁ _ = gluedSnd h₀ h₁ _ ≫ timesFunction h₁ m₁ ∧
      restrictSections X (inf_le_left : W₀ ⊓ W₁ ≤ W₀) (poleFunction h₀ h₁ hs g₀ l') =
        (((isUnit_restrictSections hs).unit ^ (-n) : Γ(X.left, W₀ ⊓ W₁)ˣ) : Γ(X.left, W₀ ⊓ W₁)) *
          restrictSections X inf_le_right m₁ :=
    ⟨_, hl₁, restrictSections_poleFunction h₀ h₁ hs hg₀ hg₁ l'⟩
  rw [hm₁]
  refine (hδ.poleCoef_comp_function h₀ h₁ hs hσ n i m₁).trans (congrArg (· • _) ?_)
  let V := W₀ ⊓ W₁
  let i₀ := E.comp (X.left.germToFunctionField V).hom
  let v := (isUnit_restrictSections hs).unit
  have hv : i₀ ↑(v ^ (-n)) = HahnSeries.single (-n) 1 := by
    have h1 : i₀ v = HahnSeries.single 1 1 :=
      (congrArg E (germToFunctionField_restrictSections inf_le_right s)).trans
        ((hE s).trans ((congrArg _ hσ).trans HahnSeries.ofPowerSeries_X))
    have h2 : i₀ ↑(v ^ (-n)) = i₀ v ^ (-n) :=
      (congrArg Units.val (map_zpow (Units.map i₀.toMonoidHom) v (-n))).trans
        (Units.val_zpow_eq_zpow_val _ _)
    exact h2.trans ((congrArg (· ^ (-n)) h1).trans (RatFunc.single_zpow (-n)).symm)
  have h' := congrArg i₀ h
  rw [map_mul, hv] at h'
  rw [← hE, ← germToFunctionField_restrictSections (inf_le_left : W₀ ⊓ W₁ ≤ W₀),
    ← germToFunctionField_restrictSections (inf_le_right : W₀ ⊓ W₁ ≤ W₁)]
  refine Eq.trans ?_ (congrArg (fun x : k⸨X⸩ => x.coeff i) h').symm
  rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  rfl

end Hom

end SatakeTheory.CoarseFunctor

end
