/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.MatrixFactorization.WeightedCechSwitch
import Canon.Lemmas.OblomkovRozansky.CechHomotopy
import Canon.Lemmas.OblomkovRozansky.FactorisationCech

/-!
# Homotopy invariance of the Čech complexes of factorisations

Maps of modules with weights that keep the weights and are inverse to each other up to homotopies
shifting the weights by that of the differential identify the homologies of the Čech complexes.
So factorisations isomorphic in the homotopy category, in particular by an isomorphism with
constant coefficients, have the same Čech homology on every cover.

## Main results

* `LocalizedCech.WeightedModule.nonempty_homology_of_homotopyInverse`: the statement for modules
  with weights.
* `MatrixFactorization.EquivariantFactorization.nonempty_cechHomology_of_iso`: factorisations
  isomorphic up to homotopy.
* `MatrixFactorization.ConstantIso.nonempty_cechHomology`: constant coefficients.
-/

noncomputable section

open Finset MvPolynomial

namespace LocalizedCech.WeightedModule

open OblomkovRozansky (CechHomotopy.cochainHomotopy CechHomotopy.sub_cochainMap_cochainMap)

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  {M M' : WeightedModule χ δ} {f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier}
  {g : M'.carrier →ₗ[MvPolynomial ι ℂ] M.carrier}

theorem ShiftsWeights.cochainMap_mem_graded_one (hf : ShiftsWeights f 1) {I : Finset ι}
    {c : Γ →* ℂˣ} {x : M.Cochain} (hx : x ∈ M.graded I c) :
    cochainMap f x ∈ M'.graded I c := by
  rw [show c = c * 1 from MonoidHom.ext fun s => by simp]
  exact hf.cochainMap_mem_graded hx

/-- A cycle differs by a boundary from its image under two maps inverse up to homotopy. -/
theorem sub_cochainMap_cochainMap_mem_boundaries (h : Module.End (MvPolynomial ι ℂ) M.carrier)
    (hh : M.differential * h + h * M.differential = LinearMap.id - g.comp f)
    (hw : ShiftsWeights (M := M) (M' := M) h δ) {I : Finset ι} {c : Γ →* ℂˣ} {x : M.Cochain}
    (hx : x ∈ M.cycles I c) : x - cochainMap g (cochainMap f x) ∈ M.boundaries I c := by
  let v : ι → MvPolynomial ι ℂ := fun i => X i
  let K := CechHomotopy.cochainHomotopy v M.toLocal h
  have hK : ∀ (y : M.Cochain) J, y J = 0 → K y J = 0 := fun y J hy => by
    show (-1 : MvPolynomial ι ℂ) ^ J.card • _ = (0 : M.Local J)
    rw [hy, map_zero, smul_zero]
  have hmem : K x ∈ M.graded I (c * δ) := by
    have hh' := hw.cochainMap_mem_graded hx.1
    refine ⟨fun J hJ => hK x J (hx.1.1 J hJ), fun J => ?_⟩
    show (-1 : MvPolynomial ι ℂ) ^ J.card • cochainMap (M' := M) h x J ∈ _
    rcases neg_one_pow_eq_or (MvPolynomial ι ℂ) J.card with e | e <;> rw [e]
    · rw [one_smul]; exact hh'.2 J
    · rw [neg_one_smul]; exact neg_mem (hh'.2 J)
  refine Submodule.mem_map.2 ⟨K x, hmem, funext fun J => ?_⟩
  have e := congrFun (CechHomotopy.sub_cochainMap_cochainMap v M.toLocal M'.toLocal hh x) J
  by_cases hJ : J ∈ cover I
  · have h0 : M.cochainDifferential x J = 0 := by
      have := congrFun (show M.coverDifferential I x = 0 from hx.2) J
      rwa [coverDifferential_apply, proj_apply_of_mem hJ] at this
    have e' : (x - cochainMap g (cochainMap f x)) J =
        M.cochainDifferential (K x) J + K (M.cochainDifferential x) J := e
    rw [coverDifferential_apply, proj_apply_of_mem hJ, e', hK _ J h0, add_zero]
  · rw [coverDifferential_apply, proj_apply_of_notMem hJ, Pi.sub_apply, cochainMap_apply,
      cochainMap_apply, hx.1.1 J hJ, map_zero, map_zero, sub_zero]

/-- **Maps inverse up to homotopy identify the homologies.** -/
theorem nonempty_homology_of_homotopyInverse
    (hf : ∀ m, f (M.differential m) = M'.differential (f m))
    (hg : ∀ m, g (M'.differential m) = M.differential (g m))
    (hfw : ShiftsWeights f 1) (hgw : ShiftsWeights g 1)
    {h : Module.End (MvPolynomial ι ℂ) M.carrier}
    (hh : M.differential * h + h * M.differential = LinearMap.id - g.comp f)
    (hw : ShiftsWeights (M := M) (M' := M) h δ)
    {h' : Module.End (MvPolynomial ι ℂ) M'.carrier}
    (hh' : M'.differential * h' + h' * M'.differential = LinearMap.id - f.comp g)
    (hw' : ShiftsWeights (M := M') (M' := M') h' δ) (I : Finset ι) (c : Γ →* ℂˣ) :
    Nonempty (M.Homology I c ≃ₗ[ℂ] M'.Homology I c) := by
  have cycle : ∀ {N N' : WeightedModule χ δ} (u : N.carrier →ₗ[MvPolynomial ι ℂ] N'.carrier),
      (∀ m, u (N.differential m) = N'.differential (u m)) → ShiftsWeights u 1 →
      ∀ x ∈ N.cycles I c, cochainMap u x ∈ N'.cycles I c := fun u hu huw x hx =>
    ⟨huw.cochainMap_mem_graded_one hx.1, by
      refine LinearMap.mem_ker.2 ?_
      rw [← cochainMap_coverDifferential hu, LinearMap.mem_ker.1 hx.2, map_zero]⟩
  have bound : ∀ {N N' : WeightedModule χ δ} (u : N.carrier →ₗ[MvPolynomial ι ℂ] N'.carrier),
      (∀ m, u (N.differential m) = N'.differential (u m)) → ShiftsWeights u 1 →
      ∀ x ∈ N.boundaries I c, cochainMap u x ∈ N'.boundaries I c := fun u hu huw x hx => by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map.2 ⟨_, huw.cochainMap_mem_graded_one hy,
      (cochainMap_coverDifferential hu _ _).symm⟩
  let F : M.Homology I c →ₗ[ℂ] M'.Homology I c :=
    Submodule.mapQ _ _ (((cochainMap f).restrictScalars ℂ).restrict (cycle f hf hfw))
      fun x hx => bound f hf hfw _ hx
  let G : M'.Homology I c →ₗ[ℂ] M.Homology I c :=
    Submodule.mapQ _ _ (((cochainMap g).restrictScalars ℂ).restrict (cycle g hg hgw))
      fun x hx => bound g hg hgw _ hx
  refine ⟨LinearEquiv.ofLinearMap F G (LinearMap.ext fun a => ?_) (LinearMap.ext fun a => ?_)⟩
  · induction a using Submodule.Quotient.induction_on with
    | _ x =>
      refine Eq.symm ((Submodule.Quotient.eq _).2 ?_)
      exact sub_cochainMap_cochainMap_mem_boundaries h' hh' hw' x.2
  · induction a using Submodule.Quotient.induction_on with
    | _ x =>
      refine Eq.symm ((Submodule.Quotient.eq _).2 ?_)
      exact sub_cochainMap_cochainMap_mem_boundaries h hh hw x.2

end LocalizedCech.WeightedModule

namespace MatrixFactorization

open BorelSpace CategoryTheory LocalizedCech

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {P Q : MixedFactorization S F}

namespace EquivariantFactorization

variable {p : ℤ} {f : S.Field P.carrier Q.carrier}
  (hf : S.IsHomogeneous P.rep P.sign Q.rep Q.sign p f)
include hf

theorem act_mem_fixedCochains {m : Finset (Root n ℓ) → S.Point → P.carrier}
    (hm : m ∈ S.fixedCochains P.rep) : S.act P.sign Q.sign f m ∈ S.fixedCochains Q.rep := by
  refine ⟨act_mem_cochains hf.regular hm.1, fun g => ?_⟩
  have e := act_formRep ((g, 1, 1) : StrongGroup G n ℓ) P.sign_sign hf m
  rw [hm.2 g] at e
  simpa using e.symm

variable {ι : Type} (φ : S.CoverFamily ι)

/-- A homogeneous field as a map of Čech modules. -/
def fieldMap :
    (P.cechModule φ).carrier →ₗ[MvPolynomial ι ℂ] (Q.cechModule φ).carrier where
  toFun (m : S.fixedCochains P.rep) :=
    (⟨S.act P.sign Q.sign f m.1, act_mem_fixedCochains hf m.2⟩ : S.fixedCochains Q.rep)
  map_add' m m' := Subtype.ext (BorelSpace.act_add _ _ _)
  map_smul' a m := Subtype.ext (funext fun T => funext fun z => by
    show S.act P.sign Q.sign f (S.potentialMul (φ.eval a : S.Point → ℂ) m.1) T z =
      (φ.eval a : S.Point → ℂ) z • S.act P.sign Q.sign f m.1 T z
    simp only [act, Forms.mul, potentialMul, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _)

/-- It shifts the weights by the power of that of the differential of its degree. -/
theorem shiftsWeights_fieldMap [LinearOrder ι] (w : ScaledTorus n ℓ × ℤˣ →* ℂˣ)
    (hw : ∀ x, w x = degreeCharacter n ℓ p x) :
    WeightedModule.ShiftsWeights (fieldMap hf φ) w := by
  have key : ∀ s (m : Finset (Root n ℓ) → S.Point → P.carrier),
      formsAction S Q.rep s (S.act P.sign Q.sign f m) =
        ((s.2.2 : ℂ) ^ (-p)) • S.act P.sign Q.sign f (formsAction S P.rep s m) := fun s m => by
    have e := act_formRep ((1 : G), s) P.sign_sign hf m
    show S.formRep Q.rep ((1 : G), s) _ = _ • S.act P.sign Q.sign f (S.formRep P.rep ((1 : G), s) m)
    rw [e, smul_smul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Units.ne_zero _)), one_smul]
    rfl
  rintro ⟨s, u⟩ (m : S.fixedCochains P.rep)
  refine Subtype.ext ?_
  show (Q.fixedAction (s, u)
      ⟨S.act P.sign Q.sign f m.1, act_mem_fixedCochains hf m.2⟩).1 =
    (w (s, u) : ℂ) • S.act P.sign Q.sign f (P.fixedAction (s, u) m).1
  rw [hw]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [fixedAction_one_right, fixedAction_one_right, key]
    simp [degreeCharacter]
  · rw [fixedAction_neg_one, fixedAction_neg_one, totalSign_act P.sign_sign hf.parity, map_smul,
      key, smul_smul]
    simp [degreeCharacter, mul_comm]

end EquivariantFactorization

namespace EquivariantFactorization

variable {ι : Type} [LinearOrder ι]

omit [LinearOrder ι] in
theorem fieldMap_differential (f : P ⟶ Q) (φ : S.CoverFamily ι) (m : (P.cechModule φ).carrier) :
    fieldMap f.homogeneous φ ((P.cechModule φ).differential m) =
      (Q.cechModule φ).differential (fieldMap f.homogeneous φ m) :=
  Subtype.ext (f.comm _ (Subtype.prop (p := (· ∈ S.fixedCochains P.rep)) m).1)

theorem fieldMap_homotopy {f : P ⟶ Q} {g : Q ⟶ P} (φ : S.CoverFamily ι)
    (e : homotopic (𝟙 P) (f ≫ g)) :
    ∃ h : Module.End (MvPolynomial ι ℂ) (P.cechModule φ).carrier,
      (P.cechModule φ).differential * h + h * (P.cechModule φ).differential =
          LinearMap.id - (fieldMap g.homogeneous φ).comp (fieldMap f.homogeneous φ) ∧
        WeightedModule.ShiftsWeights (M := P.cechModule φ) (M' := P.cechModule φ) h
          (degreeCharacter n ℓ (-1)) := by
  obtain ⟨k, hk, ek⟩ := e
  refine ⟨fieldMap hk φ, LinearMap.ext fun m => Subtype.ext ?_,
    shiftsWeights_fieldMap hk φ _ fun _ => rfl⟩
  have hm := (Subtype.prop (p := (· ∈ S.fixedCochains P.rep)) m).1
  have e := ek _ hm
  rw [BorelSpace.sub_act, id_field, comp_field, BorelSpace.act_idField P.sign_sign,
    BorelSpace.act_compField Q.sign_sign] at e
  exact e.symm

/-- **Čech homology is invariant under homotopy equivalences.** -/
theorem nonempty_cechHomology_of_iso
    (e : (CategoryTheory.Quotient.functor
        (homotopic : HomRel (MixedFactorization S F))).obj P ≅
      (CategoryTheory.Quotient.functor
        (homotopic : HomRel (MixedFactorization S F))).obj Q)
    [Fintype ι] (φ : S.CoverFamily ι) (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (Q.cechModule φ).Homology Finset.univ c) := by
  obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.functor _).map_surjective e.hom
  obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor _).map_surjective e.inv
  have h₁ : homotopic (𝟙 P) (f ≫ g) := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp, hf, hg, e.hom_inv_id])
  have h₂ : homotopic (𝟙 Q) (g ≫ f) := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp, hf, hg, e.inv_hom_id])
  obtain ⟨h, hh, hw⟩ := fieldMap_homotopy φ h₁
  obtain ⟨h', hh', hw'⟩ := fieldMap_homotopy φ h₂
  have h0 : ∀ x : ScaledTorus n ℓ × ℤˣ,
      (1 : ScaledTorus n ℓ × ℤˣ →* ℂˣ) x = degreeCharacter n ℓ 0 x := fun x => by
    simp [degreeCharacter]
  exact WeightedModule.nonempty_homology_of_homotopyInverse (fieldMap_differential f φ)
    (fieldMap_differential g φ) (shiftsWeights_fieldMap f.homogeneous φ 1 h0)
    (shiftsWeights_fieldMap g.homogeneous φ 1 h0) hh hw hh' hw' Finset.univ c

end EquivariantFactorization

/-- Factorisations isomorphic with constant coefficients have the same Čech homology, whatever the
form in which their potentials are written. -/
theorem ConstantIso.nonempty_cechHomology {F₁ : S.Point → ℂ} {Q : MixedFactorization S F₁}
    (e : ConstantIso P Q) (hF : ∀ z, F z = F₁ z) {ι : Type} [Fintype ι] [LinearOrder ι]
    (φ : S.CoverFamily ι) (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) :
    Nonempty ((P.cechModule φ).Homology Finset.univ c ≃ₗ[ℂ]
      (Q.cechModule φ).Homology Finset.univ c) :=
  EquivariantFactorization.nonempty_cechHomology_of_iso
    (P := EquivariantFactorization.ofPotentialEqObj hF P)
    ((CategoryTheory.Quotient.functor _).mapIso ((ConstantIso.ofPotentialEq P hF).trans e).iso) φ c

end MatrixFactorization
