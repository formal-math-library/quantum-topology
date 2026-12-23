/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechSwitch
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.GaugeCoordinates
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing

/-!
# From upper triangular `X` to equal `Y`s

The restricted space of the closure is the gauge section on which every entry of `X` below the
diagonal vanishes, with the twist of the closure.  One entry at a time, outermost last, these
equations are exchanged for the vanishing of the entries of `Y₁ - Y₂`, as the potential pairs the
two: each exchange shifts the weights by the character of the entry and of the differential, and
together they undo the twist.

## Main results

* `OblomkovRozansky.nonempty_closureSwitch`: the Čech homologies of a factorisation on the two
  sections agree.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace

namespace OblomkovRozansky

variable {n : ℕ} (X : MixedFactorization (configurationSpace n 2) (potential n)) {ι : Type}
  (φ : (framedSpace n 2).CoverFamily ι)

/-! ### The restricted space as a gauge section -/

theorem isNarrowClosed_empty : IsNarrowClosed (∅ : Finset (Root n 1)) :=
  fun a ha => absurd ha (Finset.notMem_empty a)

theorem isWideClosed_univ : IsWideClosed (Finset.univ : Finset (Root n 1)) :=
  fun _ _ _ _ _ => Finset.mem_univ _

/-- The section with upper triangular `X`. -/
abbrev upperGauge (n : ℕ) : BorelSpace Unit unitFunctions n 1 :=
  gaugeSpace ∅ Finset.univ isNarrowClosed_empty isWideClosed_univ

/-- The restricted space as the section with upper triangular `X`. -/
def upperGaugeMap (n : ℕ) : CopyMap (restrictedSpace n) (upperGauge n) where
  toFun z := ⟨(closureFrame n).toFun z, rfl, rfl, fun a ha => absurd ha (Finset.notMem_empty a),
    fun a _ => z.triple.upper a.row_lt_col⟩
  copies := id
  groupPart := 1
  groupPart_regular a _ := Subalgebra.algebraMap_mem _ (a 1)
  regular := by
    rintro _ ⟨b, hb, rfl⟩
    exact (closureFrame n).regular b hb
  map_smul h z := Subtype.ext ((closureFrame n).map_smul h z)

/-- The restricted point of a point of that section. -/
def upperGaugeInv (z : (upperGauge n).Point) : RestrictedPoint n :=
  (⟨z.1.config.X, z.1.config.Y 1, z.1.v,
    fun i j hij => z.2.2.2.2 ⟨0, j, i, hij⟩ (Finset.mem_univ _),
    fun {i j} hij => z.1.config.Y_strict 1 i j hij⟩,
    ⟨z.1.config.Y 0, z.1.config.Y_strict 0⟩)

theorem upperGaugeMap_inv (z : (upperGauge n).Point) :
    (upperGaugeMap n).toFun (upperGaugeInv z) = z := by
  refine Subtype.ext (FramedPoint.ext (ConfigPoint.ext rfl (funext fun k => ?_)
    (funext fun k => ?_)) rfl)
  · fin_cases k
    · exact z.2.1.symm
    · exact z.2.2.1.symm
  · fin_cases k <;> rfl

theorem comp_upperGaugeInv_mem {a : RestrictedPoint n → ℂ} (ha : a ∈ restrictedRing n) :
    (fun z => a (upperGaugeInv z)) ∈ (upperGauge n).ring := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨b, hb, rfl⟩ | ⟨p, rfl⟩
    · induction hb using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨⟨k, i, j⟩, rfl⟩ | ⟨i, rfl⟩
        · fin_cases k
          · exact ⟨_, config_mem_framedRing (X_mem_configRing i j), rfl⟩
          · exact ⟨_, config_mem_framedRing (Y_mem_configRing 1 i j), rfl⟩
        · exact ⟨_, v_mem_framedRing i, rfl⟩
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact ⟨_, config_mem_framedRing (Y_mem_configRing 0 p.1 p.2), rfl⟩
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem restrictField_eq :
    restrictField X.diff = fun T z =>
      (gaugeObj X isNarrowClosed_empty isWideClosed_univ).diff T ((upperGaugeMap n).toFun z) := by
  have e : mergeForms (closureRestriction n) X.diff = fun T z =>
      (gaugeMap ∅ Finset.univ isNarrowClosed_empty isWideClosed_univ).pull X.diff T
        ((upperGaugeMap n).toFun z) := by
    funext T z
    simp only [mergeForms_eq_reindex, Forms.reindex_apply]
    rfl
  exact e

variable [Fintype ι] [LinearOrder ι]

/-- The restricted space carries the Čech homology of that section, twisted by the degree zero
generator of the unit. -/
theorem nonempty_upperGauge (c : ScaledTorus n 1 × ℤˣ →* ℂˣ) :
    Nonempty ((gaugeCech X φ ∅ Finset.univ isNarrowClosed_empty isWideClosed_univ).Homology
        Finset.univ c ≃ₗ[ℂ]
      ((restrictToClosureObj X).cechModule (CoverFamily.pull (closureFrame n) φ)).Homology
        Finset.univ (c * twistCharacter ((closureCharacter n).comp (torusIncl Unit n 1))
          (lowerCount n))) := by
  let P := gaugeObj X isNarrowClosed_empty isWideClosed_univ
  let Φ : (upperGauge n).fixedCochains P.rep →ₗ[ℂ]
      (restrictedSpace n).fixedCochains (restrictToClosureObj X).rep :=
    (upperGaugeMap n).compForms P.rep (restrictToClosureObj X).rep
  have hΦ : ∀ m, (Φ m).1 = fun T z => m.1 T ((upperGaugeMap n).toFun z) := fun _ => rfl
  have h := P.nonempty_cechHomology_equiv (restrictToClosureObj X)
    (gaugeCover φ ∅ Finset.univ isNarrowClosed_empty isWideClosed_univ)
    (CoverFamily.pull (closureFrame n) φ) (MonoidHom.id _) Function.surjective_id (fun _ => rfl)
    (fun _ _ => rfl) Φ (fun m m' e => Subtype.ext (funext fun T => funext fun z => ?_))
    (fun i m m' e => ?_) (fun m m' e => ?_)
    ((closureCharacter n).comp (torusIncl Unit n 1)) (lowerCount n) (fun s m m' e => ?_)
    (fun m m' e => ?_) (fun w m' _ => ?_) c
  · rwa [show (c.comp (signedTorusMap (MonoidHom.id (ScaledTorus n 1)))) = c from
      MonoidHom.ext fun _ => rfl] at h
  · have e' := congrFun (congrFun (congrArg Subtype.val e) T) (upperGaugeInv z)
    simp only [hΦ, upperGaugeMap_inv] at e'
    exact e'
  · rw [hΦ, hΦ, e]
    rfl
  · rw [hΦ, hΦ, e]
    exact ((upperGaugeMap n).totalOp_comp rfl P (ρ := closureRep X) (σ := closureSign X)
      (d := restrictField X.diff) (isRationalRep_closureRep X)
      (closureRep_rootSubgroup X) (conjParity_closureSign X X) (restrictField_eq X)
      (m := m.1) m.2.1).symm
  · rw [hΦ, hΦ, e]
    exact (upperGaugeMap n).formsAction_comp rfl (ρ := P.rep) (ρ' := closureRep X)
      (fun _ => rfl) m.1
  · rw [hΦ, hΦ, e]
    funext T z
    exact smul_comm ((-1 : ℂ) ^ T.card) ((-1 : ℂ) ^ lowerCount n)
      (X.sign (m.1 T ((upperGaugeMap n).toFun z)))
  · refine ⟨⟨fun T z => m'.1 T (upperGaugeInv z), mem_fixedCochains_unit.2 fun T =>
      comp_mem_regularMaps upperGaugeInv (fun _ => comp_upperGaugeInv_mem) (m'.2.1 T)⟩, ?_⟩
    exact Subtype.ext (funext fun T => funext fun z => rfl)

/-! ### One exchange -/

/-- The shift of the weights in the exchange of an entry. -/
def switchCharacter (a : Root n 1) : ScaledTorus n 1 × ℤˣ →* ℂˣ :=
  (degreeCharacter n 1 (-1) * (lowerWeight a).comp (MonoidHom.fst _ _))⁻¹

/-- Where of all pairs of entries only that of `a` is free, the potential is their product. -/
theorem potential_gaugeSet_erase {A : Finset (Root n 1)} {a : Root n 1} {z : FramedPoint n 2}
    (hz : z ∈ gaugeSet Aᶜ (A.erase a)) :
    potential n z.config = lowerEntry a z * upperDifference a z := by
  rw [potential_gaugeSet hz, Finset.sum_eq_single a (fun b _ hb => ?_)
    fun h => absurd (Finset.mem_univ a) h]
  by_cases hbA : b ∈ A
  · rw [hz.2.2.2 b (Finset.mem_erase.2 ⟨hb, hbA⟩), zero_mul]
  · rw [hz.2.2.1 b (Finset.mem_compl.2 hbA), mul_zero]

/-- One entry of `X` is exchanged for the entry of `Y₁ - Y₂` it pairs with. -/
theorem nonempty_gaugeExchange {A B Su Su' : Finset (Root n 1)} {a : Root n 1} (ha : a ∈ A)
    (hB : B = A.erase a) (hSu : Su = Aᶜ) (hSu' : Su' = Bᶜ) (hA : IsWideClosed A)
    (hA' : IsWideClosed B) (hu : IsNarrowClosed Su) (hu' : IsNarrowClosed Su')
    (c : ScaledTorus n 1 × ℤˣ →* ℂˣ) :
    Nonempty ((gaugeCech X φ Su A hu hA).Homology Finset.univ c ≃ₗ[ℂ]
      (gaugeCech X φ Su' B hu' hA').Homology Finset.univ (c * switchCharacter a)) := by
  have hB' : ∀ b, b ∈ B ↔ b ≠ a ∧ b ∈ A := fun b => by rw [hB, Finset.mem_erase]
  have hS : ∀ b, b ∈ Su ↔ b ∉ A := fun b => by rw [hSu, Finset.mem_compl]
  have hS' : ∀ b, b ∈ Su' ↔ b ∉ B := fun b => by rw [hSu', Finset.mem_compl]
  have hne : a ∉ B := fun h => ((hB' a).1 h).1 rfl
  have haA : a ∉ Su := fun h => (hS a).1 h ha
  have hwide : ∀ b : Root n 1, b.row ≤ a.row → a.col ≤ b.col → b ≠ a → b ∈ B :=
    fun b h₁ h₂ hb => (hB' b).2 ⟨hb, hA a ha b h₁ h₂⟩
  have hnarrow : ∀ b : Root n 1, a.row ≤ b.row → b.col ≤ a.col → b ≠ a → b ∈ Su :=
    fun b h₁ h₂ hb => (hS b).2 fun hbA => hne (hA' b ((hB' b).2 ⟨hb, hbA⟩) a h₁ h₂)
  have hsub : Su ⊆ Su' := fun b hb => (hS' b).2 fun h => (hS b).1 hb ((hB' b).1 h).2
  have hsub' : B ⊆ A := fun b hb => ((hB' b).1 hb).2
  have hmem : ∀ z ∈ gaugeSet Su B,
      (lowerEntry a z = 0 ↔ z ∈ gaugeSet Su A) ∧
        (upperDifference a z = 0 ↔ z ∈ gaugeSet Su' B) := fun z hz => by
    refine ⟨⟨fun h => ⟨hz.1, hz.2.1, hz.2.2.1, fun b hb => ?_⟩, fun h => h.2.2.2 a ha⟩,
      fun h => ⟨hz.1, hz.2.1, fun b hb => ?_, hz.2.2.2⟩, fun h => h.2.2.1 a ((hS' a).2 hne)⟩
    · by_cases hba : b = a
      · rw [hba]; exact h
      · exact hz.2.2.2 b ((hB' b).2 ⟨hba, hb⟩)
    · by_cases hba : b = a
      · rw [hba]; exact h
      · exact hz.2.2.1 b ((hS b).2 fun hbA => (hS' b).1 hb ((hB' b).2 ⟨hba, hbA⟩))
  let x : (gaugeSpace Su B hu hA').rootInvariants := lowerCoordinate hwide
  let u : (gaugeSpace Su B hu hA').rootInvariants := upperCoordinate hnarrow
  have hkx := isTranslation_lowerEntry (hu := hu) (hx := hA') hne
  have hku := isTranslation_upperDifference (hu := hu) (hx := hA') haA
  have hF : ((x * u : (gaugeSpace Su B hu hA').rootInvariants) :
      (gaugeSpace Su B hu hA').Point → ℂ) =
        fun z => potential n ((gaugeMap Su B hu hA').toFun z) := funext fun z => by
    refine (potential_gaugeSet_erase (A := A) (a := a) ?_).symm
    rw [← hSu, ← hB]
    exact z.2
  have h := LocalizedCech.WeightedModule.nonempty_homology_switch
    (M := gaugeCech X φ Su B hu hA') (MA := gaugeCech X φ Su A hu hA)
    (MB := gaugeCech X φ Su' B hu' hA')
    (x := (gaugeObj X hu hA').cechScalar _ x) (u := (gaugeObj X hu hA').cechScalar _ u)
    (rA := gaugeRestrict X φ Finset.Subset.rfl hsub')
    (rB := gaugeRestrict X φ hsub Finset.Subset.rfl)
    (w := (lowerWeight a).comp (MonoidHom.fst _ _))
    (cechScalar_injective X φ x hkx) (cechScalar_injective X φ u hku)
    ((gaugeObj X hu hA').cechScalar_mul_comm _ x u)
    ((gaugeObj X hu hA').cechScalar_comm _ x) ((gaugeObj X hu hA').cechScalar_comm _ u)
    (((gaugeObj X hu hA').differential_sq _ (a := x * u) hF).trans
      (LinearMap.ext fun m => Subtype.ext (funext fun T => funext fun z => mul_smul _ _ _)))
    ((gaugeObj X hu hA').action_cechScalar _ x (lowerWeight a) (lowerCoordinate_torus hwide))
    (gaugeRestrict_surjective X φ _ _) (gaugeRestrict_surjective X φ _ _)
    (action_gaugeRestrict X φ _ _) (action_gaugeRestrict X φ _ _)
    (differential_gaugeRestrict X φ _ _) (differential_gaugeRestrict X φ _ _)
    (ker_gaugeRestrict X φ _ _ x hkx fun z => (hmem z.1 z.2).1)
    (ker_gaugeRestrict X φ _ _ u hku fun z => (hmem z.1 z.2).2) Finset.univ c
  rwa [show c * switchCharacter a =
      c * (degreeCharacter n 1 (-1))⁻¹ * ((lowerWeight a).comp (MonoidHom.fst _ _))⁻¹ from
    (congrArg (c * ·) (mul_inv _ _)).trans (mul_assoc _ _ _).symm]

/-! ### All exchanges -/

theorem isNarrowClosed_compl {A : Finset (Root n 1)} (hA : IsWideClosed A) : IsNarrowClosed Aᶜ :=
  fun a ha b h₁ h₂ => Finset.mem_compl.2 fun hb => Finset.mem_compl.1 ha (hA b hb a h₁ h₂)

/-- Without one of its narrowest positions a set closed under widening stays closed. -/
theorem exists_isWideClosed_erase {A : Finset (Root n 1)} (hA : IsWideClosed A)
    (hne : A.Nonempty) : ∃ a ∈ A, IsWideClosed (A.erase a) := by
  obtain ⟨a, ha, hmin⟩ := A.exists_min_image (fun a => (a.col : ℕ) - a.row) hne
  refine ⟨a, ha, fun b hb d h₁ h₂ => ?_⟩
  obtain ⟨hba, hbA⟩ := Finset.mem_erase.1 hb
  refine Finset.mem_erase.2 ⟨fun e => hba ?_, hA b hbA d h₁ h₂⟩
  subst e
  have := hmin b hbA
  have := Fin.le_iff_val_le_val.1 h₁
  have := Fin.le_iff_val_le_val.1 h₂
  have := Fin.lt_def.1 b.row_lt_col
  exact Root.ext' (Subsingleton.elim _ _) (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The exchanges of a set of entries closed under widening. -/
theorem nonempty_gaugeExchanges (A : Finset (Root n 1)) :
    ∀ (hA : IsWideClosed A) (Su : Finset (Root n 1)) (_ : Su = Aᶜ) (hu : IsNarrowClosed Su)
      (c : ScaledTorus n 1 × ℤˣ →* ℂˣ),
      Nonempty ((gaugeCech X φ Su A hu hA).Homology Finset.univ c ≃ₗ[ℂ]
        (gaugeCech X φ Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty).Homology Finset.univ
          (c * ∏ a ∈ A, switchCharacter a)) := by
  induction A using Finset.strongInduction with
  | _ A ih =>
    intro hA Su hSu hu c
    rcases A.eq_empty_or_nonempty with rfl | hne
    · obtain rfl : Su = Finset.univ := hSu.trans Finset.compl_empty
      rw [Finset.prod_empty, mul_one]
      exact ⟨LinearEquiv.refl ℂ _⟩
    · subst hSu
      obtain ⟨a, ha, hA'⟩ := exists_isWideClosed_erase hA hne
      have hu' := isNarrowClosed_compl hA'
      obtain ⟨e₁⟩ := nonempty_gaugeExchange X φ ha rfl rfl rfl hA hA' hu hu' c
      obtain ⟨e₂⟩ := ih (A.erase a) (Finset.erase_ssubset ha) hA' _ rfl hu' (c * switchCharacter a)
      rw [show c * switchCharacter a * ∏ b ∈ A.erase a, switchCharacter b =
          c * ∏ b ∈ A, switchCharacter b from
        (mul_assoc _ _ _).trans (congrArg (c * ·) (Finset.mul_prod_erase A _ ha))] at e₂
      exact ⟨e₁.trans e₂⟩

theorem card_root_one : Fintype.card (Root n 1) = lowerCount n := by
  rw [← card_framedRoots, ← Finset.card_univ]
  exact Finset.card_bij' (fun a _ => a.moveTo (0 : Fin 2)) (fun a _ => a.moveTo (0 : Fin 1))
    (fun a _ => mem_framedRoots.2 rfl) (fun a _ => Finset.mem_univ _)
    (fun a _ => Root.ext' (Subsingleton.elim _ _) rfl rfl)
    fun a ha => Root.ext' (mem_framedRoots.1 ha).symm rfl rfl

/-- All exchanges together undo the twist of the closure. -/
theorem prod_switchCharacter :
    ∏ a : Root n 1, switchCharacter a =
      twistCharacter ((closureCharacter n).comp (torusIncl Unit n 1)) (lowerCount n) := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨s, u⟩ := x
  have hd : ∀ k, borelEntry k (borelDiag (s.1 0)) = s.1 0 k := fun k =>
    Units.ext (Matrix.diagonal_apply_eq _ _)
  rw [MonoidHom.finsetProd_apply]
  show (∏ a : Root n 1, switchCharacter a (s, u)) =
    ((∏ a : Root n 1, borelEntry a.col (borelDiag (s.1 0)) *
        (borelEntry a.row (borelDiag (s.1 0)))⁻¹) *
      (s.2.1⁻¹ ^ (2 * lowerCount n) * s.2.2⁻¹ ^ lowerCount n)) *
        Units.map (Int.castRingHom ℂ).toMonoidHom u ^ lowerCount n
  simp only [hd, switchCharacter, lowerWeight, degreeCharacter, MonoidHom.inv_apply,
    MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    MonoidHom.coe_fst, neg_neg, zpow_one, zpow_neg, mul_inv, inv_inv, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_inv_distrib, Finset.card_univ, card_root_one, pow_mul, inv_pow]
  ac_rfl

/-- **From upper triangular `X` to `Y₁ = Y₂`.**  A factorisation has on the restricted space of the
closure the Čech homology it has on the section `g₁ = g₂ = 1`, `Y₁ = Y₂`, in every weight. -/
theorem nonempty_closureSwitch (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((restrictToClosureObj X).cechModule (CoverFamily.pull (closureFrame n) φ)).Homology
        Finset.univ (cochainDegree n 1 q t ε) ≃ₗ[ℂ]
      ((gaugeObj X isNarrowClosed_univ isWideClosed_empty).cechModule
        (CoverFamily.pull (diagonalInclusion n) φ)).Homology Finset.univ
          (cochainDegree n 1 q t ε)) := by
  let T : ScaledTorus n 1 × ℤˣ →* ℂˣ :=
    twistCharacter ((closureCharacter n).comp (torusIncl Unit n 1)) (lowerCount n)
  obtain ⟨e₁⟩ := nonempty_upperGauge X φ (cochainDegree n 1 q t ε * T⁻¹)
  obtain ⟨e₂⟩ := nonempty_gaugeExchanges X φ Finset.univ isWideClosed_univ ∅
    Finset.compl_univ.symm isNarrowClosed_empty (cochainDegree n 1 q t ε * T⁻¹)
  have hT : cochainDegree n 1 q t ε * T⁻¹ * T = cochainDegree n 1 q t ε :=
    inv_mul_cancel_right _ T
  rw [hT] at e₁
  rw [prod_switchCharacter, hT] at e₂
  exact ⟨e₁.symm.trans e₂⟩

end OblomkovRozansky
