/-
Existence of fibre integrals along reductions of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Quadratic
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Leaves
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.FibreIntegral.Existence

/-!
# Fibre integrals along reductions

Along a reduction the exponential of the residual action times a factor which, at each order, has
no long lists of residual variables has a fibre integral: the action becomes the quadratic
exponent of the lines times the exponential of the smaller action, which does not see the lines.

## Main results

* `QuantisationTheory.BVBFV.exists_isFibreIntegral_of_frame`: fibre integrals along given lines.
* `QuantisationTheory.BVBFV.exists_isFibreIntegral_of_factor`: fibre integrals exist.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

section Lines

variable {m : ℕ} (de : Fin m → ℤ) (G : GradedSpace.{0})

/-- The lines of a list of indices, as unit vectors. -/
abbrev unitLines (rs : List (Fin m)) : List (G.prod (lineSpace de)).Point :=
  rs.map fun r => ⟨Sum.inr r, (1 : ℝ)⟩

/-- A factor that does not see the lines leaves them to the other factor. -/
theorem mul_comap_forgetLines_unitLines (rs : List (Fin m))
    (l : List (G.prod (lineSpace de)).Point) (F : List G.Point → StateRing)
    (g : List (G.prod (lineSpace de)).Point → StateRing) :
    mul (comap (forgetLines de G) F) g (unitLines de G rs ++ l) =
      mul (comap (forgetLines de G) (twist ((G.prod (lineSpace de)).listDegree (unitLines de G rs))
        F)) (fun k => g (unitLines de G rs ++ k)) l := by
  induction rs generalizing F g with
  | nil =>
    have h : twist ((G.prod (lineSpace de)).listDegree (unitLines de G ([] : List (Fin m)))) F =
        F :=
      funext fun k => by
        show koszulSign StateRing 0 _ * F k = F k
        simp [koszulSign]
    rw [h]
    rfl
  | cons r rs ih =>
    show mul _ g (⟨Sum.inr r, (1 : ℝ)⟩ :: (unitLines de G rs ++ l)) = _
    have h0 : insertion (⟨Sum.inr r, (1 : ℝ)⟩ : (G.prod (lineSpace de)).Point)
        (comap (forgetLines de G) F) = 0 :=
      funext fun k => comap_forgetLines_eq_zero de G F _ ⟨_, List.mem_cons_self, rfl⟩
    rw [mul_cons, h0, zero_mul', Pi.zero_apply, zero_add, ← comap_twist, ih]
    congr 2
    · rw [twist_twist]
      exact congrArg (twist · F) (add_comm _ _)

end Lines

section Substitution

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N} {ι ρ ρ' : Type} [Fintype ι] [Fintype ρ] {deg : ρ → ℕ}
  {deg' : ρ' → ℕ} {m : ℕ} {de : Fin m → ℤ} {e : Fin m → Bool × ι × ρ → ℝ}
  {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}

/-- Lines go to residual variables. -/
theorem exists_eq_of_mem_choices_fibreMap (rs : List (Fin m))
    (l : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point)
    {k : List (compositeSpace n N ι ρ aPart deg).Point}
    (hk : k ∈ (fibreMap n aPart deg deg' de e M).choices (unitLines de _ rs ++ l)) :
    ∃ res : List ((Bool × ι × ρ) × ℝ), res.length = rs.length ∧
      ∃ k' ∈ (fibreMap n aPart deg deg' de e M).choices l,
        k = res.map (fun y => (⟨Sum.inl y.1, y.2⟩ : (compositeSpace n N ι ρ aPart deg).Point)) ++
          k' := by
  induction rs generalizing k with
  | nil => exact ⟨[], rfl, k, hk, rfl⟩
  | cons r rs ih =>
    obtain ⟨x, hx, hk⟩ := List.mem_flatMap.1 hk
    obtain ⟨k₀, hk₀, rfl⟩ := List.mem_map.1 hk
    obtain ⟨res, hres, k', hk', rfl⟩ := ih hk₀
    simp only [GradedMap.apply, fibreMap, List.map_map, List.mem_map, Function.comp] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact ⟨(y, e r y • (1 : ℝ)) :: res, by simp [hres], k', hk', rfl⟩

end Substitution

/-- A product vanishes at an order where its second factor vanishes up to that order. -/
theorem coeff_mul_eq_zero {G : GradedSpace.{0}} (f g : List G.Point → StateRing) (K : ℕ)
    (l : List G.Point) (h : ∀ s ∈ splits StateRing l, ∀ j ≤ K, PowerSeries.coeff j (g s.2.1) = 0) :
    PowerSeries.coeff K (mul f g l) = 0 := by
  rw [mul, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  show PowerSeries.coeff K (s.2.2 * (f s.1 * g s.2.1)) = 0
  rw [← mul_assoc, PowerSeries.coeff_mul]
  exact Finset.sum_eq_zero fun p hp => by
    rw [h s hs p.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega), mul_zero]

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P}
  {M : Bool → W'.Res → W.Res → ℝ} {ι : Type} [Fintype ι]

/-- **The fibre integral along given lines** of the exponential of the residual action times a
factor without quadratic part at order zero which vanishes at each order on long lists of residual
variables. -/
theorem exists_isFibreIntegral_of_frame (hM : IsResidualReduction W W' M) {m : ℕ}
    {de : Fin m → ℤ} {e f : Fin m → Bool × ι × W.Res → ℝ}
    (σ : (Bool × ι × W'.Res) ⊕ Fin m ⊕ Fin m ≃ Bool × ι × W.Res)
    (hdeg : ∀ r y, (coordinateDegree W.deg y ≠ de r → e r y = 0) ∧
      (coordinateDegree W.deg y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n W.deg (e r) (componentMatrix ι M x) = 0 ∧
      coordinatePairing n W.deg (f r) (componentMatrix ι M x) = 0)
    (hdual : ∀ r s, coordinatePairing n W.deg (e r) (e s) = 0 ∧
      coordinatePairing n W.deg (e r) (f s) = if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (componentMatrix ι M) ∪ Set.range e ∪ Set.range f) = ⊤)
    (hpar : ∀ x, Even (coordinateDegree W.deg (σ x)) ↔ Even (frameDegree W'.deg de x))
    (heven : Even (Fintype.card {r // Even (de r)}))
    (hdet : (Matrix.of fun r s => actionValue W (e r) (e s)).det ≠ 0)
    (hrad : ∀ r x, actionValue W (componentMatrix ι M x) (e r) = 0 ∧
      actionValue W (e r) (componentMatrix ι M x) = 0)
    {R : List (W.gaugeData.variables ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hR₂ : ∀ y y' : (Bool × ι × W.Res) × ℝ, PowerSeries.coeff 0
      (R [(⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl y'.1, y'.2⟩]) = 0)
    (hRb : ∀ (K : ℕ) (l : List (W.gaugeData.variables ι).Point), ∃ B : ℕ,
      ∀ res : List ((Bool × ι × W.Res) × ℝ), B < res.length →
        PowerSeries.coeff K (R (res.map
          (fun y => (⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point)) ++ l)) = 0) :
    ∃ Ψ₀, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M)
        (Submodule.span ℝ (Set.range e)) (mul (exp W.residualAction) R) Ψ₀
        (gaussianFactor de (Matrix.of fun r s => actionValue W (e r) (e s))
          (frameBerezinian W'.deg de σ (componentMatrix ι M) e f)) ∧
      IsSeriesExpectation de (Matrix.of fun r s => actionValue W (e r) (e s))
        (W'.gaugeData.variables ι) (mul (comap (forgetLines de _) (exp (W'.residualAction :
            List (W'.gaugeData.variables ι).Point → StateRing)))
          (comap (fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)) R)) Ψ₀ := by
  set q : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun r s => actionValue W (e r) (e s) with hq
  have hq' : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧
      (de r + de s ≠ 0 → q r s = 0) := fun r s =>
    ⟨actionValue_symm W (e r) (e s) (fun y => (hdeg r y).1) (fun y => (hdeg s y).1),
      fun h => actionValue_eq_zero W (e r) (e s) (fun y => (hdeg r y).1) (fun y => (hdeg s y).1) h⟩
  let L := fibreMap n P.aPart W.deg W'.deg de e (componentMatrix ι M)
  let φ := forgetLines de (W'.gaugeData.variables ι)
  let g := mul (comap φ (exp (W'.residualAction :
    List (W'.gaugeData.variables ι).Point → StateRing))) (comap L R)
  have hlines : ∀ (rs : List (Fin m)) (K : ℕ)
      (k : List ((W'.gaugeData.variables ι).prod (lineSpace de)).Point),
      (∀ k' ∈ L.choices k, ∀ res : List ((Bool × ι × W.Res) × ℝ), res.length = rs.length →
        PowerSeries.coeff K (R (res.map
          (fun y => (⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point)) ++ k')) = 0) →
      PowerSeries.coeff K (comap L R (unitLines de _ rs ++ k)) = 0 := by
    intro rs K k h
    rw [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k₁, hk₁, rfl⟩ := List.mem_map.1 ha
    obtain ⟨res, hres, k', hk', rfl⟩ := exists_eq_of_mem_choices_fibreMap rs k hk₁
    exact h k' hk' res hres
  have hfin : ∀ (l : List (W'.gaugeData.variables ι).Point) (K : ℕ),
      {j : ℕ | PowerSeries.coeff K ((seriesContraction de q _)^[j] g
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) ≠ 0}.Finite := by
    intro l K
    choose B hB using hRb
    let S := splits StateRing (l.map fun x =>
      (⟨Sum.inl x.1, x.2⟩ : ((W'.gaugeData.variables ι).prod (lineSpace de)).Point))
    refine (Set.finite_Iic (S.map fun s => ∑ i ∈ Finset.range (K + 1),
      ((L.choices s.2.1).map (B i)).sum).sum).subset fun j hj => ?_
    by_contra hlt
    rw [Set.mem_Iic, not_le] at hlt
    refine hj (coeff_iterate_seriesContraction_eq_zero de q _ _ K j fun rs hrs => ?_)
    show PowerSeries.coeff (R := LaurentPolynomial ℂ) K
      (mul (comap φ _) _ (unitLines de _ rs ++ _)) = 0
    rw [mul_comap_forgetLines_unitLines]
    refine coeff_mul_eq_zero _ _ K _ fun s hs i hi => ?_
    refine hlines rs i s.2.1 fun k' hk' res hres => hB i k' res ?_
    calc B i k' ≤ ((L.choices s.2.1).map (B i)).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hk')
      _ ≤ ∑ i ∈ Finset.range (K + 1), ((L.choices s.2.1).map (B i)).sum :=
          Finset.single_le_sum (f := fun i => ((L.choices s.2.1).map (B i)).sum)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
      _ ≤ (S.map fun s => ∑ i ∈ Finset.range (K + 1), ((L.choices s.2.1).map (B i)).sum).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hs)
      _ < res.length := by omega
  refine ⟨fun l => PowerSeries.mk fun K => ∑ᶠ j : ℕ,
      hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j * PowerSeries.coeff K
        ((seriesContraction de q _)^[j] g (l.map fun x => ⟨Sum.inl x.1, x.2⟩)),
    ⟨m, de, e, f, σ, q, g, rfl, hdeg, horth, hdual, hspan, hpar, heven, hq', hdet,
      mul_mem (comap_mem φ (exp_mem (residualAction_mem W'))) (comap_mem L hR), fun r s => ?_, ?_,
      fun l K => ⟨hfin l K, PowerSeries.coeff_mk _ _⟩, rfl⟩,
    fun l K => ⟨hfin l K, PowerSeries.coeff_mk _ _⟩⟩
  · show PowerSeries.coeff (R := LaurentPolynomial ℂ) 0
      (mul (comap φ _) _ (unitLines de _ [r, s] ++ [])) = 0
    rw [mul_comap_forgetLines_unitLines]
    refine coeff_mul_eq_zero _ _ 0 _ fun p hp i hi => ?_
    obtain rfl : i = 0 := by omega
    obtain rfl : p = ([], [], 1) := by simpa [splits] using hp
    refine hlines [r, s] 0 [] fun k' hk' res hres => ?_
    obtain rfl : k' = [] := by simpa [GradedMap.choices] using hk'
    obtain ⟨y, y', rfl⟩ := List.length_eq_two.1 hres
    exact hR₂ y y'
  · show comap L (mul (exp W.residualAction) R) = mul (exp (seriesQuadratic de q _)) g
    have hA : comap L W.residualAction = seriesQuadratic de q _ + comap φ
        (W'.residualAction : List (W'.gaugeData.variables ι).Point → StateRing) :=
      comap_residualAction hM (fun r y => (hdeg r y).1) hrad
    rw [comap_mul, comap_exp L (twist_residualAction W), hA,
      exp_add (twist_seriesQuadratic de _ q fun r s => (hq' r s).2)
        (fun b => by rw [← comap_twist, twist_residualAction]),
      ← comap_exp φ (twist_residualAction W'), mul_assoc']

/-- **Fibre integrals along a reduction exist** for the exponential of the residual action times a
factor without quadratic part at order zero which vanishes at each order on long lists of residual
variables. -/
theorem exists_isFibreIntegral_of_factor (hM : IsResidualReduction W W' M)
    {R : List (W.gaugeData.variables ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (W.gaugeData.variables ι) StateRing)
    (hR₂ : ∀ y y' : (Bool × ι × W.Res) × ℝ, PowerSeries.coeff 0
      (R [(⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point), ⟨Sum.inl y'.1, y'.2⟩]) = 0)
    (hRb : ∀ (K : ℕ) (l : List (W.gaugeData.variables ι).Point), ∃ B : ℕ,
      ∀ res : List ((Bool × ι × W.Res) × ℝ), B < res.length →
        PowerSeries.coeff K (R (res.map
          (fun y => (⟨Sum.inl y.1, y.2⟩ : (W.gaugeData.variables ι).Point)) ++ l)) = 0) :
    ∃ Ψ₀ κ₀ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (mul (exp W.residualAction) R) Ψ₀ κ₀ := by
  obtain ⟨m, de, e, f, σ, hdeg, horth, hdual, hspan, hpar, heven, hdet, hrad⟩ :=
    exists_frame (ι := ι) hM
  obtain ⟨Ψ₀, h, -⟩ := exists_isFibreIntegral_of_frame hM σ hdeg horth hdual hspan hpar heven
    hdet hrad hR hR₂ hRb
  exact ⟨Ψ₀, _, _, h⟩

/-- The constant one has fibre integrals: the exponential of the residual action does. -/
theorem exists_isFibreIntegral_exp (hM : IsResidualReduction W W' M) :
    ∃ Ψ₀ κ₀ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (exp (W.residualAction : List (W.gaugeData.variables ι).Point → StateRing)) Ψ₀ κ₀ := by
  have h := exists_isFibreIntegral_of_factor (ι := ι) hM (R := one) one_mem
    (fun y y' => by simp [one]) fun K l => ⟨0, fun res hres => by
      rw [one, if_neg (by rw [List.length_append, List.length_map]; omega), map_zero]⟩
  rwa [mul_one'] at h

/-- **The pushforward of the Feynman series along a reduction exists.** -/
theorem exists_isFibreIntegral_state (V : Interaction n P.M ι) (hM : IsResidualReduction W W' M)
    (hV : feynmanState V W.gaugeData P.orientation P.boundaryOrientation ∈
      formalFunctionals (W.gaugeData.variables ι) StateRing) :
    ∃ Ψ₀ κ₀ L, IsFibreIntegral n P.aPart W.deg W'.deg (componentMatrix ι M) L
      (W.state V) Ψ₀ κ₀ := by
  obtain ⟨A, hA⟩ :=
    exists_forall_coeff_feynmanState_eq_zero V W.gaugeData P.orientation P.boundaryOrientation
  exact exists_isFibreIntegral_of_factor hM hV
    (fun y y' => hA 0 [y, y'] [] (by simp))
    fun K l => ⟨_, fun res hres => hA K res l hres⟩

end QuantisationTheory.BVBFV
