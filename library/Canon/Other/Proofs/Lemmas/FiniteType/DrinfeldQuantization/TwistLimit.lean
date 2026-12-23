import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Obstruction
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Twisting one solution to another degree by degree

If every solution of the linearised relations is a coboundary of a twist coefficient of some kind,
then two solutions of the relations of an associator differ by a twist of this kind, provided
twists of this kind preserve the relations.

## Main results

* `Canon.FiniteType.exists_twistSeries_eq`: the limit of the degree by degree twists.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

/-- Degree by degree choices: if every admissible prefix extends, an admissible sequence exists. -/
theorem exists_seq {α : ℕ → Type*} [∀ i, Nonempty (α i)] {P : ℕ → (∀ i, α i) → Prop}
    (hP : ∀ n f f', (∀ i ≤ n, f i = f' i) → P n f → P n f')
    (h : ∀ n f, (∀ i < n, P i f) → ∃ a, P n (Function.update f n a)) :
    ∃ f, ∀ n, P n f := by
  classical
  have step : ∀ n f, ∃ a, (∀ i < n, P i f) → P n (Function.update f n a) := fun n f ↦ by
    by_cases hf : ∀ i < n, P i f
    · exact (h n f hf).imp fun _ ha _ ↦ ha
    · exact ⟨Classical.arbitrary _, fun h' ↦ (hf h').elim⟩
  choose a ha using step
  let F : ℕ → ∀ i, α i := fun n ↦
    Nat.rec (fun _ ↦ Classical.arbitrary _) (fun i f ↦ Function.update f i (a i f)) n
  have stable : ∀ n i, i < n → F n i = F (i + 1) i := fun n ↦ by
    induction n with
    | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact (Function.update_of_ne hlt.ne _ _).trans (ih i hlt)
      · rfl
  let f : ∀ i, α i := fun i ↦ F (i + 1) i
  refine ⟨f, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn : ∀ i < n, P i (F n) := fun i hi ↦
      hP i f _ (fun j hj ↦ (stable n j (by omega)).symm) (ih i hi)
    refine hP n _ _ (fun i hi ↦ ?_) (ha n (F n) hn)
    rcases hi.lt_or_eq with hi | rfl
    · rw [Function.update_of_ne hi.ne]
      exact stable n i hi
    · rfl

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
  {R : PowerSeries (EnvelopingPower k g 2)}

/-- The twist with the given coefficients, the one of degree zero being one. -/
def twistOfCoeff (f : ℕ → EnvelopingPower k g 2) (h : f 0 = 1) :
    (PowerSeries (EnvelopingPower k g 2))ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.2
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h]
        exact isUnit_one) : IsUnit (PowerSeries.mk f)).unit

theorem coeff_twistOfCoeff (f : ℕ → EnvelopingPower k g 2) (h : f 0 = 1) (i : ℕ) :
    PowerSeries.coeff i (twistOfCoeff f h).val = f i := by
  rw [twistOfCoeff, IsUnit.unit_spec, PowerSeries.coeff_mk]

/-- A twist beginning with one keeps the constant term one. -/
theorem coeff_zero_twistSeries {F : (PowerSeries (EnvelopingPower k g 2))ˣ}
    (hF : PowerSeries.coeff 0 F.val = 1) {Φ : PowerSeries (EnvelopingPower k g 3)}
    (hΦ : PowerSeries.coeff 0 Φ = 1) : PowerSeries.coeff 0 (twistSeries F Φ) = 1 := by
  have hi := AgreeBelow.coeff_zero_units_inv hF
  exact coeff_zero_mul_eq_one (coeff_zero_mul_eq_one (coeff_zero_mul_eq_one
    (coeff_zero_mul_eq_one (coeff_zero_legMapSeries _ hi) (coeff_zero_legMapSeries _ hi)) hΦ)
    (coeff_zero_legMapSeries _ hF)) (coeff_zero_legMapSeries _ hF)

/-- Two solutions differ by a twist whose coefficients satisfy a property `Q` preserved by the
relations and large enough to kill every obstruction. -/
theorem exists_twistSeries_eq (hR : PowerSeries.coeff 0 R = 1)
    {Φ Φ' : PowerSeries (EnvelopingPower k g 3)} (hΦ : AssociatorRelations R Φ)
    (hΦ' : AssociatorRelations R Φ') (Q : ℕ → EnvelopingPower k g 2 → Prop) (one : Q 0 1)
    (zero : ∀ n, n ≠ 0 → Q n 0)
    (twist : ∀ F : (PowerSeries (EnvelopingPower k g 2))ˣ,
      (∀ i, Q i (PowerSeries.coeff i F.val)) → AssociatorRelations R (twistSeries F Φ))
    (solve : ∀ n φ, n ≠ 0 → LinearRelations φ → ∃ a, Q n a ∧
      legMap ![some 0, some 0, some 1] a + legMap ![some 0, some 1, none] a -
        legMap ![none, some 0, some 1] a - legMap ![some 0, some 1, some 1] a = φ) :
    ∃ F : (PowerSeries (EnvelopingPower k g 2))ˣ,
      (∀ i, Q i (PowerSeries.coeff i F.val)) ∧ Φ' = twistSeries F Φ := by
  let P : ℕ → (ℕ → EnvelopingPower k g 2) → Prop := fun n f ↦ Q n (f n) ∧ (n = 0 → f n = 1) ∧
    ∀ (F : (PowerSeries (EnvelopingPower k g 2))ˣ), (∀ i ≤ n, PowerSeries.coeff i F.val = f i) →
      PowerSeries.coeff n (twistSeries F Φ) = PowerSeries.coeff n Φ'
  suffices hs : ∀ n f, (∀ i < n, P i f) → ∃ a, P n (Function.update f n a) by
    obtain ⟨f, hf⟩ := exists_seq (fun n f f' e hp ↦
      ⟨e n le_rfl ▸ hp.1, fun h ↦ (e n le_rfl).symm.trans (hp.2.1 h),
        fun F hF ↦ hp.2.2 F fun i hi ↦ (hF i hi).trans (e i hi).symm⟩) hs
    have h₀ : f 0 = 1 := (hf 0).2.1 rfl
    exact ⟨twistOfCoeff f h₀, fun i ↦ by rw [coeff_twistOfCoeff]; exact (hf i).1,
      PowerSeries.ext fun n ↦
        ((hf n).2.2 _ fun i _ ↦ coeff_twistOfCoeff f h₀ i).symm⟩
  intro n f hf
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, by rw [Function.update_self]; exact one, fun _ ↦ Function.update_self _ _ _,
      fun F hF ↦ ?_⟩
    rw [hΦ'.coeff_zero, coeff_zero_twistSeries (by rw [hF 0 le_rfl, Function.update_self])
      hΦ.coeff_zero]
  let T : ℕ → EnvelopingPower k g 2 := fun i ↦ if i < n then f i else 0
  have hT₀ : T 0 = 1 := by
    simp only [T, if_pos (Nat.pos_of_ne_zero hn)]
    exact (hf 0 (Nat.pos_of_ne_zero hn)).2.1 rfl
  let G := twistOfCoeff T hT₀
  have hQ : ∀ i, Q i (PowerSeries.coeff i G.val) := fun i ↦ by
    rw [coeff_twistOfCoeff]
    rcases lt_or_ge i n with hi | hi
    · simp only [T, if_pos hi]; exact (hf i hi).1
    · simp only [T, if_neg (not_lt.2 hi)]; exact zero i (by omega)
  have hlow : AgreeBelow n Φ' (twistSeries G Φ) := fun i hi ↦
    ((hf i hi).2.2 G fun j hj ↦ by
      rw [coeff_twistOfCoeff]; exact if_pos (by omega)).symm
  obtain ⟨a, ha, hd⟩ := solve n _ hn ((twist G hQ).linearRelations_sub hR hΦ' hn hlow)
  refine ⟨a, by rw [Function.update_self]; exact ha, fun h ↦ absurd h hn, fun F hF ↦ ?_⟩
  have hFG : AgreeBelow n F.val G.val := fun i hi ↦ by
    rw [hF i hi.le, Function.update_of_ne hi.ne, coeff_twistOfCoeff]
    exact (if_pos hi).symm
  have hG₀ : PowerSeries.coeff 0 G.val = 1 := (coeff_twistOfCoeff T hT₀ 0).trans hT₀
  have e := (coeff_twistSeries_sub hn hFG hG₀ hΦ.coeff_zero).2
  rw [hF n le_rfl, Function.update_self, coeff_twistOfCoeff, show T n = 0 from if_neg (lt_irrefl n),
    sub_zero, hd] at e
  exact sub_left_inj.1 e

end Canon.FiniteType
