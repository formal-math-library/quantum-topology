import Canon.Lemmas.OblomkovRozansky.ChartVanishing
import Canon.Lemmas.OblomkovRozansky.HyperMap

/-!
# Hypercohomology by invariant Čech cochains

As the forms of positive degree are exact on every intersection of charts, a homogeneous cycle is
cohomologous to one with no forms and with invariant values (`exists_invariant_cycle`), and such a
cycle is a boundary only of one of the same kind (`exists_invariant_primitive`).  So the
hypercohomology is that of the Čech complex of the invariants.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple

variable {n : ℕ} {P : PeriodicComplex n}

variable (P) in
/-- The part of cochains in one degree of forms. -/
def formsPart (k : ℕ) : Module.End ℂ P.Cochain :=
  LinearMap.pi fun J => LinearMap.pi fun T =>
    if T.card = k then LinearMap.proj T ∘ₗ LinearMap.proj J else 0

/-- A component of the part in one degree of forms. -/
theorem formsPart_apply (k : ℕ) (x : P.Cochain) (J : Finset (ChartIndex n))
    (T : Finset (Root n 1)) : P.formsPart k x J T = if T.card = k then x J T else 0 := by
  simp only [formsPart, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- A cochain whose differential has no part in two or more forms is cohomologous to one without
forms. -/
theorem exists_formsPart_zero_eq {z : P.Cochain} (hz₀ : ∀ T, z ∅ T = 0)
    (hz : ∀ J T, 1 < T.card → P.hyperDifferential z J T = 0) :
    ∃ y : P.Cochain, (∀ T, y ∅ T = 0) ∧
      P.formsPart 0 (z - P.hyperDifferential y) = z - P.hyperDifferential y := by
  classical
  suffices H : ∀ (k : ℕ) (z : P.Cochain), (∀ T, z ∅ T = 0) →
      (∀ J T, 1 < T.card → P.hyperDifferential z J T = 0) →
      (∀ J T, k < T.card → z J T = 0) → ∃ y : P.Cochain, (∀ T, y ∅ T = 0) ∧
        P.formsPart 0 (z - P.hyperDifferential y) = z - P.hyperDifferential y from
    H (Fintype.card (Root n 1)) z hz₀ hz fun J T h => absurd h (not_lt.2 T.card_le_univ)
  intro k
  induction k with
  | zero =>
    intro z _ _ htop
    refine ⟨0, fun _ => rfl, funext fun J => funext fun T => ?_⟩
    rw [map_zero, sub_zero, formsPart_apply]
    split_ifs with h
    · rfl
    · exact (htop J T (Nat.pos_of_ne_zero h)).symm
  | succ k ih =>
    intro z hz₀ hz htop
    have hu : ∀ J : Finset (ChartIndex n), ∃ u : Finset (Root n 1) → P.Local J, J.Nonempty →
        ∀ T, ceMap (P.isRationalRep_localRep J) u T = if T.card = k + 1 then z J T else 0 := by
      intro J
      by_cases hJ : J.Nonempty
      swap
      · exact ⟨0, fun h => absurd h hJ⟩
      set x : Finset (Root n 1) → P.Local J := fun T => if T.card = k + 1 then z J T else 0
      have hx : ceMap (P.isRationalRep_localRep J) x = 0 := by
        funext T
        by_cases hT : T.card = k + 2
        swap
        · refine ceMap_eq_zero_of_card _ fun U hU => if_neg fun h => hT (by omega)
        have h := hz J T (by omega)
        rw [hyperDifferential_apply, htop J T (by omega), map_zero, smul_zero, zero_add,
          Finset.sum_eq_zero fun i _ => by rw [htop _ T (by omega), map_zero, smul_zero],
          zero_add] at h
        refine Eq.trans ?_ ((smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num)))
        rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
        refine ceMap_eq_zero_of_card _ fun U hU => ?_
        rw [Pi.sub_apply, show x U = z J U from if_pos (by omega), sub_self]
      obtain ⟨u, hu⟩ := P.exists_ceMap_eq_localRep hJ (if_neg (by simp)) hx
      exact ⟨u, fun _ T => congrFun hu T⟩
    choose u hu using hu
    let y₁ : P.Cochain := fun J T =>
      if J.Nonempty ∧ T.card = k then (-1 : ℂ) ^ J.card • u J T else 0
    have hy₁₀ : ∀ T, y₁ ∅ T = 0 := fun T => if_neg fun h => Finset.not_nonempty_empty h.1
    obtain ⟨y, hy, hsup⟩ := ih (z - P.hyperDifferential y₁)
      (fun T => by rw [Pi.sub_apply, Pi.sub_apply, hz₀, P.hyperDifferential_empty hy₁₀, sub_zero])
      (fun J T hT => by
        rw [map_sub, hyperDifferential_hyperDifferential, sub_zero]
        exact hz J T hT)
      fun J T hT => by
        have hy₁ : ∀ K, y₁ K T = 0 := fun K => if_neg fun h => hT.ne' h.2
        rw [Pi.sub_apply, Pi.sub_apply, hyperDifferential_apply, hy₁, map_zero, smul_zero,
          zero_add, Finset.sum_eq_zero fun i _ => by rw [hy₁, map_zero, smul_zero], zero_add,
          sub_eq_zero]
        rcases J.eq_empty_or_nonempty with rfl | hJ
        · rw [hz₀, show y₁ ∅ = 0 from funext hy₁₀, map_zero, Pi.zero_apply, smul_zero]
        rcases (show T.card = k + 1 ∨ k + 1 < T.card by omega) with hT' | hT'
        · have e : ceMap (P.isRationalRep_localRep J) (y₁ J) T =
              (-1 : ℂ) ^ J.card • ceMap (P.isRationalRep_localRep J) (u J) T := by
            rw [← Pi.smul_apply, ← map_smul, ← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
            refine ceMap_eq_zero_of_card _ fun U hU => ?_
            rw [Pi.sub_apply, Pi.smul_apply, show y₁ J U = (-1 : ℂ) ^ J.card • u J U from
              if_pos ⟨hJ, by omega⟩, sub_self]
          rw [e, smul_smul, ← mul_pow, hu J hJ T, if_pos hT']
          simp
        · rw [htop J T hT', ceMap_eq_zero_of_card _ fun U hU => if_neg fun h => by omega,
            smul_zero]
    exact ⟨y₁ + y, fun T => by simp [hy₁₀, hy], by rwa [map_add, ← sub_sub]⟩

/-- A cochain without forms whose differential has no part in one form has invariant values. -/
theorem ceMap_eq_zero_of_formsPart_zero {w : P.Cochain} (hw : P.formsPart 0 w = w)
    (hDw : ∀ J T, T.card = 1 → P.hyperDifferential w J T = 0) (J : Finset (ChartIndex n)) :
    ceMap (P.isRationalRep_localRep J) (w J) = 0 := by
  have hsup : ∀ K T, T.card ≠ 0 → w K T = 0 := fun K T hT => by
    rw [← hw, formsPart_apply, if_neg hT]
  funext T
  by_cases hT : T.card = 1
  · have h := hDw J T hT
    rw [hyperDifferential_apply, hsup J T (by omega), map_zero, smul_zero, zero_add,
      Finset.sum_eq_zero fun i _ => by rw [hsup _ T (by omega), map_zero, smul_zero], zero_add]
      at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (by norm_num))
  · exact ceMap_eq_zero_of_card _ fun U hU => hsup J U (by omega)

/-- The projections on homogeneous cochains keep the degree of the forms. -/
theorem formsPart_homogeneousProjection (k : ℕ) (q t : ℤ) (ε : ZMod 2) (x : P.Cochain) :
    P.formsPart k (P.homogeneousProjection q t ε x) =
      P.homogeneousProjection q t ε (P.formsPart k x) := by
  have hcov : ∀ y, P.formsPart k (P.coverProjection y) = P.coverProjection (P.formsPart k y) :=
    fun y => funext fun J => funext fun T => by
      by_cases hJ : J = ∅ <;> simp [formsPart_apply, coverProjection, hJ]
  rw [homogeneousProjection, Module.End.mul_apply, Module.End.mul_apply, hcov,
    map_weightProjection P.iSup_weightVectors_signedTorus P.iSup_weightVectors_signedTorus
      (P.formsPart k) ?_]
  rintro ⟨s, u⟩ y
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [signedTorus, signedAction_one_right]
    funext J T
    simp [formsPart_apply, cochainTorus_apply, apply_ite (P.localRep J (strongIncl Unit n 1 s))]
  · rw [signedTorus, signedAction_neg_one, Module.End.mul_apply, Module.End.mul_apply]
    funext J T
    simp [formsPart_apply, cochainTorus_apply, cochainParity_apply,
      apply_ite (P.localMap J P.sign), apply_ite (P.localRep J (strongIncl Unit n 1 s))]

/-- **A homogeneous cycle is cohomologous to an invariant Čech cycle.** -/
theorem exists_invariant_cycle {q t : ℤ} {ε : ZMod 2} {z : P.Cochain}
    (hz : z ∈ P.gradedCochains q t ε) (hdz : P.hyperDifferential z = 0) :
    ∃ y ∈ P.gradedCochains q (t - 1) (ε + 1),
      P.formsPart 0 (z - P.hyperDifferential y) = z - P.hyperDifferential y ∧
        ∀ J, ceMap (P.isRationalRep_localRep J) ((z - P.hyperDifferential y) J) = 0 := by
  have hε : ε + 1 + 1 = ε := by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
  obtain ⟨y, hy₀, hy⟩ := exists_formsPart_zero_eq (fun T => (hz ∅ T).1 rfl)
    (fun J T _ => by rw [hdz]; rfl)
  refine ⟨P.homogeneousProjection q (t - 1) (ε + 1) y, homogeneousProjection_mem _ _ _ _, ?_⟩
  have e : z - P.hyperDifferential (P.homogeneousProjection q (t - 1) (ε + 1) y) =
      P.homogeneousProjection q t ε (z - P.hyperDifferential y) := by
    rw [map_sub, homogeneousProjection_of_mem hz, hyperDifferential_homogeneousProjection hy₀,
      sub_add_cancel, hε]
  have hw : P.formsPart 0 (z - P.hyperDifferential (P.homogeneousProjection q (t - 1) (ε + 1) y)) =
      z - P.hyperDifferential (P.homogeneousProjection q (t - 1) (ε + 1) y) := by
    rw [e, formsPart_homogeneousProjection, hy]
  refine ⟨hw, ceMap_eq_zero_of_formsPart_zero hw fun J T _ => ?_⟩
  rw [map_sub, hdz, hyperDifferential_hyperDifferential, sub_zero]
  rfl

/-- **An invariant Čech cochain that is a boundary is the boundary of an invariant one.** -/
theorem exists_invariant_primitive {q t : ℤ} {ε : ZMod 2} {y : P.Cochain}
    (hy : y ∈ P.gradedCochains q (t - 1) (ε + 1))
    (hw : P.formsPart 0 (P.hyperDifferential y) = P.hyperDifferential y) :
    ∃ y' ∈ P.gradedCochains q (t - 1) (ε + 1), P.formsPart 0 y' = y' ∧
      (∀ J, ceMap (P.isRationalRep_localRep J) (y' J) = 0) ∧
      P.hyperDifferential y' = P.hyperDifferential y := by
  have hy₀ : ∀ T, y ∅ T = 0 := fun T => (hy ∅ T).1 rfl
  have htop : ∀ J T, T.card ≠ 0 → P.hyperDifferential y J T = 0 := fun J T hT => by
    rw [← hw, formsPart_apply, if_neg hT]
  obtain ⟨u, hu₀, hu⟩ := exists_formsPart_zero_eq hy₀ fun J T hT => htop J T (by omega)
  refine ⟨P.homogeneousProjection q (t - 1) (ε + 1) (y - P.hyperDifferential u),
    homogeneousProjection_mem _ _ _ _, ?_, ?_, ?_⟩
  · rw [formsPart_homogeneousProjection, hu]
  · refine ceMap_eq_zero_of_formsPart_zero (by rw [formsPart_homogeneousProjection, hu])
      fun J T hT => ?_
    rw [map_sub (P.homogeneousProjection _ _ _), homogeneousProjection_of_mem hy, map_sub,
      show P.homogeneousProjection q (t - 1) (ε + 1) (P.hyperDifferential u) =
        P.hyperDifferential (P.homogeneousProjection q (t - 1 - 1) ε u) from by
          rw [hyperDifferential_homogeneousProjection hu₀, sub_add_cancel],
      hyperDifferential_hyperDifferential, sub_zero, htop J T (by omega)]
  · rw [map_sub (P.homogeneousProjection _ _ _), homogeneousProjection_of_mem hy, map_sub,
      show P.homogeneousProjection q (t - 1) (ε + 1) (P.hyperDifferential u) =
        P.hyperDifferential (P.homogeneousProjection q (t - 1 - 1) ε u) from by
          rw [hyperDifferential_homogeneousProjection hu₀, sub_add_cancel],
      hyperDifferential_hyperDifferential, sub_zero]

end OblomkovRozansky.PeriodicComplex
