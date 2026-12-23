import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TurnDoubling
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BandLocal

/-!
# The junction of a band

A series glued into circles has, between two factors, the crossing on a zigzag of the strand `i`,
and the doubled inverse of the zigzag on the strand `c` of another circle. Doubling the circle of
`c` and joining one copy to the circle of `i` there gives, as far as `ι_n` sees, the crossing of
the strand `i` with that copy beside the other one, between the regroupings at the turns of a
doubled strand.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_glue_junction`.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks GradedCompletion ChordSeries

variable {R : Type*} [CommRing R] {k l m : ℕ} {q : Fin l → List (Fin m × Bool)}

/-- Joining pieces that carry nothing gives nothing. -/
theorem ChordSeries.join_one (hq : IsGluing q) : join hq (1 : ChordSeries R m) = 1 := by
  rw [← map_one (extendStrands (⟨Fin.elim0, fun a => a.elim0⟩ : Fin 0 ↪ Fin m)),
    join_extendStrands_eq hq (isGluing_singlePieces (Function.Embedding.refl (Fin 0)))
      ⟨Fin.elim0, fun a => a.elim0⟩ (⟨Fin.elim0, fun a => a.elim0⟩ : Fin 0 ↪ Fin l)
      (funext fun c => ?_), join_singlePieces, extendStrands_refl, map_one]
  simp [comp, singlePieces_eq_nil _ (fun s : Fin 0 => s.elim0), substPieces,
    List.flatMap_eq_nil_iff]

/-- Joined series that start with one start with one. -/
theorem ChordSeries.component_zero_join (hq : IsGluing q) {x : ChordSeries R m}
    (hx : GradedCompletion.component 0 x = 1) :
    GradedCompletion.component 0 (join hq x) = 1 := by
  have h1 : GradedCompletion.component 0 (1 : ChordSeries R m) = 1 := by simp [component_one]
  rw [gradedComponent_join, hx, ← h1, ← gradedComponent_join, join_one]
  simp [component_one]

variable [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)}

/-- The regrouping at a cup is invertible. -/
theorem isUnit_cupTurn (hΦ : IsDrinfeldSeries Φ) : IsUnit (cupTurn Φ : ChordSeries R 2) :=
  isUnit_of_component_zero_eq_one (component_zero_join _ (by
    rw [toChordSeries, component_map, component_zero_assoc hΦ, map_one]))

/-- The regrouping at a cap is invertible. -/
theorem isUnit_capTurn (hΦ : IsDrinfeldSeries Φ) : IsUnit (capTurn Φ : ChordSeries R 2) :=
  isUnit_of_component_zero_eq_one (component_zero_join _ (by
    rw [toChordSeries, component_map, component_zero_assoc hΦ, map_one]))

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {m' n : ℕ}
  {p : Fin (k + 2) → List (Fin m × Bool)} {p' : Fin (k + 2) → List (Fin m' × Bool)}

omit [Algebra ℚ R] in
/-- A series on one strand is central among the series on several. -/
theorem commute_extendStrands_one (ι : Fin 1 ↪ Fin m) (y : ChordSeries R 1) (x : ChordSeries R m) :
    Commute (extendStrands ι y) x := by
  conv_rhs => rw [← pullStrands_id x]
  exact commute_extendStrands_pullStrands id ι (ι 0) (fun a => by rw [Subsingleton.elim a 0]; rfl) y x

/-- On the three strands of a band: the two joined halves between the doubled inverse zigzags are
the crossing between the regroupings at the turns and two inverse zigzags on the other copy. -/
theorem band_junction (hΦ : IsDrinfeldSeries Φ) {ν : ChordSeries R 1}
    (hν : ν * zigzagSeries Φ = 1) (e : ℤ) :
    extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3)
          (pullStrands (fun _ : Fin 2 => (0 : Fin 1)) ν) *
        (join (isGluing_bandPieces (0 : Fin 3) 1) (pullStrands (addTwo (![0, 1, 1] : Fin 3 → Fin 2))
            (toChordSeries (assoc ({1} : Finset (Fin (2 + 2))) {2} {0} Φ))) *
          join (isGluing_zigzagPieces (1 : Fin 3))
            (pullStrands (addTwo (![0, 1, 1] : Fin 3 → Fin 2)) (toChordSeries (bandLower Φ e)))) *
        extendStrands (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3)
          (pullStrands (fun _ : Fin 2 => (0 : Fin 1)) ν) =
      extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (capTurn Φ) *
        toChordSeries (blockCrossing {2} {0} {1} e Φ) *
        extendStrands (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) (cupTurn Φ) *
        extendStrands ⟨![2], fun _ _ _ => Subsingleton.elim _ _⟩ (ν * ν) := by
  set Δ := pullStrands (R := R) (fun _ : Fin 2 => (0 : Fin 1))
  set U := pullStrands (addTwo (![0, 1, 1] : Fin 3 → Fin 2))
    (toChordSeries (assoc ({1} : Finset (Fin (2 + 2))) {2} {0} Φ))
  set L := pullStrands (addTwo (![0, 1, 1] : Fin 3 → Fin 2)) (toChordSeries (bandLower Φ e))
  set ι₀₂ : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  set ι₁₂ : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
  have hU := extendStrands_cupTurn_mul_band hΦ isGluing_zigzagPath isGluing_cupTurnPath
  have hL := band_mul_extendStrands_capTurn hΦ isGluing_zigzagPath isGluing_capTurnPath e
  have hzν : zigzagSeries Φ * ν = 1 := by
    have h1 := (commute_extendStrands_one (Function.Embedding.refl (Fin 1)) (zigzagSeries Φ) ν).eq
    rw [extendStrands_refl] at h1
    rw [h1, hν]
  let ι' : Fin 3 → Fin 1 ↪ Fin 3 := fun s => ⟨fun _ => s, fun _ _ _ => Subsingleton.elim _ _⟩
  let sgl : Fin 3 → ChordSeries R 1 → ChordSeries R 3 := fun s => extendStrands (ι' s)
  have hι' : ∀ (a : Fin 3) (h : Function.Injective ![a]), (⟨![a], h⟩ : Fin 1 ↪ Fin 3) = ι' a :=
    fun a h => Function.Embedding.ext fun t => by fin_cases t; rfl
  have hE : ∀ (ι : Fin 2 ↪ Fin 3) (a b : Fin 3), ι 0 = a → ι 1 = b →
      extendStrands ι (cupTurn Φ) * extendStrands ι (capTurn Φ) =
        extendStrands ι (Δ ν) * (sgl a (zigzagSeries Φ) * sgl b (zigzagSeries Φ)) := by
    intro ι a b ha hb
    have h := congrArg (fun x => extendStrands ι (x * Δ ν))
      (cupTurn_mul_capTurn_mul_pullStrands hΦ)
    simp only [mul_assoc] at h
    rw [← map_mul Δ, hzν, map_one, mul_one] at h
    rw [map_mul, map_mul, map_mul, extendStrands_extendStrands _ ι (ι' a) (fun s => by
        rw [Subsingleton.elim s 0]; exact ha),
      extendStrands_extendStrands _ ι (ι' b) (fun s => by
        rw [Subsingleton.elim s 0]; exact hb)] at h
    rw [h, ← mul_assoc]
    exact ((commute_extendStrands_one _ _ _).mul_left (commute_extendStrands_one _ _ _)).eq
  have hνz : ∀ s, sgl s ν * sgl s (zigzagSeries Φ) = 1 := fun s => by
    simp only [sgl, ← map_mul, hν, map_one]
  have hUpper : extendStrands ι₀₂ (Δ ν) * join (isGluing_bandPieces (0 : Fin 3) 1) U =
      sgl 2 ν * extendStrands ι₀₂ (capTurn Φ) := by
    refine ((isUnit_cupTurn hΦ).map (extendStrands ι₀₂)).mul_left_cancel ?_
    have hc : Commute (extendStrands ι₀₂ (cupTurn Φ)) (extendStrands ι₀₂ (Δ ν)) :=
      (show Commute (cupTurn Φ) (Δ ν) by
        rw [← extendStrands_refl (cupTurn Φ)]
        exact commute_extendStrands_pullStrands _ _ 0 (fun _ => rfl) _ _).map _
    have hU' : extendStrands ι₀₂ (cupTurn Φ) * join (isGluing_bandPieces (0 : Fin 3) 1) U =
        sgl 0 (zigzagSeries Φ) := by
      show _ = extendStrands (ι' 0) _
      rw [← hι' 0 (fun _ _ _ => Subsingleton.elim _ _)]
      exact hU
    calc extendStrands ι₀₂ (cupTurn Φ) *
          (extendStrands ι₀₂ (Δ ν) * join (isGluing_bandPieces (0 : Fin 3) 1) U) =
        extendStrands ι₀₂ (Δ ν) *
          (extendStrands ι₀₂ (cupTurn Φ) * join (isGluing_bandPieces (0 : Fin 3) 1) U) := by
          rw [← mul_assoc, hc.eq, mul_assoc]
      _ = extendStrands ι₀₂ (Δ ν) * (sgl 0 (zigzagSeries Φ) *
          (sgl 2 ν * sgl 2 (zigzagSeries Φ))) := by rw [hU', hνz, mul_one]
      _ = sgl 2 ν * (extendStrands ι₀₂ (cupTurn Φ) * extendStrands ι₀₂ (capTurn Φ)) := by
          rw [hE ι₀₂ 0 2 rfl rfl, ← mul_assoc (sgl 2 ν),
            (commute_extendStrands_one (ι' 2) ν (extendStrands ι₀₂ (Δ ν))).eq, mul_assoc,
            ← mul_assoc (sgl 2 ν),
            (commute_extendStrands_one (ι' 2) ν (sgl 0 (zigzagSeries Φ))).eq, mul_assoc]
      _ = extendStrands ι₀₂ (cupTurn Φ) * (sgl 2 ν * extendStrands ι₀₂ (capTurn Φ)) := by
          rw [← mul_assoc, (commute_extendStrands_one (ι' 2) ν (extendStrands ι₀₂ (cupTurn Φ))).eq,
            mul_assoc]
  have hLower : join (isGluing_zigzagPieces (1 : Fin 3)) L * extendStrands ι₁₂ (Δ ν) =
      toChordSeries (blockCrossing {2} {0} {1} e Φ) * extendStrands ι₁₂ (cupTurn Φ) * sgl 2 ν := by
    refine ((isUnit_capTurn hΦ).map (extendStrands ι₁₂)).mul_right_cancel ?_
    have hc : Commute (extendStrands ι₁₂ (Δ ν)) (extendStrands ι₁₂ (capTurn Φ)) :=
      (show Commute (Δ ν) (capTurn Φ) by
        rw [← extendStrands_refl (capTurn Φ)]
        exact (commute_extendStrands_pullStrands _ _ 0 (fun _ => rfl) _ _).symm).map _
    have hL' : join (isGluing_zigzagPieces (1 : Fin 3)) L * extendStrands ι₁₂ (capTurn Φ) =
        toChordSeries (blockCrossing {2} {0} {1} e Φ) * sgl 1 (zigzagSeries Φ) := by
      show _ = _ * extendStrands (ι' 1) _
      rw [← hι' 1 (fun _ _ _ => Subsingleton.elim _ _)]
      exact hL
    calc join (isGluing_zigzagPieces (1 : Fin 3)) L * extendStrands ι₁₂ (Δ ν) *
          extendStrands ι₁₂ (capTurn Φ) =
        toChordSeries (blockCrossing {2} {0} {1} e Φ) * sgl 1 (zigzagSeries Φ) *
          extendStrands ι₁₂ (Δ ν) := by rw [mul_assoc, hc.eq, ← mul_assoc, hL']
      _ = toChordSeries (blockCrossing {2} {0} {1} e Φ) * (extendStrands ι₁₂ (Δ ν) *
          (sgl 1 (zigzagSeries Φ) * (sgl 2 (zigzagSeries Φ) * sgl 2 ν))) := by
          rw [(commute_extendStrands_one (ι' 2) (zigzagSeries Φ) (sgl 2 ν)).eq, hνz, mul_one,
            mul_assoc, (commute_extendStrands_one (ι' 1) (zigzagSeries Φ)
              (extendStrands ι₁₂ (Δ ν))).eq]
      _ = toChordSeries (blockCrossing {2} {0} {1} e Φ) *
          (extendStrands ι₁₂ (cupTurn Φ) * extendStrands ι₁₂ (capTurn Φ) * sgl 2 ν) := by
          rw [hE ι₁₂ 1 2 rfl rfl]
          simp only [mul_assoc]
      _ = _ := by
          rw [mul_assoc (extendStrands ι₁₂ (cupTurn Φ)),
            ← (commute_extendStrands_one (ι' 2) ν (extendStrands ι₁₂ (capTurn Φ))).eq]
          simp only [mul_assoc, sgl]
  rw [← mul_assoc (extendStrands ι₀₂ (Δ ν)), hUpper, mul_assoc _ (join _ L), hLower,
    show extendStrands (⟨![2], fun _ _ _ => Subsingleton.elim _ _⟩ : Fin 1 ↪ Fin 3) (ν * ν) =
      sgl 2 ν * sgl 2 ν by
        rw [map_mul]
        exact congrArg₂ (· * ·)
          (congrArg (fun ι => extendStrands ι ν) (hι' 2 fun _ _ _ => Subsingleton.elim _ _))
          (congrArg (fun ι => extendStrands ι ν) (hι' 2 fun _ _ _ => Subsingleton.elim _ _)),
    (commute_extendStrands_one (ι' 2) ν (extendStrands ι₀₂ (capTurn Φ))).eq]
  simp only [mul_assoc]
  refine congrArg (extendStrands ι₀₂ (capTurn Φ) * ·) ?_
  rw [← mul_assoc (sgl 2 ν), (commute_extendStrands_one (ι' 2) ν _).eq, mul_assoc,
    ← mul_assoc (sgl 2 ν) (extendStrands ι₁₂ (cupTurn Φ)),
    (commute_extendStrands_one (ι' 2) ν (extendStrands ι₁₂ (cupTurn Φ))).eq, mul_assoc]

/-- A band with the crossing on a zigzag, above and below it the inverse zigzag on the doubled
strand, against the crossing with the copy between the regroupings at the turns. -/
theorem iotaSeries_glue_junction (hΦ : IsDrinfeldSeries Φ) (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ e : Fin k, p' e.succ.succ = (p e.succ.succ).map (Prod.map κ id))
    {c i : Fin m} {P₀ P₁ : List (Fin m × Bool)} (hc : p 0 = P₀ ++ [(c, true)])
    (hi : p 1 = P₁ ++ [(i, true)]) (ιc ιi : Fin 1 ↪ Fin m) (hιc : ιc 0 = c) (hιi : ιi 0 = i)
    (ι₃ : Fin 3 ↪ Fin m') (hι₃ : ι₃ 0 = κ i ∧ ι₃ 1 = μ c ∧ ι₃ 2 = κ c)
    {ν : ChordSeries R 1} (hν : ν * zigzagSeries Φ = 1) (e : ℤ) (T Z : ChordSeries R m) :
    iotaSeries n (fun d => FramedChordSpace.glue hp (component R m d
        (T * extendStrands ιc (ν * ν) * extendStrands ιi (join isGluing_zigzagPath
          (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
          Z))) =
      iotaSeries n fun d => FramedChordSpace.glue hp' (component R m' d
        (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
          extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (capTurn Φ) *
            toChordSeries (blockCrossing {2} {0} {1} e Φ) *
            extendStrands (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) (cupTurn Φ) *
            extendStrands ⟨![2], fun _ _ _ => Subsingleton.elim _ _⟩ (ν * ν)) *
          pullStrands f Z)) := by
  have hc0 : (c, true) ∈ p 0 := by simp [hc]
  have hi1 : (i, true) ∈ p 1 := by simp [hi]
  have hin : i ∉ (p 0).map Prod.fst := fun h => by
    obtain ⟨⟨_, b⟩, hz, rfl⟩ := List.mem_map.1 h
    exact absurd (hp.eq_of_mem hz hi1) (by simp)
  have hic : i ≠ c := fun h => hin (List.mem_map.2 ⟨_, hc0, h.symm⟩)
  have fκi : f (κ i) = i := (hsingle i hin _).2 rfl
  have hfib : ∀ x, f x = c ↔ x = κ c ∨ x = μ c := (hdouble _ hc0).2
  let ι₂ : Fin 2 ↪ Fin m := ⟨![i, c], fun a b => by
    fin_cases a <;> fin_cases b <;> simp [hic, hic.symm]⟩
  let κ₂ : Fin 2 ↪ Fin m' := ⟨![κ c, μ c], fun a b => by
    fin_cases a <;> fin_cases b <;> simp [(hdouble _ hc0).1, (hdouble _ hc0).1.symm]⟩
  -- the band
  set Δ := pullStrands (R := R) (fun _ : Fin 2 => (0 : Fin 1)) with hΔ
  set ι₀₂ : Fin 2 ↪ Fin 3 := ⟨![0, 2], by decide⟩
  set ι₁₂ : Fin 2 ↪ Fin 3 := ⟨![1, 2], by decide⟩
  have hband := iotaSeries_glue_band (n := n) hp hp' hdouble hsingle h0 h1 h2 hc hi ι₂
    ⟨rfl, rfl⟩ ι₃ hι₃ (T * extendStrands ιc ν) (extendStrands ιc ν * Z)
    (toChordSeries (assoc {1} {2} {0} Φ)) (toChordSeries (bandLower Φ e))
  have hA : T * extendStrands ιc (ν * ν) * extendStrands ιi (join isGluing_zigzagPath
      (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) * Z =
      T * extendStrands ιc ν * extendStrands ι₂ (join (isGluing_zigzagPieces 0)
        (toChordSeries (assoc {1} {2} {0} Φ) * toChordSeries (bandLower Φ e))) *
        (extendStrands ιc ν * Z) := by
    rw [join_band_kink hΦ isGluing_zigzagPath, extendStrands_extendStrands _ ι₂ ιi fun s => by
      rw [Subsingleton.elim s 0, hιi]; rfl, map_mul]
    simp only [mul_assoc]
    refine congrArg (T * ·) (congrArg (_ * ·) ?_)
    rw [← mul_assoc, (commute_extendStrands_one ιc _ _).eq, mul_assoc]
  -- the doubled inverse zigzag
  have hpull : pullStrands f (extendStrands ιc ν) = extendStrands κ₂ (Δ ν) := by
    refine pullStrands_extendStrands_of_fibres _ _ _ _ (fun a => ?_) (fun x s hx => ?_) _
    · fin_cases a
      · exact ((hfib _).2 (.inl rfl)).trans hιc.symm
      · exact ((hfib _).2 (.inr rfl)).trans hιc.symm
    · rw [Subsingleton.elim s 0, hιc, hfib] at hx
      rcases hx with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hsym : Δ ν = extendStrands (Equiv.swap (0 : Fin 2) 1).toEmbedding (Δ ν) := by
    rw [hΔ, ← permuteStrands, permuteStrands_eq_pullStrands,
      pullStrands_pullStrands _ _ _ fun _ => rfl]
  have hlo : extendStrands κ₂ (Δ ν) = extendStrands ι₃ (extendStrands ι₁₂ (Δ ν)) := by
    rw [extendStrands_extendStrands ι₁₂ ι₃ (ι₁₂.trans ι₃) fun _ => rfl]
    conv_lhs => rw [hsym]
    rw [extendStrands_extendStrands _ κ₂ (ι₁₂.trans ι₃) fun s => ?_]
    fin_cases s
    · exact hι₃.2.1.symm
    · exact hι₃.2.2.symm
  have hup : extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (extendStrands κ₂ (Δ ν)) =
      extendStrands ι₃ (extendStrands ι₀₂ (Δ ν)) := by
    rw [extendStrands_extendStrands ι₀₂ ι₃ (ι₀₂.trans ι₃) fun _ => rfl]
    conv_lhs => rw [hsym]
    rw [extendStrands_extendStrands _ κ₂ ((Equiv.swap (0 : Fin 2) 1).toEmbedding.trans κ₂)
      fun _ => rfl, extendStrands_extendStrands _ _ (ι₀₂.trans ι₃) fun s => ?_]
    have h1 : κ c ≠ κ i := fun h => hic (by
      rw [← fκi, ← h]; exact (hfib _).2 (.inl rfl))
    fin_cases s
    · exact (Equiv.swap_apply_right _ _).trans hι₃.1.symm
    · exact (Equiv.swap_apply_of_ne_of_ne h1 (hdouble _ hc0).1).trans hι₃.2.2.symm
  rw [hA, hband]
  refine congrArg _ (funext fun d => congrArg _ (congrArg _ ?_))
  rw [map_mul (pullStrands f), map_mul (pullStrands f), hpull,
    map_mul (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding), hup, hlo]
  have key' := congrArg (fun x => extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding
    (pullStrands f T) * extendStrands ι₃ x * pullStrands f Z) (band_junction hΦ hν e)
  simp only [map_mul, mul_assoc] at key' ⊢
  exact key'

end LMO

end Canon.FiniteType

end
