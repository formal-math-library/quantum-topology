import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Junction

/-!
# The algebra of a band slide

Gluing a series into circles is, as far as `ι_n` sees, gluing the series of its slide: every
strand of the slid circle doubled, the two copies between the regroupings at the turns of the
doubled strands, and one copy crossing the strand of the band. The inverse zigzags balance: each
pair of turns of a doubled strand takes up the inverse zigzags of both copies.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_glue_slide`.
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks GradedCompletion ChordSeries

namespace LMO

variable {R : Type} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {k m m' n : ℕ}

/-- The regroupings at a cap and at a cup, times the inverse zigzags of both strands, make the
inverse zigzag doubled. -/
theorem capTurn_mul_cupTurn_mul (hΦ : IsDrinfeldSeries Φ) {ν : ChordSeries R 1}
    (hν : ν * zigzagSeries Φ = 1) :
    capTurn Φ * cupTurn Φ *
        (extendStrands ⟨![(0 : Fin 2)], fun _ _ _ => Subsingleton.elim _ _⟩ ν *
          extendStrands ⟨![(1 : Fin 2)], fun _ _ _ => Subsingleton.elim _ _⟩ ν) =
      pullStrands (fun _ : Fin 2 => (0 : Fin 1)) ν := by
  set Δ := pullStrands (R := R) (fun _ : Fin 2 => (0 : Fin 1))
  set i₀ : Fin 1 ↪ Fin 2 := ⟨![(0 : Fin 2)], fun _ _ _ => Subsingleton.elim _ _⟩
  set i₁ : Fin 1 ↪ Fin 2 := ⟨![(1 : Fin 2)], fun _ _ _ => Subsingleton.elim _ _⟩
  have hc := fun (ι : Fin 1 ↪ Fin 2) y x => commute_extendStrands_one (R := R) ι y x
  have hΔ : ∀ y x, Commute (Δ y) x := fun y x => by
    rw [← extendStrands_refl x]
    exact (commute_extendStrands_pullStrands _ _ 0 (fun _ => rfl) x y).symm
  have hzν : zigzagSeries Φ * ν = 1 := by
    have h := (commute_extendStrands_one (Function.Embedding.refl (Fin 1)) (zigzagSeries Φ) ν).eq
    rw [extendStrands_refl] at h
    rw [h, hν]
  -- the product of the regroupings in the other order
  have hE : cupTurn Φ * capTurn Φ =
      Δ ν * (extendStrands i₀ (zigzagSeries Φ) * extendStrands i₁ (zigzagSeries Φ)) := by
    have h := congrArg (· * Δ ν) (cupTurn_mul_capTurn_mul_pullStrands hΦ)
    simp only [mul_assoc] at h
    rw [← map_mul Δ, hzν, map_one, mul_one] at h
    rw [h, (hΔ ν _).eq, mul_assoc]
  have hcen : ∀ x, Commute (cupTurn Φ * capTurn Φ) x := fun x => by
    rw [hE]
    exact (hΔ ν x).mul_left ((hc _ _ x).mul_left (hc _ _ x))
  have hswap : capTurn Φ * cupTurn Φ = cupTurn Φ * capTurn Φ := by
    refine (isUnit_cupTurn hΦ).mul_left_cancel ?_
    rw [← mul_assoc, (hcen (cupTurn Φ)).eq]
  rw [hswap, hE, mul_assoc, mul_assoc (extendStrands i₀ _),
    ← mul_assoc (extendStrands i₁ (zigzagSeries Φ)), (hc i₁ (zigzagSeries Φ) _).eq,
    mul_assoc (extendStrands i₀ ν), ← map_mul (extendStrands i₁), hzν, map_one, mul_one,
    ← map_mul, hzν, map_one, mul_one]

variable {p : Fin (k + 2) → List (Fin m × Bool)} {p' : Fin (k + 2) → List (Fin m' × Bool)}

/-- Around a series pulled back along a doubling, the regroupings at the turns of doubled
strands and the inverse zigzags of their copies are the inverse zigzags of the strands, pulled
back. -/
theorem capTurns_mul_cupTurns (hΦ : IsDrinfeldSeries Φ) {ν : ChordSeries R 1}
    (hν : ν * zigzagSeries Φ = 1) (f : Fin m' → Fin m) (P : Fin m → Fin 2 ↪ Fin m')
    (one : Fin m → Fin 1 ↪ Fin m) (hone : ∀ q, one q 0 = q) (one' : Fin m' → Fin 1 ↪ Fin m')
    (hone' : ∀ x, one' x 0 = x) (L : List (Fin m)) (hL : L.Nodup)
    (hP : ∀ q ∈ L, ∀ x, f x = q ↔ ∃ s, P q s = x) (X : ChordSeries R m) :
    (L.map fun q => extendStrands (P q) (capTurn Φ)).prod * pullStrands f X *
        (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod *
        (L.map fun q => extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν).prod =
      pullStrands f (X * (L.map fun q => extendStrands (one q) ν).prod) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    obtain ⟨hq, hL⟩ := List.nodup_cons.1 hL
    have hPq := hP q (List.mem_cons_self ..)
    have ih := ih hL fun r hr => hP r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, List.prod_cons]
    set A := (L.map fun q => extendStrands (P q) (capTurn Φ)).prod
    set B := (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod
    set N := (L.map fun q => extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν).prod
    -- the pair of the strand commutes with the rest
    have hcA : Commute (extendStrands (P q) (cupTurn Φ)) A :=
      Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
        refine commute_extendStrands_of_disjoint _ _ (fun a b h => hq ?_) _ _
        rw [← (hPq _).2 ⟨a, rfl⟩, (hP r (List.mem_cons_of_mem _ hr) _).2 ⟨b, h.symm⟩]
        exact hr
    have hcX : Commute (extendStrands (P q) (cupTurn Φ)) (pullStrands f X) :=
      commute_extendStrands_pullStrands f _ q (fun a => (hPq _).2 ⟨a, rfl⟩) _ _
    have hone2 : extendStrands (P q) (capTurn Φ) * extendStrands (P q) (cupTurn Φ) *
        (extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν) =
        pullStrands f (extendStrands (one q) ν) := by
      rw [pullStrands_extendStrands_of_fibres f (one q) (P q) (fun _ => 0)
        (fun a => by rw [hone]; exact (hPq _).2 ⟨a, rfl⟩)
        (fun x s hx => by rw [Subsingleton.elim s 0, hone] at hx; exact (hPq x).1 hx),
        ← capTurn_mul_cupTurn_mul hΦ hν, map_mul, map_mul, map_mul,
        extendStrands_extendStrands _ (P q) (one' (P q 0)) (fun s => by
          rw [Subsingleton.elim s 0, hone']; rfl),
        extendStrands_extendStrands _ (P q) (one' (P q 1)) (fun s => by
          rw [Subsingleton.elim s 0, hone']; rfl)]
    have hnn : ∀ x, Commute (extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν) x :=
      fun x => (commute_extendStrands_one _ _ x).mul_left (commute_extendStrands_one _ _ x)
    calc _ = extendStrands (P q) (capTurn Φ) *
          ((A * pullStrands f X) * extendStrands (P q) (cupTurn Φ)) * (B *
            ((extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν) * N)) := by
          simp only [mul_assoc]
      _ = extendStrands (P q) (capTurn Φ) * extendStrands (P q) (cupTurn Φ) *
          ((extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν) *
            (A * pullStrands f X * B) * N) := by
          rw [← (hcA.mul_right hcX).eq,
            (hnn (A * pullStrands f X * B)).eq]
          simp only [mul_assoc]
      _ = extendStrands (P q) (capTurn Φ) * extendStrands (P q) (cupTurn Φ) *
          (extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν) *
            (A * pullStrands f X * B * N) := by simp only [mul_assoc]
      _ = pullStrands f (extendStrands (one q) ν) * pullStrands f
            (X * (L.map fun q => extendStrands (one q) ν).prod) := by rw [hone2, ih]
      _ = _ := by
          rw [← map_mul, ← mul_assoc, (commute_extendStrands_one _ _ X).eq, mul_assoc]

/-- Gluing a series is, as far as `ι_n` sees, gluing its slide: doubled, with the regroupings at
the turns of the doubled strands and the crossing at the band, and balancing inverse zigzags. -/
theorem iotaSeries_glue_slide (hΦ : IsDrinfeldSeries Φ) (hp : IsGluing p) (hp' : IsGluing p')
    {f : Fin m' → Fin m} {κ μ : Fin m → Fin m'}
    (hdouble : ∀ z ∈ p 0, κ z.1 ≠ μ z.1 ∧ ∀ x, f x = z.1 ↔ x = κ z.1 ∨ x = μ z.1)
    (hsingle : ∀ s, s ∉ (p 0).map Prod.fst → ∀ x, f x = s ↔ x = κ s)
    (h0 : p' 0 = (p 0).map (Prod.map κ id))
    (h1 : p' 1 = (p 0).map (Prod.map μ id) ++ (p 1).map (Prod.map κ id))
    (h2 : ∀ e : Fin k, p' e.succ.succ = (p e.succ.succ).map (Prod.map κ id))
    {c i : Fin m} {P₀ P₁ : List (Fin m × Bool)} (hc : p 0 = P₀ ++ [(c, true)])
    (hi : p 1 = P₁ ++ [(i, true)])
    (one : Fin m → Fin 1 ↪ Fin m) (hone : ∀ q, one q 0 = q)
    (one' : Fin m' → Fin 1 ↪ Fin m') (hone' : ∀ x, one' x 0 = x)
    (P : Fin m → Fin 2 ↪ Fin m') (hP : ∀ q, q ∈ (p 0).map Prod.fst → P q 0 = μ q ∧ P q 1 = κ q)
    (ι₃ : Fin 3 ↪ Fin m') (hι₃ : ι₃ 0 = κ i ∧ ι₃ 1 = μ c ∧ ι₃ 2 = κ c)
    (L : List (Fin m)) (hL : L.Nodup) (hLc : c ∉ L) (hLC : ∀ q ∈ L, q ∈ (p 0).map Prod.fst)
    {ν : ChordSeries R 1} (hν : ν * zigzagSeries Φ = 1) (e : ℤ) {F T : ChordSeries R m}
    (hTF : T * F = 1) (W V : ChordSeries R m) :
    iotaSeries n (fun d => FramedChordSpace.glue hp' (component R m' d
        (extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
          extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (capTurn Φ) *
            toChordSeries (blockCrossing {2} {0} {1} e Φ)) *
          pullStrands f F * (L.map fun q => extendStrands (P q) (capTurn Φ)).prod *
          pullStrands f W * (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod *
          extendStrands (P c) (cupTurn Φ) *
          (L.map fun q => extendStrands (one' (μ q)) ν * extendStrands (one' (κ q)) ν).prod *
          extendStrands (one' (κ c)) (ν * ν) * pullStrands f V))) =
      iotaSeries n fun d => FramedChordSpace.glue hp (component R m d
        (W * extendStrands (one c) (ν * ν) * extendStrands (one i) (join isGluing_zigzagPath
          (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
          (L.map fun q => extendStrands (one q) ν).prod * V)) := by
  have hc0 : c ∈ (p 0).map Prod.fst := by simp [hc]
  have hfib : ∀ q ∈ (p 0).map Prod.fst, ∀ x, f x = q ↔ ∃ s, P q s = x := fun q hq x => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
    rw [(hdouble z hz).2, Fin.exists_fin_two, (hP _ hq).1, (hP _ hq).2]
    tauto
  have hlist : (L.map fun q => extendStrands (one' (μ q)) ν * extendStrands (one' (κ q)) ν) =
      L.map fun q => extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν :=
    List.map_congr_left fun q hq => by rw [(hP q (hLC q hq)).1, (hP q (hLC q hq)).2]
  have key := iotaSeries_glue_junction (n := n) hΦ hp hp' hdouble hsingle h0 h1 h2 hc hi (one c)
    (one i) (hone c) (hone i) ι₃ hι₃ hν e T
    (F * W * (L.map fun q => extendStrands (one q) ν).prod * V)
  rw [show W * extendStrands (one c) (ν * ν) * extendStrands (one i) (join isGluing_zigzagPath
      (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
      (L.map fun q => extendStrands (one q) ν).prod * V =
      T * extendStrands (one c) (ν * ν) * extendStrands (one i) (join isGluing_zigzagPath
      (toChordSeries (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) *
      (F * W * (L.map fun q => extendStrands (one q) ν).prod * V) by
        have h := ((commute_extendStrands_one (one c) (ν * ν) T).mul_left
          (commute_extendStrands_one (one i) (join isGluing_zigzagPath (toChordSeries
            (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) T)).eq
        have h' := ((commute_extendStrands_one (one c) (ν * ν) W).mul_left
          (commute_extendStrands_one (one i) (join isGluing_zigzagPath (toChordSeries
            (assoc {2} {0} {1} Φ * halfBraid {0} {2} e * assoc {1} {2} {0} Φ))) W)).eq
        rw [mul_assoc T, ← h, mul_assoc W, ← h', mul_assoc _ T, ← mul_assoc T, ← mul_assoc T,
          ← mul_assoc T, hTF, one_mul]
        simp only [mul_assoc], key]
  refine congrArg _ (funext fun d => congrArg _ (congrArg _ ?_))
  set B := (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod
  set A := (L.map fun q => extendStrands (P q) (capTurn Φ)).prod
  rw [hlist]
  set N := (L.map fun q => extendStrands (one' (P q 0)) ν * extendStrands (one' (P q 1)) ν).prod
  have hcap : A * pullStrands f W * B * N =
      pullStrands f (W * (L.map fun q => extendStrands (one q) ν).prod) :=
    capTurns_mul_cupTurns hΦ hν f P one hone one' hone' L hL (fun q hq => hfib q (hLC q hq)) W
  have hcu : extendStrands ι₃ (extendStrands (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) (cupTurn Φ)) =
      extendStrands (P c) (cupTurn Φ) :=
    extendStrands_extendStrands _ _ _ (fun s => by
      fin_cases s
      · exact hι₃.2.1.trans (hP c hc0).1.symm
      · exact hι₃.2.2.trans (hP c hc0).2.symm) _
  have hν2 : extendStrands ι₃ (extendStrands ⟨![2], fun _ _ _ => Subsingleton.elim _ _⟩ (ν * ν)) =
      extendStrands (one' (κ c)) (ν * ν) :=
    extendStrands_extendStrands _ _ _ (fun s => by
      rw [Subsingleton.elim s 0, hone']; exact hι₃.2.2) _
  have hcX : ∀ X, Commute (extendStrands (P c) (cupTurn Φ)) (pullStrands f X) := fun X =>
    commute_extendStrands_pullStrands f _ c (fun a => (hfib c hc0 _).2 ⟨a, rfl⟩) _ _
  have hcP : ∀ y, Commute (extendStrands (P c) (cupTurn Φ))
      ((L.map fun q => extendStrands (P q) y).prod) := fun y =>
    Commute.list_prod_right _ _ fun z hz => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hz
      refine commute_extendStrands_of_disjoint _ _ (fun a b h => hLc ?_) _ _
      rw [← (hfib c hc0 _).2 ⟨a, rfl⟩, (hfib r (hLC r hr) _).2 ⟨b, h.symm⟩]
      exact hr
  set Q := (L.map fun q => extendStrands (one q) ν).prod
  simp only [map_mul (pullStrands f), map_mul (extendStrands ι₃), hcu, hν2]
  rw [mul_assoc (pullStrands f F), ← map_mul (pullStrands (R := R) f) W, ← hcap]
  set E₃ := extendStrands (R := R) ι₃
  set C := extendStrands (P c) (cupTurn Φ)
  set M := extendStrands (one' (κ c)) (ν * ν)
  calc _ = extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
        (E₃ (extendStrands ⟨![0, 2], by decide⟩ (capTurn Φ)) *
          E₃ (toChordSeries (blockCrossing {2} {0} {1} e Φ))) *
        ((pullStrands f F * A * pullStrands f W * B * C) * N * M) * pullStrands f V := by
        simp only [mul_assoc]
    _ = extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
        (E₃ (extendStrands ⟨![0, 2], by decide⟩ (capTurn Φ)) *
          E₃ (toChordSeries (blockCrossing {2} {0} {1} e Φ))) *
        ((C * (pullStrands f F * A * pullStrands f W * B)) * N * M) * pullStrands f V := by
        rw [((((hcX F).mul_right (hcP _)).mul_right (hcX W)).mul_right (hcP _)).eq]
    _ = extendStrands (Equiv.swap (κ i) (μ c)).toEmbedding (pullStrands f T) *
        (E₃ (extendStrands ⟨![0, 2], by decide⟩ (capTurn Φ)) *
          E₃ (toChordSeries (blockCrossing {2} {0} {1} e Φ)) * C) *
        (pullStrands f F * A * pullStrands f W * B * N * M) * pullStrands f V := by
        simp only [mul_assoc]
    _ = _ := by
        have hM : ∀ x, Commute M x := commute_extendStrands_one _ _
        rw [← (hM (pullStrands f F * A * pullStrands f W * B * N)).eq]
        simp only [mul_assoc]

end LMO

end Canon.FiniteType

end
