import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableWordValue
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideClosure

/-!
# A band slide of a closed word

The closure of a word and the closure of its cable with a letter on top have the same `ι_n` of
their values, corrected by the hump once more than the strands of each circle, up to the framing
of the joined circle.

## Main results

* `Canon.FiniteType.LMO.iotaSeries_glue_slide_word`.
-/

noncomputable section

namespace Canon.FiniteType.LMO

open _root_.Canon.FiniteType.Gluing CupTree BraidWord CableFormula Function StrandBlocks Kontsevich
  ChordSeries

variable {n k N nn : ℕ} {s : Fin (n + 2) → ℕ} {w : BraidWord (n + 2)}
  {x : Fin (k + 2) → Fin (n + 2)}

/-- The value of a closed word against the value of its cable with a letter on top. -/
theorem iotaSeries_glue_slide_word (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N)
    (hs2 : ∀ q, s q =
      if (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle 0 q then 2 else 1)
    (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x))
    (g : Fin (N - 1)) (hg : (g : ℕ) = 1) (b : Bool)
    (hp' : IsGluing (closureGluing
      (BraidGroup.toPerm (BraidGroup.ofWord
        (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))⁻¹ (cableStart hs hN x)))
    (hx0 : x 0 = 0) (hx1 : x 1 = 1)
    {H : ∀ l, ChordSpace ℂ Skeleton.circle l} {ν : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (hν : ν * UnframedCircleSeries.mk H = 1) :
    iotaSeries nn ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ :
          Equiv.Perm (Fin (n + 2))) (x j) + 1)))
        fun d => FramedChordSpace.glue hp (component ℂ ((n + 2) + (n + 2)) d
          (braidValue kzAssociator w))) =
      iotaSeries nn ((List.finRange (k + 2)).foldr (fun j => CircleChordSeries.connectSumAt (.inl j)
        (ν.deframe ^ (minimalPeriod ((BraidGroup.toPerm (BraidGroup.ofWord
            (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))⁻¹ : Equiv.Perm (Fin N))
              (cableStart hs hN x j) + 1) *
          framingFactor (if j = 1 then -(if b then 1 else -1) else 0)))
        fun d => FramedChordSpace.glue hp' (component ℂ (N + N) d
          (braidValue kzAssociator (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))) := by
  choose f hf using fun a => exists_cablePlaces (s := s) hN a
  set σ := BraidGroup.toPerm (BraidGroup.ofWord w)
  set κ := bothSides (firstPlace hs hN)
  set μ := bothSides (lastPlace hs hN)
  have hσs : ∀ q, s (σ q) = s q := congrFun (comp_toPerm_of_sameCycle hs2)
  have h0 : s 0 = 2 := by simpa using size_iterate_zero hs2 0
  have hne : ∀ q, s q = 2 → μ (rightStrand q) ≠ κ (rightStrand q) := fun q hq h => by
    simp only [μ, κ, bothSides_rightStrand, rightStrand_inj] at h
    have := (eq_of_firstPlace_eq_lastPlace hs hN h.symm).2
    omega
  have hne' : ∀ z, z ∈ (closureGluing σ⁻¹ x 0).map Prod.fst → μ z ≠ κ z := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact (cable_double hs hN hs2 hx0 hf hy).1.symm
  let dflt : Fin 2 ↪ Fin (N + N) := ⟨![μ (rightStrand 0), κ (rightStrand 0)], fun a a' h => by
    fin_cases a <;> fin_cases a' <;>
      first | rfl | exact absurd h (hne 0 h0) | exact absurd h.symm (hne 0 h0)⟩
  let P : Fin ((n + 2) + (n + 2)) → Fin 2 ↪ Fin (N + N) := fun z =>
    if h : μ z = κ z then dflt else ⟨![μ z, κ z], fun a a' e => by
      fin_cases a <;> fin_cases a' <;> first | rfl | exact absurd e h | exact absurd e.symm h⟩
  have hP : ∀ z, μ z ≠ κ z → P z 0 = μ z ∧ P z 1 = κ z := fun z h => by
    simp only [P, dif_neg h]
    exact ⟨rfl, rfl⟩
  have h10 : σ 1 ≠ σ 0 := fun h => absurd (σ.injective h) (by simp)
  let ι₃ : Fin 3 ↪ Fin (N + N) :=
    ⟨![κ (rightStrand (σ 1)), μ (rightStrand (σ 0)), κ (rightStrand (σ 0))], fun a a' h => by
      have hc := hne (σ 0) ((hσs 0).trans h0)
      have h₁ : κ (rightStrand (σ 1)) ≠ μ (rightStrand (σ 0)) := fun e => h10 <|
        (eq_of_firstPlace_eq_lastPlace hs hN
          (by simpa [κ, μ, bothSides_rightStrand, rightStrand_inj] using e)).1
      have h₂ : κ (rightStrand (σ 1)) ≠ κ (rightStrand (σ 0)) := fun e => h10 <|
        firstPlace_injective hs hN (by simpa [κ, bothSides_rightStrand, rightStrand_inj] using e)
      fin_cases a <;> fin_cases a' <;>
        first | rfl | exact absurd h h₁ | exact absurd h.symm h₁ | exact absurd h h₂ |
          exact absurd h.symm h₂ | exact absurd h hc | exact absurd h.symm hc⟩
  obtain ⟨u, hu⟩ := ((isUnit_combFactor isDrinfeldSeries_kzSeries (1 : Fin (n + 2))).map
    toChordSeries).map (permuteStrands (R := ℂ) (rightPerm σ))
  obtain ⟨hnd, hnc, -⟩ := innerBraided_spec σ⁻¹ x 0
  rw [hx0] at hnd hnc
  have hmem : ∀ z, z ∈ innerBraided σ⁻¹ 0 ↔
      z ≠ rightStrand (σ 0) ∧ ∃ q, s q = 2 ∧ rightStrand q = z := fun z => by
    constructor
    · intro hz
      refine ⟨fun h => hnc (show rightStrand (σ⁻¹.symm 0) ∈ _ from h ▸ hz), ?_⟩
      simp only [innerBraided, List.map_map, List.mem_map, comp_apply] at hz
      obtain ⟨j, -, rfl⟩ := hz
      exact ⟨_, size_iterate_zero hs2 j, rfl⟩
    · rintro ⟨hz, q, hq, rfl⟩
      obtain ⟨e, he⟩ := (Equiv.Perm.sameCycle_inv.2 (sameCycle_of_eq_two hs2 hq)).exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow, ← iterate_mod_minimalPeriod_eq] at he
      simp only [innerBraided, List.map_map, List.mem_map, comp_apply]
      refine ⟨_, List.mem_range.2 ?_, congrArg rightStrand he⟩
      have hpos := minimalPeriod_pos_of_mem_periodicPts
        ((σ⁻¹ : Equiv.Perm _).injective.mem_periodicPts (0 : Fin (n + 2)))
      refine lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.mod_lt _ hpos)) fun hlast =>
        hz (congrArg rightStrand ?_)
      rw [hlast] at he
      refine ((Equiv.eq_symm_apply (σ⁻¹ : Equiv.Perm _)).2 ?_ : q = (σ⁻¹).symm 0)
      rw [← he, ← iterate_succ_apply' (⇑(σ⁻¹ : Equiv.Perm (Fin (n + 2)))),
        Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, iterate_minimalPeriod]
  rw [kzAssociator_eq]
  refine iotaSeries_glue_slide_closure hs hN hs2 hp hx0 hx1 g hg b hf P
    (fun z hz => hP z (hne' z hz)) ι₃ ⟨rfl, rfl, rfl⟩ hH hν (e := if b then 1 else -1)
    (by cases b <;> simp) (T := ↑u⁻¹) (F := (u : ChordSeries ℂ ((n + 2) + (n + 2))))
    (Units.inv_mul u) fun Y hY d => ?_
  rw [hu]
  exact glue_cableWordValue hs hN hs2 hp hx0 hx1 isDrinfeldSeries_kzSeries g hg b hf _ P
    (fun q hq => hP _ (hne q hq)) rfl rfl ι₃ ⟨rfl, rfl, rfl⟩ _ hnd hmem
    (by rw [← hu, Units.inv_mul]) Y hY d

end Canon.FiniteType.LMO

end
