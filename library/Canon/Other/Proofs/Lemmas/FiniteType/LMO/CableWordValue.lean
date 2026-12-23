import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.TwistClosure
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableClosure
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.CableTopLetter

/-!
# The value of a cable with a letter, closed

The first circle of a closed braid is doubled and a letter joins one copy to the second circle.
Glued, the value of the cable is that of the braid pulled back to the cable, with the regroupings
at one cap and at one cup on the copies of every doubled strand and, at the band, the crossing
between the regroupings of the braid at the strand of the second circle.

## Main results

* `Canon.FiniteType.CupTree.rightStrand_mem_closureGluing`: the doubled strands.
* `Canon.FiniteType.CupTree.glue_cableWordValue`.
-/

noncomputable section

namespace Canon.FiniteType.CupTree

open HorizontalChordAlgebra GradedCompletion StrandBlocks _root_.Canon.FiniteType.Gluing
  ChordSeries BraidWord CableFormula Function

/-- The value of a word with one more letter on top. -/
theorem braidValue_append_singleton {R : Type*} [CommRing R] [Algebra ℚ R] {m : ℕ}
    (Φ : ChordSeries R 3) (a : Fin (m - 1) × Bool) :
    ∀ u : BraidWord m, braidValue Φ (u ++ [a] : BraidWord m) =
      permuteStrands (rightPerm (BraidGroup.toPerm (BraidGroup.ofWord u))) (letterValue Φ a.1 a.2) *
        braidValue Φ u
  | [] => by
    simp only [List.nil_append, braidValue, map_one, one_mul, mul_one, BraidGroup.ofWord_nil,
      rightPerm_one]
    exact (extendStrands_refl _).symm
  | (j, b') :: u => by
    have hperm : BraidGroup.toPerm (BraidGroup.ofWord ((j, b') :: u)) =
        Equiv.swap (BraidGroup.left j) (BraidGroup.right j) *
          BraidGroup.toPerm (BraidGroup.ofWord u) := by
      cases b' <;> simp [Equiv.swap_inv]
    simp only [List.cons_append, braidValue]
    rw [braidValue_append_singleton Φ a u, map_mul, mul_assoc, hperm, rightPerm_mul]
    congr 1
    exact extendStrands_extendStrands _ _ _ (fun _ => rfl) _

/-- Renaming the braided strands by an exchange is an exchange. -/
theorem rightPerm_swap {m : ℕ} (a b : Fin m) :
    rightPerm (Equiv.swap a b) = Equiv.swap (rightStrand a) (rightStrand b) := by
  refine Equiv.ext fun z => ?_
  induction z using strand_cases with
  | hl q =>
    rw [rightPerm_leftStrand, Equiv.swap_apply_of_ne_of_ne (leftStrand_ne_rightStrand _ _)
      (leftStrand_ne_rightStrand _ _)]
  | hr q =>
    rw [rightPerm_rightStrand]
    exact Function.Injective.map_swap (fun _ _ h => rightStrand_inj.1 h) _ _ _

/-- A crossing of single strands on moved strands. -/
theorem extendStrands_blockCrossing {R : Type*} [CommRing R] [Algebra ℚ R]
    {Φ : FreeSeries R (Fin 2)} {m m' : ℕ} (ι : Fin m ↪ Fin m') {A B C : Finset (Fin m)}
    (h : Disjoint B C) (e : ℤ) :
    extendStrands ι (toChordSeries (blockCrossing A B C e Φ)) =
      toChordSeries (blockCrossing (A.map ι) (B.map ι) (C.map ι) e Φ) := by
  have hg : ∀ a j, Function.partialInv ι a = some j ↔ ι j = a := fun a j =>
    ι.injective.isPartialInv j a
  rw [extendStrands_toChordSeries ι _ hg]
  simp only [blockCrossing, map_mul (strandMapSeries _), strandMapSeries_assoc,
    strandMapSeries_halfBraid _ h, StrandBlocks.preimage_eq_map hg]

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : FreeSeries R (Fin 2)} {k n N : ℕ}
  {s : Fin (n + 2) → ℕ} {w : BraidWord (n + 2)} {x : Fin (k + 2) → Fin (n + 2)}
  (hs : ∀ q, 1 ≤ s q) (hN : ∑ q, s q = N)
  (hs2 : ∀ q, s q =
    if (BraidGroup.toPerm (BraidGroup.ofWord w)).SameCycle 0 q then 2 else 1)
  (hp : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x))
  (hx0 : x 0 = 0) (hx1 : x 1 = 1)

include hs2 hx0 in
/-- The braided strands of the doubled positions lie on the first circle. -/
theorem rightStrand_mem_closureGluing {q : Fin (n + 2)} (hq : s q = 2) :
    (rightStrand q, true) ∈ closureGluing (BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹ x 0 := by
  obtain ⟨e, he⟩ := (Equiv.Perm.sameCycle_inv.2 (sameCycle_of_eq_two hs2 hq)).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow, ← iterate_mod_minimalPeriod_eq] at he
  rw [closureGluing_eq, hx0, List.mem_flatMap]
  exact ⟨q, List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts
    ((BraidGroup.toPerm (BraidGroup.ofWord w))⁻¹.injective.mem_periodicPts _))), he⟩, by simp⟩

include hs2 hp hx0 hx1 in
/-- **The cable with a letter, closed.** -/
theorem glue_cableWordValue (hΦ : IsDrinfeldSeries Φ) (g : Fin (N - 1)) (hg : (g : ℕ) = 1)
    (b : Bool) {f : Fin (N + N) → Fin ((n + 2) + (n + 2))}
    (hf : ∀ a, cablePlaces N s a = some (f a))
    (hp' : IsGluing (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord
      (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N)))⁻¹ (cableStart hs hN x)))
    (P : Fin ((n + 2) + (n + 2)) → Fin 2 ↪ Fin (N + N))
    (hP : ∀ q, s q = 2 → P (rightStrand q) 0 = bothSides (lastPlace hs hN) (rightStrand q) ∧
      P (rightStrand q) 1 = bothSides (firstPlace hs hN) (rightStrand q))
    {c i : Fin ((n + 2) + (n + 2))}
    (hc : c = rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 0))
    (hi : i = rightStrand (BraidGroup.toPerm (BraidGroup.ofWord w) 1))
    (ι₃ : Fin 3 ↪ Fin (N + N))
    (hι₃ : ι₃ 0 = bothSides (firstPlace hs hN) i ∧ ι₃ 1 = bothSides (lastPlace hs hN) c ∧
      ι₃ 2 = bothSides (firstPlace hs hN) c)
    (L : List (Fin ((n + 2) + (n + 2)))) (hL : L.Nodup)
    (hmem : ∀ z, z ∈ L ↔ z ≠ c ∧ ∃ q, s q = 2 ∧ rightStrand q = z)
    {T : ChordSeries R ((n + 2) + (n + 2))}
    (hT : T * permuteStrands (rightPerm (BraidGroup.toPerm (BraidGroup.ofWord w)))
      (toChordSeries (combFactor Φ 1)) = 1)
    (Y : ChordSeries R (N + N)) (hY : ∀ z, Commute Y z) (d : ℕ) :
    FramedChordSpace.glue hp' (component R (N + N) d
        (braidValue (toChordSeries (onThreeStrands Φ))
          (toWord N (blockLetters w s) ++ [(g, b)] : BraidWord N) * Y)) =
      FramedChordSpace.glue hp' (component R (N + N) d
        (extendStrands (Equiv.swap (bothSides (firstPlace hs hN) i)
              (bothSides (lastPlace hs hN) c)).toEmbedding (pullStrands f T) *
          extendStrands ι₃ (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (capTurn Φ) *
            toChordSeries (blockCrossing {2} {0} {1} (if b then 1 else -1) Φ)) *
          pullStrands f (permuteStrands (rightPerm (BraidGroup.toPerm (BraidGroup.ofWord w)))
            (toChordSeries (combFactor Φ 1))) *
          (L.map fun q => extendStrands (P q) (capTurn Φ)).prod *
          pullStrands f (braidValue (toChordSeries (onThreeStrands Φ)) w) *
          (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod *
          extendStrands (P c) (cupTurn Φ) * Y)) := by
  set σ := BraidGroup.toPerm (BraidGroup.ofWord w) with hσ
  set W₀ : BraidWord N := toWord N (blockLetters w s) with hW₀
  set πc := BraidGroup.toPerm (BraidGroup.ofWord W₀) with hπc
  set sw := Equiv.swap (BraidGroup.left g) (BraidGroup.right g) with hsw
  set κ := bothSides (firstPlace hs hN)
  set μ := bothSides (lastPlace hs hN)
  have hfix : s ∘ σ = s := comp_toPerm_of_sameCycle hs2
  have hs12 : ∀ q, s q = 1 ∨ s q = 2 := fun q => by rw [hs2]; split_ifs <;> simp
  have hσs : ∀ q, s (σ q) = s q := congrFun hfix
  have h0 : s 0 = 2 := by simpa using size_iterate_zero hs2 0
  have h1 : s 1 = 1 := by simpa [hx1] using size_of_ne_zero hs2 hp hx0 (c := 1) one_ne_zero 0
  obtain ⟨hb0, hb1⟩ := blockStart_zero_one h0
  -- the cable carries first and last places to first and last places
  have hfirst : ∀ p, πc (firstPlace hs hN p) = firstPlace hs hN (σ p) := fun p =>
    ((Equiv.symm_apply_eq _).1 (symm_toPerm_cable_apply hN hfix (σ p) (i := 0)
      (by have := hs (σ p); omega) (y := firstPlace hs hN (σ p)) rfl
      (y' := firstPlace hs hN p) (by simp [firstPlace, σ]))).symm
  have hlast : ∀ p, πc (lastPlace hs hN p) = lastPlace hs hN (σ p) := fun p =>
    ((Equiv.symm_apply_eq _).1 (symm_toPerm_cable_apply hN hfix (σ p) (i := s (σ p) - 1)
      (by have := hs (σ p); omega) (y := lastPlace hs hN (σ p)) rfl
      (y' := lastPlace hs hN p) (by simp [lastPlace, σ, hσs]))).symm
  have hl : BraidGroup.left g = lastPlace hs hN 0 :=
    Fin.ext (by simp [lastPlace, BraidGroup.left, hb0, h0, hg])
  have hr : BraidGroup.right g = firstPlace hs hN 1 :=
    Fin.ext (by simp [firstPlace, BraidGroup.right, hb1, hg])
  have hκc : rightStrand (firstPlace hs hN (σ 0)) = κ c := by
    rw [hc]; exact (bothSides_rightStrand _ _).symm
  have hμc : rightStrand (lastPlace hs hN (σ 0)) = μ c := by
    rw [hc]; exact (bothSides_rightStrand _ _).symm
  have hκi : rightStrand (firstPlace hs hN (σ 1)) = κ i := by
    rw [hi]; exact (bothSides_rightStrand _ _).symm
  -- turns on the copies of the doubled strands
  have hturn : ∀ (u : ChordSeries R 2) p, s p = 2 →
      turnAt u N (blockStart s p) = extendStrands (P (rightStrand p)) u ∧
        permuteStrands (rightPerm πc) (turnAt u N (blockStart s p)) =
          extendStrands (P (rightStrand (σ p))) u := fun u p hp2 => by
    have h : blockStart s p + 1 < N := by
      have := blockStart_add_le_of_sum hN p
      omega
    have hf' : (⟨blockStart s p, by omega⟩ : Fin N) = firstPlace hs hN p := rfl
    have hl' : (⟨blockStart s p + 1, h⟩ : Fin N) = lastPlace hs hN p :=
      Fin.ext (by simp [lastPlace, hp2])
    rw [turnAt, dif_pos h]
    constructor
    · refine congrArg (fun ι => extendStrands ι u) (DFunLike.ext _ _ fun a => ?_)
      fin_cases a
      · exact (congrArg rightStrand hl').trans
          ((bothSides_rightStrand _ _).symm.trans (hP p hp2).1.symm)
      · exact (congrArg rightStrand hf').trans
          ((bothSides_rightStrand _ _).symm.trans (hP p hp2).2.symm)
    · refine extendStrands_extendStrands _ _ _ (fun a => ?_) u
      have h2 : s (σ p) = 2 := (hσs p).trans hp2
      fin_cases a
      · show rightPerm πc (rightStrand _) = _
        rw [hl', rightPerm_rightStrand, hlast]
        exact (bothSides_rightStrand _ _).symm.trans (hP _ h2).1.symm
      · show rightPerm πc (rightStrand _) = _
        rw [hf', rightPerm_rightStrand, hfirst]
        exact (bothSides_rightStrand _ _).symm.trans (hP _ h2).2.symm
  -- products over doubled strands do not depend on the order
  have hprod : ∀ (u : ChordSeries R 2) (τ : Fin (n + 2) → Fin (n + 2)) (K : List (Fin (n + 2)))
      (L' : List (Fin ((n + 2) + (n + 2)))), Injective τ → (∀ p, s (τ p) = s p) → K.Nodup →
      L'.Nodup → (∀ z, z ∈ L' ↔ ∃ p, (p ∈ K ∧ s p = 2) ∧ rightStrand (τ p) = z) →
      (K.map fun p => if s p = 2 then extendStrands (P (rightStrand (τ p))) u else 1).prod =
        (L'.map fun z => extendStrands (P z) u).prod := fun u τ K L' hτ hsτ hK hL' hiff => by
    have hfilter : ∀ K : List (Fin (n + 2)),
        (K.map fun p => if s p = 2 then extendStrands (P (rightStrand (τ p))) u else 1).prod =
          (((K.filter fun p => decide (s p = 2)).map fun p => rightStrand (τ p)).map
            fun z => extendStrands (P z) u).prod := fun K => by
      induction K with
      | nil => rfl
      | cons p K ih => by_cases h : s p = 2 <;> simp [h, ih]
    have hnd : ((K.filter fun p => decide (s p = 2)).map fun p => rightStrand (τ p)).Nodup :=
      (hK.filter _).map fun p q h => hτ (rightStrand_inj.1 h)
    have hperm : ((K.filter fun p => decide (s p = 2)).map fun p => rightStrand (τ p)).Perm L' :=
      (List.perm_ext_iff_of_nodup hnd hL').2 fun z => by simp [hiff]
    rw [hfilter]
    refine (hperm.map _).prod_eq' (List.pairwise_map.2 (hnd.imp_of_mem fun {z z'} hz hz' hne => ?_))
    obtain ⟨p, ⟨-, hp2⟩, rfl⟩ := (hiff z).1 (hperm.mem_iff.1 hz)
    obtain ⟨p', ⟨-, hp2'⟩, rfl⟩ := (hiff z').1 (hperm.mem_iff.1 hz')
    have hPq := fun p (h : s p = 2) => hP (τ p) ((hsτ p).trans h)
    refine commute_extendStrands_of_disjoint _ _ (fun a a' h => hne ?_) u u
    fin_cases a <;> fin_cases a' <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, (hPq p hp2).1, (hPq p hp2).2,
        (hPq p' hp2').1, (hPq p' hp2').2, κ, μ, bothSides_rightStrand, rightStrand_inj] at h <;>
      first
        | rw [firstPlace_injective hs hN h]
        | rw [lastPlace_injective hs hN h]
        | rw [(eq_of_firstPlace_eq_lastPlace hs hN h).1]
        | rw [(eq_of_firstPlace_eq_lastPlace hs hN h.symm).1]
  have hmap : ∀ q ∈ (List.finRange n).map (fun p : Fin n => p.succ.succ),
      q ≠ (0 : Fin (n + 2)) := fun q hq => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    exact Fin.succ_ne_zero _
  have htop : permuteStrands (rightPerm πc) (doubledTurns (capTurn Φ) N s
      ((List.finRange n).map fun p => p.succ.succ)) =
      (L.map fun q => extendStrands (P q) (capTurn Φ)).prod := by
    rw [doubledTurns, map_list_prod, List.map_map]
    refine Eq.trans (congrArg List.prod (List.map_congr_left fun p _ => ?_))
      (hprod (capTurn Φ) σ _ L σ.injective hσs ((List.nodup_finRange n).map
        ((Fin.succ_injective _).comp (Fin.succ_injective _))) hL fun z => ?_)
    · by_cases h : s p = 2
      · simp only [comp_apply, if_pos h, (hturn _ p h).2]
      · simp only [comp_apply, if_neg h, map_one]
    rw [hmem, hc]
    constructor
    · rintro ⟨hne, q, hq, rfl⟩
      obtain ⟨p, rfl⟩ := σ.surjective q
      rw [hσs] at hq
      refine ⟨p, ⟨?_, hq⟩, rfl⟩
      induction p using Fin.cases with
      | zero => exact absurd rfl hne
      | succ p =>
        induction p using Fin.cases with
        | zero => exact absurd (h1.symm.trans hq) (by omega)
        | succ p => exact List.mem_map.2 ⟨p, List.mem_finRange p, rfl⟩
    · rintro ⟨p, ⟨hpK, hp2⟩, rfl⟩
      exact ⟨fun h => hmap p hpK (σ.injective (rightStrand_inj.1 h)), σ p,
        (hσs p).trans hp2, rfl⟩
  have hbot : doubledTurns (cupTurn Φ) N s (List.finRange (n + 2)).reverse =
      (L.map fun q => extendStrands (P q) (cupTurn Φ)).prod *
        extendStrands (P c) (cupTurn Φ) := by
    rw [doubledTurns, ← List.prod_concat, List.concat_eq_append,
      show L.map (fun q => extendStrands (P q) (cupTurn Φ)) ++ [extendStrands (P c) (cupTurn Φ)] =
        (L ++ [c]).map (fun q => extendStrands (P q) (cupTurn Φ)) by simp]
    refine Eq.trans (congrArg List.prod (List.map_congr_left fun p _ => ?_))
      (hprod (cupTurn Φ) id _ (L ++ [c]) injective_id (fun _ => rfl)
        (List.nodup_reverse.2 (List.nodup_finRange _)) ?_ fun z => ?_)
    · by_cases h : s p = 2
      · simp only [id, if_pos h, (hturn _ p h).1]
      · simp only [if_neg h]
    · exact List.nodup_append.2 ⟨hL, List.nodup_singleton _, fun a ha b hb =>
        List.mem_singleton.1 hb ▸ ((hmem a).1 ha).1⟩
    rw [List.mem_append, List.mem_singleton, hmem]
    constructor
    · rintro (⟨-, q, hq, rfl⟩ | rfl)
      · exact ⟨q, ⟨by simp, hq⟩, rfl⟩
      · exact ⟨σ 0, ⟨by simp, (hσs 0).trans h0⟩, hc.symm⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      by_cases h : rightStrand q = c
      · exact .inr h
      · exact .inl ⟨h, q, hq, rfl⟩
  -- the word on the regroupings of the cups
  obtain ⟨hIE, hEI⟩ := cupRegroupInv_mul_cupRegroup (N := N) hΦ hs
  set E := toChordSeries (cupRegroup Φ N s)
  have hcable : braidValue (toChordSeries (onThreeStrands Φ)) W₀ =
      permuteStrands (rightPerm πc) (toChordSeries (cupRegroupInv Φ N s)) *
        (pullStrands f (braidValue (toChordSeries (onThreeStrands Φ)) w) * E) := by
    rw [← permuteStrands_cupRegroup_mul_braidValue hΦ hs12 hN hfix hf, ← mul_assoc, ← map_mul,
      ← map_mul toChordSeries, hIE, map_one, map_one, one_mul]
  rw [braidValue_append_singleton, hcable, ← mul_assoc (permuteStrands _ _), ← map_mul,
    mul_assoc, mul_assoc (pullStrands f _)]
  -- the caps and cups of the closure
  have hperm : BraidGroup.toPerm (BraidGroup.ofWord (W₀ ++ [(g, b)] : BraidWord N)) = πc * sw := by
    rw [BraidGroup.ofWord_append, map_mul, BraidGroup.toPerm_ofWord_cons, BraidGroup.ofWord_nil,
      map_one, mul_one]
  have hrot := exists_closureGluing_rotations hp'
  have hcap : ∀ a, IsCap (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord
      (W₀ ++ [(g, b)] : BraidWord N)))⁻¹ (cableStart hs hN x))
      (rightStrand (πc (sw a))) (leftStrand a) := fun a => by
    obtain ⟨d, ⟨Q, hQ⟩, -⟩ := hrot a
    refine ⟨d, Q, ?_⟩
    rwa [show rightStrand (πc (sw a)) = rightStrand ((BraidGroup.toPerm (BraidGroup.ofWord
      (W₀ ++ [(g, b)] : BraidWord N)))⁻¹⁻¹ a) by rw [inv_inv, hperm]; rfl]
  have hcup : ∀ a, IsCup (closureGluing (BraidGroup.toPerm (BraidGroup.ofWord
      (W₀ ++ [(g, b)] : BraidWord N)))⁻¹ (cableStart hs hN x))
      (leftStrand a) (rightStrand a) := fun a =>
    have ⟨d, _, hQ⟩ := hrot a
    ⟨d, hQ⟩
  obtain ⟨u, hu⟩ := isUnit_combFactor hΦ (1 : Fin (n + 2))
  rw [glue_letter_cupRegroupInv hΦ hs12 hN h0 h1 g hg hp' hcap
      (T := ↑u⁻¹) (by rw [← hu, Units.inv_mul]) b,
    ← (hY E).eq, ← mul_assoc, ← mul_assoc, glue_cupRegroup hΦ hs12 hN hp' hcup, hbot]
  -- the renamed series
  have hpull : ∀ z : gradedCompletion (degree R ((n + 2) + (n + 2))), permuteStrands (rightPerm πc)
      (toChordSeries (strandMapSeries (cablePlaces N s) z)) =
      pullStrands f (permuteStrands (rightPerm σ) (toChordSeries z)) := fun z => by
    rw [permuteStrands_toChordSeries, permuteStrands_toChordSeries,
      pullStrands_toChordSeries f _ hf]
    exact congrArg toChordSeries (relabel_strandMapSeries_of_map (cablePlaces_rightPerm (s' := s)
      (fun y => by rw [hπc, hW₀, blockPlace_toPerm_blockLetters w s hs12 hN y, hfix])
      fun _ => rfl) z)
  have hT' : permuteStrands (rightPerm σ) (toChordSeries ↑u⁻¹) = T := by
    refine ((((isUnit_combFactor hΦ (1 : Fin (n + 2))).map toChordSeries).map
      (permuteStrands (rightPerm σ))).mul_right_cancel ?_).symm
    rw [hT, ← map_mul, ← map_mul, ← hu, Units.inv_mul, map_one, map_one]
  have hswap : ∀ z : ChordSeries R (N + N),
      permuteStrands (rightPerm πc) (permuteStrands (rightPerm sw) z) =
        permuteStrands (Equiv.swap (κ i) (μ c)) (permuteStrands (rightPerm πc) z) := fun z => by
    have h : rightPerm πc * rightPerm sw = Equiv.swap (κ i) (μ c) * rightPerm πc := by
      rw [hsw, rightPerm_swap, Equiv.mul_swap_eq_swap_mul, rightPerm_rightStrand,
        rightPerm_rightStrand, hl, hr, hfirst, hlast, hκi, hμc, Equiv.swap_comm]
    rw [permuteStrands, permuteStrands, permuteStrands, extendStrands_extendStrands _ _
      (rightPerm πc * rightPerm sw).toEmbedding (fun _ => rfl), extendStrands_extendStrands _ _
      (rightPerm πc * rightPerm sw).toEmbedding (fun a => (Equiv.congr_fun h a).symm)]
  have hband : permuteStrands (rightPerm πc)
      (permuteStrands (rightPerm sw) (turnAt (capTurn Φ) N 0)) =
      extendStrands ι₃
        (extendStrands (⟨![0, 2], by decide⟩ : Fin 2 ↪ Fin 3) (capTurn Φ)) := by
    have h : 0 + 1 < N := by have := g.isLt; omega
    rw [turnAt, dif_pos h, permuteStrands, permuteStrands, extendStrands_extendStrands _ _
      ((rightPair h).trans (rightPerm sw).toEmbedding) (fun _ => rfl),
      extendStrands_extendStrands _ _ (((rightPair h).trans (rightPerm sw).toEmbedding).trans
        (rightPerm πc).toEmbedding) (fun _ => rfl)]
    refine (extendStrands_extendStrands _ _ _ (fun a => ?_) _).symm
    have e1 : (⟨0 + 1, h⟩ : Fin N) = BraidGroup.left g :=
      Fin.ext (by simp [BraidGroup.left, hg])
    have e0 : (⟨0, by omega⟩ : Fin N) = firstPlace hs hN 0 := Fin.ext (by simp [firstPlace, hb0])
    fin_cases a
    · show ι₃ 0 = rightPerm πc (rightPerm sw (rightStrand ⟨0 + 1, h⟩))
      rw [e1, rightPerm_rightStrand, rightPerm_rightStrand, hsw, Equiv.swap_apply_left, hr, hfirst,
        hκi]
      exact hι₃.1
    · show ι₃ 2 = rightPerm πc (rightPerm sw (rightStrand ⟨0, _⟩))
      rw [e0, rightPerm_rightStrand, rightPerm_rightStrand, hsw,
        Equiv.swap_apply_of_ne_of_ne, hfirst, hκc]
      · exact hι₃.2.2
      all_goals simp [Fin.ext_iff, firstPlace, hb0, BraidGroup.left, BraidGroup.right, hg]
  have hcross : permuteStrands (rightPerm πc) (toChordSeries (blockCrossing (rightBetween N 0 1)
      {rightStrand (BraidGroup.right g)} {rightStrand (BraidGroup.left g)}
      (if b then 1 else -1) Φ)) =
      extendStrands ι₃ (toChordSeries (blockCrossing {2} {0} {1} (if b then 1 else -1) Φ)) := by
    have h : 0 < N := by have := g.isLt; omega
    rw [extendStrands_blockCrossing ι₃ (by simp), permuteStrands_toChordSeries,
      StrandBlocks.relabel_blockCrossing, rightBetween_singleton h,
      show (⟨0, h⟩ : Fin N) = firstPlace hs hN 0 from Fin.ext (by simp [firstPlace, hb0])]
    simp only [Finset.map_singleton, Equiv.coe_toEmbedding, rightPerm_rightStrand, hl, hr, hfirst,
      hlast, hκi, hκc, hμc, hι₃.1, hι₃.2.1, hι₃.2.2]
  simp only [map_mul, ← hsw, hband]
  simp only [hswap, hcross, hpull, htop, hT', mul_assoc]
  rw [(hY (_ * _)).eq, mul_assoc]
  rfl

end Canon.FiniteType.CupTree

end
