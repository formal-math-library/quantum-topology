import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalDiagrams
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsMatchings
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalModel
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPaths
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.TwistedPetals

/-!
# Rows of petals without a handle at `A = -1`

In a petal model without a handle an arc joining two points of one bundle slides over the hole, so
the vectors of combinations of matchings on rows with bounded colours are spanned by those of
matchings without returns, and these are no more than the paths of colours along the bundles.

## Main results

* `Canon.finrank_diagramRows_le`
-/

noncomputable section

namespace Canon

open Finset Polynomial Sum
open Canon.TL (colourPaths multiplicity truncatedCG IsNoReturn NoReturnMatching)

variable {g : ℕ}

/-- The colours of the bundles of a row. -/
def bundleColours (b : Fin g → ℕ) (t : Fin (2 * g)) : ℕ := b ⟨(t : ℕ) / 2, by omega⟩

/-- The first bundles of a row end at a petal or half way through one. -/
theorem sum_bundleColours_castLE (b : Fin g → ℕ) : ∀ (n : ℕ) (hn : n ≤ 2 * g),
    ∑ t : Fin n, bundleColours b (Fin.castLE hn t) = StrandShift.rowOffset b (n / 2) +
      if h : n % 2 = 1 then b ⟨n / 2, by omega⟩ else 0
  | 0, _ => by simp
  | n + 1, hn => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castLE_castSucc]
    rw [sum_bundleColours_castLE b n (by omega), bundleColours]
    simp only [Fin.val_castLE, Fin.val_last]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [dif_neg (by omega), dif_pos (by omega)]
      simp only [show (n + 1) / 2 = n / 2 by omega, add_zero]
    · rw [dif_pos h, dif_neg (by omega), show (n + 1) / 2 = n / 2 + 1 by omega,
        StrandShift.rowOffset_succ b (show n / 2 < g by omega)]
      ring

theorem sum_bundleColours (b : Fin g → ℕ) :
    ∑ t, bundleColours b t = StrandShift.rowOffset b g := by
  simpa [show 2 * g / 2 = g by omega, show 2 * g % 2 = 0 by omega] using
    sum_bundleColours_castLE b (2 * g) le_rfl

/-- A matching with a return has one between neighbouring points of a block. -/
theorem exists_adjacent_of_not_isNoReturn {d : ℕ} (a : Fin d → ℕ)
    (D : PlanarMatching 0 (∑ i, a i)) (h : ¬IsNoReturn a D) :
    ∃ (t : Fin d) (k : ℕ) (_ : k + 1 < a t) (x y : Fin (∑ i, a i)),
      (x : ℕ) = ∑ i : Fin (t : ℕ), a (Fin.castLE t.2.le i) + k ∧ (y : ℕ) = x + 1 ∧
        D.partner (inr x) = inr y := by
  have hp : ∀ z : Σ i, Fin (a i), (finSigmaFinEquiv z : ℕ) =
      ∑ i : Fin (z.1 : ℕ), a (Fin.castLE z.1.2.le i) + z.2 := finSigmaFinEquiv_apply
  suffices H : ∀ (l : ℕ) (t : Fin d) (u v : Fin (a t)), (v : ℕ) = u + l →
      D.partner (inr (finSigmaFinEquiv ⟨t, u⟩)) = inr (finSigmaFinEquiv ⟨t, v⟩) →
      ∃ (t : Fin d) (k : ℕ) (_ : k + 1 < a t) (x y : Fin (∑ i, a i)),
        (x : ℕ) = ∑ i : Fin (t : ℕ), a (Fin.castLE t.2.le i) + k ∧ (y : ℕ) = x + 1 ∧
          D.partner (inr x) = inr y by
    simp only [IsNoReturn, ne_eq, not_forall, not_not] at h
    obtain ⟨x, y, hxy, hb⟩ := h
    obtain ⟨⟨t, u⟩, rfl⟩ := finSigmaFinEquiv.surjective x
    obtain ⟨⟨t', v⟩, rfl⟩ := finSigmaFinEquiv.surjective y
    simp only [Equiv.symm_apply_apply] at hb
    subst hb
    rcases le_total (u : ℕ) v with e | e
    · exact H (v - u) t u v (by omega) hxy
    · exact H (u - v) t v u (by omega) (by rw [← hxy, D.partner_partner])
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro t u v hl hD
    have hne : u ≠ v := fun e => D.partner_ne _ (hD.trans (by rw [e]))
    have hl0 : 1 ≤ l := by
      rcases Nat.eq_zero_or_pos l with rfl | h'
      · exact absurd (Fin.ext (by omega)) hne
      · exact h'
    have hu := hp ⟨t, u⟩
    have hv := hp ⟨t, v⟩
    dsimp only at hu hv
    rcases eq_or_lt_of_le hl0 with hl1 | hl1
    · exact ⟨t, u, by omega, _, _, hu, by omega, hD⟩
    set w : Fin (a t) := ⟨u + 1, by omega⟩ with hwdef
    have hw := hp ⟨t, w⟩
    have hwu : (w : ℕ) = u + 1 := rfl
    dsimp only at hw
    have hvlt := (finSigmaFinEquiv (n := a) ⟨t, v⟩).isLt
    have hDv : D.partner (inr (finSigmaFinEquiv ⟨t, v⟩)) = inr (finSigmaFinEquiv ⟨t, u⟩) := by
      rw [← hD, D.partner_partner]
    have hmem := D.boundaryPosition_partner_mem (x := inr (finSigmaFinEquiv ⟨t, v⟩))
      (y := inr (finSigmaFinEquiv ⟨t, w⟩))
      (by simp only [PlanarMatching.boundaryPosition_inr]; omega)
      (by rw [hDv]; simp only [PlanarMatching.boundaryPosition_inr]; omega)
    rcases hz : D.partner (inr (finSigmaFinEquiv ⟨t, w⟩)) with e | z
    · exact e.elim0
    rw [hz, hDv] at hmem
    simp only [PlanarMatching.boundaryPosition_inr] at hmem
    have hz' : z = finSigmaFinEquiv ⟨t, ⟨(z : ℕ) -
        ∑ i : Fin (t : ℕ), a (Fin.castLE t.2.le i), by omega⟩⟩ := by
      refine Fin.ext ?_
      rw [hp]
      simp only
      omega
    have hzw : (z : ℕ) ≠ finSigmaFinEquiv (n := a) ⟨t, w⟩ := fun e =>
      D.partner_ne _ (hz.trans (congrArg inr (Fin.ext e)))
    rw [hz'] at hz
    rcases le_total (finSigmaFinEquiv (n := a) ⟨t, w⟩ : ℕ) z with e | e
    · exact ih ((z : ℕ) - finSigmaFinEquiv (n := a) ⟨t, w⟩) (by omega) t w _
        (by dsimp only; omega) hz
    · exact ih ((finSigmaFinEquiv (n := a) ⟨t, w⟩ : ℕ) - z) (by omega) t _ w
        (by omega) (by rw [← hz, D.partner_partner])

/-- The trivial multiplicity of blocks is at most the number of paths along them. -/
theorem multiplicity_le_card_colourPaths {k : ℕ} : ∀ {N : ℕ} (b : Fin N → ℕ) (c : ℕ),
    ∑ t, b t + c ≤ k → multiplicity c (∏ t, Chebyshev.S ℤ (b t : ℤ)) ≤ (colourPaths k b c).card
  | 0, b, c, _ => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, TL.card_colourPaths_zero,
      show (1 : ℤ[X]) = Chebyshev.S ℤ ((0 : ℕ) : ℤ) by simp, TL.multiplicity_chebyshevS]
    split_ifs <;> omega
  | N + 1, b, c, h => by
    rw [Fin.sum_univ_castSucc] at h
    rw [Fin.prod_univ_castSucc, ← TL.multiplicity_zero_mul_chebyshevS _ c, mul_assoc,
      TL.chebyshevS_mul_nat, mul_sum, map_sum, TL.card_colourPaths_succ b (by omega),
      Nat.cast_sum]
    set F : Fin (k + 1) → ℤ := fun e =>
      ((colourPaths k (fun t : Fin N => b t.castSucc) e).card *
        truncatedCG k e (b (Fin.last N)) c : ℕ)
    set J := Finset.range (min (b (Fin.last N)) c + 1)
    calc _ ≤ ∑ j ∈ J, if h' : b (Fin.last N) - c + (c - b (Fin.last N)) + 2 * j ≤ k
            then F ⟨b (Fin.last N) - c + (c - b (Fin.last N)) + 2 * j, by omega⟩ else 0 := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          rw [TL.multiplicity_zero_mul_chebyshevS, dif_pos (by omega)]
          refine (multiplicity_le_card_colourPaths (k := k) _ _ (by omega)).trans (le_of_eq ?_)
          simp only [F, truncatedCG]
          rw [if_pos (by omega), mul_one]
      _ ≤ _ := by
          rw [sum_range]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ
            (univ.image fun j : Fin (min (b (Fin.last N)) c + 1) =>
              (⟨b (Fin.last N) - c + (c - b (Fin.last N)) + 2 * j, by omega⟩ : Fin (k + 1))))
            fun e _ _ => Int.natCast_nonneg _).trans' (le_of_eq ?_)
          rw [sum_image fun i _ j _ e => Fin.ext (by
            have := Fin.val_eq_of_eq e
            simp only at this
            have := i.isLt
            have := j.isLt
            omega)]
          exact sum_congr rfl fun j _ => dif_pos (by omega)

variable {K : Type*} [CommRing K] [Algebra ℂ K] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (P : (classicalStrands K).PetalModel 0 g V)

/-- The vectors of combinations of matchings on rows of colours at most `B`. -/
def diagramRows (B : ℕ) : Submodule ℂ V :=
  ⨆ (b : Fin g → ℕ) (_ : ∀ i, b i ≤ B),
    (diagramSpan K 0 (StrandShift.rowOffset b g)).map (P.v b)

theorem mem_diagramRows {B : ℕ} {b : Fin g → ℕ} (hb : ∀ i, b i ≤ B) {x : StrandOperator K}
    (hx : x ∈ diagramSpan K 0 (StrandShift.rowOffset b g)) : P.v b x ∈ diagramRows P B :=
  Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ⟨x, hx, rfl⟩)

/-- A matching with a return gives the vector of a row with fewer strands. -/
theorem exists_slide_diagramOperator (b : Fin g → ℕ)
    (D : PlanarMatching 0 (∑ t, bundleColours b t)) (h : ¬IsNoReturn (bundleColours b) D) :
    ∃ (i : Fin g) (x : StrandOperator K), 2 ≤ b i ∧
      x ∈ diagramSpan K 0 (StrandShift.rowOffset (Function.update b i (b i - 2)) g) ∧
      P.v b (diagramOperator D) = P.v (Function.update b i (b i - 2)) x := by
  obtain ⟨t, k, hk, x, y, hx, hy, hD⟩ := exists_adjacent_of_not_isNoReturn _ D h
  set i : Fin g := ⟨(t : ℕ) / 2, by omega⟩
  have hti : bundleColours b t = b i := rfl
  obtain ⟨c, hc⟩ : ∃ c, b i = c + 2 := ⟨b i - 2, by omega⟩
  have hsum := sum_bundleColours b
  have hlt := y.isLt
  obtain ⟨n, hn⟩ : ∃ n, ∑ t, bundleColours b t = n + 2 :=
    ⟨∑ t, bundleColours b t - 2, by omega⟩
  have key : ∀ {m : ℕ} (_ : m = n + 2) (D : PlanarMatching 0 m) (x y : Fin m),
      (y : ℕ) = x + 1 → D.partner (inr x) = inr y → ∃ D' : PlanarMatching 0 n,
        diagramOperator (K := K) D =
          (classicalStrands K).sh x (classicalStrands K).cup * diagramOperator D' := by
    rintro m rfl D x y hy hD
    exact exists_diagramOperator_eq_sh_cup_mul D ⟨x, by omega⟩ (by
      rw [show (⟨x, _⟩ : Fin (n + 1)).castSucc = x from Fin.ext rfl,
        show (⟨x, _⟩ : Fin (n + 1)).succ = y from Fin.ext hy.symm, hD])
  obtain ⟨D', hD'⟩ := key hn D x y hy hD
  have hhom : (classicalStrands K).IsHom 0 (0 + StrandShift.rowOffset b g - 2)
      (diagramOperator D' : StrandOperator K) := by
    rw [show 0 + StrandShift.rowOffset b g - 2 = n by omega]
    exact isHom_leadingOperator _
  have hup : StrandShift.rowOffset (Function.update b i c) g + 4 =
      StrandShift.rowOffset b g := by
    have := StrandShift.rowOffset_update_of_lt b i c i.isLt
    omega
  have hle : StrandShift.rowOffset b i + 2 * b i ≤ StrandShift.rowOffset b g := by
    rw [← StrandShift.rowOffset_succ b i.isLt]
    exact sum_le_sum_of_subset fun m hm => by simp at hm ⊢
  have hmem : ∀ p, p + 2 ≤ n → (classicalStrands K).sh p (classicalStrands K).cap *
      diagramOperator D' ∈ diagramSpan K 0 (StrandShift.rowOffset (Function.update b i c) g) := by
    intro p hp
    refine mul_mem_diagramSpan ?_ (diagramOperator_mem D')
    have := stable_mem_diagramSpan (sh_mem_diagramSpan (cap_mem_diagramSpan (K := K)) p) (n - p - 2)
    rwa [show p + 2 + (n - p - 2) = n by omega,
      show p + 0 + (n - p - 2) = StrandShift.rowOffset (Function.update b i c) g by omega] at this
  have hpre := sum_bundleColours_castLE b t t.2.le
  refine ⟨i, ?_⟩
  rw [show b i - 2 = c by omega, hD']
  rcases Nat.mod_two_eq_zero_or_one (t : ℕ) with ht | ht
  · rw [dif_neg (by omega), add_zero] at hpre
    refine ⟨_, by omega, hmem (0 + StrandShift.rowOffset b i + c + (c - k)) (by omega), ?_⟩
    rw [show (x : ℕ) = 0 + StrandShift.rowOffset b i + k by simp [hx, hpre, i]]
    exact P.slideLeft b i c k _ hc (by omega) hhom
  · rw [dif_pos ht] at hpre
    refine ⟨_, by omega, hmem (0 + StrandShift.rowOffset b i + (c - k)) (by omega), ?_⟩
    rw [show (x : ℕ) = 0 + StrandShift.rowOffset b i + (c + 2) + k by simp [hx, hpre, i, ← hc]]
    exact P.slideRight b i c k _ hc (by omega) hhom

/-- The vectors of rows of bounded colours are spanned by no more vectors than there are paths of
colours along the bundles. -/
theorem finrank_diagramRows_le (B k : ℕ) (hk : 2 * g * B ≤ k) :
    FiniteDimensional ℂ (diagramRows P B) ∧ Module.finrank ℂ (diagramRows P B) ≤
      ∑ b : Fin g → Fin (B + 1), (colourPaths k (bundleColours fun i => (b i : ℕ)) 0).card := by
  classical
  let f : (Σ b : Fin g → Fin (B + 1), NoReturnMatching (bundleColours fun i => (b i : ℕ))) → V :=
    fun z => P.v (fun i => (z.1 i : ℕ)) (diagramOperator z.2.1)
  have hle : diagramRows P B ≤ Submodule.span ℂ (Set.range f) := by
    refine iSup₂_le fun b hb => ?_
    induction hN : ∑ i, b i using Nat.strong_induction_on generalizing b with
    | _ N ih =>
      rw [← sum_bundleColours, diagramSpan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨D, rfl⟩, rfl⟩
      by_cases hD : IsNoReturn (bundleColours b) D
      · exact Submodule.subset_span ⟨⟨fun i => ⟨b i, Nat.lt_succ_of_le (hb i)⟩, D, hD⟩, rfl⟩
      · obtain ⟨i, x, hi, hx, e⟩ := exists_slide_diagramOperator P b D hD
        have hlt : ∑ m, Function.update b i (b i - 2) m < N := by
          rw [← hN]
          refine sum_lt_sum (fun m _ => ?_) ⟨i, mem_univ _, by simp; omega⟩
          rcases eq_or_ne m i with rfl | hm <;> simp [*]
        rw [SetLike.mem_coe, e]
        refine ih _ hlt _ (fun m => ?_) rfl ⟨x, hx, rfl⟩
        rcases eq_or_ne m i with rfl | hm
        · simp only [Function.update_self]
          exact (Nat.sub_le _ _).trans (hb m)
        · rw [Function.update_of_ne hm]
          exact hb m
  have hfin : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card f).trans ?_)⟩
  rw [Fintype.card_sigma]
  refine sum_le_sum fun b _ => ?_
  have h := (TL.card_noReturnMatching (bundleColours fun i => (b i : ℕ))).trans_le
    (multiplicity_le_card_colourPaths (k := k) _ 0 (by
      rw [add_zero]
      refine le_trans ?_ hk
      calc _ ≤ ∑ _t : Fin (2 * g), B := sum_le_sum fun t _ => Nat.le_of_lt_succ (Fin.isLt _)
        _ = 2 * g * B := by simp))
  exact_mod_cast h

end Canon

end
