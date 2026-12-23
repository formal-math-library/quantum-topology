import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LetterFamily
import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Diagonal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Colourings

/-!
# Banded families of words in the letters

A letter is carrying the handle round a hole on the upper sheet, conjugated by powers of the twists
of petals. Each letter has one banded family, which tends at `A = -1` to the matrix of the upper
letter, and a word acts as the product of its families on the points well inside the colours.

## Main results

* `Canon.StrandShift.exists_wordFamily`
-/

noncomputable section

namespace Canon.StrandShift

open MvPolynomial BandedFamily

variable {g j : ℕ}

/-- A point near a point well inside is well inside. -/
theorem IsInterior.near {r w M : ℕ} {σ τ : CombIndex g → ℤ} (h : IsInterior j r (w + 7 * M) σ)
    (hτ : ∀ u, |τ u - σ u| ≤ (M : ℤ)) : IsInterior j r w τ := by
  refine ⟨fun i => ?_, fun t l ht htg => ?_⟩
  · have := abs_le.1 (hτ (.inl i))
    have := h.1 i
    omega
  · have := h.2 t l ht htg
    have := abs_le.1 (hτ (.inl ⟨t / 2, by omega⟩))
    have := abs_le.1 (abs_pathColour_sub hτ l t)
    have := abs_le.1 (abs_pathColour_sub hτ l (t + 1))
    dsimp only at *
    omega

/-- The vectors of the combs in a petal model. -/
def combVector {δ : ℂ} {R : Type} [Ring R] [Algebra ℂ R] {S : StrandShift δ R} {V : Type}
    [AddCommGroup V] [Module ℂ V] (P : S.PetalModel j g V) (A : ℂˣ) (σ : CombIndex g → ℤ)
    (l : Fin (j + 1)) : V :=
  P.v (petalColours σ) (S.comb (A ^ 2) j σ l (2 * g))

/-- A letter as an operator, conjugated by powers of the twists. -/
def letterOperator {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : Fin g → Bool → Module.End ℂ V) (D : Fin g → (Module.End ℂ V)ˣ)
    (p : (Fin g × Bool) × List (Fin g × ℤ)) : Module.End ℂ V :=
  p.2.foldr (fun kn f => ↑(D kn.1 ^ kn.2) * f * ↑(D kn.1 ^ (-kn.2))) (U p.1.1 p.1.2)

/-- A letter as a banded family, conjugated by powers of the twists. -/
def conjugatedLetter (T : Fin g → Bool → BandedFamily (CombIndex g) (Fin (j + 1)))
    (p : (Fin g × Bool) × List (Fin g × ℤ)) : BandedFamily (CombIndex g) (Fin (j + 1)) :=
  p.2.foldr (fun kn T' => T'.twistConj (Sum.inl kn.1) kn.2) (T p.1.1 p.1.2)

/-- A word in letters has banded families that tend at `A = -1` to the matrices of the upper
letters and act as the word on the combs well inside the colours. -/
theorem exists_wordFamily (hj : Even j) (hg : 2 ≤ g) (e : Fin g → Bool → ℤ)
    (he : ∀ i pos, Even (e i pos)) :
    ∃ (T : Fin g → Bool → BandedFamily (CombIndex g) (Fin (j + 1))) (w₀ : ℕ),
      (∀ (p : (Fin g × Bool) × List (Fin g × ℤ)) (K : Type) [CommRing K] [Algebra ℂ K]
        (ρ : Fin g → Matrix.SpecialLinearGroup (Fin 2) K) (r : ℕ) (σ : CombIndex g → ℤ),
        IsInterior j r w₀ σ → (conjugatedLetter T p).ActsInLimit (-1) (classicalCombVector ρ j)
          (letterAction ρ j (.upper p.1.1 p.1.2)) σ) ∧
      (∀ (ps : List ((Fin g × Bool) × List (Fin g × ℤ))) (K : Type) [Field K] [Algebra ℂ K]
        (A : Kˣ) (r : ℕ), (A : K) ^ 4 ≠ 1 → (∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0) →
        ∀ σ, IsInterior j r (w₀ + 7 * wordRadius (ps.map (conjugatedLetter T))) σ →
          aeval (point (A : K) σ) (wordFamily (ps.map (conjugatedLetter T))).den ≠ 0) ∧
      ∀ (A : ℂˣ) (δ : ℂ) (R : Type) [Ring R] [Algebra ℂ R] (S : StrandShift δ R) (r : ℕ),
        δ = -qInt (A ^ 2) 2 → (A : ℂ) ^ 4 ≠ 1 →
        (∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0) →
        ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (P : S.PetalModel j g V),
        (∀ a x, P.v a (S.projection (A ^ 2) j * x) = P.v a x) →
        ∀ (U : Fin g → Bool → Module.End ℂ V) (D : Fin g → (Module.End ℂ V)ˣ),
        (∀ i pos σ, IsInterior j r w₀ σ → ∀ l, U i pos (combVector P A σ l) =
          ((A ^ e i pos : ℂˣ) : ℂ) • P.v ((HandleLetter.upper i pos).colours j (petalColours σ))
            (S.letterMove A j (petalColours σ) (.upper i pos) *
              S.comb (A ^ 2) j σ l (2 * g))) →
        (∀ k σ, IsInterior j r 0 σ → ∀ l, (D k : Module.End ℂ V) (combVector P A σ l) =
          ((-1 : ℂ) ^ σ (.inl k) * (A : ℂ) ^ (σ (.inl k) ^ 2 + 2 * σ (.inl k))) •
            combVector P A σ l) →
        ∀ (ps : List ((Fin g × Bool) × List (Fin g × ℤ))) (σ : CombIndex g → ℤ),
          IsInterior j r (w₀ + 7 * wordRadius (ps.map (conjugatedLetter T))) σ →
          (wordFamily (ps.map (conjugatedLetter T))).ActsAt (combVector P A)
            (ps.map (letterOperator U D)).prod A σ := by
  classical
  choose T c w hden hrec hlim using fun i pos => exists_letterFamily hj hg i pos (e i pos)
  set R₀ := Finset.univ.sup fun x : Fin g × Bool => (T x.1 x.2).radius with hR₀
  set w₀ := Finset.univ.sup (fun x : Fin g × Bool => w x.1 x.2) + 7 * R₀ with hw₀
  have hw : ∀ {r : ℕ} {σ : CombIndex g → ℤ}, IsInterior j r w₀ σ → ∀ i pos,
      IsInterior j r (w i pos) σ := fun h i pos => by
    have := Finset.le_sup (f := fun x : Fin g × Bool => w x.1 x.2) (Finset.mem_univ (i, pos))
    dsimp only at this
    refine ⟨fun m => ?_, fun t l ht htg => ?_⟩
    · have := h.1 m; omega
    · have := h.2 t l ht htg; dsimp only at *; omega
  have radius_eq : ∀ p : (Fin g × Bool) × List (Fin g × ℤ),
      (conjugatedLetter T p).radius = (T p.1.1 p.1.2).radius := fun p => by
    obtain ⟨x, tw⟩ := p
    induction tw with
    | nil => rfl
    | cons kn tw ih => simpa [conjugatedLetter, radius_twistConj] using ih
  refine ⟨T, w₀, fun p K _ _ ρ r σ hσ => ?_, fun ps K _ _ A r hA hq σ hσ => ?_,
    fun A δ R _ _ S r hδ hA hq V _ _ P hP U D hU hD ps σ hσ => ?_⟩
  · obtain ⟨x, tw⟩ := p
    induction tw with
    | nil => exact hlim x.1 x.2 (he _ _) K ρ r σ (hw hσ x.1 x.2)
    | cons kn tw ih => exact ActsInLimit.twistConj ih _ _
  · refine aeval_den_wordFamily_ne_zero A.ne_zero _ fun F hF τ hτ => ?_
    obtain ⟨⟨x, tw⟩, -, rfl⟩ := List.mem_map.1 hF
    clear hF
    induction tw with
    | nil => exact (hden x.1 x.2 K A r τ hA hq (hw (hσ.near hτ) x.1 x.2)).1
    | cons kn tw ih => exact aeval_den_twistConj_ne_zero _ _ A ih
  · have letter : ∀ (p : (Fin g × Bool) × List (Fin g × ℤ)) τ, IsInterior j r w₀ τ →
        (conjugatedLetter T p).ActsAt (combVector P A) (letterOperator U D p) A τ := by
      intro p τ hτ
      obtain ⟨x, tw⟩ := p
      induction tw with
      | nil =>
        refine (?_ : (T x.1 x.2).ActsAt (combVector P A) (U x.1 x.2) A τ)
        exact actsAt_of_letterMove hP (hU x.1 x.2 τ hτ) fun l => by
          rw [(hrec x.1 x.2 ℂ A δ R S r hδ hq V P τ (hw hτ x.1 x.2)).2 l]
          exact Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun l' _ => by
            rw [(hden x.1 x.2 ℂ A r τ hA hq (hw hτ x.1 x.2)).2 s hs l l']
      | cons kn tw ih =>
        have hpow : ∀ (n : ℤ) υ, IsInterior j r 0 υ → ∀ l,
            ((D kn.1 ^ n : (Module.End ℂ V)ˣ) : Module.End ℂ V) (combVector P A υ l) =
              ((-1 : ℂ) ^ υ (.inl kn.1) * (A : ℂ) ^ (υ (.inl kn.1) ^ 2 + 2 * υ (.inl kn.1))) ^ n •
                combVector P A υ l := by
          intro n υ hυ l
          set θ := (-1 : ℂ) ^ υ (.inl kn.1) * (A : ℂ) ^ (υ (.inl kn.1) ^ 2 + 2 * υ (.inl kn.1))
          have hθ : θ ≠ 0 := mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
            (zpow_ne_zero _ A.ne_zero)
          have hinv : ((D kn.1)⁻¹ : (Module.End ℂ V)ˣ).val (combVector P A υ l) =
              θ⁻¹ • combVector P A υ l := by
            have := congrArg ((D kn.1)⁻¹ : (Module.End ℂ V)ˣ).val (hD kn.1 υ hυ l)
            rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at this
            conv_rhs => rw [this, smul_smul, inv_mul_cancel₀ hθ, one_smul]
          induction n using Int.induction_on with
          | zero => simp
          | succ n ihn =>
            rw [zpow_add_one, Units.val_mul, Module.End.mul_apply, hD kn.1 υ hυ l, map_smul, ihn,
              smul_smul, zpow_add_one₀ hθ, mul_comm]
          | pred n ihn =>
            rw [zpow_sub_one, Units.val_mul, Module.End.mul_apply, hinv, map_smul, ihn,
              smul_smul, zpow_sub_one₀ hθ, mul_comm]
        have hnear : ∀ υ, (∀ u, |υ u - τ u| ≤ (R₀ : ℤ)) → IsInterior j r 0 υ := fun υ hυ =>
          IsInterior.near (M := R₀) (by
            refine ⟨fun m => ?_, fun t l ht htg => ?_⟩
            · have := hτ.1 m; omega
            · have := hτ.2 t l ht htg; dsimp only at *; omega) hυ
        refine ActsAt.twistConj (e := combVector P A) ih (Sum.inl kn.1) kn.2 (fun s hs l => ?_)
          fun l => ?_
        · refine hpow _ _ (hnear _ fun u => ?_) l
          simp only [Pi.add_apply, add_sub_cancel_left]
          refine (abs_le_radius _ hs u).trans (Nat.cast_le.2 ?_)
          exact (radius_eq (x, tw)).le.trans
            (Finset.le_sup (f := fun x : Fin g × Bool => (T x.1 x.2).radius) (Finset.mem_univ x))
        · rw [← zpow_neg]
          exact hpow _ _ (hnear _ fun u => by simp) l
    have hmap : (ps.map fun p => (conjugatedLetter T p, letterOperator U D p)).map Prod.fst =
        ps.map (conjugatedLetter T) := by simp [Function.comp_def]
    have h := ActsAt.wordFamily (e := combVector P A) A.ne_zero
      (ps.map fun p => (conjugatedLetter T p, letterOperator U D p)) (σ := σ) fun q hq τ hτ => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
        rw [hmap] at hτ
        exact letter p τ (hσ.near hτ)
    simpa [Function.comp_def] using h

end Canon.StrandShift

end
