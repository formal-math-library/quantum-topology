/-
Powers of two-cochains.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Kunneth
import Canon.Lemmas.StableMappingClass.Kappa.ProductRule
import Canon.StableMappingClass.Kappa

/-!
# Powers of two-cochains

The powers of a two-cocycle for the product of cochains, the first factors on the first arguments,
represent the powers of its class.  If two cocycles vanish along a homomorphism and differ by a
coboundary, their powers from the square on differ by coboundaries of cochains vanishing along it.

## Main definitions and results

* `StableMappingClass.powCochain f n`: the power `f ^ (n + 1)`.
* `StableMappingClass.exists_powCocycle`: it represents `cupPow`.
* `StableMappingClass.exists_powCochain_eq_add_d`: the telescoping.
-/

universe u

open groupCohomology CategoryTheory

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {G H : Type u} [Group G] [Group H]

/-- The power `f ^ (n + 1)` of a two-cochain. -/
def powCochain (f : (Fin 2 → G) → k) : (n : ℕ) → (Fin (2 * n + 2) → G) → k
  | 0 => f
  | n + 1 => TrivialCup.mulAt rfl (powCochain f n) f

omit [Group G] [Group H] in
/-- Powers commute with composition. -/
theorem powCochain_comp (φ : H → G) (f : (Fin 2 → G) → k) :
    ∀ n (x : Fin (2 * n + 2) → H),
      powCochain f n (φ ∘ x) = powCochain (fun y => f (φ ∘ y)) n x
  | 0, _ => rfl
  | n + 1, x => congrArg₂ (· * ·) (powCochain_comp φ f n fun i => x ⟨i, by omega⟩) rfl

omit [Group G] [Group H] in
/-- Powers of a cochain that vanishes along a map vanish along it. -/
theorem powCochain_comp_eq_zero {φ : H → G} {f : (Fin 2 → G) → k} (hf : ∀ y, f (φ ∘ y) = 0) :
    ∀ n (x : Fin (2 * n + 2) → H), powCochain f n (φ ∘ x) = 0
  | 0, x => hf x
  | _ + 1, _ => mul_eq_zero_of_right _ (hf _)

/-- A power of a cocycle is a cocycle. -/
theorem d_powCochain {f : (Fin 2 → G) → k}
    (hf : inhomogeneousCochains.d (Rep.trivial k G k) 2 f = 0) :
    ∀ n, inhomogeneousCochains.d (Rep.trivial k G k) (2 * n + 2) (powCochain f n) = 0
  | 0 => hf
  | n + 1 => by
    refine (TrivialCup.d_mulAt (p := 2 * n + 2) (q := 2) _ _ _).trans ?_
    rw [d_powCochain hf n, hf]
    funext x
    change (0 : k) * _ + ((-1 : ℤ) ^ (2 * n + 2)) • (_ * (0 : k)) = 0
    simp

/-- **The powers of a cocycle represent the powers of its class.** -/
theorem exists_powCocycle (z : cocycles (Rep.trivial k G k) 2) :
    ∀ n, ∃ w : cocycles (Rep.trivial k G k) (2 * n + 2),
      π (Rep.trivial k G k) (2 * n + 2) w = cupPow (π (Rep.trivial k G k) 2 z) n ∧
        iCocycles (Rep.trivial k G k) (2 * n + 2) w =
          powCochain (iCocycles (Rep.trivial k G k) 2 z) n
  | 0 => ⟨z, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨w, hw, hwi⟩ := exists_powCocycle z n
    refine ⟨cocycleMul w z, ?_, ?_⟩
    · rw [cupPow, ← hw, EilenbergMacLane.trivialCup_π_cocycles]
      rfl
    · refine (iCocycles_cocycleMul w z).trans ?_
      rw [hwi]
      rfl

/-- The powers of a class are natural. -/
theorem map_cupPow (φ : H →* G) (a : groupCohomology (Rep.trivial k G k) 2) :
    ∀ n, groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k H k) φ (𝟙 _)
        (2 * n + 2) (cupPow a n) =
      cupPow (groupCohomology.map (A := Rep.trivial k G k) (B := Rep.trivial k H k) φ (𝟙 _) 2 a) n
  | 0 => rfl
  | n + 1 => by
    rw [cupPow]
    refine (map_trivialCup_of_hom (p := 2 * n + 2) (q := 2) φ _ _).trans ?_
    rw [map_cupPow φ a n]
    rfl

omit [Group H] in
/-- **Telescoping**: powers of cocycles that differ by a coboundary differ by a coboundary, from
the square on of a cochain vanishing where both cocycles do. -/
theorem exists_powCochain_eq_add_d {e w : (Fin 2 → G) → k} {h : (Fin 1 → G) → k}
    (he : inhomogeneousCochains.d (Rep.trivial k G k) 2 e = 0)
    (hw : inhomogeneousCochains.d (Rep.trivial k G k) 2 w = 0)
    (hh : e = w + inhomogeneousCochains.d (Rep.trivial k G k) 1 h) {φ : H → G}
    (heφ : ∀ y, e (φ ∘ y) = 0) (hwφ : ∀ y, w (φ ∘ y) = 0) :
    ∀ n, ∃ H' : (Fin (2 * n + 1) → G) → k,
      powCochain e n = powCochain w n +
        inhomogeneousCochains.d (Rep.trivial k G k) (2 * n + 1) H' ∧
      (0 < n → ∀ x, H' (φ ∘ x) = 0) ∧ (n = 0 → HEq H' h)
  | 0 => ⟨h, hh, fun h => absurd h (lt_irrefl 0), fun _ => HEq.rfl⟩
  | n + 1 => by
    obtain ⟨H', hH', -, -⟩ := exists_powCochain_eq_add_d he hw hh heφ hwφ n
    let A : (Fin (2 * n + 2 + 1) → G) → k :=
      TrivialCup.mulAt (by omega) H' e
    let B : (Fin (2 * n + 2 + 1) → G) → k :=
      TrivialCup.mulAt (by omega) (powCochain w n) h
    refine ⟨A + B, ?_, fun _ x => ?_, fun h => absurd h (Nat.succ_ne_zero n)⟩
    · have hA : inhomogeneousCochains.d (Rep.trivial k G k) (2 * n + 2 + 1) A =
          TrivialCup.mulAt rfl (inhomogeneousCochains.d (Rep.trivial k G k) (2 * n + 1) H') e := by
        refine (TrivialCup.d_mulAt _ _ _).trans ?_
        rw [he]
        funext x
        change _ + ((-1 : ℤ) ^ (2 * n + 1)) • (_ * (0 : k)) = _
        simp [TrivialCup.mulAt]
      have hB : inhomogeneousCochains.d (Rep.trivial k G k) (2 * n + 2 + 1) B =
          TrivialCup.mulAt rfl (powCochain w n)
            (inhomogeneousCochains.d (Rep.trivial k G k) 1 h) := by
        refine (TrivialCup.d_mulAt _ _ _).trans ?_
        rw [d_powCochain hw n]
        funext x
        change (0 : k) * _ + ((-1 : ℤ) ^ (2 * n + 2)) • (_ * _) = _
        rw [show ((-1 : ℤ) ^ (2 * n + 2)) = 1 from Even.neg_one_pow ⟨n + 1, by omega⟩, one_smul,
          zero_mul, zero_add]
        rfl
      rw [powCochain, powCochain, map_add]
      erw [hA, hB]
      funext x
      let u : Fin (2 * n + 2) → G := fun i => x ⟨i, by omega⟩
      let v : Fin 2 → G := fun i => x ⟨2 * n + 2 + i, by omega⟩
      have ep : powCochain e n u = powCochain w n u + _ := congrFun hH' u
      have e2 : e v = w v + _ := congrFun hh v
      change powCochain e n u * e v = powCochain w n u * w v +
        (inhomogeneousCochains.d (Rep.trivial k G k) (2 * n + 1) H' u * e v +
          powCochain w n u * inhomogeneousCochains.d (Rep.trivial k G k) 1 h v)
      linear_combination e v * ep + powCochain w n u * e2
    · simp only [Pi.add_apply, A, B, TrivialCup.mulAt]
      rw [show (fun i : Fin 2 => (φ ∘ x) ⟨2 * n + 1 + i, by omega⟩) =
          φ ∘ (fun i : Fin 2 => x ⟨2 * n + 1 + i, by omega⟩) from rfl, heφ,
        show (fun i : Fin (2 * n + 2) => (φ ∘ x) ⟨i, by omega⟩) =
          φ ∘ (fun i : Fin (2 * n + 2) => x ⟨i, by omega⟩) from rfl,
        powCochain_comp_eq_zero hwφ]
      simp

end StableMappingClass
