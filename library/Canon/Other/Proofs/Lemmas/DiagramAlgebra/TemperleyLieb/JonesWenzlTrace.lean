import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.JonesWenzl
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Markov

/-!
# Jones–Wenzl idempotents next to a strand, and their traces

Wenzl's sequence is unchanged by a further strand on the right, and the Markov trace of the
Jones–Wenzl idempotent on `n` strands is the Chebyshev value `S n δ`.
-/

noncomputable section

namespace Canon

open CategoryTheory Polynomial

namespace PlanarMatching

/-- The rightmost cap-cup diagram is the smallest one next to vertical strands. -/
theorem capCup_last (n : ℕ) :
    capCup (n := n + 2) ⟨n, by omega⟩ =
      (PlanarMatching.id n).tensor (capCup (n := 2) 0) := by
  rw [id_tensor_capCup]
  rfl

end PlanarMatching

namespace TL

variable {R : Type*} [CommRing R] {δ : R} {n : ℕ}

/-- Juxtaposition with a strand commutes with the product. -/
theorem tensorHom_id_one_mul (x y : TemperleyLieb δ n) :
    End.of (tensorHom δ (x * y).asHom (𝟙 (TLCat.of δ 1))) =
      End.of (tensorHom δ x.asHom (𝟙 (TLCat.of δ 1))) *
        End.of (tensorHom δ y.asHom (𝟙 (TLCat.of δ 1))) := by
  have h := tensorHom_comp y.asHom (𝟙 (TLCat.of δ 1)) x.asHom (𝟙 (TLCat.of δ 1))
  rw [Category.id_comp] at h
  exact h.symm

/-- A generator with one more strand on the right is the generator of the same index. -/
theorem tensorHom_eNat_id_one {j : ℕ} (hj : j < n - 1) :
    tensorHom δ (eNat δ n j).asHom (𝟙 (TLCat.of δ 1)) = (eNat δ (n + 1) j).asHom := by
  rw [eNat_of_lt hj, eNat_of_lt (show j < n + 1 - 1 by omega)]
  show tensorHom δ (diagram δ _) (𝟙 (TLCat.of δ 1)) = _
  rw [← diagram_id, tensorHom_diagram, PlanarMatching.capCup_tensor_id]
  rfl

/-- Wenzl's sequence is unchanged by a further strand on the right. -/
theorem tensorHom_wenzlSeq_id_one :
    ∀ k ≤ n, tensorHom δ (wenzlSeq δ n k).asHom (𝟙 (TLCat.of δ 1)) =
      (wenzlSeq δ (n + 1) k).asHom := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k, ih, hk with
    | 0, _, _ => exact tensorHom_id_id
    | 1, _, _ => exact tensorHom_id_id
    | k + 2, ih, hk =>
      have h1 := ih (k + 1) (by omega) (by omega)
      have hm : tensorHom δ (wenzlSeq δ n (k + 1) * eNat δ n k * wenzlSeq δ n (k + 1)).asHom
          (𝟙 (TLCat.of δ 1)) = (wenzlSeq δ (n + 1) (k + 1) * eNat δ (n + 1) k *
            wenzlSeq δ (n + 1) (k + 1)).asHom :=
        (tensorHom_id_one_mul (wenzlSeq δ n (k + 1) * eNat δ n k) _).trans
          (congrArg₂ (· * ·)
            ((tensorHom_id_one_mul (wenzlSeq δ n (k + 1)) (eNat δ n k)).trans
              (congrArg₂ (· * ·) h1 (tensorHom_eNat_id_one (by omega))))
            h1)
      simp only [wenzlSeq]
      refine (sub_tensorHom _ _ _).trans ?_
      rw [h1]
      refine congrArg ((wenzlSeq δ (n + 1) (k + 1)).asHom - ·) ?_
      exact (smul_tensorHom _ _ _).trans (congrArg _ hm)

/-- The generator on the last two strands is a cap and a cup next to vertical strands. -/
theorem eNat_last (n : ℕ) :
    (eNat δ (n + 2) n).asHom = tensorHom δ (n := n) (m := n) (n' := 2) (m' := 2)
      (𝟙 (TLCat.of δ n)) (diagram δ PlanarMatching.cap ≫ diagram δ PlanarMatching.cup) := by
  have hcap : PlanarMatching.cap = PlanarMatching.capAt (n := 0) 0 := by decide +kernel
  have hcup : PlanarMatching.cup = PlanarMatching.cupAt (n := 0) 0 := by decide +kernel
  have hc : diagram δ PlanarMatching.cap ≫ diagram δ PlanarMatching.cup =
      diagram δ (PlanarMatching.capCup (n := 2) 0) := by
    rw [hcap, hcup]
    exact capAt_cupAt (δ := δ) (n := 0) 0
  rw [eNat_of_lt (show n < n + 2 - 1 by omega), hc, ← diagram_id,
    tensorHom_diagram, ← PlanarMatching.capCup_last]
  rfl

/-- Wenzl's recursion in the Temperley–Lieb category. -/
theorem asHom_jonesWenzl_add_two (n : ℕ) :
    (jonesWenzl δ (n + 2)).asHom =
      tensorHom δ (n := n + 1) (m := n + 1) (jonesWenzl δ (n + 1)).asHom (𝟙 (TLCat.of δ 1)) -
        ((Chebyshev.S R n).eval δ * Ring.inverse ((Chebyshev.S R (n + 1 : ℕ)).eval δ)) •
          (tensorHom δ (n := n + 1) (m := n + 1) (jonesWenzl δ (n + 1)).asHom (𝟙 (TLCat.of δ 1)) ≫
            tensorHom δ (n := n) (m := n) (n' := 2) (m' := 2) (𝟙 (TLCat.of δ n))
                (diagram δ PlanarMatching.cap ≫ diagram δ PlanarMatching.cup) ≫
              tensorHom δ (n := n + 1) (m := n + 1) (jonesWenzl δ (n + 1)).asHom
                (𝟙 (TLCat.of δ 1))) := by
  show (wenzlSeq δ (n + 2) (n + 2)).asHom = _
  have h : (wenzlSeq δ (n + 2) (n + 1)).asHom =
      tensorHom δ (n := n + 1) (m := n + 1) (jonesWenzl δ (n + 1)).asHom (𝟙 (TLCat.of δ 1)) :=
    (tensorHom_wenzlSeq_id_one (δ := δ) (n := n + 1) (n + 1) le_rfl).symm
  rw [← eNat_last, ← h]
  rfl

/-- The trace of the generator on the last two strands next to an element of fewer strands. -/
theorem closureTrace_tensorHom_mul_eNat (x : TemperleyLieb δ (n + 1)) :
    closureTrace ((End.of (tensorHom δ x.asHom (𝟙 (TLCat.of δ 1))) * eNat δ (n + 2) n).asHom) =
      closureTrace x.asHom := by
  rw [← closureTrace_markov_right x.asHom, ← closureTrace_comp_comm, ← eNat_last]
  rfl

/-- The Markov trace of the Jones–Wenzl idempotent on `n` strands is `S n δ`. -/
theorem closureTrace_jonesWenzl :
    ∀ n, (∀ k : ℕ, 1 ≤ k → k < n → IsUnit ((Chebyshev.S R k).eval δ)) →
      closureTrace (jonesWenzl δ n).asHom = (Chebyshev.S R n).eval δ
  | 0, _ => by
    show closureTrace (𝟙 (TLCat.of δ 0)) = _
    simp [closureTrace_id]
  | 1, _ => by
    show closureTrace (𝟙 (TLCat.of δ 1)) = _
    simp [closureTrace_id]
  | n + 2, hu => by
    have ih := closureTrace_jonesWenzl (n + 1) fun k h1 h2 => hu k h1 (by omega)
    have hidem : jonesWenzl δ (n + 1) * jonesWenzl δ (n + 1) = jonesWenzl δ (n + 1) :=
      (isJonesWenzl_jonesWenzl fun k h1 h2 => hu k h1 (by omega)).isIdempotentElem
    set g : TemperleyLieb δ (n + 2) :=
      End.of (tensorHom δ (n := n + 1) (m := n + 1) (n' := 1) (m' := 1)
        (jonesWenzl δ (n + 1)).asHom (𝟙 (TLCat.of δ 1))) with hg
    have hseq : wenzlSeq δ (n + 2) (n + 1) = g :=
      (tensorHom_wenzlSeq_id_one (δ := δ) (n := n + 1) (n + 1) le_rfl).symm
    have hgg : g * g = g := by rw [hg, ← tensorHom_id_one_mul, hidem]
    have htg : closureTrace g.asHom = (Chebyshev.S R (n + 1 : ℕ)).eval δ * δ := by
      show closureTrace (tensorHom δ (jonesWenzl δ (n + 1)).asHom (𝟙 (TLCat.of δ 1))) = _
      rw [closureTrace_tensorHom, ih, closureTrace_id, pow_one]
    have hswap : closureTrace (g * eNat δ (n + 2) n * g).asHom =
        (Chebyshev.S R (n + 1 : ℕ)).eval δ := by
      rw [← ih, ← closureTrace_tensorHom_mul_eNat (jonesWenzl δ (n + 1)), ← hg]
      show closureTrace (g.asHom ≫ (g * eNat δ (n + 2) n).asHom) = _
      rw [closureTrace_comp_comm]
      show closureTrace (g * (g * eNat δ (n + 2) n)).asHom = _
      rw [← mul_assoc, hgg]
    have hinv : Ring.inverse ((Chebyshev.S R (n + 1 : ℕ)).eval δ) *
        (Chebyshev.S R (n + 1 : ℕ)).eval δ = 1 :=
      Ring.inverse_mul_cancel _ (hu (n + 1) (by omega) (by omega))
    show closureTrace (wenzlSeq δ (n + 2) (n + 2)).asHom = _
    rw [wenzlSeq, hseq]
    refine (map_sub closureTrace g.asHom _).trans ?_
    rw [htg]
    refine (congrArg (_ - ·) ((map_smul closureTrace _ _).trans (congrArg _ hswap))).trans ?_
    rw [smul_eq_mul, mul_assoc, hinv, mul_one, Nat.cast_add n 2, Nat.cast_ofNat,
      Chebyshev.S_add_two, eval_sub, eval_mul, eval_X]
    push_cast
    ring

end TL

end Canon
