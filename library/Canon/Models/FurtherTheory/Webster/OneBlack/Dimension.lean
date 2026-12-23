/-
The graded dimensions of the bimodule of a crossing with one black strand.
-/
import Canon.Lemmas.FloerLinks.Webster.TensorCorner
import Canon.Models.FurtherTheory.Webster.CrossingDegree
import Canon.Models.FurtherTheory.Webster.OneBlack.Triangle

/-!
# Graded dimensions with one black strand

The degree of a diagram with one black strand and one crossing of red strands depends on the places
of the black strand at the two ends and on the number of units alone. So each part `e(t) B e(s)` of
the bimodule of the crossing has at most one dimension in each degree.

## Main results

* `FurtherTheory.Webster.finrank_bimoduleCorner_crossing`: the graded dimensions.
-/

universe u v

noncomputable section

namespace FurtherTheory.Webster

open KLR KLR.CupCap KLR.WStendhalDiagram QuantumGroup FoamCat.Webster
open FloerLinks.Webster (bimoduleCorner)
open KLR.BraidingBimoduleSanity (exponent)
open KLR.StendhalTriple (onePos onePos_kappa pos_onePos)
open KLR.TensorProductAlgebra (lamSum lamSum_pos)
open KLRAlgebra (lo hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {i : I}

section Degree

variable (C : CartanDatum I)

/-- The degree of a diagram without red crossings, from its units and its ends. -/
theorem stackDegree_add_leftWeight (σ : Equiv.Perm (Fin l))
    {x : List (Piece lam ({i} : Multiset I))} {a b : StendhalTriple lam ({i} : Multiset I)}
    (h : IsStack x a b) :
    stackDegree C (fun _ _ => (0 : ℤ)) σ x + C.d i * leftWeight (fun m => lam m i) σ b =
      C.d i * (2 * exponent i σ x + leftWeight (fun m => lam m i) (σ * redPerm x) a) := by
  induction x generalizing σ b with
  | nil =>
    obtain rfl : a = b := h
    simp [stackDegree, exponent, redPerm]
  | cons p x ih =>
    obtain ⟨hp, rfl, hx⟩ := h
    have hseq (r : StendhalTriple lam ({i} : Multiset I)) (y) : r.seq y = i :=
      Multiset.mem_singleton.1 (r.seq.mem y)
    have hd {m : Fin l} {r r' : StendhalTriple lam ({i} : Multiset I)} (h : r.Step m r') :
        redBlackDegree C σ m r = C.d i * lam (σ m) i := by
      have h1 := h.kappa_eq
      have h2 := r'.kappa_le_one m
      have h3 : (r.kappa m : ℕ) < Multiset.card ({i} : Multiset I) := by
        simp only [Multiset.card_singleton]
        omega
      rw [redBlackDegree, dif_pos h3, hseq]
    let W (τ : Equiv.Perm (Fin l)) (c : StendhalTriple lam ({i} : Multiset I)) : ℕ :=
      leftWeight (fun m => lam m i) τ c
    let S (τ : Equiv.Perm (Fin l)) (x : List (Piece lam ({i} : Multiset I))) : ℤ :=
      stackDegree C (fun _ _ => (0 : ℤ)) τ x
    rcases p with (⟨y, r⟩ | ⟨y, r⟩ | ⟨m, r, r'⟩ | ⟨m, r, r'⟩) | ⟨m, r⟩
    · have h1 : C.pairing (r.seq y) (r.seq y) = 2 * C.d i := by
        rw [hseq, CartanDatum.pairing, C.cartan_diag]
        ring
      have ih : S σ x + C.d i * W σ r = C.d i * (2 * exponent i σ x + W (σ * redPerm x) a) :=
        ih σ hx
      show C.pairing (r.seq y) (r.seq y) + S σ x + C.d i * W σ r =
        C.d i * (2 * (1 + exponent i σ x : ℕ) + W (σ * redPerm x) a)
      rw [h1]
      push_cast
      linear_combination ih
    · exact absurd y.isLt (by simp)
    · have h1 : W σ r = W σ r' + lam (σ m) i := leftWeight_step _ σ hp
      have ih : S σ x + C.d i * W σ r = C.d i * (2 * exponent i σ x + W (σ * redPerm x) a) :=
        ih σ hx
      show redBlackDegree C σ m r + S σ x + C.d i * W σ r' =
        C.d i * (2 * (0 + exponent i σ x : ℕ) + W (σ * redPerm x) a)
      rw [hd hp]
      rw [h1] at ih
      push_cast at ih ⊢
      linear_combination ih
    · have h1 : W σ r = W σ r' + lam (σ m) i := leftWeight_step _ σ hp
      have ih : S σ x + C.d i * W σ r' = C.d i * (2 * exponent i σ x + W (σ * redPerm x) a) :=
        ih σ hx
      show redBlackDegree C σ m r + S σ x + C.d i * W σ r =
        C.d i * (2 * (lam (σ m) i + exponent i σ x : ℕ) + W (σ * redPerm x) a)
      rw [hd hp, h1]
      push_cast at ih ⊢
      linear_combination ih
    · have h1 : W (σ * Equiv.swap (lo m) (hi m)) r = W σ r := leftWeight_redCross _ σ hp
      have ih : S (σ * Equiv.swap (lo m) (hi m)) x + C.d i * W (σ * Equiv.swap (lo m) (hi m)) r =
        C.d i * (2 * exponent i (σ * Equiv.swap (lo m) (hi m)) x +
          W (σ * Equiv.swap (lo m) (hi m) * redPerm x) a) := ih _ hx
      show -0 + S (σ * Equiv.swap (lo m) (hi m)) x + C.d i * W σ r =
        C.d i * (2 * (0 + exponent i (σ * Equiv.swap (lo m) (hi m)) x : ℕ) +
          W (σ * (Equiv.swap (lo m) (hi m) * redPerm x)) a)
      rw [← mul_assoc σ]
      rw [h1] at ih
      push_cast at ih ⊢
      linear_combination ih

/-- The degree, in units of `1 / D`, of a diagram of the crossing of the red strands `m` and `m + 1`
with `n` units and the black strand in the places `p` at the top and `q` at the bottom. -/
def unitDegree [Fintype I] [DecidableEq I] (D : ℕ) (lam : Fin l → I → ℕ) (i : I) (m : Fin (l - 1))
    (p q n : ℕ) : ℤ :=
  D * C.d i * (2 * n + lamSum (lam ∘ ⇑(crossingPerm m)⁻¹) i q - lamSum lam i p) -
    redPair C D lam (lo m) (hi m)

variable {C} [Fintype I] [DecidableEq I] {D : ℕ} [NeZero D]

/-- The degree of a diagram of one crossing, from its units and its ends. -/
theorem stackDegree_eq_unitDegree {m : Fin (l - 1)} {x : List (Piece lam ({i} : Multiset I))}
    {a b : StendhalTriple lam ({i} : Multiset I)} (h : IsStack x a b)
    (hr : IsReducedFor (crossingPerm m) x) :
    stackDegree (scaledDatum C D) (redPair C D lam) 1 x =
      unitDegree C D lam i m b.pos a.pos (exponent i 1 x) := by
  have h1 := stackDegree_add_leftWeight (scaledDatum C D) 1 h
  have h2 : leftWeight (fun m => lam m i) 1 b = lamSum lam i b.pos := (lamSum_pos lam i b).symm
  have h3 : leftWeight (fun m => lam m i) (1 * redPerm x) a =
      lamSum (lam ∘ ⇑(crossingPerm m)⁻¹) i a.pos := by
    rw [one_mul, hr.1]
    exact (lamSum_pos (lam ∘ ⇑(crossingPerm m)⁻¹) i (a.relabel _)).symm
  have h4 : ((scaledDatum C D).d i : ℤ) = D * C.d i := Nat.cast_mul _ _
  rw [h2, h3, h4] at h1
  rw [stackDegree_of_isReducedFor_crossingPerm _ _ hr, unitDegree]
  linear_combination h1

end Degree

variable {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}

/-- Coefficients over an idempotent at the bottom. -/
theorem coefficient_op_idem {w : Equiv.Perm (Fin l)} {r : ℕ} (hr : r ≤ l) (p q n : ℕ)
    (x : BraidingBimodule Q lam w ({i} : Multiset I)) :
    coefficient Q lam w i p q n (MulOpposite.op
        (TensorProductAlgebra.idem Q (lam ∘ ⇑w⁻¹) (onePos (lam ∘ ⇑w⁻¹) i r)) • x) =
      if q = r then coefficient Q lam w i p q n x else 0 := by
  classical
  let b := TensorProductAlgebra.idem Q (lam ∘ ⇑w⁻¹) (onePos (lam ∘ ⇑w⁻¹) i r)
  let f : BraidingBimodule Q lam w ({i} : Multiset I) →ₗ[k]
      BraidingBimodule Q lam w ({i} : Multiset I) :=
    { toFun := fun x => MulOpposite.op b • x
      map_add' := smul_add _
      map_smul' := fun r x => BraidingBimodule.bottom_smul_comm r b x }
  refine (LinearMap.congr_fun (f := (coefficient Q lam w i p q n).comp f)
    (g := if q = r then coefficient Q lam w i p q n else 0)
    (braidingBimodule_hom_ext fun a D c h1 h2 => ?_) x).trans (by split_ifs <;> rfl)
  have h3 : f (stackClass w Q (a, D, c)) = if a.pos = r then stackClass w Q (a, D, c) else 0 := by
    refine (op_genClass_smul_stackClass Q (Sum3.in₀ (onePos (lam ∘ ⇑w⁻¹) i r)) a c D).trans ?_
    refine (if_congr (eq_onePos_iff hr a) rfl rfl).trans ?_
    by_cases h : a.pos = r
    · rw [if_pos h, if_pos h, (eq_onePos_iff hr a).2 h]
      exact congrArg (fun E => stackClass w Q (onePos lam i r, E, c)) (List.append_nil D)
    · rw [if_neg h, if_neg h]
  rw [LinearMap.comp_apply, h3]
  by_cases hq : q = r
  · rw [if_pos hq]
    by_cases h : a.pos = r
    · rw [if_pos h]
    · rw [if_neg h, map_zero, coefficient_stackClass Q h1 h2, if_neg fun h' => h (h'.2.1.trans hq)]
  · rw [if_neg hq, LinearMap.zero_apply]
    by_cases h : a.pos = r
    · rw [if_pos h, coefficient_stackClass Q h1 h2, if_neg fun h' => hq (h'.2.1.symm.trans h)]
    · rw [if_neg h, map_zero]

variable {C : CartanDatum I} [Fintype I] [DecidableEq I] {D : ℕ} [NeZero D]
  [Fact (IsParameterPolynomials C Q)] {m : Fin (l - 1)}

/-- A diagram has the degree of its units and its ends. -/
theorem IsDiagram.mem_deg {p q n : ℕ} (hp : p ≤ l) (hq : q ≤ l)
    {x : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I)} (h : IsDiagram p q n x) :
    x ∈ (crossingBimodule C D Q lam m ({i} : Multiset I)).deg (unitDegree C D lam i m p q n) := by
  obtain ⟨E, h1, h2, rfl, rfl⟩ := h
  have h3 := BraidingBimodule.mk_toSpan_mem_deg (C := scaledDatum C D) (pair := redPair C D lam)
    (Q := Q) (w := crossingPerm m) (onePos lam i q, E, onePos lam i p)
  have h4 := stackDegree_eq_unitDegree (C := C) (D := D) h1 h2
  rw [pos_onePos hp, pos_onePos hq] at h4
  exact h4 ▸ h3

/-- The coefficients of an element of another degree vanish. -/
theorem coefficient_eq_zero_of_mem_deg {j : ℤ}
    {x : BraidingBimodule Q lam (crossingPerm m) ({i} : Multiset I)}
    (hx : x ∈ (crossingBimodule C D Q lam m ({i} : Multiset I)).deg j) {p q n : ℕ}
    (h : unitDegree C D lam i m p q n ≠ j) : coefficient Q lam (crossingPerm m) i p q n x = 0 := by
  refine LinearMap.mem_ker.1 (show x ∈ LinearMap.ker (coefficient Q lam (crossingPerm m) i p q n)
    from Submodule.span_le.2 ?_ hx)
  rintro _ ⟨⟨s, t, y⟩, hy, rfl⟩
  induction y using Quot.ind with
  | mk y =>
    obtain ⟨E, h1, h2⟩ := y
    refine LinearMap.mem_ker.2 ?_
    have h3 : stackClass (crossingPerm m) Q (s.relabel lam, E, t) = BraidingBimodule.mk Q lam
        (crossingPerm m) _ (LocalWQuotient.mk (WStendhalModule.of ⟨s, t, Quot.mk _ ⟨E, h1, h2⟩⟩)) :=
      congrArg (fun z => BraidingBimodule.mk Q lam _ _ (LocalWQuotient.mk z)) (toSpan_of h1 h2)
    refine (congrArg _ h3.symm).trans ((coefficient_stackClass Q h1 h2 p q n).trans (if_neg ?_))
    rintro ⟨rfl, rfl, rfl, -⟩
    exact h ((stackDegree_eq_unitDegree h1 h2).symm.trans hy)

/-- The graded dimensions of the bimodule of a crossing, counted by the units of the diagrams. -/
theorem finrank_bimoduleCorner_unitDegree (t : StendhalTriple lam ({i} : Multiset I))
    (s : StendhalTriple (lam ∘ ⇑(crossingPerm m)⁻¹) ({i} : Multiset I)) (j : ℤ) :
    Module.finrank k (bimoduleCorner (crossingBimodule C D Q lam m ({i} : Multiset I)) t s j) =
      ((Finset.Ico (crossedWeight lam (crossingPerm m) i t.pos s.pos) (lamSum lam i t.pos)).filter
        fun n => unitDegree C D lam i m t.pos s.pos n = j).card := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ≤ l, t = onePos lam i p := ⟨t.pos, t.pos_le, t.eq_onePos⟩
  obtain ⟨q, hq, rfl⟩ : ∃ q ≤ l, s = onePos _ i q := ⟨s.pos, s.pos_le, s.eq_onePos⟩
  rw [pos_onePos hp, pos_onePos hq]
  set N := (Finset.Ico (crossedWeight lam (crossingPerm m) i p q) (lamSum lam i p)).filter
    fun n => unitDegree C D lam i m p q n = j
  set V := bimoduleCorner (crossingBimodule C D Q lam m ({i} : Multiset I)) (onePos lam i p)
    (onePos _ i q) j
  let f : V →ₗ[k] N → k :=
    { toFun := fun x n => coefficient Q lam (crossingPerm m) i p q n x.1
      map_add' := fun x y => funext fun n => map_add _ _ _
      map_smul' := fun r x => funext fun n =>
        (congrArg _ (FloerLinks.Webster.algebraMap_smul_braiding Q r _)).trans (map_smul _ _ _) }
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext ((hasBasis Q lam (crossingPerm m) i).ext
      fun p' q' n => ?_), fun g => ?_⟩
    · have hV : ∀ z : V, ¬ (p' = p ∧ q' = q ∧ n ∈ N) →
          coefficient Q lam (crossingPerm m) i p' q' n z.1 = 0 := by
        rintro ⟨z, hz, hzp, hzq⟩ h
        by_cases h1 : p' = p
        · by_cases h2 : q' = q
          · subst h1 h2
            by_cases h3 : unitDegree C D lam i m p' q' n = j
            · by_cases h4 : n < crossedWeight lam (crossingPerm m) i p' q'
              · exact coefficient_eq_zero_of_lt h4 z
              · refine coefficient_eq_zero_of_le (le_of_not_gt fun h5 => h ⟨rfl, rfl, ?_⟩) z
                exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨not_lt.1 h4, h5⟩, h3⟩
            · exact coefficient_eq_zero_of_mem_deg hz h3
          · have h3 := coefficient_op_idem (w := crossingPerm m) (Q := Q) hq p' q' n z
            rw [if_neg h2] at h3
            exact (congrArg _ hzq.symm).trans h3
        · have h3 := coefficient_idem (w := crossingPerm m) (Q := Q) hp p' q' n z
          rw [if_neg h1] at h3
          exact (congrArg _ hzp.symm).trans h3
      by_cases h : p' = p ∧ q' = q ∧ n ∈ N
      · obtain ⟨rfl, rfl, hn⟩ := h
        exact congrFun hxy ⟨n, hn⟩
      · exact (hV x h).trans (hV y h).symm
    · have h1 (n : N) : ∃ z : V, IsDiagram p q n z.1 := by
        obtain ⟨n, hn⟩ := n
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
        obtain ⟨z, hz⟩ := (hasBasis Q lam (crossingPerm m) i).exists_isDiagram hp hq
          (Finset.mem_Ico.1 h1).1
        exact ⟨⟨z, h2 ▸ hz.mem_deg hp hq, (hz.idem_smul hp hp).trans (if_pos rfl),
          (hz.op_idem_smul hq hq).trans (if_pos rfl)⟩, hz⟩
      choose z hz using h1
      refine ⟨∑ n, g n • z n, funext fun n => ?_⟩
      rw [map_sum, Finset.sum_apply, Finset.sum_eq_single n]
      · have h2 := (hz n).coefficient_eq hp hq p q n
        have h3 := (Finset.mem_Ico.1 (Finset.mem_filter.1 n.2).1).2
        rw [if_pos ⟨rfl, rfl, rfl, h3⟩] at h2
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact (congrArg (g n * ·) h2).trans (mul_one _)
      · intro n' _ hn
        have h2 := (hz n').coefficient_eq hp hq p q n
        rw [if_neg fun h => hn (Subtype.ext h.2.2.1)] at h2
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact (congrArg (g n' * ·) h2).trans (mul_zero _)
      · exact fun h => absurd (Finset.mem_univ n) h
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- **The graded dimensions of the bimodule of a crossing** with one black strand: diagrams with
fewer dots than the labels of the red strands on its left at both ends count. -/
theorem finrank_bimoduleCorner_crossing (t : StendhalTriple lam ({i} : Multiset I))
    (s : StendhalTriple (lam ∘ ⇑(crossingPerm m)⁻¹) ({i} : Multiset I)) (j : ℤ) :
    Module.finrank k (bimoduleCorner (crossingBimodule C D Q lam m ({i} : Multiset I)) t s j) =
      ((Finset.range (∑ r with (t.kappa r : ℕ) = 0 ∧ (s.kappa (crossingPerm m r) : ℕ) = 0,
        lam r i)).filter fun n : ℕ => D * C.d i * (2 * n +
          (∑ r with ¬((t.kappa r : ℕ) = 0 ↔ (s.kappa (crossingPerm m r) : ℕ) = 0), lam r i : ℕ)) -
            redPair C D lam (lo m) (hi m) = j).card := by
  have h1 : lamSum lam i t.pos = crossedWeight lam (crossingPerm m) i t.pos s.pos +
      ∑ r with (t.kappa r : ℕ) = 0 ∧ (s.kappa (crossingPerm m r) : ℕ) = 0, lam r i := by
    rw [lamSum, crossedWeight, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [StendhalTriple.kappa_eq_zero_iff]
    split_ifs <;> omega
  have h2 : lamSum (lam ∘ ⇑(crossingPerm m)⁻¹) i s.pos +
      crossedWeight lam (crossingPerm m) i t.pos s.pos =
      (∑ r with (t.kappa r : ℕ) = 0 ∧ (s.kappa (crossingPerm m r) : ℕ) = 0, lam r i) +
      ∑ r with ¬((t.kappa r : ℕ) = 0 ↔ (s.kappa (crossingPerm m r) : ℕ) = 0), lam r i := by
    rw [lamSum, ← Equiv.sum_comp (crossingPerm m), crossedWeight, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [StendhalTriple.kappa_eq_zero_iff, Function.comp_apply,
      show ∀ r, (crossingPerm m)⁻¹ (crossingPerm m r) = r from (crossingPerm m).symm_apply_apply]
    split_ifs <;> omega
  rw [finrank_bimoduleCorner_unitDegree, h1]
  generalize crossedWeight lam (crossingPerm m) i t.pos s.pos = a at h1 h2 ⊢
  have h3 (n : ℕ) : unitDegree C D lam i m t.pos s.pos (a + n) = D * C.d i * (2 * n +
      (∑ r with ¬((t.kappa r : ℕ) = 0 ↔ (s.kappa (crossingPerm m r) : ℕ) = 0), lam r i : ℕ)) -
        redPair C D lam (lo m) (hi m) := by
    have h4 := congrArg (Nat.cast : ℕ → ℤ) h1
    have h5 := congrArg (Nat.cast : ℕ → ℤ) h2
    rw [unitDegree]
    push_cast at h4 h5 ⊢
    linear_combination (D * C.d i : ℤ) * (h5 - h4)
  have h4 (n : ℕ) : Finset.Ico a (a + n) = (Finset.range n).map (addLeftEmbedding a) := by
    rw [Finset.range_eq_Ico, Finset.map_add_left_Ico, add_zero]
  simp only [← h3]
  rw [h4, Finset.filter_map, Finset.card_map]
  rfl

end FurtherTheory.Webster

end
