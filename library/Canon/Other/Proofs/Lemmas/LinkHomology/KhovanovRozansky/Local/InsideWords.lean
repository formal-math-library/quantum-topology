import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ElementaryMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Linearity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TangleChain
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.Operators

/-!
# Words in the operators of a tangle inside a marked diagram

Exterior multiplication by the rows of a tangle inside a marked diagram, the maps that make its
crossings wide and multiplication by its polynomials generate from the empty chain the chains of
the tangle. A word in them read in two diagrams with the same tangle inside gives a pair of
operators, which a map linear over that tangle carries to one another up to sign.

## Main definitions

* `Marking.vacuum`: the empty chain;
* `Marking.HasParities`: all row sets and all resolutions of a chain have given parities;
* `TangleEmbedding.InsideWord`: a word read in two diagrams;
* `TangleEmbedding.Intertwines`: a map carries one tangle's operators along.

## Main results

* `Marking.induction_single`, `Marking.sum_single`;
* `TangleEmbedding.rowUp_extend`, `TangleEmbedding.wideUp_extend`;
* `TangleEmbedding.InsideWord.apply_vacuum`, `TangleEmbedding.exists_insideWord`;
* `TangleEmbedding.InsideWord.map_apply`, `TangleEmbedding.InsideWord.comm`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open MvPolynomial Outside

namespace Marking

variable {b : ℕ} {T : VirtualTangleDiagram b} (ν : Marking T)

/-- The chain `1` on no row in the resolution without wide edges. -/
def vacuum : ν.StateChain :=
  Pi.single ∅ (Pi.single ∅ 1)

lemma vacuum_apply (t : Finset (Fin T.numCrossings)) (S : Finset (Fin ν.numRows)) :
    ν.vacuum t S = if t = ∅ ∧ S = ∅ then 1 else 0 := by
  classical
  rw [vacuum]
  by_cases ht : t = ∅
  · subst ht
    by_cases hS : S = ∅ <;> simp [hS]
  · simp [ht]

/-- Exterior multiplication by a row on the chains of a tangle. -/
def stateRowUp (r : Fin ν.numRows) (w : ν.StateChain) : ν.StateChain :=
  fun t => koszulTerm (R := ν.Ring) (Pi.single r 1) 0 r (w t)

/-- The map that makes a crossing wide on the chains of a tangle, with the sign of the cube. -/
def stateWideUp (x : Fin T.numCrossings) (w : ν.StateChain) : ν.StateChain :=
  fun t => if x ∈ t then (koszulSign t x : ν.Ring) • w (symmDiff t {x}) else 0

/-- All row sets of a chain have parity `a`, all its resolutions parity `c`. -/
def HasParities (a c : ZMod 2) (w : ν.StateChain) : Prop :=
  ∀ t S, w t S ≠ 0 → (S.card : ZMod 2) = a ∧ (t.card : ZMod 2) = c

variable {ν}

lemma card_symmDiff_singleton {m : ℕ} {s : Finset (Fin m)} {i : Fin m} (h : i ∈ s) :
    (s.card : ZMod 2) = ((symmDiff s {i}).card : ZMod 2) + 1 := by
  have e : symmDiff s {i} = s.erase i := by
    ext j
    by_cases hj : j = i <;> simp [Finset.mem_symmDiff, hj, h]
  rw [e, ← Finset.card_erase_add_one h, Nat.cast_add, Nat.cast_one]

lemma HasParities.stateRowUp {a c : ZMod 2} {w : ν.StateChain} (hw : ν.HasParities a c w)
    (r : Fin ν.numRows) : ν.HasParities (a + 1) c (ν.stateRowUp r w) := by
  intro t S h
  by_cases hr : r ∈ S
  · obtain ⟨h₁, h₂⟩ := hw t (symmDiff S {r})
      (fun e => h (by simp [Marking.stateRowUp, koszulTerm, hr, e]))
    exact ⟨by rw [card_symmDiff_singleton hr, h₁], h₂⟩
  · exact absurd (by simp [Marking.stateRowUp, koszulTerm, hr]) h

lemma HasParities.stateWideUp {a c : ZMod 2} {w : ν.StateChain} (hw : ν.HasParities a c w)
    (x : Fin T.numCrossings) : ν.HasParities a (c + 1) (ν.stateWideUp x w) := by
  intro t S h
  by_cases hx : x ∈ t
  · obtain ⟨h₁, h₂⟩ := hw (symmDiff t {x}) S
      (fun e => h (by simp [Marking.stateWideUp, hx, e]))
    exact ⟨h₁, by rw [card_symmDiff_singleton hx, h₂]⟩
  · exact absurd (by simp [Marking.stateWideUp, hx]) h

lemma sum_single (w : ν.StateChain) :
    ∑ t, ∑ S, Pi.single t (Pi.single S (w t S)) = w := by
  classical
  symm
  refine (Finset.univ_sum_single w).symm.trans (Finset.sum_congr rfl fun t _ => ?_)
  refine (congrArg (Pi.single t) (Finset.univ_sum_single (w t)).symm).trans ?_
  exact map_sum (AddMonoidHom.single (fun _ => Finset (Fin ν.numRows) → ν.Ring) t) _ _

/-- What holds of the empty chain and is kept by polynomials and by the operators of the rows and
crossings holds of each chain supported at one row set of one resolution. -/
theorem induction_single {motive : ZMod 2 → ZMod 2 → ν.StateChain → Prop}
    (vac : motive 0 0 ν.vacuum) (scale : ∀ (P : ν.Ring) a c w, motive a c w → motive a c (P • w))
    (row : ∀ r a c w, motive a c w → motive (a + 1) c (ν.stateRowUp r w))
    (wide : ∀ x a c w, motive a c w → motive a (c + 1) (ν.stateWideUp x w))
    (t : Finset (Fin T.numCrossings)) (S : Finset (Fin ν.numRows)) (P : ν.Ring) :
    motive (S.card : ZMod 2) (t.card : ZMod 2) (Pi.single t (Pi.single S P)) := by
  classical
  induction t using Finset.induction_on generalizing S P with
  | empty =>
    induction S using Finset.induction_on generalizing P with
    | empty =>
      rw [show (Pi.single ∅ (Pi.single ∅ P) : ν.StateChain) = P • ν.vacuum by
        funext t S
        by_cases ht : t = ∅ <;> by_cases hS : S = ∅ <;>
          simp [vacuum_apply, ht, hS, Pi.single_eq_of_ne], Finset.card_empty, Finset.card_empty,
        Nat.cast_zero]
      exact scale _ _ _ _ vac
    | @insert r S hr ih =>
      rw [Finset.card_insert_of_notMem hr, Nat.cast_add, Nat.cast_one,
        show (Pi.single ∅ (Pi.single (insert r S) P) : ν.StateChain) = ν.stateRowUp r
          (Pi.single ∅ (Pi.single S (koszulSign (insert r S) r * P))) by
        funext t U
        simp only [Marking.stateRowUp]
        by_cases ht : t = ∅
        · subst ht
          have he : symmDiff (insert r S) {r} = S := by
            ext i
            by_cases hi : i = r <;> simp [Finset.mem_symmDiff, hi, hr]
          by_cases hU : U = insert r S
          · subst hU
            simp [koszulTerm, he, ← mul_assoc, koszulSign_mul_self]
          · by_cases hrU : r ∈ U
            · have : symmDiff U {r} ≠ S := fun e => hU (by
                rw [← e]
                ext i
                by_cases hi : i = r <;> simp [Finset.mem_symmDiff, hi, hrU])
              simp [koszulTerm, Pi.single_eq_of_ne hU, Pi.single_eq_of_ne this]
            · simp [koszulTerm, Pi.single_eq_of_ne hU, hrU]
        · simp [Pi.single_eq_of_ne ht, koszulTerm]]
      exact row _ _ _ _ (ih _)
  | @insert x t hx ih =>
    rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one,
      show (Pi.single (insert x t) (Pi.single S P) : ν.StateChain) = ν.stateWideUp x
        (Pi.single t (Pi.single S (koszulSign (insert x t) x * P))) by
      funext u
      simp only [Marking.stateWideUp]
      by_cases hu : u = insert x t
      · subst hu
        have he : symmDiff (insert x t) {x} = t := by
          ext i
          by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, hx]
        rw [if_pos (Finset.mem_insert_self x t), he, Pi.single_eq_same, Pi.single_eq_same,
          ← Pi.single_smul', smul_eq_mul, ← mul_assoc, koszulSign_mul_self, one_mul]
      · rw [Pi.single_eq_of_ne hu]
        split
        · next hxu =>
          have : symmDiff u {x} ≠ t := fun e => hu (by
            rw [← e]
            ext i
            by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, hxu])
          rw [Pi.single_eq_of_ne this, smul_zero]
        · rfl]
    exact wide _ _ _ _ (ih _ _)

end Marking

namespace TangleEmbedding

variable {D D' : LinkDiagram} {b : ℕ} {T : VirtualTangleDiagram b} {μ : LinkMarking D}
  {μ' : LinkMarking D'} {ν : Marking T} (ι : TangleEmbedding μ ν) (ι' : TangleEmbedding μ' ν)

/-- The empty chain of a tangle is that of the diagram. -/
lemma extend_vacuum : ι.extend ν.vacuum = μ.baseChain := by
  classical
  funext s S
  by_cases h : ∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s
  · obtain ⟨t, rfl⟩ := h
    rw [ι.extend_apply_map, Pi.smul_apply, LinkMarking.baseChain_apply]
    by_cases hS : ∃ S' : Finset (Fin ν.numRows), S'.map ι.row = S
    · obtain ⟨S', rfl⟩ := hS
      rw [pushChain_apply_map, Marking.vacuum_apply]
      by_cases ht : t = ∅ ∧ S' = ∅
      · obtain ⟨rfl, rfl⟩ := ht
        simp [embeddingSign]
      · rw [if_neg ht, if_neg]
        · simp
        · simpa [Finset.map_eq_empty] using ht
    · push Not at hS
      rw [pushChain_apply_of_forall_ne _ _ _ hS, if_neg, smul_zero]
      exact fun he => hS ∅ (by simp [he.2])
  · push Not at h
    rw [ι.extend_apply_of_forall_ne _ h, LinkMarking.baseChain_apply, if_neg]
    · rfl
    · exact fun he => h ∅ (by simp [he.1])

/-- Exterior multiplication by a row of the tangle. -/
lemma rowUp_extend (r : Fin ν.numRows) (w : ν.StateChain) :
    μ.rowUp (ι.row r) (ι.extend w) = ι.extend (ν.stateRowUp r w) := by
  funext s
  rw [LinkMarking.rowUp_apply_eq_koszulTerm]
  by_cases h : ∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s
  · obtain ⟨t, rfl⟩ := h
    rw [ι.extend_apply_map, ι.extend_apply_map, map_smul,
      koszulTerm_pushChain ι.eval ι.row (a := Pi.single r 1) (b := 0) (by simp) (by simp)]
    rfl
  · push Not at h
    rw [ι.extend_apply_of_forall_ne _ h, ι.extend_apply_of_forall_ne _ h, map_zero]

/-- The map that makes a crossing of the tangle wide. -/
lemma wideUp_extend (x : Fin T.numCrossings) (w : ν.StateChain) :
    μ.wideUp (ι.crossing x) (ι.extend w) = ι.extend (ν.stateWideUp x w) := by
  funext s
  rw [LinkMarking.wideUp_apply]
  by_cases h : ∃ t : Finset (Fin T.numCrossings), t.map ι.crossing = s
  · obtain ⟨t, rfl⟩ := h
    rw [ι.extend_apply_map, Marking.stateWideUp, symmDiff_map_embedding, ι.extend_apply_map]
    by_cases hx : x ∈ t
    · rw [if_pos ((Finset.mem_map' _).2 hx), if_pos hx, map_smulₛₗ]
      funext S
      have h₁ : (embeddingSign ι.crossing t : μ.Ring) * koszulSign t x =
          koszulSign (t.map ι.crossing) (ι.crossing x) *
            embeddingSign ι.crossing (symmDiff t {x}) :=
        (embeddingSign_symmDiff ι.crossing t x).symm
      simp only [Pi.smul_apply, smul_eq_mul, map_koszulSign]
      simp only [Algebra.smul_def, map_koszulSign]
      linear_combination (-(pushChain ι.eval ι.row (w (symmDiff t {x})) S)) * h₁
    · rw [if_neg (mt (Finset.mem_map' _).1 hx), if_neg hx, map_zero, smul_zero]
  · push Not at h
    rw [ι.extend_apply_of_forall_ne _ h]
    split
    · rw [ι.extend_apply_of_forall_ne (s := symmDiff s _) _ fun t ht => h (symmDiff t {x})
        ((symmDiff_map_embedding _ _ _).symm.trans (by rw [ht, symmDiff_symmDiff_cancel_right])),
        smul_zero]
    · rfl

/-- A word of row parity `a` and crossing parity `c` in the operators of a tangle inside two
diagrams, with its chain of the tangle and its two operators. -/
inductive InsideWord : ZMod 2 → ZMod 2 → ν.StateChain → (μ.Chain →ₗ[ℚ] μ.Chain) →
    (μ'.Chain →ₗ[ℚ] μ'.Chain) → Prop
  | zero (a c : ZMod 2) : InsideWord a c 0 0 0
  | one : InsideWord 0 0 ν.vacuum LinearMap.id LinearMap.id
  | add {a c w w' A A' B B'} : InsideWord a c w A A' → InsideWord a c w' B B' →
      InsideWord a c (w + w') (A + B) (A' + B')
  | scale (P : ν.Ring) {a c w A A'} : InsideWord a c w A A' →
      InsideWord a c (P • w) (DistribSMul.toLinearMap ℚ μ.Chain (ι.eval P) ∘ₗ A)
        (DistribSMul.toLinearMap ℚ μ'.Chain (ι'.eval P) ∘ₗ A')
  | row (r : Fin ν.numRows) {a c w A A'} : InsideWord a c w A A' →
      InsideWord (a + 1) c (ν.stateRowUp r w) (μ.rowUp (ι.row r) ∘ₗ A)
        (μ'.rowUp (ι'.row r) ∘ₗ A')
  | wide (x : Fin T.numCrossings) {a c w A A'} : InsideWord a c w A A' →
      InsideWord a (c + 1) (ν.stateWideUp x w) (μ.wideUp (ι.crossing x) ∘ₗ A)
        (μ'.wideUp (ι'.crossing x) ∘ₗ A')

/-- The map carries the operators of a tangle in one diagram to those of the same tangle in the
other, with the sign of `p` at its rows and of `k` at its crossings. -/
def Intertwines (p k : ZMod 2) (f : μ.Chain →ₗ[ℚ] μ'.Chain) : Prop :=
  (∀ P v, f (ι.eval P • v) = ι'.eval P • f v) ∧
  (∀ r v, f (μ.rowUp (ι.row r) v) = (-1 : ℚ) ^ p.val • μ'.rowUp (ι'.row r) (f v)) ∧
  ∀ x v, f (μ.wideUp (ι.crossing x) v) = (-1 : ℚ) ^ k.val • μ'.wideUp (ι'.crossing x) (f v)

variable {ι ι'} {a c : ZMod 2} {w : ν.StateChain} {A : μ.Chain →ₗ[ℚ] μ.Chain}
  {A' : μ'.Chain →ₗ[ℚ] μ'.Chain}

/-- A word gives its chain from the empty one. -/
theorem InsideWord.apply_vacuum (h : InsideWord ι ι' a c w A A') :
    A μ.baseChain = ι.extend w ∧ A' μ'.baseChain = ι'.extend w := by
  induction h with
  | zero => exact ⟨(map_zero ι.extend).symm, (map_zero ι'.extend).symm⟩
  | one => exact ⟨(ι.extend_vacuum).symm, (ι'.extend_vacuum).symm⟩
  | add _ _ ih ih' =>
    exact ⟨(congrArg₂ (· + ·) ih.1 ih'.1).trans (map_add ι.extend _ _).symm,
      (congrArg₂ (· + ·) ih.2 ih'.2).trans (map_add ι'.extend _ _).symm⟩
  | scale P _ ih =>
    exact ⟨(congrArg (ι.eval P • ·) ih.1).trans (ι.extend_smul P _).symm,
      (congrArg (ι'.eval P • ·) ih.2).trans (ι'.extend_smul P _).symm⟩
  | row r _ ih =>
    exact ⟨(congrArg (μ.rowUp (ι.row r)) ih.1).trans (ι.rowUp_extend r _),
      (congrArg (μ'.rowUp (ι'.row r)) ih.2).trans (ι'.rowUp_extend r _)⟩
  | wide x _ ih =>
    exact ⟨(congrArg (μ.wideUp (ι.crossing x)) ih.1).trans (ι.wideUp_extend x _),
      (congrArg (μ'.wideUp (ι'.crossing x)) ih.2).trans (ι'.wideUp_extend x _)⟩

/-- A word read in the two diagrams in the other order. -/
theorem InsideWord.swap (h : InsideWord ι ι' a c w A A') : InsideWord ι' ι a c w A' A := by
  induction h with
  | zero => exact .zero _ _
  | one => exact .one
  | add _ _ ih ih' => exact ih.add ih'
  | scale P _ ih => exact ih.scale P
  | row r _ ih => exact ih.row r
  | wide x _ ih => exact ih.wide x

/-- The chain of a word has the parities of the word. -/
theorem InsideWord.hasParities (h : InsideWord ι ι' a c w A A') : ν.HasParities a c w := by
  induction h with
  | zero => exact fun t S h => absurd rfl h
  | one =>
    intro t S h
    rw [Marking.vacuum_apply] at h
    obtain ⟨⟨rfl, rfl⟩, -⟩ := (ite_ne_right_iff.1 h)
    simp
  | @add a c w w' A A' B B' _ _ ih ih' =>
    intro t S h
    by_cases h₁ : w t S = 0
    · exact ih' t S fun h₂ => h (by simp [h₁, h₂])
    · exact ih t S h₁
  | @scale P a c w A A' _ ih =>
    exact fun t S h => ih t S fun e => h (by simp [e])
  | row r _ ih => exact ih.stateRowUp r
  | wide x _ ih => exact ih.stateWideUp x

variable (ι ι') in
/-- A chain of the tangle with all row sets and all resolutions of one parity is the chain of a
word of these parities. -/
theorem exists_insideWord (w : ν.StateChain) (hw : ν.HasParities a c w) :
    ∃ A A', InsideWord ι ι' a c w A A' := by
  classical
  rw [← Marking.sum_single w]
  have hclosed : ∀ u v : ν.StateChain, (∃ A A', InsideWord ι ι' a c u A A') →
      (∃ A A', InsideWord ι ι' a c v A A') → ∃ A A', InsideWord ι ι' a c (u + v) A A' :=
    fun _ _ ⟨A, A', h⟩ ⟨B, B', h'⟩ => ⟨_, _, h.add h'⟩
  refine Finset.sum_induction _ (fun v : ν.StateChain => ∃ A A', InsideWord ι ι' a c v A A')
    hclosed ⟨0, 0, .zero a c⟩ fun t _ =>
      Finset.sum_induction _ (fun v : ν.StateChain => ∃ A A', InsideWord ι ι' a c v A A')
        hclosed ⟨0, 0, .zero a c⟩ fun S _ => ?_
  by_cases hne : w t S = 0
  · rw [hne, Pi.single_zero, Pi.single_zero]
    exact ⟨0, 0, .zero a c⟩
  · obtain ⟨rfl, rfl⟩ := hw t S hne
    exact Marking.induction_single
      (motive := fun a c v => ∃ A A', InsideWord ι ι' a c v A A') ⟨_, _, .one⟩
      (fun P _ _ _ ⟨_, _, h⟩ => ⟨_, _, h.scale P⟩) (fun r _ _ _ ⟨_, _, h⟩ => ⟨_, _, h.row r⟩)
      (fun x _ _ _ ⟨_, _, h⟩ => ⟨_, _, h.wide x⟩) t S _

/-- A map that commutes up to sign with the operators of the tangle carries a word to itself read
in the other diagram, up to sign. -/
theorem InsideWord.map_apply (h : InsideWord ι ι' a c w A A') {p k : ZMod 2}
    {f : μ.Chain →ₗ[ℚ] μ'.Chain} (hf : Intertwines ι ι' p k f)
    (v : μ.Chain) : f (A v) = (-1 : ℚ) ^ (a * p + c * k).val • A' (f v) := by
  obtain ⟨hmark, hrow, hwide⟩ := hf
  induction h generalizing v with
  | zero => simp
  | one => simp
  | add _ _ ih ih' => simp [ih, ih', smul_add]
  | scale P _ ih =>
    simp only [LinearMap.comp_apply, DistribSMul.toLinearMap_apply, hmark, ih]
    exact smul_comm _ _ _
  | @row r a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, hrow, ih, map_smul, smul_smul]
    congr 1
    rw [show (a + 1) * p + c * k = a * p + c * k + p by ring]
    exact (neg_one_pow_val_add _ _).symm
  | @wide x a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, hwide, ih, map_smul, smul_smul]
    congr 1
    rw [show a * p + (c + 1) * k = a * p + c * k + k by ring]
    exact (neg_one_pow_val_add _ _).symm

/-- The rows raise in any two orders alike, up to sign. -/
lemma rowUp_comm (i j : Fin μ.numRows) (v : μ.Chain) :
    μ.rowUp i (μ.rowUp j v) = (-1 : ℚ) • μ.rowUp j (μ.rowUp i v) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [← LinearMap.comp_apply, μ.rowUp_rowUp]
    simp
  · exact (μ.skew_rows hij).1.apply v

/-- The crossings become wide in any two orders alike, up to sign. -/
lemma wideUp_comm (i j : Fin D.numCrossings) (v : μ.Chain) :
    μ.wideUp i (μ.wideUp j v) = (-1 : ℚ) • μ.wideUp j (μ.wideUp i v) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [← LinearMap.comp_apply, μ.wideUp_wideUp]
    simp
  · exact (μ.skew_crossings hij).1.apply v

/-- Making a crossing wide commutes with exterior multiplication by a row. -/
lemma wideUp_rowUp_comm (i : Fin D.numCrossings) (r : Fin μ.numRows) (v : μ.Chain) :
    μ.wideUp i (μ.rowUp r v) = μ.rowUp r (μ.wideUp i v) := by
  rw [(μ.skew_row_crossing r i).1.apply v, one_smul]

variable {A₂ : μ.Chain →ₗ[ℚ] μ.Chain}

/-- A word commutes with exterior multiplication by any row up to the sign of its parity. -/
theorem InsideWord.apply_rowUp (h : InsideWord ι ι' a c w A A') (j : Fin μ.numRows) (v : μ.Chain) :
    A (μ.rowUp j v) = (-1 : ℚ) ^ a.val • μ.rowUp j (A v) := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | add _ _ ih ih' => simp [ih, ih', smul_add]
  | scale P _ ih =>
    simp only [LinearMap.comp_apply, ih, DistribSMul.toLinearMap_apply]
    rw [smul_comm (ι.eval P)]
    congr 1
    exact (((μ.skew_smul_row (ι.eval P) j).1.apply _).trans (one_smul _ _)).symm
  | @row r a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, ih, map_smul, rowUp_comm (ι.row r) j, smul_smul]
    congr 1
    exact (mul_comm _ _).trans (neg_one_pow_val_add _ 1).symm
  | @wide x a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, ih, map_smul, wideUp_rowUp_comm]

/-- A word commutes with making any crossing wide up to the sign of its parity. -/
theorem InsideWord.apply_wideUp (h : InsideWord ι ι' a c w A A') (j : Fin D.numCrossings)
    (v : μ.Chain) : A (μ.wideUp j v) = (-1 : ℚ) ^ c.val • μ.wideUp j (A v) := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | add _ _ ih ih' => simp [ih, ih', smul_add]
  | scale P _ ih =>
    simp only [LinearMap.comp_apply, ih, DistribSMul.toLinearMap_apply]
    rw [smul_comm (ι.eval P)]
    congr 1
    exact (((μ.skew_smul_crossing (ι.eval P) j).1.apply _).trans (one_smul _ _)).symm
  | @row r a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, ih, map_smul, ← wideUp_rowUp_comm]
  | @wide x a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, ih, map_smul, wideUp_comm (ι.crossing x) j,
      smul_smul]
    congr 1
    exact (mul_comm _ _).trans (neg_one_pow_val_add _ 1).symm

/-- A word commutes with multiplication by any polynomial. -/
theorem InsideWord.apply_smul (h : InsideWord ι ι' a c w A A') (P : μ.Ring) (v : μ.Chain) :
    A (P • v) = P • A v := by
  induction h generalizing v with
  | zero => simp
  | one => simp
  | add _ _ ih ih' => simp [ih, ih', smul_add]
  | scale Q _ ih =>
    simp only [LinearMap.comp_apply, ih, DistribSMul.toLinearMap_apply]
    exact smul_comm _ _ _
  | @row r a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, ih]
    exact ((μ.skew_smul_row P (ι.row r)).1.apply _).trans (one_smul _ _)
  | @wide x a c w A A' _ ih =>
    simp only [LinearMap.comp_apply, ih]
    exact ((μ.skew_smul_crossing P (ι.crossing x)).1.apply _).trans (one_smul _ _)

variable {D₂ : LinkDiagram} {b₂ : ℕ} {T₂ : VirtualTangleDiagram b₂} {μ₂ : LinkMarking D₂}
  {ν₂ : Marking T₂} {κ : TangleEmbedding μ ν₂} {κ' : TangleEmbedding μ₂ ν₂} {a₂ c₂ : ZMod 2}
  {w₂ : ν₂.StateChain} {B : μ.Chain →ₗ[ℚ] μ.Chain} {B' : μ₂.Chain →ₗ[ℚ] μ₂.Chain}

/-- Two words in one diagram commute up to the sign of their parities. -/
theorem InsideWord.comm (h : InsideWord ι ι' a c w A A') (h₂ : InsideWord κ κ' a₂ c₂ w₂ B B')
    (v : μ.Chain) : A (B v) = (-1 : ℚ) ^ (a * a₂ + c * c₂).val • B (A v) := by
  induction h₂ generalizing v with
  | zero => simp
  | one => simp
  | add _ _ ih ih' => simp [ih, ih', smul_add]
  | scale P _ ih =>
    simp only [LinearMap.comp_apply, DistribSMul.toLinearMap_apply, h.apply_smul, ih]
    exact smul_comm _ _ _
  | @row r a' c' w' B B' _ ih =>
    simp only [LinearMap.comp_apply, h.apply_rowUp, ih, map_smul, smul_smul]
    congr 1
    rw [show a * (a' + 1) + c * c' = a * a' + c * c' + a by ring]
    exact (neg_one_pow_val_add _ _).symm
  | @wide x a' c' w' B B' _ ih =>
    simp only [LinearMap.comp_apply, h.apply_wideUp, ih, map_smul, smul_smul]
    congr 1
    rw [show a * a' + c * (c' + 1) = a * a' + c * c' + c by ring]
    exact (neg_one_pow_val_add _ _).symm

end TangleEmbedding

end Canon.LinkHomology.KhovanovRozansky

end
