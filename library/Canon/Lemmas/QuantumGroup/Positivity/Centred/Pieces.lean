/-
Indecomposable pieces from centred families of operators.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Symmetry
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Indecomposables
import Mathlib.Data.Matrix.Basis

/-!
# Indecomposable pieces from centred families

A complete centred family of matrices of operators between the words of a weight, refining the
words and with symmetric centres, gives a basic family of pieces, one for each class of linked
members, by which every word is decomposed symmetrically.

## Main definitions and results

* `QuantumGroup.PositivityRoute.operatorMatrices`
* `QuantumGroup.PositivityRoute.HasCentredDecomposition`
* `QuantumGroup.PositivityRoute.exists_basicFamily`
* `QuantumGroup.PositivityRoute.nonempty_indecomposables`
-/

open Finset Matrix

namespace QuantumGroup.PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] {C : CartanDatum I}

/-- A word is determined by its places, so there are finitely many of a weight. -/
instance finite_word (ν : I → ℕ) : Finite (Word ν) := by
  refine Finite.of_injective (fun w => fun x : Fin (∑ i, ν i) => w.1[(x : ℕ)]?) fun w w' h => ?_
  have hlen : ∀ v : Word ν, v.1.length = ∑ i, ν i := fun v => length_word v
  refine Subtype.ext (List.ext_getElem ((hlen w).trans (hlen w').symm) fun n h1 h2 => ?_)
  have := congrFun h ⟨n, (hlen w) ▸ h1⟩
  simpa [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] using this

/-- The words of a weight, as a finite type; an instance only where it is declared one. -/
noncomputable abbrev fintype_word (ν : I → ℕ) : Fintype (Word ν) := Fintype.ofFinite _

attribute [local instance] fintype_word

/-- The matrices over the words whose entries are operators of degree `δ`. -/
def operatorMatrices (C : CartanDatum I) (ν : I → ℕ) (δ : ℤ) :
    Submodule ℝ (Matrix (Word ν) (Word ν) (Module.End ℝ (Pol ν))) where
  carrier := {f | ∀ i j, f i j ∈ gradedOperators C ν j i δ}
  add_mem' hf hg i j := add_mem (hf i j) (hg i j)
  zero_mem' _ _ := zero_mem _
  smul_mem' r _ hf i j := Submodule.smul_mem _ r (hf i j)

/-- A weight has a centred decomposition: a complete centred family of non-zero matrices of
operators refines the identities of the words and has symmetric centres over each of them. -/
def HasCentredDecomposition (C : CartanDatum I) (ν : I → ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (p : κ → Word ν) (z : κ → ℤ)
    (g : κ → Matrix (Word ν) (Word ν) (Module.End ℝ (Pol ν))),
    IsCentredFamily (operatorMatrices C ν) g z ∧ CompleteOrthogonalIdempotents g ∧
      (∀ k, g k ≠ 0) ∧ (∀ w, ∑ k with p k = w, g k = single w w 1) ∧
      HasSymmetricCentres (operatorMatrices C ν) g z p

variable {ν : I → ℕ}

/-- An operator between two words is a matrix with one entry. -/
theorem single_mem_operatorMatrices {δ : ℤ} {u v : Word ν} {f : Module.End ℝ (Pol ν)}
    (hf : f ∈ gradedOperators C ν u v δ) : single v u f ∈ operatorMatrices C ν δ := fun i j => by
  rw [Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact hf
  · exact zero_mem _

/-- The matrices of operators multiply by adding degrees. -/
theorem gradedMonoid_operatorMatrices (hC : ∀ i, C.pairing i i = 2) :
    SetLike.GradedMonoid (operatorMatrices C ν) where
  one_mem i j := by
    rw [Matrix.one_apply]
    split_ifs with h
    · subst h
      exact one_mem_gradedOperators C i
    · exact zero_mem _
  mul_mem M N f g hf hg i j := by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ => by
      rw [add_comm]
      exact mul_mem_gradedOperators C hC (hg k j) (hf i k)

/-- A matrix between two word idempotents is its one entry. -/
theorem eq_single_of_single_mul_mul {A n : Type*} [Semiring A] [Fintype n] [DecidableEq n]
    {M : Matrix n n A} {i j : n} (h : single i i 1 * M * single j j 1 = M) :
    M = single i j (M i j) := by
  conv_lhs => rw [← h]
  ext a b
  by_cases ha : i = a
  · subst ha
    by_cases hb : j = b
    · subst hb; simp
    · simp [hb, Matrix.mul_apply, Matrix.single_apply]
  · simp [ha, Matrix.mul_apply, Matrix.single_apply]

/-- A centred decomposition of a weight gives a basic family of pieces decomposing every word
symmetrically. -/
theorem exists_basicFamily (L : OperatorLaws C) (h : HasCentredDecomposition C ν) :
    ∃ (ι : Type) (P : ι → Piece (L.wordHoms ν)), IsBasicFamily (fun i => (P i).toSummand) ∧
      ∃ d : ∀ w, Decomposition (fun i => (P i).toSummand) (L.wordPiece w).toSummand,
        ∀ w i m, Nat.card {k // (d w).index k = i ∧ (d w).shift k = m} =
          Nat.card {k // (d w).index k = i ∧ (d w).shift k = -m} := by
  classical
  obtain ⟨κ, _, p, z, g, hg, hgc, hne, hsum, hsym⟩ := h
  have := gradedMonoid_operatorMatrices (ν := ν) L.pairing_self
  have hside : ∀ k, single (p k) (p k) 1 * g k = g k ∧ g k * single (p k) (p k) 1 = g k := fun k =>
    by
    rw [← hsum (p k), sum_mul, mul_sum]
    constructor <;>
    · rw [sum_eq_single k (fun b _ hb => hgc.ortho (by first | exact hb | exact Ne.symm hb))
        (fun hk => absurd (by simp) hk), (hgc.idem k).eq]
  let E : κ → Module.End ℝ (Pol ν) := fun k => g k (p k) (p k)
  have hgE : ∀ k, g k = single (p k) (p k) (E k) := fun k =>
    eq_single_of_single_mul_mul (by rw [(hside k).1, (hside k).2])
  have hfix : ∀ {k l : κ} {x}, g k * x * g l = x → x = single (p k) (p l) (x (p k) (p l)) :=
    fun {k l x} hx => eq_single_of_single_mul_mul (by
      rw [← hx, ← mul_assoc, ← mul_assoc, (hside k).1, mul_assoc _ (g l), (hside l).2])
  let R : Setoid κ :=
    { r := Linked (operatorMatrices C ν) g z
      iseqv :=
        ⟨fun k => ⟨g k, by simpa using hg.mem_zero k, by rw [(hg.idem k).eq, (hg.idem k).eq],
          hne k⟩, hg.linked_symm, hg.linked_trans⟩ }
  let P : κ → Piece (L.wordHoms ν) := fun k =>
    ⟨p k, -z k, E k, hg.mem_zero k (p k) (p k), by
      have := congrFun (congrFun (hg.idem k).eq (p k)) (p k)
      rw [hgE k, Matrix.single_mul_single_same, Matrix.single_apply_same,
        Matrix.single_apply_same] at this
      exact this⟩
  have corner_entry : ∀ {k l : κ} {x}, g l * x * g k = x →
      E l * x (p l) (p k) = x (p l) (p k) ∧ x (p l) (p k) * E k = x (p l) (p k) := by
    intro k l x hx
    have h1 : g l * x = x := by rw [← hx, ← mul_assoc, ← mul_assoc, (hg.idem l).eq]
    have h2 : x * g k = x := by rw [← hx, mul_assoc, (hg.idem k).eq]
    exact ⟨by
      conv_rhs => rw [← h1, hgE l, Matrix.single_mul_apply_same], by
      conv_rhs => rw [← h2, hgE k, Matrix.mul_single_apply_same]⟩
  have hcorner : ∀ {k l : κ} {N : ℤ} {f : Matrix Unit Unit (Module.End ℝ (Pol ν))},
      f ∈ (P k).toSummand.corner (P l).toSummand N →
        single (p l) (p k) (f () ()) ∈ operatorMatrices C ν (N + z l - z k) ∧
          g l * single (p l) (p k) (f () ()) * g k = single (p l) (p k) (f () ()) := by
    intro k l N f hf
    obtain ⟨h1, h2, h3⟩ := Piece.mem_corner_iff.1 hf
    refine ⟨single_mem_operatorMatrices (GradedHoms.mem_of_eq _ h1 (by ring)), ?_⟩
    rw [hgE l, hgE k, Matrix.single_mul_single_same, Matrix.single_mul_single_same, h2, h3]
  have hentry : ∀ {k l : κ} {δ : ℤ} {x}, x ∈ operatorMatrices C ν δ → g l * x * g k = x →
      Piece.toMatrix (x (p l) (p k)) ∈ (P k).toSummand.corner (P l).toSummand (δ + z k - z l) := by
    intro k l δ x hx hxfix
    obtain ⟨h2, h3⟩ := corner_entry hxfix
    exact Piece.toMatrix_mem_corner_iff.2 ⟨GradedHoms.mem_of_eq _ (hx _ _) (by ring), h2, h3⟩
  have hsingle0 : ∀ {i j : Word ν} {a : Module.End ℝ (Pol ν)}, single i j a = 0 → a = 0 :=
    fun {i j a} h0 => by simpa using congrArg (fun M => M i j) h0
  refine ⟨Quotient R, fun c => P c.out, ⟨fun c c' N hN f hf => ?_, fun c c' f hf hf0 => ?_,
    fun c f hf hf0 => ?_, fun c h0 => ?_⟩, ?_⟩
  · obtain ⟨hmem, hx⟩ := hcorner hf
    have h0 := hg.eq_zero c'.out c.out _ (by omega) _ hmem
    rw [hx] at h0
    ext1 i j
    exact hsingle0 h0
  · obtain ⟨hmem, hx⟩ := hcorner hf
    refine (Quotient.out_equiv_out.1 ?_).symm
    exact ⟨_, by simpa using hmem, hx, fun h0 => hf0 (by
      ext1 i j; exact hsingle0 h0)⟩
  · obtain ⟨hmem, hx⟩ := hcorner hf
    obtain ⟨y, hy, hyfix, -, hyx⟩ := hg.exists_inverse _ _ _ (by simpa using hmem) hx
      fun h0 => hf0 (by ext1 i j; exact hsingle0 h0)
    refine ⟨Piece.toMatrix (y _ _), by simpa using hentry hy hyfix, ?_⟩
    ext1 i j
    have := congrFun (congrFun hyx (p c.out)) (p c.out)
    rw [hfix hyfix, Matrix.single_mul_single_same, Matrix.single_apply_same] at this
    rw [Piece.mul_apply]
    exact this
  · refine hne c.out ?_
    rw [hgE]
    exact (congrArg (single _ _) (congrFun (congrFun h0 ()) ())).trans (Matrix.single_zero _ _)
  · have hrep : ∀ k : κ, ∃ u ∈ operatorMatrices C ν (z k - z (Quotient.mk R k).out),
        ∃ v ∈ operatorMatrices C ν (z (Quotient.mk R k).out - z k),
          g k * u * g (Quotient.mk R k).out = u ∧ g (Quotient.mk R k).out * v * g k = v ∧
            u * v = g k ∧ v * u = g (Quotient.mk R k).out := fun k => by
      obtain ⟨u, hu, hufix, hu0⟩ := hg.linked_symm (Quotient.mk_out (s := R) k)
      obtain ⟨v, hv, hvfix, huv, hvu⟩ := hg.exists_inverse _ _ u hu hufix hu0
      exact ⟨u, hu, v, hv, hufix, hvfix, huv, hvu⟩
    choose u hu v hv hufix hvfix huv hvu using hrep
    let d : ∀ w, Decomposition (fun c : Quotient R => (P c.out).toSummand)
        (L.wordPiece w).toSummand := fun w =>
      { Index := {k // p k = w}
        index := fun k => Quotient.mk R k.1
        shift := fun k => z k.1
        incl := fun k => Piece.toMatrix (u k.1 w (p (Quotient.mk R k.1).out))
        proj := fun k => Piece.toMatrix (v k.1 (p (Quotient.mk R k.1).out) w)
        incl_mem := fun k => by
          obtain ⟨k, rfl⟩ := k
          exact Piece.toMatrix_mem_corner_iff.2 ⟨GradedHoms.mem_of_eq _ (hu k _ _) (by ring),
            one_mul _, (corner_entry (hufix k)).2⟩
        proj_mem := fun k => by
          obtain ⟨k, rfl⟩ := k
          exact Piece.toMatrix_mem_corner_iff.2 ⟨GradedHoms.mem_of_eq _ (hv k _ _) (by ring),
            (corner_entry (hvfix k)).1, mul_one _⟩
        proj_mul_incl_self := fun k => by
          obtain ⟨k, rfl⟩ := k
          rw [Piece.toMatrix_mul]
          refine congrArg Piece.toMatrix ?_
          have h1 := congrFun (congrFun (hvu k) (p (Quotient.mk R k).out)) (p (Quotient.mk R k).out)
          rwa [hfix (hvfix k), hfix (hufix k), Matrix.single_mul_single_same,
            Matrix.single_apply_same] at h1
        proj_mul_incl := fun k l hkl => by
          obtain ⟨k, rfl⟩ := k
          obtain ⟨l, hl⟩ := l
          rw [Piece.toMatrix_mul]
          have h0 : v k * u l = 0 := by
            rw [← hvfix k, ← hufix l]
            simp only [mul_assoc]
            rw [← mul_assoc (g k) (g l), hgc.ortho fun h' => hkl (Subtype.ext h'), zero_mul,
              mul_zero, mul_zero]
          have h1 := congrFun (congrFun h0 (p (Quotient.mk R k).out)) (p (Quotient.mk R l).out)
          rw [hfix (hvfix k), hfix (hufix l), hl, Matrix.single_mul_single_same,
            Matrix.single_apply_same] at h1
          ext1 i j
          exact h1
        sum_incl_mul_proj := by
          simp only [Piece.toMatrix_mul]
          ext1 i j
          change (∑ c : {k // p k = w}, Piece.toMatrix _) i j = (1 : Module.End ℝ (Pol ν))
          have h1 := congrFun (congrFun (hsum w) w) w
          rw [Matrix.single_apply_same, Matrix.sum_apply] at h1
          refine Eq.trans ?_ h1
          rw [Matrix.sum_apply]
          simp only [Matrix.of_apply]
          rw [← sum_subtype (univ.filter fun k => p k = w) (by simp)
            fun k => u k w (p (Quotient.mk R k).out) * v k (p (Quotient.mk R k).out) w]
          refine sum_congr rfl fun k hk => ?_
          obtain rfl := (mem_filter.1 hk).2
          conv_rhs => rw [← huv k, hfix (hufix k), hfix (hvfix k), Matrix.single_mul_single_same,
            Matrix.single_apply_same] }
    refine ⟨d, fun w c m => ?_⟩
    have hcard : ∀ s, Nat.card {k // (d w).index k = c ∧ (d w).shift k = s} =
        Nat.card {k // p k = w ∧ z k = s ∧ Linked (operatorMatrices C ν) g z k c.out} := fun s =>
      Nat.card_congr
        { toFun := fun k => ⟨k.1.1, k.1.2, k.2.2,
            Quotient.exact (s := R) (k.2.1.trans (Quotient.out_eq c).symm)⟩
          invFun := fun k => ⟨⟨k.1, k.2.1⟩,
            (Quotient.sound (s := R) k.2.2.2).trans (Quotient.out_eq c), k.2.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard, hcard]
    exact hsym w c.out m

/-- Centred decompositions of all weights give indecomposable pieces. -/
theorem nonempty_indecomposables (L : OperatorLaws C)
    (h : ∀ ν, HasCentredDecomposition C ν) : Nonempty (Indecomposables L) := by
  choose ι P hP d hd using fun ν => exists_basicFamily L (h ν)
  exact ⟨⟨ι, P, hP, d, hd⟩⟩

end QuantumGroup.PositivityRoute
