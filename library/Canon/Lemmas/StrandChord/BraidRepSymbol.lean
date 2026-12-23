/-
The braid representation of an associator on marked braid words: the alternating sums over the
resolutions and their terms of lowest degree.
-/
import Canon.Lemmas.StrandChord.BraidRep
import Canon.Lemmas.Braid.MarkedWordSum
import Canon.Lemmas.Braid.Dehornoy.SigmaWord

/-!
# The braid representation of an associator on marked braid words

The braid representation `StrandChord.braidRep` of an associator `Φ` sends a braid word to an
element of the completed algebra of chord diagrams on the strands, built letter by letter: a
first letter `(i, b)` multiplies by `Φ_i⁻¹ * R_i^{±1} * s_i(Φ_i)` the image of the element of the
rest of the word under the transposition `s_i` of the strands `i` and `i + 1`
(`StrandChord.BraidRep.val_left_braidRep_mk_cons`).  The factors of a generator and of its
inverse differ by the chord that joins the strands `i` and `i + 1` plus terms of higher degree
(`StrandChord.BraidRep.letter_sub_letter`).  Hence the alternating sum of the representation
over the resolutions of a marked word with `k` marks has terms in degrees `≥ k` only
(`StrandChord.BraidRep.altSum_braidRep_mem_degreeGE`), and its term of degree `k` is the class
of the chord diagram of the marks on the strands of the word
(`StrandChord.BraidRep.component_altSum_braidRep`, `StrandChord.BraidRep.chordClass_eq`): the
chord of a mark joins the two strands that its letter exchanges
(`Braid.MarkedWord.markChord`, `Braid.MarkedWord.strandDiagram`).  This term does not depend on
the associator.
-/

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The term of degree `m + n` of a product of an element with terms in degrees `≥ m` and one
with terms in degrees `≥ n` is the product of their terms of degrees `m` and `n`. -/
private theorem component_add_mul {m n : ℕ} {x y : GradedCompletion 𝒜}
    (hx : x ∈ degreeGE 𝒜 m) (hy : y ∈ degreeGE 𝒜 n) :
    component 𝒜 (m + n) (x * y) = component 𝒜 m x * component 𝒜 n y := by
  rw [mem_degreeGE] at hx hy
  rw [component_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨p, q⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp
    by_cases h : p < m
    · rw [hx _ h, zero_mul]
    · have hq : q < n := by
        by_contra hq
        exact hne (Prod.ext (by dsimp only at hp ⊢; omega) (by dsimp only at hp ⊢; omega))
      rw [hy _ hq, mul_zero]
  · intro h
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : (m, n).1 + (m, n).2 = m + n)) h

/-- Multiplying an element with terms in degrees `≥ m` on both sides keeps its terms in degrees
`≥ m`. -/
theorem mul_mul_mem_degreeGE {m : ℕ} (x y : GradedCompletion 𝒜) {d : GradedCompletion 𝒜}
    (hd : d ∈ degreeGE 𝒜 m) : x * d * y ∈ degreeGE 𝒜 m := by
  have hx : x ∈ degreeGE 𝒜 0 := by rw [degreeGE_zero]; exact Submodule.mem_top
  have hy : y ∈ degreeGE 𝒜 0 := by rw [degreeGE_zero]; exact Submodule.mem_top
  have h := mul_mem_degreeGE (mul_mem_degreeGE hx hd) hy
  rwa [zero_add, add_zero] at h

/-- Multiplying an element with terms in degrees `≥ m` on both sides by elements whose term of
degree `0` is the unit keeps its term of degree `m`. -/
theorem component_mul_mul_of_component_zero {m : ℕ} {x y d : GradedCompletion 𝒜}
    (hx : component 𝒜 0 x = 1) (hy : component 𝒜 0 y = 1) (hd : d ∈ degreeGE 𝒜 m) :
    component 𝒜 m (x * d * y) = component 𝒜 m d := by
  have hx0 : x ∈ degreeGE 𝒜 0 := by rw [degreeGE_zero]; exact Submodule.mem_top
  have hy0 : y ∈ degreeGE 𝒜 0 := by rw [degreeGE_zero]; exact Submodule.mem_top
  have h1 := component_add_mul hx0 hd
  have h2 := component_add_mul (mul_mem_degreeGE hx0 hd) hy0
  rw [h1, hx, one_mul, hy, mul_one] at h2
  rwa [zero_add, add_zero] at h2

end GradedCompletion

namespace Braid

namespace MarkedWord

open StrandChord BraidGroup

variable {n k : ℕ}

/-- A first letter with a sign moves the place of every mark by one. -/
theorem markIdx_cons_inl (i : Fin (n - 1)) (b : Bool) (w : MarkedWord n k) (j : Fin k) :
    markIdx ((i, Sum.inl b) :: w) j = markIdx w j + 1 := by
  unfold markIdx
  rw [List.map_cons, List.findIdx_cons]
  simp

/-- The mark of the first letter has the place `0`. -/
theorem markIdx_cons_inr_self (i : Fin (n - 1)) (j : Fin k) (w : MarkedWord n k) :
    markIdx ((i, Sum.inr j) :: w) j = 0 := by
  unfold markIdx
  rw [List.map_cons, List.findIdx_cons]
  simp

/-- A first letter with a mark moves the place of every other mark by one. -/
theorem markIdx_cons_inr_of_ne (i : Fin (n - 1)) {j j' : Fin k} (h : j ≠ j')
    (w : MarkedWord n k) : markIdx ((i, Sum.inr j') :: w) j = markIdx w j + 1 := by
  unfold markIdx
  rw [List.map_cons, List.findIdx_cons]
  simp [h.symm]

/-- The place of a mark that a letter carries lies in the word. -/
theorem markIdx_lt_of_mem_marks {w : MarkedWord n k} {j : Fin k} (hj : j ∈ marks w) :
    markIdx w j < w.length := by
  obtain ⟨l, hl, hl2⟩ := mem_marks.mp hj
  have h := List.findIdx_lt_length_of_exists (xs := w.map Prod.snd) (p := (· = Sum.inr j))
    ⟨l.2, List.mem_map.2 ⟨l, hl, rfl⟩, by simpa using hl2⟩
  simpa [markIdx] using h

/-- The strands at the two positions of the first letter are in the slots of these positions. -/
theorem slotAt_cons_zero (a : Fin (n - 1) × (Bool ⊕ Fin k)) (w : MarkedWord n k) (b : Bool) :
    slotAt (a :: w) ⟨0, Nat.succ_pos _⟩ b =
      if b then ⟨a.1.val, by have := a.1.isLt; omega⟩
        else ⟨a.1.val + 1, by have := a.1.isLt; omega⟩ := by
  unfold slotAt
  simp only [List.take_zero, strandPerm_nil]
  rfl

/-- The slots of the strands at the positions of a later letter: the first letter exchanges the
slots of its two positions. -/
theorem slotAt_cons_succ (a : Fin (n - 1) × (Bool ⊕ Fin k)) (w : MarkedWord n k) (m : ℕ)
    (hm : m < w.length) (b : Bool) :
    slotAt (a :: w) ⟨m + 1, Nat.succ_lt_succ hm⟩ b = adjSwap n a.1 (slotAt w ⟨m, hm⟩ b) := by
  unfold slotAt
  have h1 : (top (a :: w)).take (m + 1) =
      (a.1, Sum.elim id (fun _ => true) a.2) :: (top w).take m := rfl
  simp only [h1, strandPerm_cons]
  rw [show (strandPerm (List.take m w.top) * adjSwap n a.1).symm =
    (adjSwap n a.1).symm * (strandPerm (List.take m w.top)).symm from rfl,
    Equiv.Perm.mul_apply]
  have h2 : (adjSwap n a.1).symm = adjSwap n a.1 := by
    unfold adjSwap
    exact Equiv.symm_swap _ _
  rw [h2]
  rfl

/-- The chord of the mark `j` of a marked word, on the strands of the word numbered by their
places at the top of the word: it joins the two strands that the letter with the mark `j`
exchanges.  If no letter has the mark `j`, it is the diagram without chords. -/
def markChord (w : MarkedWord n k) (j : Fin k) : Diagram (Fin n) :=
  if hj : w.markIdx j < w.length then
    Diagram.chord (w.slotAt ⟨w.markIdx j, hj⟩ true) (w.slotAt ⟨w.markIdx j, hj⟩ false)
  else 1

/-- The chord diagram of a marked word on the strands of the word, numbered by their places at
the top of the word: one chord for each letter with a mark, joining the two strands that the
letter exchanges, the chords of earlier letters lying higher. -/
def strandDiagram (w : MarkedWord n k) : Diagram (Fin n) :=
  ((marks w).map w.markChord).prod

end MarkedWord

end Braid

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

/-- A permutation of the strands moves the chord that joins two different strands to the chord
that joins their images. -/
theorem ChordAlgebra.pull_perm_of_chord (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]
    [Fintype ι] (τ : Equiv.Perm ι) {a b : ι} (hab : a ≠ b) :
    ChordAlgebra.pull R (fun c => some (τ.symm c)) (ChordAlgebra.of R ι (Diagram.chord a b)) =
      ChordAlgebra.of R ι (Diagram.chord (τ a) (τ b)) := by
  have h1 : ∀ x : ι, Finset.univ.filter (fun c => some (τ.symm c) = some x) = {τ x} := by
    intro x
    ext c
    simp [Equiv.symm_apply_eq]
  rw [ChordAlgebra.pull_of_chord R _ hab, h1, h1, Finset.sum_singleton, Finset.sum_singleton]

namespace BraidRep

section Gen

variable {R : Type*} [CommRing R] (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
  (r : (CompletedChordAlgebra R (Fin 2))ˣ) (n : ℕ)

/-- The two parts of the element `gen`. -/
theorem gen_eq (i : Fin (n - 1)) :
    gen Φ r n i = inl ((pullU R (cab n i.val) Φ)⁻¹ * pullU R (pair n i.val) r *
      permAut R (Fin n) (adjSwap n i) (pullU R (cab n i.val) Φ)) * inr (adjSwap n i) := by
  unfold gen
  rw [mul_assoc, mul_assoc, inr_mul_inl, map_mul, map_mul, map_inv]
  simp only [mul_assoc]

/-- The transposition of the strands `i` and `i + 1` exchanges the two strands of the pair. -/
theorem pair_adjSwap (i : Fin (n - 1)) (c : Fin n) :
    pair n i.val ((adjSwap n i).symm c) = (pair n i.val c).bind ![some 1, some 0] := by
  unfold pair
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

variable {r} in
/-- The two parts of the inverse of the element `gen`, for a symmetric `r`. -/
theorem gen_inv_eq (hr : pullU R ![some 1, some 0] r = r) (i : Fin (n - 1)) :
    (gen Φ r n i)⁻¹ = inl ((pullU R (cab n i.val) Φ)⁻¹ * (pullU R (pair n i.val) r)⁻¹ *
      permAut R (Fin n) (adjSwap n i) (pullU R (cab n i.val) Φ)) * inr (adjSwap n i) := by
  have hs : permAut R (Fin n) (adjSwap n i) (pullU R (pair n i.val) r) =
      pullU R (pair n i.val) r := by
    rw [permAut_pullU_eq R (adjSwap n i) (pair n i.val)
      (fun c => (pair n i.val c).bind ![some 1, some 0]) (pair_adjSwap n i) r]
    conv_rhs => rw [← hr]
    exact (pullU_pullU R _ _ r).symm
  have adjSwap_mul_self : adjSwap n i * adjSwap n i = 1 := by
    unfold adjSwap
    exact Equiv.swap_mul_self _ _
  have hss : permAut R (Fin n) (adjSwap n i) (permAut R (Fin n) (adjSwap n i)
      (pullU R (cab n i.val) Φ)) = pullU R (cab n i.val) Φ := by
    rw [← MulAut.mul_apply, ← map_mul, adjSwap_mul_self, map_one, MulAut.one_apply]
  have key : ∀ x a : (CompletedChordAlgebra R (Fin n))ˣ,
      (inl x * inr (adjSwap n i) : (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)]
        Equiv.Perm (Fin n)) * (inl a * inr (adjSwap n i)) =
        inl (x * permAut R (Fin n) (adjSwap n i) a) := by
    intro x a
    rw [mul_assoc, ← mul_assoc (inr _), inr_mul_inl, mul_assoc, ← map_mul, adjSwap_mul_self,
      map_one, mul_one, ← map_mul]
  have e : (pullU R (cab n i.val) Φ)⁻¹ * (pullU R (pair n i.val) r)⁻¹ *
      permAut R (Fin n) (adjSwap n i) (pullU R (cab n i.val) Φ) *
      permAut R (Fin n) (adjSwap n i) ((pullU R (cab n i.val) Φ)⁻¹ * pullU R (pair n i.val) r *
        permAut R (Fin n) (adjSwap n i) (pullU R (cab n i.val) Φ)) = 1 := by
    rw [map_mul, map_mul, map_inv, hs, hss]
    group
  rw [eq_comm, ← mul_eq_one_iff_eq_inv, gen_eq, key, e, map_one]

/-- The part in the completed algebra of the element `gen`: `Φ_i⁻¹ * r_i * s_i(Φ_i)`. -/
theorem left_gen (i : Fin (n - 1)) :
    (gen Φ r n i).left = (pullU R (cab n i.val) Φ)⁻¹ * pullU R (pair n i.val) r *
      permAut R (Fin n) (adjSwap n i) (pullU R (cab n i.val) Φ) := by
  rw [gen_eq]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
    SemidirectProduct.right_inl, map_one, mul_one]

variable {r} in
/-- The part in the completed algebra of the inverse of the element `gen`, for a symmetric `r`:
`Φ_i⁻¹ * r_i⁻¹ * s_i(Φ_i)`. -/
theorem left_gen_inv (hr : pullU R ![some 1, some 0] r = r) (i : Fin (n - 1)) :
    ((gen Φ r n i)⁻¹).left = (pullU R (cab n i.val) Φ)⁻¹ * (pullU R (pair n i.val) r)⁻¹ *
      permAut R (Fin n) (adjSwap n i) (pullU R (cab n i.val) Φ) := by
  rw [gen_inv_eq Φ n hr]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.left_inr,
    SemidirectProduct.right_inl, map_one, mul_one]

end Gen

section Word

variable (R : Type*) [CommRing R] [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3)) (n : ℕ)

/-- The strand `i` is the only one over the first strand of the pair. -/
theorem filter_pair_zero (i : Fin (n - 1)) :
    Finset.univ.filter (fun c : Fin n => pair n i.val c = some 0) = {⟨i.val, by omega⟩} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  unfold pair
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

/-- The strand `i + 1` is the only one over the second strand of the pair. -/
theorem filter_pair_one (i : Fin (n - 1)) :
    Finset.univ.filter (fun c : Fin n => pair n i.val c = some 1) = {⟨i.val + 1, by omega⟩} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
  unfold pair
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [h2]

/-- The element `R` placed on the strands `i` and `i + 1` is `R_{i,i+1}`. -/
theorem pullU_pair_rMatrix (i : Fin (n - 1)) :
    pullU R (pair n i.val) (rMatrix R (0 : Fin 2) 1) =
      rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ :=
  pullU_rMatrix_of_filter R (pair n i.val) (by decide) (filter_pair_zero n i)
    (filter_pair_one n i)

/-- The factor of the letter `(i, b)` of a braid word in the braid representation of `Φ`:
`Φ_i⁻¹ * R_i * s_i(Φ_i)` for the generator and `Φ_i⁻¹ * R_i⁻¹ * s_i(Φ_i)` for its inverse, where
`Φ_i⁻¹` is the image of `Φ` under the exchange of its first and last strand, cabled as `Φ_i`. -/
noncomputable def letter (i : Fin (n - 1)) (b : Bool) : CompletedChordAlgebra R (Fin n) :=
  pull R (cab n i.val) (permute R (Equiv.swap 0 2) Φ) *
    (if b then (rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩).val
      else ((rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)⁻¹ :
        (CompletedChordAlgebra R (Fin n))ˣ).val) *
    permute R (adjSwap n i) (pull R (cab n i.val) Φ)

variable {R Φ}

/-- The braid representation on a braid word, letter by letter: a first letter `(i, b)`
multiplies by its factor the image of the rest under the transposition of the strands `i` and
`i + 1`. -/
theorem val_left_braidRep_mk_cons (h : IsAssociator R Φ) (i : Fin (n - 1)) (b : Bool)
    (u : List (Fin (n - 1) × Bool)) :
    ((braidRep h n (mk n (FreeGroup.mk ((i, b) :: u)))).left).val =
      letter R Φ n i b *
        permute R (adjSwap n i) ((braidRep h n (mk n (FreeGroup.mk u))).left).val := by
  have hΦ : ((pullU R (cab n i.val) h.unit)⁻¹).val =
      pull R (cab n i.val) (permute R (Equiv.swap 0 2) Φ) := by
    rw [← map_inv]
    rfl
  have hperm : ∀ x : (CompletedChordAlgebra R (Fin n))ˣ,
      (permAut R (Fin n) (adjSwap n i) x).val = permute R (adjSwap n i) x.val := fun _ => rfl
  cases b with
  | true =>
    rw [mk_mk_cons_true, map_mul]
    unfold braidRep
    rw [braidRepOfPair_σ, gen_eq, pullU_pair_rMatrix]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.mul_right, map_one, one_mul, mul_one, Units.val_mul]
    rw [hΦ, hperm, hperm]
    rfl
  | false =>
    rw [mk_mk_cons_false, map_mul, map_inv]
    unfold braidRep
    rw [braidRepOfPair_σ, gen_inv_eq _ _ h.isBraidingPair.symm, pullU_pair_rMatrix]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.mul_right, map_one, one_mul, mul_one, Units.val_mul]
    rw [hΦ, hperm, hperm]
    rfl

/-- The term of degree `0` of the factor of a letter is the unit. -/
theorem component_zero_letter (h : IsAssociator R Φ) (i : Fin (n - 1)) (b : Bool) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0 (letter R Φ n i b) = 1 := by
  have hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 :=
    component_zero_eq_one_of_pull_eq_one R _ h.delete_zero
  unfold letter permute
  rw [GradedCompletion.component_zero_mul, GradedCompletion.component_zero_mul, component_pull,
    component_pull, component_pull, component_pull, hΦ, map_one, map_one, map_one, one_mul,
    mul_one]
  cases b with
  | true => exact component_zero_rMatrix R _ _
  | false => exact GradedCompletion.component_zero_exp _

/-- The difference of the factors of a generator and of its inverse has no term of degree `0`,
and its term of degree `1` is the chord that joins the strands `i` and `i + 1`. -/
theorem letter_sub_letter (h : IsAssociator R Φ) (i : Fin (n - 1)) :
    letter R Φ n i true - letter R Φ n i false ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) 1 ∧
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
        (letter R Φ n i true - letter R Φ n i false) =
        ChordAlgebra.of R (Fin n)
          (Diagram.chord (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) := by
  have h0 : letter R Φ n i true - letter R Φ n i false ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) 1 := by
    rw [GradedCompletion.mem_degreeGE]
    intro d hd
    obtain rfl : d = 0 := by omega
    rw [map_sub, component_zero_letter n h, component_zero_letter n h, sub_self]
  refine ⟨h0, ?_⟩
  have e : letter R Φ n i true - letter R Φ n i false =
      pull R (cab n i.val) (permute R (Equiv.swap 0 2) Φ) *
        ((rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩).val -
          ((rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)⁻¹ :
            (CompletedChordAlgebra R (Fin n))ˣ).val) *
        permute R (adjSwap n i) (pull R (cab n i.val) Φ) := by
    unfold letter
    rw [if_pos rfl, if_neg (by decide), mul_sub, sub_mul]
  have hΦ : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1 :=
    component_zero_eq_one_of_pull_eq_one R _ h.delete_zero
  have hA : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0
      (pull R (cab n i.val) (permute R (Equiv.swap 0 2) Φ)) = 1 := by
    unfold permute
    rw [component_pull, component_pull, hΦ, map_one, map_one]
  have hB : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0
      (permute R (adjSwap n i) (pull R (cab n i.val) Φ)) = 1 := by
    unfold permute
    rw [component_pull, component_pull, hΦ, map_one, map_one]
  have hD : (rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩).val -
      ((rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)⁻¹ :
        (CompletedChordAlgebra R (Fin n))ˣ).val ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) 1 := by
    rw [GradedCompletion.mem_degreeGE]
    intro d hd
    obtain rfl : d = 0 := by omega
    rw [map_sub, component_zero_rMatrix]
    exact sub_eq_zero.mpr (GradedCompletion.component_zero_exp _).symm
  rw [e, GradedCompletion.component_mul_mul_of_component_zero hA hB hD, map_sub,
    component_one_rMatrix]
  have hinv : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 1
      ((rMatrix R (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)⁻¹ :
        (CompletedChordAlgebra R (Fin n))ˣ).val =
      -(algebraMap ℚ R 2⁻¹ • ChordAlgebra.of R (Fin n)
        (Diagram.chord (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩)) := by
    show GradedCompletion.component _ 1 (GradedCompletion.exp (-halfChord R _ _)) = _
    rw [GradedCompletion.component_one_exp, map_neg, component_halfChord, if_pos rfl]
  rw [hinv, sub_neg_eq_add, ← add_smul, ← map_add]
  norm_num

end Word

section Symbol

open MarkedWord

variable (R : Type*) [CommRing R] {n k : ℕ}

/-- The class in the algebra of chord diagrams on `n` strands of the diagram of the marks of a
marked braid word: a letter with a mark is a chord that joins the two strands it exchanges, the
chords of earlier letters lie higher, and the strands are numbered by their places at the top of
the word.  It is built from the end of the word: a letter with the generator number `i` applies
to the class of the rest the transposition of the strands `i` and `i + 1`, and a letter with a
mark then multiplies it by the chord that joins the strands `i` and `i + 1`. -/
noncomputable def chordClass : MarkedWord n k → ChordAlgebra R (Fin n)
  | [] => 1
  | (i, Sum.inl _) :: w =>
      ChordAlgebra.pull R (fun a => some ((adjSwap n i).symm a)) (chordClass w)
  | (i, Sum.inr _) :: w =>
      ChordAlgebra.of R (Fin n)
          (Diagram.chord (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩) *
        ChordAlgebra.pull R (fun a => some ((adjSwap n i).symm a)) (chordClass w)

variable {R} [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The value on a marked word of the braid representation, built letter by letter with the
difference of the factors of a generator and of its inverse at the marked letters, has terms in
degrees at least the number of marked letters only, and its term in that degree is the class of
the diagram of the marks. -/
theorem crossedValue_letter (h : IsAssociator R Φ) (w : MarkedWord n k) :
    crossedValue (letter R Φ n) (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom)
        1 w ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) (marks w).length ∧
      GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) (marks w).length
        (crossedValue (letter R Φ n)
          (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom) 1 w) =
        chordClass R w := by
  induction w with
  | nil =>
    refine ⟨?_, ?_⟩
    · rw [marks_nil, List.length_nil, GradedCompletion.degreeGE_zero]
      exact Submodule.mem_top
    · exact GradedCompletion.component_zero_one
  | cons l w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hcp : ∀ (τ : Equiv.Perm (Fin n)) (d : ℕ) (x : CompletedChordAlgebra R (Fin n)),
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d (permute R τ x) =
          ChordAlgebra.pull R (fun a => some (τ.symm a))
            (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d x) :=
      fun τ d x => component_pull R _ d x
    have hT : ∀ i : Fin (n - 1), permute R (adjSwap n i)
        (crossedValue (letter R Φ n)
          (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom) 1 w) ∈
        GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) (marks w).length := by
      intro i
      rw [GradedCompletion.mem_degreeGE] at ih1 ⊢
      intro d hd
      rw [hcp, ih1 d hd, map_zero]
    have hTc : ∀ i : Fin (n - 1),
        GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) (marks w).length
          (permute R (adjSwap n i) (crossedValue (letter R Φ n)
            (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom) 1 w)) =
        ChordAlgebra.pull R (fun a => some ((adjSwap n i).symm a)) (chordClass R w) := by
      intro i
      rw [hcp, ih2]
    rcases l with ⟨i, b | j⟩
    · have e : crossedValue (letter R Φ n)
          (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom) 1
            ((i, Sum.inl b) :: w) =
          letter R Φ n i b * permute R (adjSwap n i) (crossedValue (letter R Φ n)
            (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom) 1 w) * 1 := by
        rw [mul_one]
        rfl
      rw [e, marks_cons_inl]
      refine ⟨GradedCompletion.mul_mul_mem_degreeGE _ _ (hT i), ?_⟩
      rw [GradedCompletion.component_mul_mul_of_component_zero (component_zero_letter n h i b)
        GradedCompletion.component_zero_one (hT i), hTc i]
      rfl
    · have e : crossedValue (letter R Φ n)
          (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom) 1
            ((i, Sum.inr j) :: w) =
          (letter R Φ n i true - letter R Φ n i false) *
            permute R (adjSwap n i) (crossedValue (letter R Φ n)
              (fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom) 1 w) := rfl
      rw [e, marks_cons_inr, List.length_cons, Nat.add_comm]
      obtain ⟨h0, h1⟩ := letter_sub_letter n h i
      refine ⟨GradedCompletion.mul_mem_degreeGE h0 (hT i), ?_⟩
      rw [GradedCompletion.component_add_mul h0 (hT i), h1, hTc i]
      rfl

/-- The alternating sum of the braid representation of an associator over the resolutions of a
marked word with `k` marks has terms in degrees at least `k` only. -/
theorem altSum_braidRep_mem_degreeGE (h : IsAssociator R Φ) {w : MarkedWord n k}
    (hw : w.IsMarked) :
    altSum (fun u => ((braidRep h n (mk n (FreeGroup.mk u))).left).val) w ∈
      GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) k := by
  have h1 := (crossedValue_letter h w).1
  rw [hw.length_marks] at h1
  rw [hw.altSum_eq_crossedValue (c := letter R Φ n)
    (T := fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom)
    (val_left_braidRep_mk_cons n h)]
  rwa [mk_mk_nil, map_one]

/-- The term of degree `k` of the alternating sum of the braid representation of an associator
over the resolutions of a marked word with `k` marks is the class of the diagram of the marks:
it does not depend on the associator. -/
theorem component_altSum_braidRep (h : IsAssociator R Φ) {w : MarkedWord n k}
    (hw : w.IsMarked) :
    GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
      (altSum (fun u => ((braidRep h n (mk n (FreeGroup.mk u))).left).val) w) =
      chordClass R w := by
  have h1 := (crossedValue_letter h w).2
  rw [hw.length_marks] at h1
  rw [hw.altSum_eq_crossedValue (c := letter R Φ n)
    (T := fun i => (permute R (adjSwap n i)).toLinearMap.toAddMonoidHom)
    (val_left_braidRep_mk_cons n h)]
  rwa [mk_mk_nil, map_one]

end Symbol

section Diagram

open MarkedWord

variable (R : Type*) [CommRing R] {n k : ℕ}

/-- The chord of a mark of a word with one more first letter: the transposition of the first
letter is applied to the chord of the mark in the rest of the word. -/
theorem of_markChord_cons (a : Fin (n - 1) × (Bool ⊕ Fin k)) (w : MarkedWord n k) {j : Fin k}
    (hj : markIdx w j < w.length) (hidx : markIdx (a :: w) j = markIdx w j + 1) :
    ChordAlgebra.of R (Fin n) (markChord (a :: w) j) =
      ChordAlgebra.pull R (fun c => some ((adjSwap n a.1).symm c))
        (ChordAlgebra.of R (Fin n) (markChord w j)) := by
  have hj' : markIdx (a :: w) j < (a :: w).length := by
    rw [hidx, List.length_cons]
    omega
  unfold markChord
  rw [dif_pos hj, dif_pos hj', ChordAlgebra.pull_perm_of_chord R _ (slotAt_true_ne_false w _)]
  have e : (⟨markIdx (a :: w) j, hj'⟩ : Fin (a :: w).length) =
      ⟨markIdx w j + 1, Nat.succ_lt_succ hj⟩ := Fin.ext hidx
  rw [e, slotAt_cons_succ, slotAt_cons_succ]

/-- The class of the diagram of the marks of a marked word in which no mark occurs twice is the
class of the chord diagram of the word on its strands: the product of the chords of the marks,
in the order of their letters. -/
theorem chordClass_eq {w : MarkedWord n k} (hw : (marks w).Nodup) :
    chordClass R w = ChordAlgebra.of R (Fin n) w.strandDiagram := by
  unfold strandDiagram
  rw [map_list_prod, List.map_map]
  induction w with
  | nil => rfl
  | cons l w ih =>
    rcases l with ⟨i, b | j⟩
    · rw [marks_cons_inl] at hw ⊢
      show ChordAlgebra.pull R _ (chordClass R w) = _
      rw [ih hw, map_list_prod, List.map_map]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      exact (of_markChord_cons R (i, Sum.inl b) w (markIdx_lt_of_mem_marks hj)
        (markIdx_cons_inl i b w j)).symm
    · rw [marks_cons_inr] at hw ⊢
      rw [List.nodup_cons] at hw
      show ChordAlgebra.of R (Fin n) _ * ChordAlgebra.pull R _ (chordClass R w) = _
      rw [ih hw.2, List.map_cons, List.prod_cons, map_list_prod, List.map_map]
      congr 1
      · have h0 : markIdx ((i, Sum.inr j) :: w) j < ((i, Sum.inr j) :: w).length := by
          rw [markIdx_cons_inr_self]
          exact Nat.succ_pos _
        have e : (⟨markIdx ((i, Sum.inr j) :: w) j, h0⟩ : Fin ((i, Sum.inr j) :: w).length) =
            ⟨0, Nat.succ_pos _⟩ := Fin.ext (markIdx_cons_inr_self i j w)
        show _ = ChordAlgebra.of R (Fin n) (markChord ((i, Sum.inr j) :: w) j)
        unfold markChord
        rw [dif_pos h0, e, slotAt_cons_zero, slotAt_cons_zero]
        rfl
      · congr 1
        refine List.map_congr_left fun j' hj' => ?_
        have hne : j' ≠ j := fun e => hw.1 (e ▸ hj')
        exact (of_markChord_cons R (i, Sum.inr j) w (markIdx_lt_of_mem_marks hj')
          (markIdx_cons_inr_of_ne i hne w)).symm

variable {R} [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- An additive function of the term of a degree `d` of the braid representation of an associator
times a fixed element has vanishing alternating sums over the resolutions of the marked words
with more than `d` marks. -/
theorem altSum_map_component_braidRep_mul_of_lt (h : IsAssociator R Φ) {M : Type*}
    [AddCommGroup M] (L : ChordAlgebra R (Fin n) →+ M) {w : MarkedWord n k} (hw : w.IsMarked)
    (c : CompletedChordAlgebra R (Fin n)) {d : ℕ} (hd : d < k) :
    altSum (fun u => L (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d
      (((braidRep h n (mk n (FreeGroup.mk u))).left).val * c))) w = 0 := by
  have e := altSum_map ((L.comp
    (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d).toAddMonoidHom).comp
      (AddMonoidHom.mulRight c))
    (fun u => ((braidRep h n (mk n (FreeGroup.mk u))).left).val) w
  have hc : c ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) 0 := by
    rw [GradedCompletion.degreeGE_zero]
    exact Submodule.mem_top
  have h0 := GradedCompletion.mem_degreeGE.mp
    (GradedCompletion.mul_mem_degreeGE (altSum_braidRep_mem_degreeGE h hw) hc) d (by omega)
  refine e.trans ?_
  show L (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) d (_ * c)) = 0
  rw [h0, map_zero]

/-- Let `c` be an element whose term of degree `0` is the unit.  The alternating sum over the
resolutions of a marked word with `k` marks of an additive function of the term of degree `k` of
the braid representation of an associator times `c` is the value of the function at the class of
the chord diagram of the word on its strands. -/
theorem altSum_map_component_braidRep_mul (h : IsAssociator R Φ) {M : Type*} [AddCommGroup M]
    (L : ChordAlgebra R (Fin n) →+ M) {w : MarkedWord n k} (hw : w.IsMarked)
    {c : CompletedChordAlgebra R (Fin n)}
    (hc : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0 c = 1) :
    altSum (fun u => L (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k
      (((braidRep h n (mk n (FreeGroup.mk u))).left).val * c))) w =
      L (ChordAlgebra.of R (Fin n) w.strandDiagram) := by
  have e := altSum_map ((L.comp
    (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k).toAddMonoidHom).comp
      (AddMonoidHom.mulRight c))
    (fun u => ((braidRep h n (mk n (FreeGroup.mk u))).left).val) w
  have hc0 : c ∈ GradedCompletion.degreeGE (ChordAlgebra.degreePart R (Fin n)) 0 := by
    rw [GradedCompletion.degreeGE_zero]
    exact Submodule.mem_top
  have h0 := GradedCompletion.component_add_mul (altSum_braidRep_mem_degreeGE h hw) hc0
  rw [add_zero, hc, mul_one, component_altSum_braidRep h hw, chordClass_eq R hw.nodup_marks]
    at h0
  refine e.trans ?_
  show L (GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) k (_ * c)) = _
  rw [h0]

end Diagram

end BraidRep

end StrandChord
