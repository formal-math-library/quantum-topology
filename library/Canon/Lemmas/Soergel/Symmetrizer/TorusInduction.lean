/-
The induction of Elias and Hogancamp for the triply graded homology of the full twist.
-/
import Canon.Lemmas.Soergel.Symmetrizer.TorusComplex
import Canon.Lemmas.Soergel.Symmetrizer.TraceCalculus
import Canon.Lemmas.Soergel.Symmetrizer.Words
import Canon.Lemmas.Soergel.Symmetrizer.BlockGrowth
import Canon.Lemmas.Soergel.Symmetrizer.ConeCalculus
import Canon.Lemmas.Soergel.Symmetrizer.MarkovStep
import Canon.Lemmas.Soergel.ExtendHomology
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.Invariance
import Canon.Lemmas.Soergel.TorusInduction.Series
import Canon.Braid.Positive

/-!
# The homology of the full twist from a family of symmetrizers

Elias and Hogancamp compute the triply graded homology of the full twist on `n` strands by an
induction over binary sequences. The complex `C_v` of a sequence `v` with `l` ones
(`Soergel.KFamily.torusComplex`) is the complex of Rouquier of the block twist `W_v`, tensored
with the normalised symmetrizer on the first `l` strands. Its homology is even and free, and its
ranks are the coefficients of the series `g_v` (`EliasHogancamp.unreducedFamily`). The sequence
`0ⁿ` gives the full twist.

This file carries out the induction for a family of symmetrizers `fam : Soergel.KFamily k`. The
step of the Markov move is `Soergel.KFamily.isEvenFree_markov`, the growth of the block is
`Soergel.KFamily.isCone_rouquierEH_word_tensor_block_succ`, the invariance under conjugation is
`Soergel.KFamily.nonempty_linearEquiv_HHH_conj`, the identities between the block twists are
those of `Canon.Lemmas.Soergel.Symmetrizer.BraidWords`, and the arithmetic of the series is
`EliasHogancamp.induction_of_rules`.

## Main results

* `Soergel.KFamily.isEvenFree_torusComplex`: the homology of `C_v` is even and free, with ranks
  the coefficients of `g_v`.
* `Soergel.KFamily.exists_word_fullTwist`: a word of the full twist on `n` strands whose complex
  has homology of ranks the coefficients of `f_{0ⁿ}`.
-/

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

/-- A complex whose triply graded homology is isomorphic, degree by degree, to one that is even
and free has even and free homology. -/
theorem HHH.IsEvenFree.of_forall_nonempty_linearEquiv {n m : ℕ} {M : BimoduleComplex k n}
    {N : BimoduleComplex k m} (hN : HHH.IsEvenFree N)
    (e : ∀ a j b : ℤ, Nonempty (HHH M a j b ≃ₗ[k] HHH N a j b)) : HHH.IsEvenFree M :=
  hN.of_nonempty_linearEquiv fun a j b => ⟨a, j, b, id, e a j b⟩

/-- Homotopy equivalent complexes have isomorphic triply graded homology. -/
theorem BimoduleComplex.HtpyEquiv.nonempty_linearEquiv_HHH {n : ℕ} {M N : BimoduleComplex k n}
    (h : HtpyEquiv M N) (a j b : ℤ) : Nonempty (HHH M a j b ≃ₗ[k] HHH N a j b) :=
  h.homotopyEquivalent.nonempty_linearEquiv_HHH a j b

/-- Even and free homology passes along homotopy equivalences. -/
theorem HHH.IsEvenFree.of_htpyEquiv {n : ℕ} {M N : BimoduleComplex k n} (hN : HHH.IsEvenFree N)
    (h : HtpyEquiv M N) : HHH.IsEvenFree M :=
  hN.of_forall_nonempty_linearEquiv h.nonempty_linearEquiv_HHH

/-- Homotopy equivalent complexes have triply graded homology of the same ranks. -/
theorem BimoduleComplex.HtpyEquiv.finrank_HHH_eq {n : ℕ} {M N : BimoduleComplex k n}
    (h : HtpyEquiv M N) (a j b : ℤ) :
    Module.finrank k (HHH M a j b) = Module.finrank k (HHH N a j b) :=
  h.homotopyEquivalent.finrank_HHH_eq a j b

/-- The triply graded homology of the ground ring, a bimodule over no variables: it is even and
free, of rank one in degree zero. -/
theorem HHH.isEvenFree_regular_zero [Nontrivial k] :
    HHH.IsEvenFree (regular k 0) ∧ ∀ i j b : ℤ,
      (Module.finrank k (HHH (regular k 0) i j b) : ℤ) =
        if i = 0 ∧ j = 0 ∧ b = 0 then 1 else 0 := by
  refine ⟨fun a j b => ⟨?_, ?_, fun hb => HHH.regular_subsingleton k 0 a j (by
    rintro rfl
    exact absurd hb (by decide))⟩, fun i j b => ?_⟩
  · by_cases hb : b = 0
    · subst hb
      have := free_polyPiece k 0
      exact Module.Free.of_equiv (HHH.regularEquiv k 0 a j).symm
    · have := HHH.regular_subsingleton k 0 a j hb
      infer_instance
  · by_cases hb : b = 0
    · subst hb
      have := finite_polyPiece k 0
      exact Module.Finite.equiv (HHH.regularEquiv k 0 a j).symm
    · have := HHH.regular_subsingleton k 0 a j hb
      infer_instance
  · rw [HHH.finrank_regular_eq]
    by_cases h : i = 0 ∧ j = 0 ∧ b = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · rw [if_neg h]
      split_ifs with h'
      · obtain ⟨rfl, hj, hi, hev⟩ := h'
        have hne : ¬(j.toNat = 0 ∧ ((i + 2 * j) / 2).toNat = 0) := by
          rintro ⟨h1, h2⟩
          obtain ⟨c, rfl⟩ := hev
          exact h ⟨by omega, by omega, rfl⟩
        by_cases h1 : j.toNat = 0
        · have h2 : ((i + 2 * j) / 2).toNat ≠ 0 := fun h2 => hne ⟨h1, h2⟩
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero h2
          rw [hd, Nat.multichoose_zero_succ]
          simp
        · obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h1
          rw [he, Nat.choose_zero_succ]
          simp
      · simp

namespace Symmetrizer

/-- The inverse of the word `σ_a ⋯ σ_{a+l-1}`. -/
theorem inv_risingNat_true (a l : ℕ) : inv (risingNat a l true) = fallingNat a l false := by
  simp [inv, Garside.invWord, risingNat, fallingNat, Function.comp_def]

/-- The inverse of the word `σ_a⁻¹ ⋯ σ_{a+l-1}⁻¹`. -/
theorem inv_risingNat_false (a l : ℕ) : inv (risingNat a l false) = fallingNat a l true := by
  simp [inv, Garside.invWord, risingNat, fallingNat, Function.comp_def]

theorem mem_risingNat {a l : ℕ} {e : Bool} {x : ℕ × Bool} (hx : x ∈ risingNat a l e) :
    a ≤ x.1 ∧ x.1 < a + l := by
  simp only [risingNat, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  exact ⟨Nat.le_add_right a j, by simpa using hj⟩

end Symmetrizer

namespace KFamily

variable {fam : KFamily k}

/-- The number of ones of a zero sequence. -/
theorem count_true_replicate_false (n : ℕ) : (List.replicate n false).count true = 0 :=
  List.count_eq_zero.2 (by simp)

/-- The number of zeroes of a zero sequence. -/
theorem count_false_replicate_false (n : ℕ) : (List.replicate n false).count false = n := by
  simp

variable (fam) in
/-- The complex of a zero sequence is the complex of Rouquier of its braid. -/
theorem htpyEquiv_torusComplex_replicate (N n : ℕ) :
    HtpyEquiv (fam.torusComplex N (List.replicate n false))
      (rouquierEH k N (word N (Garside.blockTwistWord (List.replicate n false)))) := by
  rw [torusComplex, count_true_replicate_false]
  exact ((HtpyEquiv.refl _).tensor (fam.htpyEquiv_block_zero N)).trans (HtpyEquiv.rightUnit _)

variable (fam) in
/-- The complex of the empty sequence is the ground ring: its homology is even and free, of rank
one in degree zero. -/
theorem torusComplex_nil [Nontrivial k] :
    HHH.IsEvenFree (fam.torusComplex 0 []) ∧ ∀ i j b : ℤ,
      (Module.finrank k (HHH (fam.torusComplex 0 []) i j b) : ℤ) =
        if i = 0 ∧ j = 0 ∧ b = 0 then 1 else 0 := by
  have e : HtpyEquiv (fam.torusComplex 0 []) (regular k 0) :=
    fam.htpyEquiv_torusComplex_replicate 0 0
  obtain ⟨hE, hr⟩ := HHH.isEvenFree_regular_zero (k := k)
  exact ⟨hE.of_htpyEquiv e, fun i j b => by rw [e.finrank_HHH_eq, hr]⟩

variable (fam) in
/-- The rule for a new strand next to a full twist: `C_{0ⁿ1}` has the homology of `C_{0ⁿ}[y]`. -/
theorem nonempty_linearEquiv_HHH_torusComplex_replicate_append_true (n : ℕ) (a j b : ℤ) :
    Nonempty (HHH (fam.torusComplex (n + 1) (List.replicate n false ++ [true])) a j b ≃ₗ[k]
      HHH (fam.torusComplex n (List.replicate n false)).extend a j b) := by
  have hc : (List.replicate n false ++ [true]).count true = 1 := by
    simp [count_true_replicate_false]
  rw [torusComplex, hc, Garside.blockTwistWord_append_true, count_true_replicate_false,
    count_false_replicate_false]
  -- the symmetrizer on one strand is trivial
  have e₁ : HtpyEquiv
      ((rouquierEH k (n + 1) (word (n + 1) (Garside.ascWord 0 n ++
        Garside.blockTwistWord (List.replicate n false) ++
          Garside.invWord (Garside.ascWord 0 n)))).tensor (fam.block 1 (n + 1)))
      ((rouquierEH k (n + 1) (word (n + 1) (Garside.ascWord 0 n ++
        Garside.blockTwistWord (List.replicate n false) ++
          Garside.invWord (Garside.ascWord 0 n)))).tensor (fam.block 0 (n + 1))) :=
    (HtpyEquiv.refl _).tensor ((fam.htpyEquiv_block_one (by omega)).trans
      (fam.htpyEquiv_block_zero (n + 1)).symm)
  -- conjugation
  obtain ⟨φ₁⟩ := e₁.nonempty_linearEquiv_HHH a j b
  obtain ⟨φ₂⟩ := fam.nonempty_linearEquiv_HHH_conj (Nat.zero_le (n + 1)) (Garside.ascWord 0 n)
    (Garside.blockTwistWord (List.replicate n false)) (fun x _ => by omega) a j b
  -- the new strand is a new variable
  have e₃ : HtpyEquiv
      ((rouquierEH k (n + 1) (word (n + 1)
        (Garside.blockTwistWord (List.replicate n false)))).tensor (fam.block 0 (n + 1)))
      (fam.torusComplex n (List.replicate n false)).extend :=
    (((HtpyEquiv.refl _).tensor (fam.htpyEquiv_block_zero (n + 1))).trans
      (HtpyEquiv.rightUnit _)).trans
      ((htpyEquiv_rouquierEH_word_extend n _ fun x hx => by
        have := Garside.mem_blockTwistWord hx
        rwa [List.length_replicate] at this).trans
        (fam.htpyEquiv_torusComplex_replicate n n).symm.extend)
  obtain ⟨φ₃⟩ := e₃.nonempty_linearEquiv_HHH a j b
  exact ⟨(φ₁.trans φ₂).trans φ₃⟩

variable (fam) in
/-- The rule for a zero sequence: `C_{0ⁿ⁺¹} ≃ C_{10ⁿ}`, both being complexes of the full
twist. -/
theorem htpyEquiv_torusComplex_true_cons_replicate (n : ℕ) :
    HtpyEquiv (fam.torusComplex (n + 1) (List.replicate (n + 1) false))
      (fam.torusComplex (n + 1) (true :: List.replicate n false)) := by
  have hc : (true :: List.replicate n false).count true = 1 := by
    simp [count_true_replicate_false]
  refine (fam.htpyEquiv_torusComplex_replicate (n + 1) (n + 1)).trans ?_
  rw [torusComplex, hc]
  refine (rouquierEH_htpyEquiv_of_mk_eq k (n + 1) _ _ ?_).trans
    (((HtpyEquiv.refl _).tensor (fam.htpyEquiv_block_one (by omega))).trans
      (HtpyEquiv.rightUnit _)).symm
  rw [mk_word_blockTwistWord_replicate_false, mk_word_blockTwistWord_true_cons_replicate_false]

/-- The rule of the Markov move: for a sequence `w` with a one, the homology of `C_{w1}` is that
of `C_w` multiplied by `t ^ |w| + a`. -/
theorem torusComplex_append_true [Nontrivial k] {w : List Bool} (hw : true ∈ w)
    (h : HHH.IsEvenFree (fam.torusComplex w.length w)) :
    HHH.IsEvenFree (fam.torusComplex (w.length + 1) (w ++ [true])) ∧ ∀ a j b : ℤ,
      Module.finrank k (HHH (fam.torusComplex (w.length + 1) (w ++ [true])) a j b) =
        Module.finrank k (HHH (fam.torusComplex w.length w)
            (a + 2 * w.count true) j (b - 2 * w.count true)) +
          Module.finrank k (HHH (fam.torusComplex w.length w) (a + 2) (j - 1) b) := by
  have hkl := List.count_false_add_count_true w
  have hk : w.count false = w.length - w.count true := by omega
  have hc : (w ++ [true]).count true = w.count true + 1 := by simp
  rw [torusComplex, hc, Garside.blockTwistWord_append_true, ← risingNat_true,
    show Garside.invWord (risingNat (w.count true) (w.count false) true) =
      fallingNat (w.count true) (w.count false) false from inv_risingNat_true _ _, hk]
  exact fam.isEvenFree_markov (List.count_pos_iff.2 hw) List.count_le_length _
    (fun x hx => Garside.mem_blockTwistWord hx) h

/-- The rule of growth: for a sequence `w` with a one, the homology of `C_{w0}` is `q` times
that of `C_{0w}` plus that of `C_{1w}`. -/
theorem torusComplex_append_false [Nontrivial k] {w : List Bool} (hw : true ∈ w)
    (h₀ : HHH.IsEvenFree (fam.torusComplex (w.length + 1) (false :: w)))
    (h₁ : HHH.IsEvenFree (fam.torusComplex (w.length + 1) (true :: w))) :
    HHH.IsEvenFree (fam.torusComplex (w.length + 1) (w ++ [false])) ∧ ∀ a j b : ℤ,
      Module.finrank k (HHH (fam.torusComplex (w.length + 1) (w ++ [false])) a j b) =
        Module.finrank k (HHH (fam.torusComplex (w.length + 1) (false :: w)) (a - 2) j b) +
          Module.finrank k (HHH (fam.torusComplex (w.length + 1) (true :: w)) a j b) := by
  have hl : 1 ≤ w.count true := List.count_pos_iff.2 hw
  have hkl := List.count_false_add_count_true w
  have hc0 : (false :: w).count true = w.count true := by simp
  have hc1 : (true :: w).count true = w.count true + 1 := by simp
  have hc : (w ++ [false]).count true = w.count true := by simp
  unfold torusComplex at h₀ h₁ ⊢
  rw [hc0] at h₀ ⊢
  rw [hc1] at h₁ ⊢
  rw [hc]
  -- the complex of `1w`: conjugate the block twist of `1w` to that of `0w` inside the block
  have e₁ : ∀ a j b : ℤ, Nonempty
      (HHH ((rouquierEH k (w.length + 1) (word (w.length + 1)
          (Garside.blockTwistWord (true :: w)))).tensor
            (fam.block (w.count true + 1) (w.length + 1))) a j b ≃ₗ[k]
        HHH ((rouquierEH k (w.length + 1) (word (w.length + 1)
          (Garside.blockTwistWord (false :: w)))).tensor
            (fam.block (w.count true + 1) (w.length + 1))) a j b) := by
    intro a j b
    obtain ⟨φ⟩ := ((rouquierEH_htpyEquiv_of_mk_eq k (w.length + 1) _ _
      (mk_word_blockTwistWord_true_cons w (le_refl _))).tensor
        (HtpyEquiv.refl (fam.block (w.count true + 1) (w.length + 1)))).nonempty_linearEquiv_HHH
          a j b
    obtain ⟨ψ⟩ := fam.nonempty_linearEquiv_HHH_conj
      (show w.count true + 1 ≤ w.length + 1 by omega)
      (risingNat 0 (w.count true) false) (Garside.blockTwistWord (false :: w))
      (fun x hx => by
        have := (mem_risingNat hx).2
        omega) a j b
    rw [inv_risingNat_false] at ψ
    exact ⟨φ.trans ψ⟩
  have h₁' := h₁.of_forall_nonempty_linearEquiv fun a j b => by
    obtain ⟨φ⟩ := e₁ a j b
    exact ⟨φ.symm⟩
  -- the complex of `w0`: conjugate by the word that moves the new strand next to the block
  have e : ∀ a j b : ℤ, Nonempty
      (HHH ((rouquierEH k (w.length + 1) (word (w.length + 1)
          (Garside.blockTwistWord (w ++ [false])))).tensor
            (fam.block (w.count true) (w.length + 1))) a j b ≃ₗ[k]
        HHH ((rouquierEH k (w.length + 1) (word (w.length + 1)
          (Garside.blockTwistWord (false :: w) ++ fallingNat 0 (w.count true) true ++
            risingNat 0 (w.count true) true))).tensor
              (fam.block (w.count true) (w.length + 1))) a j b) := by
    intro a j b
    obtain ⟨ψ⟩ := fam.nonempty_linearEquiv_HHH_conj
      (show w.count true ≤ w.length + 1 by omega)
      (risingNat (w.count true) (w.count false) true) (Garside.blockTwistWord (w ++ [false]))
      (fun x hx => by
        have := (mem_risingNat hx).1
        omega) a j b
    rw [inv_risingNat_true] at ψ
    obtain ⟨φ⟩ := ((rouquierEH_htpyEquiv_of_mk_eq k (w.length + 1) _ _
      (mk_word_blockTwistWord_append_false_conj w (le_refl _))).tensor
        (HtpyEquiv.refl (fam.block (w.count true) (w.length + 1)))).nonempty_linearEquiv_HHH a j b
    rw [← List.append_assoc] at φ
    exact ⟨ψ.symm.trans φ⟩
  -- growth: the parity argument for the cone
  have h₀' : HHH.IsEvenFree (((rouquierEH k (w.length + 1) (word (w.length + 1)
      (Garside.blockTwistWord (false :: w)))).tensor
        (fam.block (w.count true) (w.length + 1))).shift 2 0) :=
    h₀.of_nonempty_linearEquiv fun a j b =>
      ⟨a - 2, j, b - 0, fun hb => by rwa [sub_zero],
        Crossing.HHH_shift_nonempty_linearEquiv _ 2 0 a j b⟩
  obtain ⟨hE, hr⟩ := (fam.isCone_rouquierEH_word_tensor_block_succ hl
    (show w.count true + 1 ≤ w.length + 1 by omega)
    (Garside.blockTwistWord (false :: w))).isEvenFree_target h₀' h₁'
  refine ⟨hE.of_forall_nonempty_linearEquiv e, fun a j b => ?_⟩
  obtain ⟨φ⟩ := e a j b
  obtain ⟨ψ⟩ := e₁ a j b
  obtain ⟨χ⟩ := Crossing.HHH_shift_nonempty_linearEquiv
    ((rouquierEH k (w.length + 1) (word (w.length + 1)
      (Garside.blockTwistWord (false :: w)))).tensor (fam.block (w.count true) (w.length + 1)))
      2 0 a j b
  rw [φ.finrank_eq, hr, ψ.finrank_eq, χ.finrank_eq, sub_zero]

variable (fam) in
/-- **The induction of Elias and Hogancamp.** For a family of symmetrizers, the triply graded
homology of the complex `C_v` of every binary sequence `v` is even and free, and its ranks are
the coefficients of the unreduced series `g_v`. -/
theorem isEvenFree_torusComplex [Nontrivial k] (v : List Bool) {N : ℕ} (hN : N = v.length) :
    HHH.IsEvenFree (fam.torusComplex N v) ∧ ∀ i j b : ℤ,
      (Module.finrank k (HHH (fam.torusComplex N v) i j b) : ℤ) =
        EliasHogancamp.qatCoeff (EliasHogancamp.unreducedFamily v) i j b := by
  subst hN
  -- the rules, with the number of strands free
  have strand : ∀ (n m N : ℕ), m = n → N = n + 1 →
      HHH.IsEvenFree (fam.torusComplex m (List.replicate n false)) →
      (∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ →
        (Module.finrank k (HHH (fam.torusComplex m (List.replicate n false)) a j b) : ℤ) = 0) →
      HHH.IsEvenFree (fam.torusComplex N (List.replicate n false ++ [true])) ∧
      (∀ i j b : ℤ,
        (Module.finrank k (HHH (fam.torusComplex N (List.replicate n false ++ [true])) i j b) : ℤ) =
          (Module.finrank k
              (HHH (fam.torusComplex N (List.replicate n false ++ [true])) (i - 2) j b) : ℤ) +
            (Module.finrank k (HHH (fam.torusComplex m (List.replicate n false)) i j b) : ℤ) +
          (Module.finrank k
            (HHH (fam.torusComplex m (List.replicate n false)) (i + 2) (j - 1) b) : ℤ)) ∧
      ∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ →
        (Module.finrank k
          (HHH (fam.torusComplex N (List.replicate n false ++ [true])) a j b) : ℤ) = 0 := by
    rintro n m N rfl rfl hE hr
    have hM : ∀ j b : ℤ, ∃ a₀ : ℤ, ∀ a : ℤ, a < a₀ →
        Subsingleton (HHH (fam.torusComplex m (List.replicate m false)) a j b) := by
      intro j b
      obtain ⟨a₀, ha₀⟩ := hr j b
      refine ⟨a₀, fun a ha => ?_⟩
      obtain ⟨h1, h2, -⟩ := hE a j b
      exact (Module.finrank_eq_zero_iff_of_free k _).1 (by exact_mod_cast ha₀ a ha)
    obtain ⟨hE', hv, hrec⟩ := HHH.isEvenFree_extend _ hM hE
    have e := nonempty_linearEquiv_HHH_torusComplex_replicate_append_true fam m
    have hfin : ∀ a j b : ℤ,
        Module.finrank k (HHH (fam.torusComplex (m + 1) (List.replicate m false ++ [true])) a j b) =
          Module.finrank k (HHH (fam.torusComplex m (List.replicate m false)).extend a j b) :=
      fun a j b => by
        obtain ⟨φ⟩ := e a j b
        exact φ.finrank_eq
    refine ⟨hE'.of_forall_nonempty_linearEquiv e, fun i j b => ?_, fun j b => ?_⟩
    · rw [hfin, hfin, hrec]
      push_cast
      rfl
    · obtain ⟨a₀, ha₀⟩ := hv j b
      refine ⟨a₀, fun a ha => ?_⟩
      have := ha₀ a ha
      rw [hfin, Module.finrank_zero_of_subsingleton]
      rfl
  have markov : ∀ (w : List Bool) (n N : ℕ), n = w.length → N = w.length + 1 → true ∈ w →
      HHH.IsEvenFree (fam.torusComplex n w) →
      HHH.IsEvenFree (fam.torusComplex N (w ++ [true])) ∧ ∀ i j b : ℤ,
        (Module.finrank k (HHH (fam.torusComplex N (w ++ [true])) i j b) : ℤ) =
          (Module.finrank k (HHH (fam.torusComplex n w)
            (i + 2 * w.count true) j (b - 2 * w.count true)) : ℤ) +
          (Module.finrank k (HHH (fam.torusComplex n w) (i + 2) (j - 1) b) : ℤ) := by
    rintro w n N rfl rfl hw hE
    obtain ⟨hE', hr⟩ := torusComplex_append_true hw hE
    exact ⟨hE', fun i j b => by rw [hr]; push_cast; rfl⟩
  have triangle : ∀ (w : List Bool) (N₀ N₁ N : ℕ), N₀ = w.length + 1 → N₁ = w.length + 1 →
      N = w.length + 1 → true ∈ w →
      HHH.IsEvenFree (fam.torusComplex N₀ (false :: w)) →
      HHH.IsEvenFree (fam.torusComplex N₁ (true :: w)) →
      HHH.IsEvenFree (fam.torusComplex N (w ++ [false])) ∧ ∀ i j b : ℤ,
        (Module.finrank k (HHH (fam.torusComplex N (w ++ [false])) i j b) : ℤ) =
          (Module.finrank k (HHH (fam.torusComplex N₀ (false :: w)) (i - 2) j b) : ℤ) +
          (Module.finrank k (HHH (fam.torusComplex N₁ (true :: w)) i j b) : ℤ) := by
    rintro w N₀ N₁ N rfl rfl rfl hw h₀ h₁
    obtain ⟨hE', hr⟩ := torusComplex_append_false hw h₀ h₁
    exact ⟨hE', fun i j b => by rw [hr]; push_cast; rfl⟩
  have zeros : ∀ (n N₁ N : ℕ), N₁ = n + 1 → N = n + 1 →
      HHH.IsEvenFree (fam.torusComplex N₁ (true :: List.replicate n false)) →
      HHH.IsEvenFree (fam.torusComplex N (List.replicate (n + 1) false)) ∧ ∀ i j b : ℤ,
        (Module.finrank k (HHH (fam.torusComplex N (List.replicate (n + 1) false)) i j b) : ℤ) =
          (Module.finrank k
            (HHH (fam.torusComplex N₁ (true :: List.replicate n false)) i j b) : ℤ) := by
    rintro n N₁ N rfl rfl hE
    have e := htpyEquiv_torusComplex_true_cons_replicate fam n
    exact ⟨hE.of_htpyEquiv e, fun i j b => by rw [e.finrank_HHH_eq]⟩
  exact EliasHogancamp.induction_of_rules
    (fun v => HHH.IsEvenFree (fam.torusComplex v.length v))
    (fun v i j b => (Module.finrank k (HHH (fam.torusComplex v.length v) i j b) : ℤ))
    (torusComplex_nil fam)
    (fun n hE hr => strand n _ _ (by simp) (by simp) hE hr)
    (fun w hw hE => markov w _ _ rfl (by simp) hw hE)
    (fun w hw h₀ h₁ => triangle w _ _ _ (by simp) (by simp) (by simp) hw h₀ h₁)
    (fun n hE => zeros n _ _ (by simp) (by simp) hE) v

/-- **The homology of the full twist.** Given a family of symmetrizers, there is a word of the
full twist on `n` strands whose complex of Rouquier has triply graded homology of finite rank in
every degree, the ranks being the coefficients of the series `f_{0ⁿ}` of Elias and Hogancamp. -/
theorem exists_word_fullTwist [Nontrivial k] (fam : KFamily k) (n : ℕ) :
    ∃ w₀ : List (Fin (n - 1) × Bool),
      Braid.BraidGroup.mk n (FreeGroup.mk w₀) = Braid.garside n ^ 2 ∧
      ∀ i j l : ℤ, Module.Finite k (HHH (rouquierEH k n w₀) i j l) ∧
        (Module.finrank k (HHH (rouquierEH k n w₀) i j l) : ℤ) =
          EliasHogancamp.qatCoeff (EliasHogancamp.series (List.replicate n false)) i j l := by
  refine ⟨word n (Garside.blockTwistWord (List.replicate n false)),
    mk_word_blockTwistWord_replicate_false n, fun i j l => ?_⟩
  obtain ⟨hE, hr⟩ := fam.isEvenFree_torusComplex (List.replicate n false) (N := n) (by simp)
  have e := fam.htpyEquiv_torusComplex_replicate n n
  have hE' := hE.of_htpyEquiv e.symm
  exact ⟨(hE' i j l).2.1, by
    rw [← e.finrank_HHH_eq, hr, EliasHogancamp.unreducedFamily_replicate_false]⟩

end KFamily

end Soergel
