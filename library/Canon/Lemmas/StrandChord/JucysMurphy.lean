import Canon.Lemmas.StrandChord.AssociatorIdentities
import Canon.Lemmas.StrandChord.BraidRepTwist
import Canon.Lemmas.StrandChord.ChordSumBelow
import Canon.Lemmas.StrandChord.GlueChord
import Canon.Lemmas.Braid.Coil
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.ShuffleFullTwist

/-!
# Jucys–Murphy braids and the full twist in the braid representation of an associator

Let `Φ` be an associator and `R = exp(u / 2)`.  In the braid representation of `Φ`
(`StrandChord.braidRep`) the generator `σ_i` goes to `Φ_i⁻¹ * (R_i * s_i) * Φ_i`, where `Φ_i` is
`Φ` with its first strand replaced by the strands `0, …, i - 1`.  This file computes the images
of the braids in which one strand runs once around the strands below it, and of the full twist.

On three strands the hexagon relation, placed on the strands `2, 0, 1` and on the strands
`2, 1, 0`, gives two expressions of `R_{(01),2}`, the element `R` with its first strand doubled;
with skew symmetry their product is

`Φ⁻¹ R_{12} Φ^{021} R_{02}² (Φ^{021})⁻¹ R_{12} Φ = R_{(01),2}²`

(`StrandChord.IsAssociator.double_braiding_three`).  Cabled along the map of strands of `Φ_i`,
this identity says that the generator `σ_i` carries the double braiding `E_i` of the strand `i`
with the strands below it to the double braiding of the strand `i + 1`:
`g_i * E_i * g_i = E_{i+1}` (`StrandChord.BraidRep.gen_mul_inl_mul_gen`).

## Main results

* `StrandChord.braidRep_jucysMurphy`, `StrandChord.val_pullU_nest_rMatrix_sq`: the image of
  the Jucys–Murphy braid `(σ_{k-1} ⋯ σ_0) (σ_0 ⋯ σ_{k-1})` has trivial permutation, and its
  part in the completed algebra is `exp (∑_{i<k} t_{ik})`, the exponential of the sum of the
  chords from the strands below `k` to the strand `k`.
* `StrandChord.val_left_braidRep_fullTwist`, `StrandChord.val_left_braidRep_fullTwist_top`: the
  image of the full twist of the strands `0, …, k` is the exponential of the sum of the chords
  between these strands; on `m + 1` strands the full twist goes to
  `exp (StrandChord.BraidRep.allChords R (m + 1))`.
* `StrandChord.BraidRep.left_braidRep_coil_pow`: the same for the power `m + 1` of the coil
  `σ_0 σ_1 ⋯ σ_{m-1}`, which is the full twist.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

section Three

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The double braiding on three strands.**  With `(i, j, k)` the associator placed on the
strands `i, j, k`, `R_{ij}` the element `R` on the strands `i, j` and `R_{(01),2}` the element
`R` with its first strand doubled,
`(0,1,2)⁻¹ R_{12} (0,2,1) R_{02}² (0,2,1)⁻¹ R_{12} (0,1,2) = R_{(01),2}²`: the hexagon relation
placed on the strands `2, 0, 1` and on the strands `2, 1, 0` gives two expressions of
`R_{(01),2}`, whose product is the left side. -/
theorem IsAssociator.double_braiding_three (h : IsAssociator R Φ) :
    h.unit⁻¹ * pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) *
        pullU R ![some 0, some 2, some 1] h.unit *
        pullU R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1) ^ 2 *
        (pullU R ![some 0, some 2, some 1] h.unit)⁻¹ *
        pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) * h.unit =
      pullU R ![some 0, some 0, some 1] (rMatrix R (0 : Fin 2) 1) ^ 2 := by
  have hp := h.isBraidingPair
  -- the hexagon on the slots `2, 0, 1`
  have H1 := hp.hexagon_of_place ![some 1, some 2, some 0]
    ![some 0, some 1, some 2] ![some 0, some 2, some 1]
    ![some 1, some 1, some 0] ![none, some 1, some 0] ![some 1, none, some 0]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the hexagon on the slots `2, 1, 0`
  have H2 := hp.hexagon_of_place ![some 2, some 1, some 0]
    ![some 1, some 0, some 2] ![some 2, some 0, some 1]
    ![some 1, some 1, some 0] ![some 1, none, some 0] ![none, some 1, some 0]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e0 : pullU R ![some 0, some 1, some 2] h.unit = h.unit := by
    have : (![some 0, some 1, some 2] : Fin 3 → Option (Fin 3)) = some := by decide
    rw [this, pullU_some]
  have e1 : pullU R ![some 2, some 1, some 0] h.unit = h.unit⁻¹ := h.pullU_swap_unit
  have e2 : pullU R ![some 1, some 0, some 2] h.unit =
      (pullU R ![some 1, some 2, some 0] h.unit)⁻¹ :=
    h.pullU_skew ![some 1, some 2, some 0] ![some 1, some 0, some 2] (by decide)
  have e3 : pullU R ![some 2, some 0, some 1] h.unit =
      (pullU R ![some 0, some 2, some 1] h.unit)⁻¹ :=
    h.pullU_skew ![some 0, some 2, some 1] ![some 2, some 0, some 1] (by decide)
  have s1 : pullU R ![some 1, some 1, some 0] (rMatrix R (0 : Fin 2) 1) =
      pullU R ![some 0, some 0, some 1] (rMatrix R (0 : Fin 2) 1) :=
    hp.pullU_swap ![some 0, some 0, some 1] ![some 1, some 1, some 0] (by decide)
  have s2 : pullU R ![none, some 1, some 0] (rMatrix R (0 : Fin 2) 1) =
      pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) :=
    hp.pullU_swap ![none, some 0, some 1] ![none, some 1, some 0] (by decide)
  have s3 : pullU R ![some 1, none, some 0] (rMatrix R (0 : Fin 2) 1) =
      pullU R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1) :=
    hp.pullU_swap ![some 0, none, some 1] ![some 1, none, some 0] (by decide)
  rw [e0, s1, s2, s3] at H1
  rw [e1, e2, e3, s1, s2, s3] at H2
  generalize h.unit = A at *
  generalize pullU R ![some 0, some 0, some 1] (rMatrix R (0 : Fin 2) 1) = D at *
  generalize pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) = R12 at *
  generalize pullU R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1) = R02 at *
  generalize pullU R ![some 0, some 2, some 1] A = S at *
  generalize pullU R ![some 1, some 2, some 0] A = X at *
  -- H1 : A * D * X = R12 * S * R02, H2 : X⁻¹ * D * A⁻¹ = R02 * S⁻¹ * R12
  have d1 : D = A⁻¹ * R12 * S * R02 * X⁻¹ := by
    calc D = A⁻¹ * (A * D * X) * X⁻¹ := by group
      _ = A⁻¹ * R12 * S * R02 * X⁻¹ := by rw [H1]; group
  have d2 : D = X * R02 * S⁻¹ * R12 * A := by
    calc D = X * (X⁻¹ * D * A⁻¹) * A := by group
      _ = X * R02 * S⁻¹ * R12 * A := by rw [H2]; group
  calc A⁻¹ * R12 * S * R02 ^ 2 * S⁻¹ * R12 * A
      = (A⁻¹ * R12 * S * R02 * X⁻¹) * (X * R02 * S⁻¹ * R12 * A) := by
        rw [pow_two]; group
    _ = D ^ 2 := by rw [← d1, ← d2, pow_two]

/-- The double braiding on three strands, in the form in which the braid representation meets
it: with `τ` the exchange of the strands `1` and `2` and `g = (0,1,2)⁻¹ R_{12} τ(0,1,2)`,
`g * τ(R_{01}²) * τ(g) = R_{(01),2}²`. -/
theorem IsAssociator.gen_mul_sq_mul_gen_three (h : IsAssociator R Φ) :
    h.unit⁻¹ * pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) *
        permAut R (Fin 3) (Equiv.swap 1 2) h.unit *
        permAut R (Fin 3) (Equiv.swap 1 2)
          (pullU R ![some 0, some 1, none] (rMatrix R (0 : Fin 2) 1) ^ 2) *
        permAut R (Fin 3) (Equiv.swap 1 2)
          (h.unit⁻¹ * pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) *
            permAut R (Fin 3) (Equiv.swap 1 2) h.unit) =
      pullU R ![some 0, some 0, some 1] (rMatrix R (0 : Fin 2) 1) ^ 2 := by
  have hp := h.isBraidingPair
  have t1 : permAut R (Fin 3) (Equiv.swap 1 2) h.unit =
      pullU R ![some 0, some 2, some 1] h.unit := by
    rw [permAut_apply]
    exact congrArg (fun f => pullU R f h.unit) (by decide)
  have t2 : permAut R (Fin 3) (Equiv.swap 1 2)
      (pullU R ![some 0, some 1, none] (rMatrix R (0 : Fin 2) 1)) =
      pullU R ![some 0, none, some 1] (rMatrix R (0 : Fin 2) 1) :=
    permAut_pullU_eq R _ _ _ (by decide) _
  have t3 : permAut R (Fin 3) (Equiv.swap 1 2)
      (pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1)) =
      pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1) := by
    rw [permAut_pullU_eq R _ _ ![none, some 1, some 0] (by decide)]
    exact hp.pullU_swap ![none, some 0, some 1] ![none, some 1, some 0] (by decide)
  have t4 : permAut R (Fin 3) (Equiv.swap 1 2) (pullU R ![some 0, some 2, some 1] h.unit) =
      h.unit := by
    rw [permAut_pullU_eq R _ _ (some : Fin 3 → Option (Fin 3)) (by decide), pullU_some]
  rw [map_mul, map_mul, map_inv, map_pow, t1, t2, t3, t4, ← h.double_braiding_three]
  group

end Three

namespace BraidRep

/-- Forgetting the last slot of `cab n i` gives `nest n i`. -/
theorem cab_bind_nest (n i : ℕ) (c : Fin n) :
    (cab n i c).bind ![some 0, some 1, none] = nest n i c := by
  unfold cab nest
  split_ifs <;> first | omega | rfl

/-- Merging the first two slots of `cab n i` gives `nest n (i + 1)`. -/
theorem cab_bind_nest_succ (n i : ℕ) (c : Fin n) :
    (cab n i c).bind ![some 0, some 0, some 1] = nest n (i + 1) c := by
  unfold cab nest
  split_ifs <;> first | omega | rfl

/-- Forgetting the first slot of `cab n i` gives `pair n i`. -/
theorem cab_bind_pair (n i : ℕ) (c : Fin n) :
    (cab n i c).bind ![none, some 0, some 1] = pair n i c := by
  unfold cab pair
  split_ifs <;> first | omega | rfl

/-- The transposition of the places `i` and `i + 1` exchanges the last two slots of
`cab n i`. -/
theorem cab_adjSwap {n : ℕ} (i : Fin (n - 1)) (c : Fin n) :
    cab n i.val ((adjSwap n i).symm c) = (cab n i.val c).bind ![some 0, some 2, some 1] := by
  unfold cab
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

section Gen

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- In a semidirect product, `(a g) e (a g) = (a * g(e) * g(a)) g²`. -/
theorem inl_mul_inr_mul_inl_mul {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}
    (a e : N) (g : G) :
    (inl a * inr g * inl e * (inl a * inr g) : N ⋊[φ] G) =
      inl (a * φ g e * φ g a) * inr (g * g) := by
  rw [mul_assoc (inl a), inr_mul_inl, ← mul_assoc, ← mul_assoc, mul_assoc _ (inr g) (inl a),
    inr_mul_inl, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc, ← map_mul]

/-- **The step of the Jucys–Murphy recursion.**  In the braid representation of an associator,
the generator of the strands `i`, `i + 1` conjugates-squares the double braiding of the strand
`i` with the strands below it into the double braiding of the strand `i + 1` with the strands
below it: `g_i * E_i * g_i = E_{i+1}`, where `E_j` is `R²` with its first strand replaced by the
strands `0, …, j - 1` and its second strand placed on the strand `j`. -/
theorem gen_mul_inl_mul_gen (h : IsAssociator R Φ) (n : ℕ) (i : Fin (n - 1)) :
    gen h.unit (rMatrix R (0 : Fin 2) 1) n i *
        inl (pullU R (nest n i.val) (rMatrix R (0 : Fin 2) 1 ^ 2)) *
        gen h.unit (rMatrix R (0 : Fin 2) 1) n i =
      inl (pullU R (nest n (i.val + 1)) (rMatrix R (0 : Fin 2) 1 ^ 2)) := by
  have hswap : ∀ o : Option (Fin 3),
      o.bind ![some 0, some 2, some 1] = o.map (Equiv.swap (1 : Fin 3) 2).symm := by decide
  have hP := permAut_pullU_of_comp (R := R) (cab n i.val) (adjSwap n i) (Equiv.swap 1 2)
    (fun c => (cab_adjSwap i c).trans (hswap _))
  have hs : adjSwap n i * adjSwap n i = 1 := by
    unfold adjSwap
    exact Equiv.swap_mul_self _ _
  have e1 : pullU R (pair n i.val) (rMatrix R (0 : Fin 2) 1) =
      pullU R (cab n i.val) (pullU R ![none, some 0, some 1] (rMatrix R (0 : Fin 2) 1)) :=
    (pullU_pullU_eq R _ _ _ (cab_bind_pair n i.val) _).symm
  have e2 : pullU R (nest n i.val) (rMatrix R (0 : Fin 2) 1 ^ 2) =
      pullU R (cab n i.val) (pullU R ![some 0, some 1, none] (rMatrix R (0 : Fin 2) 1) ^ 2) := by
    rw [← map_pow, pullU_pullU_eq R _ _ _ (cab_bind_nest n i.val)]
  have e3 : pullU R (nest n (i.val + 1)) (rMatrix R (0 : Fin 2) 1 ^ 2) =
      pullU R (cab n i.val) (pullU R ![some 0, some 0, some 1] (rMatrix R (0 : Fin 2) 1) ^ 2) := by
    rw [← map_pow, pullU_pullU_eq R _ _ _ (cab_bind_nest_succ n i.val)]
  rw [gen_eq, e1, e2, e3, hP, ← map_inv, ← map_mul, ← map_mul, inl_mul_inr_mul_inl_mul, hs,
    map_one, mul_one, hP, hP, ← map_mul, ← map_mul, h.gen_mul_sq_mul_gen_three]

end Gen

end BraidRep

namespace BraidRep

variable (R : Type*) [CommRing R]

/-- The sum of the chords between two distinct strands. -/
noncomputable def allChords (n : ℕ) : CompletedChordAlgebra R (Fin n) :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then ofDiagram R (Diagram.chord i j) else 0

/-- The sum of all chords between distinct strands is the sum, over the strands `j`, of the
chords from the strands below `j` to `j`. -/
theorem allChords_eq_sum_chordSum (n : ℕ) : allChords R n = ∑ j : Fin n, chordSum R j := by
  unfold allChords chordSum
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm

end BraidRep

section Main

open BraidRep

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The Jucys–Murphy braids in the braid representation of an associator.**  The braid
`(σ_{k-1} ⋯ σ_0) (σ_0 ⋯ σ_{k-1})`, in which the strand `k` runs once around the strands below
it, goes to the element `R²` with its first strand replaced by the strands `0, …, k - 1` and
its second strand placed on the strand `k`; its permutation is trivial. -/
theorem braidRep_jucysMurphy (h : IsAssociator R Φ) {n k : ℕ} (hk : k < n) :
    braidRep h n (Garside.jucysMurphy (σNat n) 0 k) =
      inl (pullU R (nest n k) (rMatrix R (0 : Fin 2) 1 ^ 2)) := by
  induction k with
  | zero =>
    have e : Garside.jucysMurphy (σNat n) 0 0 = 1 := by simp [Garside.jucysMurphy]
    have e' : pullU R (nest n 0) (rMatrix R (0 : Fin 2) 1) = 1 :=
      pullU_rMatrix_eq_one R _ (Or.inl fun c => by
        unfold nest
        split_ifs <;> simp_all)
    rw [e, map_one, map_pow, e', one_pow, map_one]
  | succ k ih =>
    have hk' : k < n - 1 := by omega
    have e : Garside.jucysMurphy (σNat n) 0 (k + 1) =
        σ ⟨k, hk'⟩ * Garside.jucysMurphy (σNat n) 0 k * σ ⟨k, hk'⟩ := by
      unfold Garside.jucysMurphy
      rw [Garside.descRun_succ, Garside.ascRun_succ, zero_add, σNat_of_lt hk']
      simp only [mul_assoc]
    have hσ : braidRep h n (σ ⟨k, hk'⟩) = gen h.unit (rMatrix R (0 : Fin 2) 1) n ⟨k, hk'⟩ :=
      braidRepOfPair_σ _ n _
    rw [e, map_mul, map_mul, ih (by omega), hσ]
    exact gen_mul_inl_mul_gen h n ⟨k, hk'⟩

/-- The element `R²` with its first strand replaced by the strands `0, …, k - 1` and its second
strand placed on the strand `k` is the exponential of the sum of the chords from the strands
below `k` to the strand `k`. -/
theorem val_pullU_nest_rMatrix_sq {n k : ℕ} (hk : k < n) :
    (pullU R (nest n k) (rMatrix R (0 : Fin 2) 1 ^ 2)).val =
      GradedCompletion.exp (chordSum R (⟨k, hk⟩ : Fin n)) := by
  have h0 : Finset.univ.filter (fun a : Fin n => nest n k a = some 0) =
      Finset.univ.filter (· < (⟨k, hk⟩ : Fin n)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    unfold nest
    split_ifs <;> simp_all
  have h1 : Finset.univ.filter (fun a : Fin n => nest n k a = some 1) = {⟨k, hk⟩} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    unfold nest
    split_ifs <;> simp_all
    omega
  have hx : GradedCompletion.component (ChordAlgebra.degreePart R (Fin n)) 0
      (pull R (nest n k) (halfChord R (0 : Fin 2) 1)) = 0 := by
    rw [component_pull, component_zero_halfChord, map_zero]
  show pull R (nest n k) ((rMatrix R (0 : Fin 2) 1 ^ 2 : (CompletedChordAlgebra R (Fin 2))ˣ)).val
    = _
  rw [Units.val_pow_eq_pow_val, map_pow, pull_rMatrix, ← GradedCompletion.exp_nsmul hx,
    pull_halfChord, h0, h1]
  congr 1
  unfold chordSum
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_singleton]
  unfold halfChord
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_ofNat, ← map_ofNat (algebraMap ℚ R) 2,
    ← map_mul, mul_inv_cancel₀ (by norm_num), map_one, one_smul]

/-- The image of the full twist of the strands `0, …, k` in the braid representation of an
associator has trivial permutation, and its part in the completed algebra is the exponential of
the sum of the chords between these strands. -/
theorem exists_braidRep_fullTwist_eq_inl (h : IsAssociator R Φ) {n k : ℕ} (hk : k < n) :
    ∃ u : (CompletedChordAlgebra R (Fin n))ˣ,
      braidRep h n (Garside.fullTwist (σNat n) 0 k) = inl u ∧
        u.val = GradedCompletion.exp (∑ j : Fin n, if j.val ≤ k then chordSum R j else 0) := by
  induction k with
  | zero =>
    refine ⟨1, by rw [Garside.fullTwist_zero, map_one, map_one], ?_⟩
    have e : ∀ j : Fin n, (if j.val ≤ 0 then chordSum R j else 0) = 0 := by
      intro j
      split_ifs with hj
      · unfold chordSum
        refine Finset.sum_eq_zero fun i hi => ?_
        have := (Finset.mem_filter.mp hi).2
        rw [Fin.lt_def] at this
        omega
      · rfl
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_const_zero, GradedCompletion.exp_zero,
      Units.val_one]
  | succ k ih =>
    obtain ⟨u, hu, huv⟩ := ih (by omega)
    refine ⟨u * pullU R (nest n (k + 1)) (rMatrix R (0 : Fin 2) 1 ^ 2), ?_, ?_⟩
    · rw [(artinFamily_σNat n).fullTwist_succ (a := 0) (k := k) (by omega), map_mul, hu,
        braidRep_jucysMurphy h hk, ← map_mul]
    · have e1 : (∑ j : Fin n, if j.val ≤ k then chordSum R j else 0) =
          ∑ j : Fin n, (if j.val ≤ k then (1 : R) else 0) • chordSum R j :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      have e2 : chordSum R (⟨k + 1, hk⟩ : Fin n) =
          ∑ j : Fin n, (if j.val = k + 1 then (1 : R) else 0) • chordSum R j := by
        rw [Finset.sum_eq_single (⟨k + 1, hk⟩ : Fin n)]
        · simp
        · intro j _ hj
          rw [if_neg (fun hj' => hj (Fin.ext hj')), zero_smul]
        · intro hj
          exact absurd (Finset.mem_univ _) hj
      have e3 : (∑ j : Fin n, if j.val ≤ k + 1 then chordSum R j else 0) =
          ∑ j : Fin n, ((if j.val ≤ k then (1 : R) else 0) +
            (if j.val = k + 1 then (1 : R) else 0)) • chordSum R j :=
        Finset.sum_congr rfl fun j _ => by
          by_cases h1 : j.val ≤ k
          · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero, one_smul]
          · by_cases h2 : j.val = k + 1
            · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add, one_smul]
            · rw [if_neg (by omega), if_neg h1, if_neg h2, zero_add, zero_smul]
      rw [Units.val_mul, huv, val_pullU_nest_rMatrix_sq hk, e1, e2, e3,
        exp_sum_add_smul_chordSum]

/-- The part in the completed algebra of the image of the full twist of the strands `0, …, k`:
the exponential of the sum of the chords between these strands. -/
theorem val_left_braidRep_fullTwist (h : IsAssociator R Φ) {n k : ℕ} (hk : k < n) :
    (braidRep h n (Garside.fullTwist (σNat n) 0 k)).left.val =
      GradedCompletion.exp (∑ j : Fin n, if j.val ≤ k then chordSum R j else 0) := by
  obtain ⟨u, hu, huv⟩ := exists_braidRep_fullTwist_eq_inl h hk
  rw [hu, left_inl, huv]

/-- **The full twist in the braid representation of an associator.**  On `m + 1` strands the
part in the completed algebra of the image of the full twist is the exponential of the sum of
all chords between distinct strands. -/
theorem val_left_braidRep_fullTwist_top (h : IsAssociator R Φ) (m : ℕ) :
    (braidRep h (m + 1) (Garside.fullTwist (σNat (m + 1)) 0 m)).left.val =
      GradedCompletion.exp (allChords R (m + 1)) := by
  rw [val_left_braidRep_fullTwist h (Nat.lt_succ_self m), allChords_eq_sum_chordSum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => if_pos (Nat.lt_succ_iff.1 j.isLt)

/-- **The power `m + 1` of the coil in the braid representation of an associator.**  The coil
`σ_0 σ_1 ⋯ σ_{m-1}` on `m + 1` strands to the power `m + 1` is the full twist, whose image has
as its part in the completed algebra the exponential of the sum of all chords between distinct
strands. -/
theorem BraidRep.left_braidRep_coil_pow (h : IsAssociator R Φ) (m : ℕ) :
    (braidRep h (m + 1) (coil m ^ (m + 1))).left.val =
      GradedCompletion.exp (allChords R (m + 1)) := by
  have e : coil m ^ (m + 1) = Garside.fullTwist (σNat (m + 1)) 0 m := by
    rw [coil_eq_ascProd, Garside.fullTwist_zero_left]
    exact (artinFamily_σNat (m + 1)).ascProd_pow_succ_eq le_rfl
  rw [e]
  exact val_left_braidRep_fullTwist_top h m

end Main

end StrandChord
