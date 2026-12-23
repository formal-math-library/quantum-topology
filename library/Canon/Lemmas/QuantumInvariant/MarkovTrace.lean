/-
The Markov trace of a solution of the Yang–Baxter equation in matrix form.
-/
import Canon.QuantumInvariant.LinkValue
import Canon.Braid.Stabilisation
import Canon.Lemmas.Braid.Stabilisation
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.ColoredJones.ColouredBraidRep

/-!
# The Markov trace of an enhanced Yang–Baxter matrix

Let `c` be an invertible matrix on the tensor square of a space with basis `ι` that satisfies
the Yang–Baxter equation, and `G` a matrix such that `c` commutes with `G ⊗ G` and the partial
traces over the second factor of `(1 ⊗ G) c` and `(1 ⊗ G) c⁻¹` are the scalars `a` and `a⁻¹`.
Then the trace of `G ^ ⊗n` times the operator of a braid word, divided by `a` to the writhe of
the word, takes the same value on words whose braids are Markov equivalent.

The operator `siteOp i X` on the slots of a letter is the operator `SiteMatrix.pair` on two
sites, so the operators of one letter multiply and those of letters that are not neighbours
commute.  The Yang–Baxter equation, given on three slots, is carried to any three sites by
`QuantumInvariant.embedOp`, the operator on a tensor power that acts by a given operator on the
factors picked out by an injective map of sites.  Hence the braid group acts on the tensor
power (`QuantumInvariant.braidUnit`), the operator of a word being the inverse of the operator
of its braid.  The tensor power of `G` commutes with this action, which gives the invariance
under conjugation, and the trace over the last factor of the operator of a stabilised braid is
computed by `SiteMatrix.trace_extend_mul`.

## Main definitions

* `QuantumInvariant.embedOp φ A`: the operator `A` on the factors at the sites `φ a`.
* `QuantumInvariant.braidUnit c hc hybe n`: the action of the braid group on `n` strands.

## Main results

* `QuantumInvariant.siteOp_braid`: the braid relation for neighbouring letters.
* `QuantumInvariant.powOp_commute_pair`: the tensor power of `G` commutes with the operator on
  two sites of a matrix that commutes with `G ⊗ G`.
* `QuantumInvariant.trace_powOp_mul_pair_mul_extend`: the trace of a stabilisation.
* `QuantumInvariant.trace_wordOp_eq_of_markovEquiv`: the normalised trace is a Markov function.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

section Embed

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- The operator on the tensor power over the sites `κ'` that acts by the operator `A` of the
tensor power over the sites `κ` on the factors at the sites `φ a`, and by the identity on the
factors at the sites outside the range of `φ`. -/
def embedOp (φ : κ → κ') (A : Matrix (κ → ι) (κ → ι) K) : Matrix (κ' → ι) (κ' → ι) K :=
  Matrix.of fun f g => if ∀ j, (∀ a, φ a ≠ j) → f j = g j then A (f ∘ φ) (g ∘ φ) else 0

omit [Fintype ι] [DecidableEq κ] in
/-- Entries of `embedOp`. -/
theorem embedOp_apply (φ : κ → κ') (A : Matrix (κ → ι) (κ → ι) K) (f g : κ' → ι) :
    embedOp φ A f g = if ∀ j, (∀ a, φ a ≠ j) → f j = g j then A (f ∘ φ) (g ∘ φ) else 0 :=
  rfl

/-- `embedOp` along an injective map of sites is multiplicative. -/
theorem embedOp_mul {φ : κ → κ'} (hφ : Function.Injective φ) (A B : Matrix (κ → ι) (κ → ι) K) :
    embedOp φ (A * B) = embedOp φ A * embedOp φ B := by
  ext f g
  rw [Matrix.mul_apply, embedOp_apply]
  by_cases hfg : ∀ j, (∀ a, φ a ≠ j) → f j = g j
  · rw [if_pos hfg, Matrix.mul_apply]
    refine Fintype.sum_of_injective (fun t : κ → ι => Function.extend φ t f) ?_ _ _ ?_ ?_
    · intro t t' h
      funext a
      have h1 := congrFun h (φ a)
      simpa only [hφ.extend_apply] using h1
    · intro h hh
      rw [embedOp_apply]
      by_cases h1 : ∀ j, (∀ a, φ a ≠ j) → f j = h j
      · exfalso
        apply hh
        refine ⟨h ∘ φ, funext fun j => ?_⟩
        change Function.extend φ (h ∘ φ) f j = h j
        by_cases hj : ∃ a, φ a = j
        · obtain ⟨a, rfl⟩ := hj
          rw [hφ.extend_apply]
          rfl
        · rw [Function.extend_apply' _ _ _ hj]
          exact h1 j fun a ha => hj ⟨a, ha⟩
      · rw [if_neg h1, zero_mul]
    · intro t
      have e1 : Function.extend φ t f ∘ φ = t := Function.extend_comp hφ t f
      rw [embedOp_apply, embedOp_apply, e1, if_pos, if_pos]
      · intro j hj
        rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha]
        exact hfg j hj
      · intro j hj
        rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha]
  · rw [if_neg hfg]
    symm
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [embedOp_apply, embedOp_apply]
    by_cases h1 : ∀ j, (∀ a, φ a ≠ j) → f j = h j
    · by_cases h2 : ∀ j, (∀ a, φ a ≠ j) → h j = g j
      · exact absurd (fun j hj => (h1 j hj).trans (h2 j hj)) hfg
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

omit [Fintype ι] in
/-- `embedOp` along an injective map of sites carries the operator on the two sites `p`, `q` to
the operator on the two images of these sites. -/
theorem embedOp_pair {φ : κ → κ'} (hφ : Function.Injective φ) (p q : κ)
    (X : Matrix (ι × ι) (ι × ι) K) : embedOp φ (pair p q X) = pair (φ p) (φ q) X := by
  ext f g
  rw [embedOp_apply, pair_apply, pair_apply]
  by_cases hC : ∀ j, j ≠ φ p → j ≠ φ q → f j = g j
  · have hA : ∀ j, (∀ a, φ a ≠ j) → f j = g j := fun j hj => hC j (hj p).symm (hj q).symm
    have hB : ∀ l, l ≠ p → l ≠ q → (f ∘ φ) l = (g ∘ φ) l := fun l hl hl' =>
      hC (φ l) (fun h => hl (hφ h)) fun h => hl' (hφ h)
    rw [if_pos hC, if_pos hA, if_pos hB]
    rfl
  · rw [if_neg hC]
    by_cases hA : ∀ j, (∀ a, φ a ≠ j) → f j = g j
    · rw [if_pos hA, if_neg]
      intro hB
      apply hC
      intro j hj hj'
      by_cases hr : ∃ a, φ a = j
      · obtain ⟨a, rfl⟩ := hr
        exact hB a (fun h => hj (by rw [h])) fun h => hj' (by rw [h])
      · exact hA j fun a ha => hr ⟨a, ha⟩
    · rw [if_neg hA]

/-- The braid relation for the operators of a matrix on the pairs of three different sites
follows from the braid relation on the three sites `0`, `1`, `2`. -/
theorem pair_braid_of_three {c : Matrix (ι × ι) (ι × ι) K}
    (h : pair (0 : Fin 3) 1 c * pair (1 : Fin 3) 2 c * pair (0 : Fin 3) 1 c =
      pair (1 : Fin 3) 2 c * pair (0 : Fin 3) 1 c * pair (1 : Fin 3) 2 c)
    {p q r : κ'} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    pair p q c * pair q r c * pair p q c = pair q r c * pair p q c * pair q r c := by
  have hφ : Function.Injective ![p, q, r] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp at hab; tauto)
  have h1 := congrArg (embedOp ![p, q, r]) h
  simpa only [embedOp_mul hφ, embedOp_pair hφ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using h1

end Embed

section Site

variable {n : ℕ}

/-- The first of the two slots that the letter `i` acts on. -/
def fstSlot (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

/-- The second of the two slots that the letter `i` acts on. -/
def sndSlot (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

/-- The two slots of a letter are different. -/
theorem fstSlot_ne_sndSlot (i : Fin (n - 1)) : fstSlot i ≠ sndSlot i := fun h => by
  have h1 := congrArg Fin.val h
  simp [fstSlot, sndSlot] at h1

omit [Fintype ι] in
/-- The operator of a matrix on the slots of a letter is the operator on a pair of sites. -/
theorem siteOp_eq_pair (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) :
    siteOp i X = pair (fstSlot i) (sndSlot i) X := by
  ext f g
  rw [pair_apply]
  unfold siteOp
  rw [Matrix.of_apply]
  by_cases h : ∀ l, l ≠ fstSlot i → l ≠ sndSlot i → f l = g l
  · rw [if_pos h, if_pos fun l h1 h2 => h l (fun hh => h1 (congrArg Fin.val hh)) fun hh =>
      h2 (congrArg Fin.val hh)]
    rfl
  · rw [if_neg h, if_neg fun h' => h fun l h1 h2 => h' l (fun hh => h1 (Fin.ext hh)) fun hh =>
      h2 (Fin.ext hh)]

/-- The operator on the slots of a letter is multiplicative in the matrix. -/
theorem siteOp_mul (i : Fin (n - 1)) (X Y : Matrix (ι × ι) (ι × ι) K) :
    siteOp i (X * Y) = siteOp i X * siteOp i Y := by
  rw [siteOp_eq_pair, siteOp_eq_pair, siteOp_eq_pair, pair_mul (fstSlot_ne_sndSlot i)]

omit [Fintype ι] in
/-- The operator of the identity matrix on the slots of a letter is the identity. -/
theorem siteOp_one (i : Fin (n - 1)) : siteOp i (1 : Matrix (ι × ι) (ι × ι) K) = 1 := by
  rw [siteOp_eq_pair, pair_one]

/-- The operators on the slots of two letters that are not neighbours commute. -/
theorem siteOp_commute {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val)
    (X Y : Matrix (ι × ι) (ι × ι) K) : Commute (siteOp i X) (siteOp j Y) := by
  rw [siteOp_eq_pair, siteOp_eq_pair]
  refine pair_commute (fstSlot_ne_sndSlot i) (fstSlot_ne_sndSlot j) ?_ ?_ ?_ ?_ X Y <;>
  · intro hh
    have h1 := congrArg Fin.val hh
    simp only [fstSlot, sndSlot] at h1
    omega

/-- The braid relation for the operators of a matrix on the slots of two neighbouring letters
follows from the Yang–Baxter equation on three slots. -/
theorem siteOp_braid {c : Matrix (ι × ι) (ι × ι) K}
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
    {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    siteOp i c * siteOp j c * siteOp i c = siteOp j c * siteOp i c * siteOp j c := by
  have e0 : siteOp (n := 3) 0 c = pair (0 : Fin 3) 1 c := siteOp_eq_pair _ _
  have e1 : siteOp (n := 3) 1 c = pair (1 : Fin 3) 2 c := siteOp_eq_pair _ _
  rw [e0, e1] at hybe
  have hj : fstSlot j = sndSlot i := Fin.ext h.symm
  have hne : fstSlot i ≠ sndSlot j := fun hh => by
    have h1 := congrArg Fin.val hh
    simp only [fstSlot, sndSlot] at h1
    omega
  rw [siteOp_eq_pair, siteOp_eq_pair, hj]
  exact pair_braid_of_three hybe (fstSlot_ne_sndSlot i) hne (hj ▸ fstSlot_ne_sndSlot j)

end Site

section Power

variable {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- Entries of the tensor power of a matrix. -/
theorem powOp_apply (G : Matrix ι ι K) (f g : Fin n → ι) :
    powOp G f g = ∏ j, G (f j) (g j) :=
  rfl

/-- A product over all sites splits off the factors at two different sites. -/
theorem prod_eq_mul_mul_prod_erase {κ : Type*} [Fintype κ] [DecidableEq κ] {p q : κ}
    (hpq : p ≠ q) (F : κ → K) :
    ∏ j, F j = F p * F q * ∏ j ∈ (Finset.univ.erase p).erase q, F j := by
  rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ p),
    ← Finset.mul_prod_erase (Finset.univ.erase p) F
      (Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ q⟩), mul_assoc]

/-- Entries of the product of the tensor power of `G` and the operator of `X` on two different
sites: the entries of `(G ⊗ G) X` at the labels of the two sites, times the entries of `G` at
the labels of the other sites. -/
theorem powOp_mul_pair_apply (G : Matrix ι ι K) (X : Matrix (ι × ι) (ι × ι) K) {p q : Fin n}
    (hpq : p ≠ q) (f g : Fin n → ι) :
    (powOp G * pair p q X : Matrix (Fin n → ι) (Fin n → ι) K) f g =
      (∏ j ∈ (Finset.univ.erase p).erase q, G (f j) (g j)) *
        ((G ⊗ₖ G) * X) (f p, f q) (g p, g q) := by
  have key := sum_agree_two hpq g fun h => powOp G f h * X (h p, h q) (g p, g q)
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun h _ => ?_).trans
    (key.trans (Finset.sum_congr rfl fun xy _ => ?_))
  · rw [pair_apply]
    by_cases hh : ∀ l, l ≠ p → l ≠ q → h l = g l
    · rw [if_pos hh, if_pos fun l h1 h2 => (hh l h1 h2).symm]
    · rw [if_neg hh, if_neg fun h' => hh fun l h1 h2 => (h' l h1 h2).symm, mul_zero]
  obtain ⟨x, y⟩ := xy
  have e : powOp G f (Function.update (Function.update g p x) q y) =
      G (f p) x * G (f q) y * ∏ j ∈ (Finset.univ.erase p).erase q, G (f j) (g j) := by
    rw [powOp_apply, prod_eq_mul_mul_prod_erase hpq, Function.update_self,
      Function.update_of_ne hpq, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjq : j ≠ q := (Finset.mem_erase.1 hj).1
    have hjp : j ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    rw [Function.update_of_ne hjq, Function.update_of_ne hjp]
  rw [e, Function.update_self, Function.update_of_ne hpq, Function.update_self,
    Matrix.kronecker_apply]
  ring

/-- Entries of the product of the operator of `X` on two different sites and the tensor power
of `G`: the entries of `X (G ⊗ G)` at the labels of the two sites, times the entries of `G` at
the labels of the other sites. -/
theorem pair_mul_powOp_apply (G : Matrix ι ι K) (X : Matrix (ι × ι) (ι × ι) K) {p q : Fin n}
    (hpq : p ≠ q) (f g : Fin n → ι) :
    (pair p q X * powOp G : Matrix (Fin n → ι) (Fin n → ι) K) f g =
      (∏ j ∈ (Finset.univ.erase p).erase q, G (f j) (g j)) *
        (X * (G ⊗ₖ G)) (f p, f q) (g p, g q) := by
  have key := sum_agree_two hpq f fun h => X (f p, f q) (h p, h q) * powOp G h g
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun h _ => ?_).trans
    (key.trans (Finset.sum_congr rfl fun xy _ => ?_))
  · rw [pair_apply]
    by_cases hh : ∀ l, l ≠ p → l ≠ q → f l = h l
    · rw [if_pos hh, if_pos hh]
    · rw [if_neg hh, if_neg hh, zero_mul]
  obtain ⟨x, y⟩ := xy
  have e : powOp G (Function.update (Function.update f p x) q y) g =
      G x (g p) * G y (g q) * ∏ j ∈ (Finset.univ.erase p).erase q, G (f j) (g j) := by
    rw [powOp_apply, prod_eq_mul_mul_prod_erase hpq, Function.update_self,
      Function.update_of_ne hpq, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hjq : j ≠ q := (Finset.mem_erase.1 hj).1
    have hjp : j ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    rw [Function.update_of_ne hjq, Function.update_of_ne hjp]
  rw [e, Function.update_self, Function.update_of_ne hpq, Function.update_self,
    Matrix.kronecker_apply]
  ring

/-- The tensor power of `G` commutes with the operator on two sites of a matrix that commutes
with `G ⊗ G`. -/
theorem powOp_commute_pair {G : Matrix ι ι K} {X : Matrix (ι × ι) (ι × ι) K}
    (hX : X * (G ⊗ₖ G) = (G ⊗ₖ G) * X) {p q : Fin n} (hpq : p ≠ q) :
    Commute (powOp G) (pair p q X) := by
  ext f g
  rw [powOp_mul_pair_apply G X hpq, pair_mul_powOp_apply G X hpq, hX]

/-- The tensor power of `G` on `m + 1` factors is the tensor power on the first `m` factors
followed by `G` on the last factor. -/
theorem powOp_succ {m : ℕ} (G : Matrix ι ι K) (l : Fin m) :
    (powOp G : Matrix (Fin (m + 1) → ι) (Fin (m + 1) → ι) K) =
      extend (powOp G) * pair l.castSucc (Fin.last m) ((1 : Matrix ι ι K) ⊗ₖ G) := by
  have hne : l.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last l).ne
  ext f g
  have key := sum_agree_two hne g fun h : Fin (m + 1) → ι =>
    extend (powOp G) f h *
      ((1 : Matrix ι ι K) ⊗ₖ G) (h l.castSucc, h (Fin.last m)) (g l.castSucc, g (Fin.last m))
  rw [Matrix.mul_apply]
  refine Eq.symm ((Finset.sum_congr rfl fun h _ => ?_).trans (key.trans ?_))
  · rw [pair_apply]
    by_cases hh : ∀ j, j ≠ l.castSucc → j ≠ Fin.last m → h j = g j
    · rw [if_pos hh, if_pos fun j h1 h2 => (hh j h1 h2).symm]
    · rw [if_neg hh, if_neg fun h' => hh fun j h1 h2 => (h' j h1 h2).symm, mul_zero]
  · rw [Finset.sum_eq_single (g l.castSucc, f (Fin.last m))]
    · rw [Function.update_eq_self, Function.update_self, Function.update_of_ne hne,
        Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, extend_apply, Function.update_self,
        if_pos rfl, Fin.init_update_last, powOp_apply, powOp_apply, Fin.prod_univ_castSucc]
      rfl
    · rintro ⟨x, y⟩ _ hxy
      rw [Function.update_self, Function.update_of_ne hne, Function.update_self,
        Matrix.kronecker_apply, extend_apply, Function.update_self]
      by_cases hx : x = g l.castSucc
      · have hy : f (Fin.last m) ≠ y := fun hy => hxy (by rw [hx, hy])
        rw [if_neg hy, zero_mul]
      · rw [Matrix.one_apply_ne hx, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The trace of the tensor power of `G` times an operator on the two last factors times an
operator on the first factors: if the partial trace over the second factor of `(1 ⊗ G) X` is
the scalar `b`, the two last factors contribute the factor `b`. -/
theorem trace_powOp_mul_pair_mul_extend {m : ℕ} (G : Matrix ι ι K)
    (X : Matrix (ι × ι) (ι × ι) K) (b : K)
    (hX : ∀ x y, ∑ u, ∑ v, G v u * X (x, u) (y, v) = b * (1 : Matrix ι ι K) x y) (l : Fin m)
    (W : Matrix (Fin m → ι) (Fin m → ι) K) :
    (powOp G * (pair l.castSucc (Fin.last m) X * extend W)).trace = b * (powOp G * W).trace := by
  have hne : l.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last l).ne
  have hM : ∀ x y : ι, ∑ z, (((1 : Matrix ι ι K) ⊗ₖ G) * X) (x, z) (y, z) * (fun _ => (1 : K)) z =
      if x = y then b else 0 := by
    intro x y
    have e : ∀ z, (((1 : Matrix ι ι K) ⊗ₖ G) * X) (x, z) (y, z) =
        ∑ u, G z u * X (x, u) (y, z) := by
      intro z
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [Matrix.kronecker_apply, Matrix.one_apply_ne hx'.symm, zero_mul, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [e, mul_one]
    rw [Finset.sum_comm, hX, Matrix.one_apply]
    split_ifs <;> simp
  have hpt := ptraceLast_pair_mul_diagonal l (((1 : Matrix ι ι K) ⊗ₖ G) * X) (fun _ => 1)
    (fun _ => 1) b hM
  have hd : (Matrix.diagonal fun _ : Fin (m + 1) → ι => (1 : K) * 1) = 1 := by
    rw [mul_one, Matrix.diagonal_one]
  rw [hd, Matrix.mul_one, Matrix.diagonal_one] at hpt
  rw [powOp_succ G l, Matrix.mul_assoc, ← Matrix.mul_assoc (pair _ _ _), ← pair_mul hne,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← extend_mul,
    trace_extend_mul, hpt, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm]

/-- The inverse of an invertible matrix that commutes with `G ⊗ G` commutes with `G ⊗ G`. -/
theorem inv_mul_kronecker_comm {c : Matrix (ι × ι) (ι × ι) K} {G : Matrix ι ι K}
    (hc : IsUnit c.det) (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c) :
    c⁻¹ * (G ⊗ₖ G) = (G ⊗ₖ G) * c⁻¹ := by
  calc c⁻¹ * (G ⊗ₖ G) = c⁻¹ * ((G ⊗ₖ G) * c) * c⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv c hc, Matrix.mul_one]
    _ = (G ⊗ₖ G) * c⁻¹ := by
        rw [← hG, ← Matrix.mul_assoc c⁻¹, Matrix.nonsing_inv_mul c hc, Matrix.one_mul]

end Power

section Rep

variable {n : ℕ} (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)

/-- The operator of `c⁻¹` on the slots of a letter, as a unit of the ring of matrices: its
inverse is the operator of `c`. -/
noncomputable def siteUnit (i : Fin (n - 1)) : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ where
  val := siteOp i c⁻¹
  inv := siteOp i c
  val_inv := by rw [← siteOp_mul, Matrix.nonsing_inv_mul c hc, siteOp_one]
  inv_val := by rw [← siteOp_mul, Matrix.mul_nonsing_inv c hc, siteOp_one]

variable (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
  siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)

/-- The representation of the braid group on `n` strands on the `n`-fold tensor power that
sends a generator to the operator of `c⁻¹` on its two slots.  The operator `wordOp c w` of a
braid word is the inverse of the value of this representation on the braid of the word. -/
noncomputable def braidUnit (n : ℕ) :
    Braid.BraidGroup n →* (Matrix (Fin n → ι) (Fin n → ι) K)ˣ :=
  Braid.BraidGroup.lift (siteUnit c hc)
    (fun i j h => Units.ext (siteOp_commute h c⁻¹ c⁻¹).eq)
    (fun i j h => by
      have h1 : (siteUnit c hc i)⁻¹ * (siteUnit c hc j)⁻¹ * (siteUnit c hc i)⁻¹ =
          (siteUnit c hc j)⁻¹ * (siteUnit c hc i)⁻¹ * (siteUnit c hc j)⁻¹ :=
        Units.ext (siteOp_braid hybe h)
      have h2 := congrArg Inv.inv h1
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using h2)

/-- The operator of a braid word is the inverse of the value of the representation `braidUnit`
on the braid of the word. -/
theorem val_inv_braidUnit_mk (w : List (Fin (n - 1) × Bool)) :
    ((braidUnit c hc hybe n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ :
      (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val = wordOp c w := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one, inv_one, Units.val_one]
    rfl
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [hx, map_mul, map_mul, mul_inv_rev, Units.val_mul, ih]
    change _ = wordOp c w * siteOp x.1 (if x.2 then c else c⁻¹)
    congr 1
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, map_inv, inv_inv, Braid.BraidGroup.mk_of, braidUnit,
        Braid.BraidGroup.lift_σ]
      rfl
    · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h1, Braid.BraidGroup.mk_of, braidUnit, Braid.BraidGroup.lift_σ]
      rfl

variable {G : Matrix ι ι K}

/-- The tensor power of `G` commutes with the operator of every braid when `c` commutes with
`G ⊗ G`. -/
theorem powOp_commute_braidUnit (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c) (γ : Braid.BraidGroup n) :
    Commute (powOp G) (braidUnit c hc hybe n γ).val := by
  have hmem : γ ∈ Subgroup.closure
      (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → Braid.BraidGroup n)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    trivial
  induction hmem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [braidUnit, Braid.BraidGroup.lift_σ]
    change Commute (powOp G) (siteOp i c⁻¹)
    rw [siteOp_eq_pair]
    exact powOp_commute_pair (inv_mul_kronecker_comm hc hG) (fstSlot_ne_sndSlot i)
  | one => rw [map_one]; exact Commute.one_right _
  | mul x y _ _ hx hy => rw [map_mul, Units.val_mul]; exact hx.mul_right hy
  | inv x _ hx => rw [map_inv]; exact Commute.units_inv_right hx

/-- The trace of the tensor power of `G` times the operator of a braid is invariant under
conjugation of the braid. -/
theorem trace_powOp_mul_braidUnit_conj (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c)
    (α γ : Braid.BraidGroup n) :
    (powOp G * ((braidUnit c hc hybe n (α⁻¹ * γ * α))⁻¹ :
      (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val).trace =
    (powOp G * ((braidUnit c hc hybe n γ)⁻¹ : (Matrix (Fin n → ι) (Fin n → ι) K)ˣ).val).trace := by
  have hcomm := (powOp_commute_braidUnit c hc hybe hG α⁻¹).eq
  rw [map_mul, map_mul, mul_inv_rev, mul_inv_rev, map_inv, inv_inv, Units.val_mul, Units.val_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_inv, hcomm, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, ← map_mul,
    mul_inv_cancel, map_one, Units.val_one, Matrix.mul_one, Matrix.trace_mul_comm]

/-- The operator of a braid on `n` strands, seen as a braid on `n + 1` strands, acts by the
identity on the last tensor factor. -/
theorem braidUnit_inclSucc (γ : Braid.BraidGroup n) :
    braidUnit c hc hybe (n + 1) (Braid.BraidGroup.inclSucc n γ) =
      Units.map (extendHom (k := K) (I := ι) (m := n)) (braidUnit c hc hybe n γ) := by
  have h : (braidUnit c hc hybe (n + 1)).comp (Braid.BraidGroup.inclSucc n) =
      (Units.map (extendHom (k := K) (I := ι) (m := n))).comp (braidUnit c hc hybe n) := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Braid.BraidGroup.inclSucc_σ, braidUnit,
      Braid.BraidGroup.lift_σ, braidUnit, Braid.BraidGroup.lift_σ]
    change siteOp _ c⁻¹ = extend (siteOp i c⁻¹)
    rw [siteOp_eq_pair, siteOp_eq_pair, extend_pair]
    rfl
  exact DFunLike.congr_fun h γ

/-- The operator of the stabilisation `γ σ_{n+1}^{±1}` of a braid `γ` on `n + 1` strands: the
operator of `γ` on the first factors followed by the operator of `c` or of `c⁻¹` on the two last
factors. -/
theorem val_inv_braidUnit_stab (γ : Braid.BraidGroup (n + 1)) (δ : Braid.BraidGroup (n + 2)) :
    ((braidUnit c hc hybe (n + 2) (Braid.BraidGroup.inclSucc (n + 1) γ * δ))⁻¹ :
      (Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K)ˣ).val =
    ((braidUnit c hc hybe (n + 2) δ)⁻¹ : (Matrix (Fin (n + 2) → ι) (Fin (n + 2) → ι) K)ˣ).val *
      extend ((braidUnit c hc hybe (n + 1) γ)⁻¹ :
        (Matrix (Fin (n + 1) → ι) (Fin (n + 1) → ι) K)ˣ).val := by
  rw [map_mul, mul_inv_rev, Units.val_mul, braidUnit_inclSucc, ← map_inv]
  rfl

end Rep

/-- **Markov trace, linear algebra.** Let `c` be an invertible solution of the Yang–Baxter
equation that commutes with `G ⊗ G` and whose partial traces twisted by `G` are the scalars
`a` and `a⁻¹`.  Then `a ^ (-writhe) * trace (G ^ ⊗n * c-word)` takes the same value on braid
words with Markov equivalent braids. -/
theorem trace_wordOp_eq_of_markovEquiv (c : Matrix (ι × ι) (ι × ι) K) (G : Matrix ι ι K) (a : Kˣ)
    (hc : IsUnit c.det)
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
    (hG : c * (G ⊗ₖ G) = (G ⊗ₖ G) * c)
    (hpos : ∀ x y, ∑ u, ∑ v, G v u * c (x, u) (y, v) = (a : K) * (1 : Matrix ι ι K) x y)
    (hneg : ∀ x y, ∑ u, ∑ v, G v u * c⁻¹ (x, u) (y, v) =
      ((a⁻¹ : Kˣ) : K) * (1 : Matrix ι ι K) x y)
    {n n' : ℕ} (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩) :
    ((a ^ (-wordWrithe w) : Kˣ) : K) * (powOp G * wordOp c w).trace =
      ((a ^ (-wordWrithe w') : Kˣ) : K) * (powOp G * wordOp c w').trace := by
  have key := Braid.MarkovEquiv.eq_of_invariant
    (fun m γ => ((a ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum m γ)) : Kˣ) : K) *
      (powOp G * ((braidUnit c hc hybe m γ)⁻¹ : (Matrix (Fin m → ι) (Fin m → ι) K)ˣ).val).trace)
    ?_ ?_ ?_ h
  · simp only [val_inv_braidUnit_mk] at key
    exact key
  · intro m α γ
    have h1 := Braid.BraidGroup.exponentSum_conj α⁻¹ γ
    rw [inv_inv] at h1
    rw [h1, trace_powOp_mul_braidUnit_conj c hc hybe hG]
  · intro m γ
    have hσ : ((braidUnit c hc hybe (m + 2) (Braid.BraidGroup.σ (n := m + 2) (Fin.last m)))⁻¹ :
        (Matrix (Fin (m + 2) → ι) (Fin (m + 2) → ι) K)ˣ).val =
        pair (Fin.last m).castSucc (Fin.last (m + 1)) c := by
      rw [braidUnit, Braid.BraidGroup.lift_σ]
      change siteOp _ c = _
      rw [siteOp_eq_pair]
      rfl
    rw [Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ, val_inv_braidUnit_stab, hσ,
      trace_powOp_mul_pair_mul_extend G c a hpos, neg_add, zpow_add, zpow_neg_one, Units.val_mul,
      mul_assoc, ← mul_assoc ((a⁻¹ : Kˣ) : K), Units.inv_mul, one_mul]
  · intro m γ
    have hσ : ((braidUnit c hc hybe (m + 2) (Braid.BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹)⁻¹ :
        (Matrix (Fin (m + 2) → ι) (Fin (m + 2) → ι) K)ˣ).val =
        pair (Fin.last m).castSucc (Fin.last (m + 1)) c⁻¹ := by
      rw [map_inv, inv_inv, braidUnit, Braid.BraidGroup.lift_σ]
      change siteOp _ c⁻¹ = _
      rw [siteOp_eq_pair]
      rfl
    rw [Braid.BraidGroup.toAdd_exponentSum_inclSucc_mul_σ_inv, val_inv_braidUnit_stab, hσ,
      trace_powOp_mul_pair_mul_extend G c⁻¹ _ hneg, neg_sub, sub_eq_add_neg, add_comm, zpow_add,
      zpow_one, Units.val_mul, mul_assoc, ← mul_assoc (a : K), Units.mul_inv, one_mul]

end QuantumInvariant
