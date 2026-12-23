/-
The braid group representation of a twisted associator.
-/
import Canon.Lemmas.StrandChord.BraidRepSymbol

/-!
# The braid group representation of a twisted associator

Let `Φ` be an associator and `F` an invertible symmetric element of the completed algebra of
chord diagrams on two strands whose twist of `Φ` is again an associator.  On `n` strands let
`F_j` be `F` with its first strand replaced by the strands `0, …, j - 1` and its second strand
placed on the strand `j`, and let `P = F_{n-1} * ⋯ * F_1 * F_0`
(`StrandChord.BraidRep.nestProd`).  Then the braid group representation of the twisted associator
is the conjugate, in the semidirect product of the units of the completed algebra on `n` strands
with the permutations of the strands, of the representation of `Φ` by `P`
(`StrandChord.braidRep_twist`): on the units this reads
`left' β = P⁻¹ * left β * (β · P)` (`StrandChord.left_braidRep_twist`).

The proof is a computation with the generators.  The associator of the twist, cabled to the
place `i`, is `F_{i,i+1}⁻¹ * F_{(<i),(i,i+1)}⁻¹ * Φ_i * F_{i+1} * F_i`
(`StrandChord.BraidRep.pullU_cab_twist`); the first two factors commute with `R_i * s_i`, because
`R` is central on two strands, `F` is symmetric and a cabled element commutes with the elements
on the strands of one cable.  The other factors `F_j` of `P` commute with the generator `σ i` of
the representation of `Φ`: for `j < i` they lie on the strands of the first cable of `Φ_i`, and
for `i + 1 < j` the strands `0, …, i + 1` all lie in the first cable of `F_j`.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

namespace BraidRep

/-- The strands `0, …, j - 1` lie over the strand `0`, and the strand `j` over the strand `1`. -/
def nest (n j : ℕ) : Fin n → Option (Fin 2) := fun c =>
  if c.val < j then some 0 else if c.val = j then some 1 else none

/-- The strands `0, …, i - 1` lie over the strand `0`, and the strands `i` and `i + 1` over the
strand `1`. -/
def nestPair (n i : ℕ) : Fin n → Option (Fin 2) := fun c =>
  if c.val < i then some 0 else if c.val = i then some 1 else if c.val = i + 1 then some 1
  else none

/-- Forgetting the first strand of `cab n i` gives `pair n i`. -/
theorem cab_bind_insertNth_zero (n i : ℕ) :
    (fun c => (cab n i c).bind (Fin.insertNth 0 none fun a => some a)) = pair n i := by
  funext c
  unfold cab pair
  split_ifs <;> first | omega | rfl

/-- Merging the last two strands of `cab n i` gives `nestPair n i`. -/
theorem cab_bind_predAbove_one (n i : ℕ) :
    (fun c => (cab n i c).bind fun a => some ((1 : Fin 2).predAbove a)) = nestPair n i := by
  funext c
  unfold cab nestPair
  split_ifs <;> first | omega | rfl

/-- Merging the first two strands of `cab n i` gives `nest n (i + 1)`. -/
theorem cab_bind_predAbove_zero (n i : ℕ) :
    (fun c => (cab n i c).bind fun a => some ((0 : Fin 2).predAbove a)) = nest n (i + 1) := by
  funext c
  unfold cab nest
  split_ifs <;> first | omega | rfl

/-- Forgetting the last strand of `cab n i` gives `nest n i`. -/
theorem cab_bind_insertNth_two (n i : ℕ) :
    (fun c => (cab n i c).bind (Fin.insertNth 2 none fun a => some a)) = nest n i := by
  funext c
  unfold cab nest
  split_ifs <;> first | omega | rfl


section Commute

variable (n : ℕ) (i : Fin (n - 1))

/-- For `j < i`, every strand on which `nest n j` is defined lies over the strand `0` of
`cab n i`. -/
theorem cab_eq_some_zero_of_nest_ne_none {j : ℕ} (hj : j < i.val) (a : Fin n)
    (h : nest n j a ≠ none) : cab n i.val a = some 0 := by
  unfold nest at h
  unfold cab
  split_ifs at h ⊢ <;> first | omega | rfl | exact absurd rfl h

/-- For `j < i`, no strand lies in the domains of both `nest n j` and `pair n i`. -/
theorem nest_eq_none_or_pair_eq_none {j : ℕ} (hj : j < i.val) (a : Fin n) :
    nest n j a = none ∨ pair n i.val a = none := by
  unfold nest pair
  split_ifs <;> first | omega | exact Or.inl rfl | exact Or.inr rfl

/-- For `i + 2 ≤ j`, every strand on which `cab n i` is defined lies over the strand `0` of
`nest n j`. -/
theorem nest_eq_some_zero_of_cab_ne_none {j : ℕ} (hj : i.val + 2 ≤ j) (a : Fin n)
    (h : cab n i.val a ≠ none) : nest n j a = some 0 := by
  unfold cab at h
  unfold nest
  split_ifs at h ⊢ <;> first | omega | rfl | exact absurd rfl h

/-- For `i + 2 ≤ j`, every strand on which `pair n i` is defined lies over the strand `0` of
`nest n j`. -/
theorem nest_eq_some_zero_of_pair_ne_none {j : ℕ} (hj : i.val + 2 ≤ j) (a : Fin n)
    (h : pair n i.val a ≠ none) : nest n j a = some 0 := by
  unfold pair at h
  unfold nest
  split_ifs at h ⊢ <;> first | omega | rfl | exact absurd rfl h

/-- For `j < i` or `i + 2 ≤ j`, the transposition of the strands `i` and `i + 1` does not change
`nest n j`. -/
theorem nest_adjSwap {j : ℕ} (hj : j < i.val ∨ i.val + 2 ≤ j) (c : Fin n) :
    nest n j ((adjSwap n i).symm c) = nest n j c := by
  unfold nest
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

/-- Every strand on which `pair n i` is defined lies over the strand `1` of `nestPair n i`. -/
theorem nestPair_eq_some_one_of_pair_ne_none (a : Fin n) (h : pair n i.val a ≠ none) :
    nestPair n i.val a = some 1 := by
  unfold pair at h
  unfold nestPair
  split_ifs at h ⊢ <;> first | omega | rfl | exact absurd rfl h

/-- The transposition of the strands `i` and `i + 1` does not change `nestPair n i`. -/
theorem nestPair_adjSwap (c : Fin n) :
    nestPair n i.val ((adjSwap n i).symm c) = nestPair n i.val c := by
  unfold nestPair
  rw [adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

end Commute

section Gen

variable {R : Type*} [CommRing R] (n : ℕ)

/-- In a group, conjugating `y` by `a⁻¹ * b⁻¹ * x * c * d`, where `a` and `b` commute with `y`,
is conjugating it by `x` and then by `c * d`. -/
theorem conj_mul_of_commute {G : Type*} [Group G] {a b x c d y : G} (ha : Commute a y)
    (hb : Commute b y) :
    (a⁻¹ * b⁻¹ * x * c * d)⁻¹ * y * (a⁻¹ * b⁻¹ * x * c * d) =
      (c * d)⁻¹ * (x⁻¹ * y * x) * (c * d) := by
  have h : b * a * y * a⁻¹ * b⁻¹ = y := by
    rw [mul_assoc b a y, ha.eq, ← mul_assoc, mul_inv_cancel_right, hb.eq, mul_inv_cancel_right]
  calc (a⁻¹ * b⁻¹ * x * c * d)⁻¹ * y * (a⁻¹ * b⁻¹ * x * c * d)
      = d⁻¹ * c⁻¹ * x⁻¹ * (b * a * y * a⁻¹ * b⁻¹) * x * c * d := by group
    _ = (c * d)⁻¹ * (x⁻¹ * y * x) * (c * d) := by rw [h]; group

/-- In a group, a factor that commutes with `g` may be left out of an element by which `g` is
conjugated. -/
theorem conj_mul_of_commute_left {G : Type*} [Group G] {e N g : G} (h : Commute e g) :
    (e * N)⁻¹ * g * (e * N) = N⁻¹ * g * N := by
  have h1 : e⁻¹ * g * e = g := by rw [mul_assoc, ← h.eq, inv_mul_cancel_left]
  calc (e * N)⁻¹ * g * (e * N) = N⁻¹ * (e⁻¹ * g * e) * N := by group
    _ = N⁻¹ * g * N := by rw [h1]

/-- In a group, conjugating `g` by `c * L`, where `L` commutes with the conjugate of `g` by
`c`, is conjugating it by `c`. -/
theorem conj_mul_of_commute_right {G : Type*} [Group G] {c L g : G}
    (h : Commute L (c⁻¹ * g * c)) : (c * L)⁻¹ * g * (c * L) = c⁻¹ * g * c := by
  calc (c * L)⁻¹ * g * (c * L) = L⁻¹ * (c⁻¹ * g * c) * L := by group
    _ = c⁻¹ * g * c := by rw [mul_assoc, ← h.eq, inv_mul_cancel_left]

/-- A unit on `n` strands that commutes with `Φ_i` and with `r_i` and is fixed by the
transposition of the strands `i` and `i + 1` commutes, in the semidirect product, with the
element `gen Φ r n i`. -/
theorem commute_inl_gen (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (r : (CompletedChordAlgebra R (Fin 2))ˣ) (i : Fin (n - 1))
    {E : (CompletedChordAlgebra R (Fin n))ˣ} (hΦ : Commute E (pullU R (cab n i.val) Φ))
    (hr : Commute E (pullU R (pair n i.val) r)) (hs : permAut R (Fin n) (adjSwap n i) E = E) :
    Commute (inl E : (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (gen Φ r n i) := by
  unfold gen
  have h1 : Commute
      (inl E : (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (cab n i.val) Φ)) := hΦ.map inl
  have h2 : Commute
      (inl E : (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (pair n i.val) r) * inr (adjSwap n i)) := commute_inl_mul_inr hr hs
  exact (h1.inv_right.mul_right h2).mul_right h1

/-- For `j < i` and for `i + 2 ≤ j` the element `F_j`, which is `F` with its first strand
replaced by the strands `0, …, j - 1` and its second strand placed on the strand `j`, commutes
with the element `gen Φ r n i`. -/
theorem commute_inl_pullU_nest_gen (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (r F : (CompletedChordAlgebra R (Fin 2))ˣ) (i : Fin (n - 1)) {j : ℕ}
    (hj : j < i.val ∨ i.val + 2 ≤ j) :
    Commute (inl (pullU R (nest n j) F) :
        (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (gen Φ r n i) := by
  refine commute_inl_gen n Φ r i ?_ ?_ (permAut_pullU_eq R _ _ _ (nest_adjSwap n i hj) F)
  · rcases hj with hj | hj
    · exact (commute_pullU_pullU_of_fibre R (cab n i.val) (nest n j) 0
        (cab_eq_some_zero_of_nest_ne_none n i hj) Φ F).symm
    · exact commute_pullU_pullU_of_fibre R (nest n j) (cab n i.val) 0
        (nest_eq_some_zero_of_cab_ne_none n i hj) F Φ
  · rcases hj with hj | hj
    · exact commute_pullU_pullU_of_disjoint R _ _ (nest_eq_none_or_pair_eq_none n i hj) F r
    · exact commute_pullU_pullU_of_fibre R (nest n j) (pair n i.val) 0
        (nest_eq_some_zero_of_pair_ne_none n i hj) F r

variable (R) in
/-- The product `F_{m-1} * ⋯ * F_1 * F_0` on `n` strands, where `F_j` is `F` with its first
strand replaced by the strands `0, …, j - 1` and its second strand placed on the strand `j`. -/
noncomputable def nestProd (F : (CompletedChordAlgebra R (Fin 2))ˣ) (n : ℕ) :
    ℕ → (CompletedChordAlgebra R (Fin n))ˣ
  | 0 => 1
  | m + 1 => pullU R (nest n m) F * nestProd F n m

/-- The product of no factors is `1`. -/
@[simp]
theorem nestProd_zero (F : (CompletedChordAlgebra R (Fin 2))ˣ) : nestProd R F n 0 = 1 := rfl

/-- The product of `m + 1` factors is `F_m` times the product of `m` factors. -/
theorem nestProd_succ (F : (CompletedChordAlgebra R (Fin 2))ˣ) (m : ℕ) :
    nestProd R F n (m + 1) = pullU R (nest n m) F * nestProd R F n m := rfl

/-- The product `F_{m-1} * ⋯ * F_0` with `m ≤ i` commutes with the element `gen Φ r n i`. -/
theorem commute_inl_nestProd_gen (Φ : (CompletedChordAlgebra R (Fin 3))ˣ)
    (r F : (CompletedChordAlgebra R (Fin 2))ˣ) (i : Fin (n - 1)) {m : ℕ} (hm : m ≤ i.val) :
    Commute (inl (nestProd R F n m) :
        (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (gen Φ r n i) := by
  induction m with
  | zero =>
    rw [nestProd_zero, map_one]
    exact Commute.one_left _
  | succ m ih =>
    rw [nestProd_succ, map_mul]
    exact (commute_inl_pullU_nest_gen n Φ r F i (Or.inl (by omega))).mul_left (ih (by omega))

end Gen

section Twist

variable {R : Type*} [CommRing R] (n : ℕ)
  {Φ Φ' : (CompletedChordAlgebra R (Fin 3))ˣ} {r F : (CompletedChordAlgebra R (Fin 2))ˣ}

/-- The twist of `Φ` by `F`, cabled to the place `i` on `n` strands, is
`F_{i,i+1}⁻¹ * F_{(<i),(i,i+1)}⁻¹ * Φ_i * F_{i+1} * F_i`. -/
theorem pullU_cab_twist (hΦ' : Φ'.val = twist R F Φ.val) (i : ℕ) :
    pullU R (cab n i) Φ' = (pullU R (pair n i) F)⁻¹ * (pullU R (nestPair n i) F)⁻¹ *
      pullU R (cab n i) Φ * pullU R (nest n (i + 1)) F * pullU R (nest n i) F := by
  apply Units.ext
  rw [val_pullU, hΦ', pull_twist R (cab n i) F Φ.val (cab_bind_insertNth_zero n i)
    (cab_bind_predAbove_one n i) (cab_bind_predAbove_zero n i) (cab_bind_insertNth_two n i)]
  simp only [Units.val_mul, val_pullU, ← map_inv]

/-- The generator of the representation of the twist of `Φ` by a symmetric element `F` that
commutes with `r` is the conjugate of the generator of the representation of `Φ` by
`F_{i+1} * F_i`. -/
theorem gen_twist (hΦ' : Φ'.val = twist R F Φ.val) (hr : Commute r F)
    (hsym : pullU R ![some 1, some 0] F = F) (i : Fin (n - 1)) :
    gen Φ' r n i =
      (inl (pullU R (nest n (i.val + 1)) F * pullU R (nest n i.val) F))⁻¹ * gen Φ r n i *
        inl (pullU R (nest n (i.val + 1)) F * pullU R (nest n i.val) F) := by
  have hA : Commute (inl (pullU R (pair n i.val) F) :
      (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (pair n i.val) r) * inr (adjSwap n i)) := by
    refine commute_inl_mul_inr (hr.map (pullU R (pair n i.val))).symm ?_
    rw [permAut_pullU_eq R _ _ _ (pair_adjSwap n i) F, ← pullU_pullU, hsym]
  have hB : Commute (inl (pullU R (nestPair n i.val) F) :
      (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)] Equiv.Perm (Fin n))
      (inl (pullU R (pair n i.val) r) * inr (adjSwap n i)) :=
    commute_inl_mul_inr
      (commute_pullU_pullU_of_fibre R (nestPair n i.val) (pair n i.val) 1
        (nestPair_eq_some_one_of_pair_ne_none n i) F r)
      (permAut_pullU_eq R _ _ _ (nestPair_adjSwap n i) F)
  unfold gen
  rw [pullU_cab_twist n hΦ' i.val]
  simp only [map_mul, map_inv]
  exact conj_mul_of_commute hA hB

/-- Conjugating the generator of the representation of `Φ` by the product `F_{m-1} * ⋯ * F_0`
with `i + 2 ≤ m` gives the generator of the representation of the twist of `Φ` by `F`. -/
theorem conj_nestProd_gen (hΦ' : Φ'.val = twist R F Φ.val) (hr : Commute r F)
    (hsym : pullU R ![some 1, some 0] F = F) (i : Fin (n - 1)) {m : ℕ} (hm : i.val + 2 ≤ m) :
    (inl (nestProd R F n m))⁻¹ * gen Φ r n i * inl (nestProd R F n m) = gen Φ' r n i := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hL := commute_inl_nestProd_gen n Φ' r F i (le_refl i.val)
    rw [gen_twist n hΦ' hr hsym i] at hL ⊢
    rw [nestProd_succ, nestProd_succ, ← mul_assoc, map_mul]
    exact conj_mul_of_commute_right hL
  | succ m hm ih =>
    rw [nestProd_succ, map_mul,
      conj_mul_of_commute_left (commute_inl_pullU_nest_gen n Φ r F i (j := m) (Or.inr hm)), ih]

end Twist

end BraidRep

section Hom

open BraidRep

variable {R : Type*} [CommRing R] {Φ Φ' : (CompletedChordAlgebra R (Fin 3))ˣ}
  {r F : (CompletedChordAlgebra R (Fin 2))ˣ}

/-- **The braid group representation of a twisted braiding pair.**  If `(Φ, r)` and `(Φ', r)`
are braiding pairs, `Φ'` is the twist of `Φ` by a symmetric element `F`, and `F` commutes with
`r`, then the representation of `(Φ', r)` is the conjugate of the representation of `(Φ, r)` by
the product `F_{n-1} * ⋯ * F_0`. -/
theorem braidRepOfPair_twist (h : IsBraidingPair R Φ r) (h' : IsBraidingPair R Φ' r)
    (hΦ' : Φ'.val = twist R F Φ.val) (hr : Commute r F)
    (hsym : pullU R ![some 1, some 0] F = F) (n : ℕ) (β : BraidGroup n) :
    braidRepOfPair h' n β =
      (inl (nestProd R F n n))⁻¹ * braidRepOfPair h n β * inl (nestProd R F n n) := by
  have key : braidRepOfPair h' n =
      (MulAut.conj (inl (nestProd R F n n) : (CompletedChordAlgebra R (Fin n))ˣ ⋊[permAut R (Fin n)]
        Equiv.Perm (Fin n))⁻¹).toMonoidHom.comp (braidRepOfPair h n) := by
    apply BraidGroup.hom_ext
    intro i
    rw [MonoidHom.comp_apply, braidRepOfPair_σ, braidRepOfPair_σ, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv]
    exact (conj_nestProd_gen n hΦ' hr hsym i (by have := i.isLt; omega)).symm
  rw [key, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

end Hom

section Associator

open BraidRep

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **The braid group representation of a twisted associator.**  Let `Φ` be an associator and
`F` an invertible element on two strands that is fixed by the exchange of the strands, such that
the twist of `Φ` by `F` is an associator.  Then the braid group representation of the twist is
the conjugate, in the semidirect product of the units of the completed algebra on `n` strands
with the permutations of the strands, of the representation of `Φ` by the product
`F_{n-1} * ⋯ * F_0`, where `F_j` is `F` with its first strand replaced by the strands
`0, …, j - 1` and its second strand placed on the strand `j`. -/
theorem braidRep_twist (hΦ : IsAssociator R Φ) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (hΦ' : IsAssociator R (twist R F Φ))
    (n : ℕ) (β : BraidGroup n) :
    braidRep hΦ' n β =
      (inl (nestProd R F n n))⁻¹ * braidRep hΦ n β * inl (nestProd R F n n) := by
  refine braidRepOfPair_twist hΦ.isBraidingPair hΦ'.isBraidingPair rfl
    (Units.ext (commute_rMatrix R F.val)) (Units.ext ?_) n β
  have e : permute R (Equiv.swap 0 1) F.val = pull R ![some 1, some 0] F.val :=
    congrArg (fun f => pull R f F.val) (by decide)
  rw [val_pullU, ← e, hsym]

/-- The units of the completed algebra in the representation of a twisted associator:
`left' β = P⁻¹ * left β * (β · P)`, where `P = F_{n-1} * ⋯ * F_0` and `β · P` is `P` with its
strands permuted by the permutation of the braid `β`. -/
theorem left_braidRep_twist (hΦ : IsAssociator R Φ) (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (hΦ' : IsAssociator R (twist R F Φ))
    (n : ℕ) (β : BraidGroup n) :
    (braidRep hΦ' n β).left = (nestProd R F n n)⁻¹ * (braidRep hΦ n β).left *
      permAut R (Fin n) (BraidGroup.toPerm n β) (nestProd R F n n) := by
  rw [braidRep_twist hΦ F hsym hΦ' n β, ← map_inv]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, map_one, one_mul, MulAut.one_apply]
  rw [show (braidRep hΦ n β).right = BraidGroup.toPerm n β from right_braidRepOfPair _ n β]

end Associator

end StrandChord
