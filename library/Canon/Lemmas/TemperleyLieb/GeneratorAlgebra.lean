import Canon.Lemmas.TemperleyLieb.TLBasic
import Canon.Lemmas.TemperleyLieb.Generator
import Canon.Lemmas.TemperleyLieb.GeneratorRelations
import Canon.Lemmas.TemperleyLieb.Rank
import Canon.Lemmas.TemperleyLieb.WenzlRecursion

section

/-!
# The generators of the Temperley–Lieb algebra

Relations between neighbouring generators, commutation of the last generator with the earlier
strands, the coefficient of the identity diagram as an algebra homomorphism, and the fact that
every basis diagram other than the identity is a left and a right multiple of a generator.
-/

namespace TemperleyLiebB

open Sum

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

namespace TL

/-- The product of two basis vectors, from the stack of their pairings. -/
theorem basis_mul_of_stack {a b c : Diagram n n} {l : ℕ} (h : stack b.1 a.1 = (c.1, l)) :
    basis k δ n a * basis k δ n b = δ ^ l • basis k δ n c := by
  rw [basis_mul_basis]
  have h1 : b.comp a = c := Diagram.ext (congrArg Prod.fst h)
  have h2 : b.loops a = l := congrArg Prod.snd h
  rw [h1, h2]

/-- Two neighbouring generators `u`, `v` satisfy `u v u = u`. -/
theorem gen_mul_gen_mul_gen (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : j = i + 1 ∨ i = j + 1) :
    gen k δ i hi * gen k δ j hj * gen k δ i hi = gen k δ i hi := by
  have hu := isPairing_cupCapPartner i hi
  have hv := isPairing_cupCapPartner j hj
  have cu := isCupCapAt_cupCapPartner i hi
  have cv := isCupCapAt_cupCapPartner j hj
  have B : (stack (cupCapPartner i hi) (cupCapPartner j hj)).2 = 0 ∧
      stack (stack (cupCapPartner i hi) (cupCapPartner j hj)).1 (cupCapPartner i hi) =
        (cupCapPartner i hi, 0) := by
    rcases hij with rfl | rfl
    · exact (stack_cupCap_braid_general hv hu cv cu).2
    · exact (stack_cupCap_braid_general hu hv cu cv).1
  obtain ⟨b1, b2⟩ := B
  have e1 : gen k δ j hj * gen k δ i hi =
      δ ^ 0 • basis k δ n ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)) :=
    basis_mul_of_stack (Prod.ext rfl b1)
  have e2 : gen k δ i hi * basis k δ n ((Diagram.cupCap i hi).comp (Diagram.cupCap j hj)) =
      δ ^ 0 • basis k δ n (Diagram.cupCap i hi) :=
    basis_mul_of_stack b2
  rw [mul_assoc, e1, pow_zero, one_smul, e2, pow_zero, one_smul, gen_eq]

/-- The last generator commutes with everything supported on the strands before its two. -/
theorem gen_mul_addStrand_addStrand (x : TL k δ n) :
    gen k δ n (Nat.lt_succ_self (n + 1)) * addStrand k δ (n + 1) (addStrand k δ n x) =
      addStrand k δ (n + 1) (addStrand k δ n x) * gen k δ n (Nat.lt_succ_self (n + 1)) := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, add_mul, hx, hy]
  | smul r x hx => simp only [map_smul, mul_smul_comm, smul_mul_assoc, hx]
  | basis D =>
    simp only [addStrand_basis]
    obtain ⟨c1, c2⟩ := stack_cupCap_comm D.isPairing
      (isPairing_cupCapPartner n (Nat.lt_succ_self (n + 1)))
      (isCupCapAt_cupCapPartner n (Nat.lt_succ_self (n + 1)))
    rw [gen_eq, basis_mul_basis, basis_mul_basis]
    have e : stack ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).1
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).1 =
        stack (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).1
          ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).1 := c1.trans c2.symm
    have e1 : ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).comp
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) =
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).comp
          ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)) :=
      Diagram.ext (congrArg Prod.fst e)
    have e2 : ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)).loops
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) =
        (Diagram.cupCap n (Nat.lt_succ_self (n + 1))).loops
          ((D.tensor (Diagram.id 1)).tensor (Diagram.id 1)) :=
      congrArg Prod.snd e
    rw [e1, e2]

/-- The coefficient of the identity diagram is multiplicative: a stack of two diagrams is the
identity diagram only if both are. -/
theorem eps_mul (x y : TL k δ n) : eps k δ n (x * y) = eps k δ n x * eps k δ n y := by
  induction x using induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | smul r x hx => simp only [smul_mul_assoc, map_smul, smul_eq_mul, hx, mul_assoc]
  | basis a =>
    induction y using induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | smul s y hy => simp only [mul_smul_comm, map_smul, smul_eq_mul, hy, mul_left_comm]
    | basis b =>
      simp only [map_smul, smul_eq_mul, basis_mul_basis, eps_basis]
      by_cases h : b.comp a = Diagram.id n
      · obtain ⟨hb, ha⟩ := Diagram.eq_id_of_comp_eq_id h
        rw [ha, hb, Diagram.loops_id_left, Diagram.id_comp]
        simp
      · have h' : ¬(a = Diagram.id n ∧ b = Diagram.id n) := by
          rintro ⟨rfl, rfl⟩
          exact h (Diagram.id_comp _)
        rw [if_neg h]
        by_cases ha : a = Diagram.id n
        · rw [if_pos ha, if_neg (fun hb => h' ⟨ha, hb⟩)]
          simp
        · rw [if_neg ha]
          simp

/-- The coefficient of the identity diagram, as a homomorphism of algebras. -/
noncomputable def epsHom (k : Type u) [CommRing k] (δ : k) (n : ℕ) : TL k δ n →ₐ[k] k :=
  AlgHom.ofLinearMap (eps k δ n) eps_one eps_mul

/-- The homomorphism `epsHom` has the values of `eps`. -/
theorem epsHom_apply (x : TL k δ n) : epsHom k δ n x = eps k δ n x := rfl

/-- The coefficient of the identity diagram in a generator is zero. -/
theorem eps_gen (i : ℕ) (hi : i + 1 < n) : eps k δ n (gen k δ i hi) = 0 := by
  rw [gen_eq, eps_basis, if_neg (Diagram.cupCap_ne_id i hi)]

/-- Adding a strand does not change the coefficient of the identity diagram. -/
theorem eps_addStrand (x : TL k δ n) : eps k δ (n + 1) (addStrand k δ n x) = eps k δ n x := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]
  | basis D => simp only [addStrand_basis, eps_basis, Diagram.tensor_id_eq_id_iff]

/-- The coefficient of the identity diagram vanishes on the two-sided ideal spanned by the
generators. -/
theorem eps_eq_zero_of_mem_span {x : TL k δ n}
    (hx : x ∈ TwoSidedIdeal.span {y : TL k δ n | ∃ i hi, y = gen k δ i hi}) :
    eps k δ n x = 0 := by
  have hle : TwoSidedIdeal.span {y : TL k δ n | ∃ i hi, y = gen k δ i hi} ≤
      TwoSidedIdeal.ker (epsHom k δ n) := by
    rw [TwoSidedIdeal.span_le]
    rintro y ⟨i, hi, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, epsHom_apply, eps_gen]
  have := hle hx
  rwa [TwoSidedIdeal.mem_ker, epsHom_apply] at this

/-- Every basis diagram other than the identity is a left multiple of a generator: if its top
points `i`, `i + 1` are joined, it is `u v D` for the generator `u` at `i` and a neighbouring
generator `v`, with no power of the loop value (or it is `u` itself, on two strands). -/
theorem exists_gen_mul_eq_basis {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    ∃ (i : ℕ) (hi : i + 1 < n) (x : TL k δ n), basis k δ n D = gen k δ i hi * x := by
  obtain ⟨i, hi, harc⟩ := Diagram.exists_inr_succ_of_ne_id hD
  refine ⟨i, hi, ?_⟩
  by_cases h2 : ∃ j, j + 1 < n ∧ (j = i + 1 ∨ i = j + 1)
  · obtain ⟨j, hj, hij⟩ := h2
    obtain ⟨s1, s2⟩ := stack_stack_cupCap_of_arc D.isPairing (isPairing_cupCapPartner i hi)
      (isPairing_cupCapPartner j hj) (isCupCapAt_cupCapPartner i hi)
      (isCupCapAt_cupCapPartner j hj) hij (fun _ => harc)
    refine ⟨gen k δ j hj * basis k δ n D, ?_⟩
    have e1 : gen k δ j hj * basis k δ n D =
        δ ^ 0 • basis k δ n (D.comp (Diagram.cupCap j hj)) :=
      basis_mul_of_stack (Prod.ext rfl s1)
    have e2 : gen k δ i hi * basis k δ n (D.comp (Diagram.cupCap j hj)) =
        δ ^ 0 • basis k δ n D :=
      basis_mul_of_stack s2
    rw [e1, pow_zero, one_smul, e2, pow_zero, one_smul]
  · have hn : n = 2 ∧ i = 0 := by
      by_contra hcon
      apply h2
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact ⟨1, by omega, Or.inl rfl⟩
      · exact ⟨i - 1, by omega, Or.inr (by omega)⟩
    obtain ⟨rfl, rfl⟩ := hn
    refine ⟨1, ?_⟩
    rw [mul_one, gen_eq]
    congr 1
    apply Diagram.eq_cupCap_of_isCupCapAt
    obtain ⟨hinv, hfix, -⟩ := D.2
    have h10 : D.1 (inr ⟨1, hi⟩) = inr ⟨0, by omega⟩ := by rw [← harc, hinv]
    refine ⟨hi, ?_, harc, fun k hk hk' => by omega⟩
    rcases h : D.1 (inl ⟨0, by omega⟩) with a | b
    · have ha : (a : ℕ) ≠ 0 := fun h0 =>
        hfix (inl ⟨0, by omega⟩) (by rw [h]; congr 1; exact Fin.ext h0)
      congr 1
      exact Fin.ext (by simp only; omega)
    · exfalso
      have hb : D.1 (inr b) = inl ⟨0, by omega⟩ := by rw [← h, hinv]
      have hb' : (b : ℕ) = 0 ∨ (b : ℕ) = 1 := by omega
      rcases hb' with h0 | h1
      · have e : b = ⟨0, by omega⟩ := Fin.ext h0
        rw [e, harc] at hb
        cases hb
      · have e : b = ⟨1, hi⟩ := Fin.ext h1
        rw [e, h10] at hb
        cases hb

/-- Every basis diagram other than the identity is a right multiple of a generator. -/
theorem exists_mul_gen_eq_basis {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    ∃ (i : ℕ) (hi : i + 1 < n) (x : TL k δ n), basis k δ n D = x * gen k δ i hi := by
  have hD' : D.flip ≠ Diagram.id n := fun h =>
    hD (by rw [← Diagram.flip_flip D, h, Diagram.flip_id])
  obtain ⟨i, hi, x, hx⟩ := exists_gen_mul_eq_basis (k := k) (δ := δ) hD'
  refine ⟨i, hi, flip x, ?_⟩
  have := congrArg flip hx
  rwa [flip_basis, Diagram.flip_flip, flip_mul, flip_gen] at this

/-- The generating sets of the tower of Temperley–Lieb algebras, built by adding a strand and one
new generator at a time, are the sets of all generators. -/
theorem gens_eq (k : Type u) [CommRing k] (δ : k) (n : ℕ) :
    WenzlRecursion.gens (addStrandHom k δ) (fun m => gen k δ m (Nat.lt_succ_self (m + 1))) n =
      {x : TL k δ n | ∃ i hi, x = gen k δ i hi} := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [WenzlRecursion.gens_zero]
    ext x
    simp
  | one =>
    rw [WenzlRecursion.gens_one]
    ext x
    simp
  | more n _ ih =>
    rw [WenzlRecursion.gens_add_two, ih]
    ext x
    constructor
    · rintro (⟨y, ⟨i, hi, rfl⟩, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, by rw [addStrandHom_apply, addStrand_gen]⟩
      · exact ⟨n, Nat.lt_succ_self _, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hin : i = n
      · subst hin
        exact Or.inr rfl
      · have hi' : i + 1 < n + 1 := by omega
        exact Or.inl ⟨gen k δ i hi', ⟨i, hi', rfl⟩, by rw [addStrandHom_apply, addStrand_gen]⟩

end TL

end TemperleyLiebB


end

section

/-!
# Coordinates in the diagram basis of the Temperley–Lieb algebra

The coefficients of basis vectors, of the unit and of the generators, and the resulting
non-vanishing statements over a nontrivial ring of scalars.
-/

namespace TemperleyLiebB

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The coefficient at `D` of the basis vector of `D'`. -/
theorem coord_basis (D D' : Diagram n n) :
    (basis k δ n).coord D (basis k δ n D') = if D' = D then 1 else 0 := by
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- The coefficient at `D` of the unit. -/
theorem coord_one (D : Diagram n n) :
    (basis k δ n).coord D (1 : TL k δ n) = if Diagram.id n = D then 1 else 0 := by
  rw [← basis_id, coord_basis]

/-- The coefficient at `D` of a generator. -/
theorem coord_gen (D : Diagram n n) (i : ℕ) (hi : i + 1 < n) :
    (basis k δ n).coord D (gen k δ i hi) = if Diagram.cupCap i hi = D then 1 else 0 := by
  rw [gen_eq, coord_basis]

/-- A combination `a • 1 + b • e` of the unit and a generator vanishes only if both coefficients
do. -/
theorem smul_one_add_smul_gen_eq_zero {a b : k} (i : ℕ) (hi : i + 1 < n)
    (h : a • (1 : TL k δ n) + b • gen k δ i hi = 0) : a = 0 ∧ b = 0 := by
  constructor
  · have h1 := congrArg (eps k δ n) h
    rw [map_add, map_smul, map_smul, eps_one, eps_gen, map_zero, smul_zero, add_zero,
      smul_eq_mul, mul_one] at h1
    exact h1
  · have h1 := congrArg ((basis k δ n).coord (Diagram.cupCap i hi)) h
    rw [map_add, map_smul, map_smul, coord_one, coord_gen, if_pos rfl,
      if_neg (Diagram.cupCap_ne_id i hi).symm, map_zero, smul_zero, zero_add, smul_eq_mul,
      mul_one] at h1
    exact h1

variable [Nontrivial k]

/-- Over a nontrivial ring of scalars the unit of the Temperley–Lieb algebra is not zero. -/
theorem one_ne_zero : (1 : TL k δ n) ≠ 0 := by
  intro h
  have h1 := congrArg (eps k δ n) h
  rw [eps_one, map_zero] at h1
  exact _root_.one_ne_zero h1

/-- Over a nontrivial ring of scalars a basis vector is the unit only for the identity
diagram. -/
theorem basis_eq_one_iff (D : Diagram n n) : basis k δ n D = 1 ↔ D = Diagram.id n := by
  rw [← basis_id]
  exact (basis k δ n).injective.eq_iff

/-- Over a nontrivial ring of scalars a generator is not zero. -/
theorem gen_ne_zero (i : ℕ) (hi : i + 1 < n) : gen k δ i hi ≠ 0 :=
  (basis k δ n).ne_zero _

/-- Over a nontrivial ring of scalars a generator is not the unit. -/
theorem gen_ne_one (i : ℕ) (hi : i + 1 < n) : gen k δ i hi ≠ 1 := by
  rw [gen_eq, Ne, basis_eq_one_iff]
  exact Diagram.cupCap_ne_id i hi

end TL

end TemperleyLiebB


end

section

/-!
# The Temperley–Lieb algebra on two strands

There are two diagrams on two strands, the identity and the generator diagram, so every element
is a combination of the unit and the generator.
-/

namespace TemperleyLiebB

/-- A diagram on two strands is the identity diagram or the generator diagram. -/
theorem Diagram.eq_id_or_eq_cupCap (D : Diagram 2 2) :
    D = Diagram.id 2 ∨ D = Diagram.cupCap 0 (Nat.lt_succ_self 1) := by
  revert D
  decide

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- Every element of the Temperley–Lieb algebra on two strands is a combination of the unit and
the generator, with its coordinates as coefficients. -/
theorem eq_smul_one_add_smul_gen (x : TL k δ 2) :
    x = eps k δ 2 x • (1 : TL k δ 2) +
      (basis k δ 2).coord (Diagram.cupCap 0 (Nat.lt_succ_self 1)) x •
        gen k δ 0 (Nat.lt_succ_self 1) := by
  induction x using induction_on with
  | zero => simp
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, add_smul]
    abel
  | smul r x hx =>
    conv_lhs => rw [hx]
    simp only [map_smul, smul_eq_mul, smul_add, mul_smul]
  | basis D =>
    rcases Diagram.eq_id_or_eq_cupCap D with rfl | rfl
    · rw [eps_basis, if_pos rfl, coord_basis,
        if_neg (Diagram.cupCap_ne_id 0 (Nat.lt_succ_self 1)).symm, basis_id, one_smul, zero_smul,
        add_zero]
    · rw [eps_basis, if_neg (Diagram.cupCap_ne_id 0 (Nat.lt_succ_self 1)), coord_basis,
        if_pos rfl, zero_smul, one_smul, zero_add, gen_eq]

/-- On two strands, the product of the generator with any element is a multiple of the
generator. -/
theorem gen_mul_eq_smul_gen (x : TL k δ 2) :
    gen k δ 0 (Nat.lt_succ_self 1) * x =
      (eps k δ 2 x + δ * (basis k δ 2).coord (Diagram.cupCap 0 (Nat.lt_succ_self 1)) x) •
        gen k δ 0 (Nat.lt_succ_self 1) := by
  conv_lhs => rw [eq_smul_one_add_smul_gen x]
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, gen_mul_self, smul_smul, ← add_smul,
    mul_comm]

end TL

end TemperleyLiebB


end
