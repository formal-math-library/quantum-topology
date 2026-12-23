import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Braiding

/-!
# Quantum `sl₂` on a tensor power of a Weyl module

The action of the generator `E` of quantum `sl₂` on the `m`-th tensor power of the Weyl module
of highest weight `n`, through the iterated coproduct, in the framework of site matrices, and
the weight of a labelling of the sites.  The action of `F` is
`QuantumGroup.Sl2RMatrix.fAll`, and `K` acts by `QuantumGroup.Sl2RMatrix.kSet` on all the sites.

## Main definitions

* `QuantumGroup.Sl2RMatrix.eAll v n m`: the action of `E` on the tensor power.
* `QuantumGroup.Sl2RMatrix.weight n m a`: the weight of the labelling `a`.

## Main results

* `QuantumGroup.Sl2RMatrix.eAll_succ_last`, `QuantumGroup.Sl2RMatrix.fAll_succ_last`,
  `QuantumGroup.Sl2RMatrix.kSet_univ_succ_last`: the generators on `m + 1` sites in terms of
  the generators on the first `m` sites and the generators at the last site.
* `QuantumGroup.Sl2RMatrix.commute_extend_single_last`: operators on the first `m` sites
  commute with operators at the last site.
* `QuantumGroup.Sl2RMatrix.extend_mulVec`, `QuantumGroup.Sl2RMatrix.single_last_mulVec`: the
  action of both kinds of operators on the slices of a vector at a fixed last label.
* `QuantumGroup.Sl2RMatrix.map_eAll`, `QuantumGroup.Sl2RMatrix.map_fAll`,
  `QuantumGroup.Sl2RMatrix.map_kSet`, `QuantumGroup.Sl2RMatrix.map_braiding`: base change along
  a ring homomorphism.
-/

namespace QuantumGroup.Sl2RMatrix

open SiteMatrix

variable {k : Type*} [CommRing k] (v : kˣ) (n m : ℕ)

/-- The action of `E` on the `m`-th tensor power of the Weyl module through the iterated
coproduct `E ⊗ 1 ⊗ ⋯ ⊗ 1 + K ⊗ E ⊗ 1 ⊗ ⋯ + ⋯ + K ⊗ ⋯ ⊗ K ⊗ E`: the sum over the sites `j` of
`K` at all the earlier sites times `E` at `j`. -/
def eAll : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) k :=
  ∑ j : Fin m, kSet v n (Finset.Iio j) * single j (Sl2Weyl.E v n)

/-- The weight `∑ (n - 2 a_i)` of a labelling `a` of `m` sites. -/
def weight (a : Fin m → Fin (n + 1)) : ℤ :=
  ∑ l, ((n : ℤ) - 2 * (((a l : Fin (n + 1)) : ℕ) : ℤ))

end QuantumGroup.Sl2RMatrix

/-! ### Operators on the first sites and at the last site -/

namespace SiteMatrix

variable {k I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}

omit [Fintype I] in
/-- `extend 0 = 0`. -/
theorem extend_zero [Zero k] : extend (0 : Matrix (Fin m → I) (Fin m → I) k) = 0 := by
  ext b a
  rw [extend_apply]
  simp

omit [Fintype I] in
/-- `extend` is additive. -/
theorem extend_add [AddZeroClass k] (X Y : Matrix (Fin m → I) (Fin m → I) k) :
    extend (X + Y) = extend X + extend Y := by
  ext b a
  rw [Matrix.add_apply, extend_apply, extend_apply, extend_apply, Matrix.add_apply]
  split_ifs <;> simp

omit [Fintype I] in
/-- `extend` of a finite sum is the sum of the `extend`s. -/
theorem extend_sum [AddCommMonoid k] {α : Type*} (s : Finset α)
    (Y : α → Matrix (Fin m → I) (Fin m → I) k) :
    extend (∑ j ∈ s, Y j) = ∑ j ∈ s, extend (Y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, extend_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, extend_add, ih]

omit [Fintype I] in
/-- `extend` of a diagonal matrix is the diagonal matrix of the same function of the first
sites. -/
theorem extend_diagonal [Zero k] (d : (Fin m → I) → k) :
    extend (Matrix.diagonal d) = Matrix.diagonal fun a : Fin (m + 1) → I => d (Fin.init a) := by
  ext b a
  rw [extend_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hba : b = a
  · subst hba
    simp
  · rw [if_neg hba]
    by_cases h1 : b (Fin.last m) = a (Fin.last m)
    · rw [if_pos h1, if_neg]
      intro h2
      apply hba
      rw [← Fin.snoc_init_self b, ← Fin.snoc_init_self a, h1, h2]
    · rw [if_neg h1]

omit [Fintype I] in
/-- `extend` of an operator at a site is the operator at the same site. -/
theorem extend_single [Zero k] (j : Fin m) (X : Matrix I I k) :
    extend (single j X) = single j.castSucc X := by
  ext b a
  rw [extend_apply, single_apply, single_apply]
  by_cases h : ∀ l : Fin (m + 1), l ≠ j.castSucc → b l = a l
  · have h1 : b (Fin.last m) = a (Fin.last m) := h _ (Fin.castSucc_lt_last j).ne'
    have h2 : ∀ l : Fin m, l ≠ j → Fin.init b l = Fin.init a l := fun l hl =>
      h l.castSucc fun hh => hl (Fin.castSucc_injective _ hh)
    rw [if_pos h, if_pos h1, if_pos h2]
    rfl
  · rw [if_neg h]
    by_cases h1 : b (Fin.last m) = a (Fin.last m)
    · rw [if_pos h1, if_neg]
      intro h2
      apply h
      intro l
      induction l using Fin.lastCases with
      | last => exact fun _ => h1
      | cast l => exact fun hl => h2 l fun hh => hl (by rw [hh])
    · rw [if_neg h1]

/-- The entries of an operator on the first `m` sites times an operator at the last site. -/
theorem extend_mul_single_last_apply [NonUnitalNonAssocSemiring k]
    (Y : Matrix (Fin m → I) (Fin m → I) k) (G : Matrix I I k) (b a : Fin (m + 1) → I) :
    (extend Y * single (Fin.last m) G) b a =
      Y (Fin.init b) (Fin.init a) * G (b (Fin.last m)) (a (Fin.last m)) := by
  rw [Matrix.mul_apply, sum_snoc, Finset.sum_eq_single (Fin.init a)]
  · rw [Finset.sum_eq_single (b (Fin.last m))]
    · rw [extend_apply, single_apply, Fin.snoc_last, if_pos rfl, Fin.init_snoc, if_pos]
      intro l hl
      induction l using Fin.lastCases with
      | last => exact absurd rfl hl
      | cast l =>
        rw [Fin.snoc_castSucc]
        rfl
    · intro x _ hx
      rw [extend_apply, Fin.snoc_last, if_neg (Ne.symm hx), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [single_apply, if_neg, mul_zero]
    intro h
    apply hc'
    funext l
    have := h l.castSucc (Fin.castSucc_lt_last l).ne
    rwa [Fin.snoc_castSucc] at this
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of an operator at the last site times an operator on the first `m` sites. -/
theorem single_last_mul_extend_apply [NonUnitalNonAssocSemiring k] (G : Matrix I I k)
    (Y : Matrix (Fin m → I) (Fin m → I) k) (b a : Fin (m + 1) → I) :
    (single (Fin.last m) G * extend Y) b a =
      G (b (Fin.last m)) (a (Fin.last m)) * Y (Fin.init b) (Fin.init a) := by
  rw [Matrix.mul_apply, sum_snoc, Finset.sum_eq_single (Fin.init b)]
  · rw [Finset.sum_eq_single (a (Fin.last m))]
    · rw [extend_apply, single_apply, Fin.snoc_last, if_pos rfl, Fin.init_snoc, if_pos]
      intro l hl
      induction l using Fin.lastCases with
      | last => exact absurd rfl hl
      | cast l =>
        rw [Fin.snoc_castSucc]
        rfl
    · intro x _ hx
      rw [extend_apply, Fin.snoc_last, if_neg hx, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro c' _ hc'
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [single_apply, if_neg, zero_mul]
    intro h
    apply hc'
    funext l
    have := h l.castSucc (Fin.castSucc_lt_last l).ne
    rw [Fin.snoc_castSucc] at this
    exact this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

end SiteMatrix

namespace QuantumGroup.Sl2RMatrix

open SiteMatrix

variable {k : Type*} [CommRing k] (v : kˣ) (n m : ℕ)

/-- The operator `K` on a set of the first `m` sites, as an operator on `m + 1` sites. -/
theorem extend_kSet (w : kˣ) (T : Finset (Fin m)) :
    extend (kSet w n T) = kSet w n (T.map Fin.castSuccEmb) := by
  unfold kSet
  rw [extend_diagonal]
  congr 1
  funext a
  rw [Finset.sum_map]
  rfl

/-- `E` on `m + 1` sites is `E` on the first `m` sites plus `K` on the first `m` sites
times `E` at the last site. -/
theorem eAll_succ_last :
    eAll v n (m + 1) =
      extend (eAll v n m) +
        extend (kSet v n Finset.univ) * single (Fin.last m) (Sl2Weyl.E v n) := by
  unfold eAll
  rw [Fin.sum_univ_castSucc, extend_sum, extend_kSet, ← Fin.Iio_last_eq_map]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extend_mul, extend_kSet, extend_single, Fin.map_castSuccEmb_Iio]

/-- `F` on `m + 1` sites is `F` on the first `m` sites times `K⁻¹` at the last site, plus
`F` at the last site. -/
theorem fAll_succ_last :
    fAll v n (m + 1) =
      extend (fAll v n m) * single (Fin.last m) (Sl2Weyl.Kinv v n) +
        single (Fin.last m) (Sl2Weyl.F v n) := by
  unfold fAll
  have hlast : Finset.Ioi (Fin.last m) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun l hl => (Fin.le_last l).not_gt (Finset.mem_Ioi.mp hl)
  rw [Fin.sum_univ_castSucc, hlast, kSet_empty, mul_one, extend_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnot : Fin.last m ∉ (Finset.Ioi j).map Fin.castSuccEmb := by
    rw [Finset.mem_map]
    rintro ⟨l, -, hl⟩
    exact (Fin.castSucc_lt_last l).ne hl
  have hIoi : Finset.Ioi j.castSucc =
      insert (Fin.last m) ((Finset.Ioi j).map Fin.castSuccEmb) := by
    ext l
    induction l using Fin.lastCases with
    | last =>
      simp only [Finset.mem_Ioi, Finset.mem_insert, true_or, iff_true]
      exact Fin.castSucc_lt_last j
    | cast l =>
      rw [Finset.mem_Ioi, Finset.mem_insert, Fin.castSucc_lt_castSucc_iff]
      refine ⟨fun h => Or.inr (Finset.mem_map.mpr ⟨l, Finset.mem_Ioi.mpr h, rfl⟩), fun h => ?_⟩
      rcases h with h | h
      · exact absurd h (Fin.castSucc_lt_last l).ne
      · obtain ⟨l', hl', e⟩ := Finset.mem_map.mp h
        rw [← Fin.castSucc_injective _ e]
        exact Finset.mem_Ioi.mp hl'
  rw [hIoi, kSet_insert v⁻¹ n hnot, K_inv, extend_mul, extend_single, extend_kSet, mul_assoc]
  congr 1
  exact (kSet_commute_single v⁻¹ n hnot _).symm.eq

/-- `K` on `m + 1` sites is `K` on the first `m` sites times `K` at the last site. -/
theorem kSet_univ_succ_last (w : kˣ) :
    kSet w n (Finset.univ : Finset (Fin (m + 1))) =
      extend (kSet w n Finset.univ) * single (Fin.last m) (Sl2Weyl.K w n) := by
  unfold kSet Sl2Weyl.K
  rw [extend_diagonal, single_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  rw [Fin.sum_univ_castSucc, zpow_add, Units.val_mul]
  rfl

/-- An operator on the first `m` sites commutes with an operator at the last site. -/
theorem commute_extend_single_last (Y : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) k)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) k) :
    Commute (extend Y) (single (Fin.last m) G) := by
  show extend Y * single (Fin.last m) G = single (Fin.last m) G * extend Y
  ext b a
  rw [extend_mul_single_last_apply, single_last_mul_extend_apply, mul_comm]

/-- An operator on the first `m` sites acts on a vector slice by slice: the slices are the
restrictions to the labellings with a given label at the last site. -/
theorem extend_mulVec (Y : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) k)
    (x : (Fin (m + 1) → Fin (n + 1)) → k) (a : Fin m → Fin (n + 1)) (c : Fin (n + 1)) :
    (extend Y).mulVec x (Fin.snoc a c) = Y.mulVec (fun a' => x (Fin.snoc a' c)) a := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_snoc]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single c]
  · rw [extend_apply, Fin.snoc_last, Fin.snoc_last, if_pos rfl, Fin.init_snoc, Fin.init_snoc]
  · intro y _ hy
    rw [extend_apply, Fin.snoc_last, Fin.snoc_last, if_neg (Ne.symm hy), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- An operator at the last site acts on the slices of a vector by its matrix. -/
theorem single_last_mulVec (G : Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    (x : (Fin (m + 1) → Fin (n + 1)) → k) (a : Fin m → Fin (n + 1)) (c : Fin (n + 1)) :
    (single (Fin.last m) G).mulVec x (Fin.snoc a c) =
      ∑ c' : Fin (n + 1), G c c' * x (Fin.snoc a c') := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_snoc, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [single_apply, Fin.snoc_last, Fin.snoc_last, if_pos]
    intro l hl
    induction l using Fin.lastCases with
    | last => exact absurd rfl hl
    | cast l => rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [single_apply, if_neg, zero_mul]
    intro h
    apply hb'
    funext l
    have := h l.castSucc (Fin.castSucc_lt_last l).ne
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at this
    exact this.symm
  · intro h
    exact absurd (Finset.mem_univ _) h

section Map

variable {S : Type*} [CommRing S] (f : k →+* S)

/-- Ring homomorphisms carry `K` on a set of sites to `K` for the image of the unit. -/
theorem map_kSet {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset ι) :
    (kSet v n T).map f = kSet (Units.map (f : k →* S) v) n T := by
  unfold kSet
  rw [Matrix.diagonal_map (map_zero f)]
  congr 1
  funext a
  exact map_val_zpow v f _

/-- Ring homomorphisms carry `E` on the tensor power to `E` for the image of the unit. -/
theorem map_eAll : (eAll v n m).map f = eAll (Units.map (f : k →* S) v) n m := by
  unfold eAll
  have h : ∀ M : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) k,
      M.map f = f.mapMatrix M := fun M => rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_kSet, map_single, Sl2Weyl.map_E]

/-- Ring homomorphisms carry `F` on the tensor power to `F` for the image of the unit. -/
theorem map_fAll : (fAll v n m).map f = fAll (Units.map (f : k →* S) v) n m := by
  unfold fAll
  have h : ∀ M : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) k,
      M.map f = f.mapMatrix M := fun M => rfl
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_mul, map_kSet, map_single, Sl2Weyl.map_F, map_inv]

/-- Ring homomorphisms carry the braiding to the braiding for the image of the unit. -/
theorem map_braiding {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (braiding v n i j).map f = braiding (Units.map (f : k →* S) v) n i j := by
  unfold braiding
  rw [← map_rSite]
  rfl

end Map

end QuantumGroup.Sl2RMatrix
