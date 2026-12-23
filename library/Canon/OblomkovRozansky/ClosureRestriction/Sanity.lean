import Canon.OblomkovRozansky.ClosureRestriction
import Canon.OblomkovRozansky.Generators.Sanity
import Canon.Lemmas.OblomkovRozansky.KnorrerSwitch
import Canon.Lemmas.OblomkovRozansky.PairFactorization

/-!
# Tests of the restriction to the closure

* The closure is embedded by `(X, 1, Y', 1, Y)`: `Y'` is the matrix of the first copy.  Up to the
  action of `G` this is exactly the locus where `g₁⁻¹ X g₁` is upper triangular and `g₁ = g₂`.
* On the factorization of the potential for `GL₂` the lowest generator becomes odd, with the
  character `t₁ t₀⁻¹ λ⁻² μ⁻¹`; the restricted differential has the two matrices in this order,
  with opposite signs, and is not zero.
* For `GL₁` there is no twist.  In higher rank a correction along a root is the sum of those of
  the two copies.
* On the unit of every rank the product of all generators becomes an even cycle on which the torus
  of `B` acts trivially: with the twist the identity braid closes to a generator without a line
  bundle; the twist is the character and the parity of the bottom generator of the unit, so the
  restriction multiplies every representation and parity by those of that generator.
* Where `Y' = Y` the map is the closure map `(X, Y) ↦ (X, e, Y)` on both copies, and the stable
  triples are the points whose frames are cyclic.  The potential vanishes on the image only
  because `X` is upper triangular.
* With the twist the restriction has, in every weight, the Čech homology of the untwisted
  pullback to `g₁ = g₂ = 1`, `Y₁ = Y₂` with `X` any matrix, where neither `Y'` nor a twist is left.
  Without the twist the top generator of the unit would carry a character of the torus of `B`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization
open scoped TensorProduct

namespace OblomkovRozansky.ClosureRestrictionSanity

open PairFactorization

theorem copies_order (n : ℕ) (z : RestrictedPoint n) :
    (closureRestriction n z).X = z.triple.X ∧ (closureRestriction n z).Y 0 = z.Y' ∧
      (closureRestriction n z).Y 1 = z.triple.Y ∧
      (closureRestriction n z).g 0 = (closureRestriction n z).g 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The closure lies in the zero set of the entries of `g₁⁻¹ X g₁` below the diagonal. -/
theorem closurePoint_mem_restriction {n : ℕ} (z : RestrictedPoint n) (i j : Fin n) (h : j < i) :
    framedX (closurePoint z) i j = 0 := by
  simp [framedX, closurePoint, z.triple.upper h]

/-- With the frames equal, every point of that zero set is a translate under `G` of a point of the
closure, for every framing vector. -/
theorem exists_closurePoint {n : ℕ} (x : ConfigPoint n 2) (v : Fin n → ℂ)
    (hx : ∀ i j, j < i → framedX (n := n) x i j = 0) (hg : x.g 1 = x.g 0) :
    ∃ z : RestrictedPoint n, z.triple.v = v ∧
      ((x.g 0, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • closurePoint z = x := by
  refine ⟨(⟨framedX (n := n) x, x.Y 1, v, fun i j h => hx i j h, fun i j h => x.Y_strict 1 i j h⟩,
    ⟨x.Y 0, x.Y_strict 0⟩), rfl, ?_⟩
  refine ConfigPoint.ext ?_ ?_ ?_
  · simp [smul_X, closurePoint, framedX, Matrix.mul_assoc]
  · funext k
    fin_cases k <;> simp [smul_g, closurePoint, hg]
  · funext k
    fin_cases k <;> simp [smul_Y, closurePoint]

/-- The element of the torus with the given diagonal and scalings. -/
def torusElement (t : Fin 2 → ℂˣ) (l m : ℂˣ) : EquivGroup Unit 2 1 :=
  ((), fun _ => borelDiag t, l, m)

theorem lowest_generator_odd :
    (restrictToClosureObj twoStrandObj).sign (twoStrandVector false false) =
      -twoStrandVector false false := by
  show (-1 : ℂ) ^ lowerCount 2 • TensorProduct.map pairSign pairSign
    (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) = _
  simp [lowerCount, pairSign, twoStrandVector]
  exact neg_one_smul ℂ (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ))

theorem roots_two (a : Root 2 1) : a = ⟨0, 0, 1, by decide⟩ := by
  obtain ⟨c, i, j, h⟩ := a
  have : i = 0 ∧ j = 1 := by
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  exact Root.ext' (Subsingleton.elim _ _) this.1 this.2

theorem closureCharacter_torusElement (t : Fin 2 → ℂˣ) (l m : ℂˣ) :
    closureCharacter 2 (torusElement t l m) = t 1 * (t 0)⁻¹ * (l⁻¹ ^ 2 * m⁻¹) := by
  have hu : (Finset.univ : Finset (Root 2 1)) = {⟨0, 0, 1, by decide⟩} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun a _ => roots_two a⟩
  refine Units.ext ?_
  simp [closureCharacter, torusElement, hu, lowerCount, borelEntry]

theorem lowest_generator_weight (t : Fin 2 → ℂˣ) (l m : ℂˣ) :
    (restrictToClosureObj twoStrandObj).rep (torusElement t l m) (twoStrandVector false false) =
      ((t 1 : ℂ) * (t 0 : ℂ)⁻¹ * ((l : ℂ)⁻¹ ^ 2 * (m : ℂ)⁻¹)) • twoStrandVector false false := by
  show (closureCharacter 2 (torusElement t l m) : ℂ) • TensorProduct.map (pairRep _ _) (pairRep _ _)
    (((1, 0) : ℂ × ℂ) ⊗ₜ[ℂ] ((1, 0) : ℂ × ℂ)) = _
  simp [closureCharacter_torusElement, twoStrandVector, pairRep_apply]
  rfl

/-- The twist is not trivial. -/
theorem lowest_generator_weight_value (u : ℂˣ) (hu : (u : ℂ) = 2) :
    (restrictToClosureObj twoStrandObj).rep (torusElement ![1, u] 1 1)
        (twoStrandVector false false) = (2 : ℂ) • twoStrandVector false false := by
  rw [lowest_generator_weight]
  congr 1
  simp [hu]

/-- On the closure the differential in form degree zero is that of the tensor product at the
embedded point. -/
theorem differential_apply (z : RestrictedPoint 2) (p q : ℂ × ℂ) :
    (restrictToClosureObj twoStrandObj).diff ∅ z (p ⊗ₜ[ℂ] q) =
      pairMap (z.Y' 0 1) 0 p ⊗ₜ[ℂ] q + pairSign p ⊗ₜ[ℂ] pairMap (-z.triple.Y 0 1) 0 q := by
  have hX : z.triple.X 1 0 = 0 := z.triple.upper (show (0 : Fin 2) < 1 by decide)
  have hb : ∀ k, PairFactorization.lowerEntry k (closurePoint z) = 0 := fun k => by
    simpa [PairFactorization.lowerEntry, closurePoint] using hX
  show ∑ A ∈ (∅ : Finset (Root 2 1)).powerset,
      (Forms.shuffle A (∅ \ A) • twoStrandObj.diff (splitRoots A ∅) (closurePoint z)) (p ⊗ₜ[ℂ] q) = _
  rw [Finset.powerset_empty, Finset.sum_singleton]
  show (Forms.shuffle ∅ (∅ \ (∅ : Finset (Root 2 1))) •
      ((configurationSpace 2 2).leftField (ℂ × ℂ) (Forms.single ∅ fun y => pairMap (upperEntry 0 y) (PairFactorization.lowerEntry 0 y)) +
        (configurationSpace 2 2).rightField pairSign 1
          (Forms.single ∅ fun y => pairMap ((-upperEntry 1) y) (PairFactorization.lowerEntry 1 y)))
        (splitRoots ∅ ∅) (closurePoint z)) (p ⊗ₜ[ℂ] q) = _
  rw [show splitRoots (∅ : Finset (Root 2 1)) ∅ = ∅ from by simp [splitRoots],
    show Forms.shuffle (∅ : Finset (Root 2 1)) (∅ \ ∅) = 1 from by simp, one_smul]
  show (Forms.single ∅ (fun y => pairMap (upperEntry 0 y) (PairFactorization.lowerEntry 0 y)) ∅
      (closurePoint z)).rTensor (ℂ × ℂ) (p ⊗ₜ[ℂ] q) +
    TensorProduct.map (pairSign ^ (1 : ℕ))
      (Forms.single ∅ (fun y => pairMap ((-upperEntry 1) y) (PairFactorization.lowerEntry 1 y)) ∅ (closurePoint z))
        (p ⊗ₜ[ℂ] q) = _
  simp only [Forms.single_apply_self, hb, LinearMap.rTensor_tmul, TensorProduct.map_tmul, pow_one]
  rfl

theorem first_copy_differential (z : RestrictedPoint 2) :
    (restrictToClosureObj twoStrandObj).diff ∅ z (twoStrandVector true false) =
      z.Y' 0 1 • twoStrandVector false false := by
  refine (differential_apply z (0, 1) (1, 0)).trans ?_
  simp [pairMap_apply, pairSign, twoStrandVector]
  rw [show ((z.Y' 0 1, 0) : ℂ × ℂ) = z.Y' 0 1 • ((1, 0) : ℂ × ℂ) from by simp,
    ← TensorProduct.smul_tmul', show ((0, 0) : ℂ × ℂ) = 0 from rfl, TensorProduct.tmul_zero,
    add_zero]
  rfl

theorem second_copy_differential (z : RestrictedPoint 2) :
    (restrictToClosureObj twoStrandObj).diff ∅ z (twoStrandVector false true) =
      (-z.triple.Y 0 1) • twoStrandVector false false := by
  refine (differential_apply z (1, 0) (0, 1)).trans ?_
  simp [pairMap_apply, pairSign, twoStrandVector]
  rw [show ((-z.triple.Y 0 1, 0) : ℂ × ℂ) = (-z.triple.Y 0 1) • ((1, 0) : ℂ × ℂ) from by simp,
    TensorProduct.tmul_smul, show ((0, 0) : ℂ × ℂ) = 0 from rfl, TensorProduct.zero_tmul,
    zero_add]
  rfl

/-- A restricted differential that is not zero. -/
theorem restricted_differential_ne_zero :
    (restrictToClosureObj twoStrandObj).diff ≠ 0 := by
  intro h
  let z : RestrictedPoint 2 := (⟨0, 0, 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨!![0, 1; 0, 0], fun i j hij => by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩)
  have e := first_copy_differential z
  rw [h, show z.Y' 0 1 = 1 from rfl, one_smul] at e
  exact twoStrandVector_false_ne_zero e.symm

theorem rank_one_no_twist (X : MixedFactorization (configurationSpace 1 2) (potential 1))
    (h : EquivGroup Unit 1 1) (w : X.carrier) :
    (restrictToClosureObj X).rep h w = X.rep (closureHom 1 h) w ∧
      (restrictToClosureObj X).sign w = X.sign w := by
  have : IsEmpty (Root 1 1) := ⟨fun a => absurd a.row_lt_col (by
    simp [Subsingleton.elim a.row a.col])⟩
  refine ⟨?_, ?_⟩
  · show (closureCharacter 1 h : ℂ) • X.rep (closureHom 1 h) w = _
    simp [closureCharacter, lowerCount]
  · show (-1 : ℂ) ^ lowerCount 1 • X.sign w = _
    simp [lowerCount]

theorem correction_merges {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n)) (a : Root n 1)
    (z : RestrictedPoint n) :
    (restrictToClosureObj X).diff {a} z =
      X.diff {a.moveTo 1} (closureRestriction n z) +
        X.diff {a.moveTo 0} (closureRestriction n z) := by
  have hp : ({a} : Finset (Root n 1)).powerset = {∅, {a}} := by
    ext A; simp [Finset.subset_singleton_iff]
  show ∑ A ∈ ({a} : Finset (Root n 1)).powerset,
      Forms.shuffle A ({a} \ A) • X.diff (splitRoots A {a}) (closurePoint z) = _
  rw [hp, Finset.sum_pair (Finset.singleton_ne_empty a).symm]
  simp [splitRoots]

theorem map_value {n : ℕ}
    {X Y : MixedFactorization (configurationSpace n 2) (potential n)} (f : X ⟶ Y)
    (z : RestrictedPoint n) :
    (restrictToClosureMap f).field ∅ z = f.field ∅ (closureRestriction n z) := by
  show ∑ A ∈ (∅ : Finset (Root n 1)).powerset,
      Forms.shuffle A (∅ \ A) • f.field (splitRoots A ∅) (closurePoint z) = _
  simp [splitRoots]

theorem functor_value :
    (restrictToClosure 2).obj ((CategoryTheory.Quotient.functor _).obj twoStrandObj) =
        (CategoryTheory.Quotient.functor _).obj (restrictToClosureObj twoStrandObj) ∧
      ((restrictToClosure 2).obj ((CategoryTheory.Quotient.functor _).obj twoStrandObj)).as.sign
        (twoStrandVector false false) = -twoStrandVector false false :=
  ⟨rfl, lowest_generator_odd⟩

/-- The restriction to the closure does not kill the factorization of two strands. -/
theorem nontrivial_restrictToClosure_obj :
    Nontrivial ((restrictToClosure 2).obj
      ((CategoryTheory.Quotient.functor _).obj twoStrandObj)).as.carrier :=
  ⟨⟨(twoStrandVector false false : twoStrandObj.carrier), (0 : twoStrandObj.carrier),
    twoStrandVector_false_ne_zero⟩⟩

/-- The twist is inverse to the product of the characters of the generators of the entries of
`X̃` below the diagonal, the Koszul factor of the Knörrer functor. -/
theorem closureCharacter_knorrerFactor {n : ℕ} (s : StrongGroup Unit n 1) :
    closureCharacter n (strongIncl Unit n 1 s) *
        ∏ a : Root n 1, unitRowWeight (a.moveTo 0 : Root n 2) (closureStrong n s) = 1 := by
  rw [closureCharacter_strongIncl]
  simp only [unitRowWeight, unitBottom, closureStrong, MonoidHom.coe_mk, OneHom.coe_mk,
    if_true, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    GeneratorsSanity.card_root, pow_mul, inv_pow, Finset.prod_inv_distrib]
  generalize ∏ i : Root n 1, s.2.1 0 i.row = R
  generalize ∏ i : Root n 1, s.2.1 0 i.col = C
  generalize lowerCount n = m
  refine Units.ext ?_
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_one]
  field_simp

/-- In every rank the twist is carried by a generator of the unit itself, of degree zero in its
Koszul complex: its character on the diagonal torus and its parity are those by which the
restriction changes every factorization. -/
theorem unit_bottom_generator {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) :
    ∃ w : U.carrier, w ≠ 0 ∧
      ∀ (X : MixedFactorization (configurationSpace n 2) (potential n)) (x : X.carrier),
        (∀ (s : StrongGroup Unit n 1), ∃ c : ℂ,
          U.rep (strongIncl (GL (Fin n) ℂ) n 2 (closureStrong n s)) w = c • w ∧
            (restrictToClosureObj X).rep (strongIncl Unit n 1 s) x =
              c • X.rep (strongIncl (GL (Fin n) ℂ) n 2 (closureStrong n s)) x) ∧
        ∃ ε : ℂ, U.sign w = ε • w ∧ (restrictToClosureObj X).sign x = ε • X.sign x := by
  obtain ⟨e, hrep, hsign, -, -⟩ := hU
  refine ⟨e ∅, e.ne_zero _, fun X x => ⟨fun s =>
    ⟨closureCharacter n (strongIncl Unit n 1 s), ?_, ?_⟩, (-1 : ℂ) ^ lowerCount n, ?_, rfl⟩⟩
  · rw [hrep, closureCharacter_strongIncl, Finset.prod_empty, mul_one]
  · rfl
  · rw [hsign, Finset.card_empty, add_zero]

theorem closureCharacter_unitBottom {n : ℕ} (s : StrongGroup Unit n 1) :
    unitBottom (closureStrong n s) *
        (unitBottom (closureStrong n s) * ∏ a : Root n 2, unitRowWeight a (closureStrong n s)) =
      s.2.2.1⁻¹ ^ (2 * lowerCount n) := by
  let e : Root n 2 ≃ Fin 2 × Root n 1 :=
    { toFun := fun a => (a.copy, a.moveTo 0)
      invFun := fun p => p.2.moveTo p.1
      left_inv := fun a => Root.moveTo_copy a
      right_inv := fun p => Prod.ext rfl (Root.ext' (Subsingleton.elim _ _) rfl rfl) }
  rw [← e.symm.prod_comp, Fintype.prod_prod_type, Fin.prod_univ_two]
  simp only [unitRowWeight, unitBottom, e, closureStrong, MonoidHom.coe_mk, OneHom.coe_mk,
    Equiv.coe_fn_symm_mk, Root.moveTo, Fin.reduceEq, if_true, if_false, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, GeneratorsSanity.card_root, pow_mul, inv_pow,
    Finset.prod_inv_distrib]
  generalize ∏ i : Root n 1, s.2.1 0 i.row = R
  generalize ∏ i : Root n 1, s.2.1 0 i.col = C
  generalize lowerCount n = m
  refine Units.ext ?_
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  field_simp

/-- On the unit the product of all generators is, on the closure, an even cycle of weight a power
of `λ`, fixed by the torus of `B`. -/
theorem unit_top_generator {n : ℕ}
    {U : MixedFactorization (configurationSpace n 2) (potential n)}
    (hU : IsUnitFactorization U) :
    ∃ w : U.carrier, w ≠ 0 ∧ (restrictToClosureObj U).sign w = w ∧
      (∀ s : StrongGroup Unit n 1, (restrictToClosureObj U).rep (strongIncl Unit n 1 s) w =
        ((s.2.2.1⁻¹ ^ (2 * lowerCount n) : ℂˣ) : ℂ) • w) ∧
      ∀ z, (restrictToClosureObj U).diff ∅ z w = 0 := by
  obtain ⟨e, hrep, hsign, hdiff, -⟩ := hU
  have hcard : Fintype.card (Root n 2) = 2 * lowerCount n := by
    rw [Fintype.card_congr (⟨fun a => (a.copy, a.moveTo 0), fun p => p.2.moveTo p.1,
      fun a => Root.moveTo_copy a, fun p => Prod.ext rfl (Root.ext' (Subsingleton.elim _ _) rfl rfl)⟩
        : Root n 2 ≃ Fin 2 × Root n 1), Fintype.card_prod, Fintype.card_fin,
      GeneratorsSanity.card_root]
  have heven : U.sign (e Finset.univ) = (-1 : ℂ) ^ lowerCount n • e Finset.univ := by
    rw [hsign, Finset.card_univ, hcard, pow_add, pow_mul]
    simp
  refine ⟨e Finset.univ, e.ne_zero _, ?_, fun s => ?_, fun z => ?_⟩
  · show (-1 : ℂ) ^ lowerCount n • U.sign (e Finset.univ) = e Finset.univ
    rw [heven, smul_smul, ← mul_pow]
    simp
  · show (closureCharacter n (strongIncl Unit n 1 s) : ℂ) •
      U.rep (closureHom n (strongIncl Unit n 1 s)) (e Finset.univ) = _
    rw [closureHom_strongIncl, hrep, closureCharacter_strongIncl, smul_smul, ← Units.val_mul,
      closureCharacter_unitBottom]
  · show ∑ A ∈ (∅ : Finset (Root n 1)).powerset,
      (Forms.shuffle A (∅ \ A) • U.diff (splitRoots A ∅) (closurePoint z)) (e Finset.univ) = 0
    rw [Finset.powerset_empty, Finset.sum_singleton,
      show splitRoots (∅ : Finset (Root n 1)) ∅ = ∅ from by simp [splitRoots],
      show Forms.shuffle (∅ : Finset (Root n 1)) (∅ \ ∅) = 1 from by simp, one_smul]
    refine e.repr.map_eq_zero_iff.1 (Finsupp.ext fun A => ?_)
    rw [Finsupp.zero_apply]
    rcases (Finset.card_le_univ A).lt_or_eq with hlt | heq
    · refine (hdiff (closurePoint z) Finset.univ A (by rwa [Finset.card_univ])).trans ?_
      refine Finset.sum_eq_zero fun a _ => ?_
      have hrow : unitRow a (closurePoint z) = 0 := by
        have h : a.row < a.col := a.row_lt_col
        by_cases hc : a.copy = 0
        · simp [unitRow, hc, framedX, closurePoint, z.triple.upper h]
        · simp [unitRow, hc, transition, closurePoint, h.ne']
      simp [hrow]
    · obtain rfl : A = Finset.univ := Finset.eq_univ_of_card A heq
      have hp := congrArg (fun v => e.repr v Finset.univ)
        (U.homogeneous.parity ∅ (closurePoint z) (e Finset.univ))
      have hs : ∀ v, e.repr (U.sign v) Finset.univ =
          (-1 : ℂ) ^ lowerCount n * e.repr v Finset.univ := by
        intro v
        conv_lhs => rw [← e.sum_repr v]
        simp only [map_sum, map_smul, hsign, smul_smul, e.repr_self, Finsupp.coe_finsetSum,
          Finset.sum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [Finset.card_univ, hcard, pow_add, pow_mul]
        simp [mul_comm]
      simp only [hs, heven, map_smul, Finset.card_empty, Nat.cast_zero, add_zero, zpow_one,
        Finsupp.smul_apply, smul_eq_mul, neg_one_mul] at hp
      have hne : ((-1 : ℂ) ^ lowerCount n) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.1 (CharZero.eq_neg_self_iff.1 hp)).resolve_left hne

/-! ### The closure map of the reduced space and the diagonal of the unreduced one -/

/-- Where `Y' = Y` the point is the image of `(X, Y)` under `(X, Y) ↦ (X, e, Y)`, in both
copies. -/
theorem closureMap_diagonal {n : ℕ} (p : FreeTriple n) :
    closureRestriction n ((p, ⟨p.Y, p.strictlyUpper⟩) : RestrictedPoint n) =
      ⟨p.X, fun _ => 1, fun _ => p.Y, fun _ _ _ h => p.strictlyUpper h⟩ := by
  refine ConfigPoint.ext rfl rfl (funext fun k => ?_)
  fin_cases k <;> rfl

/-- The stable triples are the points over which the frame of the second copy is cyclic. -/
theorem stable_iff_framed {n : ℕ} (z : RestrictedPoint n) :
    z.triple ∈ stableLocus n ↔
      ∀ w, ∃ f ∈ Algebra.adjoin ℂ
          ({(((closureRestriction n z).g 1)⁻¹).val * (closureRestriction n z).X *
              ((closureRestriction n z).g 1).val, (closureRestriction n z).Y 1} :
            Set (Matrix (Fin n) (Fin n) ℂ)),
        f *ᵥ ((((closureRestriction n z).g 1)⁻¹).val *ᵥ z.triple.v) = w := by
  rw [mem_stableLocus_iff_adjoin]
  simp [closurePoint]

/-- The potential `Tr (X (Y' - Y))` vanishes on the whole image, and it would not without the
condition that `X` is upper triangular. -/
theorem potential_zero_needs_upper :
    (∀ z : RestrictedPoint 2, potential 2 (closureRestriction 2 z) = 0) ∧
      ∃ x : ConfigPoint 2 2, x.g = 1 ∧ potential 2 x ≠ 0 :=
  ⟨potential_closurePoint,
    ⟨!![0, 0; 1, 0], 1, ![!![0, 1; 0, 0], 0], fun k i j h => by
        fin_cases k <;> fin_cases i <;> fin_cases j <;> simp at h ⊢⟩,
    rfl, by simp [potential, Matrix.trace, Fin.sum_univ_two]⟩

/-- The restriction has, in every weight and on the cover of the stable points, the Čech homology
of the untwisted pullback to the section `g₁ = g₂ = 1`, `Y₁ = Y₂`. -/
theorem restriction_on_diagonal {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n)) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((restrictToClosureObj X).cechModule (closureCover n)).Homology Finset.univ
        (cochainDegree n 1 q t ε) ≃ₗ[ℂ]
      ((gaugeObj X isNarrowClosed_univ isWideClosed_empty).cechModule (diagonalCover n)).Homology
        Finset.univ (cochainDegree n 1 q t ε)) :=
  nonempty_closureSwitch X (frameCover 1) q t ε

/-- That section has `g₁ = g₂ = 1` and `Y₁ = Y₂`, with no condition on `X`, and the pullback to it
takes the action without a character. -/
theorem diagonal_section {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n)) :
    (∀ x : FramedPoint n 2, x ∈ gaugeSet Finset.univ ∅ ↔
      x.config.g 0 = 1 ∧ x.config.g 1 = 1 ∧ x.config.Y 0 = x.config.Y 1) ∧
    ∀ h w, (gaugeObj X isNarrowClosed_univ isWideClosed_empty).rep h w =
      X.rep (closureHom n h) w := by
  refine ⟨fun x => ⟨fun ⟨h₀, h₁, hu, _⟩ => ⟨h₀, h₁, ?_⟩,
    fun ⟨h₀, h₁, e⟩ => ⟨h₀, h₁, fun a _ => by simp [upperDifference, e], fun a ha => by
      simp at ha⟩⟩, fun _ _ => rfl⟩
  ext i j
  rcases lt_or_ge i j with hij | hij
  · simpa [upperDifference, sub_eq_zero] using hu ⟨0, i, j, hij⟩ (Finset.mem_univ _)
  · rw [x.config.Y_strict 0 i j hij, x.config.Y_strict 1 i j hij]

theorem differential_value {n : ℕ}
    (X : MixedFactorization (configurationSpace n 2) (potential n))
    (z : RestrictedPoint n) :
    (restrictToClosureObj X).diff ∅ z = X.diff ∅ (closureRestriction n z) := by
  show ∑ A ∈ (∅ : Finset (Root n 1)).powerset,
      Forms.shuffle A (∅ \ A) • X.diff (splitRoots A ∅) (closurePoint z) = _
  simp [splitRoots]

/-- Without the twist the top generator of the unit on two strands would have a character of the
torus of `B`: at `t = (1, 2)` it is multiplied by `1/2`, and by `1` after the twist. -/
theorem unit_top_needs_twist
    {U : MixedFactorization (configurationSpace 2 2) (potential 2)}
    (hU : IsUnitFactorization U) (u : ℂˣ) (hu : (u : ℂ) = 2) :
    ∃ w : U.carrier, w ≠ 0 ∧
      U.rep (closureHom 2 (torusElement ![1, u] 1 1)) w = (2 : ℂ)⁻¹ • w ∧
      (restrictToClosureObj U).rep (torusElement ![1, u] 1 1) w = w := by
  obtain ⟨w, hw, -, hrep, -⟩ := unit_top_generator hU
  let s : StrongGroup Unit 2 1 := ((), fun _ => ![1, u], 1, 1)
  have hs : strongIncl Unit 2 1 s = torusElement ![1, u] 1 1 := rfl
  have h := hrep s
  rw [hs] at h
  have h' : (closureCharacter 2 (torusElement ![1, u] 1 1) : ℂ) •
      U.rep (closureHom 2 (torusElement ![1, u] 1 1)) w = w := by
    have := h
    simp only [s, inv_one, one_pow, Units.val_one, one_smul] at this
    exact this
  have hc : (closureCharacter 2 (torusElement ![1, u] 1 1) : ℂ) = 2 := by
    simp [closureCharacter_torusElement, hu]
  refine ⟨w, hw, ?_, by simpa [s] using h⟩
  rw [hc] at h'
  conv_rhs => rw [← h', smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]

end OblomkovRozansky.ClosureRestrictionSanity

end
