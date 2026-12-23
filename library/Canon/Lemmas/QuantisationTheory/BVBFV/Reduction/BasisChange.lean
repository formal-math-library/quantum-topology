/-
The torsion factor under a change of the bases of the classes.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Fibre
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsionExistence
import Canon.Lemmas.FieldTheory.BVBFV.PeriodsAgree
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Changing the bases of cohomological residual fields

Two sets of coordinates on the classes, for any two gauge fixings, differ by a matrix `θ` in each
degree.  The torsion factor gets multiplied by `∏ p, |det θ p| ^ ((-1) ^ (p + 1))` to the number
of components, the power `-1` of the Berezinian of `θ`, and so does the constant of every fibre
integral between the two spaces.  Hence the torsion factor of cohomological residual fields, taken
through any gauge fixing, coordinates, reduction and fibre integral, is the one in their own
coordinates.

## Main results

* `QuantisationTheory.BVBFV.torsionFactor_change`: the transformation law.
* `QuantisationTheory.BVBFV.frameBerezinian_change`: the Berezinian of a reduction.
* `QuantisationTheory.BVBFV.fibreConstant_change`: the constant of a fibre integral.
* `QuantisationTheory.BVBFV.isTorsionFactor_ofBases_iff`: independence of the choices.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P}
  (c : ResidualBases gf) (c' : ResidualBases gf')

/-- Two sets of coordinates have the same ranks. -/
theorem rank_eq (p : Fin (n + 2)) : c'.rank p = c.rank p := by
  rw [← Fintype.card_fin (c'.rank p), ← Fintype.card_fin (c.rank p),
    ← finrank_eq_card_basis (c'.basisA p), ← finrank_eq_card_basis (c.basisA p)]

/-- The determinant of the classes of `c'` in the classes of `c` in one degree. -/
def basisDet (p : Fin (n + 2)) : ℝ :=
  (c.basisA p).det fun j => c'.basisA p (Fin.cast (rank_eq c c' p).symm j)

/-- The power `-1` of the absolute Berezinian of the change from `c` to `c'`. -/
def basisFactor : ℝ :=
  ∏ p : Fin (n + 2), |basisDet c c' p| ^ ((-1 : ℤ) ^ ((p : ℕ) + 1))

theorem basisDet_ne_zero (p : Fin (n + 2)) : basisDet c c' p ≠ 0 := by
  have h := (c.basisA p).isUnit_det ((c'.basisA p).reindex (finCongr (rank_eq c c' p)))
  have e : (⇑((c'.basisA p).reindex (finCongr (rank_eq c c' p)))) =
      fun j => c'.basisA p (Fin.cast (rank_eq c c' p).symm j) := funext fun j => by
    simp [Basis.reindex_apply]
  rw [e] at h
  exact h.ne_zero

theorem basisFactor_pos : 0 < basisFactor c c' :=
  Finset.prod_pos fun p _ => zpow_pos (abs_pos.2 (basisDet_ne_zero c c' p)) _

/-- No change has the factor one. -/
theorem basisFactor_self : basisFactor c c = 1 :=
  Finset.prod_eq_one fun p _ => by simp [basisDet, Basis.det_self]

/-- A determinant does not see how the index is written. -/
theorem det_congr_index {V : Type*} [AddCommGroup V] [Module ℝ V] {r k : ℕ}
    (b : Basis (Fin r) ℝ V) (b' : Basis (Fin k) ℝ V) (e : k = r)
    (hb : ∀ j, b' j = b (Fin.cast e j)) (v : Fin r → V) :
    b'.det (fun j => v (Fin.cast e j)) = b.det v := by
  subst e
  rw [Basis.eq_of_apply_eq (b₁ := b') (b₂ := b) hb]
  rfl

/-- **The torsion factor transforms by the power `-1` of the Berezinian of the change of the
classes, for every component.** -/
theorem torsionFactor_change {N : ℕ} {κ κ' : LaurentSeries ℂ}
    (h : FieldTheoryResults.BVBFV.IsTorsionFactor c N κ) (h' : FieldTheoryResults.BVBFV.IsTorsionFactor c' N κ') :
    κ' = HahnSeries.single 0 ((basisFactor c c' ^ N : ℝ) : ℂ) * κ := by
  obtain ⟨k, b, t, hb, ht, rfl⟩ := h
  obtain ⟨k', b', t', hb', ht', rfl⟩ := h'
  obtain rfl : k' = k := funext fun p => by
    rw [← Fintype.card_fin (k' p), ← Fintype.card_fin (k p), ← finrank_eq_card_basis (b' p),
      ← finrank_eq_card_basis (b p)]
  obtain ⟨N₀, hN⟩ := ht.sq_eq_mul ht' fun _ hT _ => periodsAgree hT
  let a : ℕ → ℝ := fun q => (b q).det (b' q)
  have ha : ∀ q, ((b' q).toMatrix (b q)).det = (a q)⁻¹ := fun q => by
    rw [← Basis.det_apply]
    exact eq_inv_of_mul_eq_one_right
      (((b q).det_mul_det (b' q) (b q)).trans (b q).det_self)
  have hout : ∀ q, n + 1 < q → a q = 1 := fun q hq => by
    have : IsEmpty (Fin (k' q)) :=
      ⟨fun i => (b q).ne_zero i (P.cohomologyA_eq_zero (by omega) _)⟩
    show (b q).det (b' q) = 1
    rw [Basis.det_apply]
    exact Matrix.det_isEmpty
  have hain : ∀ p : Fin (n + 2), a p = basisDet c c' p := fun p => by
    obtain ⟨e, he⟩ := hb p
    obtain ⟨e', he'⟩ := hb' p
    show (b p).det (b' p) = _
    rw [show (⇑(b' (p : ℕ))) =
        fun j => c'.basisA p (Fin.cast (rank_eq c c' p).symm (Fin.cast e j)) from
      funext fun j => (he' j).trans (congrArg (c'.basisA p) (Fin.ext rfl))]
    exact det_congr_index (c.basisA p) (b p) e he fun j =>
      c'.basisA p (Fin.cast (rank_eq c c' p).symm j)
  have hsq : t' ^ 2 = (t * basisFactor c c') ^ 2 := by
    rw [hN _ (le_max_left N₀ (n + 2)), mul_pow, basisFactor, ← Finset.prod_pow,
      ← Finset.prod_subset (Finset.range_mono (le_max_right N₀ (n + 2))) fun q _ hq => by
        rw [Finset.mem_range] at hq
        rw [ha, hout q (by omega)]; simp,
      Finset.prod_range]
    refine congrArg (t ^ 2 * ·) (Finset.prod_congr rfl fun p _ => ?_)
    rw [ha, hain, ← sq_abs, abs_inv, inv_pow, inv_zpow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← zpow_neg]
    exact congrArg _ (by rw [pow_succ]; ring)
  obtain rfl : t' = t * basisFactor c c' :=
    (pow_left_inj₀ ht'.pos.le (mul_pos ht.pos (basisFactor_pos c c')).le two_ne_zero).1 hsq
  rw [HahnSeries.single_mul_single, zero_add]
  refine congrArg _ ?_
  push_cast
  ring

/-- A torsion factor in some coordinates gives one in all: its triangulation computes both. -/
theorem exists_torsionFactor_change {N : ℕ} {κ' : LaurentSeries ℂ}
    (h' : FieldTheoryResults.BVBFV.IsTorsionFactor c' N κ') :
    ∃ κ, FieldTheoryResults.BVBFV.IsTorsionFactor c N κ := by
  obtain ⟨k, b, t, hb, ht, -⟩ := h'
  obtain ⟨T, Z, hT, hcov, -⟩ := ht
  have hk : ∀ p : Fin (n + 2), k p = c.rank p := fun p => (hb p).1.trans (rank_eq c c' p)
  let h : ∀ p, Basis (Fin (k p)) ℝ (P.cohomologyA p) := fun p =>
    if hp : p < n + 2 then (c.basisA ⟨p, hp⟩).reindex (finCongr (hk ⟨p, hp⟩).symm) else b p
  obtain ⟨t', ht'⟩ := exists_isRelativeTorsion hT hcov (periodsAgree hT) h
  refine ⟨_, k, h, t', fun p => ⟨hk p, fun j => ?_⟩, ht', rfl⟩
  simp only [h, dif_pos p.2, Basis.reindex_apply]
  rfl

/-- The coordinates of `c'` as coordinates of `c`. -/
def resEquiv : c'.gaugeData.Res ≃ c.gaugeData.Res :=
  Equiv.sigmaCongrRight fun p => finCongr (rank_eq c c' p)

variable {c c'} {M : Bool → c'.gaugeData.Res → c.gaugeData.Res → ℝ}

/-- A reduction between cohomological residual fields keeps the degree. -/
theorem reduction_eq_zero
    (hM : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') M) (k : Bool)
    {p q : Fin (n + 2)} (h : q ≠ p) (i : Fin (c'.rank p)) (j : Fin (c.rank q)) :
    M k ⟨p, i⟩ ⟨q, j⟩ = 0 :=
  hM.1 k ⟨p, i⟩ ⟨q, j⟩ fun e => h (Fin.ext e)

/-- **The matrix of a reduction on the `A`-fields is that of the classes.** -/
theorem reduction_true
    (hM : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') M)
    (p : Fin (n + 2)) (i : Fin (c'.rank p)) :
    ∑ j, M true ⟨p, i⟩ ⟨p, j⟩ • c.basisA p j = c'.basisA p i := by
  let a : c'.gaugeData.Res → ℝ := fun t => if t = ⟨p, i⟩ then 1 else 0
  have ha : ∀ t : c'.gaugeData.Res, t.1 ≠ p → a t = 0 := fun t ht =>
    if_neg fun e => ht (congrArg Sigma.fst e)
  have h := hM.2.2.2.2.1 (p : ℕ) a (gf'.repA _ (c'.basisA p i))
    (gf.repA _ (∑ j, M true ⟨p, i⟩ ⟨p, j⟩ • c.basisA p j))
    (fun t ht => ha t fun e => ht (congrArg Fin.val e)) fun x w => by
      refine ⟨?_, ?_⟩
      · refine Eq.trans ?_ (sum_representatives c' p a ha x w).symm
        rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
          show a ⟨p, i⟩ = 1 from if_pos rfl, one_smul]
        have hne : (⟨p, j⟩ : c'.gaugeData.Res) ≠ ⟨p, i⟩ := fun e => hj (by
          cases e; rfl)
        rw [show a ⟨p, j⟩ = 0 from if_neg hne]
        exact zero_smul ℝ _
      · refine (sum_representatives c p (fun r => M true ⟨p, i⟩ r)
          (fun r hr => reduction_eq_zero hM true hr i r.2) x w).symm.trans ?_
        refine Finset.sum_congr rfl fun r _ => congrArg (· * _) ?_
        exact (Fintype.sum_eq_single (⟨p, i⟩ : c'.gaugeData.Res) fun t ht => by
          rw [show a t = 0 from if_neg ht, zero_mul]).trans
            (by rw [show a ⟨p, i⟩ = 1 from if_pos rfl, one_mul]) |>.symm
  rwa [gf.classA_repA, gf'.classA_repA] at h

/-- The blocks of a reduction in one degree. -/
def block (M : Bool → c'.gaugeData.Res → c.gaugeData.Res → ℝ) (k : Bool) (p : Fin (n + 2)) :
    Matrix (Fin (c'.rank p)) (Fin (c'.rank p)) ℝ :=
  Matrix.of fun i j => M k ⟨p, i⟩ ⟨p, Fin.cast (rank_eq c c' p) j⟩

/-- The block of the `A`-fields has the determinant of the classes. -/
theorem det_block_true
    (hM : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') M)
    (p : Fin (n + 2)) : (block M true p).det = basisDet c c' p := by
  rw [basisDet, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_submatrix_equiv_self (finCongr (rank_eq c c' p)).symm]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [Basis.toMatrix_apply, ← reduction_true hM p (Fin.cast (rank_eq c c' p).symm j),
      Basis.repr_sum_self]
  rfl

/-- The block of the `B`-fields has the inverse determinant. -/
theorem det_block_false
    (hM : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') M)
    (p : Fin (n + 2)) : (block M false p).det = (basisDet c c' p)⁻¹ := by
  have h1 : block M true p * (block M false p).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Eq.trans ?_ ((hM.2.1 ⟨p, i⟩ ⟨p, j⟩).trans
      (if_congr ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, fun e => e ▸ rfl⟩ rfl rfl))
    refine Eq.trans ?_ ((Fintype.sum_sigma _).trans (Finset.sum_eq_single p (fun q _ hq =>
      Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (reduction_eq_zero hM true hq i l) _)
        (by simp))).symm
    exact (finCongr (rank_eq c c' p)).sum_comp fun l => M true ⟨p, i⟩ ⟨p, l⟩ * M false ⟨p, j⟩ ⟨p, l⟩
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, det_block_true hM] at h2
  exact eq_inv_of_mul_eq_one_right h2

variable {ι : Type} [Fintype ι]

/-- **The Berezinian of the matrix of a reduction between cohomological residual fields.** -/
theorem frameBerezinian_change
    (hM : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') M)
    {de : Fin 0 → ℤ} (e f : Fin 0 → Bool × ι × c.gaugeData.Res → ℝ)
    (σ : (Bool × ι × c'.gaugeData.Res) ⊕ Fin 0 ⊕ Fin 0 ≃ Bool × ι × c.gaugeData.Res)
    (hσ : ∀ x, Even (coordinateDegree c.gaugeData.deg (σ x)) ↔
      Even (frameDegree c'.gaugeData.deg de x)) :
    frameBerezinian c'.gaugeData.deg de σ (componentMatrix ι M) e f =
      (basisFactor c c' ^ Fintype.card ι) ^ 2 := by
  let X := (Bool × ι × c'.gaugeData.Res) ⊕ Fin 0 ⊕ Fin 0
  let σ₀ : X ≃ Bool × ι × c.gaugeData.Res :=
    (Equiv.sumEmpty _ _).trans ((Equiv.refl Bool).prodCongr ((Equiv.refl ι).prodCongr (resEquiv c
        c')))
  let fd : X → ℤ := frameDegree c'.gaugeData.deg de
  have hσ₀ : ∀ x, coordinateDegree c.gaugeData.deg (σ₀ x) = fd x := by
    rintro (⟨k, i, ⟨p, j⟩⟩ | r | r)
    · cases k <;> rfl
    · exact r.elim0
    · exact r.elim0
  let A₀ : Matrix X X ℝ := Matrix.of fun x y => Sum.elim (componentMatrix ι M) (Sum.elim e f) x (σ₀
      y)
  let s : Bool → ι → Fin (n + 2) → ℤ := fun k _ p => if k then 1 - (p : ℕ) else (p : ℕ) - 2
  have hblock : ∀ (Q : ℤ → Prop) [DecidablePred Q],
      |(Matrix.of fun (x y : {x : X // Q (fd x)}) => A₀ x.1 y.1).det| =
        ∏ K : Bool × ι × Fin (n + 2),
          if Q (s K.1 K.2.1 K.2.2) then |(block M K.1 K.2.2).det| else 1 := by
    intro Q _
    let E : (Σ K : {K : Bool × ι × Fin (n + 2) // Q (s K.1 K.2.1 K.2.2)}, Fin (c'.rank K.1.2.2)) ≃
        {x : X // Q (fd x)} :=
      { toFun := fun z => ⟨Sum.inl (z.1.1.1, z.1.1.2.1, ⟨z.1.1.2.2, z.2⟩), z.1.2⟩
        invFun := fun
          | ⟨Sum.inl (k, i, ⟨p, j⟩), h⟩ => ⟨⟨(k, i, p), h⟩, j⟩
          | ⟨Sum.inr (Sum.inl r), _⟩ => r.elim0
          | ⟨Sum.inr (Sum.inr r), _⟩ => r.elim0
        left_inv := fun z => rfl
        right_inv := by
          rintro ⟨⟨k, i, ⟨p, j⟩⟩ | r | r, h⟩
          exacts [rfl, r.elim0, r.elim0] }
    rw [← Matrix.det_submatrix_equiv_self E,
      show (Matrix.of fun (x y : {x : X // Q (fd x)}) => A₀ x.1 y.1).submatrix E E =
        Matrix.blockDiagonal' fun K : {K : Bool × ι × Fin (n + 2) // Q (s K.1 K.2.1 K.2.2)} =>
          block M K.1.1 K.1.2.2 from ?_]
    · let : LinearOrder {K : Bool × ι × Fin (n + 2) // Q (s K.1 K.2.1 K.2.2)} :=
        LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
      rw [(Matrix.blockTriangular_blockDiagonal' _).det_fintype, Finset.abs_prod,
        ← Finset.prod_filter, Finset.prod_subtype (Finset.univ.filter fun K : Bool × ι × Fin (n +
            2) =>
          Q (s K.1 K.2.1 K.2.2)) (p := fun K => Q (s K.1 K.2.1 K.2.2)) (fun K => by simp) fun K =>
              |(block M K.1 K.2.2).det|]
      refine Finset.prod_congr rfl fun K _ => congrArg _ ?_
      rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype K).symm]
      exact congrArg Matrix.det (Matrix.ext fun x y => Matrix.blockDiagonal'_apply_eq
        (fun L : {K : Bool × ι × Fin (n + 2) // Q (s K.1 K.2.1 K.2.2)} => block M L.1.1 L.1.2.2)
        K x y)
    · ext ⟨⟨⟨k, i, p⟩, h⟩, a⟩ ⟨⟨⟨k', i', p'⟩, h'⟩, b⟩
      show componentMatrix ι M (k, i, ⟨p, a⟩) (k', i', ⟨p', Fin.cast (rank_eq c c' p') b⟩) = _
      by_cases he : (k, i, p) = (k', i', p')
      · obtain ⟨rfl, rfl, rfl⟩ : k = k' ∧ i = i' ∧ p = p' := by simpa using he
        rw [Matrix.blockDiagonal'_apply_eq]
        simp [componentMatrix, block]
      · rw [Matrix.blockDiagonal'_apply_ne _ _ _ fun e => he (congrArg Subtype.val e)]
        simp only [componentMatrix]
        split
        next hh =>
          obtain ⟨rfl, rfl⟩ := hh
          exact reduction_eq_zero hM k (fun e => he (by rw [e])) a _
        next => rfl
  let π : X ≃ X := σ.trans σ₀.symm
  have hπ : ∀ x, Even (fd x) ↔ Even (fd (π x)) := fun x => by
    rw [← hσ₀ (π x)]
    exact ((hσ x).symm).trans (by simp [π])
  have hperm : ∀ (Q : ℤ → Prop) [DecidablePred Q], (∀ x, Q (fd x) ↔ Q (fd (π x))) →
      |(Matrix.of fun (x y : {x : X // Q (fd x)}) =>
        Sum.elim (componentMatrix ι M) (Sum.elim e f) x.1 (σ y.1)).det| =
      |(Matrix.of fun (x y : {x : X // Q (fd x)}) => A₀ x.1 y.1).det| := by
    intro Q _ hQ
    rw [show (Matrix.of fun (x y : {x : X // Q (fd x)}) =>
        Sum.elim (componentMatrix ι M) (Sum.elim e f) x.1 (σ y.1)) =
      (Matrix.of fun (x y : {x : X // Q (fd x)}) => A₀ x.1 y.1).submatrix id (π.subtypeEquiv hQ)
      from Matrix.ext fun x y => by simp [A₀, π], Matrix.det_permute', abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π.subtypeEquiv hQ)) with h | h <;> simp [h]
  rw [frameBerezinian]
  rw [hperm Even hπ, hperm Odd (fun x => Int.not_even_iff_odd.symm.trans
    ((not_congr (hπ x)).trans Int.not_even_iff_odd)), hblock, hblock, ← Finset.prod_div_distrib]
  refine (Finset.prod_congr rfl fun K _ => ?_ : _ =
    ∏ K : Bool × ι × Fin (n + 2), |basisDet c c' K.2.2| ^ ((-1 : ℤ) ^ ((K.2.2 : ℕ) + 1))).trans ?_
  · obtain ⟨k, i, p⟩ := K
    rcases Nat.even_or_odd (p : ℕ) with hp | hp
    · have h1 : ((-1 : ℤ) ^ ((p : ℕ) + 1)) = -1 := (Odd.neg_one_pow (by simpa using hp.add_one))
      have hz : Even ((p : ℕ) : ℤ) := (Int.even_coe_nat _).2 hp
      cases k <;>
        simp [s, det_block_true hM, det_block_false hM, h1, Int.even_sub, Int.odd_sub, hz,
          Int.not_odd_iff_even.2 hz, abs_inv]
    · have h1 : ((-1 : ℤ) ^ ((p : ℕ) + 1)) = 1 := (hp.add_one).neg_one_pow
      have hz : Odd ((p : ℕ) : ℤ) := (Int.odd_coe_nat _).2 hp
      cases k <;>
        simp [s, det_block_true hM, det_block_false hM, h1, Int.even_sub, Int.odd_sub, hz,
          Int.not_even_iff_odd.2 hz, abs_inv]
  · simp [Fintype.prod_prod_type, basisFactor, ← pow_mul]

/-- **The constant of a fibre integral between cohomological residual fields is the factor of the
change of the classes, for every component.** -/
theorem fibreConstant_change
    (hM : IsResidualReduction (ResidualSpace.ofBases c) (ResidualSpace.ofBases c') M)
    {F : List (compositeSpace n P.N ι c.gaugeData.Res P.aPart c.gaugeData.deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace n P.N ι c'.gaugeData.Res P.aPart c'.gaugeData.deg).Point → StateRing}
    {κ : LaurentSeries ℂ}
    (hF : ∃ L, IsFibreIntegral n P.aPart c.gaugeData.deg c'.gaugeData.deg (componentMatrix ι M) L
      F Ψ₀ κ) :
    κ = HahnSeries.single 0 ((basisFactor c c' ^ Fintype.card ι : ℝ) : ℂ) := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, hσ, -, -, -, -, -, -, -, rfl⟩ := hF
  obtain rfl : m = 0 := by
    have h := Fintype.card_congr σ
    have hres := Fintype.card_congr (resEquiv c c')
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    rw [hres] at h
    omega
  rw [gaussianFactor, frameBerezinian_change hM e f σ hσ,
    Real.sqrt_sq (pow_nonneg (basisFactor_pos c c').le _)]
  simp [gaussianNormalisation, Matrix.signature, Matrix.posInertia, Matrix.negInertia,
    Matrix.charpoly, Matrix.det_isEmpty]

/-- **The torsion factor of cohomological residual fields does not depend on the gauge fixing, the
coordinates, the reduction and the fibre integral: it is the factor in their own coordinates.** -/
theorem isTorsionFactor_ofBases_iff (ι : Type) [Fintype ι] {κ : LaurentSeries ℂ} :
    (ResidualSpace.ofBases c).IsTorsionFactor ι κ ↔
      FieldTheoryResults.BVBFV.IsTorsionFactor c (Fintype.card ι) κ := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨gf', c', M, Ψ₀, κ₀, hM, hF, hτ⟩
    obtain ⟨τ, hτ₀⟩ := exists_torsionFactor_change c c' hτ
    have h := torsionFactor_change c c' hτ₀ hτ
    rw [fibreConstant_change hM hF, mul_comm κ] at h
    obtain rfl := mul_left_cancel₀ (HahnSeries.single_ne_zero
      (Complex.ofReal_ne_zero.2 (pow_pos (basisFactor_pos c c') _).ne')) h
    exact hτ₀
  · obtain ⟨M, hM⟩ := exists_isResidualReduction_ofBases (ResidualSpace.ofBases c) c
    obtain ⟨Ψ₀, κ₀, hF⟩ := exists_isFibreIntegral_exp (ι := ι) hM
    refine ⟨gf, c, M, Ψ₀, κ₀, hM, hF, ?_⟩
    rw [fibreConstant_change hM hF, basisFactor_self]
    simpa using h

end QuantisationTheory.BVBFV
