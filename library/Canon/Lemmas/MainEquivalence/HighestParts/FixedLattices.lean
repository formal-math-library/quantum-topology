import Canon.Lemmas.LanglandsStatement.Satake.CellAttractor
import Canon.Lemmas.LanglandsStatement.Satake.LevelZeroCell
import Canon.Lemmas.SatakeTheory.Parabolic.Levi
import Canon.Lemmas.SatakeTheory.Parabolic.Standard

/-!
# Lattices fixed by a one-parameter group

Let `l` be a dominant cocharacter of a reductive group. In weight bases `l` grades the
representations. If the windows of a loop contain the components of their members, the class of the
loop is that of a loop of the centraliser of `l`: a class is that of a loop `m u` of the parabolic
subgroup of `l`, with `m` in the centraliser and `u` unipotent, and `u` has no poles.

## Main results

* `FDComod.WeightFrame.pointMatrix_of_fixed`, `FDComod.WeightFrame.isRaising_of_unipotent`: points
  of the centraliser and of the unipotent group in weight bases.
* `Matrix.IsRaising.mem_degreeGE`: the unipotent factor of a graded lattice.
* `MainEquivalence.indicator_mem_frameWindow`: windows of loops of the centraliser.
* `MainEquivalence.exists_fixed_class_eq`: graded windows are those of loops of the centraliser.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement PositiveGradedBialgebra SatakeTheory.Parabolic
  WithConv
open LanglandsStatement.MatrixRealisation
open LaurentSeries (InBand truncate bound degreeGE mulVecLinear)

namespace FDComod.WeightFrame

section Frame

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] {n : ℕ}
  {T : H →ₐc[k] AddMonoidAlgebra k X} {c : Fin n → Fin n → H} (F : WeightFrame T c)
  (hc : IsComatrix (k := k) c) {l : X →+ ℤ} {R : Type u} [CommRing R] [Algebra k R]
  {g : Points k H R}

include hc

/-- The coefficients in a weight basis are homogeneous for conjugation by the torus. -/
theorem sum_mem_grading (a b : Fin n) :
    ∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q ∈
      (innerAction T).grading (F.weight a - F.weight b) := by
  let t := AddMonoidAlgebra.of H X
  have ht : (torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹ =
      torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) (t.comp invMonoidHom) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← torusPoint_mul, show t * t.comp invMonoidHom = 1 from
      MonoidHom.ext fun x => by simp [← map_mul], torusPoint_one]
  rw [CharacterAction.mem_grading]
  change (torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) t * CharacterAction.genericPoint *
    (torusPoint (T : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹).val.ofConv _ = _
  rw [← F.pointMatrix_apply, F.pointMatrix_mul hc, F.pointMatrix_mul hc, ht,
    F.pointMatrix_torusPoint, F.pointMatrix_torusPoint, Matrix.mul_diagonal, Matrix.diagonal_mul,
    F.pointMatrix_apply]
  change AddMonoidAlgebra.single _ (1 : H) * AddMonoidAlgebra.single 0
    (∑ p, ∑ q, (F.inv a p * F.basis q b) • c p q) * AddMonoidAlgebra.single _ (1 : H) = _
  rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul, mul_one,
    add_zero, sub_eq_add_neg]
  rfl

/-- The matrices of fixed points keep the values of the cocharacter on the weights. -/
theorem pointMatrix_of_fixed (hg : ∀ a ∈ fixedIdeal (innerAction T) l, pointHom g a = 0)
    {a b : Fin n} (h : l (F.weight a) ≠ l (F.weight b)) : F.pointMatrix g a b = 0 := by
  rw [F.pointMatrix_apply]
  exact hg _ (Ideal.subset_span ⟨_, by rwa [map_sub, sub_ne_zero], F.sum_mem_grading hc a b⟩)

/-- The matrices of points with the limit `1` raise the cocharacter. -/
theorem isRaising_of_unipotent (hg : ∀ a ∈ unipotentIdeal (innerAction T) l, pointHom g a = 0) :
    (F.pointMatrix g).IsRaising fun a => l (F.weight a) := by
  intro a b (hab : l (F.weight a) ≤ l (F.weight b))
  have hm := F.sum_mem_grading hc a b
  have h1 : F.pointMatrix (1 : Points k H k) a b = (1 : Matrix (Fin n) (Fin n) k) a b :=
    congrFun (congrFun (F.pointMatrix_one hc) a) b
  rw [F.pointMatrix_apply] at h1 ⊢
  rcases hab.lt_or_eq with h | h
  · rw [Matrix.one_apply_ne fun e => h.ne (by rw [e])]
    exact hg _ (attractorIdeal_le_unipotentIdeal _ _ (Ideal.subset_span
      ⟨_, by rw [map_sub]; omega, hm⟩))
  · have h2 := hg _ (sub_algebraMap_counit_mem (innerAction T) l hm (by rw [map_sub, h, sub_self]))
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h2
    refine (h2.trans (congrArg (algebraMap k R) h1)).trans ?_
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

end Frame

end FDComod.WeightFrame

namespace Matrix

variable {k : Type*} [Field k] {n : ℕ} {f : Fin n → ℤ}
  {A A' U U' : Matrix (Fin n) (Fin n) (LaurentSeries k)}

/-- Matrices that keep `f` keep the components of vectors. -/
theorem indicator_mulVec (hA : ∀ a b, A a b ≠ 0 → f a = f b) (c : ℤ)
    (v : Fin n → LaurentSeries k) :
    {a | f a = c}.indicator (A *ᵥ v) = A *ᵥ {a | f a = c}.indicator v := by
  funext a
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Matrix.mulVec, dotProduct]
  split_ifs with ha
  · refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rfl
    · rw [by_contra fun h0 => hb ((hA a b h0).symm.trans ha), zero_mul, zero_mul]
  · refine (Finset.sum_eq_zero fun b _ => ?_).symm
    split_ifs with hb
    · rw [by_contra fun h0 => ha ((hA a b h0).trans hb), zero_mul]
    · rw [mul_zero]

/-- Let `A` keep `f`, let `U` raise it, and let the lattice of `A U` contain the components of its
members.  Then `U` and its inverse have no poles. -/
theorem IsRaising.mem_degreeGE (hA : ∀ a b, A a b ≠ 0 → f a = f b) (hA' : A' * A = 1)
    (hU : U.IsRaising f) (hU' : U'.IsRaising f) (h : U' * U = 1)
    (hgr : ∀ v, (U' * A') *ᵥ v ∈ bound 0 → ∀ c,
      (U' * A') *ᵥ {a | f a = c}.indicator v ∈ bound 0)
    (a b : Fin n) : U a b ∈ degreeGE 0 ∧ U' a b ∈ degreeGE 0 := by
  have key (c : ℤ) : U' *ᵥ {a | f a = c}.indicator (U *ᵥ Pi.single b 1) ∈ bound 0 := by
    have h1 := hgr (A *ᵥ U *ᵥ Pi.single b 1) (by
      rw [← mulVec_mulVec, mulVec_mulVec _ A' A, hA', one_mulVec, mulVec_mulVec, h, one_mulVec]
      intro a m hm
      rcases eq_or_ne a b with rfl | hab
      · rw [Pi.single_eq_same, HahnSeries.coeff_one, if_neg hm.ne]
      · rw [Pi.single_eq_of_ne hab, HahnSeries.coeff_zero]) c
    rwa [indicator_mulVec hA, ← mulVec_mulVec, mulVec_mulVec _ A' A, hA', one_mulVec] at h1
  have hcol (x : Fin n) : (U *ᵥ Pi.single b 1) x = U x b := by
    rw [mulVec_single_one]
    rfl
  constructor
  · have h1 := key (f a) a
    rwa [mulVec, dotProduct, Finset.sum_eq_single a (fun x _ hx => ?_) (by simp),
      Set.indicator_of_mem (by rfl), hU' a a le_rfl, one_apply_eq, one_mul, hcol] at h1
    by_cases hxa : f x = f a
    · rw [hU' a x hxa.ge, one_apply_ne hx.symm, zero_mul]
    · rw [Set.indicator_of_notMem (s := {y | f y = f a}) hxa, mul_zero]
  · have h1 := key (f b) a
    rwa [show {x | f x = f b}.indicator (U *ᵥ Pi.single b 1) = Pi.single b 1 from
      funext fun x => ?_, mulVec_single_one] at h1
    by_cases hxb : f x = f b
    · rw [Set.indicator_of_mem (s := {y | f y = f b}) hxb, hcol, hU x b hxb.le, one_apply,
        Pi.single_apply]
    · rw [Set.indicator_of_notMem (s := {y | f y = f b}) hxb,
        Pi.single_eq_of_ne fun e => hxb (congrArg f e)]

end Matrix

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {ρ : MatrixRealisation k H} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ}
  {l : X →+ ℤ} {g : LoopGroup k H k}

/-- A lattice contains the components of its members if its window does. -/
theorem pointMatrix_mulVec_indicator_mem (hg : ρ.IsBounded N g) {j : Fin ρ.count}
    {f : Fin (ρ.size j) → ℤ} (h : ∀ w ∈ frameWindow F N g j, ∀ c,
      {p : ρ.Slots j N | f p.down.1 = c}.indicator w ∈ frameWindow F N g j)
    {v : Fin (ρ.size j) → LaurentSeries k} (hv : ((F j).pointMatrix g⁻¹).mulVec v ∈ bound 0)
    (c : ℤ) : ((F j).pointMatrix g⁻¹).mulVec ({a | f a = c}.indicator v) ∈ bound 0 := by
  have hA := pointMatrix_mem_degreeGE F hg j
  have hband : InBand N ((bound 0 : Submodule k (Fin (ρ.size j) → LaurentSeries k)).comap
      (mulVecLinear ((F j).pointMatrix g⁻¹))) := by
    refine ⟨fun v hv => LaurentSeries.mulVec_mem_bound (fun a b => (hA a b).2) (by omega) hv,
      fun v hv => ?_⟩
    have h1 := LaurentSeries.mulVec_mem_bound (fun a b => (hA a b).1) (q := (-N : ℤ)) (by omega)
      (Submodule.mem_comap.1 hv)
    rwa [LaurentSeries.mulVecLinear_apply, Matrix.mulVec_mulVec,
      (F j).pointMatrix_mul_inv (ρ.isComatrix j), Matrix.one_mulVec] at h1
  obtain ⟨h1, h2⟩ := hband.mem_iff.1 hv
  refine hband.mem_iff.2 ⟨fun a => ?_, ?_⟩
  · rw [Set.indicator_apply]
    split_ifs
    exacts [h1 a, zero_mem _]
  · have h3 := h (fun p => truncate N v p.down) ((mem_frameWindow_iff F hg j _).2 h2) c
    rw [mem_frameWindow_iff F hg] at h3
    have e : truncate N ({a | f a = c}.indicator v) = fun p =>
        {p : ρ.Slots j N | f p.down.1 = c}.indicator (fun p => truncate N v p.down) ⟨p⟩ := by
      funext p
      change ({a | f a = c}.indicator v p.1).coeff _ = _
      by_cases hp : f p.1 = c
      · rw [Set.indicator_of_mem (s := {a | f a = c}) hp,
          Set.indicator_of_mem (s := {p : ρ.Slots j N | f p.down.1 = c}) hp]
        rfl
      · rw [Set.indicator_of_notMem (s := {a | f a = c}) hp,
          Set.indicator_of_notMem (s := {p : ρ.Slots j N | f p.down.1 = c}) hp,
          HahnSeries.coeff_zero]
    rw [e]
    exact h3

/-- Matrices without large poles in weight bases bound a loop. -/
theorem isBounded_of_pointMatrix (h : ∀ j a b, (F j).pointMatrix g a b ∈ degreeGE (-N : ℤ) ∧
    (F j).pointMatrix g⁻¹ a b ∈ degreeGE (-N : ℤ)) : ρ.IsBounded N g := by
  have key (y : LoopGroup k H k) (j : Fin ρ.count)
      (hy : ∀ a b, (F j).pointMatrix y a b ∈ degreeGE (-N : ℤ)) : ρ.HasNoPolesBelow N j y := by
    intro a b m hm
    have e : ρ.matrix y j = (F j).basis.map (algebraMap k (LaurentSeries k)) *
        (F j).pointMatrix y * (F j).inv.map (algebraMap k (LaurentSeries k)) := by
      simp only [FDComod.WeightFrame.pointMatrix, ← Matrix.mul_assoc,
        FDComod.WeightFrame.mul_inv_map, Matrix.one_mul]
      rw [Matrix.mul_assoc, FDComod.WeightFrame.mul_inv_map, Matrix.mul_one]
      rfl
    simp only [e, Matrix.mul_apply, Matrix.map_apply, LaurentSeries.algebraMap_apply,
      HahnSeries.coeff_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
    rw [mul_comm _ (HahnSeries.C _), HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_smul, HahnSeries.coeff_smul, hy p q m hm, smul_zero, smul_zero]
  exact (ρ.isBounded_iff N).2 fun j => ⟨key g j fun a b => (h j a b).1,
    key g⁻¹ j fun a b => (h j a b).2⟩

/-- The windows of loops of the centraliser contain the components of their members. -/
theorem indicator_mem_frameWindow (hg : ρ.IsBounded N g)
    (hl : ∀ a ∈ fixedIdeal (innerAction P.torus) l, pointHom g a = 0) {j : Fin ρ.count}
    {w : ρ.Slots j N → k} (hw : w ∈ frameWindow F N g j) (c : ℤ) :
    {p : ρ.Slots j N | l ((F j).weight p.down.1) = c}.indicator w ∈ frameWindow F N g j := by
  have hl' : ∀ a ∈ fixedIdeal (innerAction P.torus) l, pointHom g⁻¹ a = 0 := by
    obtain ⟨g, rfl⟩ := exists_subgroupPoints_eq _ hl
    rw [← map_inv]
    exact fun a ha => subgroupPoints_vanish _ _ ha
  rw [mem_frameWindow_iff F hg] at hw ⊢
  have e : LaurentSeries.windowVec N (fun p =>
      {p : ρ.Slots j N | l ((F j).weight p.down.1) = c}.indicator w ⟨p⟩) =
        {a | l ((F j).weight a) = c}.indicator (LaurentSeries.windowVec N fun p => w ⟨p⟩) := by
    funext a
    change ∑ i : Fin (2 * N), HahnSeries.single ((i : ℤ) - N) _ = _
    by_cases ha : l ((F j).weight a) = c
    · rw [Set.indicator_of_mem (s := {a | l ((F j).weight a) = c}) ha]
      refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
      exact Set.indicator_of_mem (s := {p : ρ.Slots j N | l ((F j).weight p.down.1) = c}) ha w
    · rw [Set.indicator_of_notMem (s := {a | l ((F j).weight a) = c}) ha]
      refine Finset.sum_eq_zero fun i _ => ?_
      exact (congrArg _ (Set.indicator_of_notMem (a := (⟨(a, i)⟩ : ρ.Slots j N))
        (s := {p : ρ.Slots j N | l ((F j).weight p.down.1) = c}) ha w)).trans (map_zero _)
  rw [e, ← Matrix.indicator_mulVec (f := fun a => l ((F j).weight a)) fun a b h0 =>
    by_contra fun hab => h0 ((F j).pointMatrix_of_fixed (ρ.isComatrix j) hl' hab)]
  intro a
  rw [Set.indicator_apply]
  split_ifs
  exacts [hw a, zero_mem _]

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Lattices fixed by a one-parameter group** are the lattices of loops of its centraliser. -/
theorem exists_fixed_class_eq (hH : IsReductive k H) (hl : P.IsDominant l) (hg : ρ.IsBounded N g)
    (h : ∀ j, ∀ w ∈ frameWindow F N g j, ∀ c,
      {p : ρ.Slots j N | l ((F j).weight p.down.1) = c}.indicator w ∈ frameWindow F N g j) :
    ∃ m : LoopGroup k H k, (∀ a ∈ fixedIdeal (innerAction P.torus) l, pointHom m a = 0) ∧
      loopQuotientPoint k H (CommAlgCat.of k k) m =
        loopQuotientPoint k H (CommAlgCat.of k k) g := by
  obtain ⟨ν, u, hu, hgu⟩ :=
    P.exists_mem_semiInfiniteOrbit hH (loopQuotientPoint k H (CommAlgCat.of k k) g)
  set p := u * P.loopPoint ν with hp
  have hpatt : ∀ a ∈ attractorIdeal (innerAction P.torus) l, pointHom p a = 0 := by
    obtain ⟨u', hu'⟩ := exists_subgroupPoints_eq (attractorIdeal (innerAction P.torus) l) (g := u)
      fun a ha => hu a (P.isUnipotentRadical.1.1 ((attractorIdeal_le_borel_iff hH P l).2 hl ha))
    obtain ⟨t, ht⟩ := exists_subgroupPoints_eq (attractorIdeal (innerAction P.torus) l)
      (g := P.loopPoint ν) fun a ha => by
        refine (P.loopPoint_apply ν a).trans ?_
        rw [show P.cocharacterHom ν a = AddMonoidAlgebra.mapDomainBialgHom k ν (P.torus a) from rfl,
          apply_eq_zero_of_mem_fixedIdeal P.torus l (attractorIdeal_le_fixedIdeal _ _ ha), map_zero,
          map_zero]
    rw [hp, ← hu', ← ht, ← map_mul]
    exact fun a ha => subgroupPoints_vanish _ _ ha
  obtain ⟨m, v, hm, hv, hmv⟩ := exists_levi_mul_unipotent (innerAction P.torus) l hpatt
  have hv' : ∀ a ∈ unipotentIdeal (innerAction P.torus) l, pointHom v⁻¹ a = 0 := by
    obtain ⟨w, rfl⟩ := exists_subgroupPoints_eq _ hv
    rw [← map_inv]
    exact fun a ha => subgroupPoints_vanish _ _ ha
  have hpb : ρ.IsBounded N p := ρ.isBounded_of_class_eq hH P hgu.symm hg
  have hwin (j) : frameWindow F N p j = frameWindow F N g j :=
    congrArg (Submodule.map _) (ρ.loopClosedPoint_eq_iff_window_eq.1
      ((ρ.loopClosedPoint_eq_iff_class hH P hpb hg).2 hgu) j)
  have hint (j a b) : (F j).pointMatrix v a b ∈ degreeGE 0 ∧
      (F j).pointMatrix v⁻¹ a b ∈ degreeGE 0 := by
    have hc := ρ.isComatrix j
    refine Matrix.IsRaising.mem_degreeGE (f := fun a => l ((F j).weight a))
      (A := (F j).pointMatrix m) (A' := (F j).pointMatrix m⁻¹)
      (fun a b h0 => by_contra fun hab => h0 ((F j).pointMatrix_of_fixed hc hm hab))
      ((F j).pointMatrix_inv_mul hc m) ((F j).isRaising_of_unipotent hc hv)
      ((F j).isRaising_of_unipotent hc hv') ((F j).pointMatrix_inv_mul hc v) (fun w hw c => ?_) a b
    rw [← (F j).pointMatrix_mul hc, ← _root_.mul_inv_rev, hmv] at hw ⊢
    exact pointMatrix_mulVec_indicator_mem F hpb (f := fun a => l ((F j).weight a))
      (by rw [hwin]; exact h j) hw c
  refine ⟨m, hm, Eq.trans ?_ hgu⟩
  refine loopQuotientPoint_ground_eq_iff.2 ?_
  change m⁻¹ * p ∈ _
  rw [← hmv, inv_mul_cancel_left]
  exact ρ.mem_range_of_isBounded_zero (isBounded_of_pointMatrix F fun j a b => by
    simpa using hint j a b)

end MainEquivalence
