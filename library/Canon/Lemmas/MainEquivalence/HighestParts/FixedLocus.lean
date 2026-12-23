import Canon.Lemmas.LanglandsStatement.Satake.CellDimension
import Canon.Lemmas.MainEquivalence.DeepBundles.TwistedPoints
import Canon.Lemmas.MainEquivalence.HighestParts.FixedLattices
import Canon.Lemmas.MainEquivalence.HighestParts.WeightForm
import Canon.MainEquivalence.RestrictedRealisation

/-!
# Fixed points of a one-parameter group in a Schubert variety

Let `M` be the centraliser of a dominant cocharacter `l` of a reductive group `G`, let `μ` be
dominant and let `t^ν` lie in the Schubert variety of `μ` for `M`. In the chart of `t^ν` the points
of the Schubert variety of `μ` for `G` whose coordinates of non-zero weight for `l` vanish are those
of the Schubert variety for `M`.

## Main definition

* `MainEquivalence.restrictFrame`: weight bases for a subgroup.

## Main results

* `MainEquivalence.sum_eq_sum`: the degrees of the columns of a graded subspace.
* `MainEquivalence.schubertVariety_restrict_subset`: Schubert varieties of subgroups.
* `MainEquivalence.mem_closure_arcOrbit_of_eq_chart`: positions for `M` from those for `G`.
* `MainEquivalence.frameZeroLocus_inter_schubertVariety`: the fixed points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement PositiveGradedBialgebra
  SatakeTheory.Parabolic Topology
open LanglandsStatement.MatrixRealisation
open Grassmannian (ProductVariables variableWeight)

namespace MainEquivalence

section Rows

variable {k σ : Type*} [Field k] {f : σ → ℤ} {m m' : Type*} [Fintype m] {e : m → σ}
  {M : m → σ → k}

/-- The span of homogeneous rows contains the components of its members. -/
theorem indicator_mem_span {g : m → ℤ} (hM : ∀ p q, M p q ≠ 0 → f q = g p) {w : σ → k}
    (hw : w ∈ Submodule.span k (Set.range M)) (c : ℤ) :
    {q | f q = c}.indicator w ∈ Submodule.span k (Set.range M) := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hw
  have h : {q | f q = c}.indicator (∑ p, a p • M p) = ∑ p, (if g p = c then a p else 0) • M p := by
    funext q
    rw [Set.indicator_apply, Finset.sum_apply, Finset.sum_apply]
    split_ifs with hq
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h0 : M p q = 0
      · simp [h0]
      · simp [(hM p q h0).symm.trans hq]
    · refine (Finset.sum_eq_zero fun p _ => ?_).symm
      by_cases h0 : M p q = 0
      · simp [h0]
      · rw [if_neg fun hp => hq ((hM p q h0).trans hp), zero_smul, Pi.zero_apply]
  exact h ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

variable [DecidableEq m] (hM : ∀ p q, M p (e q) = if p = q then 1 else 0)

include hM

/-- Rows with the identity in some columns: coordinates of the vectors in their span. -/
theorem eq_sum_of_mem_span {w : σ → k} (hw : w ∈ Submodule.span k (Set.range M)) :
    w = ∑ p, w (e p) • M p := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hw
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Finset.sum_apply, hM]

variable (hgr : ∀ w ∈ Submodule.span k (Set.range M), ∀ c,
  {q | f q = c}.indicator w ∈ Submodule.span k (Set.range M))

include hgr

/-- Rows with the identity in some columns are homogeneous if their span contains the components of
its members. -/
theorem eq_of_apply_ne_zero {p : m} {q : σ} (h : M p q ≠ 0) : f q = f (e p) := by
  by_contra hq
  have hp : M p ∈ Submodule.span k (Set.range M) := Submodule.subset_span ⟨p, rfl⟩
  have h1 := eq_sum_of_mem_span hM (hgr _ hp (f (e p)))
  rw [Finset.sum_eq_single p (fun p' _ hp' => by
      rw [Set.indicator_apply, hM, if_neg hp'.symm, ite_self, zero_smul]) (by simp),
    Set.indicator_of_mem (by rfl), hM, if_pos rfl, one_smul] at h1
  exact h ((congrFun h1 q).symm.trans (Set.indicator_of_notMem (s := {q | f q = f (e p)}) hq _))

/-- **The degrees of the columns** depend on the span alone. -/
theorem sum_eq_sum [CharZero k] [Fintype m'] [DecidableEq m'] {e' : m' → σ} {M' : m' → σ → k}
    (hM' : ∀ p q, M' p (e' q) = if p = q then 1 else 0)
    (h : Submodule.span k (Set.range M') = Submodule.span k (Set.range M)) :
    ∑ p, f (e p) = ∑ q, f (e' q) := by
  have hp (p : m) : ∑ q, M p (e' q) * M' q (e p) = 1 := by
    have h1 := congrFun (eq_sum_of_mem_span hM' (h ▸ Submodule.subset_span ⟨p, rfl⟩ :
      M p ∈ Submodule.span k (Set.range M'))) (e p)
    rw [hM, if_pos rfl, Finset.sum_apply] at h1
    exact h1.symm
  have hq (q : m') : ∑ p, M' q (e p) * M p (e' q) = 1 := by
    have h1 := congrFun (eq_sum_of_mem_span hM (h ▸ Submodule.subset_span ⟨q, rfl⟩ :
      M' q ∈ Submodule.span k (Set.range M))) (e' q)
    rw [hM', if_pos rfl, Finset.sum_apply] at h1
    exact h1.symm
  have key : ∑ p, (f (e p) : k) = ∑ q, (f (e' q) : k) := by
    calc ∑ p, (f (e p) : k) = ∑ p, ∑ q, (f (e p) : k) * (M p (e' q) * M' q (e p)) :=
          Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, hp, mul_one]
      _ = ∑ q, ∑ p, (f (e' q) : k) * (M' q (e p) * M p (e' q)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
          by_cases h0 : M p (e' q) = 0
          · rw [h0, zero_mul, mul_zero, mul_zero, mul_zero]
          · rw [eq_of_apply_ne_zero hM hgr h0, mul_comm (M p _)]
      _ = ∑ q, (f (e' q) : k) :=
          Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum, hq, mul_one]
  exact_mod_cast key

end Rows

section Slots

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {ρ : MatrixRealisation k H} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ}

/-- A sum over the slots of the lattice of a translation. -/
theorem sum_latticeSlots {κ : X →+ ℤ} (hκ : ρ.IsBounded N (P.loopPoint κ)) {j : Fin ρ.count}
    {m : Type*} [Fintype m] {e : m → ρ.Slots j N} (he : Function.Injective e)
    (heκ : ∀ p, p ∈ Set.range e ↔ InLatticeSlot κ (F j).weight N p) (f : Fin (ρ.size j) → ℤ) :
    ∑ p, f (e p).down.1 = ∑ a, (N - κ ((F j).weight a)) * f a := by
  classical
  have hle (a : Fin (ρ.size j)) : -(N : ℤ) ≤ κ ((F j).weight a) ∧ κ ((F j).weight a) ≤ N := by
    have h := pointMatrix_mem_degreeGE F hκ j a a
    rw [← P.loopPoint_neg, (F j).pointMatrix_loopPoint, (F j).pointMatrix_loopPoint,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
    refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
    · exact one_ne_zero ((HahnSeries.coeff_single_same _ _).symm.trans (h.1 _ hlt))
    · exact one_ne_zero ((HahnSeries.coeff_single_same _ _).symm.trans (h.2 _ (by
        rw [AddMonoidHom.neg_apply]; omega)))
  have h1 : ∑ p, f (e p).down.1 = ∑ p : ρ.Slots j N,
      if κ ((F j).weight p.down.1) + N ≤ (p.down.2 : ℕ) then f p.down.1 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij e (fun a _ => ?_) he.injOn (fun p hp => ?_) fun _ _ => rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (heκ _).1 ⟨a, rfl⟩⟩
    · obtain ⟨a, rfl⟩ := (heκ p).2 (Finset.mem_filter.1 hp).2
      exact ⟨a, Finset.mem_coe.2 (Finset.mem_univ a), rfl⟩
  rw [h1, ← Equiv.ulift.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ κ ((F j).weight a) + N by
    have := hle a; omega)
  have h2 : ∑ i : Fin (2 * N), (if c ≤ (i : ℕ) then f a else 0) =
      (N - κ ((F j).weight a)) * f a := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if c ≤ i then f a else 0), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [show (Finset.range (2 * N)).filter (c ≤ ·) = Finset.Ico c (2 * N) from by
      ext i; simp [and_comm], Nat.card_Ico]
    have := hle a
    omega
  refine Eq.trans (Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl) h2
  change κ ((F j).weight a) + N ≤ ((i : ℕ) : ℤ) ↔ _
  rw [hc]
  exact Int.ofNat_le

end Slots

section Restriction

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {L : Type u} [CommRing L] [HopfAlgebra k L] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {P' : BorelTorus k L X} {φ : H →ₐc[k] L}
  {σ : MatrixRealisation k H} (hφ : Function.Surjective φ) {N : ℕ} {m : LoopGroup k L k}

include hφ in
omit [IsAlgClosed k] in
/-- Points on which the functions that vanish on a closed subgroup vanish are points of it. -/
theorem exists_comap_eq {R : Type*} [CommRing R] [Algebra k R] {g : Points k H R}
    (h : ∀ a, φ a = 0 → pointHom g a = 0) : ∃ m : Points k L R, Points.comap φ m = g :=
  ⟨Points.ofAlgHom k L (AlgHom.liftOfSurjective (φ : H →ₐ[k] L) hφ (pointHom g) h),
    Points.toAlgHom_injective (AlgHom.liftOfSurjective_comp (φ : H →ₐ[k] L) hφ (pointHom g) h)⟩

omit [IsAlgClosed k] in
/-- The point of a loop of a subgroup. -/
theorem loopClosedPoint_restrict : (σ.restrict hφ).loopClosedPoint N m =
    σ.loopClosedPoint N (Points.comap φ m) :=
  rfl

omit [IsAlgClosed k] in
/-- The level of a loop of a subgroup. -/
theorem isBounded_restrict_iff :
    (σ.restrict hφ).IsBounded N m ↔ σ.IsBounded N (Points.comap φ m) := by
  rw [isBounded_iff, isBounded_iff, ← map_inv]
  rfl

/-- A weight frame for a subgroup with the same torus. -/
def restrictFrame (hP : P'.torus.comp φ = P.torus) {j : Fin σ.count}
    (F : FDComod.WeightFrame P.torus (σ.coeff j)) :
    FDComod.WeightFrame P'.torus ((σ.restrict hφ).coeff j) where
  basis := F.basis
  inv := F.inv
  weight := F.weight
  inv_mul := F.inv_mul
  mul_inv := F.mul_inv
  torus_apply a b := by
    refine (?_ : _ = _).trans ((DFunLike.congr_fun hP _).trans (F.torus_apply a b))
    change P'.torus _ = P'.torus (φ (∑ p, ∑ q, (F.inv a p * F.basis q b) • σ.coeff j p q))
    simp only [map_sum, map_smul]
    rfl

/-- Translations by cocharacters of a common torus. -/
theorem comap_loopPoint (hP : P'.torus.comp φ = P.torus) (κ : X →+ ℤ) :
    Points.comap φ (P'.loopPoint κ) = P.loopPoint κ := by
  refine Points.toAlgHom_injective (AlgHom.ext fun a => ?_)
  exact (P'.loopPoint_apply κ (φ a)).trans ((congrArg (fun x =>
    LaurentPolynomial.toLaurentSeriesAlgHom k (AddMonoidAlgebra.mapDomainBialgHom k κ x))
      (DFunLike.congr_fun hP a)).trans (P.loopPoint_apply κ a).symm)

end Restriction

section Charts

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  (hφ : Function.Surjective φ) (hker : RingHom.ker φ = fixedIdeal (innerAction T.torus) l)
  {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (σ : MatrixRealisation k H) {N : ℕ}
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ) (hN : σ.IsBounded N (T.loopPoint μ)) {ν : Λ →+ ℤ}
  (hν : T'.IsDominant ν) (hνμ : T'.DominanceLE ν μ)
  (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j)) {d : σ.AmbientDim N}
  {J : ∀ j, Fin (d j) → σ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (hJν : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot ν (F j).weight N p)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [ConnectedSpace (PrimeSpectrum L)] in
include hT in
/-- The Schubert varieties of a subgroup with the same torus lie in those of the group. -/
theorem schubertVariety_restrict_subset :
    (σ.restrict hφ).schubertVariety T' N μ ⊆ σ.schubertVariety T N μ := by
  refine closure_mono ?_
  rintro _ ⟨m, ⟨hm, b, hb⟩, rfl⟩
  refine ⟨Points.comap φ m, ⟨(isBounded_restrict_iff hφ).1 hm, Points.comap φ b, ?_⟩, rfl⟩
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hb
  refine loopQuotientPoint_ground_eq_iff.2 ⟨Points.comap φ c, ?_⟩
  have := congrArg (Points.comap φ) hc
  rw [map_mul, map_inv, map_mul, comap_loopPoint hT] at this
  exact this

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The windows of a point of a chart. -/
theorem frameWindow_eq_span {g : LoopGroup k H k} {y : ProductVariables J → k}
    (hy : σ.loopClosedPoint N g =
      σ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y)) (j : Fin σ.count) :
    frameWindow F N g j = Submodule.span k (Set.range fun a => σ.pointMatrix J y j a) :=
  (window_eq_span_iff F fun a => σ.pointMatrix J y j a).1
    ((σ.loopClosedPoint_eq_frameChart_iff hJ _ _ y).1 hy j)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hJ in
/-- The rows of a point of a chart are the identity in its columns. -/
theorem pointMatrix_apply_column (y : ProductVariables J → k) (j : Fin σ.count) (a b) :
    σ.pointMatrix J y j a (J j b) = if a = b then 1 else 0 :=
  (congrFun (congrFun (σ.pointMatrix_submatrix hJ y j) a) b).trans (Matrix.one_apply ..)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
include hJ in
/-- The coordinates of non-zero weight vanish exactly when the rows are homogeneous. -/
theorem forall_variableWeight_iff (f : ∀ j, σ.Slots j N → ℤ) (y : ProductVariables J → k) :
    (∀ i ∈ {i | variableWeight J f i ≠ 0}, y i = 0) ↔
      ∀ j a q, σ.pointMatrix J y j a q ≠ 0 → f j q = f j (J j a) := by
  have e (j a) {q} (hq : q ∉ Set.range (J j)) :
      σ.pointMatrix J y j a q = y ⟨j, (a, ⟨q, hq⟩)⟩ := by
    rw [MatrixRealisation.pointMatrix, Matrix.map_apply,
      Grassmannian.productNormal_apply J j _ hq, MvPolynomial.eval_X]
  refine ⟨fun h j a q hne => ?_, fun h => ?_⟩
  · by_cases hq : q ∈ Set.range (J j)
    · obtain ⟨b, rfl⟩ := hq
      rw [pointMatrix_apply_column σ hJ] at hne
      rw [of_not_not fun hab => hne (if_neg hab)]
    · rw [e j a hq] at hne
      exact sub_eq_zero.1 (of_not_not fun h0 => hne (h _ h0))
  · rintro ⟨j, a, q, hq⟩ hw
    by_contra hne
    exact hw (sub_eq_zero.2 (h j a q (by rwa [e j a hq])))

omit [Algebra.FiniteType k H] in
include hH hl hM hT hpos hμ hN hν hνμ hJν in
/-- A loop of the centraliser in the chart of an extremal translation, with a position for the group
that is at most `μ`, has a position for the centraliser that is at most `μ`. -/
theorem mem_closure_arcOrbit_of_eq_chart {m : LoopGroup k L k}
    (hm : (σ.restrict hφ).IsBounded N m) {y : ProductVariables J → k}
    (hy : σ.loopClosedPoint N (Points.comap φ m) =
      σ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y))
    (hgr : ∀ j, ∀ w ∈ frameWindow F N (Points.comap φ m) j, ∀ c,
      {p : σ.Slots j N | l ((F j).weight p.down.1) = c}.indicator w ∈
        frameWindow F N (Points.comap φ m) j)
    (h : loopQuotientPoint k H (CommAlgCat.of k k) (Points.comap φ m) ∈ closure (T.arcOrbit μ)) :
    loopQuotientPoint k L (CommAlgCat.of k k) m ∈ closure (T'.arcOrbit μ) := by
  have hμ' : T'.IsDominant μ := fun α hα => hμ α (hpos.subset hα).1
  have hbμ : (σ.restrict hφ).IsBounded N (T'.loopPoint μ) :=
    (isBounded_restrict_iff hφ).2 ((comap_loopPoint hT μ).symm ▸ hN)
  have hne' : ((σ.restrict hφ).schubertPoints T' N μ).Nonempty := ⟨_, _, ⟨hbμ, 1, by simp⟩, rfl⟩
  have hl' : ∀ α ∈ T'.positiveRoots, l α = 0 := fun α hα => (hpos.subset hα).2
  let F' : ∀ j : Fin (σ.restrict hφ).count,
      FDComod.WeightFrame T'.torus ((σ.restrict hφ).coeff j) := fun j => restrictFrame hφ hT (F j)
  obtain ⟨κ, ⟨hκ, hmκ⟩, -⟩ :=
    T'.existsUnique_mem_arcOrbit hM (loopQuotientPoint k L (CommAlgCat.of k k) m)
  obtain ⟨κ', u, hu, hmu⟩ :=
    T'.exists_mem_semiInfiniteOrbit hM (loopQuotientPoint k L (CommAlgCat.of k k) m)
  have hνb : (σ.restrict hφ).IsBounded N (T'.loopPoint ν) := by
    obtain ⟨g, hg, hgν⟩ := (σ.restrict hφ).exists_isBounded_of_mem_closure hM T' hne'
      (y := T'.grassmannianPoint ν) (by
        rw [T'.closure_arcOrbit_eq hM hμ']
        exact Set.mem_biUnion (s := {l | T'.IsDominant l ∧ T'.DominanceLE l μ}) ⟨hν, hνμ⟩
          ⟨1, by simp [BorelTorus.grassmannianPoint]⟩)
    exact (σ.restrict hφ).isBounded_of_class_eq hM T' hgν hg
  have hb : (σ.restrict hφ).IsBounded N (u * T'.loopPoint κ') :=
    (σ.restrict hφ).isBounded_of_class_eq hM T' hmu.symm hm
  obtain ⟨γ, -, hγ, -⟩ := LanglandsSatake.exists_regular_weightForm hM F'
  have hraise := fun j => (F' j).isRaising_pointMatrix hM ((σ.restrict hφ).isComatrix j) hγ hu
  have hκ'b := isBounded_loopPoint_of_isRaising F' hraise hb
  have hκ'κ : T'.DominanceLE κ' κ := T'.dominanceLE_of_grassmannianPoint_mem hM hκ
    ((T'.semiInfiniteOrbit_inter_closure_arcOrbit hM κ' hκ).1.1
      ⟨_, ⟨u, hu, hmu⟩, subset_closure hmκ⟩)
  have hslots (j) : ∑ a, l ((F j).weight a) * ν ((F j).weight a) =
      ∑ a, l ((F j).weight a) * κ' ((F j).weight a) := by
    classical
    have hwin : frameWindow F' N (u * T'.loopPoint κ') j = frameWindow F N (Points.comap φ m) j :=
      congrArg (Submodule.map _) (((σ.restrict hφ).loopClosedPoint_eq_iff_window_eq).1
        (((σ.restrict hφ).loopClosedPoint_eq_iff_class hM T' hb hm).2 hmu) j)
    obtain ⟨B, h1, h0, hspan⟩ : ∃ B : {p : σ.Slots j N // InLatticeSlot κ' (F j).weight N p} →
        σ.Slots j N → k, (∀ p, B p p.1 = 1) ∧ (∀ p q, p ≠ q → B p q.1 = 0) ∧
          frameWindow F N (Points.comap φ m) j = Submodule.span k (Set.range B) := by
      obtain ⟨B, h1, h0, -, hspan⟩ := exists_cellMatrix F' hraise hb j
      exact ⟨B, h1, h0, hwin.symm.trans hspan⟩
    have hrow := frameWindow_eq_span σ F hJ hy j
    have h2 := sum_eq_sum (f := fun p : σ.Slots j N => l ((F j).weight p.down.1))
      (pointMatrix_apply_column σ hJ y j) (by rw [← hrow]; exact hgr j) (M' := B)
      (e' := Subtype.val) (fun p q => by
        split_ifs with hpq
        · rw [← hpq]
          exact h1 p
        · exact h0 p q hpq) (by rw [← hspan, hrow])
    have h3 := sum_latticeSlots F' hνb (hJ j) (hJν j) fun a => l ((F j).weight a)
    have h4 := sum_latticeSlots F' hκ'b (j := j) (e := Subtype.val) Subtype.val_injective
      (fun p => by simp; rfl) fun a => l ((F j).weight a)
    have h5 := h3.symm.trans (h2.trans h4)
    simp only [sub_mul, Finset.sum_sub_distrib] at h5
    simp only [mul_comm (l _)]
    exact sub_right_injective h5
  rw [T'.closure_arcOrbit_eq hM hμ', Set.mem_iUnion₂]
  refine ⟨κ, ⟨hκ, dominanceLE_of_sum_mul_le hT hH hM hl hpos F ?_ fun j => le_of_eq ?_⟩, hmκ⟩
  · refine T.dominanceLE_of_grassmannianPoint_mem hH hμ ?_
    rw [T.closure_arcOrbit_eq hH hμ, Set.mem_iUnion₂] at h ⊢
    obtain ⟨ν', hν', b, hb⟩ := h
    obtain ⟨b', hb'⟩ := hmκ
    obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hb
    obtain ⟨c', hc'⟩ := loopQuotientPoint_ground_eq_iff.1 hb'
    refine ⟨ν', hν', (Points.comap φ b')⁻¹ * b, loopQuotientPoint_ground_eq_iff.2
      ⟨c * (Points.comap φ c')⁻¹, ?_⟩⟩
    have h1 := congrArg (Points.comap φ) hc'
    rw [map_mul, map_inv, map_mul, comap_loopPoint hT] at h1
    have h2 : ArcGroup.toLoopGroup k H k (Points.comap φ c') =
      (ArcGroup.toLoopGroup k H k (Points.comap φ b') * T.loopPoint κ)⁻¹ * Points.comap φ m := h1
    rw [map_mul, map_inv, hc, h2, map_mul, map_inv]
    group
  · exact (sum_mul_eq_of_dominanceLE hM ((σ.restrict hφ).isComatrix j) (F' j) hl' hνμ).symm.trans
      ((hslots j).trans
        (sum_mul_eq_of_dominanceLE hM ((σ.restrict hφ).isComatrix j) (F' j) hl' hκ'κ))

include hH hl hM hφ hker hT hpos hμ hN hν hνμ hJν in
/-- **Fixed points in the chart of an extremal translation** are the Schubert variety of the
centraliser. -/
theorem frameZeroLocus_inter_schubertVariety :
    σ.frameZeroLocus N hJ (weightSlotFrame F N)
        {i | variableWeight J (fun j p => l ((F j).weight p.down.1)) i ≠ 0} ∩
        σ.schubertVariety T N μ =
      ((σ.frameChart N k hJ (weightSlotFrame F N)).opensRange : Set (σ.latticeAmbient N k).left) ∩
        (σ.restrict hφ).schubertVariety T' N μ := by
  have := jacobsonSpace_latticeAmbient σ (N := N)
  have hbμ : (σ.restrict hφ).IsBounded N (T'.loopPoint μ) :=
    (isBounded_restrict_iff hφ).2 ((comap_loopPoint hT μ).symm ▸ hN)
  have hne : (σ.schubertPoints T N μ).Nonempty := ⟨_, _, ⟨hN, 1, by simp⟩, rfl⟩
  have hne' : ((σ.restrict hφ).schubertPoints T' N μ).Nonempty := ⟨_, _, ⟨hbμ, 1, by simp⟩, rfl⟩
  have hZ := (σ.isLocallyClosed_frameZeroLocus N hJ (weightSlotFrame F N)
    {i | variableWeight J (fun j p => l ((F j).weight p.down.1)) i ≠ 0}).inter
      (isClosed_closure (s := σ.schubertPoints T N μ)).isLocallyClosed
  have hZ' := (σ.frameChart N k hJ (weightSlotFrame F N)).opensRange.2.isLocallyClosed.inter
    (isClosed_closure (s := (σ.restrict hφ).schubertPoints T' N μ)).isLocallyClosed
  refine subset_antisymm (hZ.subset_of_closedPoints hZ' ?_) (hZ'.subset_of_closedPoints hZ ?_)
  · rintro z ⟨⟨hz, hzC⟩, hc⟩
    obtain ⟨y, hy⟩ := σ.exists_eq_frameChart_pointToPoint hJ _ hc hz.1
    obtain ⟨g, ⟨hg, hgc⟩, hgz⟩ := (σ.schubertVariety_inter_closedPoints hH T hne).subset ⟨hzC, hc⟩
    rw [hy, σ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ, forall_variableWeight_iff σ hJ]
      at hz
    have hwin := frameWindow_eq_span σ F hJ (hgz.trans hy)
    have hgr (j) : ∀ w ∈ frameWindow F N g j, ∀ c,
        {p : σ.Slots j N | l ((F j).weight p.down.1) = c}.indicator w ∈ frameWindow F N g j := by
      intro w hw c
      rw [hwin] at hw ⊢
      exact indicator_mem_span (hz j) hw c
    obtain ⟨m₀, hm₀, hmg⟩ := exists_fixed_class_eq F hH hl hg hgr
    obtain ⟨m, rfl⟩ := exists_comap_eq hφ fun a ha => hm₀ a (hker ▸ ha)
    have hb := σ.isBounded_of_class_eq hH T hmg.symm hg
    have hmb := (isBounded_restrict_iff hφ).2 hb
    have hmz := ((σ.loopClosedPoint_eq_iff_class hH T hb hg).2 hmg).trans hgz
    refine ⟨⟨_, hy.symm⟩, ?_⟩
    rw [← hmz]
    exact (((σ.restrict hφ).schubertVariety_inter_closedPoints hM T' hne').superset ⟨m, ⟨hmb,
      mem_closure_arcOrbit_of_eq_chart hH hl hM hφ hT hpos σ hμ hN hν hνμ F hJ hJν hmb
        (hmz.trans hy) (fun j w hw c => indicator_mem_frameWindow F hb hm₀ hw c)
        (hmg ▸ hgc)⟩, rfl⟩).1
  · rintro z ⟨⟨hz, hzC⟩, hc⟩
    refine ⟨?_, schubertVariety_restrict_subset hφ hT σ hzC⟩
    obtain ⟨y, hy⟩ := σ.exists_eq_frameChart_pointToPoint hJ _ hc hz
    obtain ⟨m, ⟨hm, -⟩, hmz⟩ :=
      ((σ.restrict hφ).schubertVariety_inter_closedPoints hM T' hne').subset ⟨hzC, hc⟩
    rw [hy, σ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ, forall_variableWeight_iff σ hJ]
    intro j a q hne
    have hwin := frameWindow_eq_span σ F hJ (g := Points.comap φ m)
      ((loopClosedPoint_restrict hφ).symm.trans (hmz.trans hy)) j
    refine eq_of_apply_ne_zero (f := fun p : σ.Slots j N => l ((F j).weight p.down.1))
      (pointMatrix_apply_column σ hJ y j) (fun w hw c => ?_) hne
    rw [← hwin] at hw ⊢
    exact indicator_mem_frameWindow F ((isBounded_restrict_iff hφ).1 hm) (fun a ha =>
      (congrArg (pointHom m) (show φ a = 0 from hker.ge ha)).trans (map_zero _)) hw c

end Charts

end MainEquivalence
