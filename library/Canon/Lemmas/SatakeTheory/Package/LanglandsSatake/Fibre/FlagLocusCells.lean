import Canon.Lemmas.LanglandsStatement.Satake.CellFields
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FlagDegree
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FlagLocus
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellAttractor

/-!
# Flag loci and semi-infinite closures

The union of the flag loci of `l` and of the cocharacters of larger degree holds the closure of
the semi-infinite orbit of `l` for the opposite Borel subgroup, and misses the closure of the
semi-infinite orbit of any other cocharacter of at most the same degree.

## Main definitions

* `LanglandsSatake.flagClosure`.

## Main results

* `LanglandsSatake.semiInfiniteClosure_subset_flagClosure`.
* `LanglandsSatake.disjoint_flagClosure_semiInfiniteClosure`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement
  SatakePackage.LanglandsStatement Module LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation Topology

open scoped Matrix

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ρ : MatrixRealisation k H}
  (F : ∀ i, FDComod.WeightFrame P.torus (ρ.coeff i)) {N : ℕ} (hG : IsReductive k H)

/-- The union of the flag loci of `l` and of the bounded cocharacters of larger degree. -/
def flagClosure (N : ℕ) (l : X →+ ℤ) : Set (ρ.latticeAmbient N k).left :=
  ⋃ d ∈ {d : X →+ ℤ | ρ.IsBounded N (P.loopPoint d) ∧ (d = l ∨ l P.twoRho < d P.twoRho)},
    flagLocus F N d

include hG in
/-- The union is closed. -/
theorem isClosed_flagClosure (l : X →+ ℤ) : IsClosed (flagClosure F N l) :=
  ((ρ.finite_setOf_isBounded_loopPoint hG P (N := N)).subset fun _ h => h.1).isClosed_biUnion
    fun d _ => isClosed_flagLocus F N d

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The lattice slots of `t^c` in the rows satisfying `R` are as many as the dimension. -/
theorem card_inLatticeSlot {c : X →+ ℤ} {i : Fin ρ.count}
    (hc : ∀ a, -(N : ℤ) ≤ c ((F i).weight a) ∧ c ((F i).weight a) ≤ N)
    (R : Fin (ρ.size i) → Prop) [DecidablePred R] :
    ((Finset.univ.filter fun p : {p : ρ.Slots i N // InLatticeSlot c (F i).weight N p} =>
      R p.1.down.1).card : ℤ) = flagDim F N c i R := by
  classical
  let S : Finset (Σ _ : Fin (ρ.size i), Fin (2 * N)) := (Finset.univ.filter R).sigma fun a =>
    Finset.univ.filter fun s : Fin (2 * N) => c ((F i).weight a) + N ≤ (s : ℕ)
  have hS : (Finset.univ.filter fun p : {p : ρ.Slots i N // InLatticeSlot c (F i).weight N p} =>
      R p.1.down.1).card = S.card := by
    refine Finset.card_bij (fun p _ => ⟨p.1.down.1, p.1.down.2⟩) (fun p hp => ?_)
      (fun p _ q _ h => ?_) (fun x hx => ?_)
    · simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(Finset.mem_filter.1 hp).2, p.2⟩
    · simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Subtype.ext (ULift.ext _ _ (Prod.ext h.1 h.2))
    · simp only [S, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ⟨⟨⟨(x.1, x.2)⟩, hx.2⟩, by simpa using hx.1, rfl⟩
  rw [hS, flagDim, Finset.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcard : (Finset.univ.filter fun s : Fin (2 * N) => c ((F i).weight a) + N ≤ (s : ℕ)).card =
      2 * N - (c ((F i).weight a) + N).toNat := by
    rw [← Finset.card_map Fin.valEmbedding,
      show (Finset.univ.filter fun s : Fin (2 * N) => c ((F i).weight a) + N ≤ (s : ℕ)).map
          Fin.valEmbedding = Finset.Ico (c ((F i).weight a) + N).toNat (2 * N) from ?_,
      Nat.card_Ico]
    ext s
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by omega, t.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨s, h2⟩, by simp only; omega, rfl⟩
  rw [hcard]
  have := hc a
  omega

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Pivot matrices have at most as many independent vectors in a flag as pivots in it. -/
theorem finrank_inf_supportedOn_le_flagDim {c : X →+ ℤ} {i : Fin ρ.count}
    (hc : ∀ a, -(N : ℤ) ≤ c ((F i).weight a) ∧ c ((F i).weight a) ≤ N)
    {M : {p : ρ.Slots i N // InLatticeSlot c (F i).weight N p} → ρ.Slots i N → k}
    (h1 : ∀ p, M p p.1 = 1) (h0 : ∀ p q, p ≠ q → M p q.1 = 0)
    (R : Fin (ρ.size i) → Prop) [DecidablePred R] :
    (finrank k ↥(Submodule.span k (Set.range M) ⊓
      supportedOn fun p : ρ.Slots i N => R p.down.1) : ℤ) ≤ flagDim F N c i R := by
  classical
  rw [← card_inLatticeSlot F hc R]
  refine Int.ofNat_le.2 (finrank_inf_supportedOn_le _ Subtype.val (fun v hv hv0 => ?_) _)
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hv
  refine Finset.sum_eq_zero fun q _ => ?_
  have h := hv0 q
  rw [Finset.sum_apply, Finset.sum_eq_single q (fun p _ hp => by
      rw [Pi.smul_apply, h0 p q hp, smul_zero]) (by simp), Pi.smul_apply, h1, smul_eq_mul,
    mul_one] at h
  rw [h, zero_smul]

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Pivot matrices span a space of the dimension of the lattice. -/
theorem finrank_span_eq_flagDim {c : X →+ ℤ} {i : Fin ρ.count}
    (hc : ∀ a, -(N : ℤ) ≤ c ((F i).weight a) ∧ c ((F i).weight a) ≤ N)
    {M : {p : ρ.Slots i N // InLatticeSlot c (F i).weight N p} → ρ.Slots i N → k}
    (h1 : ∀ p, M p p.1 = 1) (h0 : ∀ p q, p ≠ q → M p q.1 = 0) :
    (finrank k (Submodule.span k (Set.range M)) : ℤ) = flagDim F N c i (fun _ => True) := by
  classical
  rw [← card_inLatticeSlot F hc, finrank_span_eq_card, Finset.filter_true, Finset.card_univ]
  refine Fintype.linearIndependent_iff.2 fun a ha q => ?_
  have h := congrFun ha q.1
  rwa [Finset.sum_apply, Finset.sum_eq_single q (fun p _ hp => by
      rw [Pi.smul_apply, h0 p q hp, smul_zero]) (by simp), Pi.smul_apply, h1, smul_eq_mul,
    mul_one] at h

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The point of a loop in a flag locus, by its window in the weight basis. -/
theorem loopClosedPoint_mem_flagLocus_iff {l : X →+ ℤ} (g : LoopGroup k H k) :
    ρ.loopClosedPoint N g ∈ flagLocus F N l ↔
      ∀ i, (finrank k (frameWindow F N g i) : ℤ) = flagDim F N l i (fun _ => True) ∧
        ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ r : ℤ,
          flagDim F N l i (fun a => γ ((F i).weight a) ≤ r) ≤
            (finrank k ↥(frameWindow F N g i ⊓
              supportedOn fun p : ρ.Slots i N => γ ((F i).weight p.down.1) ≤ r) : ℤ) := by
  have hz : (ρ.loopPoint N g).left ≫ (ρ.latticeAmbient N k).hom = 𝟙 _ :=
    (Over.w (ρ.loopPoint N g)).trans (Spec.map_id _)
  have hW : ∀ i, IsPointOf ((ρ.loopPoint N g).left ≫ ρ.ambientFactor N k i)
      (Grassmannian.orth (ρ.window N g i)) := fun i => by
    rw [loopPoint_left_factor]
    exact isPointOf_subspacePoint _ _
  refine (mem_flagLocus_iff F hz hW).trans (forall_congr' fun i => ?_)
  have hmap : (ρ.window N g i).map (LanglandsStatement.slotShift N (F i).inv 0).vecMulLinear =
      frameWindow F N g i := by
    rw [window_eq_map_frameWindow F N g i, ← Submodule.map_comp]
    refine (congrArg (Submodule.map · (frameWindow F N g i)) (LinearMap.ext fun v => ?_)).trans
      (Submodule.map_id _)
    change Matrix.vecMul (Matrix.vecMul v (LanglandsStatement.slotShift N (F i).basis 0))
      (LanglandsStatement.slotShift N (F i).inv 0) = v
    rw [Matrix.vecMul_vecMul, slotShift_mul_slotShift, (F i).inv_mul, slotShift_one,
      Matrix.vecMul_one]
  simp only [finrank_inf_slotFlag]
  rw [hmap]
  refine and_congr_left fun _ => ?_
  rw [← hmap, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (fun v w h => ?_) _)]
  have := congrArg (fun z => Matrix.vecMul z (LanglandsStatement.slotShift N (F i).basis 0)) h
  simpa [Matrix.vecMul_vecMul, slotShift_mul_slotShift, (F i).mul_inv, slotShift_one] using this

variable (P' : BorelTorus k H X) (htorus : P'.torus = P.torus)
  (hneg : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hG hneg in
/-- The sum of the positive roots of the opposite Borel subgroup. -/
theorem twoRho_opposite : P'.twoRho = -P.twoRho := by
  classical
  have := hG.1
  rw [BorelTorus.twoRho, BorelTorus.twoRho,
    show P'.positiveRoots = (fun α => -α) '' P.positiveRoots from Set.ext fun α => by
      rw [hneg]
      exact ⟨fun h => ⟨-α, h, neg_neg α⟩, by rintro ⟨β, hβ, rfl⟩; rwa [neg_neg]⟩,
    finsum_mem_image neg_injective.injOn, ← finsum_mem_neg_distrib _ P.finite_positiveRoots]

include hG htorus hneg in
/-- **The closures of the opposite semi-infinite orbits lie in the flag closures.** -/
theorem semiInfiniteClosure_subset_flagClosure (l : X →+ ℤ) :
    ρ.semiInfiniteClosure P' N l ⊆ flagClosure F N l := by
  classical
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine (ρ.isClosed_semiInfiniteClosure P' N l).isLocallyClosed.subset_of_closedPoints
    (isClosed_flagClosure F hG l).isLocallyClosed fun x hx => ?_
  obtain ⟨d, hd, hxd⟩ :=
    Set.mem_iUnion₂.1 ((ρ.semiInfiniteClosure_eq_iUnion_cells hG P' l).subset hx.1)
  obtain ⟨g, ⟨hg, u, hu, hgu⟩, rfl⟩ :=
    (ρ.semiInfiniteCell_inter_closedPoints hG P' d).subset ⟨hxd, hx.2⟩
  have hloop : P'.loopPoint d = P.loopPoint d := by
    rw [BorelTorus.loopPoint, BorelTorus.loopPoint, BorelTorus.cocharacterHom,
      BorelTorus.cocharacterHom, htorus]
  rw [hloop] at hgu
  have hb : ρ.IsBounded N (u * P.loopPoint d) := ρ.isBounded_of_class_eq hG P hgu.symm hg
  rw [(ρ.loopClosedPoint_eq_iff_class hG P hg hb).2 hgu.symm]
  let F' : ∀ i, FDComod.WeightFrame P'.torus (ρ.coeff i) := fun i =>
    { basis := (F i).basis, inv := (F i).inv, weight := (F i).weight
      inv_mul := (F i).inv_mul, mul_inv := (F i).mul_inv
      torus_apply := fun a b => by rw [htorus]; exact (F i).torus_apply a b }
  have hu' : ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ i,
      ((F i).pointMatrix u).IsRaising (fun a => (-γ) ((F i).weight a)) ∧
        ((F i).pointMatrix u⁻¹).IsRaising (fun a => (-γ) ((F i).weight a)) := fun γ hγ i =>
    (F' i).isRaising_pointMatrix hG (ρ.isComatrix i) (γ := -γ) (fun α hα => by
      have := hγ _ ((hneg α).1 hα)
      rw [map_neg] at this
      rw [AddMonoidHom.neg_apply]
      omega) hu
  obtain ⟨γ₀, -, hγ₀, -⟩ := exists_regular_weightForm hG F
  have hbd := isBounded_loopPoint_of_isRaising F (fun i => hu' γ₀ hγ₀ i) hb
  refine Set.mem_biUnion (x := d) ⟨hbd, ?_⟩ ((loopClosedPoint_mem_flagLocus_iff F _).2 fun i => ?_)
  · by_cases hdl : d = l
    · exact Or.inl hdl
    obtain ⟨n, hn, hn'⟩ := P'.exists_twoRho_eq_two_mul hG hd
    rw [twoRho_opposite hG P' hneg, AddMonoidHom.sub_apply, map_neg, map_neg] at hn
    have : n ≠ 0 := fun h0 => hdl (sub_eq_zero.1 (hn' h0)).symm
    exact Or.inr (by omega)
  have hc := weight_bounds F _ hbd i
  refine ⟨?_, fun γ hγ r => ?_⟩
  · obtain ⟨M, h1, h0, -, hspan⟩ := exists_cellMatrix F (hu' γ₀ hγ₀) hb i
    rw [hspan, finrank_span_eq_flagDim F hc h1 h0]
  obtain ⟨M, h1, h0, hs, hspan⟩ := exists_cellMatrix F (hu' γ hγ) hb i
  rw [hspan, ← card_inLatticeSlot F hc, ← Fintype.card_subtype]
  refine Int.ofNat_le.2 (LinearIndependent.fintype_card_le_finrank (b := fun p :
      {p : {p : ρ.Slots i N // InLatticeSlot d (F i).weight N p} //
        γ ((F i).weight p.1.down.1) ≤ r} =>
      (⟨M p.1, Submodule.subset_span ⟨p.1, rfl⟩, fun q hq => ?_⟩ :
        ↥(Submodule.span k (Set.range M) ⊓
          supportedOn fun p : ρ.Slots i N => γ ((F i).weight p.down.1) ≤ r))) ?_)
  · by_contra hne
    by_cases hL : InLatticeSlot d (F i).weight N q
    · exact hne (h0 p.1 ⟨q, hL⟩ fun h => hq (by have := p.2; rwa [h] at this))
    · have h2 := hs p.1 q hL hne
      simp only [AddMonoidHom.neg_apply] at h2
      have := p.2
      exact hq (by omega)
  · refine Fintype.linearIndependent_iff.2 fun a ha q => ?_
    have h := congrArg (fun v : ↥(Submodule.span k (Set.range M) ⊓
      supportedOn fun p : ρ.Slots i N => γ ((F i).weight p.down.1) ≤ r) => v.1 q.1.1) ha
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at h
    rwa [Finset.sum_eq_single q (fun p _ hp => by
      rw [h0 p.1 q.1 fun e => hp (Subtype.ext e), mul_zero]) (by simp), h1, mul_one] at h

include hG in
/-- **The flag closure of `l` misses the closures of the other cocharacters of at most its
degree.** -/
theorem disjoint_flagClosure_semiInfiniteClosure {l p : X →+ ℤ} (hne : p ≠ l)
    (hdeg : p P.twoRho ≤ l P.twoRho) :
    Disjoint (flagClosure F N l) (ρ.semiInfiniteClosure P N p) := by
  classical
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun h => ?_)
  obtain ⟨x, ⟨hxl, hxp⟩, hx⟩ := nonempty_inter_closedPoints h
    ((isClosed_flagClosure F hG l).inter (ρ.isClosed_semiInfiniteClosure P N p)).isLocallyClosed
  obtain ⟨d, ⟨-, hd⟩, hxd⟩ := Set.mem_iUnion₂.1 hxl
  obtain ⟨c, hc, hxc⟩ :=
    Set.mem_iUnion₂.1 ((ρ.semiInfiniteClosure_eq_iUnion_cells hG P p).subset hxp)
  obtain ⟨g, ⟨hg, u, hu, hgu⟩, rfl⟩ :=
    (ρ.semiInfiniteCell_inter_closedPoints hG P c).subset ⟨hxc, hx⟩
  have hb : ρ.IsBounded N (u * P.loopPoint c) := ρ.isBounded_of_class_eq hG P hgu.symm hg
  rw [(ρ.loopClosedPoint_eq_iff_class hG P hg hb).2 hgu.symm,
    loopClosedPoint_mem_flagLocus_iff] at hxd
  obtain ⟨γ₀, -, hγ₀, -⟩ := exists_regular_weightForm hG F
  have hraise := fun i => (F i).isRaising_pointMatrix hG (ρ.isComatrix i) hγ₀ hu
  have hbd := isBounded_loopPoint_of_isRaising F hraise hb
  choose M h1 h0 _ hspan using fun i => exists_cellMatrix F hraise hb i
  have htot : ∀ i, ∑ a, (c - d) ((F i).weight a) = 0 := fun i => by
    have e := (hxd i).1
    rw [hspan i, finrank_span_eq_flagDim F (weight_bounds F _ hbd i) (h1 i) (h0 i)] at e
    simp only [flagDim, Finset.filter_true, Finset.sum_sub_distrib] at e
    simp only [AddMonoidHom.sub_apply, Finset.sum_sub_distrib]
    linarith
  have hle : ∀ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) → ∀ i (r : ℤ),
      ∑ a ∈ Finset.univ.filter (fun a => γ ((F i).weight a) ≤ r),
        (c - d) ((F i).weight a) ≤ 0 := fun γ hγ i r => by
    have e := (hxd i).2 γ hγ r
    rw [hspan i] at e
    have e' := e.trans (finrank_inf_supportedOn_le_flagDim F (weight_bounds F _ hbd i) (h1 i) (h0 i)
      fun a => γ ((F i).weight a) ≤ r)
    simp only [flagDim, Finset.sum_sub_distrib] at e'
    simp only [AddMonoidHom.sub_apply, Finset.sum_sub_distrib]
    linarith
  have h1' := twoRho_nonneg_of_flags hG F (c - d) hle htot
  rw [AddMonoidHom.sub_apply] at h1'
  obtain ⟨n, hn, hn'⟩ := P.exists_twoRho_eq_two_mul hG hc
  rw [AddMonoidHom.sub_apply] at hn
  rcases hd with rfl | hd
  · obtain rfl : p = c := sub_eq_zero.1 (hn' (by omega))
    exact hne (sub_eq_zero.1 (eq_zero_of_flags hG F _ hle htot (by
      rw [AddMonoidHom.sub_apply]; omega)))
  · omega

end SatakePackage.LanglandsSatake

end
