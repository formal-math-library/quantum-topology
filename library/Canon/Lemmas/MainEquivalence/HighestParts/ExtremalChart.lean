import Canon.Lemmas.LanglandsSatake.Weight.TopWeight
import Canon.Lemmas.MainEquivalence.HighestParts.FixedLocus
import Canon.Lemmas.MainEquivalence.HighestParts.LeadingColumns
import Canon.Lemmas.FurtherNotions.SchubertVariety.RelativePosition
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OppositeOrbits

/-!
# Schubert varieties in the chart of an extremal translation

Let `l` be a dominant cocharacter of a reductive group `G` and `M` the subgroup that it fixes. If
`ν` is dominant for `M` and smaller than `μ` by coroots of `M`, then in the chart of `t^ν` the
coordinates on which `l` has negative weight vanish on the Schubert variety of `μ`: the form of the
weights with `l` takes one value at `ν` and `μ`, at least that of every `κ ≤ μ`, and it bounds the
weights of the coordinates of the points of the orbit `S_κ`.

## Main results

* `MainEquivalence.sum_mul_le_of_loopClosedPoint_eq_chart`: the weights of coordinates.
* `MainEquivalence.schubertVariety_inter_opensRange_subset`: Schubert varieties.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open LanglandsStatement.MatrixRealisation
open Grassmannian (ProductVariables variableWeight)

namespace MainEquivalence

section Chart

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {l : X →+ ℤ}
  (hl : P.IsDominant l)
include hH hl

/-- A cocharacter can be positive on the positive roots and order finitely many weights so that a
given dominant cocharacter is monotone. -/
theorem exists_refining_cocharacter {S : Set X} (hS : S.Finite) :
    ∃ γ : X →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < γ α) ∧
      ∀ x ∈ S, ∀ y ∈ S, γ x ≤ γ y → l x ≤ l y := by
  obtain ⟨γ, hγ, -⟩ := P.exists_separating_cocharacter hH hS
  let K : ℤ := 1 + ∑ x ∈ hS.toFinset, |γ x| + ∑ x ∈ hS.toFinset, |γ x|
  have hK {x} (hx : x ∈ S) : |γ x| ≤ ∑ x ∈ hS.toFinset, |γ x| :=
    Finset.single_le_sum (f := fun x => |γ x|) (fun _ _ => abs_nonneg _) (hS.mem_toFinset.2 hx)
  have h0 : 0 ≤ ∑ x ∈ hS.toFinset, |γ x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K • l + γ, fun α hα => ?_, fun x hx y hy h => ?_⟩
  · have := hγ α hα
    have := mul_nonneg (show 0 ≤ K by omega) (hl α hα)
    simpa using by omega
  · by_contra! hlt
    have h₁ : K * l x + γ x ≤ K * l y + γ y := by simpa using h
    have hx' := abs_le.1 (hK hx)
    have hy' := abs_le.1 (hK hy)
    nlinarith

variable {σ : MatrixRealisation k H} (F : ∀ j, FDComod.WeightFrame P.torus (σ.coeff j)) {N : ℕ}

/-- **The window of `u t^κ` in the weight bases**, for a dominant cocharacter that `u` does not
lower. -/
theorem exists_raisingRows {κ : X →+ ℤ} {u : LoopGroup k H k}
    (hu : ∀ a ∈ P.radical, u.val.ofConv a = 0) (hb : σ.IsBounded N (u * P.loopPoint κ))
    (j : Fin σ.count) :
    ∃ B : {p : σ.Slots j N // InLatticeSlot κ (F j).weight N p} → σ.Slots j N → k,
      (∀ p q : {p // InLatticeSlot κ (F j).weight N p}, B p q.1 = (1 : Matrix _ _ k) p q) ∧
      (∀ p q, B p q ≠ 0 → l ((F j).weight p.1.down.1) ≤ l ((F j).weight q.down.1)) ∧
      frameWindow F N (u * P.loopPoint κ) j = Submodule.span k (Set.range B) := by
  obtain ⟨γ, hγ, hle⟩ := exists_refining_cocharacter hH hl
    (Set.finite_iUnion fun j => Set.finite_range (F j).weight)
  obtain ⟨B, h1, h0, hs, hB⟩ := exists_cellMatrix F
    (fun j => (F j).isRaising_pointMatrix hH (σ.isComatrix j) hγ hu) hb j
  have h (p q : {p // InLatticeSlot κ (F j).weight N p}) : B p q.1 = (1 : Matrix _ _ k) p q := by
    rcases eq_or_ne p q with rfl | hpq
    · rw [h1, Matrix.one_apply_eq]
    · rw [h0 p q hpq, Matrix.one_apply_ne hpq]
  refine ⟨B, h, fun p q hne => hle _ (Set.mem_iUnion.2 ⟨j, _, rfl⟩) _
    (Set.mem_iUnion.2 ⟨j, _, rfl⟩) ?_, hB⟩
  by_cases hq : InLatticeSlot κ (F j).weight N q
  · obtain rfl : p = ⟨q, hq⟩ := by
      by_contra hpq
      exact hne ((h p ⟨q, hq⟩).trans (Matrix.one_apply_ne hpq))
    exact le_rfl
  · exact (hs p q hq hne).le

variable {ν : X →+ ℤ} {d : σ.AmbientDim N} {J : ∀ j, Fin (d j) → σ.Slots j N}
  (hJ : ∀ j, Function.Injective (J j))
  (hJν : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot ν (F j).weight N p)
  (hν : σ.IsBounded N (P.loopPoint ν))
include hJν hν

/-- **Weights in the chart of a translation.** At the point of `u t^κ` in the chart of `t^ν` the
cocharacter `ν` has at most the product of `κ` with a dominant cocharacter, and a coordinate lowers
the latter by at most the difference. -/
theorem sum_mul_le_of_loopClosedPoint_eq_chart {κ : X →+ ℤ} {u : LoopGroup k H k}
    (hu : ∀ a ∈ P.radical, u.val.ofConv a = 0) (hb : σ.IsBounded N (u * P.loopPoint κ))
    {y : ProductVariables J → k} (hy : σ.loopClosedPoint N (u * P.loopPoint κ) =
      σ.frameChart N k hJ (weightSlotFrame F N) (MvPolynomial.pointToPoint y)) (j : Fin σ.count) :
    ∑ a, l ((F j).weight a) * ν ((F j).weight a) ≤ ∑ a, l ((F j).weight a) * κ ((F j).weight a) ∧
      ∀ (a : Fin (d j)) (q : {p // p ∉ Set.range (J j)}), y ⟨j, (a, q)⟩ ≠ 0 →
        l ((F j).weight (J j a).down.1) + ∑ a, l ((F j).weight a) * ν ((F j).weight a) ≤
          l ((F j).weight q.1.down.1) + ∑ a, l ((F j).weight a) * κ ((F j).weight a) := by
  classical
  obtain ⟨B, h1, hB, hspan⟩ := exists_raisingRows hH hl F hu hb j
  have hwin := hspan.symm.trans ((window_eq_span_iff F (fun a => σ.pointMatrix J y j a)).1
    ((σ.loopClosedPoint_eq_frameChart_iff hJ _ _ y).1 hy j))
  have h2 (a b) : σ.pointMatrix J y j a (J j b) = (1 : Matrix _ _ k) a b :=
    congrFun (congrFun (σ.pointMatrix_submatrix hJ y j) a) b
  have hκ : σ.IsBounded N (P.loopPoint κ) := by
    obtain ⟨γ, hγ, -⟩ := P.exists_separating_cocharacter hH Set.finite_empty
    exact isBounded_loopPoint_of_isRaising F
      (fun j => (F j).isRaising_pointMatrix hH (σ.isComatrix j) hγ hu) hb
  have key {x y : ℤ} (h : x + ∑ p : {p // InLatticeSlot κ (F j).weight N p},
      l ((F j).weight p.1.down.1) ≤ y + ∑ b, l ((F j).weight (J j b).down.1)) :
      x + ∑ a, l ((F j).weight a) * ν ((F j).weight a) ≤
        y + ∑ a, l ((F j).weight a) * κ ((F j).weight a) := by
    rw [sum_latticeSlots F hκ Subtype.val_injective (fun p => by simp) fun a => l ((F j).weight a),
      sum_latticeSlots F hν (hJ j) (hJν j) fun a => l ((F j).weight a)] at h
    simp only [sub_mul, Finset.sum_sub_distrib] at h
    simp only [mul_comm (l _)]
    omega
  refine ⟨?_, fun a q hne => key ?_⟩
  · have h3 := sum_le_sum_of_span_eq (f := fun p : σ.Slots j N => l ((F j).weight p.down.1))
      h1 h2 hwin hB
    simpa using key (x := 0) (y := 0) (by simpa using h3)
  · have h3 : σ.pointMatrix J y j a q.1 = y ⟨j, (a, q)⟩ := by
      rw [MatrixRealisation.pointMatrix, Matrix.map_apply,
        Grassmannian.productNormal_apply J j _ q.2, MvPolynomial.eval_X]
    exact add_sum_le_of_span_eq (f := fun p : σ.Slots j N => l ((F j).weight p.down.1))
      h1 h2 hwin hB a (h3 ▸ hne)

end Chart

section Levi

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {L : Type u} [CommRing L]
  [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)] (hM : IsReductive k L) {φ : H →ₐc[k] L}
  (hφ : Function.Surjective φ)
  {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (σ : MatrixRealisation k H) {N : ℕ}
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ) (hN : σ.IsBounded N (T.loopPoint μ))

variable {ν : Λ →+ ℤ} (hν : T'.IsDominant ν) (hνμ : T'.DominanceLE ν μ)
  (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j)) {d : σ.AmbientDim N}
  {J : ∀ j, Fin (d j) → σ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (hJν : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot ν (F j).weight N p)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hM hφ hT hpos hμ hN hν hνμ in
/-- The smaller dominant cocharacters of the subgroup have the level of `μ`. -/
theorem isBounded_loopPoint_of_levi : σ.IsBounded N (T.loopPoint ν) := by
  rw [← comap_loopPoint hT, ← isBounded_restrict_iff hφ]
  refine FurtherNotions.SchubertVariety.isBounded_loopPoint_of_dominanceLE hM T' _
    (fun α hα => hμ α (hpos.subset hα).1) ?_ hν hνμ
  rwa [isBounded_restrict_iff hφ, comap_loopPoint hT]

include hH hl hM hφ hT hpos hμ hN hν hνμ hJν

/-- **In the chart of an extremal translation the coordinates of negative weight vanish on a
Schubert variety.** -/
theorem schubertVariety_inter_opensRange_subset :
    σ.schubertVariety T N μ ∩ (σ.frameChart N k hJ (weightSlotFrame F N)).opensRange ⊆
      σ.frameZeroLocus N hJ (weightSlotFrame F N)
        {i | variableWeight J (fun j p => l ((F j).weight p.down.1)) i < 0} := by
  have := jacobsonSpace_latticeAmbient σ (N := N)
  refine (isClosed_closure.isLocallyClosed.inter (TopologicalSpace.Opens.isOpen _).isLocallyClosed
    |>.subset_of_closedPoints (σ.isLocallyClosed_frameZeroLocus N hJ _ _)) ?_
  rintro z ⟨⟨hz, hch⟩, hc⟩
  obtain ⟨y, rfl⟩ := σ.exists_eq_frameChart_pointToPoint hJ _ hc hch
  obtain ⟨g, hg, he, κ, hκ, u, hu, hgu⟩ := exists_mem_of_mem_semiInfiniteClosure hH σ N
    (LanglandsSatake.schubertVariety_subset_semiInfiniteClosure hH T σ hμ
      ((σ.schubertPoints_nonempty_iff T).2 hN) hz) hc
  have hb : σ.IsBounded N (u * T.loopPoint κ) := σ.isBounded_of_class_eq hH T hgu.symm hg
  rw [σ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ]
  rintro ⟨j, a, q⟩ hneg
  by_contra hne
  have h := (sum_mul_le_of_loopClosedPoint_eq_chart hH hl F hJ hJν
    (isBounded_loopPoint_of_levi hM hφ hT hpos σ hμ hN hν hνμ) hu hb
    (((σ.loopClosedPoint_eq_iff_class hH T hb hg).2 hgu).trans he) j).2 a q hne
  have h₀ : ∑ a, l ((F j).weight a) * ν ((F j).weight a) =
      ∑ a, l ((F j).weight a) * μ ((F j).weight a) :=
    sum_mul_eq_of_dominanceLE hM ((σ.restrict hφ).isComatrix j) (restrictFrame hφ hT (F j))
      (fun α hα => (hpos.subset hα).2) hνμ
  have h' := sum_mul_le_of_dominanceLE hH (σ.isComatrix j) (F j) hl hκ
  exact hneg.not_ge (sub_nonneg.2
    (show l ((F j).weight (J j a).down.1) ≤ l ((F j).weight q.1.down.1) by omega))

end Levi

end MainEquivalence
