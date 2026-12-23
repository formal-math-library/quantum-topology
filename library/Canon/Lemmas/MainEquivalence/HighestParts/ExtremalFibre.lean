import Canon.Lemmas.MainEquivalence.HighestParts.ExtremalArcs
import Canon.Lemmas.MainEquivalence.HighestParts.ExtremalChart
import Canon.Lemmas.MainEquivalence.HighestParts.GradedWindows
import Canon.Lemmas.MainEquivalence.HighestParts.SlotChart
import Canon.Lemmas.MainEquivalence.HighestParts.UnipotentArcs

/-!
# The fibre over an extremal translation

Let `M` be the subgroup of a reductive group `G` that a dominant cocharacter `l` fixes, `μ` a
dominant cocharacter of `G` and `ν` one of `M` that differs from `μ` by positive coroots of `M`.  In
the chart of `t^ν` the points of the Schubert variety of `μ` whose coordinates of weight `≤ 0` for
`l` vanish are the classes of `n t^ν` with `n` an arc in the unipotent part of the attractor of `l`.
So they form a set of dimension at most `⟨2ρ_G - 2ρ_M, μ⟩`.

## Main results

* `MainEquivalence.loopClosedPoint_loopPoint_eq_frameChart`: `t^ν` is the origin of its chart.
* `MainEquivalence.topologicalKrullDim_frameZeroLocus_inter_schubertVariety_le`: the dimension.
-/

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement PositiveGradedBialgebra SatakeTheory.Parabolic
open LanglandsStatement.MatrixRealisation
open Grassmannian (ProductVariables variableWeight)

namespace MainEquivalence

section Origin

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} {N : ℕ} {ν : Λ →+ ℤ}
  (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j)) {d : σ.AmbientDim N}
  {J : ∀ j, Fin (d j) → σ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (hJν : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot ν (F j).weight N p)

include hJν in
/-- A translation is the origin of its chart. -/
theorem loopClosedPoint_loopPoint_eq_frameChart (hN : σ.IsBounded N (T.loopPoint ν)) :
    σ.loopClosedPoint N (T.loopPoint ν) = σ.frameChart N k hJ (weightSlotFrame F N)
      (MvPolynomial.pointToPoint fun _ => (0 : k)) := by
  classical
  refine (loopClosedPoint_eq_slotChart_iff F hJ hJν _ fun _ => 0).2 fun j => ?_
  ext w
  rw [mem_frameWindow_loopPoint_iff F hN]
  refine ⟨fun hw => ?_, fun hw p hp => ?_⟩
  · have e : w = ∑ p : {p // InLatticeSlot ν (F j).weight N p}, w p • fun q =>
        if hq : InLatticeSlot ν (F j).weight N q then if p.1 = q then (1 : k) else 0 else 0 := by
      funext q
      rw [Finset.sum_apply]
      by_cases hq : InLatticeSlot ν (F j).weight N q
      · rw [Finset.sum_eq_single ⟨q, hq⟩ (fun p _ hp => by
          simp [hq, show p.1 ≠ q from fun h => hp (Subtype.ext h)]) (by simp)]
        simp [hq]
      · simp [hq, hw q hq]
    rw [e]
    exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · refine Submodule.span_induction (p := fun w _ => w p = 0) ?_ rfl (fun x y _ _ hx hy => ?_)
      (fun a x _ hx => ?_) hw
    · rintro _ ⟨q, rfl⟩
      exact dif_neg hp
    · rw [Pi.add_apply, hx, hy, add_zero]
    · rw [Pi.smul_apply, hx, smul_zero]

end Origin

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hl : T.IsDominant l) {L : Type u} [CommRing L]
  [HopfAlgebra k L] (hM : IsReductive k L) {φ : H →ₐc[k] L} {T' : BorelTorus k L Λ}
  (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) (σ : MatrixRealisation k H) {N : ℕ}
  {μ : Λ →+ ℤ} (hμ : T.IsDominant μ) (hN : σ.IsBounded N (T.loopPoint μ)) {ν : Λ →+ ℤ}
  (hν : T'.IsDominant ν) (hνμ : T'.DominanceLE ν μ)
  (F : ∀ j, FDComod.WeightFrame T.torus (σ.coeff j)) {d : σ.AmbientDim N}
  {J : ∀ j, Fin (d j) → σ.Slots j N} (hJ : ∀ j, Function.Injective (J j))
  (hJν : ∀ j p, p ∈ Set.range (J j) ↔ InLatticeSlot ν (F j).weight N p)

include hH hl hM hT hpos hμ hN hν hνμ hJν

/-- **The fibre over an extremal translation** has the dimension of the orbit of the unipotent
part. -/
theorem topologicalKrullDim_frameZeroLocus_inter_schubertVariety_le {a : ℕ}
    (ha : (a : ℤ) = μ T.twoRho - μ T'.twoRho) :
    topologicalKrullDim ↥(σ.frameZeroLocus N hJ (weightSlotFrame F N)
        {i | variableWeight J (fun j p => l ((F j).weight p.down.1)) i ≤ 0} ∩
        σ.schubertVariety T N μ) ≤ a := by
  have := hM.1
  have hνG := isDominant_of_levi hT hpos hH hl hμ hν hνμ
  have hNν : σ.IsBounded N (T.loopPoint ν) :=
    FurtherNotions.SchubertVariety.isBounded_loopPoint_of_dominanceLE hH T _ hμ hN hνG
      (dominanceLE_of_levi hT hpos hνμ)
  obtain ⟨ι, _, D, b, E, htor, hroot, -, _, hev, hlpos, -, -, hR, hb⟩ := T.exists_cellDatum hH
  have := Fintype.ofFinite ι
  obtain ⟨n, f, hf, hn, harc⟩ := exists_isImmersion_arcs hH D E htor hev hlpos hb hl hνG hroot σ hNν
  obtain rfl : n = a := by
    rw [sum_apply_root_eq_of_levi hT hpos hl hR hb hνμ, ← ha] at hn
    exact_mod_cast hn
  suffices hsub : σ.frameZeroLocus N hJ (weightSlotFrame F N)
      {i | variableWeight J (fun j p => l ((F j).weight p.down.1)) i ≤ 0} ∩
        σ.schubertVariety T N μ ⊆ Set.range f by
    refine (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans ?_
    rw [← f.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq]
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (MvPolynomial (Fin n) k)).trans_le ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      Nat.card_fin]
  have := jacobsonSpace_latticeAmbient σ (N := N)
  refine ((σ.isLocallyClosed_frameZeroLocus N hJ _ _).inter isClosed_closure.isLocallyClosed
    |>.subset_of_closedPoints f.isLocallyClosed_range) ?_
  rintro z ⟨⟨hz, hzμ⟩, hc⟩
  obtain ⟨y, hy⟩ := σ.exists_eq_frameChart_pointToPoint hJ _ hc hz.1
  have hy0 := (σ.frameChart_pointToPoint_mem_frameZeroLocus_iff N hJ _ _ y).1 (hy ▸ hz)
  obtain ⟨g, hg, he, κ, -, u, hu, hgu⟩ := exists_mem_of_mem_semiInfiniteClosure hH σ N
    (LanglandsSatake.schubertVariety_subset_semiInfiniteClosure hH T σ hμ
      ((σ.schubertPoints_nonempty_iff T).2 hN) hzμ) hc
  have hb' : σ.IsBounded N (u * T.loopPoint κ) := σ.isBounded_of_class_eq hH T hgu.symm hg
  have hz' := ((σ.loopClosedPoint_eq_iff_class hH T hb' hg).2 hgu).trans (he.trans hy)
  obtain ⟨m, v, hm, hv, rfl⟩ := exists_levi_mul_unipotent (innerAction T.torus) l (p := u)
    fun a ha => hu a (T.isUnipotentRadical.1.1 ((attractorIdeal_le_borel_iff hH T l).2 hl ha))
  have hx : ∀ a ∈ unipotentIdeal (innerAction T.torus) l, pointHom (m * v * m⁻¹) a = 0 :=
    conj_unipotentIdeal _ _ (fun a ha => hm a (attractorIdeal_le_fixedIdeal _ _ ha)) hv
  have hmt : ∀ a ∈ fixedIdeal (innerAction T.torus) l, pointHom (m * T.loopPoint κ) a = 0 := by
    obtain ⟨q, hq⟩ : m * T.loopPoint κ ∈
        (subgroupPoints (fixedIdeal (innerAction T.torus) l)).range :=
      mul_mem (exists_subgroupPoints_eq _ hm)
        (BorelTorus.loopPoint_eq_tpow hev htor κ ▸ htor ▸ tor_mem_range D _)
    exact fun a ha => hq ▸ subgroupPoints_vanish _ q ha
  have e : m * v * T.loopPoint κ = m * v * m⁻¹ * (m * T.loopPoint κ) := by group
  rw [e] at hb' hz'
  have h1 := loopClosedPoint_eq_frameChart_of_mul F hx hmt hb' hJ hz' fun i hi => hy0 i hi.le
  have h2 : σ.loopClosedPoint N (m * T.loopPoint κ) = σ.loopClosedPoint N (T.loopPoint ν) := by
    rw [h1, loopClosedPoint_loopPoint_eq_frameChart F hJ hJν hNν]
    refine congrArg (fun y => σ.frameChart N k hJ _ (MvPolynomial.pointToPoint y)) ?_
    exact funext fun i => ite_eq_right_iff.2 fun hi => hy0 i hi.le
  have h3 := loopQuotientPoint_ground_eq_iff.1 ((σ.loopClosedPoint_eq_iff_class hH T
    (isBounded_of_mul hx hmt hb') hNν).1 h2)
  have h4 : loopQuotientPoint k H (CommAlgCat.of k k) (m * v * m⁻¹ * (m * T.loopPoint κ)) =
      loopQuotientPoint k H (CommAlgCat.of k k) (m * v * m⁻¹ * T.loopPoint ν) :=
    loopQuotientPoint_ground_eq_iff.2 (by rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left])
  have h5 := σ.isBounded_of_class_eq hH T h4 hb'
  have h6 : σ.loopClosedPoint N (m * v * m⁻¹ * T.loopPoint ν) = z :=
    ((σ.loopClosedPoint_eq_iff_class hH T hb' h5).2 h4).symm.trans (hz'.trans hy.symm)
  exact h6 ▸ harc _ hx (mem_range_of_mul_loopPoint_mem T hH hl hμ hN
    (fun χ hχ => apply_eq_of_levi hT hpos hνμ hχ) hx h5 (h6 ▸ hzμ))

end MainEquivalence
