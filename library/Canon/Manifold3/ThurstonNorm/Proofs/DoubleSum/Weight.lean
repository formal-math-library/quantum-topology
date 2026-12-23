/-
The weight of a piece of a level cut along a transversal function.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Double
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Retract
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscRecognition
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# The weight of a piece of a cut level

The weight of a piece of the non-negative side of a cut level is twice its Euler characteristic
less that of the zeros on it: the Euler characteristic of its double along the zeros. A connected
piece with zeros and positive weight has a sphere or a disc as double, so its weight is at most
two and a function that is zero or one at its zeros is constant there.

## Main definitions

* `Manifold3.DoubleSum.HasWeight`

## Main results

* `Manifold3.DoubleSum.IsCut.exists_hasWeight`
* `Manifold3.DoubleSum.IsCut.simplyConnected_doubled`
* `Manifold3.DoubleSum.IsCut.constant_of_weight_pos`
* `Manifold3.DoubleSum.IsCut.weight_nonpos`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

variable {N : Type} [TopologicalSpace N]

/-- The weight of a piece: twice its Euler characteristic less that of the zeros of `H` on it. -/
def HasWeight (H : N → ℝ) (P : Set N) (w : ℤ) : Prop :=
  ∃ a c, HasEulerChar P a ∧ HasEulerChar ↥(P ∩ {x | H x = 0}) c ∧ w = 2 * a - c

/-- A piece has at most one weight. -/
theorem HasWeight.unique {H : N → ℝ} {P : Set N} {w w' : ℤ} (h : HasWeight H P w)
    (h' : HasWeight H P w') : w = w' := by
  obtain ⟨a, c, ha, hc, rfl⟩ := h
  obtain ⟨a', c', ha', hc', rfl⟩ := h'
  rw [ha.unique ha', hc.unique hc']

/-- The weights of disjoint compact pieces add up. -/
theorem HasWeight.union [T2Space N] {H : N → ℝ} (hH : Continuous H) {P Q : Set N}
    (hP : IsCompact P) (hQ : IsCompact Q) (hd : Disjoint P Q) {w w' : ℤ} (h : HasWeight H P w)
    (h' : HasWeight H Q w') : HasWeight H (P ∪ Q) (w + w') := by
  obtain ⟨a, c, ha, hc, rfl⟩ := h
  obtain ⟨a', c', ha', hc', rfl⟩ := h'
  refine ⟨a + a', c + c', hasEulerChar_union_of_disjoint hP hQ hd ha ha', ?_, by ring⟩
  have hz := isClosed_eq hH (continuous_const (y := (0 : ℝ)))
  rw [union_inter_distrib_right]
  exact hasEulerChar_union_of_disjoint (hP.inter_right hz) (hQ.inter_right hz)
    (hd.mono inter_subset_left inter_subset_left) hc hc'

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N]

namespace IsCut

variable {L O : Set N} {h F H : N → ℝ} (hc : IsCut L O h F H)
include hc

/-- A band and a scale for doubles exist. -/
theorem exists_band : ∃ b : SideBand L h F H ∅, ∃ κ : ℝ, 0 < κ ∧
    ∀ p ∈ L, |√(κ * H p)| < b.radius := by
  obtain ⟨b⟩ := nonempty_sideBand hc.isLevelPart hc.contMDiff isClosed_empty isClosed_empty
    (empty_subset (interior (∅ : Set N))) (fun _ _ h => h.elim) fun _ _ h => h.elim
  obtain ⟨κ, hκ, hκr⟩ := hc.exists_scale b
  exact ⟨b, κ, hκ, hκr⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The non-negative side of the cut level is compact. -/
theorem isCompact_nonneg : IsCompact (L ∩ {x | 0 ≤ H x}) :=
  hc.isLevelPart.isCompact.inter_right (isClosed_le continuous_const hc.contMDiff.continuous)

variable {A₀ : Set N} {Θ : N → ℝ} (b : SideBand L h F Θ A₀) {κ : ℝ} (hκ : 0 < κ)
  (hκr : ∀ p ∈ L, |√(κ * H p)| < b.radius)

include hκ hκr in
/-- The double of a piece is a part of a level, with twice the Euler characteristic of the piece
less that of its zeros. -/
theorem exists_weight_doubled (hN : IsOrientableManifold 3 N) {P W : Set N} (hPc : IsClosed P)
    (hW : IsOpen W) (hP : P = L ∩ {x | 0 ≤ H x} ∩ W) :
    IsLevelPart (doubled b κ H P) (b.band ∩ b.foot ⁻¹' W) h
        (fun y => F y ^ 2 - κ * H (b.foot y)) ∧
      ∃ a c, HasEulerChar P a ∧ HasEulerChar ↥(P ∩ {x | H x = 0}) c ∧
        HasEulerChar (doubled b κ H P) (2 * a - c) ∧
        ((∀ x ∈ P, H x = 0 → h x ≠ 0) → c = 0) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF := hc.isLevelPart.contMDiff
  have hh := hc.isLevelPart.isCompactSide.contMDiff
  have hPsub : P ⊆ L ∩ {x | 0 ≤ H x} := hP ▸ inter_subset_left
  have hPcpt : IsCompact P := hc.isCompact_nonneg.of_isClosed_subset hPc hPsub
  have hQ := hc.isLevelPart_doubled b hκ hκr hW hP hPcpt
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hc.nonempty_homeomorph_doubled_half b hκ hκr hPsub hPcpt
  set Q := doubled b κ H P
  obtain ⟨-, χ, hχ, -⟩ := exists_hasEulerChar_levelPart hN hQ.isCompactSide hQ.contMDiff hQ.isOpen
    hQ.eq hQ.isCompact hQ.regular hQ.transverse
  -- the piece is a retract of its double
  have hsqrt : Continuous fun p => √(κ * H p) :=
    Real.continuous_sqrt.comp (continuous_const.mul hc.contMDiff.continuous)
  have hgr : ∀ p ∈ P, b.flow √(κ * H p) p ∈ Q ∧ b.foot (b.flow √(κ * H p) p) = p := fun p hp => by
    obtain ⟨h1, h2⟩ := b.mem_band p (hPsub hp).1 _ (hκr p (hPsub hp).1)
    have hf := b.foot_flow (hPsub hp).1 (hκr p (hPsub hp).1)
    refine ⟨⟨h1, b.height_nonneg_flow (hPsub hp).1 (hκr p (hPsub hp).1)
      (hc.isLevelPart.eq.subset (hPsub hp).1).2.1, hf.symm ▸ hp, ?_⟩, hf⟩
    rw [h2, hf, Real.sq_sqrt (mul_nonneg hκ.le (hPsub hp).2)]
  let i : C(P, Q) := ⟨fun p => ⟨_, (hgr p p.2).1⟩, (b.isFlowOf.contMDiff.continuous.comp
    ((hsqrt.comp continuous_subtype_val).prodMk continuous_subtype_val)).subtype_mk _⟩
  let r : C(Q, P) := ⟨fun z => ⟨b.foot z, z.2.2.2.1⟩,
    ((b.contMDiff_foot hF).continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨a, ha⟩ := hχ.exists_of_retract i r fun p => Subtype.ext (hgr p p.2).2
  -- the zeros are a one-manifold
  set Z : Set N := P ∩ {x | H x = 0}
  have hZc : IsCompact Z :=
    hPcpt.inter_right (isClosed_eq hc.contMDiff.continuous continuous_const)
  have hZeq : Z = {x | x ∈ O ∩ W ∧ F x = 0 ∧ H x = 0 ∧ 0 ≤ h x} := by
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      obtain ⟨hxO, hxh, hxF⟩ := hc.isLevelPart.eq.subset (hPsub hx).1
      exact ⟨⟨hxO, (hP.subset hx).2⟩, hxF, h0, hxh⟩
    · rintro ⟨⟨hxO, hxW⟩, hxF, h0, hxh⟩
      exact ⟨hP.superset ⟨⟨hc.isLevelPart.eq.superset ⟨hxO, hxh, hxF⟩, h0.ge⟩, hxW⟩, h0⟩
  have hone := oneManifoldBoundary_pairLevel (C := Z) hF hc.contMDiff hh
    (hc.isLevelPart.isOpen.inter hW) hZeq (fun x hx => hc.pair x (hPsub hx.1).1 hx.2)
    fun x hx => hc.triple x (hPsub hx.1).1 hx.2
  have := isCompact_iff_compactSpace.1 hZc
  obtain ⟨c, hcc, hc0⟩ := hone.exists_hasEulerChar
  refine ⟨hQ, a, c, ha, hcc, ?_, fun hoff => hc0 fun x => ?_⟩
  swap
  · exact lt_of_le_of_ne (hc.isLevelPart.eq.subset (hPsub x.2.1).1).2.1
      (hoff x x.2.1 x.2.2).symm
  have hvec : ∀ x ∈ Q, F x = 0 → ∃ v, mvfderiv (𝓡 3) F x v = 0 ∧
      (h x = 0 → mvfderiv (𝓡 3) h x v = 0) ∧
      mvfderiv (𝓡 3) (fun y => F y ^ 2 - κ * H (b.foot y)) x v ≠ 0 := fun x hx h0 => by
    obtain ⟨hxP, hH0⟩ := (hc.doubled_inter_zero b hκ hPsub).subset ⟨hx, h0⟩
    obtain ⟨v, v1, v2, v3⟩ := hc.exists_vector_doubled b (hPsub hxP).1 hH0
    exact ⟨v, v1, v2, by rw [hc.mvfderiv_doubledFun b, v1, v3]; simp [hκ.ne']⟩
  have hdf := fun x => (hQ.contMDiff x).mdifferentiableAt (I := 𝓡 3) hd0
  have hdF := fun x => (hF x).mdifferentiableAt (I := 𝓡 3) hd0
  have key := hasEulerChar_of_cut hQ hF (fun x hx h0 => by
    obtain ⟨v, v1, -, v3⟩ := hvec x hx h0
    have e1 : mvfderiv (𝓡 3) F x (b.field x) ≠ 0 := by
      rw [show mvfderiv (𝓡 3) F x (b.field x) = 1 from b.field_fst x hx.1]; exact one_ne_zero
    exact surjective_pair_of_vectors (hdf x) (hdF x) v3 v1 e1)
    (fun x hx h0 he => by
      obtain ⟨v, v1, v2, v3⟩ := hvec x hx h0
      obtain ⟨u, hu⟩ := exists_vector_ne_zero (hc.isLevelPart.isCompactSide.regular x he)
      refine (surjective_mfderiv_triple_iff (hdf x) (hdF x)
        ((hh x).mdifferentiableAt hd0)).2 fun a b' c => ?_
      obtain ⟨X, hX1, hX2⟩ : ∃ X : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) F x X = 1 ∧
          mvfderiv (𝓡 3) h x X = 0 :=
        ⟨b.field x, b.field_fst x hx.1, b.mvfderiv_height_field hF hh hx.1 he⟩
      set f := fun y => F y ^ 2 - κ * H (b.foot y)
      set γ := c / mvfderiv (𝓡 3) h x u
      set β := b' - γ * mvfderiv (𝓡 3) F x u
      refine ⟨((a - γ * mvfderiv (𝓡 3) f x u - β * mvfderiv (𝓡 3) f x X) /
        mvfderiv (𝓡 3) f x v) • v + β • X + γ • u, ?_, ?_, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ v3]; ring
      · simp only [map_add, map_smul, smul_eq_mul, v1, hX1, β]; ring
      · simp only [map_add, map_smul, smul_eq_mul, v2 he, hX2, γ, div_mul_cancel₀ _ hu]; ring)
    (ha.of_homeomorph e₁.symm) (ha.of_homeomorph e₂.symm)
    (hcc.of_homeomorph (Homeomorph.setCongr (hc.doubled_inter_zero b hκ hPsub).symm))
  rwa [two_mul]

/-- Every piece has a weight. -/
theorem exists_hasWeight (hN : IsOrientableManifold 3 N) {P W : Set N} (hPc : IsClosed P)
    (hW : IsOpen W) (hP : P = L ∩ {x | 0 ≤ H x} ∩ W) : ∃ w, HasWeight H P w := by
  obtain ⟨b, κ, hκ, hκr⟩ := hc.exists_band
  obtain ⟨-, a, c, ha, hcc, -, -⟩ := hc.exists_weight_doubled b hκ hκr hN hPc hW hP
  exact ⟨_, a, c, ha, hcc, rfl⟩

/-- A piece of odd weight one has a zero on the edge. -/
theorem exists_edge_zero (hN : IsOrientableManifold 3 N) {P W : Set N} (hPc : IsClosed P)
    (hW : IsOpen W) (hP : P = L ∩ {x | 0 ≤ H x} ∩ W) (hw : HasWeight H P 1) :
    ∃ x ∈ P, H x = 0 ∧ h x = 0 := by
  obtain ⟨b, κ, hκ, hκr⟩ := hc.exists_band
  obtain ⟨-, a, c, ha, hcc, -, h0⟩ := hc.exists_weight_doubled b hκ hκr hN hPc hW hP
  by_contra! hno
  have h2 := hw.unique ⟨a, c, ha, hcc, rfl⟩
  rw [h0 hno] at h2
  omega

omit [SigmaCompactSpace N] in
include hκ hκr in
/-- The double of a connected piece with zeros is connected. -/
theorem isPreconnected_doubled {P : Set N} (hP : P ⊆ L ∩ {x | 0 ≤ H x}) (hPc : IsCompact P)
    (hconn : IsPreconnected P) (hne : (P ∩ {x | H x = 0}).Nonempty) :
    IsPreconnected (doubled b κ H P ∩ {z | F z ≤ 0}) ∧
      IsPreconnected (doubled b κ H P ∩ {z | 0 ≤ F z}) ∧ IsPreconnected (doubled b κ H P) := by
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hc.nonempty_homeomorph_doubled_half b hκ hκr hP hPc
  have := isPreconnected_iff_preconnectedSpace.1 hconn
  have key : ∀ {S : Set N}, (S ≃ₜ P) → IsPreconnected S := fun {S} e => by
    have h1 := isPreconnected_range (f := fun p => ((e.symm p : S) : N))
      (continuous_subtype_val.comp e.symm.continuous)
    rw [show (fun p => ((e.symm p : S) : N)) = Subtype.val ∘ e.symm from rfl, range_comp,
      e.symm.range_coe, image_univ, Subtype.range_coe] at h1
    exact h1
  obtain ⟨z, hz⟩ := hne
  obtain ⟨hzQ, hz0⟩ := (hc.doubled_inter_zero b hκ hP).superset hz
  refine ⟨key e₁, key e₂, ?_⟩
  convert IsPreconnected.union z (s := doubled b κ H P ∩ {z | F z ≤ 0})
    (t := doubled b κ H P ∩ {z | 0 ≤ F z}) ⟨hzQ, hz0.le⟩ ⟨hzQ, hz0.ge⟩ (key e₁) (key e₂) using 1
  rw [← inter_union_distrib_left]
  exact (inter_eq_left.2 fun x _ => le_total (F x) 0).symm

include hκ hκr in
/-- The double of a connected piece with zeros and positive weight is simply connected, with
connected edge: it is a sphere or a disc. -/
theorem simplyConnected_doubled (hN : IsOrientableManifold 3 N) {P W : Set N} (hPc : IsClosed P)
    (hW : IsOpen W) (hP : P = L ∩ {x | 0 ≤ H x} ∩ W) (hconn : IsPreconnected P)
    (hne : (P ∩ {x | H x = 0}).Nonempty) {w : ℤ} (hw : HasWeight H P w) (hpos : 0 < w) :
    SimplyConnectedSpace (doubled b κ H P) ∧ LocallyPathConnectedSpace (doubled b κ H P) ∧
      IsPreconnected (doubled b κ H P ∩ {z | h z = 0}) := by
  obtain ⟨hQ, a, c, ha, hcc, hχ, -⟩ := hc.exists_weight_doubled b hκ hκr hN hPc hW hP
  rw [hw.unique ⟨a, c, ha, hcc, rfl⟩] at hpos
  have hPsub : P ⊆ L ∩ {x | 0 ≤ H x} := hP ▸ inter_subset_left
  have hPcpt : IsCompact P := hc.isCompact_nonneg.of_isClosed_subset hPc hPsub
  obtain ⟨-, -, hQconn⟩ := hc.isPreconnected_doubled b hκ hκr hPsub hPcpt hconn hne
  set Q := doubled b κ H P
  obtain ⟨z₀, hz₀⟩ := hne
  have hz₀Q : z₀ ∈ Q := ((hc.doubled_inter_zero b hκ hPsub).superset hz₀).1
  -- the double is a sphere or a disc
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_levelPart hQ.isCompactSide hQ.contMDiff
    hQ.isOpen hQ.eq hQ.isCompact hQ.regular hQ.transverse
  have := isCompact_iff_compactSpace.1 hQ.isCompact
  have : ConnectedSpace Q := Subtype.connectedSpace ⟨⟨z₀, hz₀Q⟩, hQconn⟩
  have hlpc := hM.locallyPathConnectedSpace
  obtain ⟨χ, hχ', -, hon, hoff⟩ := exists_hasEulerChar_component_levelPart hN hQ.isCompactSide
    hQ.contMDiff hQ.isOpen hQ.eq hQ.isCompact hQ.regular hQ.transverse ⟨z₀, hz₀Q⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hχ' hon hoff
  obtain rfl := hχ.unique (hχ'.of_homeomorph (Homeomorph.Set.univ Q))
  by_cases hedge : ∃ y : Q, h y.1 = 0
  · obtain ⟨g, n, hgn, -, -⟩ :=
      (isOrientableManifold_levelPart hN hQ.isCompactSide hQ.contMDiff hQ.isOpen hQ.eq
        hQ.isCompact hQ.regular hQ.transverse ⟨z₀, hz₀Q⟩).exists_isSurfaceOfType ⟨z₀, hz₀Q⟩
    obtain ⟨y, hy⟩ := hedge
    obtain ⟨e⟩ := hgn.boundaryComponents
    have hn : 0 < n := Fin.pos (e (ConnectedComponents.mk ⟨y, by rw [hB]; exact hy⟩))
    have h1 := (hgn.hasEulerChar hn).unique hχ
    simp only [surfaceEulerChar] at h1
    obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 1 := by omega
    obtain ⟨d⟩ := hgn.nonempty_homeomorph_disc
    have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    refine ⟨d.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance, hlpc, ?_⟩
    have hpre : PreconnectedSpace (manifoldBoundary 2 Q) :=
      preconnectedSpace_iff_connectedComponent.2 fun u => eq_univ_of_forall fun v =>
        ConnectedComponents.coe_eq_coe'.1 (e.injective (Subsingleton.elim (e _) (e _)))
    convert isPreconnected_range (f := fun u : manifoldBoundary 2 Q => (u.1 : N))
      (continuous_subtype_val.comp continuous_subtype_val) using 1
    ext z
    exact ⟨fun hz => ⟨⟨⟨z, hz.1⟩, by rw [hB]; exact hz.2⟩, rfl⟩,
      fun ⟨u, hu⟩ => hu ▸ ⟨u.1.2, hB.subset u.2⟩⟩
  · push Not at hedge
    refine ⟨?_, hlpc, ?_⟩
    · by_cases hs : IsEmpty (Q ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      · have := hoff (fun y _ => hedge y) ⟨fun e => hs.false ((Homeomorph.Set.univ Q).symm.trans e)⟩
        omega
      · obtain ⟨d⟩ := not_isEmpty_iff.1 hs
        have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
        exact d.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
    · rw [show Q ∩ {z | h z = 0} = ∅ from
        eq_empty_of_forall_notMem fun z hz => hedge ⟨z, hz.1⟩ hz.2]
      exact isPreconnected_empty

/-- A connected piece with zeros and positive weight has a simply connected double, so what is zero
or one at its zeros is constant there. -/
theorem constant_of_weight_pos (hN : IsOrientableManifold 3 N) {P W : Set N} (hPc : IsClosed P)
    (hW : IsOpen W) (hP : P = L ∩ {x | 0 ≤ H x} ∩ W) (hconn : IsPreconnected P)
    (hne : (P ∩ {x | H x = 0}).Nonempty) {w : ℤ} (hw : HasWeight H P w) (hpos : 0 < w)
    {σ : N → ℝ} (hσ : Continuous σ) (h01 : ∀ x ∈ P, H x = 0 → σ x = 0 ∨ σ x = 1) :
    ∀ x ∈ P, H x = 0 → ∀ y ∈ P, H y = 0 → σ x = σ y := by
  obtain ⟨b, κ, hκ, hκr⟩ := hc.exists_band
  obtain ⟨hsc, hlpc, -⟩ := hc.simplyConnected_doubled b hκ hκr hN hPc hW hP hconn hne hw hpos
  have hPsub : P ⊆ L ∩ {x | 0 ≤ H x} := hP ▸ inter_subset_left
  have hPcpt : IsCompact P := hc.isCompact_nonneg.of_isClosed_subset hPc hPsub
  obtain ⟨hQ₁, hQ₂, -⟩ := hc.isPreconnected_doubled b hκ hκr hPsub hPcpt hconn hne
  set Q := doubled b κ H P
  obtain ⟨z₀, hz₀⟩ := hne
  have hz₀Q : z₀ ∈ Q := ((hc.doubled_inter_zero b hκ hPsub).superset hz₀).1
  -- the two halves turn in opposite senses
  have hfoot : Continuous fun z : Q => σ (b.foot z) :=
    hσ.comp ((b.contMDiff_foot hc.isLevelPart.contMDiff).continuous.comp continuous_subtype_val)
  have hFc : Continuous fun z : Q => F z :=
    hc.isLevelPart.contMDiff.continuous.comp continuous_subtype_val
  let g : C(Q, Circle) := ⟨fun z => if F z ≤ 0 then Circle.exp (-(Real.pi * σ (b.foot z)))
      else Circle.exp (Real.pi * σ (b.foot z)),
    (Circle.exp.continuous.comp (continuous_const.mul hfoot).neg).if_le
      (Circle.exp.continuous.comp (continuous_const.mul hfoot)) hFc continuous_const
      fun z (hz : F z = 0) => by
        obtain ⟨hzP, hz0⟩ := (hc.doubled_inter_zero b hκ hPsub).subset ⟨z.2, hz⟩
        show Circle.exp (-(Real.pi * σ (b.foot z))) = Circle.exp (Real.pi * σ (b.foot z))
        rw [(b.mem_band_self (hPsub hzP).1).2.2]
        rcases h01 _ hzP hz0 with h1 | h1 <;> rw [h1]
        · simp
        · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, Circle.exp e₀ = g ⟨z₀, hz₀Q⟩ :=
    ⟨_, Circle.exp_arg _⟩
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g ⟨z₀, hz₀Q⟩ e₀ he₀
  have hθ' : ∀ z, Circle.exp (θ z) = g z := fun z => congrFun hθ z
  have const : ∀ (S : Set N) (hS : S ⊆ Q), IsPreconnected S → ∀ f : Q → ℝ, Continuous f →
      (∀ z : Q, z.1 ∈ S → Circle.exp (f z) = 1) → ∀ z w : Q, z.1 ∈ S → w.1 ∈ S → f z = f w := by
    intro S hS hSc f hf h1 z w hz hw
    have hS' : IsPreconnected (Subtype.val ⁻¹' S : Set Q) := by
      rw [IsInducing.subtypeVal.isPreconnected_image.symm, Subtype.image_preimage_coe,
        inter_eq_right.2 hS]
      exact hSc
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h1 z hz)
    by_contra hne
    have hint : ∀ x : Q, x.1 ∈ S → ∃ k : ℤ, f x = k * (2 * Real.pi) := fun x hx =>
      Circle.exp_eq_one.1 (h1 x hx)
    obtain ⟨k, hk⟩ := hint w hw
    have hpi := Real.two_pi_pos
    -- some intermediate value is no multiple of a full turn
    obtain ⟨t, ht, hnot⟩ : ∃ t ∈ uIcc (f z) (f w), ∀ n : ℤ, t ≠ n * (2 * Real.pi) := by
      have hmk : m ≠ k := fun e => hne (by rw [hm, hk, e])
      refine ⟨(min m k : ℤ) * (2 * Real.pi) + Real.pi, ?_, fun n hn => ?_⟩
      · rw [hm, hk]
        rcases lt_or_gt_of_ne hmk with hlt | hlt
        · rw [min_eq_left hlt.le]
          have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
          exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by nlinarith⟩)
        · rw [min_eq_right hlt.le]
          have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
          exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by nlinarith⟩)
      · have h2 : ((2 * (n - min m k) : ℤ) : ℝ) * Real.pi = ((1 : ℤ) : ℝ) * Real.pi := by
          push_cast at hn ⊢
          linarith
        have := Int.cast_inj.1 (mul_right_cancel₀ Real.pi_pos.ne' h2)
        omega
    obtain ⟨x, hx, hxt⟩ : t ∈ f '' (Subtype.val ⁻¹' S) :=
      (hS'.image f hf.continuousOn).ordConnected.uIcc_subset (mem_image_of_mem f hz)
        (mem_image_of_mem f hw) ht
    obtain ⟨n, hn⟩ := hint x hx
    exact hnot n (hxt ▸ hn)
  intro x hx hx0 y hy hy0
  obtain ⟨hxQ, hxF⟩ := (hc.doubled_inter_zero b hκ hPsub).superset ⟨hx, hx0⟩
  obtain ⟨hyQ, hyF⟩ := (hc.doubled_inter_zero b hκ hPsub).superset ⟨hy, hy0⟩
  have h1 := const _ inter_subset_left hQ₁ (fun z => θ z + Real.pi * σ (b.foot z))
    (θ.continuous.add (continuous_const.mul hfoot)) (fun z hz => by
      rw [Circle.exp_add, hθ', show g z = Circle.exp (-(Real.pi * σ (b.foot z))) from if_pos hz.2,
        ← Circle.exp_add, neg_add_cancel, Circle.exp_zero])
    ⟨x, hxQ⟩ ⟨y, hyQ⟩ ⟨hxQ, hxF.le⟩ ⟨hyQ, hyF.le⟩
  have h2 := const _ inter_subset_left hQ₂ (fun z => θ z - Real.pi * σ (b.foot z))
    (θ.continuous.sub (continuous_const.mul hfoot)) (fun z hz => by
      have : g z = Circle.exp (Real.pi * σ (b.foot z)) := by
        show (if F z ≤ 0 then _ else _) = _
        split_ifs with hle
        · obtain ⟨hzP, hz0⟩ :=
            (hc.doubled_inter_zero b hκ hPsub).subset ⟨z.2, le_antisymm hle hz.2⟩
          rw [(b.mem_band_self (hPsub hzP).1).2.2]
          rcases h01 _ hzP hz0 with h1 | h1 <;> rw [h1]
          · simp
          · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
        · rfl
      rw [Circle.exp_sub, hθ', this, div_self'])
    ⟨x, hxQ⟩ ⟨y, hyQ⟩ ⟨hxQ, hxF.ge⟩ ⟨hyQ, hyF.ge⟩
  dsimp only at h1 h2
  rw [(b.mem_band_self (hPsub hx).1).2.2, (b.mem_band_self (hPsub hy).1).2.2] at h1 h2
  exact mul_left_cancel₀ Real.pi_pos.ne' (by linarith)

/-- A piece whose components all have zeros and no positive weight has no positive weight. -/
theorem weight_nonpos (hN : IsOrientableManifold 3 N) {P W : Set N} (hPc : IsClosed P)
    (hW : IsOpen W) (hP : P = L ∩ {x | 0 ≤ H x} ∩ W)
    (hzero : ∀ x ∈ P, (connectedComponentIn P x ∩ {x | H x = 0}).Nonempty)
    (hle : ∀ x ∈ P, ∀ w, HasWeight H (connectedComponentIn P x) w → w ≤ 0) {w : ℤ}
    (hw : HasWeight H P w) : w ≤ 0 := by
  obtain ⟨b, κ, hκ, hκr⟩ := hc.exists_band
  obtain ⟨hQ, a, c, ha, hcc, hχ, -⟩ := hc.exists_weight_doubled b hκ hκr hN hPc hW hP
  rw [hw.unique ⟨a, c, ha, hcc, rfl⟩]
  set Q := doubled b κ H P
  have hPsub : P ⊆ L ∩ {x | 0 ≤ H x} := hP ▸ inter_subset_left
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN hQ.isCompactSide hQ.contMDiff hQ.isOpen
    hQ.eq hQ.isCompact hQ.regular hQ.transverse
  obtain ⟨χ, hχ', hle'⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun z => by
    set p := b.foot z.1
    have hp : p ∈ P := z.2.2.2.1
    set P₀ := connectedComponentIn P p
    obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_levelPart hQ.isCompactSide hQ.contMDiff
      hQ.isOpen hQ.eq hQ.isCompact hQ.regular hQ.transverse
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ.isCompact
    have := hM.locallyPathConnectedSpace
    -- the component of the foot is a relatively open piece: the foot of the component of the double
    obtain ⟨U, hU, hUK⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := z))
    set K : Set N := Subtype.val '' connectedComponent z
    have hKcl : IsClosed K :=
      (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed
    have hP₀K : doubled b κ H P₀ = K := by
      have hsub : P₀ ⊆ P := connectedComponentIn_subset _ _
      have hP₀c : IsCompact P₀ := (hc.isCompact_nonneg.of_isClosed_subset hPc
        hPsub).of_isClosed_subset
          (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hPc _) hsub
      obtain ⟨-, -, hconn⟩ := hc.isPreconnected_doubled b hκ hκr (hsub.trans hPsub) hP₀c
        isPreconnected_connectedComponentIn (hzero p hp)
      have hz : z.1 ∈ doubled b κ H P₀ := ⟨z.2.1, z.2.2.1, mem_connectedComponentIn hp, z.2.2.2.2⟩
      have hsubQ : doubled b κ H P₀ ⊆ Q := fun y hy => ⟨hy.1, hy.2.1, hsub hy.2.2.1, hy.2.2.2⟩
      refine Subset.antisymm (fun y hy => ⟨⟨y, hsubQ hy⟩, ?_, rfl⟩) ?_
      · refine IsPreconnected.subset_connectedComponent
          (s := (Subtype.val ⁻¹' doubled b κ H P₀ : Set Q)) ?_ hz hy
        rw [IsInducing.subtypeVal.isPreconnected_image.symm, Subtype.image_preimage_coe,
          inter_eq_right.2 hsubQ]
        exact hconn
      · rintro _ ⟨y, hy, rfl⟩
        refine ⟨y.2.1, y.2.2.1, ?_, y.2.2.2.2⟩
        have himg : IsPreconnected (b.foot '' K) := (isPreconnected_connectedComponent.image _
          continuous_subtype_val.continuousOn).image _
            (b.contMDiff_foot hc.isLevelPart.contMDiff).continuous.continuousOn
        refine himg.subset_connectedComponentIn ⟨z, ⟨z, mem_connectedComponent, rfl⟩, rfl⟩ ?_
          ⟨y, ⟨y, hy, rfl⟩, rfl⟩
        rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
        exact v.2.2.2.1
    have hP₀o : P₀ = L ∩ {x | 0 ≤ H x} ∩
        (W ∩ (fun q => b.flow √(κ * H q) q) ⁻¹' U) := by
      ext q
      constructor
      · intro hq
        have hqP := connectedComponentIn_subset P p hq
        obtain ⟨hq1, hqW⟩ := hP.subset hqP
        refine ⟨hq1, hqW, ?_⟩
        have hmem : b.flow √(κ * H q) q ∈ doubled b κ H P₀ := by
          obtain ⟨h1, h2⟩ := b.mem_band q hq1.1 _ (hκr q hq1.1)
          have hf := b.foot_flow hq1.1 (hκr q hq1.1)
          refine ⟨h1, b.height_nonneg_flow hq1.1 (hκr q hq1.1)
            (hc.isLevelPart.eq.subset hq1.1).2.1, hf.symm ▸ hq, ?_⟩
          rw [h2, hf, Real.sq_sqrt (mul_nonneg hκ.le hq1.2)]
        rw [hP₀K] at hmem
        obtain ⟨y, hy, hye⟩ := hmem
        have := hUK.superset hy
        rwa [mem_preimage, hye] at this
      · rintro ⟨hq1, hqW, hqU⟩
        obtain ⟨h1, h2⟩ := b.mem_band q hq1.1 _ (hκr q hq1.1)
        have hf := b.foot_flow hq1.1 (hκr q hq1.1)
        have hmem : b.flow √(κ * H q) q ∈ Q := by
          refine ⟨h1, b.height_nonneg_flow hq1.1 (hκr q hq1.1)
            (hc.isLevelPart.eq.subset hq1.1).2.1, hf.symm ▸ hP.superset ⟨hq1, hqW⟩, ?_⟩
          rw [h2, hf, Real.sq_sqrt (mul_nonneg hκ.le hq1.2)]
        have : b.flow √(κ * H q) q ∈ K := ⟨⟨_, hmem⟩, hUK.subset hqU, rfl⟩
        rw [← hP₀K] at this
        exact hf ▸ this.2.2.1
    have hopen : IsOpen (W ∩ (fun q => b.flow √(κ * H q) q) ⁻¹' U) :=
      hW.inter (hU.preimage (b.isFlowOf.contMDiff.continuous.comp
        ((Real.continuous_sqrt.comp (continuous_const.mul hc.contMDiff.continuous)).prodMk
          continuous_id)))
    obtain ⟨-, a₀, c₀, ha₀, hc₀, hχ₀, -⟩ := hc.exists_weight_doubled b hκ hκr hN
      (TwoSidedLift.isClosed_connectedComponentIn_of_isClosed hPc _) hopen hP₀o
    exact ⟨_, hχ₀.of_homeomorph ((Homeomorph.setCongr hP₀K).trans
      (IsEmbedding.subtypeVal.homeomorphImage (connectedComponent z)).symm),
      hle p hp _ ⟨a₀, c₀, ha₀, hc₀, rfl⟩⟩
  rw [hχ.unique hχ']
  exact hle'.trans_eq Finset.sum_const_zero

/-- Every component of the non-negative side is relatively open. -/
theorem exists_isOpen_component (hN : IsOrientableManifold 3 N) {x : N}
    (hx : x ∈ L ∩ {y | 0 ≤ H y}) :
    ∃ V, IsOpen V ∧ connectedComponentIn (L ∩ {y | 0 ≤ H y}) x = (L ∩ {y | 0 ≤ H y}) ∩ V := by
  obtain ⟨b, κ, hκ, hκr⟩ := hc.exists_band
  set D := L ∩ {y | 0 ≤ H y}
  obtain ⟨hQ, -⟩ := hc.exists_weight_doubled b hκ hκr hN hc.isCompact_nonneg.isClosed isOpen_univ
    (inter_univ D).symm
  obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_levelPart hQ.isCompactSide hQ.contMDiff
    hQ.isOpen hQ.eq hQ.isCompact hQ.regular hQ.transverse
  have := hM.locallyPathConnectedSpace
  set Q := doubled b κ H D
  -- the side is a retract of its double, so it is locally connected
  let r : Q → D := fun z => ⟨b.foot z, z.2.2.2.1⟩
  have hrc : Continuous r := ((b.contMDiff_foot hc.isLevelPart.contMDiff).continuous.comp
    continuous_subtype_val).subtype_mk _
  have hgr : ∀ p ∈ D, b.flow √(κ * H p) p ∈ Q ∧ b.foot (b.flow √(κ * H p) p) = p := fun p hp => by
    obtain ⟨h1, h2⟩ := b.mem_band p hp.1 _ (hκr p hp.1)
    have hf := b.foot_flow hp.1 (hκr p hp.1)
    refine ⟨⟨h1, b.height_nonneg_flow hp.1 (hκr p hp.1) (hc.isLevelPart.eq.subset hp.1).2.1,
      hf.symm ▸ hp, ?_⟩, hf⟩
    rw [h2, hf, Real.sq_sqrt (mul_nonneg hκ.le hp.2)]
  let i : D → Q := fun p => ⟨_, (hgr p p.2).1⟩
  have hic : Continuous i := (b.isFlowOf.contMDiff.continuous.comp
    (((Real.continuous_sqrt.comp (continuous_const.mul hc.contMDiff.continuous)).comp
      continuous_subtype_val).prodMk continuous_subtype_val)).subtype_mk _
  have hri : ∀ p, r (i p) = p := fun p => Subtype.ext (hgr p p.2).2
  have hop : IsOpen (connectedComponent (⟨x, hx⟩ : D)) := by
    have he : connectedComponent (⟨x, hx⟩ : D) =
        i ⁻¹' (r ⁻¹' connectedComponent (⟨x, hx⟩ : D)) := by
      ext p; simp [hri]
    rw [he]
    refine IsOpen.preimage hic (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    refine mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun y hy => ?_
    have h1 := hrc.image_connectedComponent_subset z ⟨y, hy, rfl⟩
    rwa [← connectedComponent_eq hz] at h1
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 hop
  refine ⟨V, hV, ?_⟩
  rw [connectedComponentIn_eq_image hx, ← hVe, Subtype.image_preimage_coe]

end IsCut

end Manifold3.DoubleSum

end
