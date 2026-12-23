/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.DiscBands
import Canon.Lemmas.Surface.ChainLoop
import Canon.Lemmas.Surface.LoneBandNormalForm
import Canon.Lemmas.Surface.StandardGenerators.FreeWord
import Canon.Lemmas.Surface.StandardGroup

/-!
# Path values on the disc with crossed bands and lone bands

The fundamental group, in the order of concatenation, of the disc with `2 g` crossed bands and
`n` lone bands is free on standard generators: the large boundary circle is the relator
`Surface.boundedRelator g n`, and the small circle of the `k`-th lone band, in the direction of
`Surface.BandModel.holeChain8`, is the inverse of `cₖ`.  The isomorphism is computed by a
multiplicative function on paths, trivial on the paths inside the disc.

## Main statements

* `Surface.BandModel.exists_pathValue_loneCarrier`: the function and its values.
-/

open Set Function MulOpposite

noncomputable section

namespace Surface.BandModel

/-- **Standard generators of the disc with crossed and lone bands.**  A multiplicative, homotopy
invariant function on the paths of the model, trivial inside the disc, computes an isomorphism
of its fundamental group with the free group on `aᵢ`, `bᵢ`, `cₖ`; it takes the relator on the
large boundary circle and `cₖ⁻¹` on the small circle of the `k`-th lone band. -/
theorem exists_pathValue_loneCarrier (g n : ℕ) {a₀ : ℂ × ℝ} (ha₀ : a₀ ∈ range disc) :
    ∃ (ψ : FundamentalGroup.Concat ↥(loneCarrier g n) ⟨a₀, mem_union_left _ ha₀⟩ ≃*
        FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))
      (Ψ : ∀ a b : ↥(loneCarrier g n), Path a b → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n)),
      (∀ {a b c : ↥(loneCarrier g n)} (p : Path a b) (r : Path b c),
        Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r) ∧
      (∀ {a b : ↥(loneCarrier g n)} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r) ∧
      (∀ {a b : ↥(loneCarrier g n)} (p : Path a b), (∀ t, (p t : ℂ × ℝ) ∈ range disc) →
        Ψ _ _ p = 1) ∧
      (∀ l, ψ (FundamentalGroup.Concat.mk l) = Ψ _ _ l) ∧
      (∀ x (s : unitInterval) {a b : ↥(loneCarrier g n)} (p : Path a b),
        (∀ t, (p t : ℂ × ℝ) = loneBand g n x (s, t)) →
          Ψ _ _ p = crossedBandsBasis g n (FreeGroup.of x)) ∧
      (0 < g + n → ∀ c : C(Circle, ↥(loneCarrier g n)),
        (∀ (i : ℕ) (hi : i < (outerChain g n).length) (s : unitInterval),
          (c (Circle.exp (2 * Real.pi * ((i : ℝ) + s) / (outerChain g n).length)) : ℂ × ℝ) =
            (outerChain g n)[i] s) →
          Ψ _ _ (FundamentalGroup.circleLoop c) = boundedRelator g n) ∧
      ∀ (k : Fin n) (d : C(Circle, ↥(loneCarrier g n))),
        (∀ (j : ℕ) (hj : j < (holeChain8 (g + n) (Fin.natAdd g k)).length) (s : unitInterval),
          (d (Circle.exp (2 * Real.pi * ((j : ℝ) + s) /
              (holeChain8 (g + n) (Fin.natAdd g k)).length)) : ℂ × ℝ) =
            (holeChain8 (g + n) (Fin.natAdd g k))[j] s) →
          Ψ _ _ (FundamentalGroup.circleLoop d) = (FreeGroup.of (Sum.inr k))⁻¹ := by
  classical
  obtain ⟨ψ₀, Ψ₀, hmul₀, hhom₀, hC₀, hq₀, hψ₀⟩ :
      ∃ (ψ : FundamentalGroup ↥(loneCarrier g n) ⟨a₀, mem_union_left _ ha₀⟩ ≃*
          FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))
        (Ψ : ∀ a b : ↥(loneCarrier g n), Path a b →
          (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))ᵐᵒᵖ),
        (∀ {a b c : ↥(loneCarrier g n)} (p : Path a b) (r : Path b c),
          Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r) ∧
        (∀ {a b : ↥(loneCarrier g n)} (p r : Path a b), p.Homotopic r → Ψ _ _ p = Ψ _ _ r) ∧
        (∀ {a b : ↥(loneCarrier g n)} (p : Path a b), (∀ t, (p t : ℂ × ℝ) ∈ range disc) →
          Ψ _ _ p = 1) ∧
        (∀ x (s : unitInterval) {a b : ↥(loneCarrier g n)} (p : Path a b),
          (∀ t, (p t : ℂ × ℝ) = loneBand g n x (s, t)) → Ψ _ _ p = op (FreeGroup.of x)) ∧
        ∀ l, ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop :=
    FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands (isCompact_range disc.continuous)
      isSimplyConnected_range_disc (loneBand g n) (injective_loneBand g n)
      (fun _ _ h => disjoint_range_loneBand g n h) (range_loneBand_inter_range_disc g n) ha₀
  let R : (FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n))ᵐᵒᵖ ≃* FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n) :=
    (freeGroupReversal _).symm.trans (crossedBandsBasis g n)
  let Ψ : ∀ a b : ↥(loneCarrier g n), Path a b → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n) :=
    fun a b p => R (Ψ₀ a b p)
  have hmul : ∀ {a b c : ↥(loneCarrier g n)} (p : Path a b) (r : Path b c),
      Ψ _ _ (p.trans r) = Ψ _ _ p * Ψ _ _ r := fun p r => by
    show R (Ψ₀ _ _ (p.trans r)) = _
    rw [hmul₀ p r, map_mul]
  have hhom : ∀ {a b : ↥(loneCarrier g n)} (p r : Path a b), p.Homotopic r →
      Ψ _ _ p = Ψ _ _ r := fun p r h => congrArg R (hhom₀ p r h)
  have hdisc : ∀ {a b : ↥(loneCarrier g n)} (p : Path a b),
      (∀ t, (p t : ℂ × ℝ) ∈ range disc) → Ψ _ _ p = 1 := fun p hp => by
    show R (Ψ₀ _ _ p) = 1
    rw [hC₀ p hp, map_one]
  -- the values on arcs
  let val : C(unitInterval, ℂ × ℝ) → FreeGroup ((Fin g ⊕ Fin g) ⊕ Fin n) := fun a =>
    if h : range a ⊆ loneCarrier g n then Ψ _ _ (arcPath a h) else 1
  have hval : ∀ a : C(unitInterval, ℂ × ℝ), ∀ {x x' : ↥(loneCarrier g n)} (p : Path x x'),
      (∀ t, (p t : ℂ × ℝ) = a t) → Ψ _ _ p = val a := by
    intro a x x' p hp
    have h : range a ⊆ loneCarrier g n := by
      rintro _ ⟨t, rfl⟩
      exact hp t ▸ (p t).2
    simp only [val, dif_pos h]
    exact VanKampen.congr_of_forall_eq Ψ p (arcPath a h)
      fun t => Subtype.ext (hp t)
  have hband : ∀ (x : (Fin g ⊕ Fin g) ⊕ Fin n) (q : C(unitInterval, unitInterval × unitInterval)),
      range ((loneBand g n x).comp q) ⊆ loneCarrier g n := fun x q => by
    rintro _ ⟨t, rfl⟩
    exact Or.inr (mem_iUnion.2 ⟨x, mem_range_self _⟩)
  have hright : ∀ x, val ((loneBand g n x).comp squareRight) =
      crossedBandsBasis g n (FreeGroup.of x) := fun x => by
    simp only [val, dif_pos (hband x squareRight)]
    show R (Ψ₀ _ _ _) = _
    rw [hq₀ x 1 _ fun t => rfl]
    simp [R]
  have hleft : ∀ x, val ((loneBand g n x).comp squareLeft) =
      (crossedBandsBasis g n (FreeGroup.of x))⁻¹ := fun x => by
    simp only [val, dif_pos (hband x squareLeft)]
    have h2 := hq₀ x 0 (arcPath _ (hband x squareLeft)).symm fun t => by
      show loneBand g n x (0, unitInterval.symm (unitInterval.symm t)) = _
      rw [unitInterval.symm_symm]
    have h3 : Ψ₀ _ _ (arcPath _ (hband x squareLeft)).symm =
        (Ψ₀ _ _ (arcPath _ (hband x squareLeft)))⁻¹ :=
      VanKampen.map_symm_of_mul hmul₀ hhom₀ _
    show R (Ψ₀ _ _ _) = _
    rw [inv_eq_iff_eq_inv.1 (h3.symm.trans h2)]
    simp [R]
  have hinDisc : ∀ a : C(unitInterval, ℂ × ℝ), range a ⊆ range disc → val a = 1 := fun a ha => by
    have h : range a ⊆ loneCarrier g n := ha.trans subset_union_left
    simp only [val, dif_pos h]
    exact hdisc _ fun t => ha ⟨t, rfl⟩
  have harc : ∀ (i : Fin (g + n)) (k : ℕ), val (arc (g + n) i k) = 1 := fun i k =>
    hinDisc _ (range_arc_subset i k)
  refine ⟨(MulEquiv.op ψ₀).trans R, Ψ, hmul, hhom, hdisc, fun l => ?_, fun x s _ _ p hp => ?_,
    ?_, ?_⟩
  · exact congrArg (fun w => R (op w)) (hψ₀ l)
  · show R (Ψ₀ _ _ p) = _
    rw [hq₀ x s p hp]
    simp [R]
  · intro hG c hc
    have hne : outerChain g n ≠ [] := fun h => by
      have := (isMarked_loneCarrier_outerChain hG).isClosedChain.two_le
      simp [h] at this
    rw [map_loop_eq_prod_of_chain Ψ hmul hhom (outerChain g n) hne val
      (fun a _ => hval a) (FundamentalGroup.circleLoop c) (fun i hi s t ht => by
        show (c (Circle.exp (2 * Real.pi * t)) : ℂ × ℝ) = _
        rw [ht, ← mul_div_assoc]
        exact hc i hi s)]
    have hw : ((outerChain g n).map val).prod =
        ((List.finRange g).map fun j => crossedBandsBasis g n
          (FreeGroup.of (Sum.inl (Sum.inr j)) * (FreeGroup.of (Sum.inl (Sum.inl j)))⁻¹ *
            (FreeGroup.of (Sum.inl (Sum.inr j)))⁻¹ * FreeGroup.of (Sum.inl (Sum.inl j)))).prod *
        ((List.finRange n).map fun k =>
          crossedBandsBasis g n (FreeGroup.of (Sum.inr k))).prod := by
      rw [outerChain, List.map_append, List.prod_append, List.map_flatMap, List.map_flatMap,
        List.flatMap_def, List.flatMap_def, List.prod_flatten, List.prod_flatten, List.map_map,
        List.map_map]
      refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun j _ => ?_))
        (congrArg List.prod (List.map_congr_left fun k _ => ?_))
      · have e₁ := hright (Sum.inl (Sum.inr j))
        have e₂ := hleft (Sum.inl (Sum.inl j))
        have e₃ := hleft (Sum.inl (Sum.inr j))
        have e₄ := hright (Sum.inl (Sum.inl j))
        simp only [loneBand, Sum.elim_inl, Sum.elim_inr] at e₁ e₂ e₃ e₄
        simp [handleChain, harc, e₁, e₂, e₃, e₄, mul_assoc]
      · have e₁ := hright (Sum.inr k)
        simp only [loneBand, Sum.elim_inr] at e₁
        simp [loneChain, harc, e₁]
    rw [hw, ← crossedBandsBasis_boundaryWord g n, map_mul, map_list_prod, map_list_prod,
      List.map_map, List.map_map]
    rfl
  · intro k d hd
    rw [map_loop_eq_prod_of_chain Ψ hmul hhom (holeChain8 (g + n) (Fin.natAdd g k))
      (by simp [holeChain8]) val
      (fun a _ => hval a) (FundamentalGroup.circleLoop d) (fun i hi s t ht => by
        show (d (Circle.exp (2 * Real.pi * t)) : ℂ × ℝ) = _
        rw [ht, ← mul_div_assoc]
        exact hd i hi s)]
    -- the six pieces of the inner side of the band make up the side
    set L := (bandH (g + n) (Fin.natAdd g k)).comp squareLeft with hL
    have hsub : range L ⊆ loneCarrier g n := hband (Sum.inr k) squareLeft
    have hsix : ((subdivideArc 6 L).map val).prod = val L := by
      rw [← map_loop_eq_prod_of_chain Ψ hmul hhom (subdivideArc 6 L) (by simp [subdivideArc]) val
        (fun a _ => hval a) (arcPath L hsub) (fun i hi s t ht => by
          rw [length_subdivideArc] at hi ht
          rw [getElem_subdivideArc hi]
          show L t = L (subInterval 6 i hi s)
          congr 1
          exact Subtype.ext (by rw [ht, coe_subInterval]))]
      exact hval L _ fun t => rfl
    have hdiscArc : ∀ θ θ' : ℝ, val (discArc disc θ θ') = 1 := fun θ θ' =>
      hinDisc _ (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)
    have hLval : val L = (FreeGroup.of (Sum.inr k))⁻¹ := by
      simpa [hL, loneBand] using hleft (Sum.inr k)
    simp [holeChain8, hdiscArc, hsix, hLval, ← hL]

end Surface.BandModel
