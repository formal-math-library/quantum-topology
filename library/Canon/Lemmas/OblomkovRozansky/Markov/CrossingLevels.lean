/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ExteriorMoves
import Canon.Lemmas.OblomkovRozansky.MonomialLevels
import Canon.Lemmas.OblomkovRozansky.TensorMonomials
import Canon.Lemmas.OblomkovRozansky.Markov.BlockTriangularPresentation
import Canon.Lemmas.OblomkovRozansky.Markov.CrossingEntries
import Canon.Lemmas.OblomkovRozansky.Markov.InflatePush
import Canon.Lemmas.OblomkovRozansky.Markov.StepObjects
import Canon.Lemmas.OblomkovRozansky.Markov.UnitBase

/-!
# The levels of a word against the first crossing

On the framed configurations over the locus of the last strands a factorisation of rank `n`
against an exterior twist of the crossing of the first two strands of rank `n + 1`, on the
exchanged copies, is spanned by the monomials of the crossing.  Graded by the number of its
generators outside the equations involving `X` it has, along the entries of the block of
`g₂⁻¹ g₁`, Koszul levels on the points where this is triangular: the monomials free of the block.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.traceMonomials`: the monomials.
* `OblomkovRozansky.Markov.crossingLevelObj`: the factorisation of one level.

## Main results

* `OblomkovRozansky.Markov.isMonomialLevels_traceMonomials`.
* `OblomkovRozansky.Markov.nonempty_homology_crossingLevel`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (tensorObj)
open scoped TensorProduct

namespace OblomkovRozansky.Markov

-- subsets of equations are compared through their order, as in `IsKoszulColumns`
attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ}

variable (n) in
/-- The map to the crossing: the vector forgotten and the copies exchanged. -/
abbrev crossingMap : CopyMap (framedSpace (n + 1) 2) (configurationSpace (n + 1) 2) :=
  (forgetVector (n + 1) 2).comp (framedSwap (n + 1))

/-- The point of the crossing of a point over the locus of the last strands. -/
abbrev crossingPoint (z : (framedStrands n).Point) : (configurationSpace (n + 1) 2).Point :=
  (crossingMap n).toFun z.1

variable (n) in
/-- The group element at the crossing. -/
abbrev crossingHom :
    EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 →* EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 :=
  (crossingMap n).groupHom.comp (strandsInclusion n).groupHom

variable (n) in
/-- The roots of the block of `u`. -/
def blockRoot : Root n 1 ↪ Root (n + 1) 2 where
  toFun a := a.succ.moveTo 1
  inj' _ _ h := Root.succ_injective (Root.ext (Subsingleton.elim _ _)
    (congrArg (fun x : Root (n + 1) 2 => x.row) h :)
    (congrArg (fun x : Root (n + 1) 2 => x.col) h :))

variable (n) in
/-- The exterior power beside the crossing. -/
abbrev ExteriorCoefficient (k : ℕ) : Type :=
  ⋀[ℂ]^k (Module.Dual ℂ (Fin (n + 1) → ℂ))

variable (X : MixedFactorization (configurationSpace n 2) (potential n))
  (D : MixedFactorization (configurationSpace (n + 1) 2) (potential (n + 1))) (k : ℕ)

/-- What stands beside the monomials of the crossing. -/
abbrev TraceCoefficient : Type :=
  (tensorObj (blockPullback X) (ratioObj n)).carrier ⊗[ℂ] (ExteriorCoefficient n k)

/-- The twisted crossing on the framed configurations over the locus. -/
abbrev twistedOnStrands :=
  (strandsInclusion n).pullbackObj
    (frameObj (φ := crossingMap n) rfl (exteriorTwist k D)) (exists_constantLift rfl _)

variable {D} (e : Module.Basis (Finset (Root (n + 1) 2)) ℂ D.carrier)

/-- The monomials of the twisted crossing. -/
def twistMonomials : (twistedOnStrands D k).carrier ≃ₗ[ℂ]
    (Finset (Root (n + 1) 2) → (ExteriorCoefficient n k)) :=
  basisSplit e (ExteriorCoefficient n k)

/-- **The monomials.** -/
def traceMonomials : (blockTrace X (exteriorTwist k D)).carrier ≃ₗ[ℂ]
    (Finset (Root (n + 1) 2) → TraceCoefficient X k) :=
  tensorMonomials (tensorObj (blockPullback X) (ratioObj n)) (twistMonomials k e)

/-- The component of the differential of the crossing, with the forms exchanged. -/
def crossingEntry (T : Finset (Root (n + 1) 2)) (z : (framedStrands n).Point)
    (C C' : Finset (Root (n + 1) 2)) : ℂ :=
  ∑ U, Forms.reindexCoeff (crossingMap n).rootMap U T *
    e.repr (D.diff U (crossingPoint z) (e C)) C'

theorem componentAt_twistMonomials_rep (h : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
    (C C' : Finset (Root (n + 1) 2)) (u : (ExteriorCoefficient n k)) :
    componentAt (twistMonomials k e) C'
        ((twistedOnStrands D k).rep h (monomialAt (twistMonomials k e) C u)) =
      e.repr (D.rep (crossingHom n h) (e C)) C' •
        frameExteriorRep (n + 1) 2 k (crossingHom n h) u := by
  have hm : monomialAt (twistMonomials k e) C u = e C ⊗ₜ[ℂ] u := monomialAt_basisSplit e C u
  rw [hm]
  exact componentAt_basisSplit e C' (D.rep (crossingHom n h) (e C))
    (frameExteriorRep (n + 1) 2 k (crossingHom n h) u)

theorem componentAt_twistMonomials_diff (T : Finset (Root (n + 1) 2))
    (z : (framedStrands n).Point) (C C' : Finset (Root (n + 1) 2))
    (u : (ExteriorCoefficient n k)) :
    componentAt (twistMonomials k e) C'
        ((twistedOnStrands D k).diff T z (monomialAt (twistMonomials k e) C u)) =
      crossingEntry e T z C C' • u := by
  have hm : monomialAt (twistMonomials k e) C u = e C ⊗ₜ[ℂ] u := monomialAt_basisSplit e C u
  have hd : (twistedOnStrands D k).diff T z (e C ⊗ₜ[ℂ] u : D.carrier ⊗[ℂ] ExteriorCoefficient n k) =
      (∑ U, Forms.reindexCoeff (crossingMap n).rootMap U T •
        ((D.diff U (crossingPoint z) (e C)) ⊗ₜ[ℂ] u) : D.carrier ⊗[ℂ] ExteriorCoefficient n k) := by
    refine (pullbackObj_strandsInclusion_diff _ _ T z _).trans ?_
    refine (LinearMap.congr_fun (Forms.reindex_apply (crossingMap n).rootMap (crossingMap n).toFun
      (exteriorTwist k D).diff T z.1) _).trans ?_
    refine (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun U _ => ?_)
    exact congrArg (fun v : D.carrier ⊗[ℂ] ExteriorCoefficient n k =>
        Forms.reindexCoeff (crossingMap n).rootMap U T • v)
      (LinearMap.congr_fun (congrFun (congrFun
        (EquivariantFactorization.tensorObj_constantObj_diff D (frameExteriorRep (n + 1) 2 k)
          (isRationalRep_frameExteriorRep k)) U) (crossingPoint z)) (e C ⊗ₜ[ℂ] u))
  rw [hm]
  refine (congrArg (componentAt (twistMonomials k e) C') hd).trans ?_
  show componentAt (basisSplit e (ExteriorCoefficient n k)) C'
    (∑ U, Forms.reindexCoeff (crossingMap n).rootMap U T •
      (D.diff U (crossingPoint z) (e C) ⊗ₜ[ℂ] u)) = _
  simp only [map_sum, map_smul, componentAt_basisSplit, crossingEntry, Finset.sum_smul, smul_smul]

variable {i : Fin (n + 1 - 1)} {χ₀ : StrongGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 → ℂˣ} {p₀ : ℕ}
  {e}

theorem componentAt_twistMonomials_sign
    (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
    (C C' : Finset (Root (n + 1) 2)) (u : (ExteriorCoefficient n k)) :
    componentAt (twistMonomials k e) C'
        ((twistedOnStrands D k).sign (monomialAt (twistMonomials k e) C u)) =
      if C' = C then (-1 : ℂ) ^ (p₀ + C.card) • u else 0 := by
  have hm : monomialAt (twistMonomials k e) C u = e C ⊗ₜ[ℂ] u := monomialAt_basisSplit e C u
  rw [hm]
  refine (componentAt_basisSplit e C' (D.sign (e C)) u).trans ?_
  rw [hS.sign, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
  split_ifs with h
  · rw [h, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [Finsupp.single_eq_of_ne h, smul_zero, zero_smul]

variable (hS : IsSplitBasis (crossingRow i) (crossingRowWeight i) χ₀ p₀ (crossingRoots i) e)
include hS

/-- **The group along the monomials.** -/
theorem componentAt_traceMonomials_rep (h : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
    (C C' : Finset (Root (n + 1) 2)) (m : TraceCoefficient X k) :
    componentAt (traceMonomials X k e) C'
        ((blockTrace X (exteriorTwist k D)).rep h (monomialAt (traceMonomials X k e) C m)) =
      e.repr (D.rep (crossingHom n h) (e C)) C' •
        TensorProduct.map ((tensorObj (blockPullback X) (ratioObj n)).rep h)
          (frameExteriorRep (n + 1) 2 k (crossingHom n h)) m :=
  componentAt_tensorMonomials_rep (A := tensorObj (blockPullback X) (ratioObj n))
    (twistMonomials k e) (componentAt_twistMonomials_sign k hS)
    (componentAt_twistMonomials_rep k e h C C') m

/-- **The parity along the monomials.** -/
theorem componentAt_traceMonomials_sign (C C' : Finset (Root (n + 1) 2))
    (m : TraceCoefficient X k) :
    componentAt (traceMonomials X k e) C'
        ((blockTrace X (exteriorTwist k D)).sign (monomialAt (traceMonomials X k e) C m)) =
      if C' = C then (-1 : ℂ) ^ (p₀ + C.card) •
        (tensorObj (blockPullback X) (ratioObj n)).sign.rTensor _ m else 0 :=
  componentAt_tensorMonomials_sign (A := tensorObj (blockPullback X) (ratioObj n))
    (twistMonomials k e) (componentAt_twistMonomials_sign k hS) C C' m

/-- **The differential along the monomials.** -/
theorem componentAt_traceMonomials_diff (T : Finset (Root (n + 1) 2))
    (z : (framedStrands n).Point) (C C' : Finset (Root (n + 1) 2))
    (m : TraceCoefficient X k) :
    componentAt (traceMonomials X k e) C'
        ((blockTrace X (exteriorTwist k D)).diff T z (monomialAt (traceMonomials X k e) C m)) =
      crossingEntry e T z C C' • m + if C' = C then (-1 : ℂ) ^ ((1 + T.card) * C.card) •
        ((tensorObj (blockPullback X) (ratioObj n)).diff T z).rTensor _ m else 0 :=
  componentAt_tensorMonomials_diff (A := tensorObj (blockPullback X) (ratioObj n))
    (twistMonomials k e) (componentAt_twistMonomials_sign k hS)
    (componentAt_twistMonomials_diff k e T z C C') m

omit hS in
theorem strictMono_blockRoot : StrictMono (blockRoot n) := fun _ _ h =>
  Root.moveTo_strictMono 1 (Root.succ_strictMono h)

omit hS in
theorem map_blockRoot : Finset.univ.map (blockRoot n) = blockU n := by
  ext a
  simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_blockU]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨rfl, Fin.succ_ne_zero b.row⟩
  · exact fun h => eq_moveTo_succ_of_row_ne_zero h.1 h.2

omit hS in
theorem isBlockFree_iff_disjoint {C : Finset (Root (n + 1) 2)} :
    IsBlockFree (blockRoot n) C ↔ Disjoint C (blockU n) := by
  rw [← map_blockRoot, Finset.disjoint_right]
  simp

omit hS in
theorem firstColumn_crossingPoint (z : (framedStrands n).Point) :
    FirstColumn (transition (crossingPoint z)) :=
  z.2.1

omit hS in
theorem transition_crossingPoint_blockRoot (z : (framedStrands n).Point) (b : Root n 1) :
    transition (crossingPoint z) (blockRoot n b).col (blockRoot n b).row =
      (backRow b : (framedStrands n).Point → ℂ) z :=
  (backRow_apply b z).symm

omit hS in
theorem transition_crossingPoint_eq_zero {z : (framedStrands n).Point}
    (hz : z ∈ triangularStrands n) {a b : Fin (n + 1)} (h : b < a) :
    transition (crossingPoint z) a b = 0 :=
  hz a b h

omit hS in
/-- Only forms of the same degree come in. -/
theorem crossingEntry_eq_zero {T : Finset (Root (n + 1) 2)} {z : (framedStrands n).Point}
    {C C' : Finset (Root (n + 1) 2)}
    (h : ∀ U : Finset (Root (n + 1) 2), U.card = T.card →
      e.repr (D.diff U (crossingPoint z) (e C)) C' = 0) :
    crossingEntry e T z C C' = 0 :=
  Finset.sum_eq_zero fun U _ => by
    by_cases hc : Forms.reindexCoeff (crossingMap n).rootMap U T = 0
    · rw [hc, zero_mul]
    · rw [h U (Forms.eq_image_of_reindexCoeff_ne_zero _ hc).2.symm, mul_zero]

omit hS in
theorem crossingEntry_empty (z : (framedStrands n).Point) (C C' : Finset (Root (n + 1) 2)) :
    crossingEntry e ∅ z C C' = e.repr (D.diff ∅ (crossingPoint z) (e C)) C' := by
  rw [crossingEntry, Finset.sum_eq_single ∅ (fun U _ hU => ?_)
    fun h => absurd (Finset.mem_univ _) h,
    show Forms.reindexCoeff (crossingMap n).rootMap ∅ ∅ = 1 by
      simp [Forms.reindexCoeff, Forms.single_apply_self], one_mul]
  rw [Forms.reindexCoeff_eq_zero _ (Or.inr fun h => hU (Finset.card_eq_zero.1
    (by simpa using h.symm))), zero_mul]

variable (hi : i.val = 0)
include hi

omit hS hi in
/-- The contraction over the block. -/
theorem sum_blockRoot_eq {C C' : Finset (Root (n + 1) 2)} (f : Root (n + 1) 2 → ℂ) :
    (∑ b ∈ C ∩ blockU n, if C' = C.erase b then f b else 0) =
      ∑ b : Root n 1, if blockRoot n b ∈ C ∧ C' = C.erase (blockRoot n b) then
        f (blockRoot n b) else 0 := by
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.sum_filter, ← map_blockRoot,
    Finset.sum_map]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp_all

omit hS in
theorem notMem_crossingRoots_blockRoot (b : Root n 1) : blockRoot n b ∉ crossingRoots i :=
  (notMem_crossingRoots_iff hi).2
    (Or.inr (by rw [← map_blockRoot]; exact Finset.mem_map_of_mem _ (Finset.mem_univ b)))

omit hi in
/-- An entry of the differential under one root as a function on the points over the locus. -/
theorem crossingPoint_entry_mem (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) (r : Root (n + 1) 2)
    (C C' : Finset (Root (n + 1) 2)) :
    (fun z => e.repr (D.diff {r} (crossingPoint z) (e C)) C') ∈
      (framedStrands n).leftInvariants := by
  refine ⟨⟨_, (crossingMap n).regular _ (regularMaps_complex.1 (linearMap_comp_mem_regularMaps
    (e.coord C') (D.homogeneous.regular {r} (e C)))), rfl⟩, fun g z => ?_⟩
  have hleft := leftTrivial hS hχ₀
  have hp : crossingPoint (((g, 1, 1) : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2) • z) =
      strongIncl (GL (Fin (n + 1)) ℂ) (n + 1) 2 ((g, 1, 1) : StrongGroup _ _ 2) •
        crossingPoint z := by
    rw [strongIncl_left]
    exact ((crossingMap n).toFun_smul _ z.1).trans rfl
  have hw : monomialWeight (GL (Fin (n + 1)) ℂ) ({r} : Finset (Root (n + 1) 2))
      ((g, 1, 1) : StrongGroup _ _ 2) = 1 := by simp [monomialWeight, rootWeight]
  have h := D.homogeneous.equivariant ((g, 1, 1) : StrongGroup _ _ 2) {r} (crossingPoint z) (e C)
  rw [← hp, strongIncl_left, hleft, hleft, hw] at h
  simp [h]

/-- An entry into monomials with generators of the block vanishes where these are zero, by
exactness of the presentation. -/
theorem diff_single_eq_zero_of_triangular (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) (r : Root (n + 1) 2)
    {z : (framedStrands n).Point} (hz : z ∈ triangularStrands n)
    {C C' : Finset (Root (n + 1) 2)} (hC : Disjoint C (blockU n))
    (hC' : ¬Disjoint C' (blockU n))
    (hout : (C' \ crossingRoots i).card = (C \ crossingRoots i).card) :
    e.repr (D.diff {r} (crossingPoint z) (e C)) C' = 0 := by
  set B₀ := blockPart (blockRoot n) C' with hB₀
  set R := outsidePart (blockRoot n) C' with hR
  have hC'eq : B₀.map (blockRoot n) ∪ R.1 = C' := union_parts _ C'
  have hdis : ∀ B : Finset (Root n 1), Disjoint (B.map (blockRoot n)) R.1 := fun B =>
    Finset.disjoint_left.2 fun a ha ha' => by
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
      exact R.2 b ha'
  have hcard : ∀ B : Finset (Root n 1), ((B.map (blockRoot n) ∪ R.1) \ crossingRoots i).card =
      B.card + (R.1 \ crossingRoots i).card := fun B => by
    rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.2
      fun a ha haP => ?_), Finset.card_union_of_disjoint ((hdis B).mono_right Finset.sdiff_subset),
      Finset.card_map]
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 ha
    exact notMem_crossingRoots_blockRoot hi b haP
  have hpos : B₀.card ≠ 0 := fun h0 => hC' (by
    rw [← isBlockFree_iff_disjoint]
    intro b hb
    exact Finset.notMem_empty b (Finset.card_eq_zero.1 h0 ▸ Finset.mem_filter.2
      ⟨Finset.mem_univ b, hb⟩))
  let c : Finset (Root n 1) → (framedStrands n).leftInvariants := fun B =>
    if B.card = B₀.card then Forms.shuffle (B.map (blockRoot n)) R.1 •
      ⟨_, crossingPoint_entry_mem hS hχ₀ r C (B.map (blockRoot n) ∪ R.1)⟩ else 0
  have hcv : ∀ B w, B.card = B₀.card → (c B : (framedStrands n).Point → ℂ) w =
      Forms.shuffle (B.map (blockRoot n)) R.1 *
        e.repr (D.diff {r} (crossingPoint w) (e C)) (B.map (blockRoot n) ∪ R.1) := fun B w h => by
    simp [c, h]
  obtain ⟨y, -, hy⟩ := (isRelativePresentation_backRows n).exact B₀.card c
    (fun B hB => if_neg hB) (fun h0 => absurd h0 hpos) fun _ w _ B' hB' => by
    have hcyc := sum_diff_single_mul_transition_eq_zero hi hS (leftTrivial hS hχ₀)
      (firstColumn_crossingPoint w) r (C := B'.map (blockRoot n) ∪ R.1) hC (by
        rw [hcard, ← hout, ← hC'eq, hcard]
        omega)
    rw [KoszulForms.contraction_apply]
    have hs : (blockU n) \ (B'.map (blockRoot n) ∪ R.1) =
        (Finset.univ \ B').map (blockRoot n) := by
      ext a
      rw [← map_blockRoot]
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨⟨b, rfl⟩, hb⟩
        exact ⟨b, fun hb' => hb (Or.inl ⟨b, hb', rfl⟩), rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b, rfl⟩, fun h => h.elim
          (fun ⟨b', hb', he⟩ => hb ((blockRoot n).injective he ▸ hb')) (R.2 b)⟩
    rw [hs, Finset.sum_map] at hcyc
    refine (Finset.sum_congr rfl fun b hb => ?_).trans
      ((Finset.mul_sum _ _ (Forms.shuffle (B'.map (blockRoot n)) R.1)).symm.trans
        (by rw [hcyc, mul_zero]))
    have hbB := (Finset.mem_sdiff.1 hb).2
    rw [hcv _ w (by rw [Finset.card_insert_of_notMem hbB]; omega),
      ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, smul_eq_mul, ← shuffle_singleton,
      transition_crossingPoint_blockRoot, Finset.map_insert, Finset.insert_union,
      ← Forms.shuffle_map strictMono_blockRoot {b} B', Finset.map_singleton,
      Finset.insert_eq (blockRoot n b) (B'.map (blockRoot n)),
      Forms.shuffle_union_left (Finset.disjoint_singleton_left.2 fun h =>
        hbB ((Finset.mem_map' _).1 h)), Forms.shuffle_union_right _ (hdis B')]
    rw [show (insert (blockRoot n b) (B'.map (blockRoot n) ∪ R.1)) =
      {blockRoot n b} ∪ (B'.map (blockRoot n) ∪ R.1) from Finset.insert_eq _ _]
    ring
  have h := hy z trivial B₀ rfl
  rw [hcv B₀ z rfl, hC'eq, KoszulForms.contraction_apply, Finset.sum_eq_zero fun b _ => by
    simp [(isRelativePresentation_backRows n).vanishes b z hz]] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    (left_ne_zero_of_mul_eq_one (Forms.shuffle_mul_self _ _))

/-- **The hypotheses of the levels.** -/
theorem isMonomialLevels_traceMonomials (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) :
    IsMonomialLevels (S' := (framedStrands n).restrictSpace (triangularStrands n))
      (fun z : triangularStrands n => z.1) (traceMonomials X k e) (blockRoot n) (crossingRoots i)
      backRow where
  strictMono := strictMono_blockRoot
  notMem := notMem_crossingRoots_blockRoot hi
  equivariant _ _ := rfl
  regular a ha := ⟨a, ha, rfl⟩
  lift := by
    rintro a ⟨b, hb, rfl⟩
    exact ⟨b, hb, fun _ => rfl⟩
  vanishes b z := (isRelativePresentation_backRows n).vanishes b z.1 z.2
  rep h C C' hne m := by
    rw [componentAt_traceMonomials_rep X k hS h C C' m]
    by_cases hc : e.repr (D.rep (crossingHom n h) (e C)) C' = 0
    · rw [hc, zero_smul]
    · have hr := isRaise_of_coord_rep_ne_zero hi hS hc
      rcases hne with hne | ⟨hf, hf'⟩
      · exact absurd hr.sdiff_eq hne
      · exact absurd (isBlockFree_iff_disjoint.2
          (hr.disjoint_blockU hi (isBlockFree_iff_disjoint.1 hf))) hf'
  strong s C C' hne m := by
    rw [componentAt_traceMonomials_rep X k hS _ C C' m,
      show crossingHom n (strongIncl _ (n + 1) 2 s) = strongIncl _ (n + 1) 2
        ((crossingMap n).strongHom ((strandsInclusion n).strongHom s)) from rfl,
      hS.rep, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne,
      smul_zero, zero_smul]
  sign C C' hne m := by rw [componentAt_traceMonomials_sign X k hS C C' m, if_neg hne]
  lower T z C C' h m := by
    rw [componentAt_traceMonomials_diff X k hS T z C C' m,
      if_neg (fun hh => by subst hh; omega), add_zero, crossingEntry_eq_zero fun U hU => ?_,
      zero_smul]
    by_contra h0
    have hle := sdiff_add_card_le_of_diff_ne_zero hS h0
    rcases h with h | ⟨h, hT⟩
    · omega
    · have := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT)
      omega
  lead z C C' h m := by
    rw [componentAt_traceMonomials_diff X k hS ∅ z C C' m,
      if_neg (fun hh => by subst hh; omega), add_zero, crossingEntry_empty,
      diff_eq_sum_blockU hi hS (firstColumn_crossingPoint z) h,
      sum_blockRoot_eq]
    refine congrArg (· • m) (Finset.sum_congr rfl fun b _ => ?_)
    rw [transition_crossingPoint_blockRoot]
  stable T z C C' hf hf' hout m := by
    rw [isBlockFree_iff_disjoint] at hf hf'
    rw [componentAt_traceMonomials_diff X k hS T z.1 C C' m,
      if_neg (fun hh : C' = C => hf' (by rw [hh]; exact hf)), add_zero,
      crossingEntry_eq_zero fun U hU => ?_, zero_smul]
    rcases U.eq_empty_or_nonempty with rfl | hne
    · refine diff_empty_block_eq_zero hi hS (leftTrivial hS hχ₀) (mem_parabolicLocus.2
        fun a b h _ => transition_crossingPoint_eq_zero z.2 h) hf hf' hout
    · by_contra h0
      have hle := sdiff_add_card_le_of_diff_ne_zero hS h0
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.1
        (show U.card = 1 by have := hne.card_pos; omega)
      exact h0 (diff_single_eq_zero_of_triangular hS hi hχ₀ r z.2 hf hf' hout)

/-- **The factorisation of one level on the triangular points.** -/
def crossingLevelObj (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) (v : ℕ) :
    MixedFactorization ((framedStrands n).restrictSpace (triangularStrands n))
      (0 : ((framedStrands n).restrictSpace (triangularStrands n)).Point → ℂ) :=
  (isMonomialLevels_traceMonomials X k hS hi hχ₀).levelObj v

/-- **The homology is that of the one level which is not acyclic** in the weights next to `d`. -/
theorem nonempty_homology_crossingLevel (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1) {μ : Type} [Fintype μ]
    [LinearOrder μ] (φ : (framedStrands n).CoverFamily μ) {v₀ : ℕ}
    (d : ScaledTorus (n + 1) 2 × ℤˣ →* ℂˣ)
    (hac : ∀ v ≤ Fintype.card (Root (n + 1) 2), v ≠ v₀ → ∀ j : ℤ, Subsingleton
      (((crossingLevelObj X k hS hi hχ₀ v).cechModule
        (φ.along (fun z : triangularStrands n => z.1) (fun _ _ => rfl)
          fun a ha => ⟨a, ha, rfl⟩)).Homology Finset.univ
            (d * MatrixFactorization.degreeCharacter (n + 1) 2 (-1) ^ j))) :
    Nonempty (((blockTrace X (exteriorTwist k D)).cechModule φ).Homology Finset.univ d ≃ₗ[ℂ]
      ((crossingLevelObj X k hS hi hχ₀ v₀).cechModule
        (φ.along (fun z : triangularStrands n => z.1) (fun _ _ => rfl)
          fun a ha => ⟨a, ha, rfl⟩)).Homology Finset.univ d) :=
  (isMonomialLevels_traceMonomials X k hS hi hχ₀).nonempty_homology
    ((framedSection 0).restrict (strandsLocus n)) (isRelativePresentation_backRows n)
    (fun z => ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, fun ⟨z', hz'⟩ => hz' ▸ z'.2⟩) φ d hac

end OblomkovRozansky.Markov

end
