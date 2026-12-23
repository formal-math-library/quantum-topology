/-
The terms of the graded subspaces of a pair on cells, with one variable more.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.BlockShift
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.CellPair

/-!
# Graded subspaces of a pair on cells

When the lower ends of the bars have different contents, the killed vectors of a graded stable
subspace are spanned by the lower ends in it, so with one variable more its term is a sum over
sets of these ends, of terms on fewer cells.  When the upper ends have different contents, the
covectors killed by the transpose on the quotient are spanned by upper ends vanishing on the
subspace, and the term is a sum over sets of these.

## Main definitions

* `SkeinStructure.PlaneCurve.psiTerm`: the term with one variable more in the quotient only.

## Main results

* `SkeinStructure.PlaneCurve.shiftHom_omegaTerm`, `SkeinStructure.PlaneCurve.C_omegaTerm`.
* `SkeinStructure.PlaneCurve.setOf_single_mem_eq_image`,
  `SkeinStructure.PlaneCurve.setOf_le_ker_eq_image`.
-/

open Set Module
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve

open scoped Classical in
/-- The term of a subspace with one variable more in the quotient only. -/
def psiTerm {V : Type} [AddCommGroup V] [Module ℂ V] (a : End ℂ V) (U : Submodule ℂ V) :
    Polynomial (MvPolynomial ℕ ℤ) :=
  if h : U ≤ U.comap a then
    (-1) ^ finrank ℂ U * Polynomial.C (blockProd elementary (a.restrict h)) *
      shiftHom (blockProd (fun k => complete ℤ (k : ℤ)) (U.mapQ U a h))
  else 0

/-- The heights of vectors which span the killed vectors in every range of a nilpotent
operator. -/
theorem exists_heights {V : Type} [AddCommGroup V] [Module ℂ V] {r : End ℂ V}
    (hr : IsNilpotent r) {κ : Type*} {x : κ → V} (hne : ∀ i, x i ≠ 0) (hx : ∀ i, r (x i) = 0)
    (hspan : ∀ j v, r v = 0 → v ∈ LinearMap.range (r ^ j) →
      v ∈ Submodule.span ℂ (x '' {i | x i ∈ LinearMap.range (r ^ j)})) :
    ∃ ℓ : κ → ℕ, (∀ i, 0 < ℓ i) ∧ ∀ j, LinearMap.ker r ⊓ LinearMap.range (r ^ j) =
      Submodule.span ℂ (x '' {i | j < ℓ i}) := by
  classical
  have hex : ∀ i, ∃ j, x i ∉ LinearMap.range (r ^ j) := fun i => by
    obtain ⟨N, hN⟩ := hr
    exact ⟨N, by simp [hN, hne i]⟩
  have hanti : ∀ {m k : ℕ}, m ≤ k → LinearMap.range (r ^ k) ≤ LinearMap.range (r ^ m) := by
    rintro m k hmk _ ⟨v, rfl⟩
    exact ⟨(r ^ (k - m)) v, by rw [← End.mul_apply, ← pow_add, Nat.add_sub_cancel' hmk]⟩
  have hiff : ∀ i j, j < Nat.find (hex i) ↔ x i ∈ LinearMap.range (r ^ j) := fun i j =>
    ⟨fun h => not_not.1 (Nat.find_min (hex i) h), fun h => lt_of_not_ge fun hle =>
      Nat.find_spec (hex i) (hanti hle h)⟩
  refine ⟨fun i => Nat.find (hex i), fun i => (hiff i 0).2 ⟨x i, by simp⟩, fun j => ?_⟩
  simp only [hiff]
  refine le_antisymm (fun v hv => hspan j v hv.1 hv.2) (Submodule.span_le.2 ?_)
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨LinearMap.mem_ker.2 (hx i), hi⟩

variable {β : Type} [DecidableEq β] {K K' : Finset (β × ℤ)} (hK : K' ⊆ K)

omit [DecidableEq β] in
/-- The restriction reads the cell in the larger set. -/
theorem restrictCells_apply (v : K → ℂ) (q : K') : restrictCells hK v q = v ⟨q.1, hK q.2⟩ := rfl

/-- The extension is zero off the smaller set of cells. -/
theorem extendCells_apply (v : K' → ℂ) (q : K) :
    extendCells (K := K) v q = if h : q.1 ∈ K' then v ⟨q.1, h⟩ else 0 := by
  rw [extendCells, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The restriction undoes the extension. -/
theorem restrictCells_extendCells (v : K' → ℂ) :
    restrictCells hK (extendCells (K := K) v) = v := by
  funext q
  simp [restrictCells_apply, extendCells_apply]

include hK in
/-- Every vector on fewer cells is a restriction. -/
theorem restrictCells_surjective : Function.Surjective (restrictCells hK) := fun v =>
  ⟨_, restrictCells_extendCells hK v⟩

/-- A vector without the dropped cells is the extension of its restriction. -/
theorem extendCells_restrictCells {v : K → ℂ} (hv : ∀ q : K, q.1 ∉ K' → v q = 0) :
    extendCells (K := K) (restrictCells hK v) = v := by
  funext q
  rw [extendCells_apply]
  split_ifs with h
  · rfl
  · exact (hv q h).symm

/-- The part of a content of a vector with one cell of that content. -/
theorem contentProj_eq_single {v : K → ℂ} (q : K)
    (h : ∀ p : K, p.1.2 = q.1.2 → v p ≠ 0 → p = q) :
    contentProj K q.1.2 v = v q • Pi.single q 1 := by
  funext p
  rw [contentProj_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rcases eq_or_ne p q with rfl | hpq
  · simp
  · rw [if_neg hpq, mul_zero]
    split_ifs with hc
    · by_contra hne
      exact hpq (h p hc hne)
    · rfl

/-- The content moves along the powers of the operator. -/
theorem contentProj_shiftOp_pow (c : ℤ) (j : ℕ) (v : K → ℂ) :
    contentProj K c ((shiftOp K ^ j) v) = (shiftOp K ^ j) (contentProj K (c + j) v) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', End.mul_apply, contentProj_shiftOp, ih, End.mul_apply]
    congr 3
    push_cast
    ring_nf

/-- A killed vector lives on lower ends. -/
theorem mem_bottomCells_of_shiftOp_eq_zero {v : K → ℂ} (hv : shiftOp K v = 0) {q : K}
    (hq : v q ≠ 0) : q.1 ∈ bottomCells K := by
  refine Finset.mem_filter.2 ⟨q.2, fun h => hq ?_⟩
  have := congrFun hv ⟨_, h⟩
  rw [shiftOp_apply, dif_pos (by simp), Pi.zero_apply] at this
  refine Eq.trans (congrArg v ?_) this
  exact Subtype.ext (Prod.ext rfl (sub_add_cancel q.1.2 1).symm)

/-- Dropping free lower ends commutes with the operator. -/
theorem restrictCells_shiftOp (hS : K \ K' ⊆ bottomCells K) (v : K → ℂ) :
    restrictCells hK (shiftOp K v) = shiftOp K' (restrictCells hK v) := by
  funext q
  rw [restrictCells_apply, shiftOp_apply, shiftOp_apply]
  by_cases h : (q.1.1, q.1.2 + 1) ∈ K
  · by_cases h' : (q.1.1, q.1.2 + 1) ∈ K'
    · rw [dif_pos h, dif_pos h']
      rfl
    · have := (Finset.mem_filter.1 (hS (Finset.mem_sdiff.2 ⟨h, h'⟩))).2
      simp only [add_sub_cancel_right] at this
      exact absurd (hK q.2) this
  · rw [dif_neg h, dif_neg fun h' => h (hK h')]

include hK in
/-- Extension from fewer upper ends commutes with the operator. -/
theorem shiftOp_extendCells (hT : K \ K' ⊆ topCells K) (v : K' → ℂ) :
    shiftOp K (extendCells (K := K) v) = extendCells (K := K) (shiftOp K' v) := by
  funext q
  simp only [shiftOp_apply, extendCells_apply]
  by_cases hq : q.1 ∈ K'
  · rw [dif_pos hq]
    by_cases h : (q.1.1, q.1.2 + 1) ∈ K
    · rw [dif_pos h]
    · rw [dif_neg h, dif_neg fun h' => h (hK h')]
  · rw [dif_neg hq, dif_neg (Finset.mem_filter.1 (hT (Finset.mem_sdiff.2 ⟨q.2, hq⟩))).2]

/-- Dropping free lower ends keeps the covector. -/
theorem markDual_restrictCells (hS : ∀ p ∈ K \ K', p.2 ≠ 0) (v : K → ℂ) :
    markDual K' (restrictCells hK v) = markDual K v := by
  simp only [markDual_apply, restrictCells_apply]
  refine Finset.sum_bij_ne_zero (fun q _ _ => ⟨q.1, hK q.2⟩) (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ e => Subtype.ext (congrArg Subtype.val e :)) (fun p _ hp => ?_)
    fun _ _ _ => rfl
  have hc : p.1.2 = 0 := by
    by_contra hc
    exact hp (if_neg hc)
  have hp' : p.1 ∈ K' := by
    by_contra h
    exact hS p.1 (Finset.mem_sdiff.2 ⟨p.2, h⟩) hc
  exact ⟨⟨p.1, hp'⟩, Finset.mem_univ _, hp, rfl⟩

include hK in
/-- The covector on extensions. -/
theorem markDual_extendCells (v : K' → ℂ) :
    markDual K (extendCells (K := K) v) = markDual K' v := by
  simp only [markDual_apply, extendCells_apply]
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => ⟨q.1, hK q.2⟩) (fun _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ e => Subtype.ext (congrArg Subtype.val e :)) (fun p _ hp => ?_)
    fun q _ _ => by simp
  have hp' : p.1 ∈ K' := by
    by_contra h
    exact hp (by simp [h])
  exact ⟨⟨p.1, hp'⟩, Finset.mem_univ _, by simpa [hp'] using hp, rfl⟩

omit [DecidableEq β] in
/-- The restriction commutes with the parts of a content. -/
theorem restrictCells_contentProj (c : ℤ) (v : K → ℂ) :
    restrictCells hK (contentProj K c v) = contentProj K' c (restrictCells hK v) := by
  funext q
  simp [restrictCells_apply, contentProj_apply]

/-- The extension commutes with the parts of a content. -/
theorem contentProj_extendCells (c : ℤ) (v : K' → ℂ) :
    contentProj K c (extendCells (K := K) v) = extendCells (K := K) (contentProj K' c v) := by
  funext q
  simp only [contentProj_apply, extendCells_apply]
  split_ifs <;> rfl

/-- The subspaces with the dropped lower ends are the preimages of those on fewer cells. -/
theorem setOf_single_mem_eq_image (hS : K \ K' ⊆ freeBottoms K) :
    {U ∈ gradedCuts K | ∀ q : K, q.1 ∈ K \ K' → Pi.single q 1 ∈ U} =
      (fun W => W.comap (restrictCells hK)) '' gradedCuts K' := by
  have hS₁ : K \ K' ⊆ bottomCells K := hS.trans (Finset.filter_subset _ _)
  have hS₂ : ∀ p ∈ K \ K', p.2 ≠ 0 := fun p hp => (Finset.mem_filter.1 (hS hp)).2
  ext U
  constructor
  · rintro ⟨⟨hs, hk, hg⟩, hmem⟩
    refine ⟨U.map (restrictCells hK), ⟨?_, ?_, fun c => ?_⟩, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hs hv, restrictCells_shiftOp hK hS₁ v⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker, markDual_restrictCells hK hS₂]
      exact hk hv
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hg c hv, restrictCells_contentProj hK c v⟩
    · refine (Submodule.comap_map_eq _ _).trans (sup_eq_left.2 fun v hv => ?_)
      rw [pi_eq_sum_univ' v]
      refine U.sum_mem fun q _ => ?_
      by_cases hq : q.1 ∈ K'
      · have h0 : v q = 0 := congrFun (LinearMap.mem_ker.1 hv) ⟨q.1, hq⟩
        simp [h0]
      · exact U.smul_mem _ (hmem q (Finset.mem_sdiff.2 ⟨q.2, hq⟩))
  · rintro ⟨W, ⟨hs, hk, hg⟩, rfl⟩
    refine ⟨⟨fun v hv => ?_, fun v hv => ?_, fun c v hv => ?_⟩, fun q hq => ?_⟩
    · rw [Submodule.mem_comap, Submodule.mem_comap, restrictCells_shiftOp hK hS₁]
      exact hs hv
    · rw [LinearMap.mem_ker, ← markDual_restrictCells hK hS₂]
      exact hk hv
    · rw [Submodule.mem_comap, Submodule.mem_comap, restrictCells_contentProj]
      exact hg c hv
    · rw [Submodule.mem_comap]
      convert W.zero_mem
      funext p
      rw [restrictCells_apply, Pi.single_apply, if_neg]
      · rfl
      · rintro rfl
        exact (Finset.mem_sdiff.1 hq).2 p.2

include hK in
/-- The subspaces without the dropped upper ends are the extensions of those on fewer cells. -/
theorem setOf_le_ker_eq_image (hT : K \ K' ⊆ topCells K) :
    {U ∈ gradedCuts K | ∀ q : K, q.1 ∈ K \ K' → ∀ v ∈ U, v q = 0} =
      (fun W => W.map (extendCells (K := K))) '' gradedCuts K' := by
  ext U
  constructor
  · rintro ⟨⟨hs, hk, hg⟩, hmem⟩
    have hU : ∀ v ∈ U, extendCells (K := K) (restrictCells hK v) = v := fun v hv =>
      extendCells_restrictCells hK fun q hq => hmem q (Finset.mem_sdiff.2 ⟨q.2, hq⟩) v hv
    have hinv : ∀ {v : K → ℂ}, v ∈ U → ∀ w, extendCells (K := K) w = v →
        w = restrictCells hK v := by
      rintro v - w rfl
      rw [restrictCells_extendCells]
    refine ⟨U.map (restrictCells hK), ⟨?_, ?_, fun c => ?_⟩, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hs hv, (hinv (hs hv) _ (by rw [← shiftOp_extendCells hK hT, hU v hv])).symm⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker, ← markDual_extendCells hK, hU v hv]
      exact hk hv
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hg c hv, restrictCells_contentProj hK c v⟩
    · ext v
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => h ▸ (hU u hu).symm ▸ hu,
        fun hv => ⟨_, ⟨v, hv, rfl⟩, hU v hv⟩⟩
  · rintro ⟨W, ⟨hs, hk, hg⟩, rfl⟩
    refine ⟨⟨?_, ?_, fun c => ?_⟩, fun q hq => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hs hw, (shiftOp_extendCells hK hT w).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [LinearMap.mem_ker, markDual_extendCells hK]
      exact hk hw
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hg c hw, (contentProj_extendCells c w).symm⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [extendCells_apply, dif_neg (Finset.mem_sdiff.1 hq).2]

variable {U : Submodule ℂ (K → ℂ)}

/-- The killed vectors of a graded stable subspace in the ranges of the operator are spanned by
free lower ends in it. -/
theorem exists_heights_bottom (hbot : Set.InjOn Prod.snd (bottomCells K : Set (β × ℤ)))
    (hs : U ≤ U.comap (shiftOp K)) (hk : U ≤ LinearMap.ker (markDual K))
    (hg : ∀ c, U ≤ U.comap (contentProj K c)) :
    ∃ ℓ : {q : K // q.1 ∈ freeBottoms K ∧ Pi.single q 1 ∈ U} → ℕ, (∀ i, 0 < ℓ i) ∧ ∀ j,
      LinearMap.ker ((shiftOp K).restrict hs) ⊓ LinearMap.range ((shiftOp K).restrict hs ^ j) =
        Submodule.span ℂ ((fun i : {q : K // q.1 ∈ freeBottoms K ∧ Pi.single q 1 ∈ U} =>
          (⟨Pi.single i.1 1, i.2.2⟩ : U)) '' {i | j < ℓ i}) := by
  classical
  set r := (shiftOp K).restrict hs
  have hrpow : ∀ (j : ℕ) (u : U), (((r ^ j) u : U) : K → ℂ) = (shiftOp K ^ j) u := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro u; rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← ih]; rfl
  let κ := {q : K // q.1 ∈ freeBottoms K ∧ Pi.single q 1 ∈ U}
  let x : κ → U := fun i => ⟨Pi.single i.1 1, i.2.2⟩
  have hbotx : ∀ i, r (x i) = 0 := fun i => Subtype.ext (by
    have := (Finset.mem_filter.1 (Finset.mem_filter.1 i.2.1).1).2
    show shiftOp K (Pi.single i.1 1) = 0
    rw [shiftOp_single, dif_neg this])
  have hr : IsNilpotent r := Module.End.isNilpotent.restrict (p := U) hs (isNilpotent_shiftOp K)
  exact exists_heights hr (fun i h => one_ne_zero (α := ℂ) (by
    simpa [x] using congrFun (congrArg Subtype.val h) i.1)) hbotx fun j v hv hvr => by
    obtain ⟨u, rfl⟩ := hvr
    set w : K → ℂ := (((r ^ j) u : U) : K → ℂ) with hw
    have hv' : shiftOp K w = 0 := congrArg Subtype.val hv
    have hcomp : ∀ q : K, w q ≠ 0 → contentProj K q.1.2 w = w q • Pi.single q 1 := fun q hq =>
      contentProj_eq_single q fun p hc hp =>
        Subtype.ext (hbot (mem_bottomCells_of_shiftOp_eq_zero hv' hp)
          (mem_bottomCells_of_shiftOp_eq_zero hv' hq) hc)
    have hmem : ∀ q : K, w q ≠ 0 → Pi.single q 1 ∈ U := fun q hq => by
      rw [← inv_smul_smul₀ hq (Pi.single q (1 : ℂ) : K → ℂ), ← hcomp q hq]
      exact U.smul_mem _ (hg _ ((r ^ j) u).2)
    have hfree : ∀ q : K, w q ≠ 0 → q.1 ∈ freeBottoms K := fun q hq => Finset.mem_filter.2
      ⟨mem_bottomCells_of_shiftOp_eq_zero hv' hq, fun h0 => one_ne_zero (α := ℂ) (by
        have := LinearMap.mem_ker.1 (hk (hmem q hq))
        rwa [markDual_single, if_pos h0] at this)⟩
    have hsum : (r ^ j) u = ∑ i : κ, w i.1 • x i := by
      apply Subtype.ext
      funext p
      simp only [Submodule.coe_sum, Submodule.coe_smul, x, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      show w p = _
      by_cases hp : w p = 0
      · rw [hp, Finset.sum_eq_zero fun i _ => ?_]
        split_ifs with h
        · rw [← h, hp]
        · rfl
      · rw [Finset.sum_eq_single ⟨p, hfree p hp, hmem p hp⟩ (fun i _ hi => if_neg fun e =>
          hi (Subtype.ext e.symm)) fun h => absurd (Finset.mem_univ _) h, if_pos rfl]
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hq : w i.1 = 0
    · simp [hq]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
    refine ⟨(w i.1)⁻¹ • ⟨contentProj K (i.1.1.2 + j) u, hg _ u.2⟩, Subtype.ext ?_⟩
    rw [map_smul, Submodule.coe_smul, hrpow]
    show _ • (shiftOp K ^ j) (contentProj K (i.1.1.2 + j) u) = (Pi.single i.1 (1 : ℂ) : K → ℂ)
    rw [← contentProj_shiftOp_pow, ← hrpow, ← hw, hcomp i.1 hq, inv_smul_smul₀ hq]

open scoped Classical in
/-- **With one variable more the term is a sum over sets of lower ends.** -/
theorem shiftHom_omegaTerm (hbot : Set.InjOn Prod.snd (bottomCells K : Set (β × ℤ)))
    (hU : U ∈ gradedCuts K) :
    shiftHom (omegaTerm (shiftOp K) U) = ∑ S ∈ (freeBottoms K).powerset,
      if ∀ q : K, q.1 ∈ S → Pi.single q 1 ∈ U then (-Polynomial.X) ^ S.card *
        psiTerm (shiftOp (K \ S)) (U.map (restrictCells (Finset.sdiff_subset (t := S))))
      else 0 := by
  obtain ⟨hs, hk, hg⟩ := hU
  set r := (shiftOp K).restrict hs
  let κ := {q : K // q.1 ∈ freeBottoms K ∧ Pi.single q 1 ∈ U}
  let x : κ → U := fun i => ⟨Pi.single i.1 1, i.2.2⟩
  have hx : LinearIndependent ℂ x := LinearIndependent.of_comp U.subtype
    ((Pi.basisFun ℂ K).linearIndependent.comp (fun i : κ => i.1) Subtype.val_injective |>
      fun h => by simpa [x, Function.comp_def, Pi.basisFun_apply] using h)
  have hr : IsNilpotent r := Module.End.isNilpotent.restrict (p := U) hs (isNilpotent_shiftOp K)
  obtain ⟨ℓ, hpos, had⟩ := exists_heights_bottom hbot hs hk hg
  let emb : κ ↪ β × ℤ := ⟨fun i => i.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  rw [omegaTerm, dif_pos hs, map_mul, map_mul, map_pow, map_neg, map_one,
    shiftHom_blockProd_elementary hr hx ℓ had hpos, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => s.map emb) (fun s _ => Finset.mem_filter.2 ⟨?_, ?_⟩)
    (fun s _ s' _ h => Finset.map_injective emb h) (fun S hS => ?_) fun s _ => ?_
  · rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    exact i.2.1
  · intro q hq
    obtain ⟨i, -, h⟩ := Finset.mem_map.1 hq
    rw [← show i.1 = q from Subtype.ext h]
    exact i.2.2
  · rw [Finset.mem_filter, Finset.mem_powerset] at hS
    refine ⟨Finset.univ.filter fun i : κ => emb i ∈ S, Finset.mem_univ _, ?_⟩
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hp => ?_⟩
    have hpK : p ∈ K := (Finset.mem_filter.1 (Finset.mem_filter.1 (hS.1 hp)).1).1
    exact ⟨⟨⟨p, hpK⟩, hS.1 hp, hS.2 ⟨p, hpK⟩ hp⟩, hp, rfl⟩
  set S := s.map emb with hSdef
  set π := restrictCells (Finset.sdiff_subset (s := K) (t := S))
  have hKS : K \ (K \ S) ⊆ bottomCells K := fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (show p ∈ S by
      by_contra h
      exact (Finset.mem_sdiff.1 hp).2 (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hp).1, h⟩))
    exact (Finset.mem_filter.1 i.2.1).1
  have hsW : U.map π ≤ (U.map π).comap (shiftOp (K \ S)) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hs hv, restrictCells_shiftOp Finset.sdiff_subset hKS v⟩
  let φ : U →ₗ[ℂ] U.map π := π.submoduleMap U
  have hker : LinearMap.ker π ≤ U := fun v hv => by
    rw [pi_eq_sum_univ' v]
    refine U.sum_mem fun q _ => ?_
    by_cases hq : q.1 ∈ S
    · obtain ⟨i, -, h⟩ := Finset.mem_map.1 hq
      rw [← show i.1 = q from Subtype.ext h]
      exact U.smul_mem _ i.2.2
    · have h0 : v q = 0 := congrFun (LinearMap.mem_ker.1 hv) ⟨q.1, Finset.mem_sdiff.2 ⟨q.2, hq⟩⟩
      simp [h0]
  have hspan : Submodule.span ℂ (x '' (s : Set κ)) = LinearMap.ker φ := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
    · rintro _ ⟨i, hi, rfl⟩
      refine Subtype.ext (funext fun p => ?_)
      show (Pi.single i.1 1 : K → ℂ) ⟨p.1, _⟩ = 0
      rw [Pi.single_apply, if_neg]
      intro h
      exact (Finset.mem_sdiff.1 p.2).2 (Finset.mem_map.2 ⟨i, hi, (congrArg Subtype.val h).symm⟩)
    · have hv0 : ∀ q : K, q.1 ∉ S → (v : K → ℂ) q = 0 := fun q hq =>
        congrFun (congrArg Subtype.val (LinearMap.mem_ker.1 hv))
          (⟨q.1, Finset.mem_sdiff.2 ⟨q.2, hq⟩⟩ : (K \ S : Finset _))
      have hsum : v = ∑ i ∈ s, (v : K → ℂ) i.1 • x i := by
        apply Subtype.ext
        funext q
        simp only [Submodule.coe_sum, Submodule.coe_smul, x, Finset.sum_apply, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hq : q.1 ∈ S
        · obtain ⟨i, hi, h⟩ := Finset.mem_map.1 hq
          have hiq : i.1 = q := Subtype.ext h
          rw [Finset.sum_eq_single i (fun k _ hk => if_neg fun e =>
            hk (Subtype.ext (e.symm.trans hiq.symm))) fun h' => absurd hi h', if_pos hiq.symm, hiq]
        · rw [hv0 q hq, Finset.sum_eq_zero]
          intro i hi
          rw [if_neg]
          rintro rfl
          exact hq (Finset.mem_map.2 ⟨i, hi, rfl⟩)
      rw [hsum]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, hi, rfl⟩)
  let e : (U ⧸ Submodule.span ℂ (x '' (s : Set κ))) ≃ₗ[ℂ] U.map π :=
    (Submodule.quotEquivOfEq _ _ hspan).trans
      (φ.quotKerEquivOfSurjective (π.submoduleMap_surjective U))
  have hcomap : (U.map π).comap π = U :=
    (Submodule.comap_map_eq _ _).trans (sup_eq_left.2 hker)
  let e' : ((K → ℂ) ⧸ U) ≃ₗ[ℂ] (((K \ S : Finset _) → ℂ) ⧸ U.map π) :=
    LinearEquiv.ofBijective (U.mapQ (U.map π) π hcomap.ge)
      ⟨LinearMap.ker_eq_bot.1 (by rw [Submodule.mapQ, Submodule.ker_liftQ, LinearMap.ker_comp,
          Submodule.ker_mkQ, hcomap, Submodule.mkQ_map_self]),
        fun z => by
          obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
          obtain ⟨v, rfl⟩ := restrictCells_surjective (Finset.sdiff_subset (t := S)) w
          exact ⟨Submodule.Quotient.mk v, rfl⟩⟩
  have hdim : finrank ℂ U = finrank ℂ (U.map π) + s.card := by
    rw [← e.finrank_eq, ← finrank_span_image hx s, Submodule.finrank_quotient_add_finrank]
  rw [psiTerm, dif_pos hsW,
    blockProd_of_linearEquiv elementary e (a := Submodule.mapQ _ _ r
      (span_image_le_comap ℓ had hpos s)) fun z => by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
        exact Subtype.ext (restrictCells_shiftOp Finset.sdiff_subset hKS (v : K → ℂ)),
    blockProd_of_linearEquiv (fun k => complete ℤ (k : ℤ)) e' (a := U.mapQ U (shiftOp K) hs)
      fun z => by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
        exact congrArg (U.map π).mkQ (restrictCells_shiftOp Finset.sdiff_subset hKS v),
    hdim, show S.card = s.card from Finset.card_map emb, pow_add,
    neg_pow (Polynomial.X : Polynomial (MvPolynomial ℕ ℤ))]
  ring

/-- The covectors killed by the transpose on the quotient by a graded stable subspace are in its
ranges spanned by upper ends vanishing on it. -/
theorem exists_heights_top (htop : Set.InjOn Prod.snd (topCells K : Set (β × ℤ)))
    (hs : U ≤ U.comap (shiftOp K)) (hg : ∀ c, U ≤ U.comap (contentProj K c)) :
    ∃ ℓ : {q : K // q.1 ∈ topCells K ∧ ∀ v ∈ U, v q = 0} → ℕ, (∀ i, 0 < ℓ i) ∧ ∀ j,
      LinearMap.ker (U.mapQ U (shiftOp K) hs).dualMap ⊓ LinearMap.range
          (((U.mapQ U (shiftOp K) hs).dualMap : End ℂ (Dual ℂ ((K → ℂ) ⧸ U))) ^ j) =
        Submodule.span ℂ ((fun i : {q : K // q.1 ∈ topCells K ∧ ∀ v ∈ U, v q = 0} =>
          U.liftQ (LinearMap.proj i.1 : (K → ℂ) →ₗ[ℂ] ℂ) fun v hv => i.2.2 v hv) ''
            {i | j < ℓ i}) := by
  classical
  set r := U.mapQ U (shiftOp K) hs
  have hrpow : ∀ (j : ℕ) (v : K → ℂ), (r ^ j) (U.mkQ v) = U.mkQ ((shiftOp K ^ j) v) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro v; rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ih]; rfl
  have hr : IsNilpotent r := by
    obtain ⟨N, hN⟩ := isNilpotent_shiftOp K
    exact ⟨N, LinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := U.mkQ_surjective z
      rw [hrpow, hN]
      exact map_zero _⟩
  let κ := {q : K // q.1 ∈ topCells K ∧ ∀ v ∈ U, v q = 0}
  let y : κ → Dual ℂ ((K → ℂ) ⧸ U) := fun i =>
    U.liftQ (LinearMap.proj i.1) fun v hv => i.2.2 v hv
  exact exists_heights (isNilpotent_dualMap hr) (fun i h => one_ne_zero (α := ℂ) (by
      have := LinearMap.congr_fun h (U.mkQ (Pi.single i.1 1))
      change (Pi.single i.1 1 : K → ℂ) i.1 = 0 at this
      rwa [Pi.single_eq_same] at this))
    (fun i => LinearMap.ext fun z => by
      obtain ⟨v, rfl⟩ := U.mkQ_surjective z
      show shiftOp K v i.1 = 0
      rw [shiftOp_apply, dif_neg (Finset.mem_filter.1 i.2.1).2]) fun j φ hφ hφr => by
    obtain ⟨ψ, rfl⟩ := hφr
    rw [dualMap_pow] at hφ ⊢
    set φ' : Dual ℂ (K → ℂ) := ((r ^ j).dualMap ψ) ∘ₗ U.mkQ with hφ'
    have hlow : ∀ q : K, q.1 ∉ topCells K → φ' (Pi.single q 1) = 0 := fun q hq => by
      have habove : (q.1.1, q.1.2 + 1) ∈ K := by
        by_contra h
        exact hq (Finset.mem_filter.2 ⟨q.2, h⟩)
      have : Pi.single q 1 = shiftOp K (Pi.single (⟨_, habove⟩ : K) 1) := by
        rw [shiftOp_single, dif_pos (by simp)]
        simp
      rw [this]
      exact LinearMap.congr_fun hφ (U.mkQ (Pi.single ⟨_, habove⟩ 1))
    have hcomp : ∀ q : K, q.1 ∈ topCells K → ∀ v,
        φ' (contentProj K q.1.2 v) = v q * φ' (Pi.single q 1) := fun q hq v => by
      rw [pi_eq_sum_univ' (contentProj K q.1.2 v), map_sum, Finset.sum_eq_single q]
      · rw [map_smul, contentProj_apply, if_pos rfl, smul_eq_mul]
      · intro p _ hpq
        by_cases hc : p.1.2 = q.1.2
        · have hp : p.1 ∉ topCells K := fun h => hpq (Subtype.ext (htop h hq hc))
          rw [map_smul, hlow p hp, smul_zero]
        · simp [contentProj_apply, hc]
      · simp
    have hkill : ∀ q : K, q.1 ∈ topCells K → φ' (Pi.single q 1) ≠ 0 → ∀ v ∈ U, v q = 0 :=
      fun q hq h0 v hv => (mul_eq_zero.1 ((hcomp q hq v).symm.trans (by
        show _ = (0 : ℂ)
        rw [hφ', LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero U (x := contentProj K q.1.2 v)).2 (hg _ hv),
          map_zero]))).resolve_right h0
    have hsum : (r ^ j).dualMap ψ = ∑ i : κ, φ' (Pi.single i.1 1) • y i := by
      refine LinearMap.ext fun z => ?_
      obtain ⟨v, rfl⟩ := U.mkQ_surjective z
      show φ' v = _
      rw [LinearMap.sum_apply, pi_eq_sum_univ' v, map_sum]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [← pi_eq_sum_univ' v]
      symm
      refine Finset.sum_bij_ne_zero (fun (i : κ) _ _ => i.1) (fun _ _ _ => Finset.mem_univ _)
        (fun _ _ _ _ _ _ e => Subtype.ext e) (fun q _ hq => ?_) fun i _ _ => mul_comm _ _
      have hne : φ' (Pi.single q 1) ≠ 0 := right_ne_zero_of_mul hq
      have hqt : q.1 ∈ topCells K := by_contra fun h => hne (hlow q h)
      exact ⟨⟨q, hqt, hkill q hqt hne⟩, Finset.mem_univ _, by rwa [mul_comm] at hq, rfl⟩
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hc : φ' (Pi.single i.1 1) = 0
    · simp [hc]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
    refine ⟨(φ' (Pi.single i.1 1))⁻¹ • (ψ ∘ₗ U.mapQ U (contentProj K (i.1.1.2 - j)) (hg _)), ?_⟩
    refine LinearMap.ext fun z => ?_
    obtain ⟨v, rfl⟩ := U.mkQ_surjective z
    rw [map_smul]
    show _ * ψ (U.mapQ U _ (hg _) ((r ^ j) (U.mkQ v))) = v i.1
    rw [hrpow, Submodule.mkQ_apply, Submodule.mapQ_apply, contentProj_shiftOp_pow,
      sub_add_cancel, ← Submodule.mkQ_apply, ← hrpow]
    show _ * φ' (contentProj K i.1.1.2 v) = _
    rw [hcomp i.1 i.2.1, mul_comm, mul_assoc, mul_inv_cancel₀ hc, mul_one]

open scoped Classical in
/-- **The term is a sum over sets of upper ends, of terms with one variable more.** -/
theorem C_omegaTerm (htop : Set.InjOn Prod.snd (topCells K : Set (β × ℤ)))
    (hU : U ∈ gradedCuts K) :
    Polynomial.C (omegaTerm (shiftOp K) U) = ∑ T ∈ (topCells K).powerset,
      if ∀ q : K, q.1 ∈ T → ∀ v ∈ U, v q = 0 then (-Polynomial.X) ^ T.card *
        psiTerm (shiftOp (K \ T)) (U.map (restrictCells (Finset.sdiff_subset (t := T))))
      else 0 := by
  obtain ⟨hs, -, hg⟩ := hU
  set r := U.mapQ U (shiftOp K) hs
  have hr : IsNilpotent r := by
    obtain ⟨N, hN⟩ := isNilpotent_shiftOp K
    refine ⟨N, ?_⟩
    rw [← Submodule.mapQ_pow U hs N]
    ext v
    simp [hN]
  let κ := {q : K // q.1 ∈ topCells K ∧ ∀ v ∈ U, v q = 0}
  let y : κ → Dual ℂ ((K → ℂ) ⧸ U) := fun i =>
    U.liftQ (LinearMap.proj i.1) fun v hv => i.2.2 v hv
  have hy : LinearIndependent ℂ y := Fintype.linearIndependent_iff.2 fun c hc i => by
    have := LinearMap.congr_fun hc (U.mkQ (Pi.single i.1 1))
    rw [LinearMap.sum_apply] at this
    change ∑ k : κ, c k * (Pi.single i.1 1 : K → ℂ) k.1 = 0 at this
    rw [Finset.sum_eq_single i (fun k _ hk => by
      rw [Pi.single_eq_of_ne fun e => hk (Subtype.ext e), mul_zero]) (by simp)] at this
    simpa using this
  obtain ⟨ℓ, hpos, hay⟩ := exists_heights_top htop hs hg
  let emb : κ ↪ β × ℤ := ⟨fun i => i.1.1, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
  rw [omegaTerm, dif_pos hs, map_mul, map_mul, map_pow, map_neg, map_one,
    C_blockProd_complete hr ℓ hpos hy hay, Finset.mul_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => t.map emb) (fun t _ => Finset.mem_filter.2 ⟨?_, ?_⟩)
    (fun t _ t' _ h => Finset.map_injective emb h) (fun T hT => ?_) fun t _ => ?_
  · rw [Finset.mem_powerset]
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
    exact i.2.1
  · intro q hq
    obtain ⟨i, -, h⟩ := Finset.mem_map.1 hq
    rw [← show i.1 = q from Subtype.ext h]
    exact i.2.2
  · rw [Finset.mem_filter, Finset.mem_powerset] at hT
    refine ⟨Finset.univ.filter fun i : κ => emb i ∈ T, Finset.mem_univ _, ?_⟩
    ext p
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi, h⟩ => h ▸ hi, fun hp => ?_⟩
    have hpK : p ∈ K := (Finset.mem_filter.1 (hT.1 hp)).1
    exact ⟨⟨⟨p, hpK⟩, hT.1 hp, hT.2 ⟨p, hpK⟩ hp⟩, hp, rfl⟩
  set T := t.map emb with hTdef
  set π := restrictCells (Finset.sdiff_subset (s := K) (t := T))
  set ι' := extendCells (K := K) (K' := K \ T)
  have hKT : K \ (K \ T) ⊆ topCells K := fun p hp => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 (show p ∈ T by
      by_contra h
      exact (Finset.mem_sdiff.1 hp).2 (Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hp).1, h⟩))
    exact i.2.1
  have hU0 : ∀ q : K, q.1 ∈ T → ∀ v ∈ U, v q = 0 := fun q hq => by
    obtain ⟨i, -, h⟩ := Finset.mem_map.1 hq
    rw [← show i.1 = q from Subtype.ext h]
    exact i.2.2
  have hfix : ∀ v : K → ℂ, (∀ q : K, q.1 ∈ T → v q = 0) → ι' (π v) = v := fun v hv =>
    extendCells_restrictCells _ fun q hq => hv q (by
      by_contra h
      exact hq (Finset.mem_sdiff.2 ⟨q.2, h⟩))
  have hret : ∀ w, π (ι' w) = w := fun w => restrictCells_extendCells _ w
  have hUfix : ∀ v ∈ U, ι' (π v) = v := fun v hv => hfix v fun q hq => hU0 q hq v hv
  have hπ : ∀ v ∈ U, π (shiftOp K v) = shiftOp (K \ T) (π v) := fun v hv => by
    conv_lhs => rw [← hUfix v hv, shiftOp_extendCells Finset.sdiff_subset hKT, hret]
  have hsW : U.map π ≤ (U.map π).comap (shiftOp (K \ T)) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, hs hv, hπ v hv⟩
  let e : U ≃ₗ[ℂ] U.map π := LinearEquiv.ofBijective (π.submoduleMap U)
    ⟨fun v v' h => Subtype.ext (by
      rw [← hUfix v v.2, ← hUfix v' v'.2]
      exact congrArg (fun w : U.map π => ι' w) h), π.submoduleMap_surjective U⟩
  set M := (Submodule.span ℂ (y '' (t : Set κ))).dualCoannihilator
  let f : (((K \ T : Finset _) → ℂ)) →ₗ[ℂ] M :=
    (U.mkQ ∘ₗ ι').codRestrict M fun w => (Submodule.mem_dualCoannihilator _).2 fun φ hφ => by
      induction hφ using Submodule.span_induction with
      | mem φ h =>
        obtain ⟨i, hi, rfl⟩ := h
        show ι' w i.1 = 0
        rw [extendCells_apply, dif_neg]
        exact fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_map.2 ⟨i, hi, rfl⟩)
      | zero => rfl
      | add φ φ' _ _ h h' => rw [LinearMap.add_apply, h, h', add_zero]
      | smul c φ _ h => rw [LinearMap.smul_apply, h, smul_zero]
  have hkerf : LinearMap.ker f = U.map π := by
    ext w
    rw [LinearMap.mem_ker, ← Subtype.coe_inj, ZeroMemClass.coe_zero]
    show U.mkQ (ι' w) = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun h => ⟨_, h, hret w⟩, fun ⟨v, hv, h⟩ => h ▸ (hUfix v hv).symm ▸ hv⟩
  have hsurj : Function.Surjective f := fun ⟨z, hz⟩ => by
    obtain ⟨v, rfl⟩ := U.mkQ_surjective z
    refine ⟨π v, Subtype.ext (congrArg U.mkQ (hfix v fun q hq => ?_))⟩
    obtain ⟨i, hi, h⟩ := Finset.mem_map.1 hq
    rw [← show i.1 = q from Subtype.ext h]
    exact (Submodule.mem_dualCoannihilator _).1 hz (y i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  let e' : (((K \ T : Finset _) → ℂ) ⧸ U.map π) ≃ₗ[ℂ] M :=
    (Submodule.quotEquivOfEq _ _ hkerf.symm).trans (f.quotKerEquivOfSurjective hsurj)
  rw [psiTerm, dif_pos hsW, ← e.finrank_eq,
    blockProd_of_linearEquiv elementary e (a := (shiftOp K).restrict hs)
      (a' := (shiftOp (K \ T)).restrict hsW) fun v => Subtype.ext (hπ _ v.2),
    ← blockProd_of_linearEquiv (fun k => complete ℤ (k : ℤ)) e'
      (a := (U.map π).mapQ _ (shiftOp (K \ T)) hsW)
      (a' := r.restrict (coannihilator_le_comap ℓ hpos hay t)) fun z => by
        obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
        exact Subtype.ext (congrArg U.mkQ (shiftOp_extendCells Finset.sdiff_subset hKT w).symm),
    show T.card = t.card from Finset.card_map emb]
  ring

end SkeinStructure.PlaneCurve

end
