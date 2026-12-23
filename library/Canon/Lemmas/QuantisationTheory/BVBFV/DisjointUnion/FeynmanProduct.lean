/-
The graph sums of a disjoint union are products.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Closure
import Canon.Lemmas.FieldTheoryResults.BVBFV.StateFormal
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.QuantisationTheory.BVBFV.UnionParts
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.PieceCoefficient
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion.SeparatedLists

/-!
# The sum over graphs on a disjoint union

On variables of the first piece followed by variables of the second the sum over graphs is the
product of the sums of the pieces, and every variable is a sum of variables of the pieces, so the
sum over graphs of the union is the graded product of those of the pieces.

## Main definitions

* `QuantisationTheory.BVBFV.Union.appendSplit`: the splitting of a concatenation.
* `QuantisationTheory.BVBFV.Union.leftMap`, `QuantisationTheory.BVBFV.Union.rightMap`: the
  restrictions to the pieces.

## Main results

* `QuantisationTheory.BVBFV.Union.feynmanState_union`: **the sum over graphs is the product.**

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV.ProductValue

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

/-- A concatenation split into its two parts. -/
def appendSplit {W : GradedSpace} (l₁ l₂ : List W.Point) : ListSplit l₂ l₁ (l₁ ++ l₂) where
  inner :=
    { position := fun j => ⟨l₁.length + j.1, by rw [List.length_append]; omega⟩
      strictMono := fun a b h => Fin.lt_def.2 (by
        have := Fin.lt_def.1 h
        simp only
        omega)
      get_position := fun a => by simp [List.getElem_append_right] }
  outer :=
    { position := fun i => ⟨i.1, by rw [List.length_append]; omega⟩
      strictMono := fun a b h => h
      get_position := fun a => by simp [List.getElem_append_left] }
  bijective := by
    refine ⟨Function.Injective.sumElim (fun a b h => ?_) (fun a b h => ?_) fun a b h => ?_,
      fun y => ?_⟩
    · simp only [Fin.ext_iff] at h ⊢
      omega
    · simpa [Fin.ext_iff] using h
    · simp only [Fin.ext_iff] at h
      omega
    · by_cases hy : y.1 < l₁.length
      · exact ⟨Sum.inr ⟨y.1, hy⟩, rfl⟩
      · have hlen : y.1 < l₁.length + l₂.length := y.2.trans_eq List.length_append
        exact ⟨Sum.inl ⟨y.1 - l₁.length, by omega⟩, Fin.ext (by simp; omega)⟩

/-- The binomial sum over the parts of a finite set. -/
theorem inv_factorial_smul_sum_finset {A : Type*} [CommRing A] [Algebra ℂ A] (K : ℕ)
    (F₁ F₂ : ℕ → A) :
    (K.factorial : ℂ)⁻¹ • ∑ s : Finset (Fin K), F₁ sᶜ.card * F₂ s.card =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
        ((p.1.factorial : ℂ)⁻¹ • F₁ p.1) * ((p.2.factorial : ℂ)⁻¹ • F₂ p.2) := by
  simp only [Finset.card_compl, Fintype.card_fin]
  rw [← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun a => F₁ (K - a) * F₂ a), Finset.card_univ,
    Fintype.card_fin, Finset.smul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : a ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  rw [show K + 1 - 1 - a = K - a by omega, show K - (K - a) = a by omega, smul_mul_smul_comm,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  rw [Nat.choose_symm ha', Nat.cast_choose ℂ ha']
  field_simp [Nat.factorial_ne_zero]

variable {n : ℕ} {ι : Type} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  [IsEmpty G.S] {W₁ : ResidualSpace P₁} {W₂ : ResidualSpace P₂} {W : ResidualSpace P}
  {r : W.Res ≃ W₁.Res ⊕ W₂.Res} (hW : IsUnionSpace G W₁ W₂ W r)

include hW in
omit [IsEmpty G.S] in
/-- A coordinate over the first piece keeps its degree. -/
theorem deg_left : ∀ s s', (r s).getLeft? = some s' → W₁.deg s' = W.deg s := fun s s' h => by
  rw [hW.2.1 s, Sum.getLeft?_eq_some_iff.1 h, Sum.elim_inl]

include hW in
omit [IsEmpty G.S] in
/-- A coordinate over the second piece keeps its degree. -/
theorem deg_right : ∀ s s', (r s).getRight? = some s' → W₂.deg s' = W.deg s := fun s s' h => by
  rw [hW.2.1 s, Sum.getRight?_eq_some_iff.1 h, Sum.elim_inr]

variable (ι) in
/-- The restriction to the first piece. -/
abbrev leftMap : GradedMap (compositeSpace n P.N ι W.Res P.aPart W.deg)
    (compositeSpace n P₁.N ι W₁.Res P₁.aPart W₁.deg) 0 :=
  restrictionParts (boundaryLeft G) (contMDiff_boundaryLeft G) (aPart_left G)
    (fun s => (r s).getLeft?) (deg_left hW)

variable (ι) in
/-- The restriction to the second piece. -/
abbrev rightMap : GradedMap (compositeSpace n P.N ι W.Res P.aPart W.deg)
    (compositeSpace n P₂.N ι W₂.Res P₂.aPart W₂.deg) 0 :=
  restrictionParts (boundaryRight G) (contMDiff_boundaryRight G) (aPart_right G)
    (fun s => (r s).getRight?) (deg_right hW)

include hW in
/-- A variable of the first piece has one image there and none in the second. -/
theorem isOfPiece_left {x : (compositeSpace n P.N ι W.Res P.aPart W.deg).Point}
    (hx : IsOfPiece Sum.isLeft (fun s => (r s).isLeft) G x) :
    (∃ x', (leftMap ι hW).apply x = [x']) ∧ IsUnseen (rightMap ι hW) x := by
  obtain ⟨⟨b, i, s⟩ | ⟨b, I, q⟩, α⟩ := x
  · obtain ⟨s', hs⟩ := Sum.isLeft_iff.1 (hx : (r s).isLeft = true)
    refine ⟨⟨⟨Sum.inl (b, i, s'), α⟩, ?_⟩, isUnseen_residual _ _ _ (by rw [hs]; rfl) α⟩
    simp [GradedMap.apply, restrictionParts, hs]
    rfl
  · exact ⟨⟨_, rfl⟩, isUnseen_field _ _ _ _ α fun y =>
      hx (boundaryRight G y) (by rw [outer_boundaryRight]; rfl)⟩

include hW in
/-- A variable of the second piece has one image there and none in the first. -/
theorem isOfPiece_right {x : (compositeSpace n P.N ι W.Res P.aPart W.deg).Point}
    (hx : IsOfPiece Sum.isRight (fun s => (r s).isRight) G x) :
    (∃ x', (rightMap ι hW).apply x = [x']) ∧ IsUnseen (leftMap ι hW) x := by
  obtain ⟨⟨b, i, s⟩ | ⟨b, I, q⟩, α⟩ := x
  · obtain ⟨s', hs⟩ := Sum.isRight_iff.1 (hx : (r s).isRight = true)
    refine ⟨⟨⟨Sum.inl (b, i, s'), α⟩, ?_⟩, isUnseen_residual _ _ _ (by rw [hs]; rfl) α⟩
    simp [GradedMap.apply, restrictionParts, hs]
    rfl
  · exact ⟨⟨_, rfl⟩, isUnseen_field _ _ _ _ α fun y =>
      hx (boundaryLeft G y) (by rw [outer_boundaryLeft]; rfl)⟩

/-- A list of images. -/
theorem exists_forall₂_images {W₀ W' : GradedSpace.{0}} (L : GradedMap W₀ W' 0)
    {l : List W₀.Point} (h : ∀ x ∈ l, ∃ x', L.apply x = [x']) :
    ∃ l', List.Forall₂ (fun x x' => L.apply x = [x']) l l' := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons x l ih =>
    obtain ⟨l', hl⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨x', hx⟩ := h x List.mem_cons_self
    exact ⟨x' :: l', List.Forall₂.cons hx hl⟩

variable {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}
  (h : IsBFOrSplitChernSimons V S Z)

open Classical in
include h in
/-- **The sum over graphs on variables of the first piece and then of the second.** -/
theorem feynmanState_append (l₁ l₂ : List (W.gaugeData.variables ι).Point)
    (h₁ : ∀ x ∈ l₁, IsOfPiece Sum.isLeft (fun s => (r s).isLeft) G x)
    (h₂ : ∀ x ∈ l₂, IsOfPiece Sum.isRight (fun s => (r s).isRight) G x) :
    feynmanState (V P) W.gaugeData P.orientation P.boundaryOrientation (l₁ ++ l₂) =
      comap (leftMap ι hW)
          (feynmanState (V P₁) W₁.gaugeData P₁.orientation P₁.boundaryOrientation) l₁ *
        comap (rightMap ι hW)
          (feynmanState (V P₂) W₂.gaugeData P₂.orientation P₂.boundaryOrientation) l₂ := by
  obtain ⟨l₁', hl₁⟩ := exists_forall₂_images _ fun x hx => (isOfPiece_left hW (h₁ x hx)).1
  obtain ⟨l₂', hl₂⟩ := exists_forall₂_images _ fun x hx => (isOfPiece_right hW (h₂ x hx)).1
  rw [comap_eq_of_forall₂ _ _ hl₁, comap_eq_of_forall₂ _ _ hl₂]
  obtain ⟨φ₁, hf₁, hg₁, hd₁, hb₁, hm₁⟩ := exists_pieceMap h W₁ W G.contMDiff_fold_inl
    (contMDiff_boundaryLeft G) (fun y => incl_boundaryLeft G y)
  obtain ⟨φ₂, hf₂, hg₂, hd₂, hb₂, hm₂⟩ := exists_pieceMap h W₂ W G.contMDiff_fold_inr
    (contMDiff_boundaryRight G) (fun y => incl_boundaryRight G y)
  have hp₁ : HavePulledForms φ₁ l₁' l₁ := havePulledForms_of_forall₂ φ₁ _ _ _ hg₁ hb₁
    (fun s s' hs x => by
      have e := (hW.2.2.1 s).1 x
      rw [Sum.getLeft?_eq_some_iff.1 hs, Sum.elim_inl] at e
      rw [hf₁, hd₁]
      exact e)
    (fun s s' hs x => by
      have e := (hW.2.2.2.1 s).1 x
      rw [Sum.getLeft?_eq_some_iff.1 hs, Sum.elim_inl] at e
      rw [hf₁, hd₁]
      exact e) hl₁
  have hp₂ : HavePulledForms φ₂ l₂' l₂ := havePulledForms_of_forall₂ φ₂ _ _ _ hg₂ hb₂
    (fun s s' hs x => by
      have e := (hW.2.2.1 s).2 x
      rw [Sum.getRight?_eq_some_iff.1 hs, Sum.elim_inr] at e
      rw [hf₂, hd₂]
      exact e)
    (fun s s' hs x => by
      have e := (hW.2.2.2.1 s).2 x
      rw [Sum.getRight?_eq_some_iff.1 hs, Sum.elim_inr] at e
      rw [hf₂, hd₂]
      exact e) hl₂
  ext1 K
  rw [coeff_feynmanState, sum_graphWeight_union (appendSplit l₁ l₂) h₁ h₂ hW (fun _ => rfl)
    (fun _ => rfl)
    (fun k τ Γ hΓ => hp₁.isConfigurationIntegrable_pullback G.contMDiff_fold_inl hf₁ hg₁ hd₁ hb₁
      hW.2.2.2.2.2.1 hm₁ (feynmanStateConverges W₁ (V P₁)) hΓ)
    (fun k τ Γ hΓ => hp₂.isConfigurationIntegrable_pullback G.contMDiff_fold_inr hf₂ hg₂ hd₂ hb₂
      hW.2.2.2.2.2.2.1 hm₂ (feynmanStateConverges W₂ (V P₂)) hΓ),
    PowerSeries.coeff_mul]
  refine (inv_factorial_smul_sum_finset K
    (fun a => pieceCoefficient W (V P) (G.fold ∘ Sum.inl) (boundaryLeft G) a l₁)
    (fun a => pieceCoefficient W (V P) (G.fold ∘ Sum.inr) (boundaryRight G) a l₂)).trans ?_
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_feynmanState, coeff_feynmanState,
    hp₁.pieceCoefficient_eq G.contMDiff_fold_inl hf₁ hg₁ hd₁ hb₁ hW.2.2.2.2.2.1 hm₁,
    hp₂.pieceCoefficient_eq G.contMDiff_fold_inr hf₂ hg₂ hd₂ hb₂ hW.2.2.2.2.2.2.1 hm₂]

include h in
/-- **The sum over graphs of a disjoint union is the product of those of the pieces.** -/
theorem feynmanState_union :
    feynmanState (V P) W.gaugeData P.orientation P.boundaryOrientation =
      mul (comap (leftMap ι hW)
          (feynmanState (V P₁) W₁.gaugeData P₁.orientation P₁.boundaryOrientation))
        (comap (rightMap ι hW)
          (feynmanState (V P₂) W₂.gaugeData P₂.orientation P₂.boundaryOrientation)) := by
  have hm₁ := feynmanState_mem_formalFunctionals W₁.deg_le (feynmanStateConverges W₁ (V P₁))
  have hm₂ := feynmanState_mem_formalFunctionals W₂.deg_le (feynmanStateConverges W₂ (V P₂))
  refine eq_of_forall_append
    (feynmanState_mem_formalFunctionals W.deg_le (feynmanStateConverges W (V P)))
    (mul_mem (comap_mem _ hm₁) (comap_mem _ hm₂))
    (p := IsOfPiece Sum.isLeft (fun s => (r s).isLeft) G)
    (q := IsOfPiece Sum.isRight (fun s => (r s).isRight) G) (fun x => ?_) fun l₁ l₂ h₁ h₂ => ?_
  · obtain ⟨⟨b, i, s⟩ | ⟨b, I, q⟩, α⟩ := x
    · rcases hr : r s with s' | s'
      · exact Or.inl (show (r s).isLeft = true by rw [hr]; rfl)
      · exact Or.inr (Or.inl (show (r s).isRight = true by rw [hr]; rfl))
    · set s : TopologicalSpace.Clopens P.N := ⟨G.outer ⁻¹' range Sum.inl,
        IsClopen.preimage ⟨isClosed_range_inl, isOpen_range_inl⟩ G.outer_spec.1.continuous⟩
      refine Or.inr (Or.inr ⟨formPart s _ q α, formPart sᶜ _ q α,
        (formPart_add_compl s _ q α).symm, fun z hz => ?_, fun z hz => ?_⟩)
      · refine formPart_apply_of_notMem s _ _ α ?_
        rintro ⟨y, hy⟩
        rw [← hy] at hz
        simp at hz
      · refine formPart_apply_of_notMem sᶜ _ _ α ?_
        rcases hy : G.outer z with y | y
        · exact fun hmem => hmem ⟨y, hy.symm⟩
        · rw [hy] at hz
          simp at hz
  · rw [feynmanState_append hW h l₁ l₂ h₁ h₂,
      (mul_comap_append _ _ hm₁ hm₂ (fun x hx => (isOfPiece_left hW (h₁ x hx)).2)
        fun x hx => (isOfPiece_right hW (h₂ x hx)).2).1]

end QuantisationTheory.BVBFV.Union
