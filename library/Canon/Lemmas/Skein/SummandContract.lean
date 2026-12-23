/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SummandFamily

/-!
# Contracting summands of a surface by linear forms

Let the surface `S` be the disjoint union of a summand `j₁ : S₁ → S` and of summands
`j f : S₀ → S`, copies of one surface `S₀` (`Skein.IsSummand`).  The stated skein module of `S`
is then the tensor product of the stated skein modules of the pieces, so linear forms `Λ f` on
the stated skein module of `S₀`, one for every copy, contract it to the stated skein module of
`S₁`: the class of a stated tangle goes to the class of its part over `S₁`, times the product
of the values of the forms on the classes of its parts over the copies of `S₀`.

This is proved directly from the universal property of the stated skein module: the picture of
every defining relation lies over one of the pieces, and the parts of its tangles over the other
pieces coincide.

## Main statements

* `Skein.StatedSkein.exists_linearMap_smul_boundaryPart`: the contraction.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  {F : Type*}

namespace StatedSkein

variable (o : Manifold.Orientation I S) (o₁ : Manifold.Orientation I S₁)
  (o₀ : Manifold.Orientation I S₀) (R : Type*) [CommRing R] (r : Rˣ)

/-- **Contracting summands by linear forms.**  Let the surface `S` be the disjoint union of the
summand `j₁ : S₁ → S` and of the summands `j f : S₀ → S`, and let `Λ f` be a linear form on the
stated skein module of `S₀`, for every `f`.  There is a linear map from the stated skein module
of `S` to that of `S₁` which sends the class of every stated tangle `T` to the class of its
part over `S₁`, multiplied by the product of the values of the forms `Λ f` on the classes of
the parts of `T` over the summands `j f`. -/
theorem exists_linearMap_smul_boundaryPart [Fintype F] {j₁ : S₁ → S} {r₁ : S → S₁}
    (h₁ : IsSummand o₁ o j₁ r₁) {j : F → S₀ → S} {ret : F → S → S₀}
    (h : ∀ f, IsSummand o₀ o (j f) (ret f))
    (hcover : ∀ x, x ∈ range j₁ ∨ ∃ f, x ∈ range (j f))
    (hdisj₁ : ∀ f, Disjoint (range j₁) (range (j f)))
    (hdisj : ∀ f g, f ≠ g → Disjoint (range (j f)) (range (j g)))
    (Λ : F → StatedSkein o₀ R r →ₗ[R] R) :
    ∃ C : StatedSkein o R r →ₗ[R] StatedSkein o₁ R r, ∀ T : StatedSurfaceTangle I S,
      C (mk o R r T) =
        (∏ f, Λ f (mk o₀ R r (T.boundaryPart (h f)))) • mk o₁ R r (T.boundaryPart h₁) := by
  classical
  -- the product of the forms, as a multilinear map
  let Ψ : MultilinearMap R (fun _ : F => StatedSkein o₀ R r) R :=
    (MultilinearMap.mkPiAlgebra R F R).compLinearMap Λ
  let a : StatedSurfaceTangle I S → F → StatedSkein o₀ R r :=
    fun T f => mk o₀ R r (T.boundaryPart (h f))
  let v : StatedSurfaceTangle I S → StatedSkein o₁ R r :=
    fun T => Ψ (a T) • mk o₁ R r (T.boundaryPart h₁)
  -- a point lies in exactly one of the pieces
  have hcase : ∀ x : S, (x ∈ range j₁ ∧ ∀ f, x ∉ range (j f)) ∨
      ∃ f₀, x ∈ range (j f₀) ∧ x ∉ range j₁ ∧ ∀ f, f ≠ f₀ → x ∉ range (j f) := by
    intro x
    rcases hcover x with hx | ⟨f₀, hx⟩
    · exact Or.inl ⟨hx, fun f hf => disjoint_left.1 (hdisj₁ f) hx hf⟩
    · exact Or.inr ⟨f₀, hx, fun hx' => disjoint_left.1 (hdisj₁ f₀) hx' hx,
        fun f hf hx' => disjoint_left.1 (hdisj f f₀ hf) hx' hx⟩
  have hP₁ : ∀ q : S × ℝ, q ∈ range (Prod.map j₁ (id : ℝ → ℝ)) ↔ q.1 ∈ range j₁ := fun q => by
    rw [range_prodMap, range_id, mem_prod]
    simp
  have hP : ∀ (f : F) (q : S × ℝ), q ∈ range (Prod.map (j f) (id : ℝ → ℝ)) ↔ q.1 ∈ range (j f) :=
    fun f q => by
      rw [range_prodMap, range_id, mem_prod]
      simp
  -- a linear relation over one piece, the other parts being equal, is a relation of the values
  have key : ∀ (T₀ T₁ T₂ : StatedSurfaceTangle I S) (c₁ c₂ : R),
      ((mk o₁ R r (T₀.boundaryPart h₁) = c₁ • mk o₁ R r (T₁.boundaryPart h₁) +
            c₂ • mk o₁ R r (T₂.boundaryPart h₁) ∧
          (∀ f, T₁.boundaryPart (h f) = T₀.boundaryPart (h f)) ∧
          ∀ f, T₂.boundaryPart (h f) = T₀.boundaryPart (h f)) ∨
        ∃ f₀, mk o₀ R r (T₀.boundaryPart (h f₀)) = c₁ • mk o₀ R r (T₁.boundaryPart (h f₀)) +
            c₂ • mk o₀ R r (T₂.boundaryPart (h f₀)) ∧
          (∀ f, f ≠ f₀ → T₁.boundaryPart (h f) = T₀.boundaryPart (h f)) ∧
          (∀ f, f ≠ f₀ → T₂.boundaryPart (h f) = T₀.boundaryPart (h f)) ∧
          T₁.boundaryPart h₁ = T₀.boundaryPart h₁ ∧ T₂.boundaryPart h₁ = T₀.boundaryPart h₁) →
      v T₀ = c₁ • v T₁ + c₂ • v T₂ := by
    rintro T₀ T₁ T₂ c₁ c₂ (⟨hrel, e₁, e₂⟩ | ⟨f₀, hrel, e₁, e₂, e₁', e₂'⟩)
    · have ha₁ : a T₁ = a T₀ := funext fun f => congrArg (mk o₀ R r) (e₁ f)
      have ha₂ : a T₂ = a T₀ := funext fun f => congrArg (mk o₀ R r) (e₂ f)
      change Ψ (a T₀) • mk o₁ R r (T₀.boundaryPart h₁) =
        c₁ • Ψ (a T₁) • mk o₁ R r (T₁.boundaryPart h₁) +
          c₂ • Ψ (a T₂) • mk o₁ R r (T₂.boundaryPart h₁)
      rw [ha₁, ha₂, hrel, smul_add, smul_comm (Ψ (a T₀)) c₁, smul_comm (Ψ (a T₀)) c₂]
    · have ha₁ : a T₁ = update (a T₀) f₀ (a T₁ f₀) :=
        eq_update_of_forall_ne fun f hf => congrArg (mk o₀ R r) (e₁ f hf)
      have ha₂ : a T₂ = update (a T₀) f₀ (a T₂ f₀) :=
        eq_update_of_forall_ne fun f hf => congrArg (mk o₀ R r) (e₂ f hf)
      have hΨrel : Ψ (a T₀) = c₁ * Ψ (a T₁) + c₂ * Ψ (a T₂) := by
        have h0 : a T₀ = update (a T₀) f₀ (c₁ • a T₁ f₀ + c₂ • a T₂ f₀) := by
          rw [← hrel]
          exact (update_eq_self f₀ (a T₀)).symm
        rw [h0, Ψ.map_update_add, Ψ.map_update_smul, Ψ.map_update_smul, ← ha₁, ← ha₂,
          smul_eq_mul, smul_eq_mul]
      change Ψ (a T₀) • mk o₁ R r (T₀.boundaryPart h₁) =
        c₁ • Ψ (a T₁) • mk o₁ R r (T₁.boundaryPart h₁) +
          c₂ • Ψ (a T₂) • mk o₁ R r (T₂.boundaryPart h₁)
      rw [e₁', e₂', hΨrel, add_smul, mul_smul, mul_smul]
  refine exists_lift o R r v ?_ ?_ ?_ ?_ ?_ ?_
  · intro T T' hT
    have ha : a T = a T' := funext fun f => mk_eq_of_isotopic (hT.boundaryPart (h f))
    change Ψ (a T) • mk o₁ R r (T.boundaryPart h₁) = Ψ (a T') • mk o₁ R r (T'.boundaryPart h₁)
    rw [ha, mk_eq_of_isotopic (hT.boundaryPart h₁)]
  · rintro Tp TA TB ⟨φ, hφ, hdata⟩
    refine key Tp TA TB _ _ ?_
    rcases hcase (φ 0).1 with ⟨hx, hnot⟩ | ⟨f₀, hx, hx₁, hnot⟩
    · refine Or.inl ⟨mk_skein ((h₁.isSkeinTriple_part hφ ((hP₁ _).2 hx) hdata).copy _),
        fun f => ?_, fun f => ?_⟩
      · have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous
          (fun hq => hnot f ((hP f _).1 hq))).mono_left (image_subset_range φ standardBall)
        exact ((h f).boundaryPart_eq_of_diff_eq hd hdata.2.2.2.2.1 hdata.2.2.2.2.2.2.1).symm
      · have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous
          (fun hq => hnot f ((hP f _).1 hq))).mono_left (image_subset_range φ standardBall)
        exact ((h f).boundaryPart_eq_of_diff_eq hd hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2).symm
    · have hd₁ := (h₁.disjoint_range_of_notMem hφ.1.continuous
        (fun hq => hx₁ ((hP₁ _).1 hq))).mono_left (image_subset_range φ standardBall)
      refine Or.inr ⟨f₀, mk_skein (((h f₀).isSkeinTriple_part hφ ((hP f₀ _).2 hx) hdata).copy _),
        fun f hf => ?_, fun f hf => ?_,
        (h₁.boundaryPart_eq_of_diff_eq hd₁ hdata.2.2.2.2.1 hdata.2.2.2.2.2.2.1).symm,
        (h₁.boundaryPart_eq_of_diff_eq hd₁ hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2).symm⟩
      · have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous
          (fun hq => hnot f hf ((hP f _).1 hq))).mono_left (image_subset_range φ standardBall)
        exact ((h f).boundaryPart_eq_of_diff_eq hd hdata.2.2.2.2.1 hdata.2.2.2.2.2.2.1).symm
      · have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous
          (fun hq => hnot f hf ((hP f _).1 hq))).mono_left (image_subset_range φ standardBall)
        exact ((h f).boundaryPart_eq_of_diff_eq hd hdata.2.2.2.2.2.1 hdata.2.2.2.2.2.2.2).symm
  · rintro T T' ⟨φ, hφ, hdata⟩
    have hdiff : T'.1.1 \ φ '' standardAnnulus = T.1.1 \ φ '' standardAnnulus := by
      rw [hdata.2.1, union_sdiff_right]
    have hk : v T' = (-(((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R))) • v T + (0 : R) • v T := by
      refine key T' T T _ _ ?_
      rcases hcase (φ 0).1 with ⟨hx, hnot⟩ | ⟨f₀, hx, hx₁, hnot⟩
      · have hpart : ∀ f, T.boundaryPart (h f) = T'.boundaryPart (h f) := fun f => by
          have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous
            (fun hq => hnot f ((hP f _).1 hq))).mono_left (image_subset_range φ standardAnnulus)
          exact ((h f).boundaryPart_eq_of_diff_eq hd hdiff hdata.2.2).symm
        refine Or.inl ⟨(mk_loop (R := R) (r := r)
          ((h₁.isTrivialLoopUnion_part hφ ((hP₁ _).2 hx) hdata).copy _)).trans ?_, hpart, hpart⟩
        rw [zero_smul, add_zero, neg_smul]
        rfl
      · have hd₁ := (h₁.disjoint_range_of_notMem hφ.1.continuous
          (fun hq => hx₁ ((hP₁ _).1 hq))).mono_left (image_subset_range φ standardAnnulus)
        have hpart : ∀ f, f ≠ f₀ → T.boundaryPart (h f) = T'.boundaryPart (h f) := fun f hf => by
          have hd := ((h f).disjoint_range_of_notMem hφ.1.continuous
            (fun hq => hnot f hf ((hP f _).1 hq))).mono_left
              (image_subset_range φ standardAnnulus)
          exact ((h f).boundaryPart_eq_of_diff_eq hd hdiff hdata.2.2).symm
        have hpart₁ : T.boundaryPart h₁ = T'.boundaryPart h₁ :=
          (h₁.boundaryPart_eq_of_diff_eq hd₁ hdiff hdata.2.2).symm
        refine Or.inr ⟨f₀, (mk_loop (R := R) (r := r)
          (((h f₀).isTrivialLoopUnion_part hφ ((hP f₀ _).2 hx) hdata).copy _)).trans ?_,
          hpart, hpart, hpart₁, hpart₁⟩
        rw [zero_smul, add_zero, neg_smul]
        rfl
    rw [hk, zero_smul, add_zero, neg_smul]
  · rintro T T' ⟨ψ, g, hψ, hg, hd, hno, hT', he⟩
    have hk : v T' = ((r⁻¹ : Rˣ) : R) • v T + (0 : R) • v T := by
      refine key T' T T _ _ ?_
      rcases hcase (ψ 0) with ⟨hx, hnot⟩ | ⟨f₀, hx, hx₁, hnot⟩
      · have hpart : ∀ f, T.boundaryPart (h f) = T'.boundaryPart (h f) := fun f =>
          ((h f).boundaryPart_eq_of_trivialArc hψ.1.continuous (hnot f) hT' he).symm
        refine Or.inl ⟨?_, hpart, hpart⟩
        rw [mk_trivialArc (h₁.isTrivialArcUnion_boundaryPart hψ hx hg ⟨hd, hno, hT', he⟩),
          zero_smul, add_zero]
      · have hpart : ∀ f, f ≠ f₀ → T.boundaryPart (h f) = T'.boundaryPart (h f) := fun f hf =>
          ((h f).boundaryPart_eq_of_trivialArc hψ.1.continuous (hnot f hf) hT' he).symm
        have hpart₁ : T.boundaryPart h₁ = T'.boundaryPart h₁ :=
          (h₁.boundaryPart_eq_of_trivialArc hψ.1.continuous hx₁ hT' he).symm
        refine Or.inr ⟨f₀, ?_, hpart, hpart, hpart₁, hpart₁⟩
        rw [mk_trivialArc ((h f₀).isTrivialArcUnion_boundaryPart hψ hx hg ⟨hd, hno, hT', he⟩),
          zero_smul, add_zero]
    rw [hk, zero_smul, add_zero]
  · intro T T' hT
    have hk : v T' = (0 : R) • v T + (0 : R) • v T := by
      refine key T' T T _ _ ?_
      have hgen : ∀ μ : ℤˣ, StatedTangle.IsTrivialArcUnion o μ μ T T' →
          ((StatedTangle.IsTrivialArcUnion o₁ μ μ (T.boundaryPart h₁) (T'.boundaryPart h₁) ∧
              ∀ f, T.boundaryPart (h f) = T'.boundaryPart (h f)) ∨
            ∃ f₀, StatedTangle.IsTrivialArcUnion o₀ μ μ (T.boundaryPart (h f₀))
                (T'.boundaryPart (h f₀)) ∧
              (∀ f, f ≠ f₀ → T.boundaryPart (h f) = T'.boundaryPart (h f)) ∧
              T.boundaryPart h₁ = T'.boundaryPart h₁) := by
        rintro μ ⟨ψ, g, hψ, hg, hd, hno, hT', he⟩
        rcases hcase (ψ 0) with ⟨hx, hnot⟩ | ⟨f₀, hx, hx₁, hnot⟩
        · exact Or.inl ⟨h₁.isTrivialArcUnion_boundaryPart hψ hx hg ⟨hd, hno, hT', he⟩, fun f =>
            ((h f).boundaryPart_eq_of_trivialArc hψ.1.continuous (hnot f) hT' he).symm⟩
        · exact Or.inr ⟨f₀, (h f₀).isTrivialArcUnion_boundaryPart hψ hx hg ⟨hd, hno, hT', he⟩,
            fun f hf =>
              ((h f).boundaryPart_eq_of_trivialArc hψ.1.continuous (hnot f hf) hT' he).symm,
            (h₁.boundaryPart_eq_of_trivialArc hψ.1.continuous hx₁ hT' he).symm⟩
      have hcases : (mk o₁ R r (T'.boundaryPart h₁) = 0 ∧
            ∀ f, T.boundaryPart (h f) = T'.boundaryPart (h f)) ∨
          ∃ f₀, mk o₀ R r (T'.boundaryPart (h f₀)) = 0 ∧
            (∀ f, f ≠ f₀ → T.boundaryPart (h f) = T'.boundaryPart (h f)) ∧
            T.boundaryPart h₁ = T'.boundaryPart h₁ := by
        rcases hT with hT | hT
        · rcases hgen 1 hT with ⟨ht, e⟩ | ⟨f₀, ht, e, e₁⟩
          · exact Or.inl ⟨mk_trivialArc_eq_zero (Or.inl ht), e⟩
          · exact Or.inr ⟨f₀, mk_trivialArc_eq_zero (Or.inl ht), e, e₁⟩
        · rcases hgen (-1) hT with ⟨ht, e⟩ | ⟨f₀, ht, e, e₁⟩
          · exact Or.inl ⟨mk_trivialArc_eq_zero (Or.inr ht), e⟩
          · exact Or.inr ⟨f₀, mk_trivialArc_eq_zero (Or.inr ht), e, e₁⟩
      rcases hcases with ⟨h0, e⟩ | ⟨f₀, h0, e, e₁⟩
      · exact Or.inl ⟨by rw [h0, zero_smul, add_zero], e, e⟩
      · exact Or.inr ⟨f₀, by rw [h0, zero_smul, add_zero], e, e, e₁, e₁⟩
    rw [hk, zero_smul, add_zero]
  · rintro T₁ T₂ T₃ ⟨ψ, g, hψ, hg, h1, h3, h13, h21, hno, he1, he2⟩
    refine key T₁ T₂ T₃ _ _ ?_
    rcases hcase (ψ 0) with ⟨hx, hnot⟩ | ⟨f₀, hx, hx₁, hnot⟩
    · exact Or.inl ⟨mk_stateExchange
          (h₁.isStateExchange_boundaryPart hψ hx hg ⟨h1, h3, h13, h21, hno, he1, he2⟩),
        fun f => ((h f).boundaryPart_eq_of_stateExchange hψ.1.continuous (hnot f) h13 h21
          he1 he2).1,
        fun f => ((h f).boundaryPart_eq_of_stateExchange hψ.1.continuous (hnot f) h13 h21
          he1 he2).2⟩
    · exact Or.inr ⟨f₀, mk_stateExchange
          ((h f₀).isStateExchange_boundaryPart hψ hx hg ⟨h1, h3, h13, h21, hno, he1, he2⟩),
        fun f hf => ((h f).boundaryPart_eq_of_stateExchange hψ.1.continuous (hnot f hf) h13 h21
          he1 he2).1,
        fun f hf => ((h f).boundaryPart_eq_of_stateExchange hψ.1.continuous (hnot f hf) h13 h21
          he1 he2).2,
        (h₁.boundaryPart_eq_of_stateExchange hψ.1.continuous hx₁ h13 h21 he1 he2).1,
        (h₁.boundaryPart_eq_of_stateExchange hψ.1.continuous hx₁ h13 h21 he1 he2).2⟩

end StatedSkein

end Skein
