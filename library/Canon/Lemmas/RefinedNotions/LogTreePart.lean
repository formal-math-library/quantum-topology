import Canon.Kontsevich.LogTreePart
import Canon.Lemmas.FurtherTheory.LogTreeStableRange
import Canon.Lemmas.FurtherNotions.BracketedIntegral

/-!
# The Kontsevich integral as the exponential of connected diagrams

The Kontsevich integral `Z(T)` of a framed parenthesized tangle `T` of `m` intervals lies in the
completed algebra of Jacobi diagrams on `m` strands. It is `exp C` for exactly one series `C` of
connected diagrams with legs of `m` colours, which the symmetrization map carries to a series of
diagrams on the strands. The terms of `C` are the tree parts of the integral, modulo the diagrams
with a cycle.

Diagrams with coloured legs have a product of their own, the disjoint union. For this product, too,
`Z(T)` is the symmetrization of `exp C` for exactly one series `C` of connected diagrams. The two
series have the same first tree parts.

## Main results

* `RefinedNotions.LogTreePart.existsUnique_exp_eq`: the series `C`.
* `RefinedNotions.LogTreePart.isLogTreePart_iff`: its terms are the tree parts.
* `RefinedNotions.LogTreePart.existsUnique_symmetrizeSeries_exp_eq`: the series for disjoint union.
* `RefinedNotions.LogTreePart.isLogTreePart_of_symmetrizeSeries_exp_eq`: its first tree parts.
-/

noncomputable section

namespace RefinedNotions.LogTreePart

open FiniteTypeFoundations Jacobi Kontsevich FurtherNotions FurtherNotions.BracketedIntegral StrandChord
open FurtherTheory (connectedPart)
open GradedCompletion (component exp forall_component_log_mem_iff log)

/-- The symmetrization map from series of diagrams with legs of `m` colours to series of diagrams
on `m` strands: the legs of each colour are placed on the strand of this colour in all orders, and
the average is taken. -/
def symmetrizeSeries (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk)) →ₗ[K]
      GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.interval)) :=
  GradedCompletion.mapL (symmetrization K (List.finRange m) _ _ (List.nodup_finRange m)
    (fun _ _ => ⟨rfl, rfl⟩) fun t ht => absurd (List.mem_finRange t) ht)
    (Published3.symmetrization_mem_degreePart _ _ _)

variable {K : Type*} [Field K] [CharZero K] {m n : ℕ}
  {C : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk))}

/-- The terms of the symmetrization of a series. -/
theorem component_symmetrizeSeries :
    component _ n (symmetrizeSeries K m C) = Forest.strandSymm K m (component _ n C) :=
  GradedCompletion.component_mapL _ _ n C

/-- The symmetrization map of series is a bijection. -/
theorem bijective_symmetrizeSeries : Function.Bijective (symmetrizeSeries K m) := by
  refine ⟨fun x y h => GradedCompletion.ext fun n => (Forest.strandSymm K m).injective ?_,
    fun y => ⟨GradedCompletion.mapL (Forest.strandSymm K m).symm.toLinearMap
      (fun _ _ => strandSymm_symm_mem_degreePart) y, GradedCompletion.ext fun n => ?_⟩⟩
  · rw [← component_symmetrizeSeries, ← component_symmetrizeSeries, h]
  · rw [component_symmetrizeSeries, GradedCompletion.component_mapL]
    exact (Forest.strandSymm K m).apply_symm_apply _

/-! ### The exponential for stacking -/

variable {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ)
  {T : FramedParenthesizedTangleB m 0}

/-- A series of connected diagrams with coloured legs whose exponential is the integral is carried
to the logarithm of the integral. -/
theorem symmetrizeSeries_eq (hC : ∀ n, component _ n C ∈ connectedPart K _)
    (h : exp (symmetrizeSeries K m C) = parenthesizedIntegral hΦ hG T) :
    symmetrizeSeries K m C = stringLinkIntegralLog hΦ hG T := by
  refine (eq_stringLinkIntegralLog_iff hΦ hG).2 ⟨fun n => ?_, h⟩
  rw [component_symmetrizeSeries]
  exact symmetrization_mem_span (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (P := fun D => D.graph.Connected)
    (fun _ _ _ hD _ => hD) (hC n)

/-- **The integral is an exponential.** For exactly one series `C` of connected diagrams with
coloured legs `Z(T) = exp C`. -/
theorem existsUnique_exp_eq (T : FramedParenthesizedTangleB m 0) :
    ∃! C : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk)),
      (∀ n, component _ n C ∈ connectedPart K _) ∧
        exp (symmetrizeSeries K m C) = parenthesizedIntegral hΦ hG T := by
  obtain ⟨h₁, h₂⟩ := (eq_stringLinkIntegralLog_iff hΦ hG (T := T)).1 rfl
  obtain ⟨C, hC⟩ := bijective_symmetrizeSeries.2 (stringLinkIntegralLog hΦ hG T)
  refine ⟨C, ⟨fun n => ?_, hC ▸ h₂⟩, fun D ⟨hD, h⟩ =>
    bijective_symmetrizeSeries.1 ((symmetrizeSeries_eq hΦ hG hD h).trans hC.symm)⟩
  rw [← (Forest.strandSymm K m).symm_apply_apply (component _ n C), ← component_symmetrizeSeries,
    hC]
  exact strandSymm_symm_mem_connectedPart (h₁ n)

/-- **The tree parts** are the terms of the series `C` with `Z(T) = exp C`, modulo the diagrams with
a cycle. -/
theorem isLogTreePart_iff (hC : ∀ n, component _ n C ∈ connectedPart K _)
    (h : exp (symmetrizeSeries K m C) = parenthesizedIntegral hΦ hG T)
    {b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)} :
    IsLogTreePart hΦ hG T n b ↔ b - component _ n C ∈ TangleSpace.cyclePart K _ := by
  rw [IsLogTreePart, treeReduction_eq_mkQ, ← symmetrizeSeries_eq hΦ hG hC h,
    component_symmetrizeSeries, LinearEquiv.symm_apply_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]

/-! ### The exponential for disjoint union -/

/-- **The exponential for disjoint union.** For exactly one series `C` of connected diagrams with
coloured legs `Z(T)` is the symmetrization of `exp C`, where the product of diagrams with coloured
legs is the disjoint union. -/
theorem existsUnique_symmetrizeSeries_exp_eq (T : FramedParenthesizedTangleB m 0) :
    ∃! C : GradedCompletion (TangleSpace.degreePart K (fun _ : Fin m => SiteKind.asterisk)),
      (∀ n, component _ n C ∈ connectedPart K _) ∧
        symmetrizeSeries K m (exp C) = parenthesizedIntegral hΦ hG T := by
  obtain ⟨D, hD⟩ := exists_isDiagramOf T
  rw [parenthesizedIntegral_eq hΦ hG hD]
  obtain ⟨z, hz⟩ := bijective_symmetrizeSeries.2 (diagramIntegral Φ D)
  have e (n) : component _ n z = (Forest.strandSymm K m).symm
      (component _ n (diagramIntegral Φ D)) := by
    rw [← hz, component_symmetrizeSeries, LinearEquiv.symm_apply_apply]
  have h0 : component _ 0 z = 1 := by
    rw [e, component_zero_diagramIntegral hG, LinearEquiv.symm_apply_eq]
    exact (symmetrization_of_of_numLegs_le_one K _ _ _ (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
      (TangleDiagram.empty (Fin m)) fun _ _ => Nat.zero_le 1).symm
  refine ⟨log z, ⟨fun n => ?_, by rw [GradedCompletion.exp_log h0, hz]⟩, fun C ⟨hC, h⟩ => ?_⟩
  · refine Submodule.span_mono ?_ (component_log_mem_connectedSpan_of_groupLike
      (diagramIntegral_mem_groupLikeSeries hG D) h0 e n)
    rintro _ ⟨D, hD, -, rfl⟩
    exact ⟨D, hD, rfl⟩
  · rw [← bijective_symmetrizeSeries.1 (h.trans hz.symm), GradedCompletion.log_exp
      (eq_zero_of_mem_connectedPart (hC 0) (GradedCompletion.component_mem 0 C))]

/-- **The first tree parts agree.** Let `C` be the series of connected diagrams for which `Z(T)` is
the symmetrization of `exp C`, for disjoint union. The tree parts vanish below the degree `k`
exactly when the terms of `C` are combinations of diagrams with a cycle there, and then the terms of
`C` below the degree `2 k` represent the tree parts. -/
theorem isLogTreePart_of_symmetrizeSeries_exp_eq (hC : ∀ n, component _ n C ∈ connectedPart K _)
    (h : symmetrizeSeries K m (exp C) = parenthesizedIntegral hΦ hG T) (k : ℕ) :
    ((∀ n < k, IsLogTreePart hΦ hG T n 0) ↔
        ∀ n < k, component _ n C ∈ TangleSpace.cyclePart K _) ∧
      ((∀ n < k, IsLogTreePart hΦ hG T n 0) →
        ∀ n < 2 * k, IsLogTreePart hΦ hG T n (component _ n C)) := by
  have hC0 := eq_zero_of_mem_connectedPart (hC 0) (GradedCompletion.component_mem 0 C)
  have hz (n) : (Forest.strandSymm K m).symm (component _ n (parenthesizedIntegral hΦ hG T)) =
      component _ n (exp C) := by
    rw [← h, component_symmetrizeSeries, LinearEquiv.symm_apply_apply]
  have hZ0 : component _ 0 (parenthesizedIntegral hΦ hG T) = 1 := by
    rw [← ((eq_stringLinkIntegralLog_iff hΦ hG (T := T)).1 rfl).2,
      GradedCompletion.component_zero_exp]
  -- the diagrams with a cycle are an ideal for both products
  have hl : ∀ y, ∀ x ∈ TangleSpace.cyclePart K (fun _ : Fin m => SiteKind.interval),
      y * x ∈ TangleSpace.cyclePart K _ := fun y x hx =>
    TangleSpace.stack_mem_cyclePart_right (fun _ => .inl rfl) y hx
  have hr : ∀ y, ∀ x ∈ TangleSpace.cyclePart K (fun _ : Fin m => SiteKind.interval),
      x * y ∈ TangleSpace.cyclePart K _ := fun y x hx =>
    stack_mem_cyclePart_left (fun _ => .inl rfl) hx y
  have hl' : ∀ y, ∀ x ∈ TangleSpace.cyclePart K (fun _ : Fin m => SiteKind.asterisk),
      y * x ∈ TangleSpace.cyclePart K _ := fun y x hx =>
    TangleSpace.stack_mem_cyclePart_right (fun _ => .inr rfl) y hx
  have hr' : ∀ y, ∀ x ∈ TangleSpace.cyclePart K (fun _ : Fin m => SiteKind.asterisk),
      x * y ∈ TangleSpace.cyclePart K _ := fun y x hx =>
    stack_mem_cyclePart_left (fun _ => .inr rfl) hx y
  have e (n) : IsLogTreePart hΦ hG T n 0 ↔
      component _ n (log (parenthesizedIntegral hΦ hG T)) ∈ TangleSpace.cyclePart K _ := by
    rw [IsLogTreePart, Submodule.Quotient.mk_zero, eq_comm, treeReduction_eq_zero_iff]
    rfl
  have hZ : (∀ n < k, IsLogTreePart hΦ hG T n 0) ↔
      ∀ n < k, 0 < n → component _ n (parenthesizedIntegral hΦ hG T) ∈ TangleSpace.cyclePart K _ :=
    (forall₂_congr fun n _ => e n).trans (forall_component_log_mem_iff hl hr hZ0)
  have hZ' : (∀ n < k, IsLogTreePart hΦ hG T n 0) ↔
      ∀ n < k, 0 < n → component _ n (exp C) ∈ TangleSpace.cyclePart K _ :=
    hZ.trans (forall₃_congr fun n _ _ => by rw [← hz, strandSymm_symm_mem_cyclePart_iff])
  refine ⟨hZ'.trans ?_, fun H n hn => ?_⟩
  · rw [← forall_component_log_mem_iff hl' hr' (GradedCompletion.component_zero_exp C),
      GradedCompletion.log_exp hC0]
  rw [IsLogTreePart, treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq]
  obtain rfl | hn0 := n.eq_zero_or_pos
  · rw [hC0, stringLinkIntegralLog, GradedCompletion.component_zero_log, map_zero, sub_zero]
    exact zero_mem _
  have h₁ := strandSymm_symm_mem_cyclePart_iff.2 <|
    FurtherTheory.LogTree.component_log_sub_mem_of_lt_two_mul hl hr hZ0
      (fun n h₀ h => hZ.1 H n h h₀) hn0 hn
  have h₂ := FurtherTheory.LogTree.component_log_sub_mem_of_lt_two_mul hl' hr'
    (GradedCompletion.component_zero_exp C) (fun n h₀ h => hZ'.1 H n h h₀) hn0 hn
  rw [GradedCompletion.log_exp hC0] at h₂
  rw [map_sub, hz] at h₁
  have h₃ := sub_mem h₂ h₁
  rwa [sub_sub_sub_cancel_right] at h₃

end RefinedNotions.LogTreePart
