import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Disjoint

/-!
# Replacing curves of a system by removable words

Given a system `x`, a property `P` of curves (bounding discs on one side) and a class `R` of words
(those which may be removed), the hypotheses under which systems of curves with `P` are reached
from `x` by words of `R`: every such curve meeting `x` returns to a curve of `x` on the same side
between two consecutive crossings, and a curve off `x` replaces one of its curves by a word of `R`.

## Main definitions

* `CutVertex.HasDiscMoves x P R`

## Main results

* `CutVertex.HasDiscMoves.exists_word_of_disjoint`: systems whose curves are equal or disjoint.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ}

namespace CutVertex

/-- The moves by which systems of curves with a property `P` are reached from `x`, along words of
a class `R`. -/
structure HasDiscMoves (x : CutVertex n F) (P : SimpleClosedCurve (𝓡 2) F → Prop)
    (R : List (SignedBand F) → Prop) : Prop where
  /-- The empty word is allowed. -/
  nil : R []
  /-- Words may be put in a row. -/
  append : ∀ {s t}, R s → R t → R (s ++ t)
  /-- The property depends only on the isotopy class of the points. -/
  of_isotopy : ∀ {h : F → F} {γ δ : SimpleClosedCurve (𝓡 2) F},
    IsCompactlyIsotopicToId (𝓡 2) h → h '' γ.range = δ.range → P γ → P δ
  /-- A curve meeting the system returns to one of its curves on the same side: between two
  consecutive crossings it misses a pushed copy of that curve. -/
  exists_return : ∀ {γ : SimpleClosedCurve (𝓡 2) F}, P γ → (∀ l, (x.curve l).IsTransverse γ) →
    (∃ l, ((x.curve l).range ∩ γ.range).Nonempty) →
    ∃ i φ₀ φ₁, φ₀ < φ₁ ∧ φ₁ < φ₀ + 1 ∧ γ φ₀ ∈ (x.curve i).range ∧ γ φ₁ ∈ (x.curve i).range ∧
      (∀ t ∈ Ioo φ₀ φ₁, ∀ l, γ t ∉ (x.curve l).range) ∧
      ∀ U : Set F, IsOpen U → (x.curve i).range ⊆ U →
        ∃ h, IsIsotopicToIdIn (𝓡 2) U h ∧ Disjoint (h '' (x.curve i).range) (x.curve i).range ∧
          ∀ t ∈ Icc φ₀ φ₁, γ t ∉ h '' (x.curve i).range
  /-- A curve off the system which leaves the complement of the other curves connected replaces
  the curve by a word of the class, which keeps the property. -/
  exists_slide : ∀ (i : Fin n) (γ : SimpleClosedCurve (𝓡 2) F),
    (∀ l, Disjoint (x.curve l).range γ.range) → IsPreconnected (x.complExcept i \ γ.range) →
    ∃ s, R s ∧ (∀ δ, P (δ.mapDiffeomorph (TwistWord.toDiffeomorph s)) ↔ P δ) ∧
      ∃ h, IsCompactlyIsotopicToId (𝓡 2) h ∧
        h '' (TwistWord.toDiffeomorph s '' (x.curve i).range) = γ.range ∧
        ∀ l, l ≠ i → h '' (TwistWord.toDiffeomorph s '' (x.curve l).range) = (x.curve l).range

namespace HasDiscMoves

variable {x : CutVertex n F} {P : SimpleClosedCurve (𝓡 2) F → Prop}
  {R : List (SignedBand F) → Prop} (hD : x.HasDiscMoves P R)
include hD

omit [IsManifold (𝓡 2) ∞ F] in
/-- Isotopy steps keep the property. -/
theorem of_isIsotopyStep {y z : CutVertex n F} (h : y.IsIsotopyStep z)
    (hy : ∀ k, P (y.curve k)) (k : Fin n) : P (z.curve k) := by
  obtain ⟨f, σ, hf, hyz⟩ := h
  have := hD.of_isotopy hf (hyz (σ.symm k)) (hy _)
  rwa [σ.apply_symm_apply] at this

omit [IsManifold (𝓡 2) ∞ F] in
/-- The composite of the diffeomorphism of a word keeping the property and an isotopy, and the
systems it pulls back. -/
theorem exists_composite {s : List (SignedBand F)} {h : F → F}
    (hs : ∀ δ, P (δ.mapDiffeomorph (TwistWord.toDiffeomorph s)) ↔ P δ)
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) :
    ∃ ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, (∀ S, ψ '' S = h '' (TwistWord.toDiffeomorph s '' S)) ∧
      ∀ y : CutVertex n F, ((y.map ψ.symm).map (TwistWord.toDiffeomorph s)).IsIsotopyStep y ∧
        ((∀ k, P (y.curve k)) → ∀ k, P ((y.map ψ.symm).curve k)) := by
  obtain ⟨φ, rfl⟩ := hh.isIsotopicToIdIn_univ.exists_diffeomorph
  set g := TwistWord.toDiffeomorph s with hg
  have key : ∀ y : CutVertex n F, ((y.map (g.trans φ).symm).map g).IsIsotopyStep y := fun y => by
    refine ⟨φ, Equiv.refl _, hh, fun l => ?_⟩
    simp only [range_map_curve, image_image, Equiv.refl_apply]
    exact (image_congr fun p _ => (g.trans φ).apply_symm_apply p).trans (image_id _)
  exact ⟨g.trans φ, fun S => (image_image φ g S).symm,
    fun y => ⟨key y, fun hy k => (hs _).1 (hD.of_isIsotopyStep (key y).symm hy k)⟩⟩

/-- Systems each of whose curves is one of `x` or off it are reached by a word of the class. -/
theorem exists_word_of_disjoint (o : ManifoldOrientation (𝓡 2) F) (y : CutVertex n F)
    (hy : ∀ l k, (y.curve k).range = (x.curve l).range ∨
      Disjoint (x.curve l).range (y.curve k).range) :
    ∃ s, R s ∧ (x.map (TwistWord.toDiffeomorph s)).IsIsotopyStep y := by
  obtain ⟨m, hm⟩ : ∃ m, {k | ∀ l, (y.curve k).range ≠ (x.curve l).range}.ncard = m := ⟨_, rfl⟩
  induction m using Nat.strong_induction_on generalizing y with
  | h m ih =>
    rcases eq_empty_or_nonempty {k | ∀ l, (y.curve k).range ≠ (x.curve l).range} with h0 | ⟨k, hk⟩
    · -- the systems agree up to numbering
      have hall : ∀ k, ∃ l, (y.curve k).range = (x.curve l).range := fun k => by
        by_contra hn
        push Not at hn
        exact (eq_empty_iff_forall_notMem.1 h0) k hn
      choose σ hσ using hall
      have hinj : Injective σ := fun a b hab => by_contra fun hne => by
        have hd : Disjoint (y.curve a).range (y.curve b).range := y.isCutSystem.1 hne
        rw [hσ a, hσ b, hab, disjoint_self, bot_eq_empty] at hd
        exact (range_nonempty _).ne_empty hd
      refine ⟨[], hD.nil, .of_range_eq (Equiv.ofBijective σ hinj.bijective_of_finite).symm
        fun l => ?_⟩
      rw [range_map_curve, hσ]
      exact (image_id _).trans (congrArg (fun j => (x.curve j).range)
        ((Equiv.ofBijective σ hinj.bijective_of_finite).apply_symm_apply l).symm)
    have hk' : ∀ l, Disjoint (x.curve l).range (y.curve k).range := fun l =>
      (hy l k).resolve_left (hk l)
    obtain ⟨i, hi, hpre⟩ := x.exists_isPreconnected_exchange o y k hk'
    obtain ⟨s, hs, hsP, h, hh, hhi, hhl⟩ := hD.exists_slide i (y.curve k) hk' hpre
    obtain ⟨ψ, hψ, hy'⟩ := hD.exists_composite hsP hh
    rw [← hψ] at hhi
    have hψl : ∀ l, l ≠ i → ψ '' (x.curve l).range = (x.curve l).range := fun l hl => by
      rw [hψ, hhl l hl]
    have hback : ∀ {S T : Set F}, ψ '' S = T → ψ.symm '' T = S := fun {S T} e => by
      rw [← e, image_image]
      exact (image_congr fun p _ => ψ.symm_apply_apply p).trans (image_id _)
    set z := y.map ψ.symm with hz
    have hsame : ∀ l j, (y.curve j).range = (x.curve l).range →
        (z.curve j).range = (x.curve l).range := fun l j e => by
      have hli : l ≠ i := fun h => hi j (h ▸ e)
      rw [range_map_curve, e, hback (hψl l hli)]
    have hzk : (z.curve k).range = (x.curve i).range := by
      rw [range_map_curve, hback hhi]
    have hzy : ∀ l j, (z.curve j).range = (x.curve l).range ∨
        Disjoint (x.curve l).range (z.curve j).range := fun l j => by
      rcases eq_or_ne j k with rfl | hjk
      · rcases eq_or_ne l i with rfl | hli
        · exact .inl hzk
        · exact .inr (hzk ▸ x.isCutSystem.1 hli)
      rcases eq_or_ne l i with rfl | hli
      · refine .inr ?_
        rw [range_map_curve, ← hback hhi]
        exact disjoint_image_of_injective ψ.symm.injective (y.isCutSystem.1 hjk.symm)
      rcases hy l j with e | e
      · exact .inl (hsame l j e)
      · refine .inr ?_
        rw [range_map_curve, ← hback (hψl l hli)]
        exact disjoint_image_of_injective ψ.symm.injective e
    obtain ⟨t, ht, htn⟩ := ih _ (hm ▸ ncard_lt_ncard ⟨fun j hj l e => hj l (hsame l j e),
      fun hsub => hsub hk i hzk⟩ (toFinite _)) z hzy rfl
    refine ⟨t ++ s, hD.append ht hs, ?_⟩
    refine (IsIsotopyStep.of_range_eq (Equiv.refl _) fun l => ?_).trans
      ((htn.map (TwistWord.toDiffeomorph s)).trans (hy' y).1)
    simp only [range_map_curve, image_image, Equiv.refl_apply]
    exact image_congr fun p _ => TwistWord.toDiffeomorph_append t s p

end HasDiscMoves

end CutVertex

end Canon
