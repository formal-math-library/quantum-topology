/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Flip.RelabelCorner
import Canon.Lemmas.QuantumTrace.Flip.CrossValue
import Canon.Lemmas.QuantumTrace.Flip.FlatArcs
import Canon.Lemmas.QuantumTrace.Flip.Transfer
import Canon.Lemmas.QuantumTrace.Unique.FreeCorner

/-!
# Arcs of a square and their quantum traces

Let two faces of a smooth triangulated surface be glued along one side of each, no other two
sides of the triangulation carrying the same label: the surface is a square with its diagonal,
and triangles.  For a quantum trace in the sense of Bonahon and Wong, the State Sum Property
and the Elementary Cases give the values of the trace on vertical arcs of the square: an arc
around a corner of one of the two faces, away from the diagonal, and, for each pair of sides of
the two faces other than the diagonal, an arc from one to the other across the diagonal, with
the value `Skein.IsQuantumTrace.crossValue`.

## Main statements

* `Skein.IsQuantumTrace.exists_isVerticalArc_coe_apply_eq_crossValue`: an arc across the
  diagonal with its trace.
* `Skein.IsQuantumTrace.exists_isVerticalArc_coe_apply_eq_cornerValue`: an arc around a corner
  with its trace.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein

namespace IsQuantumTrace

section Relabel

variable {R : Type*} [CommRing R] {F F' E E' : Type*} [Fintype F] [Fintype F'] (w : Rˣ)
  {side : F → Fin 3 → E} {side' : F' → Fin 3 → E'} (σ : E ≃ E') (τ : F ≃ F')
  (h : ∀ f k, side' (τ f) (k + (fun _ => (0 : Fin 3)) f) = σ (side f k))

/-- The relabelling map of Chekhov–Fock algebras, for faces with the same numbering of their
sides, sends the value of an arc across an edge to the value of the corresponding arc. -/
theorem relabel_crossValue (g₁ : F) (l₁ : Fin 3) (g₂ : F) (l₂ : Fin 3) (κ₁ κ₂ : Bool)
    (ε₁ ε₂ : ℤˣ) :
    ChekhovFock.relabel w side side' σ τ (fun _ => 0) h
        (crossValue (R := R) w side g₁ l₁ κ₁ g₂ l₂ κ₂ ε₁ ε₂) =
      crossValue w side' (τ g₁) l₁ κ₁ (τ g₂) l₂ κ₂ ε₁ ε₂ := by
  classical
  have hs : ∀ f k, side' (τ f) k = σ (side f k) := fun f k => by simpa using h f k
  have hsingle : ∀ (a : E) (n : ℤ), (Pi.single a n : E → ℤ) ∘ σ.symm = Pi.single (σ a) n := by
    intro a n
    funext x
    simp only [Function.comp_apply, Pi.single_apply, Equiv.symm_apply_eq]
  unfold crossValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hc : (if κ₁ then ε₁ = -1 ∧ μ = 1 else μ = -1 ∧ ε₁ = 1) ∨
      (if κ₂ then ε₂ = -1 ∧ μ = 1 else μ = -1 ∧ ε₂ = 1)
  · rw [if_pos hc, if_pos hc, map_zero]
  · rw [if_neg hc, if_neg hc, ChekhovFock.relabel_monomial, hs, hs, hs, ← hsingle, ← hsingle,
      ← hsingle]
    rfl

end Relabel

end IsQuantumTrace

end Skein

namespace Surface.IdealTriangulation

open Skein Skein.IsQuantumTrace

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type t}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R]

/-- The embedding of Chekhov–Fock algebras induced by a gluing sends the value of an arc across
the glued edge to the sum over the states `μ` of the crossing point of the products of the
corner values of the two pieces of the arc. -/
theorem Gluing.chekhovFockHom_crossValue (G : Gluing T₁ T₂ T) (w : Rˣ) (g₁ : F₁) (l₁ : Fin 3)
    (g₂ : F₂) (l₂ : Fin 3) (hg₁ : T₁.side g₁ l₁ = G.edge₁) (hg₂ : T₂.side g₂ l₂ = G.edge₂)
    (h₁ : ∀ k, k ≠ l₁ → T₁.side g₁ k ≠ G.edge₁) (h₂ : ∀ k, k ≠ l₂ → T₂.side g₂ k ≠ G.edge₂)
    (κ₁ κ₂ : Bool) (ε₁ ε₂ : ℤˣ) :
    G.chekhovFockHom w
        (crossValue (R := R) w T.side (G.faceMap₁ g₁) l₁ κ₁ (G.faceMap₂ g₂) l₂ κ₂ ε₁ ε₂) =
      ∑ μ : ℤˣ,
        (if κ₁ then cornerValue w T₁.side g₁ l₁ ε₁ μ
          else cornerValue w T₁.side g₁ (l₁ + 2) μ ε₁) ⊗ₜ[R]
        (if κ₂ then cornerValue w T₂.side g₂ l₂ ε₂ μ
          else cornerValue w T₂.side g₂ (l₂ + 2) μ ε₂) := by
  classical
  have hadd : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have hne1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hne2 : ∀ j : Fin 3, j + 2 ≠ j := by decide
  have key : ∀ (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] (k₁ k₂ : Fin 3), k₁ ≠ l₁ →
      k₂ ≠ l₂ → ∀ μ : ℤˣ,
      G.chekhovFockHom w (if c₁ ∨ c₂ then (0 : ChekhovFock R w T.side)
        else ChekhovFock.monomial w T.side
          (Pi.single (T.side (G.faceMap₁ g₁) k₁) (ε₁ : ℤ) +
            Pi.single (T.side (G.faceMap₁ g₁) l₁) (μ : ℤ) +
            Pi.single (T.side (G.faceMap₂ g₂) k₂) (ε₂ : ℤ))) =
        (if c₁ then 0 else ChekhovFock.monomial w T₁.side
          (Pi.single (T₁.side g₁ k₁) (ε₁ : ℤ) + Pi.single (T₁.side g₁ l₁) (μ : ℤ))) ⊗ₜ[R]
        (if c₂ then 0 else ChekhovFock.monomial w T₂.side
          (Pi.single (T₂.side g₂ l₂) (μ : ℤ) + Pi.single (T₂.side g₂ k₂) (ε₂ : ℤ))) := by
    intro c₁ c₂ _ _ k₁ k₂ hk₁ hk₂ μ
    by_cases hc₁ : c₁
    · rw [if_pos (Or.inl hc₁), if_pos hc₁, map_zero, TensorProduct.zero_tmul]
    by_cases hc₂ : c₂
    · rw [if_pos (Or.inr hc₂), if_pos hc₂, map_zero, TensorProduct.tmul_zero]
    rw [if_neg (not_or.2 ⟨hc₁, hc₂⟩), if_neg hc₁, if_neg hc₂, G.side_faceMap₁, G.side_faceMap₁,
      G.side_faceMap₂, G.chekhovFockHom_monomial, hg₁, hg₂]
    have e₁ : (Pi.single (G.edgeMap₁ (T₁.side g₁ k₁)) (ε₁ : ℤ) +
        Pi.single (G.edgeMap₁ G.edge₁) (μ : ℤ) +
        Pi.single (G.edgeMap₂ (T₂.side g₂ k₂)) (ε₂ : ℤ) : E → ℤ) ∘ G.edgeMap₁ =
        Pi.single (T₁.side g₁ k₁) (ε₁ : ℤ) + Pi.single G.edge₁ (μ : ℤ) := by
      have e := congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (G.single_comp_edgeMap₁ (T₁.side g₁ k₁) (ε₁ : ℤ)) (G.single_comp_edgeMap₁ G.edge₁ (μ : ℤ)))
        (G.single_edgeMap₂_comp_edgeMap₁ (h₂ k₂ hk₂) (ε₂ : ℤ))
      rw [add_zero] at e
      exact e
    have e₂ : (Pi.single (G.edgeMap₁ (T₁.side g₁ k₁)) (ε₁ : ℤ) +
        Pi.single (G.edgeMap₁ G.edge₁) (μ : ℤ) +
        Pi.single (G.edgeMap₂ (T₂.side g₂ k₂)) (ε₂ : ℤ) : E → ℤ) ∘ G.edgeMap₂ =
        Pi.single G.edge₂ (μ : ℤ) + Pi.single (T₂.side g₂ k₂) (ε₂ : ℤ) := by
      have e := congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (G.single_edgeMap₁_comp_edgeMap₂ (h₁ k₁ hk₁) (ε₁ : ℤ))
        (G.single_edgeMap₁_edge₁_comp_edgeMap₂ (μ : ℤ)))
        (G.single_comp_edgeMap₂ (T₂.side g₂ k₂) (ε₂ : ℤ))
      rw [zero_add] at e
      exact e
    rw [e₁, e₂]
  unfold crossValue
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  cases κ₁ <;> cases κ₂ <;> simp only [Bool.false_eq_true, if_false, if_true, cornerValue, hadd]
  · rw [add_comm (Pi.single (T₁.side g₁ l₁) (μ : ℤ) : E₁ → ℤ)]
    exact key (μ = -1 ∧ ε₁ = 1) (μ = -1 ∧ ε₂ = 1) _ _ (hne2 _) (hne2 _) μ
  · rw [add_comm (Pi.single (T₁.side g₁ l₁) (μ : ℤ) : E₁ → ℤ),
      add_comm (Pi.single (T₂.side g₂ (l₂ + 1)) (ε₂ : ℤ) : E₂ → ℤ)]
    exact key (μ = -1 ∧ ε₁ = 1) (ε₂ = -1 ∧ μ = 1) _ _ (hne2 _) (hne1 _) μ
  · exact key (ε₁ = -1 ∧ μ = 1) (μ = -1 ∧ ε₂ = 1) _ _ (hne1 _) (hne2 _) μ
  · rw [add_comm (Pi.single (T₂.side g₂ (l₂ + 1)) (ε₂ : ℤ) : E₂ → ℤ)]
    exact key (ε₁ = -1 ∧ μ = 1) (ε₂ = -1 ∧ μ = 1) _ _ (hne1 _) (hne1 _) μ

/-- **A square with its diagonal is a disjoint union of triangles with two sides glued.**  Let
the side `l₁` of the face `g₁` and the side `l₂` of the face `g₂` of a triangulation carry the
same label, and let no other two sides carry the same label.  Then there is a triangulation
with the same faces, no two sides of which carry the same label, such that the given labelling
is obtained from its labelling by identifying the labels of these two sides. -/
theorem exists_glueEdge_eq_of_base {S : Type*} [TopologicalSpace S] {F : Type v} {E : Type t}
    [Small.{u} F] (lam : IdealTriangulation S F E) {g₁ g₂ : F} {l₁ l₂ : Fin 3}
    (hg : (g₁, l₁) ≠ (g₂, l₂)) (hd : lam.side g₁ l₁ = lam.side g₂ l₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 →
      p = q ∨ (p = (g₁, l₁) ∧ q = (g₂, l₂)) ∨ (p = (g₂, l₂) ∧ q = (g₁, l₁))) :
    ∃ (S₀ : Type u) (_ : TopologicalSpace S₀) (lam₀ : IdealTriangulation S₀ F (Option E))
      (hne : lam₀.side g₁ l₁ ≠ lam₀.side g₂ l₂) (σ : {a : Option E // a ≠ lam₀.side g₂ l₂} ≃ E),
      (Function.Injective fun p : F × Fin 3 => lam₀.side p.1 p.2) ∧
        ∀ f k, lam.side f k = σ (glueEdge hne (lam₀.side f k)) := by
  classical
  have hfin := lam.finite_faces
  let side₀ : Shrink.{u} F → Fin 3 → Option E := fun i k =>
    if ((equivShrink F).symm i, k) = (g₂, l₂) then none
    else some (lam.side ((equivShrink F).symm i) k)
  have hside₀ : ∀ f k, side₀ (equivShrink F f) k =
      if (f, k) = (g₂, l₂) then none else some (lam.side f k) := fun f k => by
    simp only [side₀, Equiv.symm_apply_apply]
  have hinj₀ : ∀ p q : F × Fin 3,
      side₀ (equivShrink F p.1) p.2 = side₀ (equivShrink F q.1) q.2 → p = q := by
    intro p q hpq
    rw [hside₀, hside₀] at hpq
    by_cases hp : p = (g₂, l₂) <;> by_cases hq : q = (g₂, l₂)
    · exact hp.trans hq.symm
    · rw [if_pos hp, if_neg hq] at hpq
      exact absurd hpq.symm (Option.some_ne_none _)
    · rw [if_neg hp, if_pos hq] at hpq
      exact absurd hpq (Option.some_ne_none _)
    · rw [if_neg hp, if_neg hq] at hpq
      rcases hbase p q (Option.some.inj hpq) with e | ⟨-, e⟩ | ⟨e, -⟩
      · exact e
      · exact absurd e hq
      · exact absurd e hp
  have hle₀ : SideLeTwo side₀ := by
    intro p q r hpq _
    refine Or.inl ?_
    have e := hinj₀ ((equivShrink F).symm p.1, p.2) ((equivShrink F).symm q.1, q.2)
      (by simpa only [Equiv.apply_symm_apply] using hpq)
    exact Prod.ext ((equivShrink F).symm.injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have hsurj₀ : ∀ e, ∃ i k, side₀ i k = e := by
    rintro (_ | a)
    · exact ⟨equivShrink F g₂, l₂, by rw [hside₀, if_pos rfl]⟩
    · obtain ⟨f, k, rfl⟩ := lam.side_surjective a
      by_cases hfk : (f, k) = (g₂, l₂)
      · refine ⟨equivShrink F g₁, l₁, ?_⟩
        rw [hside₀, if_neg hg, hd, ← (Prod.mk.inj hfk).1, ← (Prod.mk.inj hfk).2]
      · exact ⟨equivShrink F f, k, by rw [hside₀, if_neg hfk]⟩
  let lam₀ : IdealTriangulation (IdealRealization side₀) F (Option E) :=
    ofSideEquiv side₀ (equivShrink F) hfin hsurj₀ hle₀
  have hs : ∀ f k, lam₀.side f k = if (f, k) = (g₂, l₂) then none else some (lam.side f k) :=
    hside₀
  have h₁ : lam₀.side g₁ l₁ = some (lam.side g₁ l₁) := by rw [hs, if_neg hg]
  have h₂ : lam₀.side g₂ l₂ = none := by rw [hs, if_pos rfl]
  have hne : lam₀.side g₁ l₁ ≠ lam₀.side g₂ l₂ := by
    rw [h₁, h₂]
    exact Option.some_ne_none _
  let σ : {a : Option E // a ≠ lam₀.side g₂ l₂} ≃ E :=
    { toFun := fun a =>
        Option.get a.1 (Option.ne_none_iff_isSome.1 fun hn => a.2 (hn.trans h₂.symm))
      invFun := fun e => ⟨some e, fun hn => Option.some_ne_none e (hn.trans h₂)⟩
      left_inv := fun a => Subtype.ext (Option.some_get _)
      right_inv := fun e => rfl }
  refine ⟨IdealRealization side₀, inferInstance, lam₀, hne, σ, fun p q hpq => hinj₀ p q hpq,
    fun f k => ?_⟩
  rw [← Equiv.symm_apply_eq]
  refine Subtype.ext ?_
  change some (lam.side f k) = (glueEdge hne (lam₀.side f k) : Option E)
  by_cases hfk : (f, k) = (g₂, l₂)
  · have e : lam₀.side f k = lam₀.side g₂ l₂ := by
      rw [(Prod.mk.inj hfk).1, (Prod.mk.inj hfk).2]
    rw [e, glueEdge_right]
    change some (lam.side f k) = lam₀.side g₁ l₁
    rw [h₁, hd, (Prod.mk.inj hfk).1, (Prod.mk.inj hfk).2]
  · have e : lam₀.side f k ≠ lam₀.side g₂ l₂ := by
      rw [hs, if_neg hfk, h₂]
      exact Option.some_ne_none _
    rw [glueEdge_of_ne hne e]
    change some (lam.side f k) = lam₀.side f k
    rw [hs, if_neg hfk]

end Surface.IdealTriangulation

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

section Transfer

variable {S₁ S₂ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {F₁ F₂ : Type v} {E₁ E₂ : Type t} [Fintype F₁]
  [Fintype F₂] {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}

/-- **Transfer of a vertical arc between triangulations with the same pattern.**  Let the faces
and the edges of two smooth triangulated surfaces correspond through bijections `τ` and `σ`
which respect the sides of the faces.  For every vertical arc of the first surface between two
edges there is a vertical arc of the second surface between the corresponding edges, with the
same states, at which the quantum trace is the image under the relabelling map of the quantum
trace at the first arc. -/
theorem exists_isVerticalArc_relabel (hTr : IsQuantumTrace w Tr)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂) (σ : E₁ ≃ E₂) (τ : F₁ ≃ F₂)
    (hside : ∀ f k, lam₂.side (τ f) (k + (fun _ => (0 : Fin 3)) f) = σ (lam₁.side f k))
    {M : StatedSurfaceTangle (𝓡∂ 2) S₁} {p₁ p₂ : S₁ × ℝ} {ε₁ ε₂ : ℤˣ}
    (hM : M.IsVerticalArc p₁ p₂ ε₁ ε₂) {e e' : E₁} (he : p₁.1 ∈ lam₁.edgeSet e)
    (he' : p₂.1 ∈ lam₁.edgeSet e') :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) S₂) (q₁ q₂ : S₂ × ℝ), K.IsVerticalArc q₁ q₂ ε₁ ε₂ ∧
      q₁.1 ∈ lam₂.edgeSet (σ e) ∧ q₂.1 ∈ lam₂.edgeSet (σ e') ∧
      (Tr S₂ o₂ F₂ E₂ lam₂ h₂ (op (CoarseStatedSkein.mk o₂ R _ K)) :
          ChekhovFock R w lam₂.side) =
        ChekhovFock.relabel w lam₁.side lam₂.side σ τ (fun _ => 0) hside
          (Tr S₁ o₁ F₁ E₁ lam₁ h₁ (op (CoarseStatedSkein.mk o₁ R _ M)) :
            ChekhovFock R w lam₁.side) := by
  obtain ⟨j, hj, hedge, hval⟩ := exists_isMarkedEmbedding_relabel hTr h₁ h₂ σ τ hside
  exact ⟨M.mapEmbedding hj, (j p₁.1, p₁.2), (j p₂.1, p₂.2),
    StatedTangle.IsVerticalArc.mapEmbedding hj hM, hedge e ▸ mem_image_of_mem j he,
    hedge e' ▸ mem_image_of_mem j he', hval M⟩

end Transfer

section Square

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam : Surface.IdealTriangulation S F E}

/-- **An arc across the diagonal of a square and its quantum trace.**  Let the side `l₁` of the
face `g₁` and the side `l₂` of another face `g₂` of a smooth triangulated surface carry the
same label, no other two sides carrying the same label.  For each choice of one of the two other
sides of `g₁` and of one of the two other sides of `g₂`, and all states `ε₁`, `ε₂`, there is a
vertical arc from the first side, with the state `ε₁`, to the second, with the state `ε₂`, at
which a quantum trace has the value `Skein.IsQuantumTrace.crossValue`. -/
theorem exists_isVerticalArc_coe_apply_eq_crossValue (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) {g₁ g₂ : F} (hg : g₁ ≠ g₂) {l₁ l₂ : Fin 3}
    (hd : lam.side g₁ l₁ = lam.side g₂ l₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 →
      p = q ∨ (p = (g₁, l₁) ∧ q = (g₂, l₂)) ∨ (p = (g₂, l₂) ∧ q = (g₁, l₁)))
    (κ₁ κ₂ : Bool) (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ lam.edgeSet (lam.side g₁ (if κ₁ then l₁ + 1 else l₁ + 2)) ∧
      p₂.1 ∈ lam.edgeSet (lam.side g₂ (if κ₂ then l₂ + 1 else l₂ + 2)) ∧
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        crossValue w lam.side g₁ l₁ κ₁ g₂ l₂ κ₂ ε₁ ε₂ := by
  classical
  have : Small.{u} F := Countable.toSmall F
  obtain ⟨S₀, _, lam₀, hne, σ, hinj, hσ⟩ :=
    lam.exists_glueEdge_eq_of_base (fun e => hg (Prod.mk.inj e).1) hd hbase
  have hb₁ := isBoundaryEdge_of_injective hinj (lam₀.side g₁ l₁)
  have hb₂ := isBoundaryEdge_of_injective hinj (lam₀.side g₂ l₂)
  have : Fact (SideLeTwo (lam₀.shrinkGluedSide hne)) :=
    ⟨lam₀.sideLeTwo_shrinkGluedSide hne hb₁ hb₂⟩
  have hQ := isSmooth_shrinkGlued hne hb₁ hb₂
  -- the glued surface as the gluing of the face `g₂` to the other faces
  set G := partGluing hne (· ≠ g₂) hinj ⟨g₁, hg, l₁, rfl⟩ ⟨g₂, not_not.2 rfl, l₂, rfl⟩
  have : Subsingleton {f : F // ¬ f ≠ g₂} :=
    ⟨fun a b => Subtype.ext ((not_not.1 a.2).trans (not_not.1 b.2).symm)⟩
  have hpinj := part_side_injective (· ≠ g₂) hinj
  have hpinj₂ := part_side_injective (fun f => ¬ f ≠ g₂) hinj
  have hg₁ : (lam₀.part (· ≠ g₂)).side ⟨g₁, hg⟩ l₁ = G.edge₁ :=
    Subtype.ext (lam₀.part_side _ _ _)
  have hg₂ : (lam₀.part fun f => ¬ f ≠ g₂).side ⟨g₂, not_not.2 rfl⟩ l₂ = G.edge₂ :=
    Subtype.ext (lam₀.part_side _ _ _)
  obtain ⟨M, p₁, p₂, hM, hp₁, hp₂, hval⟩ := exists_isVerticalArc_chekhovFockHom_cross hTr
    (lam₀.isSmooth_part _) (lam₀.isSmooth_part _) hQ G (contMDiff_partMap hne _)
    (preserves_partMap hne _) (contMDiff_partMap hne _) (preserves_partMap hne _)
    (equivShrink F).injective (fun f x => rfl) hpinj hpinj₂ ⟨g₁, hg⟩ l₁ hg₁
    ⟨g₂, not_not.2 rfl⟩ l₂ hg₂
    (fun k K q₁ q₂ δ₁ δ₂ hK hq₁ hq₂ => coe_apply_mk_of_isVerticalArc_of_injective hTr
      (lam₀.isSmooth_part _) hpinj _ k hK hq₁ hq₂) κ₁ κ₂ ε₁ ε₂
  rw [G.image_edgeSet₁] at hp₁
  rw [G.image_edgeSet₂] at hp₂
  have hvalQ : (Tr _ _ F _ (lam₀.shrinkGlued hne hb₁ hb₂) hQ
      (op (CoarseStatedSkein.mk _ R _ M)) : ChekhovFock R w (lam₀.shrinkGlued hne hb₁ hb₂).side) =
      crossValue w (lam₀.shrinkGlued hne hb₁ hb₂).side g₁ l₁ κ₁ g₂ l₂ κ₂ ε₁ ε₂ := by
    apply G.chekhovFockHom_injective w
    rw [hval]
    exact (G.chekhovFockHom_crossValue w ⟨g₁, hg⟩ l₁ ⟨g₂, not_not.2 rfl⟩ l₂ hg₁ hg₂
      (fun k hk e => hk (Prod.mk.inj (hpinj (a₁ := (⟨g₁, hg⟩, k)) (a₂ := (⟨g₁, hg⟩, l₁))
        (e.trans hg₁.symm))).2)
      (fun k hk e => hk (Prod.mk.inj (hpinj₂ (a₁ := (⟨g₂, not_not.2 rfl⟩, k))
        (a₂ := (⟨g₂, not_not.2 rfl⟩, l₂)) (e.trans hg₂.symm))).2) κ₁ κ₂ ε₁ ε₂).symm
  have hside : ∀ f k, lam.side (Equiv.refl F f) (k + (fun _ => (0 : Fin 3)) f) =
      σ ((lam₀.shrinkGlued hne hb₁ hb₂).side f k) := fun f k => by
    rw [lam₀.shrinkGlued_side hne hb₁ hb₂, ← hσ, add_zero]
    rfl
  obtain ⟨K, q₁, q₂, hK, hq₁, hq₂, hKval⟩ :=
    exists_isVerticalArc_relabel hTr hQ h σ (Equiv.refl F) hside hM hp₁ hp₂
  refine ⟨K, q₁, q₂, hK, ?_, ?_, ?_⟩
  · have e : σ (G.edgeMap₁ ((lam₀.part (· ≠ g₂)).side ⟨g₁, hg⟩ (if κ₁ then l₁ + 1 else l₁ + 2))) =
        lam.side g₁ (if κ₁ then l₁ + 1 else l₁ + 2) :=
      (congrArg (fun a => σ (glueEdge hne a)) (lam₀.part_side (· ≠ g₂) ⟨g₁, hg⟩ _)).trans
        (hσ _ _).symm
    rw [← e]
    exact hq₁
  · have e : σ (G.edgeMap₂ ((lam₀.part fun f => ¬ f ≠ g₂).side ⟨g₂, not_not.2 rfl⟩
        (if κ₂ then l₂ + 1 else l₂ + 2))) = lam.side g₂ (if κ₂ then l₂ + 1 else l₂ + 2) :=
      (congrArg (fun a => σ (glueEdge hne a))
        (lam₀.part_side (fun f => ¬ f ≠ g₂) ⟨g₂, not_not.2 rfl⟩ _)).trans (hσ _ _).symm
    rw [← e]
    exact hq₂
  · rw [hKval, hvalQ, relabel_crossValue]
    rfl

/-- **An arc around a corner of a square and its quantum trace.**  Let the side `l₁` of the
face `g₁` and the side `l₂` of another face `g₂` of a smooth triangulated surface carry the
same label, no other two sides carrying the same label.  For all states `ε₁`, `ε₂` there is a
vertical arc from the side `l₁ + 2` of `g₁`, with the state `ε₁`, to its side `l₁ + 1`, with
the state `ε₂`, at which a quantum trace has the corner value of the Elementary Cases. -/
theorem exists_isVerticalArc_coe_apply_eq_cornerValue (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) {g₁ g₂ : F} (hg : g₁ ≠ g₂) {l₁ l₂ : Fin 3}
    (hd : lam.side g₁ l₁ = lam.side g₂ l₂)
    (hbase : ∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 →
      p = q ∨ (p = (g₁, l₁) ∧ q = (g₂, l₂)) ∨ (p = (g₂, l₂) ∧ q = (g₁, l₁)))
    (ε₁ ε₂ : ℤˣ) :
    ∃ (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ), K.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ lam.edgeSet (lam.side g₁ (l₁ + 2)) ∧ p₂.1 ∈ lam.edgeSet (lam.side g₁ (l₁ + 1)) ∧
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        cornerValue w lam.side g₁ (l₁ + 1) ε₁ ε₂ := by
  classical
  have hadd : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  have hne1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hne2 : ∀ j : Fin 3, j + 2 ≠ j := by decide
  have : Small.{u} F := Countable.toSmall F
  obtain ⟨S₀, _, lam₀, hne, σ, hinj, hσ⟩ :=
    lam.exists_glueEdge_eq_of_base (fun e => hg (Prod.mk.inj e).1) hd hbase
  have hb₁ := isBoundaryEdge_of_injective hinj (lam₀.side g₁ l₁)
  have hb₂ := isBoundaryEdge_of_injective hinj (lam₀.side g₂ l₂)
  have : Fact (SideLeTwo (lam₀.shrinkGluedSide hne)) :=
    ⟨lam₀.sideLeTwo_shrinkGluedSide hne hb₁ hb₂⟩
  have hQ := isSmooth_shrinkGlued hne hb₁ hb₂
  -- the glued surface as the gluing of the face `g₂` to the other faces
  set G := partGluing hne (· ≠ g₂) hinj ⟨g₁, hg, l₁, rfl⟩ ⟨g₂, not_not.2 rfl, l₂, rfl⟩
  have : Subsingleton {f : F // ¬ f ≠ g₂} :=
    ⟨fun a b => Subtype.ext ((not_not.1 a.2).trans (not_not.1 b.2).symm)⟩
  have hpinj := part_side_injective (· ≠ g₂) hinj
  have hpinj₂ := part_side_injective (fun f => ¬ f ≠ g₂) hinj
  have hg₁ : (lam₀.part (· ≠ g₂)).side ⟨g₁, hg⟩ l₁ = G.edge₁ :=
    Subtype.ext (lam₀.part_side _ _ _)
  have hm : ∀ k, k ≠ l₁ → (lam₀.part (· ≠ g₂)).side ⟨g₁, hg⟩ k ≠ G.edge₁ := fun k hk e =>
    hk (Prod.mk.inj (hpinj (a₁ := (⟨g₁, hg⟩, k)) (a₂ := (⟨g₁, hg⟩, l₁)) (e.trans hg₁.symm))).2
  obtain ⟨M, p₁, p₂, hM, hp₁, hp₂, hval⟩ := exists_isVerticalArc_chekhovFockHom_corner hTr
    (lam₀.isSmooth_part _) (lam₀.isSmooth_part _) hQ G (contMDiff_partMap hne _)
    (preserves_partMap hne _) (contMDiff_partMap hne _) (preserves_partMap hne _)
    (equivShrink F).injective (fun f x => rfl) hpinj hpinj₂ ⟨g₁, hg⟩ (l₁ + 1) (hm _ (hne1 _))
    (hm _ (by rw [hadd]; exact hne2 _)) ⟨g₂, not_not.2 rfl⟩
    (fun k K q₁ q₂ δ₁ δ₂ hK hq₁ hq₂ => coe_apply_mk_of_isVerticalArc_of_injective hTr
      (lam₀.isSmooth_part _) hpinj _ k hK hq₁ hq₂) ε₁ ε₂
  rw [G.image_edgeSet₁] at hp₁ hp₂
  have hvalQ : (Tr _ _ F _ (lam₀.shrinkGlued hne hb₁ hb₂) hQ
      (op (CoarseStatedSkein.mk _ R _ M)) : ChekhovFock R w (lam₀.shrinkGlued hne hb₁ hb₂).side) =
      cornerValue w (lam₀.shrinkGlued hne hb₁ hb₂).side g₁ (l₁ + 1) ε₁ ε₂ := by
    apply G.chekhovFockHom_injective w
    rw [hval]
    exact (G.chekhovFockHom_cornerValue w ⟨g₁, hg⟩ (l₁ + 1) ε₁ ε₂
      (hm _ (by rw [hadd]; exact hne2 _)) (hm _ (hne1 _))).symm
  have hside : ∀ f k, lam.side (Equiv.refl F f) (k + (fun _ => (0 : Fin 3)) f) =
      σ ((lam₀.shrinkGlued hne hb₁ hb₂).side f k) := fun f k => by
    rw [lam₀.shrinkGlued_side hne hb₁ hb₂, ← hσ, add_zero]
    rfl
  obtain ⟨K, q₁, q₂, hK, hq₁, hq₂, hKval⟩ :=
    exists_isVerticalArc_relabel hTr hQ h σ (Equiv.refl F) hside hM hp₁ hp₂
  have he : ∀ k, σ (G.edgeMap₁ ((lam₀.part (· ≠ g₂)).side ⟨g₁, hg⟩ k)) = lam.side g₁ k :=
    fun k => (congrArg (fun a => σ (glueEdge hne a))
      (lam₀.part_side (· ≠ g₂) ⟨g₁, hg⟩ k)).trans (hσ _ _).symm
  rw [he, hadd] at hq₁
  rw [he] at hq₂
  refine ⟨K, q₁, q₂, hK, hq₁, hq₂, ?_⟩
  rw [hKval, hvalQ, relabel_cornerValue]
  rfl

end Square

end IsQuantumTrace

end Skein
