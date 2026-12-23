/-
The attaching links of Morse functions and the nodes of the proof of Morse functions.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Lemmas.Links5.Proofs.Cerf.FieldNodeExists
import Canon.Lemmas.Links5.Proofs.Cerf.GradientLike

/-!
# Attaching links of Morse functions

Up to isotopies the attaching links of Morse functions on a closed four-manifold are the nodes of
the proof of these.  The proof asks less of the field at the critical points: it is linear in some
chart there, but the function need not be in normal form in this chart.  So a node of the proof of a
Morse function shows an attaching link of another Morse function with the same critical points.

## Main results

* `Links5.Cerf.exists_isNodeOf`: an attaching link of a Morse function is a node of the proof.
* `Links5.Cerf.exists_isNodeOf_of_isNodeOf`: a node of the proof of a Morse function is an attaching
  link of one.
-/

open Set Filter Function HandleCalculus.Cerf Canon
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {f : M → ℝ} {A B : Node M}

/-- Two nodes of the proof of one field with one function are isotopic. -/
theorem eqvGen_isProofIsotopy_of_cut_eq {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    (hA : IsFieldNode X φ A) (hB : IsFieldNode X φ B) (hcut : B.cut = A.cut) :
    Relation.EqvGen IsProofIsotopy A B := by
  obtain ⟨e, ε, θ, τ, δ, F, hετ, hTs, hδ, hδ1, hFs, hF, hF0, hF1, -⟩ := exists_track hA hB hcut
  set A₁ : Node M := A.withTube fun i p => A.tube i (ε i * p.1, τ i p.2)
  have hreg₁ : A₁.IsRegular := hA.isRegular.withTube hTs
  have hrep₁ : A.IsReparam A₁ := ⟨rfl, rfl, Equiv.refl _,
    fun i => ⟨0, ε i, τ i, (hετ i).1, (hετ i).2, fun s w => by simp only [zero_add]; rfl⟩⟩
  have hreg₁' := (Node.isKeptMove_shrink hreg₁ hδ hδ1).2.1
  have hregB := (Node.isKeptMove_shrink hB.isRegular hδ hδ1).2.1
  set A₂ : Node M := (A₁.shrink δ).withTube (F 1)
  have hreg₂ : A₂.IsRegular := hreg₁'.withTube (hF 1)
  have hiso : (A₁.shrink δ).IsTubeIsotopy A₂ :=
    ⟨rfl, rfl, Equiv.refl _, F, hFs, hF, funext fun i => funext (hF0 i), fun i => rfl⟩
  have hrep : A₂.IsReparam (B.shrink δ) := by
    refine ⟨congrArg (fun h : M → ℝ => {x | h x < 0}) hcut,
      congrArg (fun h : M → ℝ => {x | h x = 0}) hcut, e,
      fun i => ⟨-θ i, 1, id, .inl rfl, .inl rfl, fun s w => ?_⟩⟩
    refine ((hF1 i (-θ i + 1 * s, w)).trans ?_).symm
    simp only [one_mul, add_neg_cancel_left]
    rfl
  exact .trans _ _ _ (.rel _ _ ⟨hA.isRegular, hreg₁, .inr (.inr hrep₁)⟩) (.trans _ _ _
    (.rel _ _ ⟨hreg₁, hreg₁', .inr (.inl (Node.isTubeIsotopy_shrink hreg₁ hδ hδ1))⟩)
    (.trans _ _ _ (.rel _ _ ⟨hreg₁', hreg₂, .inr (.inl hiso)⟩) (.trans _ _ _
      (.rel _ _ ⟨hreg₂, hregB, .inr (.inr hrep)⟩) (.symm _ _ (.rel _ _
        ⟨hB.isRegular, hregB, .inr (.inl (Node.isTubeIsotopy_shrink hB.isRegular hδ hδ1))⟩)))))

/-- Two nodes of the proof of one field with one level are isotopic. -/
theorem eqvGen_isProofIsotopy_of_level_eq {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    (hA : IsFieldNode X φ A) (hB : IsFieldNode X φ B) (hlow : B.low = A.low)
    (hlev : B.level = A.level) : Relation.EqvGen IsProofIsotopy A B := by
  have hC : IsFieldNode X φ ⟨B.cut, A.count, A.tube⟩ := ⟨hB.contMDiff_field, hB.isFlow,
    hB.isLinearZero, hB.isFlowCut, hB.neg_iff, hB.noConnection, hlev.symm ▸ hA.isTubeSystem,
    hA.exists_boxes⟩
  exact .trans _ _ _ (.rel _ _ ⟨hA.isRegular, hC.isRegular, .inr (.inr ⟨hlow, hlev, Equiv.refl _,
    fun i => ⟨0, 1, id, .inl rfl, .inl rfl, fun s w => by rw [zero_add, one_mul]; rfl⟩⟩)⟩)
    (eqvGen_isProofIsotopy_of_cut_eq hC hB rfl)

variable [CompactSpace M] [T2Space M]

/-- **An attaching link of a Morse function is a node of the proof of it**, up to an isotopy of the
tubes in the level. -/
theorem exists_isNodeOf {N : Published5.Cerf.AttachingLink M}
    (h : Published5.Cerf.HasAttachingLink f N) :
    ∃ A B : Node M, IsNodeOf f A ∧ A.cut = N.cut ∧ Shows B N ∧ A.IsTubeIsotopy B := by
  obtain ⟨X, hX⟩ := h
  have hpg := isPseudoGradient_half hX.isPseudoGradient
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hpg.contMDiff_field
  obtain ⟨A, B, hA, h⟩ := exists_isFieldNode hX hφ
  exact ⟨A, B, ⟨half X, φ, hpg, hA⟩, h⟩

/-- **A node of the proof of a Morse function is an attaching link of a Morse function** with the
same critical points, up to isotopies. -/
theorem exists_isNodeOf_of_isNodeOf (hf : IsMorseFunction (𝓡 4) f) (h : IsNodeOf f A) :
    ∃ (g : M → ℝ) (N : Published5.Cerf.AttachingLink M) (B : Node M),
      (∀ p, IsCriticalPoint (𝓡 4) g p ↔ IsCriticalPoint (𝓡 4) f p) ∧
        Published5.Cerf.HasAttachingLink g N ∧ (∀ x, N.cut x < 0 ↔ A.cut x < 0) ∧
          (∀ x, N.cut x = 0 ↔ A.cut x = 0) ∧ Shows B N ∧ Relation.EqvGen IsProofIsotopy A B := by
  obtain ⟨Y, φ, hY, hA⟩ := h
  obtain ⟨g, hg, hgY, hcrit⟩ := exists_isGradientLike hf hY hA.isLinearZero
  have hX := isPseudoGradient_of_isGradientLike hg hgY
  have e : half (fun x => (2 : ℝ) • (Y x : TangentSpace (𝓡 4) x)) = Y :=
    funext fun x => inv_smul_smul₀ (two_ne_zero (α := ℝ)) (Y x)
  obtain ⟨N, hN, hneg, hzero⟩ := exists_isFieldNode_of_cut hX (e.symm ▸ hA.isFlow)
    (e.symm ▸ hA.isFlowCut) (e.symm ▸ hA.neg_iff) (e.symm ▸ hA.noConnection)
  obtain ⟨A', B, hA', hcut', hB, hAB⟩ := exists_isFieldNode hN (e.symm ▸ hA.isFlow)
  rw [e] at hA'
  exact ⟨g, N, B, fun p => (hcrit p).trans hY.eq_zero_iff, ⟨_, hN⟩, hneg, hzero, hB, .trans _ _ _
    (eqvGen_isProofIsotopy_of_level_eq hA hA'
      (Set.ext fun x => (congrFun hcut' x ▸ hneg x : A'.cut x < 0 ↔ A.cut x < 0))
      (Set.ext fun x => (congrFun hcut' x ▸ hzero x : A'.cut x = 0 ↔ A.cut x = 0)))
    (.rel _ _ ⟨hA'.isRegular, hB.isRegular, .inr (.inl hAB)⟩)⟩

end Links5.Cerf
