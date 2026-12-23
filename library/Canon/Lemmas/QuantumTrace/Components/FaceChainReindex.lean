import Canon.Lemmas.QuantumTrace.Components.FaceChain

/-!
# Re-indexing a sequence of straight diagonal exchanges and face-wise isotopies

An ideal triangulation is determined by its table of sides and by the characteristic maps of
its faces.  Hence re-indexing the faces and the edges of an ideal triangulation along
bijections commutes with the straight diagonal exchange, and a sequence of straight diagonal
exchanges and face-wise isotopies (`Surface.IdealTriangulation.IsFaceMoveChain`) between two
ideal triangulations can be found after re-indexing their faces and their edges by other sets,
for instance the faces by an initial segment of the natural numbers.

## Main statements

* `Surface.IdealTriangulation.ext_faceMap`: two ideal triangulations with the same sides and
  the same characteristic maps of the faces are equal.
* `Surface.IdealTriangulation.reindexBoth_diagonalExchange`: re-indexing commutes with the
  straight diagonal exchange.
* `Surface.IdealTriangulation.IsFaceMoveChain.reindexBoth`,
  `Surface.IdealTriangulation.IsFaceMoveChain.of_reindexBoth`: a sequence between two
  triangulations gives a sequence between the re-indexed triangulations, and conversely.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E F₁ E₁ : Type*}

/-- **An ideal triangulation is determined by its sides and its faces.**  Two ideal
triangulations of the same surface with the same table of sides and the same characteristic
maps of the faces are equal. -/
theorem ext_faceMap {T T' : IdealTriangulation S F E} (hs : T.side = T'.side)
    (hf : ∀ f x, T.faceMap f x = T'.faceMap f x) : T = T' := by
  obtain ⟨side, h1, h2, h3, g⟩ := T
  obtain ⟨side', h1', h2', h3', g'⟩ := T'
  have hs' : side = side' := hs
  subst hs'
  have hg : g = g' := Homeomorph.ext fun z => Quot.inductionOn z fun p => hf p.1 p.2
  subst hg
  rfl

/-- Re-indexing an ideal triangulation and then re-indexing it back gives it again. -/
theorem reindexBoth_reindexBoth_symm (T : IdealTriangulation S F E) (φ : F₁ ≃ F) (ψ : E₁ ≃ E) :
    (T.reindexBoth φ ψ).reindexBoth φ.symm ψ.symm = T := by
  refine ext_faceMap (funext fun f => funext fun k => ?_) fun f x => ?_
  · rw [reindexBoth_side, reindexBoth_side, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  · rw [reindexBoth_faceMap, reindexBoth_faceMap, Equiv.apply_symm_apply]

/-- **Re-indexing commutes with the straight diagonal exchange.**  The straight diagonal
exchange of a re-indexed ideal triangulation, in the square of the faces `g₁` and `g₂`, is the
re-indexed straight diagonal exchange in the square of the corresponding faces. -/
theorem reindexBoth_diagonalExchange [DecidableEq F] [DecidableEq F₁]
    (T : IdealTriangulation S F E) (φ : F₁ ≃ F) (ψ : E₁ ≃ E) {f₁ f₂ : F} {g₁ g₂ : F₁}
    {k₁ k₂ : Fin 3} (h₁ : φ g₁ = f₁) (h₂ : φ g₂ = f₂) (hf : f₁ ≠ f₂)
    (hd : T.side f₁ k₁ = T.side f₂ k₂) (hg : g₁ ≠ g₂)
    (hd' : (T.reindexBoth φ ψ).side g₁ k₁ = (T.reindexBoth φ ψ).side g₂ k₂) :
    (T.diagonalExchange hf hd).reindexBoth φ ψ = (T.reindexBoth φ ψ).diagonalExchange hg hd' := by
  subst h₁ h₂
  refine ext_faceMap (funext fun f => funext fun k => ?_) fun f x => ?_
  · change ψ.symm (flipSide T.side (φ g₁) k₁ (φ g₂) k₂ (φ f) k) =
      flipSide (fun f k => ψ.symm (T.side (φ f) k)) g₁ k₁ g₂ k₂ f k
    unfold flipSide
    simp only [φ.apply_eq_iff_eq]
    split_ifs <;> rfl
  · rw [reindexBoth_faceMap, diagonalExchange_faceMap, diagonalExchange_faceMap]
    by_cases e1 : f = g₁
    · subst e1
      rw [DiagonalExchange.face_fst, DiagonalExchange.face_fst]
      split_ifs <;> rfl
    · by_cases e2 : f = g₂
      · subst e2
        rw [DiagonalExchange.face_snd hf, DiagonalExchange.face_snd hg]
        split_ifs <;> rfl
      · rw [DiagonalExchange.face_of_ne (fun e => e1 (φ.injective e))
          fun e => e2 (φ.injective e), DiagonalExchange.face_of_ne e1 e2]
        rfl

/-- Ideal triangulations that are isotopic face by face stay so when their faces and their
edges are re-indexed along the same bijections. -/
theorem IsFaceIsotopic.reindexBoth {T T' : IdealTriangulation S F E} {σ : E ≃ E} {τ : F ≃ F}
    {r : F → Fin 3} (h : T.IsFaceIsotopic T' σ τ r) (φ : F₁ ≃ F) (ψ : E₁ ≃ E) :
    (T.reindexBoth φ ψ).IsFaceIsotopic (T'.reindexBoth φ ψ) (ψ.trans (σ.trans ψ.symm))
      (φ.trans (τ.trans φ.symm)) fun f => r (φ f) := by
  obtain ⟨hside, g, hg, hedge, hface⟩ := h
  refine ⟨fun f k => ?_, g, hg, fun e => ?_, fun f => ?_⟩
  · rw [reindexBoth_side, reindexBoth_side, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      hside]
  · rw [reindexBoth_edgeSet, reindexBoth_edgeSet, hedge, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  · obtain ⟨ψ', hψ, hψs⟩ := hface (φ f)
    refine ⟨ψ', fun x => ?_, hψs⟩
    rw [reindexBoth_faceMap, reindexBoth_faceMap, hψ, Equiv.trans_apply, Equiv.trans_apply,
      Equiv.apply_symm_apply]

section Chain

variable [DecidableEq F] [DecidableEq F₁]

/-- **A sequence between two ideal triangulations gives a sequence between the re-indexed
triangulations.**  The faces and the edges of all the triangulations of the sequence are
re-indexed along the same bijections. -/
theorem IsFaceMoveChain.reindexBoth {P : IdealTriangulation S F E → Prop}
    {P₁ : IdealTriangulation S F₁ E₁ → Prop} (φ : F₁ ≃ F) (ψ : E₁ ≃ E)
    (hP : ∀ T, P T → P₁ (T.reindexBoth φ ψ)) {T T' : IdealTriangulation S F E}
    (h : IsFaceMoveChain P T T') :
    IsFaceMoveChain P₁ (T.reindexBoth φ ψ) (T'.reindexBoth φ ψ) := by
  induction h with
  | exchange T f₁ k₁ f₂ k₂ hf hd hT hT' =>
    have hg : φ.symm f₁ ≠ φ.symm f₂ := fun e => hf (φ.symm.injective e)
    have hd' : (T.reindexBoth φ ψ).side (φ.symm f₁) k₁ =
        (T.reindexBoth φ ψ).side (φ.symm f₂) k₂ := by
      rw [reindexBoth_side, reindexBoth_side, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        hd]
    have key := T.reindexBoth_diagonalExchange φ ψ (φ.apply_symm_apply f₁)
      (φ.apply_symm_apply f₂) hf hd hg hd'
    rw [key]
    exact IsFaceMoveChain.exchange _ _ k₁ _ k₂ hg hd' (hP T hT) (key ▸ hP _ hT')
  | reindex T T' σ τ r hT hT' hiso =>
    exact IsFaceMoveChain.reindex _ _ _ _ _ (hP T hT) (hP T' hT') (hiso.reindexBoth φ ψ)
  | trans T T' T'' _ _ ih ih' => exact IsFaceMoveChain.trans _ _ _ ih ih'

/-- **A sequence between the re-indexed triangulations gives a sequence between the
triangulations.**  To join two ideal triangulations by a sequence of straight diagonal exchanges
and face-wise isotopies in a class, it is enough to join them after re-indexing their faces and
their edges by other sets, in a class whose triangulations re-indexed back are in the given
class. -/
theorem IsFaceMoveChain.of_reindexBoth {P : IdealTriangulation S F E → Prop}
    {P₁ : IdealTriangulation S F₁ E₁ → Prop} (φ : F₁ ≃ F) (ψ : E₁ ≃ E)
    (hP : ∀ T₁ : IdealTriangulation S F₁ E₁, P₁ T₁ → P (T₁.reindexBoth φ.symm ψ.symm))
    {T T' : IdealTriangulation S F E}
    (h : IsFaceMoveChain P₁ (T.reindexBoth φ ψ) (T'.reindexBoth φ ψ)) :
    IsFaceMoveChain P T T' := by
  have key := h.reindexBoth φ.symm ψ.symm hP
  rwa [reindexBoth_reindexBoth_symm, reindexBoth_reindexBoth_symm] at key

/-- Two smooth ideal triangulations are joined by a sequence of straight diagonal exchanges and
face-wise isotopies through smooth ideal triangulations as soon as they are after a re-indexing
of their faces and of their edges. -/
theorem isFaceMoveChain_isSmooth_of_reindexBoth {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S} (φ : F₁ ≃ F)
    (ψ : E₁ ≃ E) {T T' : IdealTriangulation S F E}
    (h : IsFaceMoveChain (IsSmooth I o) (T.reindexBoth φ ψ) (T'.reindexBoth φ ψ)) :
    IsFaceMoveChain (IsSmooth I o) T T' :=
  h.of_reindexBoth φ ψ fun _ h₁ => h₁.reindexBoth _ _

end Chain

end IdealTriangulation

end Surface
