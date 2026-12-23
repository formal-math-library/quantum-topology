import Canon.Bridge.Proofs.MullerSkein.Gluing
import Canon.Lemmas.Surface.IdealRealization.DiagonalExchange
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Canon.Skein.Surface.Triangulation.Ideal
import Canon.Surface.IdealTriangulation.Balanced

/-!
# The gluing data of an ideal triangulation

Some proofs about Chekhov–Fock algebras keep only the gluing data `Canon.TriangleGluing` of an
ideal triangulation: the edge on each side of each face. This file compares the notions that they
define from these data with the official ones.

## Main results

* `Published3.Links.triangleGluing_isFlip_iff`: the flips of the gluing data of an ideal
  triangulation are the gluing data of its diagonal exchanges.
* `Published3.Links.triangleGluing_isInteriorEdge_iff`: the interior edges are the same.
* `Published3.Links.triangleGluing_skewAdjacency_eq_neg`: the two skew-adjacency matrices are
  negatives of each other.
* `Published3.Links.exists_triangleGluing_skewAdjacency_ne`: a triangle for which they differ.
* `Published3.Links.triangleGluing_isBalanced_iff`: the balanced exponents are the same.
-/

namespace Published3.Links

variable {S : Type*} [TopologicalSpace S] {F F' E : Type*}

/-- Three labels are, up to a rotation, the labels at the places `k + 1`, `k + 2` and `k`. -/
private theorem isRotation_vec {s : Fin 3 → E} {a b i : E} (k : Fin 3) (hi : s k = i)
    (ha : s (k + 1) = a) (hb : s (k + 2) = b) : Canon.IsRotation s ![a, b, i] := by
  subst hi ha hb
  refine ⟨2 - k, fun n => ?_⟩
  fin_cases k <;> fin_cases n <;> rfl

/-- If three labels are `a`, `b`, `i` up to a rotation, then some place `k` carries `i`, the next
one carries `a` and the one after that carries `b`. -/
private theorem exists_of_isRotation_vec {s : Fin 3 → E} {a b i : E}
    (h : Canon.IsRotation s ![a, b, i]) : ∃ k, s k = i ∧ s (k + 1) = a ∧ s (k + 2) = b := by
  obtain ⟨d, h⟩ := h
  refine ⟨2 - d, ?_, ?_, ?_⟩ <;> rw [h] <;> fin_cases d <;> rfl

/-- Rotating three labels is an equivalence relation. -/
private theorem isRotation_equivalence : Equivalence (Canon.IsRotation (α := E)) where
  refl s := ⟨0, fun n => by rw [add_zero]⟩
  symm := fun ⟨d, h⟩ => ⟨-d, fun n => by rw [h, neg_add_cancel_right]⟩
  trans := fun ⟨d, h⟩ ⟨e, h'⟩ => ⟨d + e, fun n => by rw [h, h', add_assoc]⟩

/-- **Flips.** Let `G` be the gluing data of an ideal triangulation `T`. The gluing data that come
from `G` by a flip at the edge `i` are exactly the gluing data of the ideal triangulations that come
from `T` by a diagonal exchange in a square with diagonal `i`, up to the names of the faces and the
side at which the list of the sides of a face begins. -/
theorem triangleGluing_isFlip_iff [DecidableEq F] (T : Surface.IdealTriangulation S F E)
    (G : Canon.TriangleGluing E F) (hG : G.side = T.side) (G' : Canon.TriangleGluing E F') (i : E) :
    G.IsFlip G' i ↔ ∃ (T' : Surface.IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3)
      (π : F ≃ F'), f₁ ≠ f₂ ∧ T.side f₁ k₁ = i ∧ T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ ∧
        ∀ f, Canon.IsRotation (G'.side (π f)) (T'.side f) := by
  have h12 : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
  have hkeep : ∀ {f₁ f₂ : F} {k₁ k₂ : Fin 3} (f : F), f ≠ f₁ → f ≠ f₂ →
      Surface.flipSide T.side f₁ k₁ f₂ k₂ f = T.side f := fun f hf₁ hf₂ =>
    funext fun n => by simp [Surface.flipSide, hf₁, hf₂]
  constructor
  · rintro ⟨j, k, l, m, f₁, f₂, π, hf, h₁, h₂, h₁', h₂', h⟩
    rw [hG] at h₁ h₂ h
    obtain ⟨k₁, hi₁, hl, hk⟩ := exists_of_isRotation_vec h₁
    obtain ⟨k₂, hi₂, hj, hm⟩ := exists_of_isRotation_vec h₂
    have he := T.isDiagonalExchange_diagonalExchange hf (hi₁.trans hi₂.symm)
    refine ⟨_, f₁, f₂, k₁, k₂, (Equiv.swap f₁ f₂).trans π, hf, hi₁, he, fun f => ?_⟩
    rw [he.2.2.1, Equiv.trans_apply]
    by_cases hf₁ : f = f₁
    · subst hf₁
      rw [Equiv.swap_apply_left]
      refine isRotation_equivalence.trans h₂' (isRotation_equivalence.symm
        (isRotation_vec k₁ ?_ ?_ ?_)) <;> simp [Surface.flipSide, *]
    by_cases hf₂ : f = f₂
    · subst hf₂
      rw [Equiv.swap_apply_right]
      refine isRotation_equivalence.trans h₁' (isRotation_equivalence.symm
        (isRotation_vec k₂ ?_ ?_ ?_)) <;> simp [Surface.flipSide, hf.symm, *]
    · rw [Equiv.swap_apply_of_ne_of_ne hf₁ hf₂]
      rw [hkeep f hf₁ hf₂]
      exact h f hf₁ hf₂
  · rintro ⟨T', f₁, f₂, k₁, k₂, π, hf, rfl, ⟨-, hs, hT', -⟩, h⟩
    rw [hT'] at h
    refine ⟨T.side f₂ (k₂ + 1), T.side f₁ (k₁ + 2), T.side f₁ (k₁ + 1), T.side f₂ (k₂ + 2), f₁, f₂,
      (Equiv.swap f₁ f₂).trans π, hf, ?_, ?_, ?_, ?_, fun f hf₁ hf₂ => ?_⟩
    · rw [hG]
      exact isRotation_vec k₁ rfl rfl rfl
    · rw [hG]
      exact isRotation_vec k₂ hs.symm rfl rfl
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
      refine isRotation_equivalence.trans (h f₂) (isRotation_vec k₂ ?_ ?_ ?_) <;>
        simp [Surface.flipSide, hf, hf.symm, h12, hs]
    · rw [Equiv.trans_apply, Equiv.swap_apply_right]
      refine isRotation_equivalence.trans (h f₁) (isRotation_vec k₁ ?_ ?_ ?_) <;>
        simp [Surface.flipSide, hf, h12]
    · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hf₁ hf₂, hG]
      exact hkeep f hf₁ hf₂ ▸ h f

/-- **Interior edges.** Let `G` be the gluing data of a combinatorial triangulation `Δ`, up to the
names of the faces and of the edges. Then the interior edges of `G` are those of `Δ`. -/
theorem triangleGluing_isInteriorEdge_iff (Δ : CombinatorialTriangulation)
    (G : Canon.TriangleGluing E F) (eE : E ≃ Δ.Edge) (eF : F ≃ Δ.Face)
    (h : ∀ f k, eE (G.side f k) = Δ.side (eF f) k) (e : E) :
    G.IsInteriorEdge e ↔ Δ.IsInteriorEdge (eE e) := by
  rw [Canon.TriangleGluing.IsInteriorEdge, CombinatorialTriangulation.IsInteriorEdge,
    Canon.TriangleGluing.incidences, ← Nat.card_coe_set_eq]
  refine (congrArg (· = 2) (Nat.card_congr ((eF.prodCongr (Equiv.refl _)).subtypeEquiv
    fun p => ?_))).to_iff
  simp [← h]

/-- **Skew-adjacency matrices.** Let `G` be the gluing data of an ideal triangulation `T`. The
official matrix counts a corner with the sign `1` when the second edge comes clockwise after the
first, and the matrix of `G` counts it with the sign `-1`. So each of the two matrices is the
negative of the other. -/
theorem triangleGluing_skewAdjacency_eq_neg [Fintype F] [DecidableEq E]
    (T : Surface.IdealTriangulation S F E) (G : Canon.TriangleGluing E F) (hG : G.side = T.side) :
    G.skewAdjacency = -T.skewAdjacency :=
  Matrix.ext fun i j => G.skewAdjacency_eq_neg_of_labelling (Equiv.refl E) (Equiv.refl F)
    (fun f k => congrFun₂ hG f k) i j

/-- The sign in `triangleGluing_skewAdjacency_eq_neg` cannot be left out: for a single triangle with
three different sides, the entry at the first two sides is `1` in the official matrix and `-1` in
the matrix of the gluing data. -/
theorem exists_triangleGluing_skewAdjacency_ne :
    ∃ (S : Type) (_ : TopologicalSpace S) (T : Surface.IdealTriangulation S Unit (Fin 3))
      (G : Canon.TriangleGluing (Fin 3) Unit), G.side = T.side ∧ T.skewAdjacency 0 1 = 1 ∧
        G.skewAdjacency 0 1 = -1 := by
  let T : Surface.IdealTriangulation (Surface.IdealRealization fun (_ : Unit) (k : Fin 3) => k)
      Unit (Fin 3) :=
    ⟨fun _ k => k, inferInstance, fun e => ⟨(), e, rfl⟩, fun p q _ h _ => .inl (Prod.ext rfl h),
      Homeomorph.refl _⟩
  have hT : T.skewAdjacency 0 1 = 1 := by
    rw [Surface.IdealTriangulation.skewAdjacency]
    decide
  refine ⟨_, _, T, ⟨fun _ k => k, fun e => .inl ?_⟩, rfl, hT, ?_⟩
  · rw [Set.ncard_eq_one]
    exact ⟨((), e), Set.ext fun p => by simp [Prod.ext_iff]⟩
  · rw [triangleGluing_skewAdjacency_eq_neg T _ rfl, Matrix.neg_apply, hT]

/-- **Balanced exponents.** An exponent on the edges is balanced for the gluing data `G` exactly
when it is balanced for the labelling of the sides of the faces in `G`. -/
theorem triangleGluing_isBalanced_iff (G : Canon.TriangleGluing E F) (k : E → ℤ) :
    G.IsBalanced k ↔ k ∈ Surface.balancedExponents G.side :=
  Iff.rfl

end Published3.Links
