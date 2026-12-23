import Canon.Lemmas.QuantumTrace.Flip.FlipFormula
import Canon.Lemmas.QuantumTrace.Flip.CutExchange
import Canon.Lemmas.QuantumTrace.TraceCut
import Canon.Lemmas.Skein.GluingFinite

/-!
# The exchange step of the naturality of the quantum trace: reduction to the square

Let `lam` be a smooth ideal triangulation and `lam'` its straight diagonal exchange in the
square of two faces `f₁ ≠ f₂`, also smooth.  The quantum traces of Bonahon and Wong for `lam'`
and for `lam` are intertwined by Hiatt's coordinate change exactly when the flip formula
(`Skein.ChekhovFock.flipFormula`) sends the trace of `lam'` of every skein to the trace of `lam`
of that skein, read as a fraction.  This file proves that this property passes through a
self-gluing which does not glue the diagonal, and so reduces it, by induction on the number of
glued sides, to the triangulations in which only the two sides of the diagonal are glued: a
square and separate triangles.

## Main statements

* `Skein.IsQuantumTrace.flipFormula_apply_of_selfGluing`: the induction step.  If `lam` and
  `lam'` are obtained from `lam₁` and `lam₁'` by self-gluings with the same quotient map and the
  same map of edges, which do not glue the diagonal, and the flip formula sends the trace of
  `lam₁'` to that of `lam₁`, then it sends the trace of `lam'` to that of `lam`.
* `Skein.IsQuantumTrace.flipFormula_apply_diagonalExchange_of_base`: the flip formula sends the
  trace of a straight diagonal exchange to the trace of the triangulation, if it does so when
  only the two sides of the diagonal are glued.
* `Skein.IsQuantumTrace.exists_coe_eq_and_isHiattFlip_apply_eq`: then Hiatt's coordinate change
  of a straight diagonal exchange intertwines the two quantum traces.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

namespace IsQuantumTrace

open ChekhovFock QuantumTorus Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] [IsDomain R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

section Step

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F F₁' F' : Type v} {E₁ E : Type t} [Fintype F₁]
  [Fintype F] [Fintype F₁'] [Fintype F'] [DecidableEq E₁] [DecidableEq E]
  {lam₁ : Surface.IdealTriangulation S₁ F₁ E₁} {lam : Surface.IdealTriangulation S F E}
  {lam₁' : Surface.IdealTriangulation S₁ F₁' E₁} {lam' : Surface.IdealTriangulation S F' E}

/-- **The flip formula and the quantum traces: the induction step.**  Let `G` be a smooth
orientation preserving self-gluing of `(S₁, lam₁)` into `(S, lam)` and `G'` a self-gluing of
`(S₁, lam₁')` into `(S, lam')` with the same quotient map and the same map of edges, all four
triangulations being smooth, and let the faces `g₁`, `g₂` of `lam₁` become the faces `f₁`, `f₂`
of `lam`, the side `k₁` of `g₁` not lying on one of the two glued edges.  If the flip formula of
the square of `g₁`, `g₂` sends the quantum trace of `lam₁'` of every skein of `S₁` to the
quantum trace of `lam₁` of that skein, then the flip formula of the square of `f₁`, `f₂` sends
the quantum trace of `lam'` of every skein of `S` to the quantum trace of `lam` of that skein.

A stated tangle of `S` is isotopic to one that is cut by the glued edge; the State Sum Property
for `G'` and for `G` writes the images of its two traces as sums over the same stated tangles of
`S₁`; the flip formula commutes with the two embeddings
(`Surface.IdealTriangulation.SelfGluing.map_flipFormula_balancedHom`), and the embedding of
skew fields of fractions induced by `G` is injective. -/
theorem flipFormula_apply_of_selfGluing (hTr : IsQuantumTrace w Tr)
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h₁' : lam₁'.IsSmooth (𝓡∂ 2) o₁)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o)
    (G : SelfGluing lam₁ lam) (G' : SelfGluing lam₁' lam')
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hGo : o₁.Preserves o G.map)
    (hmap : G'.map = G.map) (hE : G'.edgeMap = G.edgeMap) {g₁ g₂ : F₁} {f₁ f₂ : F}
    (k₁ k₂ : Fin 3) (hg₁ : G.faceMap g₁ = f₁) (hg₂ : G.faceMap g₂ = f₂)
    (hne₁ : lam₁.side g₁ k₁ ≠ G.edge₁) (hne₂ : lam₁.side g₁ k₁ ≠ G.edge₂)
    (IH : ∀ x₁ : (CoarseStatedSkein o₁ R (w⁻¹ ^ 2))ᵐᵒᵖ,
      flipFormula w lam₁.side lam₁'.side g₁ k₁ g₂ k₂
          (Tr S₁ o₁ F₁' E₁ lam₁' h₁' x₁ : ChekhovFock R w lam₁'.side) =
        toFractionField w (edgeForm lam₁.side)
          (Tr S₁ o₁ F₁ E₁ lam₁ h₁ x₁ : ChekhovFock R w lam₁.side))
    (x : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ) :
    flipFormula w lam.side lam'.side f₁ k₁ f₂ k₂
        (Tr S o F' E lam' h' x : ChekhovFock R w lam'.side) =
      toFractionField w (edgeForm lam.side) (Tr S o F E lam h x : ChekhovFock R w lam.side) := by
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  refine TangleSkein.induction_on o _ ℤˣ R (w⁻¹ ^ 2)
    (p := fun x => flipFormula w lam.side lam'.side f₁ k₁ f₂ k₂
        (Tr S o F' E lam' h' (op x) : ChekhovFock R w lam'.side) =
      toFractionField w (edgeForm lam.side)
        (Tr S o F E lam h (op x) : ChekhovFock R w lam.side)) x ?_ ?_ ?_ ?_
  · intro K
    obtain ⟨K', K₁, hKK', hK'⟩ := G.exists_isotopicB_isSelfGluing h hG hGo K
    have e : CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K = CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K' :=
      TangleSkein.mk_eq_of_isotopicB o _ ℤˣ R _ hKK'
    have hG' : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G'.map := hmap ▸ hG
    have hGo' : o₁.Preserves o G'.map := hmap ▸ hGo
    have hK'' : StatedTangle.IsSelfGluing G'.map K' K₁ := hmap ▸ hK'
    have e₁ := hTr.2.1 S₁ S o₁ o F₁ F E₁ E lam₁ lam h₁ h G hG hGo K' K₁ hK'
    have e₂ := hTr.2.1 S₁ S o₁ o F₁' F' E₁ E lam₁' lam' h₁' h' G' hG' hGo' K' K₁ hK''
    have hfin : {q : StatedSurfaceTangle (𝓡∂ 2) S₁ |
        StatedTangle.IsSelfGluing G.map K' q}.Finite :=
      StatedTangle.finite_setOf_isSelfGluing G.map K'
    change flipFormula w lam.side lam'.side f₁ k₁ f₂ k₂
        (Tr S o F' E lam' h' (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
          ChekhovFock R w lam'.side) =
      toFractionField w (edgeForm lam.side)
        (Tr S o F E lam h (op (CoarseStatedSkein.mk o R (w⁻¹ ^ 2) K)) :
          ChekhovFock R w lam.side)
    rw [e]
    refine FractionField.map_injective (G.chekhovFockHom w) (G.chekhovFockHom_injective w) ?_
    rw [G.map_flipFormula_balancedHom G' hE w k₁ k₂ hg₁ hg₂ hne₁ hne₂,
      FractionField.map_toFractionField, ← G.coe_balancedHom, e₁, e₂, hmap]
    unfold selfStateSum
    exact ((flipFormula w lam₁.side lam₁'.side g₁ k₁ g₂ k₂ ∘ₗ
          (balanced (R := R) w lam₁'.side).val.toLinearMap).toAddMonoidHom.map_finsum_mem _
        hfin).trans
      ((finsum_congr fun q => finsum_congr fun _ => IH (op (CoarseStatedSkein.mk o₁ R _ q))).trans
        (((toFractionField w (edgeForm lam₁.side)).toLinearMap ∘ₗ
          (balanced (R := R) w lam₁.side).val.toLinearMap).toAddMonoidHom.map_finsum_mem _
          hfin).symm)
  · rw [op_zero, map_zero, map_zero, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, map_zero,
      map_zero]
  · intro x y hx hy
    rw [op_add, map_add, map_add, AddMemClass.coe_add, AddMemClass.coe_add, map_add, map_add,
      hx, hy]
  · intro r x hx
    rw [op_smul, map_smul, map_smul, SetLike.val_smul, SetLike.val_smul, map_smul, map_smul, hx]

end Step

section Reduction

variable {F : Type v} [Fintype F] [DecidableEq F] {f₁ f₂ : F} {k₁ k₂ : Fin 3}

/-- **The exchange step, reduced to the square.**  Fix a quantum trace family, a set `F` of
faces and a square of two faces `f₁ ≠ f₂`.  Suppose that for every smooth triangulation `lam`
with faces `F` whose straight diagonal exchange in the square is smooth, and in which two
different sides carry the same edge only if they are the two sides of the diagonal, the flip
formula sends the quantum trace of the exchanged triangulation of every skein to the quantum
trace of `lam` of that skein.  Then the same holds for every smooth triangulation with faces `F`
whose straight diagonal exchange in the square is smooth. -/
theorem flipFormula_apply_diagonalExchange_of_base (hTr : IsQuantumTrace w Tr) (hf : f₁ ≠ f₂)
    (base : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type t) [DecidableEq E]
      (lam : IdealTriangulation S F E) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
      (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o),
      (∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
        (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) →
      ∀ x : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ,
        flipFormula w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂
            (Tr S o F E (lam.diagonalExchange hf hd) h' x :
              ChekhovFock R w (lam.diagonalExchange hf hd).side) =
          toFractionField w (edgeForm lam.side)
            (Tr S o F E lam h x : ChekhovFock R w lam.side))
    (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type t) [DecidableEq E]
    (lam : IdealTriangulation S F E) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o)
    (x : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ) :
    flipFormula w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂
        (Tr S o F E (lam.diagonalExchange hf hd) h' x :
          ChekhovFock R w (lam.diagonalExchange hf hd).side) =
      toFractionField w (edgeForm lam.side) (Tr S o F E lam h x : ChekhovFock R w lam.side) := by
  have key := induction_selfGluing_diagonalExchange (k₁ := k₁) (k₂ := k₂) hf
    (P := fun S _ _ _ o E lam hd h h' => ∀ (_ : DecidableEq E)
      (x : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ),
      flipFormula w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂
          (Tr S o F E (lam.diagonalExchange hf hd) h' x :
            ChekhovFock R w (lam.diagonalExchange hf hd).side) =
        toFractionField w (edgeForm lam.side)
          (Tr S o F E lam h x : ChekhovFock R w lam.side))
    (fun S _ _ _ o E lam hd h h' hbase _ x => base S o E lam hd h h' hbase x)
    (fun S₁ S _ _ _ _ _ _ o₁ o E₁ E lam₁ lam hd₁ hd h₁ h₁' h h' G G' hG hGo hmap hfm _ hE _ _
        hne₁ hne₂ IH _ x => by
      classical
      exact flipFormula_apply_of_selfGluing hTr h₁ h₁' h h' G G' hG hGo hmap hE k₁ k₂
        (congrFun hfm f₁) (congrFun hfm f₂) hne₁.symm hne₂.symm (IH _) x)
  exact key S o E lam hd h h' _ x

/-- **Hiatt's coordinate change of a straight diagonal exchange intertwines the quantum
traces**, if the flip formula sends the trace of the exchanged triangulation to the trace of the
triangulation when only the two sides of the diagonal are glued.  For every skein `x`, the trace
of the exchanged triangulation of `x`, read as a fraction, is an element `y` of its square root
fraction algebra, and the coordinate change sends `y` to the trace of `lam` of `x`, read as a
fraction. -/
theorem exists_coe_eq_and_isHiattFlip_apply_eq (hTr : IsQuantumTrace w Tr) (hf : f₁ ≠ f₂)
    (base : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (E : Type t) [DecidableEq E]
      (lam : IdealTriangulation S F E) (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
      (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o),
      (∀ p q : F × Fin 3, lam.side p.1 p.2 = lam.side q.1 q.2 → p = q ∨
        (p = (f₁, k₁) ∧ q = (f₂, k₂)) ∨ (p = (f₂, k₂) ∧ q = (f₁, k₁))) →
      ∀ x : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ,
        flipFormula w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂
            (Tr S o F E (lam.diagonalExchange hf hd) h' x :
              ChekhovFock R w (lam.diagonalExchange hf hd).side) =
          toFractionField w (edgeForm lam.side)
            (Tr S o F E lam h x : ChekhovFock R w lam.side))
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {E : Type t} [DecidableEq E]
    {lam : IdealTriangulation S F E} (hd : lam.side f₁ k₁ = lam.side f₂ k₂)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : (lam.diagonalExchange hf hd).IsSmooth (𝓡∂ 2) o)
    {θ : ↥(balancedFraction w (lam.diagonalExchange hf hd).side) ≃ₐ[R]
      ↥(balancedFraction w lam.side)}
    (hθ : IsHiattFlip w lam.side (lam.diagonalExchange hf hd).side f₁ k₁ f₂ k₂ θ)
    (x : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ) :
    ∃ y : ↥(balancedFraction w (lam.diagonalExchange hf hd).side),
      (y : QuantumTorus.FractionField R w (edgeForm (lam.diagonalExchange hf hd).side)) =
          OreLocalization.numeratorRingHom
            (R := QuantumTorus R w (edgeForm (lam.diagonalExchange hf hd).side))
            (Tr S o F E (lam.diagonalExchange hf hd) h' x :
              ChekhovFock R w (lam.diagonalExchange hf hd).side) ∧
        (θ y : QuantumTorus.FractionField R w (edgeForm lam.side)) =
          OreLocalization.numeratorRingHom (R := QuantumTorus R w (edgeForm lam.side))
            (Tr S o F E lam h x : ChekhovFock R w lam.side) := by
  obtain ⟨y, hy, hy'⟩ := hθ.exists_coe_eq_numeratorRingHom
    (Tr S o F E (lam.diagonalExchange hf hd) h' x)
  exact ⟨y, hy, hy'.trans
    (flipFormula_apply_diagonalExchange_of_base hTr hf base S o E lam hd h h' x)⟩

end Reduction

end IsQuantumTrace

end Skein
