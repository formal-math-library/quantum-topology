/-
The second map of an exact triangle of surgeries is injective where the first group vanishes.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.LabelledHomology
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TriangleChoice
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.TriangleValues
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.OfficialClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.ChernValueExists

/-!
# The second map of an exact triangle

The second map of an exact triangle of surgeries is that of a two-handle turned around.  On the
surface the three manifolds share the class of a map to the circle, so the first map keeps the value
of the first Chern class on it.  If the structures of the first manifold with one value have no
homology, then the second map is injective on each structure with this value.

## Main results

* `RefinedNotions.ClosedTwist.IsTurnedPair.coefficient_zero`: the triangles that the map counts.
* `RefinedNotions.ClosedTwist.TriangleChoice.injective_of_isMap`: the map is injective.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.TwoHandle FloerAnalysis.Surgery
open StatementNotions FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FurtherProofs.MonopoleKnot
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open MonopoleFloer (HasChernValue)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.ClosedTwist

/-- The map of a two-handle turned around in a quadruple counts the triangles of the quadruple. -/
theorem IsTurnedPair.coefficient_zero {X X₀ : BasedThreeManifold}
    {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K} {M : MultiDiagram 4}
    [Subsingleton (Fin M.k)] {Δ : MultiAnalyticData M} {m : Fin M.k} {D : DualTube X X₀ T}
    {A : PairEmbedding (reversed X₀) Δ m (show (0 : Fin 4) < 2 by decide)}
    {B : PairEmbedding (reversed X) Δ m (show (0 : Fin 4) < 3 by decide)} (h : IsTurnedPair D A B)
    {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
    (hD : ∀ y, D.toBase y ∉ T.closedTube → W.bordism.outEnd y = c (D.toBase y, 1))
    (hW : W.IsTwoHandle T c) {J₀ : A.diagram.StructurePath} {J : B.diagram.StructurePath}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk A.diagram.nearDiagonal
      A.diagram.metric J₀)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk B.diagram.nearDiagonal
      B.diagram.metric J) (L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn) (θ : M.Generator 2 3)
    (G₀ : Set A.diagram.Generator) (x : G₀) (y : ↥(univ : Set B.diagram.Generator)) :
    HS.slot (quadTriangle M L 0 2 3) θ (Finsupp.single x.1 1) y.1 =
      (h.triple hD hW hJ₀ hJ).coefficient (L 0 2 3) (Finsupp.single (θ, ⟨0, mem_Iic.2 le_rfl⟩) 1)
        G₀ univ x y 0 := by
  have : Finite ↥(torus (range ∘ M.curve 0) ∩ torus (range ∘ M.curve 3)) :=
    (M.pair 0 3 (by decide)).finite_generator
  have hy : Carries (Homeomorph.refl M.Surface) y.1.1 y.1.1 := (carries_id_iff _ _).2 rfl
  refine (MinusTriangle.triangleLevelCount_zero (a := range ∘ M.curve 0) (b := range ∘ M.curve 2)
    (c := range ∘ M.curve 3) M.w m (L 0 2 3) x.1 θ y.1).trans (Eq.symm ?_)
  refine (finsum_eq_single _ y.1 fun w hw => if_neg fun hw' =>
    hw (Subtype.ext (Carries.unique hw'.symm hy.symm))).trans ((if_pos hy).trans ?_)
  rw [TurnedTwoHandleTriple.cornerSum, Finsupp.sum_single_index (zero_mul _), one_mul, add_zero]
  rfl

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Y Z R : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1}
  {S : Knot.Tube C} {E : DualTube Y Z S} {D : DualTube Z R E.tube} {W : BasedCobordism Y Z}
  {c : Y.carrier × unitInterval → W.bordism.carrier} {hW : W.IsTwoHandle S c}
  {hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)}
  (T : TriangleChoice E D hW hE)

/-- **The second map is injective** on a structure if the structures of the first manifold with the
same value of the first Chern class have no homology. -/
theorem TriangleChoice.injective_of_isMap {k : (reversed Z).SpinClass} {f : Z.carrier → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1) {κ : ℤ}
    (hk : HasChernValue (reversed Z).orientation k f κ) {v : T.quadruple.Surface → ℝ}
    (hv : Continuous v) {μ} (hμ : T.triple.IsMap (T.second.diagram.spinGenerators k) univ μ)
    {θ : R.carrier → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1)
    (h : ∀ p, f (T.second.inclusion p) = θ (T.first.inclusion p) * Complex.exp (v p * Complex.I))
    (hR : ∀ t : (reversed R).SpinClass, HasChernValue (reversed R).orientation t θ κ →
      Subsingleton (FloerLimit (reversed R) .hat t)) : Injective μ := by
  have := T.subsingleton
  have hd : 0 < T.second.diagram.genus + 1 - 1 := Nat.lt_of_lt_of_eq T.quadruple.d_pos rfl
  have hd' : 0 < T.third.diagram.genus + 1 - 1 := Nat.lt_of_lt_of_eq T.quadruple.d_pos rfl
  have hG := HeegaardFloer.isClassClosed_spinGenerators hd k
  have hind := T.isTurnedTriangle.inducesOnHomology T.triple
    (FloerTheory.GenericPaths.isRegular_of_mem hd T.generic₂)
    (FloerTheory.GenericPaths.isRegular_of_mem hd' T.generic₃) hG hμ
  let A := T.first.reading (J := T.path) T.generic₁
  let B := T.second.reading (J := T.path) T.generic₂
  let C := T.third.reading (J := T.path) T.generic₃
  refine injective_of_exact_of_labels A.isLabelled B.isLabelled C.isLabelled T.comm T.exact
    (s := k) (fun x y hne hy => ?_) (B.preimage_label k)
    (T.isTurnedTriangle.coefficient_of_neg T.triple hG)
    (T.isTurnedPair.coefficient_zero hE hW _ _ T.family T.top₂ _) hind
  have : Finite ↥(torus (range ∘ T.quadruple.curve 0) ∩ torus (range ∘ T.quadruple.curve 2)) :=
    (T.quadruple.pair 0 2 (by decide)).finite_generator
  obtain ⟨ψ, -, -⟩ := MinusTriangle.exists_class_of_triangleLevelCount_ne_zero
    ((MinusTriangle.triangleLevelCount_zero (a := range ∘ T.quadruple.curve 0)
      (b := range ∘ T.quadruple.curve 1) (c := range ∘ T.quadruple.curve 2) T.quadruple.w T.point
      (T.family 0 1 2) x T.top₁ y).symm.trans_ne hne)
  obtain ⟨κ', hκ⟩ := exists_hasChernValue (reversed R).orientation (A.label x) ⟨hθ, hθ1⟩
  obtain rfl := hasChernValue_unique hk (hasChernValue_of_triangle (hjl := by decide) T.first
    T.second hθ hf hθ1 h1 hv h T.isTorsion₁ ψ ((A.preimage_label _).subset rfl)
    ((B.preimage_label k).subset hy) hκ)
  have := hR _ hκ
  have h2 : Subsingleton (diagramVertex A.diagram A.path A.inclusion_basepoint A.isAdmissible
    A.mem_generic (A.label x)).floerGroup := (bijective_floerLimit_of _).1.subsingleton
  exact @Function.Injective.subsingleton _ _ _ (blockEquiv A.preimage_label (A.label x)).injective
    h2

end RefinedNotions.ClosedTwist

end
