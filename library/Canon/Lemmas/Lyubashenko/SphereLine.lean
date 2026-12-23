import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.SphereGraphMap
import Canon.Lemmas.Inertia.Nondegenerate
import Canon.Lemmas.Kirby.SurgeryDeterminant
import Canon.Lemmas.Lyubashenko.LabelledLine
import Canon.Lemmas.RibbonDiagram.ClosureFigure

/-!
# Rational lines with labels: graphs in the 3-sphere

The integral `2` has the two pairs of constants `D = 2`, `δ = 1` and `D = -2`, `δ = -1`. For the
second pair the graphs without coupons in the 3-sphere have one value, since the signature of the
linking matrix of a surgery on the 3-sphere that gives the 3-sphere has the parity of the number of
components.

## Main results

* `Manifold3.IsSurgeryMap.even_add_signature`
* `Lyubashenko.LabelledLine.eq_neg_half_of_isRenormalizedValueAt`
* `Lyubashenko.LabelledLine.exists_isCutValueAt_strand`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- When a surgery on `n` components gives the 3-sphere, the signature of the linking matrix has
the parity of `n`, as the matrix is not singular. -/
theorem IsSurgeryMap.even_add_signature
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) :
    Even ((n : ℤ) + ((L.linkingMatrix fun i =>
      (T.corePair i).sphereLinkingNumber 0 1).map (Int.cast : ℤ → ℝ)).signature) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := inferInstance
  have hdet := mt (hφ.det_linkingMatrix_eq_zero_iff x).1 fun ⟨ψ, hψ⟩ =>
    hψ (MonoidHom.ext fun a => by rw [Subsingleton.elim a 1, map_one, map_one])
  have key : ∀ {p q n : ℕ}, p + q = n → Even ((n : ℤ) + (p - q)) := by
    rintro p q _ rfl
    exact ⟨p, by push_cast; ring⟩
  exact key ((Matrix.posInertia_add_negInertia_map_intCast_of_det_ne_zero
    (L.linkingMatrix_isSymm _) hdet).trans (Fintype.card_fin n))

end Manifold3

namespace Lyubashenko.LabelledLine

/-- The second pair of constants of the integral `2` is `D = -2` and `δ = -1`. -/
theorem isRenormalizationPair_neg_two :
    IsRenormalizationPair ℚ (Iso.refl (𝟭 Line)) legs (ofScalar 2 : 𝟙_ Line ⟶ 𝟙_ Line) (-2) (-1) :=
  ⟨2, 2, ⟨_, Iso.refl _, isCoendCounit, fun X => hom_ext (by simp), hom_ext (by simp),
    hom_ext (by simp), two_ne_zero, two_ne_zero⟩, by norm_num, by norm_num⟩

/-- An expression from the unit line to itself is the cut of a graph. -/
theorem exists_isCutValueAt {T : RibbonDiagramB Line (.of (𝟙_ Line, true)) (.of (𝟙_ Line, true))}
    (hT : T.IsDrawn) : ∃ G : Diagram (Boundary.empty : Boundary Line) Boundary.empty,
      G.figure = ((RibbonDiagramB.id _).comp T).closure.figure ∧
        IsCutValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm G
          (fun j : Fin 0 => j.elim0) (𝟙_ Line) (v (RibbonDiagramB.eval (Iso.refl (𝟭 Line)) T)) := by
  obtain ⟨G, hG⟩ := ((RibbonDiagramB.isDrawn_id _).comp hT).closure
  refine ⟨G, hG, isRightTrace, isNonzeroIntegral_two, projective _, fun _ => T,
    ofScalar (v (RibbonDiagramB.eval (Iso.refl (𝟭 Line)) T)),
    fun X => ⟨G, (Diagram.isRecolouring_zero_iff G G _ X).2 rfl, G, hG, .refl G⟩,
    fun X => hom_ext ?_, ?_⟩
  · exact (congrArg (· * _) (v_bottomLegs 0 X _)).trans (one_mul _)
  · exact (one_mul _).trans (one_mul _)

/-- A strand of lines has the cut value `1`. -/
theorem exists_isCutValueAt_strand :
    ∃ G : Diagram (Boundary.empty : Boundary Line) Boundary.empty, G.figure.2 = ∅ ∧
      IsCutValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm G
        (fun j : Fin 0 => j.elim0) (𝟙_ Line) 1 := by
  obtain ⟨G, hG, h⟩ := exists_isCutValueAt (RibbonDiagramB.isDrawn_id (.of (𝟙_ Line, true)))
  exact ⟨G, (congrArg Prod.snd hG).trans (RibbonDiagramB.figure_closure_snd _ (by
    simp [RibbonDiagramB.figure, Figure.map, Boundary.cylinder])), h⟩

/-- A graph without coupons in a copy of the 3-sphere has the value `-1 / 2` and no other for the
integral `2`, `D = -2` and `δ = -1`. -/
theorem eq_neg_half_of_isRenormalizedValueAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} {T : InManifold Line o}
    (f : M ≃ₘ^∞⟮I, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hf : o.Preserves (Manifold.sphereOrientation 3) f) (hT : T.figure.2 = ∅) {V : Line} {z : ℚ}
    (h : IsRenormalizedValueAt ℚ (Iso.refl (𝟭 Line)) isDualCoend (ofScalar 2) scalarForm (-2) (-1)
      T V z) : z = -1 / 2 := by
  obtain ⟨-, n, L, Tb, φ, G, κ, x, ⟨hφ, -, -, hfig⟩, hx, rfl⟩ := h
  have hG : G.figure.2 = ∅ := eq_empty_of_forall_notMem fun w hw => by
    have h1 : (φ ∘ CGP.sphereChart ∘ w.1, w.2) ∈ T.figure.2 := by
      rw [hfig]
      exact ⟨w, hw, rfl, IsSameCoupon.refl _⟩
    rw [hT] at h1
    exact h1
  rw [eq_pow_of_isCutValueAt hG hx, v_ofScalar]
  obtain ⟨m, hm⟩ := (hφ.comp_diffeomorph f hf).even_add_signature
  have h1 : (-2 : ℚ) ^ (-1 - (n : ℤ)) = (-1) ^ (-1 - (n : ℤ)) * 2 ^ (-1 - (n : ℤ)) := by
    rw [← mul_zpow]
    norm_num
  have h2 : (-1 : ℚ) ^ (-1 - (n : ℤ)) * (-1) ^ (-(m + m - (n : ℤ))) = -1 := by
    rw [← zpow_add₀ (by norm_num)]
    exact Odd.neg_one_zpow ⟨-m - 1, by ring⟩
  have h3 : (2 : ℚ) ^ (-1 - (n : ℤ)) * 2 ^ n = 1 / 2 := by
    rw [zpow_sub₀ two_ne_zero]
    simp [zpow_natCast]
  rw [eq_sub_of_add_eq' hm, h1, mul_right_comm ((-1 : ℚ) ^ _), h2, mul_assoc, h3]
  norm_num

end Lyubashenko.LabelledLine

end
