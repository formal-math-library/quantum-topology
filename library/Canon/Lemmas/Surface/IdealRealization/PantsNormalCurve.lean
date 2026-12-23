/-
Isotopic triangular normal curves of the cone of a pants pattern: loop numbers and twists.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsMinimal
import Canon.Lemmas.Surface.IdealRealization.PantsTwistInvariance
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy

/-!
# Isotopic triangular normal curves of the cone

Let `T` be a triangulation of a closed oriented surface `S` by the pattern `Q` of a pants
decomposition, with one vertex on each pants curve, and `lam` its restriction to the complement
`U` of the vertices, a smooth ideal triangulation.  A subset `C` of `U` in normal position has
edge numbers `k` and corner numbers `x`; it is *triangular in the cone* when no arc of a hole
triangle cuts off the corner of the cone, the numbers of points on the loops are positive and
satisfy the triangle inequalities in every pair of pants.

This file states the results on normal curve systems of the cone for subsets in normal
position, with an isotopy of the closed surface `S` between the images in the place of free
homotopies between the curves
(`Surface.IsCurveSystem.exists_equiv_loopHomotopic_of_smoothIsotopic`).

## Main statements

* `Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_cone`: a triangular
  normal curve of the cone is a smooth multicurve of `S`.
* `Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_of_smoothIsotopic_of_cone`: it meets
  every pants curve at most as often as any normal curve whose image in `S` is isotopic to its
  image.
* `Surface.IdealTriangulation.IsNormalCurve.apply_inl_eq_of_smoothIsotopic_of_cone`,
  `Surface.IdealTriangulation.IsNormalCurve.twist_eq_of_smoothIsotopic_of_cone`: two triangular
  normal curves of the cone with isotopic images in `S` meet every pants curve equally often
  and have the same twist at every pants curve.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

/-- The subset swept out by a normal curve system meets every edge of the ideal triangulation
in finitely many points. -/
theorem IsNormalSystem.finite_iUnion_range_inter_edgeSet {S F E : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {lam : IdealTriangulation S F E} {n : ℕ}
    {γ : Fin n → ℝ → S} (hn : lam.IsNormalSystem γ) (e : E) :
    ((⋃ i, range (γ i)) ∩ lam.edgeSet e).Finite :=
  (finite_iUnion_range_inter_iUnion_edgeSet hn.toIsCurveSystem hn.isEdgeTransverse).subset
    (inter_subset_inter_right _ (subset_iUnion _ e))

variable {P Γ : Type*} [DecidableEq Γ] [Finite Γ] {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ} {C C' : Set U} {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ}
  {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **A triangular normal curve of the cone is a smooth multicurve of the closed surface.**
Let `T` be a triangulation of the oriented surface `S` by a pants pattern and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  A subset of
`U` in normal position whose corner numbers `x` lie in the cone, are positive on the loops and
satisfy the triangle inequalities in every pair of pants, is a smooth multicurve of `S`: none
of its components bounds a disc of `S`. -/
theorem IsNormalCurve.isSmoothMulticurve_image_val_of_cone
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side)
    (hC : lam.IsNormalCurve C k) (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, .inr (j + 2)) (if Q.colour p then 1 else 2)) :
    IsSmoothMulticurve (Subtype.val '' C : Set S) := by
  obtain ⟨n, γ, hn, rfl, hk⟩ := hC
  choose m t f a b y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  have hN : ∀ g j, (lam.sideParams (⋃ i, range (γ i)) g j).ncard = x g j + x g (j + 1) :=
    fun g j => by
      have h := hx g j
      rw [hk, ← ncard_sideParams] at h
      exact_mod_cast h
  exact hn.isSmoothMulticurve_image_val_of_cone T hT (hST.side_eq.trans hT) hST.faceMap_eq hcs hN
    hcone hpos htri

/-- **A triangular normal curve of the cone meets the pants curves as seldom as possible.**
Let `T` be a triangulation of the oriented surface `S` by a pants pattern and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Let `C` be a
subset of `U` in normal position whose corner numbers `x` lie in the cone, are positive on the
loops and satisfy the triangle inequalities in every pair of pants, and let `C'` be any subset
of `U` in normal position whose image in `S` is smoothly isotopic to the image of `C`.  Then
`C` has at most as many points on the loop of every pants curve as `C'`. -/
theorem IsNormalCurve.apply_inl_le_of_smoothIsotopic_of_cone
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side)
    (hC : lam.IsNormalCurve C k) (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    (hC' : lam.IsNormalCurve C' k')
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C')) (c : Γ) :
    k (.inl c) ≤ k' (.inl c) := by
  obtain ⟨n, γ, hn, rfl, hk⟩ := hC
  obtain ⟨n', γ', hn', rfl, hk'⟩ := hC'
  rw [image_val_iUnion_range, image_val_iUnion_range] at hiso
  obtain ⟨σ, ε, hε, hH⟩ :=
    hn.toIsCurveSystem.coe_opens.exists_equiv_loopHomotopic_of_smoothIsotopic
      hn'.toIsCurveSystem.coe_opens hiso
  choose m t f a b y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure hST.isSmooth (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  have hN : ∀ g j, (lam.sideParams (⋃ i, range (γ i)) g j).ncard = x g j + x g (j + 1) :=
    fun g j => by
      have h := hx g j
      rw [hk, ← ncard_sideParams] at h
      exact_mod_cast h
  have key := hn.encard_inter_edgeSet_le_of_equiv_loopHomotopic T hT (hST.side_eq.trans hT)
    hST.faceMap_eq hcs hN hcone hpos htri hn'.toIsCurveSystem σ hε hH c
  rw [← (hn.finite_iUnion_range_inter_edgeSet _).cast_ncard_eq,
    ← (hn'.finite_iUnion_range_inter_edgeSet _).cast_ncard_eq] at key
  rw [hk, hk']
  exact_mod_cast key

/-- **Isotopic triangular normal curves of the cone meet every pants curve equally often.**
Two subsets of `U` in normal position whose corner numbers lie in the cone, are positive on the
loops and satisfy the triangle inequalities in every pair of pants, and whose images in the
closed surface `S` are smoothly isotopic, have the same number of points on the loop of every
pants curve. -/
theorem IsNormalCurve.apply_inl_eq_of_smoothIsotopic_of_cone
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side)
    (hC : lam.IsNormalCurve C k) (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    (hC' : lam.IsNormalCurve C' k') (hx' : ∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1))
    (hcone' : ∀ p j, x' (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos' : ∀ p j, 0 < x' (p, .inr j) (if Q.colour p then 1 else 2))
    (htri' : ∀ p j, x' (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x' (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x' (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C')) (c : Γ) :
    k (.inl c) = k' (.inl c) :=
  le_antisymm (hC.apply_inl_le_of_smoothIsotopic_of_cone hST hT hx hcone hpos htri hC' hiso c)
    (hC'.apply_inl_le_of_smoothIsotopic_of_cone hST hT hx' hcone' hpos' htri' hC hiso.symm c)

/-- **Isotopic triangular normal curves of the cone have the same twists.**  Let `T` be a
triangulation of the connected closed oriented surface `S` by a pants pattern `Q` and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation, and let every
pants curve have integers on the pants curves, not zero on it, which add up to zero around
every pair of pants.  Let two subsets of `U` in normal position have corner numbers `x` and
`x'` in the cone, positive on the loops and with the triangle inequalities in every pair of
pants, and let their images in `S` be smoothly isotopic.  Then they have the same twist at
every pants curve: the front corner number at the port of the curve in its pair of pants of
the colour `false` minus the one in its pair of pants of the colour `true`. -/
theorem IsNormalCurve.twist_eq_of_smoothIsotopic_of_cone [ConnectedSpace S]
    (hST : IsSmoothClosedTriangulation o T lam) (hT : T.side = Q.side)
    (hω : ∀ i, ∃ w : Γ → ℤ, w i ≠ 0 ∧
      ∀ p, w (Q.curve p 0) + w (Q.curve p 1) + w (Q.curve p 2) = 0)
    (hC : lam.IsNormalCurve C k) (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hcone : ∀ p j, x (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos : ∀ p j, 0 < x (p, .inr j) (if Q.colour p then 1 else 2))
    (htri : ∀ p j, x (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    (hC' : lam.IsNormalCurve C' k') (hx' : ∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1))
    (hcone' : ∀ p j, x' (p, .inr j) (if Q.colour p then 2 else 1) = 0)
    (hpos' : ∀ p j, 0 < x' (p, .inr j) (if Q.colour p then 1 else 2))
    (htri' : ∀ p j, x' (p, .inr j) (if Q.colour p then 1 else 2) ≤
      x' (p, .inr (j + 1)) (if Q.colour p then 1 else 2) +
        x' (p, .inr (j + 2)) (if Q.colour p then 1 else 2))
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C'))
    {p p' : P} {i i' : Fin 3} (hp : Q.colour p = false) (hp' : Q.colour p' = true)
    (hc : Q.curve p i = Q.curve p' i') :
    (x (p, .inl false) i : ℤ) - x (p', .inl false) (-i') =
      (x' (p, .inl false) i : ℤ) - x' (p', .inl false) (-i') := by
  obtain ⟨n, γ, hn, rfl, hk⟩ := hC
  obtain ⟨n', γ', hn', rfl, hk'⟩ := hC'
  rw [image_val_iUnion_range, image_val_iUnion_range] at hiso
  obtain ⟨σ, ε, hε, hH⟩ :=
    hn.toIsCurveSystem.coe_opens.exists_equiv_loopHomotopic_of_smoothIsotopic
      hn'.toIsCurveSystem.coe_opens hiso
  have hN : ∀ g j, ((⋃ i, range (γ i)) ∩ lam.edgeSet (lam.side g j)).ncard =
      x g j + x g (j + 1) := fun g j => by
    have h := hx g j
    rw [hk] at h
    exact_mod_cast h
  have hN' : ∀ g j, ((⋃ i, range (γ' i)) ∩ lam.edgeSet (lam.side g j)).ncard =
      x' g j + x' g (j + 1) := fun g j => by
    have h := hx' g j
    rw [hk'] at h
    exact_mod_cast h
  exact hn.twist_eq_of_equiv_loopHomotopic hST hT hω hn' hN hcone hpos htri hN' hcone' hpos'
    htri' σ hε hH hp hp' hc

end IdealTriangulation

end Surface
