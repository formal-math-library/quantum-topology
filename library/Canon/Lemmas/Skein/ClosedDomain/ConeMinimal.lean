/-
The curves of the triangular cone of a pants pattern are least in their isotopy classes, and
their keys are invariants of the classes.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeTaut
import Canon.Lemmas.Surface.PantsPattern.SlideOffset
import Canon.Lemmas.Surface.IdealRealization.PantsMixedNormalCurve

/-!
# The curves of the triangular cone are least in their isotopy classes

Let the closed surface `S` be triangulated by the closed triangles of a pants pattern `Q`, with
one vertex on every pants curve, and let `lam` be the smooth ideal triangulation of the
complement of the vertices by the same triangles.  A subset in normal position with edge
numbers in the triangular cone of `Q` is a smooth multicurve of `S`
(`Surface.IdealTriangulation.IsNormalCurve.isSmoothMulticurve_image_val_of_triangularCone`).
This file proves the two statements on its isotopy class which the leading-term criterion
`Skein.SkeinAlgebra.nonempty_leadingLift_of_pantsPattern` asks for.

* Its numbers on the loops are the least ones in the class, and among the subsets in normal
  position of the class with these numbers on the loops it has the least total number.
* Its key, the numbers on the loops and the twists at the pants curves, is an invariant of the
  class.

The numbers on the loops are crossing numbers with the pants curves, which a curve with a
reduced wall itinerary realises.  An isotopic subset in normal position with the same numbers
on the loops never enters a pair of pants and leaves it through the same curve, so that its
corner numbers are a normal form with offsets in every pair of pants.  Slides across the
vertices, which do not change the class in the skein algebra, bring both subsets into the cone
in which every arc leaves the loops to the front; there the twists are invariants of the
isotopy class, the total number of the given subset is the sum of its numbers on the loops and
four times the sum of its twists, and the total number of the other one is at least this
number.

## Main statements

* `Surface.IdealTriangulation.IsNormalCurve.apply_inl_le_and_sum_le_of_triangularCone`: a
  subset in normal position with edge numbers in the triangular cone has at most as many points
  on the loop of every pants curve as an isotopic subset in normal position and, if these
  numbers agree, at most as many points on the edges altogether.
* `Surface.IdealTriangulation.IsNormalCurve.coneKey_eq_of_triangularCone`: two isotopic subsets
  in normal position with edge numbers in the triangular cone have the same key.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum

noncomputable section

namespace Surface

namespace IdealTriangulation

open IdealRealization Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {P Γ : Type*} [Fintype P]
  [Fintype Γ] {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ} {C C' : Set U} {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ}
  {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

omit [BoundarylessManifold (𝓡∂ 2) S] in
/-- Two smooth multicurves with the same class in the skein algebra over the integers are
smoothly isotopic: the classes of the isotopy classes form a basis. -/
private theorem smoothIsotopic_of_curveClass_int_eq (o : Manifold.Orientation (𝓡∂ 2) S)
    {D D' : Set S} (hD : IsSmoothMulticurve D) (hD' : IsSmoothMulticurve D')
    (h : curveClass o ℤ 1 D = curveClass o ℤ 1 D') : SmoothIsotopic D D' := by
  obtain ⟨b, hb⟩ := exists_basis_curveClass_smoothMulticurveClass o ℤ (1 : ℤˣ)
  have e : b (SmoothMulticurveClass.mk D hD) = b (SmoothMulticurveClass.mk D' hD') := by
    rw [hb _ D ⟨hD, rfl⟩, hb _ D' ⟨hD', rfl⟩, h]
  exact (SmoothMulticurveClass.mk_eq_mk_iff hD hD').1 (b.injective e)

omit [Fintype P] in
/-- A subset in normal position which is a smooth multicurve of the closed surface, with
positive numbers on the loops which satisfy the triangle inequalities, and whose corner numbers
slide into the cone: the corner numbers in the cone are those of a subset in normal position
whose image in the closed surface is smoothly isotopic to the image of the given one. -/
private theorem IsNormalCurve.exists_cone_of_reflTransGen
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    (hb : ∀ f l, ¬ IsBoundarySide lam.side f l) (hC : lam.IsNormalCurve C k)
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hmc : IsSmoothMulticurve (Subtype.val '' C : Set S)) (hpos : ∀ c, 0 < k (inl c))
    (htri : ∀ p j, k (inl (Q.curve p j)) ≤
      k (inl (Q.curve p (j + 1))) + k (inl (Q.curve p (j + 2))))
    {xU : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hr : Relation.ReflTransGen (IsSlideStep lam.side (cornerPerm lam.sideLeTwo hb)) x xU)
    (hcone : ∀ p j, xU (p, inr j) (if Q.colour p then 2 else 1) = 0)
    (hloop : ∀ p j, (xU (p, inr j) (if Q.colour p then 1 else 2) : ℤ) = k (inl (Q.curve p j))) :
    ∃ (CU : Set U) (kU : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve CU kU ∧
      (∀ f j, kU (lam.side f j) = xU f j + xU f (j + 1)) ∧
      (∀ p j, 0 < xU (p, inr j) (if Q.colour p then 1 else 2)) ∧
      (∀ p j, xU (p, inr j) (if Q.colour p then 1 else 2) ≤
        xU (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
          xU (p, inr (j + 2)) (if Q.colour p then 1 else 2)) ∧
      SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' CU) := by
  classical
  obtain ⟨CU, kU, hCU, hxU, hclass⟩ :=
    exists_isNormalCurve_curveClass_eq_of_reflTransGen o ℤ 1 hST hb hC hx hr
  have hposU : ∀ p j, 0 < xU (p, inr j) (if Q.colour p then 1 else 2) := fun p j => by
    have h1 := hloop p j
    have h2 := hpos (Q.curve p j)
    omega
  have htriU : ∀ p j, xU (p, inr j) (if Q.colour p then 1 else 2) ≤
      xU (p, inr (j + 1)) (if Q.colour p then 1 else 2) +
        xU (p, inr (j + 2)) (if Q.colour p then 1 else 2) := fun p j => by
    have h1 := hloop p j
    have h2 := hloop p (j + 1)
    have h3 := hloop p (j + 2)
    have h4 := htri p j
    omega
  exact ⟨CU, kU, hCU, hxU, hposU, htriU, smoothIsotopic_of_curveClass_int_eq o hmc
    (hCU.isSmoothMulticurve_image_val_of_cone hST hQ hxU hcone hposU htriU) hclass⟩

/-- **The curves of the triangular cone are least in their isotopy classes.**  Let `T` be a
triangulation of the connected closed oriented surface `S` by a pants pattern `Q` and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation, and let every
pants curve have integers on the pants curves, not zero on it, which add up to zero around
every pair of pants.  Let `C` be a subset of `U` in normal position with edge numbers `k` in
the triangular cone of `Q`, and let `C'` be any subset of `U` in normal position, with edge
numbers `k'`, whose image in `S` is smoothly isotopic to the image of `C`.  Then `C` has at
most as many points on the loop of every pants curve as `C'`, and if these numbers agree for
all pants curves, then `C` has at most as many points on the edges altogether as `C'`. -/
theorem IsNormalCurve.apply_inl_le_and_sum_le_of_triangularCone [ConnectedSpace S]
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    (hω : ∀ i, ∃ w : Γ → ℤ, w i ≠ 0 ∧
      ∀ p, w (Q.curve p 0) + w (Q.curve p 1) + w (Q.curve p 2) = 0)
    (hC : lam.IsNormalCurve C k) (hk : k ∈ Q.triangularConeVectors)
    (hC' : lam.IsNormalCurve C' k')
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C')) :
    (∀ c, k (inl c) ≤ k' (inl c)) ∧
      ((∀ c, k (inl c) = k' (inl c)) → ∑ e, k e ≤ ∑ e, k' e) := by
  classical
  have hlam : lam.side = Q.side := hST.side_eq.trans hQ
  have hb : ∀ f l, ¬ IsBoundarySide lam.side f l := by
    rw [hlam]
    exact Q.not_isBoundarySide_side
  have hmc := hC.isSmoothMulticurve_image_val_of_triangularCone hST hQ hk
  obtain ⟨⟨x, hx, hW⟩, hpos, htri⟩ := hk
  have hxl : ∀ f j, k (lam.side f j) = x f j + x f (j + 1) := fun f j => by
    rw [hlam]
    exact hx f j
  have hn : ∀ p j, k (inl (Q.curve p j)) = (x (p, inr j) 2 : ℤ) := fun p j => by
    have h := hx (p, inr j) 1
    rw [hW p j, Nat.cast_zero, zero_add] at h
    exact h
  have hpos2 : ∀ p j, 0 < x (p, inr j) 2 := fun p j => by
    have h := hpos (Q.curve p j)
    rw [hn] at h
    exact_mod_cast h
  have htri2 : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2 :=
    fun p j => by
      have h := htri p j
      rw [hn, hn, hn] at h
      exact_mod_cast h
  refine ⟨fun c => hC.apply_inl_le_of_smoothIsotopic_of_mixedCone hST hQ hxl hW hpos2 htri2 hC'
    hiso c, fun heq => ?_⟩
  -- the other subset is taut, with the same numbers on the loops
  obtain ⟨x', hx'⟩ := hC'.exists_cornerNumbers hST.isSmooth
  have hmc' : IsSmoothMulticurve (Subtype.val '' C' : Set S) := hiso.isSmoothMulticurve hmc
  have hpos' : ∀ c, 0 < k' (inl c) := fun c => by
    rw [← heq]
    exact hpos c
  have htri' : ∀ p j, k' (inl (Q.curve p j)) ≤
      k' (inl (Q.curve p (j + 1))) + k' (inl (Q.curve p (j + 2))) := fun p j => by
    rw [← heq, ← heq, ← heq]
    exact htri p j
  have htaut' : ∀ p j, ∃ i : Fin 5, x' (Q.portCorner p j i).1 (Q.portCorner p j i).2 = 0 :=
    fun p j => by
      have h := hC.not_forall_portCorner_pos_of_smoothIsotopic_of_mixedCone hST hQ hxl hW hpos2
        htri2 hC' hx' hiso (fun c => (heq c).ge) p j
      rw [not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, by omega⟩
  -- both slide into the cone, where the twists are invariants of the isotopy class
  obtain ⟨xU, -, hr, -, -, hcone, hloop, -, htot⟩ :=
    Q.exists_reflTransGen_isSlideStep_cone_of_mixedCone hlam lam.sideLeTwo hb hxl hpos htri hW
  obtain ⟨xU', -, hr', -, -, hcone', hloop', hineq⟩ :=
    Q.exists_reflTransGen_isSlideStep_cone hlam lam.sideLeTwo hb hx' hpos' htri' htaut'
  obtain ⟨CU, kU, hCU, hxU, hposU, htriU, hisoU⟩ :=
    hC.exists_cone_of_reflTransGen hST hQ hb hxl hmc hpos htri hr hcone hloop
  obtain ⟨CU', kU', hCU', hxU', hposU', htriU', hisoU'⟩ :=
    hC'.exists_cone_of_reflTransGen hST hQ hb hx' hmc' hpos' htri' hr' hcone' hloop'
  have hisoUU : SmoothIsotopic (Subtype.val '' CU : Set S) (Subtype.val '' CU') :=
    (hisoU.symm.trans hiso).trans hisoU'
  have htwist : Q.twistSum xU = Q.twistSum xU' :=
    Q.twistSum_eq_of_forall_sub_eq fun p p' j j' hp hp' hc =>
      hCU.twist_eq_of_smoothIsotopic_of_cone hST hQ hω hxU hcone hposU htriU hCU' hxU' hcone'
        hposU' htriU' hisoUU hp hp' hc
  have hsum : ∑ c, k (inl c) = ∑ c, k' (inl c) := Finset.sum_congr rfl fun c _ => heq c
  rw [htot, htwist, hsum]
  exact hineq

/-- **The key is an isotopy invariant on the triangular cone.**  Let `T` be a triangulation of
the connected closed oriented surface `S` by a pants pattern `Q` and `lam` its restriction to
the complement `U` of the vertices, a smooth ideal triangulation, and let every pants curve
have integers on the pants curves, not zero on it, which add up to zero around every pair of
pants.  Two subsets of `U` in normal position with edge numbers in the triangular cone of `Q`
whose images in `S` are smoothly isotopic have the same key: the same numbers on the loops and
the same twists at the pants curves. -/
theorem IsNormalCurve.coneKey_eq_of_triangularCone [ConnectedSpace S]
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    (hω : ∀ i, ∃ w : Γ → ℤ, w i ≠ 0 ∧
      ∀ p, w (Q.curve p 0) + w (Q.curve p 1) + w (Q.curve p 2) = 0)
    (hC : lam.IsNormalCurve C k) (hk : k ∈ Q.triangularConeVectors)
    (hC' : lam.IsNormalCurve C' k') (hk' : k' ∈ Q.triangularConeVectors)
    (hiso : SmoothIsotopic (Subtype.val '' C : Set S) (Subtype.val '' C')) :
    Q.coneKey k = Q.coneKey k' := by
  classical
  have hlam : lam.side = Q.side := hST.side_eq.trans hQ
  have hb : ∀ f l, ¬ IsBoundarySide lam.side f l := by
    rw [hlam]
    exact Q.not_isBoundarySide_side
  have hmc := hC.isSmoothMulticurve_image_val_of_triangularCone hST hQ hk
  have hmc' := hC'.isSmoothMulticurve_image_val_of_triangularCone hST hQ hk'
  -- the two subsets have the same numbers on the loops
  have hloops : ∀ c, k (inl c) = k' (inl c) := fun c => le_antisymm
    ((hC.apply_inl_le_and_sum_le_of_triangularCone hST hQ hω hk hC' hiso).1 c)
    ((hC'.apply_inl_le_and_sum_le_of_triangularCone hST hQ hω hk' hC hiso.symm).1 c)
  obtain ⟨⟨x, hx, hW⟩, hpos, htri⟩ := hk
  obtain ⟨⟨x', hx', hW'⟩, hpos', htri'⟩ := hk'
  have hxl : ∀ f j, k (lam.side f j) = x f j + x f (j + 1) := fun f j => by
    rw [hlam]
    exact hx f j
  have hxl' : ∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1) := fun f j => by
    rw [hlam]
    exact hx' f j
  -- both slide into the cone, where the twists are invariants of the isotopy class
  obtain ⟨xU, -, hr, -, -, hcone, hloop, htw, -⟩ :=
    Q.exists_reflTransGen_isSlideStep_cone_of_mixedCone hlam lam.sideLeTwo hb hxl hpos htri hW
  obtain ⟨xU', -, hr', -, -, hcone', hloop', htw', -⟩ :=
    Q.exists_reflTransGen_isSlideStep_cone_of_mixedCone hlam lam.sideLeTwo hb hxl' hpos' htri'
      hW'
  obtain ⟨CU, kU, hCU, hxU, hposU, htriU, hisoU⟩ :=
    hC.exists_cone_of_reflTransGen hST hQ hb hxl hmc hpos htri hr hcone hloop
  obtain ⟨CU', kU', hCU', hxU', hposU', htriU', hisoU'⟩ :=
    hC'.exists_cone_of_reflTransGen hST hQ hb hxl' hmc' hpos' htri' hr' hcone' hloop'
  have hisoUU : SmoothIsotopic (Subtype.val '' CU : Set S) (Subtype.val '' CU') :=
    (hisoU.symm.trans hiso).trans hisoU'
  funext q
  rcases q with c | ⟨⟨p, j⟩, ⟨p', j'⟩⟩
  · exact hloops c
  · simp only [PantsPattern.coneKey]
    split_ifs with h
    · obtain ⟨hp, hp', hc⟩ := h
      have h1 := hCU.twist_eq_of_smoothIsotopic_of_cone hST hQ hω hxU hcone hposU htriU hCU'
        hxU' hcone' hposU' htriU' hisoUU hp hp' hc
      have h2 := htw p p' j j' hp hp' hc
      have h3 := htw' p p' j j' hp hp' hc
      have h4 : Q.loopSplit k p' j' = Q.loopSplit k' p' j' := by
        simp only [PantsPattern.loopSplit, hloops]
      rw [Q.cornerTwice_eq hx, Q.cornerTwice_eq hx, Q.cornerTwice_eq hx', Q.cornerTwice_eq hx']
      linarith
    · rfl

end IdealTriangulation

end Surface
