import Canon.Lemmas.FurtherTheory.OrientedRegluing.AnySurface
import Canon.Lemmas.FurtherTheory.OrientedRegluing.CutSurgery
import Canon.Lemmas.FurtherTheory.OrientedRegluing.HomologySphere
import Canon.Lemmas.FurtherTheory.OrientedRegluing.SolidTori
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.LinearSign
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Manifold3.OrientedRegluingSign
import Canon.Lemmas.Manifold3.TwoSidedSplitting
import Canon.Manifold3.OrientedRegluing
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Manifold3.Regluing
import Canon.Lemmas.Manifold3.RegluingPieces
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for oriented regluing

The underlying regluing, splittings of space and of the sphere, regluing by maps which extend,
the case of a single piece on either side, uniqueness up to orientation-preserving homeomorphism,
smooth surgery along a separating surface, smooth surgery along any surface, with or without
boundary, handlebodies of the sphere, the sphere and a lens space from two solid tori, homology
spheres, surfaces and gluing maps that are not allowed, among them one which reverses the
orientation of the surface, and the direction of the gluing map.
-/

namespace Manifold3

open Set Topology TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {H₁ H₂ : Set M} {ψ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)}

/-- Forgetting the orientation leaves a regluing. -/
theorem IsOrientedRegluing.isRegluing (h : IsOrientedRegluing oM H₁ H₂ ψ oN) :
    IsRegluing H₁ H₂ ψ N := by
  obtain ⟨-, -, j₁, j₂, h₁, h₂, hu, hi, hψ, -, -⟩ := h
  refine .of_isClosedEmbedding h₁ h₂ ?_ ?_ hψ
  · rwa [range_domRestrict, range_domRestrict]
  · rw [range_domRestrict, range_domRestrict, hi]
    ext y
    simp [Set.domRestrict, and_comm]

/-- Property. The gluing map is a bijection of the surface. -/
theorem IsOrientedRegluing.bijective (h : IsOrientedRegluing oM H₁ H₂ ψ oN) :
    Function.Bijective ψ :=
  h.2.1.bijective

/-- With a single piece the manifolds are the same, orientation included. -/
theorem IsOrientedRegluing.exists_preserves_bijective
    {ψ : ↥((univ : Set M) ∩ ∅) → ↥((univ : Set M) ∩ ∅)}
    (h : IsOrientedRegluing oM (univ : Set M) ∅ ψ oN) :
    ∃ j : M → N, Function.Bijective j ∧ oM.Preserves oN j := by
  obtain ⟨-, -, j₁, j₂, h₁, -, hu, -, -, -, hs⟩ := h
  refine ⟨j₁, ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x => (hs x (by simp)).2⟩
  · have e : (univ : Set M).domRestrict j₁ ⟨x, trivial⟩ =
        (univ : Set M).domRestrict j₁ ⟨y, trivial⟩ := hxy
    exact congrArg Subtype.val (h₁.injective e)
  · have hy : y ∈ j₁ '' univ ∪ j₂ '' ∅ := hu ▸ mem_univ y
    simpa using hy

/-- The same with the single piece second: it keeps its orientation too. -/
theorem IsOrientedRegluing.exists_preserves_bijective_snd
    {ψ : ↥((∅ : Set M) ∩ univ) → ↥((∅ : Set M) ∩ univ)}
    (h : IsOrientedRegluing oM (∅ : Set M) univ ψ oN) :
    ∃ j : M → N, Function.Bijective j ∧ oM.Preserves oN j := by
  obtain ⟨-, -, j₁, j₂, -, h₂, hu, -, -, hs, -⟩ := h
  refine ⟨j₂, ⟨fun x y hxy => ?_, fun y => ?_⟩, fun x => (hs x (by simp)).2⟩
  · have e : (univ : Set M).domRestrict j₂ ⟨x, trivial⟩ =
        (univ : Set M).domRestrict j₂ ⟨y, trivial⟩ := hxy
    exact congrArg Subtype.val (h₂.injective e)
  · have hy : y ∈ j₁ '' ∅ ∪ j₂ '' univ := hu ▸ mem_univ y
    simpa using hy

/-- The result is unique: two oriented manifolds reglued from the same pieces by the same map are
homeomorphic by a map that preserves orientation. -/
theorem IsOrientedRegluing.unique_orientedHomeomorph {X Y Z : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {oX : Manifold.Orientation (𝓡 3) X} {oY : Manifold.Orientation (𝓡 3) Y}
    {oZ : Manifold.Orientation (𝓡 3) Z} {A B : Set X} {χ : ↥(A ∩ B) → ↥(A ∩ B)}
    (h : IsOrientedRegluing oX A B χ oY) (h' : IsOrientedRegluing oX A B χ oZ) :
    ∃ Φ : Y ≃ₜ Z, oY.HomeomorphPreserves oZ Φ :=
  h.exists_homeomorphPreserves h'

/-- Compact pieces are glued to a compact space. -/
theorem IsOrientedRegluing.compactSpace (h : IsOrientedRegluing oM H₁ H₂ ψ oN)
    (h₁ : IsCompact H₁) (h₂ : IsCompact H₂) : CompactSpace N := by
  obtain ⟨-, -, j₁, j₂, hj₁, hj₂, hu, -⟩ := h
  have : CompactSpace H₁ := isCompact_iff_compactSpace.1 h₁
  have : CompactSpace H₂ := isCompact_iff_compactSpace.1 h₂
  refine ⟨?_⟩
  rw [← hu, ← range_domRestrict, ← range_domRestrict]
  exact (isCompact_range hj₁.continuous).union (isCompact_range hj₂.continuous)

/-- A space is split, by the empty surface, into itself and nothing. -/
theorem isTwoSidedSplitting_univ_empty (X : Type*) [TopologicalSpace X] :
    IsTwoSidedSplitting (univ : Set X) ∅ := by
  have : IsEmpty ↥((univ : Set X) ∩ ∅) := ⟨fun x => x.2.2⟩
  refine ⟨isClosed_univ, isClosed_empty, union_empty _, by simp, fun p => isEmptyElim p.1, ?_,
    fun x => isEmptyElim x⟩
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology
    (fun p => isEmptyElim p.1) fun s _ => by simp [eq_empty_of_isEmpty s]

/-- Regluing by a map which extends to a self-map `R` of the manifold that preserves orientation
on the second piece gives the manifold back, with its orientation. -/
theorem isOrientedRegluing_of_extends (hs : IsTwoSidedSplitting H₁ H₂) (R : M ≃ₜ M)
    (hR : R '' H₂ = H₂) (hR' : ∀ x ∈ interior H₂, ContMDiffAt (𝓡 3) (𝓡 3) ∞ R.symm x)
    (hR'' : ∀ x ∈ interior H₂, oM.PreservesAt oM R.symm x)
    (hψ : IsHomeomorph ψ) (he : ∀ x : ↥(H₁ ∩ H₂), (ψ x : M) = R x) :
    IsOrientedRegluing oM H₁ H₂ ψ oM := by
  have hR₂ : R.symm '' H₂ = H₂ := by
    conv_lhs => rw [← hR]
    rw [← image_comp]
    simp
  refine ⟨hs, hψ, id, R.symm, hs.1.isClosedEmbedding_subtypeVal,
    R.symm.isClosedEmbedding.comp hs.2.1.isClosedEmbedding_subtypeVal, ?_, ?_, fun x => ?_,
    fun x hx => ⟨hR' x hx, hR'' x hx⟩, fun x _ => ⟨contMDiffAt_id, oM.preservesAt_id x⟩⟩
  · rw [image_id, hR₂, hs.2.2.1]
  · rw [image_id, image_id, hR₂]
  · simp [he]

/-- The identity regluing gives the manifold back, with its orientation. -/
theorem isOrientedRegluing_id (hs : IsTwoSidedSplitting H₁ H₂) :
    IsOrientedRegluing oM H₁ H₂ id oM :=
  isOrientedRegluing_of_extends hs (Homeomorph.refl M) (image_id _) (fun _ _ => contMDiffAt_id)
    (fun x _ => oM.preservesAt_id x) (Homeomorph.refl _).isHomeomorph fun _ => rfl

/-- The hemispheres of the 3-sphere, glued by the identity. -/
theorem isOrientedRegluing_hemispheres
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) :
    IsOrientedRegluing o
      {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫}
      {x | ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫ ≤ 0} id o :=
  isOrientedRegluing_id (isTwoSidedSplitting_hemispheres hv)

/-- The half turn about the third axis. -/
noncomputable def axisHalfTurn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearIsometryEquiv.piLpCongrRight 2
    ![LinearIsometryEquiv.neg ℝ, LinearIsometryEquiv.neg ℝ, LinearIsometryEquiv.refl ℝ ℝ]

theorem axisHalfTurn_symm : axisHalfTurn.symm = axisHalfTurn := by
  ext x i
  fin_cases i <;> simp [axisHalfTurn] <;> rfl

theorem det_axisHalfTurn_pos :
    0 < LinearMap.det (axisHalfTurn.toContinuousLinearEquiv.toLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, axisHalfTurn, EuclideanSpace.basisFun_apply]

/-- Ball and outside, glued by a half turn of the sphere, give space back with its orientation. -/
theorem isOrientedRegluing_axisHalfTurn :
    IsOrientedRegluing (Manifold.Orientation.euclidean 3)
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} {x | 1 ≤ ‖x‖}
      (fun x => ⟨axisHalfTurn (x : EuclideanSpace ℝ (Fin 3)),
        (axisHalfTurn.norm_map _).trans_le x.2.1, x.2.2.trans_eq (axisHalfTurn.norm_map _).symm⟩)
      (Manifold.Orientation.euclidean 3) := by
  have hp := Manifold.Orientation.euclidean_preserves_of_det_pos
    axisHalfTurn.toContinuousLinearEquiv det_axisHalfTurn_pos
  refine isOrientedRegluing_of_extends isTwoSidedSplitting_ball axisHalfTurn.toHomeomorph ?_ ?_ ?_
    (axisHalfTurn.toHomeomorph.subtype fun x => by simp).isHomeomorph fun _ => rfl
  · ext y
    refine ⟨?_, fun hy => ⟨axisHalfTurn.symm y, ?_, axisHalfTurn.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact le_of_le_of_eq hx (axisHalfTurn.norm_map x).symm
    · exact le_of_le_of_eq hy (axisHalfTurn.symm.norm_map y).symm
  · exact fun x _ => (axisHalfTurn.symm.contDiff (n := ∞)).contMDiff.contMDiffAt
  · intro x _
    change (Manifold.Orientation.euclidean 3).PreservesAt _ (⇑axisHalfTurn.symm) x
    rw [axisHalfTurn_symm]
    exact hp x

/-- Non-example. The antipodal map reverses the orientation of the sphere, so no oriented
manifold is reglued by it from the ball and the outside of space. -/
theorem not_isOrientedRegluing_antipodal {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    (oN : Manifold.Orientation (𝓡 3) N) :
    ¬ IsOrientedRegluing (Manifold.Orientation.euclidean 3)
      {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} {x | 1 ≤ ‖x‖}
      (fun x => ⟨-(x : EuclideanSpace ℝ (Fin 3)),
        (norm_neg _).trans_le x.2.1, x.2.2.trans_eq (norm_neg _).symm⟩) oN := by
  rintro ⟨hs, -, j₁, j₂, e₁, e₂, -, hi, hg, hr, hl⟩
  let S := EuclideanSpace ℝ (Fin 3)
  let f : S → N := fun x => if ‖x‖ ≤ 1 then j₁ x else j₂ (-x)
  have hout : ∀ x : S, 1 ≤ ‖x‖ → f x = j₂ (-x) := fun x hx => by
    by_cases h : ‖x‖ ≤ 1
    · exact (if_pos h).trans (hg ⟨x, h, hx⟩)
    · exact if_neg h
  have hneg : ∀ x : S, 1 ≤ ‖x‖ → 1 ≤ ‖-x‖ := fun x hx => by rwa [norm_neg]
  have hc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h₁ : ContinuousOn f {x | ‖x‖ ≤ 1} :=
      (continuousOn_iff_continuous_domRestrict.2 e₁.continuous).congr fun y hy => if_pos hy
    have h₂ : ContinuousOn f {x | 1 ≤ ‖x‖} :=
      ((continuousOn_iff_continuous_domRestrict.2 e₂.continuous).comp continuousOn_neg
        fun y hy => hneg y hy).congr hout
    exact ((h₁.union_of_isClosed h₂ hs.1 hs.2.1).mono hs.2.2.1.superset).continuousAt
      Filter.univ_mem
  have hinj₁ := injOn_iff_injective.2 e₁.injective
  have hinj₂ := injOn_iff_injective.2 e₂.injective
  have hmix : ∀ x y : S, ‖x‖ ≤ 1 → 1 < ‖y‖ → f x ≠ f y := fun x y hx hy e => by
    rw [show f x = j₁ x from if_pos hx, hout y hy.le] at e
    obtain ⟨z, hz, hzx⟩ := hi.subset ⟨⟨x, hx, rfl⟩, -y, hneg y hy.le, e.symm⟩
    obtain rfl : z = x := hinj₁ hz.1 hx hzx
    have hzy : -z = -y := hinj₂ (hneg z hz.2) (hneg y hy.le) ((hg ⟨z, hz⟩).symm.trans e)
    rw [neg_inj] at hzy
    subst hzy
    exact absurd hx (not_le.2 hy)
  have hinj : InjOn f univ := fun x _ y _ e => by
    rcases le_or_gt ‖x‖ 1 with hx | hx <;> rcases le_or_gt ‖y‖ 1 with hy | hy
    · exact hinj₁ hx hy (by rwa [show f x = j₁ x from if_pos hx,
        show f y = j₁ y from if_pos hy] at e)
    · exact absurd e (hmix x y hx hy)
    · exact absurd e.symm (hmix y x hy hx)
    · rw [hout x hx.le, hout y hy.le] at e
      exact neg_injective (hinj₂ (hneg x hx.le) (hneg y hy.le) e)
  let o := Manifold.Orientation.euclidean 3
  have hid : ∀ z : S, o.HasLocalSign (id : S → S) z 1 := fun z =>
    Manifold.Orientation.hasLocalSign_of_det_pos (LinearEquiv.refl ℝ _) z (by simp)
  have h0 : (0 : S) ∈ interior {x : S | ‖x‖ ≤ 1} :=
    mem_interior.2 ⟨Metric.ball 0 1, fun y hy => (mem_ball_zero_iff.1 hy).le, Metric.isOpen_ball,
      Metric.mem_ball_self one_pos⟩
  have hpos : oN.HasLocalSign f 0 1 :=
    (hasLocalSign_comp_of_preservesAt (hid 0) continuousAt_id (hl _ h0).2 (hl _ h0).1).congr
      (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 h0) fun y hy => (if_pos hy).symm)
  let p : S := EuclideanSpace.single 0 2
  have hp : 1 < ‖p‖ := by norm_num [p, PiLp.norm_single, S]
  have hp' : -p ∈ interior {x : S | 1 ≤ ‖x‖} :=
    mem_interior.2 ⟨{x | 1 < ‖x‖}, fun y (hy : 1 < ‖y‖) => hy.le,
      isOpen_lt continuous_const continuous_norm, by simpa using hp⟩
  have hneg' : o.HasLocalSign (fun w : S => -w) p (-1) := by
    have h := Manifold.Orientation.HasLocalSign.comp_linear_add (d := -1) (y := p)
      (ContinuousLinearEquiv.neg ℝ : S ≃L[ℝ] S) 0 (Or.inr ⟨rfl, by
        have : (ContinuousLinearEquiv.neg ℝ : S ≃L[ℝ] S).toLinearEquiv.toLinearMap =
            (-1 : ℝ) • LinearMap.id := by ext; simp
        rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
        norm_num⟩) (hid _)
    simpa using h
  have hfneg : oN.HasLocalSign f p (-1) :=
    (hasLocalSign_comp_of_preservesAt hneg' continuous_neg.continuousAt (hr _ hp').2
      (hr _ hp').1).congr (Filter.eventually_of_mem
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hp) fun y hy =>
          (hout y (le_of_lt hy)).symm)
  exact absurd ((hpos.of_isPreconnected (by norm_num) isOpen_univ hc.continuousOn hinj
    isPreconnected_univ subset_rfl (mem_univ _) (mem_univ p)).unique isOpen_univ hc.continuousOn
      hinj (mem_univ p) hfneg) (by norm_num)

/-- Non-example. A map which is not injective is no gluing map. -/
theorem not_isOrientedRegluing_const {a b : ↥(H₁ ∩ H₂)} (hab : a ≠ b) :
    ¬ IsOrientedRegluing oM H₁ H₂ (fun _ => a) oN :=
  fun h => hab (h.bijective.1 (a₁ := a) (a₂ := b) rfl)

/-- Non-example. Pieces that overlap are not cut along a two-sided surface. -/
theorem not_isOrientedRegluing_overlap [Nonempty M]
    {ψ : ↥((univ : Set M) ∩ univ) → ↥((univ : Set M) ∩ univ)} :
    ¬ IsOrientedRegluing oM (univ : Set M) univ ψ oN := fun h => by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨c, -, hc⟩ := h.1.2.2.2.2
  have := ((hc ⟨x, trivial, trivial⟩).2 1).1
  norm_num at this

/-- Non-example. A plane is no closed surface, so the two half-spaces which it bounds are no
pieces of a regluing. -/
theorem not_isOrientedRegluing_halfSpaces :
    ¬ IsOrientedRegluing (Manifold.Orientation.euclidean 3)
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ 0} {x | 0 ≤ x 0} id
      (Manifold.Orientation.euclidean 3) := fun h => by
  obtain ⟨R, hR⟩ := h.1.2.2.2.1.isBounded.subset_closedBall 0
  have hp : EuclideanSpace.single 1 (|R| + 1) ∈
      {x : EuclideanSpace ℝ (Fin 3) | x 0 ≤ 0} ∩ {x | 0 ≤ x 0} := by simp
  have hR' := hR hp
  rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hR'
  linarith [le_abs_self R]

/-- No regluing of pieces of the 3-sphere gives the Euclidean space. -/
theorem not_isOrientedRegluing_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {A B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (χ : ↥(A ∩ B) → ↥(A ∩ B)) (oR : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsOrientedRegluing o A B χ oR := fun h =>
  (not_compactSpace_iff.2 (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin 3))))
    (h.compactSpace h.1.1.isCompact h.1.2.1.isCompact)

/-- The first piece for the spheres of radius `1`, `2`, `3`: the ball and the second shell. -/
def shellsFst : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖x‖ ≤ 1 ∨ 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3}

/-- The second piece for the spheres of radius `1`, `2`, `3`: the first shell and the outside. -/
def shellsSnd : Set (EuclideanSpace ℝ (Fin 3)) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 ∨ 3 ≤ ‖x‖}

theorem norm_of_mem_shells (x : ↥(shellsFst ∩ shellsSnd)) :
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 ∨ ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 2 ∨
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 3 := by
  obtain ⟨h | ⟨h, h'⟩, ⟨k, k'⟩ | k⟩ := x.2 <;>
    first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

/-- The three spheres are permuted cyclically: radius `1` to `3`, `2` to `1`, `3` to `2`, with the
signs for which their orientations as boundary of the first piece are kept. -/
noncomputable def shellsCycle : ↥(shellsFst ∩ shellsSnd) → ↥(shellsFst ∩ shellsSnd) :=
  fun x => ⟨(if ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 then (3 : ℝ)
    else if ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 2 then -(1 / 2) else -(2 / 3)) •
      (x : EuclideanSpace ℝ (Fin 3)), by
    obtain h | h | h := norm_of_mem_shells x <;>
      norm_num [shellsFst, shellsSnd, norm_smul, h]⟩

/-- Non-example, the direction of gluing: `x` of the first piece is glued to `ψ x` in the second.
With the three spheres permuted by `shellsCycle`, the two shells close up to a compact component,
so space is not obtained; glued the other way round they would lie in one chain. -/
theorem not_isOrientedRegluing_shellsCycle
    (o oR : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsOrientedRegluing o shellsFst shellsSnd shellsCycle oR := by
  rintro ⟨-, -, j₁, j₂, h₁, h₂, hu, hi, hψ, -, -⟩
  have hseam : ∀ a ∈ shellsFst, ∀ b ∈ shellsSnd, j₁ a = j₂ b →
      ∃ h : a ∈ shellsFst ∩ shellsSnd, b = shellsCycle ⟨a, h⟩ := by
    intro a ha b hb hab
    obtain ⟨x, hx, hxa⟩ : j₁ a ∈ j₁ '' (shellsFst ∩ shellsSnd) :=
      hi ▸ ⟨mem_image_of_mem j₁ ha, b, hb, hab.symm⟩
    obtain rfl : x = a :=
      congrArg Subtype.val (h₁.injective (a₁ := ⟨x, hx.1⟩) (a₂ := ⟨a, ha⟩) hxa)
    exact ⟨hx, congrArg Subtype.val (h₂.injective (a₁ := ⟨b, hb⟩)
      (a₂ := ⟨_, (shellsCycle ⟨x, hx⟩).2.2⟩) (hab.symm.trans (hψ ⟨x, hx⟩)))⟩
  let A : Set (EuclideanSpace ℝ (Fin 3)) := {x | 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3}
  let B : Set (EuclideanSpace ℝ (Fin 3)) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}
  let A' : Set (EuclideanSpace ℝ (Fin 3)) := {x | ‖x‖ ≤ 1}
  let B' : Set (EuclideanSpace ℝ (Fin 3)) := {x | 3 ≤ ‖x‖}
  have e₁ : shellsFst = A' ∪ A := rfl
  have e₂ : shellsSnd = B ∪ B' := rfl
  have hc₁ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), IsClosed T → T ⊆ shellsFst →
      IsClosed (j₁ '' T) := fun T hT hsub => by
    have := h₁.isClosedMap (Subtype.val ⁻¹' T) (hT.preimage continuous_subtype_val)
    rwa [show shellsFst.domRestrict j₁ '' (Subtype.val ⁻¹' T) = j₁ '' T by
      rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub]] at this
  have hc₂ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)), IsClosed T → T ⊆ shellsSnd →
      IsClosed (j₂ '' T) := fun T hT hsub => by
    have := h₂.isClosedMap (Subtype.val ⁻¹' T) (hT.preimage continuous_subtype_val)
    rwa [show shellsSnd.domRestrict j₂ '' (Subtype.val ⁻¹' T) = j₂ '' T by
      rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_eq_right.2 hsub]] at this
  have hk : ∀ r s : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 3) | r ≤ ‖x‖ ∧ ‖x‖ ≤ s} := fun r s =>
    (isCompact_closedBall 0 s).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun x hx => by simpa using hx.2
  let C := j₁ '' A ∪ j₂ '' B
  have hC : IsCompact C := by
    refine ((hk 2 3).image_of_continuousOn ?_).union ((hk 1 2).image_of_continuousOn ?_)
    · exact (continuousOn_iff_continuous_domRestrict.2 h₁.continuous).mono (e₁ ▸ subset_union_right)
    · exact (continuousOn_iff_continuous_domRestrict.2 h₂.continuous).mono (e₂ ▸ subset_union_left)
  have hne : C.Nonempty := ⟨j₁ (EuclideanSpace.single 0 2),
    Or.inl ⟨_, by norm_num [A], rfl⟩⟩
  have hcompl : Cᶜ = j₁ '' A' ∪ j₂ '' B' := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · rcases (hu ▸ mem_univ y : y ∈ j₁ '' shellsFst ∪ j₂ '' shellsSnd) with
        ⟨a, ha | ha, rfl⟩ | ⟨b, hb | hb, rfl⟩
      exacts [Or.inl ⟨a, ha, rfl⟩, (hy (Or.inl ⟨a, ha, rfl⟩)).elim,
        (hy (Or.inr ⟨b, hb, rfl⟩)).elim, Or.inr ⟨b, hb, rfl⟩]
    · rintro y (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) (⟨a', ha', e⟩ | ⟨b', hb', e⟩)
      · have := congrArg Subtype.val
          (h₁.injective (a₁ := ⟨a', Or.inr ha'⟩) (a₂ := ⟨a, Or.inl ha⟩) e)
        simp only [A, A', mem_ofPred_eq] at ha ha'
        subst this
        linarith
      · obtain ⟨hx, rfl⟩ := hseam a (Or.inl ha) b' (Or.inl hb') e.symm
        simp only [A', B, mem_ofPred_eq] at ha hb'
        obtain h | h | h := norm_of_mem_shells ⟨a, hx⟩ <;>
          (revert ha hb'; norm_num [shellsCycle, norm_smul, h])
      · obtain ⟨hx, rfl⟩ := hseam a' (Or.inr ha') b (Or.inr hb) e
        simp only [A, B', mem_ofPred_eq] at ha' hb
        obtain h | h | h := norm_of_mem_shells ⟨a', hx⟩ <;>
          (revert ha' hb; norm_num [shellsCycle, norm_smul, h])
      · have := congrArg Subtype.val
          (h₂.injective (a₁ := ⟨b', Or.inl hb'⟩) (a₂ := ⟨b, Or.inr hb⟩) e)
        simp only [B, B', mem_ofPred_eq] at hb hb'
        subst this
        linarith
  have ho : IsOpen C := isClosed_compl_iff.1 (hcompl ▸
    (hc₁ A' (isClosed_le continuous_norm continuous_const) (e₁ ▸ subset_union_left)).union
      (hc₂ B' (isClosed_le continuous_const continuous_norm) (e₂ ▸ subset_union_right)))
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3))
    (IsClopen.eq_univ ⟨hC.isClosed, ho⟩ hne ▸ hC)

section SmoothSurgery

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
  [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {E : Type} [TopologicalSpace E] [CompactSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) E]
  [IsManifold (𝓡 2) ∞ E] {c : E × ℝ → X} {f : Diffeomorph (𝓡 2) (𝓡 2) E E ∞} {ι : X → Y}
  {φ : E × ℝ → Y} {oX : Manifold.Orientation (𝓡 3) X} {oY : Manifold.Orientation (𝓡 3) Y}
  {A B : Set X} {χ : ↥(A ∩ B) → ↥(A ∩ B)}

/-- Property. Smooth surgery is an oriented regluing: when a closed surface with bicollar `c`
separates `X` into `A`, with the negative levels, and `B`, surgery along it by the diffeomorphism
`f` with the orientation of `X` off the cut reglues `A` and `B` by `f`, a point `x` on the side of
`A` being glued to `f x` on the side of `B`. -/
theorem isOrientedRegluing_of_smooth_surgery
    (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ) (hA : IsClosed A) (hB : IsClosed B)
    (hu : A ∪ B = univ) (hE : A ∩ B = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ A)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ B)
    (ho : ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), oX.PreservesAt oY ι y)
    (hχ : ∀ (x : ↥(A ∩ B)) (y : E), (x : X) = c (y, 0) → (χ x : X) = c (f y, 0)) :
    IsOrientedRegluing oX A B χ oY :=
  FurtherTheory.isOrientedRegluing_of_isCutSurgery hs hA hB hu hE hneg hpos ho hχ

/-- Property. In the smooth setting nothing else is an oriented regluing: every manifold reglued
from the two sides of such a surface by `f` is the smooth surgery, up to a homeomorphism which
preserves orientation. -/
theorem IsOrientedRegluing.homeomorphPreserves_smooth_surgery {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {oZ : Manifold.Orientation (𝓡 3) Z} (h : IsOrientedRegluing oX A B χ oZ)
    (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ) (hE : A ∩ B = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ A)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ B)
    (ho : ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), oX.PreservesAt oY ι y)
    (hχ : ∀ (x : ↥(A ∩ B)) (y : E), (x : X) = c (y, 0) → (χ x : X) = c (f y, 0)) :
    ∃ Φ : Z ≃ₜ Y, oZ.HomeomorphPreserves oY Φ :=
  h.exists_homeomorphPreserves
    (isOrientedRegluing_of_smooth_surgery hs h.1.1 h.1.2.1 h.1.2.2.1 hE hneg hpos ho hχ)

/-- **Smooth surgery is the model.**  For a smooth surface and a diffeomorphism `f`, with smooth
surgery `Y` as above, the oriented manifolds reglued from `A` and `B` by `f` are exactly those to
which `Y` is carried by a homeomorphism that is smooth and preserves orientation off the seam. -/
theorem isOrientedRegluing_iff_smooth_surgery
    (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡 2) c f ι φ) (hA : IsClosed A) (hB : IsClosed B)
    (hu : A ∪ B = univ) (hE : A ∩ B = c '' ((univ : Set E) ×ˢ {0}))
    (hneg : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 0, c (x, t) ∈ A)
    (hpos : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ∈ B)
    (ho : ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}), oX.PreservesAt oY ι y)
    (hχ : ∀ (x : ↥(A ∩ B)) (y : E), (x : X) = c (y, 0) → (χ x : X) = c (f y, 0))
    {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
    [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} :
    IsOrientedRegluing oX A B χ oZ ↔ ∃ Φ : Y ≃ₜ Z, ∀ y ∉ c '' ((univ : Set E) ×ˢ {0}),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ Φ (ι y) ∧ oY.PreservesAt oZ Φ (ι y) :=
  FurtherTheory.isOrientedRegluing_iff_exists_homeomorph hs hA hB hu hE hneg hpos ho hχ

/-- Property. Smooth surgery is an oriented regluing also when its surface has boundary or does not
separate: surgery along any compact two-sided surface `F` by the diffeomorphism `g`, with the
orientation of `X` off the support of `g`, reglues two pieces of `X`, the second a collar on one
side of `F`, by the map which is `g` on its support and the identity elsewhere. -/
theorem exists_isOrientedRegluing_of_smooth_surgery {F : Type} [TopologicalSpace F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {b : F × ℝ → X}
    {g : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) F F ∞} {φ' : F × ℝ → Y}
    (hs : Manifold.IsCutSurgery (𝓡 3) (𝓡∂ 2) b g ι φ')
    (ho : ∀ y ∉ b '' (Manifold.movedSupport g ×ˢ {0}), oX.PreservesAt oY ι y) :
    ∃ (A B : Set X) (χ : ↥(A ∩ B) → ↥(A ∩ B)), B ⊆ b '' ((univ : Set F) ×ˢ Icc 0 1) ∧
      (∀ x ∈ Manifold.movedSupport g, ∃ h : b (x, 0) ∈ A ∩ B, (χ ⟨_, h⟩ : X) = b (g x, 0)) ∧
      (∀ y : ↥(A ∩ B), (y : X) ∉ b '' (Manifold.movedSupport g ×ˢ {0}) → χ y = y) ∧
      IsOrientedRegluing oX A B χ oY :=
  FurtherTheory.exists_isOrientedRegluing_of_isCutSurgery hs ho

end SmoothSurgery

section Handlebodies

/-- Example. For every genus the 3-sphere is two handlebodies glued along their boundary: it has a
Heegaard splitting of that genus, and the identity glues the two sides to the sphere with its
orientation. -/
theorem exists_isOrientedRegluing_handlebodies (g : ℕ)
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ A B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHeegaardSplitting g A B ∧ IsOrientedRegluing o A B id o :=
  let ⟨A, B, h⟩ := exists_isHeegaardSplitting_sphere g
  ⟨A, B, h, isOrientedRegluing_id (FiniteTypeFoundations.Regluing.isTwoSidedSplitting h)⟩

/-- Property. Regluing by an element of the Torelli group: a homology sphere, cut along a connected
surface and glued again by a homeomorphism which acts trivially on the first homology of the
surface, gives a homology sphere. -/
theorem IsOrientedRegluing.isIntegralHomologySphere {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {oX : Manifold.Orientation (𝓡 3) X} {oY : Manifold.Orientation (𝓡 3) Y} {A B : Set X}
    [PathConnectedSpace ↥(A ∩ B)] {χ : C(↥(A ∩ B), ↥(A ∩ B))}
    (h : IsOrientedRegluing oX A B χ oY) (hX : IsIntegralHomologySphere (𝓡 3) X)
    (hχ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom χ) = CategoryTheory.CategoryStruct.id _) :
    IsIntegralHomologySphere (𝓡 3) Y :=
  FurtherTheory.isIntegralHomologySphere_of_isOrientedRegluing h hX hχ

/-- The complex coordinates `(z, w)` of a point of the 3-sphere. -/
noncomputable def sphereCoords (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ × ℂ :=
  (⟨(x : EuclideanSpace ℝ (Fin 4)) 0, (x : EuclideanSpace ℝ (Fin 4)) 1⟩,
    ⟨(x : EuclideanSpace ℝ (Fin 4)) 2, (x : EuclideanSpace ℝ (Fin 4)) 3⟩)

/-- The solid torus `|z| ≤ |w|` of the 3-sphere. -/
def solidTorusFst : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ‖(sphereCoords x).1‖ ≤ ‖(sphereCoords x).2‖}

/-- The solid torus `|w| ≤ |z|` of the 3-sphere. -/
def solidTorusSnd : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ‖(sphereCoords x).2‖ ≤ ‖(sphereCoords x).1‖}

theorem solidTori_eq : solidTorusFst = FurtherTheory.SolidTori.fst ∧
    solidTorusSnd = FurtherTheory.SolidTori.snd :=
  ⟨Set.ext fun x => (FurtherTheory.CliffordLens.notMem_iff x).2.symm,
    Set.ext fun x => (FurtherTheory.CliffordLens.notMem_iff x).1.symm⟩

/-- Value. The map of the common torus of the two solid tori which is `(z, w) ↦ (z w, z⁻¹)` in the
angles glues them to the sphere with its orientation; its inverse does not glue them to a sphere. -/
theorem exists_isOrientedRegluing_solidTori_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ χ : ↥(solidTorusFst ∩ solidTorusSnd) ≃ₜ ↥(solidTorusFst ∩ solidTorusSnd),
      (∀ x, sphereCoords (χ x) = (√2 * (sphereCoords x).1 * (sphereCoords x).2,
        (starRingEnd ℂ) (sphereCoords x).1)) ∧
      IsOrientedRegluing o solidTorusFst solidTorusSnd χ o ∧
      ∀ oR : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        ¬ IsOrientedRegluing o solidTorusFst solidTorusSnd χ.symm oR := by
  rw [solidTori_eq.1, solidTori_eq.2]
  refine ⟨_, fun x => ?_, FurtherTheory.SolidTori.isOrientedRegluing_sphere o, fun oR h => ?_⟩
  · have h := FurtherTheory.SolidTori.coord_torusMap 1 x
    rw [pow_one] at h
    exact Prod.ext h.1 h.2
  · have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact FurtherTheory.SolidTori.not_simplyConnectedSpace h.isRegluing
      (EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num))

/-- Value. The map which is `(z, w) ↦ (z⁴ w, z⁻¹)` in the angles glues the solid tori to the lens
space `L(4, 1)`, oriented by the sphere. -/
theorem exists_isOrientedRegluing_solidTori_lens :
    ∃ χ : ↥(solidTorusFst ∩ solidTorusSnd) ≃ₜ ↥(solidTorusFst ∩ solidTorusSnd),
      (∀ x, sphereCoords (χ x) = ((√2 * (sphereCoords x).1) ^ 4 * (sphereCoords x).2,
        (starRingEnd ℂ) (sphereCoords x).1)) ∧
      IsOrientedRegluing (Manifold.sphereOrientation 3) solidTorusFst solidTorusSnd χ
        (SphereQuotient.orientation Quaternion.quarterSubgroup) ∧
      IsOrientedLensSpace 4 1 (SphereQuotient.orientation Quaternion.quarterSubgroup) := by
  rw [solidTori_eq.1, solidTori_eq.2]
  exact ⟨_, fun x => Prod.ext (FurtherTheory.SolidTori.coord_torusMap 4 x).1
    (FurtherTheory.SolidTori.coord_torusMap 4 x).2, FurtherTheory.SolidTori.isOrientedRegluing_lens,
    FurtherTheory.CliffordLens.isOrientedLensSpace_quarter⟩

end Handlebodies

end Manifold3
