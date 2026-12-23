/-
Smooth triangulations of an oriented surface with the same arcs.
-/
import Canon.Lemmas.Surface.IdealRealization.FaceEmbedding
import Canon.Lemmas.Surface.IdealRealization.FaceStep
import Canon.Lemmas.Surface.IdealTriangulation.PositiveFace
import Canon.Lemmas.Surface.IdealTriangulation.SmoothInverse
import Canon.Lemmas.Surface.NormalCurvePieces.Lift
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Triangulations with the same arcs

The arcs of a triangulation of an oriented surface determine its triangles, and the orientation
determines the cyclic order in which the sides of a triangle follow each other.  So a smooth,
positively oriented ideal triangulation holds nothing besides its arcs, up to the names of the
triangles and the side of each triangle that is listed first.

Two parametrisations of one triangle differ by a homeomorphism of the ideal triangle.  The triangle
lies on the left of each of its sides, so this homeomorphism keeps the directions of the sides; and
it keeps the corners, at each of which the end of one side meets the beginning of the next.

## Main results

* `RefinedNotions.SameArcs.exists_faceSet_eq`: triangulations with the same arcs have the same
  triangles.
* `RefinedNotions.exists_side_eq_of_edgeSet_eq`: the sides of each triangle follow each other in the
  same cyclic order.
-/

open Set Topology Module Filter
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SameArcs

open Surface

/-! ### Homeomorphisms of the triangle -/

/-- On a compact set of points of the ideal triangle each coordinate stays away from `1`. -/
theorem exists_lt_one {C : Set idealTriangle} (hC : IsCompact C) (i : Fin 3) :
    ∃ M < 1, ∀ x ∈ C, (x : Fin 3 → ℝ) i ≤ M := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, one_pos, by simp⟩
  · obtain ⟨x₀, -, hmax⟩ := hC.exists_isMaxOn hne
      ((continuous_apply i).comp continuous_subtype_val).continuousOn
    exact ⟨_, idealTriangle_lt_one x₀.2 i, fun x hx => hmax hx⟩

/-- The points of the ideal triangle whose coordinates are at most `c < 1` form a compact set. -/
theorem isCompact_setOf_le {c : ℝ} (hc : c < 1) :
    IsCompact {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ c} := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have h : (Subtype.val '' {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ c} : Set (Fin 3 → ℝ)) =
      stdSimplex ℝ (Fin 3) ∩ Iic fun _ => c := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hx.1, fun i => ((hx.2 i).trans_lt hc).ne⟩, hx.2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨y.2.1, hy⟩
  rw [h]
  exact (isCompact_stdSimplex ℝ (Fin 3)).inter_right isClosed_Iic

/-- The points of the ideal triangle at one height over a side form a connected set. -/
theorem isPreconnected_setOf_eq (i : Fin 3) (s : ℝ) :
    IsPreconnected {x : idealTriangle | (x : Fin 3 → ℝ) i = s} := by
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  have h : (Subtype.val '' {x : idealTriangle | (x : Fin 3 → ℝ) i = s} : Set (Fin 3 → ℝ)) =
      idealTriangle ∩ {x | x i = s} := by
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  rw [h]
  exact (convex_idealTriangle.inter (convex_hyperplane (f := fun x : Fin 3 → ℝ => x i)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ s)).isPreconnected

/-- **A homeomorphism of the ideal triangle that carries each side to a side in its
counterclockwise direction turns the sides round.** -/
theorem apply_add_one_eq (φ : idealTriangle ≃ₜ idealTriangle) {j : Fin 3 → Fin 3}
    (hj : ∀ k (x : idealTriangle), (x : Fin 3 → ℝ) (k + 2) = 0 → (φ x : Fin 3 → ℝ) (j k + 2) = 0)
    (hm : ∀ k (x y : idealTriangle), (x : Fin 3 → ℝ) (k + 2) = 0 → (y : Fin 3 → ℝ) (k + 2) = 0 →
      (x : Fin 3 → ℝ) (k + 1) < (y : Fin 3 → ℝ) (k + 1) →
      (φ x : Fin 3 → ℝ) (j k + 1) < (φ y : Fin 3 → ℝ) (j k + 1)) (k : Fin 3) :
    j (k + 1) = j k + 1 := by
  -- a bound that two coordinates never exceed together
  have hlt : ∀ (y : idealTriangle) {i i' : Fin 3}, 3 / 4 < (y : Fin 3 → ℝ) i →
      3 / 4 < (y : Fin 3 → ℝ) i' → i = i' := by
    intro y i i' h h'
    by_contra hne
    have hs := idealTriangle_sum y.2 i
    have h1 := idealTriangle_nonneg y.2 (i + 1)
    have h2 := idealTriangle_nonneg y.2 (i + 2)
    rcases (by decide : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2) i i' hne with rfl | rfl <;>
      linarith
  let P (k : Fin 3) (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : idealTriangle :=
    ⟨sideAt k t, sideAt_mem k h0 h1⟩
  let x₀ := P k (1 / 2) (by norm_num) (by norm_num)
  let y₀ := P (k + 1) (1 / 2) (by norm_num) (by norm_num)
  have hx₀ := idealTriangle_pos_of_side (φ x₀).2 (hj k x₀ (sideAt_add_two k _))
  have hy₀ := idealTriangle_lt_one (φ y₀).2 (j (k + 1) + 1)
  obtain ⟨c, hc, hc1⟩ := exists_between
    (max_lt (max_lt (by norm_num : (3 / 4 : ℝ) < 1) hy₀) (sub_lt_self 1 hx₀.2))
  simp only [max_lt_iff] at hc
  obtain ⟨⟨hc3, hcy⟩, hcx⟩ := hc
  -- near the corner between the sides `k` and `k + 1` some coordinate of the image exceeds it
  obtain ⟨M, hM, hMle⟩ := exists_lt_one (φ.isCompact_preimage.2 (isCompact_setOf_le hc1)) (k + 1)
  obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hM (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨hsM, hs2⟩ := max_lt_iff.1 hs
  have hex : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 1) = s → ∃ i, c < (φ x : Fin 3 → ℝ) i := by
    intro x hx
    by_contra h
    push Not at h
    exact absurd (hMle x h) (by rw [hx]; exact not_le.2 hsM)
  let x₁ := P k s (by linarith) hs1
  let y₁ := P (k + 1) (1 - s) (by linarith) (by linarith)
  have hx₁ : c < (φ x₁ : Fin 3 → ℝ) (j k + 1) := by
    have h2 := hj k x₁ (sideAt_add_two k _)
    have hlt := hm k x₀ x₁ (sideAt_add_two k _) (sideAt_add_two k _)
      (by simp only [x₀, x₁, P, sideAt_add_one]; exact hs2)
    have hsum := idealTriangle_sum (φ x₁).2 (j k)
    obtain ⟨i, hi⟩ := hex x₁ (sideAt_add_one k s)
    rcases (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) (j k) i with rfl | rfl | rfl
    · linarith
    · exact hi
    · linarith
  have hy₁s : (y₁ : Fin 3 → ℝ) (k + 1) = s := by
    simp only [y₁, P, sideAt_self]
    ring
  have hy₁ : c < (φ y₁ : Fin 3 → ℝ) (j (k + 1)) := by
    have h2 := hj (k + 1) y₁ (sideAt_add_two (k + 1) _)
    have hlt := hm (k + 1) y₁ y₀ (sideAt_add_two (k + 1) _) (sideAt_add_two (k + 1) _)
      (by simp only [y₀, y₁, P, sideAt_add_one]; linarith)
    obtain ⟨i, hi⟩ := hex y₁ hy₁s
    rcases (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) (j (k + 1)) i
      with rfl | rfl | rfl
    · exact hi
    · linarith
    · linarith
  -- the image of the segment between the two points stays at one corner
  have hco : ∀ i : Fin 3, Continuous fun y : idealTriangle => (y : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hsub := ((isPreconnected_setOf_eq (k + 1) s).image φ
    φ.continuous.continuousOn).subset_left_of_subset_union
    (u := {y : idealTriangle | c < (y : Fin 3 → ℝ) (j k + 1)})
    (v := ⋃ (i : Fin 3) (_ : i ≠ j k + 1), {y : idealTriangle | c < (y : Fin 3 → ℝ) i})
    (isOpen_lt continuous_const (hco _))
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_lt continuous_const (hco i))
    (disjoint_left.2 fun y hy hy' => by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy'
      exact hi (hlt y (hc3.trans hyi) (hc3.trans hy)))
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨i, hi⟩ := hex x hx
      by_cases h : i = j k + 1
      · exact Or.inl (h ▸ hi)
      · exact Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩))
    ⟨φ x₁, mem_image_of_mem φ (show x₁ ∈ {x : idealTriangle | (x : Fin 3 → ℝ) (k + 1) = s} from
      sideAt_add_one k s), hx₁⟩
  exact hlt (φ y₁) (hc3.trans hy₁) (hc3.trans (hsub ⟨y₁, hy₁s, rfl⟩))

/-! ### Two parametrisations of one face -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {o : Manifold.Orientation I S} {h : finrank ℝ E' = 2}

/-- The standard basis of the plane. -/
abbrev planeBasis : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

/-- The derivative of a smooth positive face in a chart of the surface. -/
theorem exists_hasFDerivWithinAt {α : idealTriangle → S} (hα : IsPositiveFace o h α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) {s : S}
    (hs : α ⟨_, hp⟩ = s) :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → S) (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E'),
      (∀ q hq, g q = α ⟨planeToTriangle q, hq⟩) ∧
      HasFDerivWithinAt (extChartAt I s ∘ g) (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E')
        (planeToTriangle ⁻¹' idealTriangle) p ∧
      ((planeBasis.map A.toLinearEquiv).reindex (finCongr h.symm)).orientation = o.toFun s := by
  obtain ⟨g, hg, hgs, hgb⟩ := hα
  obtain rfl : g p = s := (hg p hp).trans hs
  obtain ⟨b, hb, hbo⟩ := hgb p hp
  have hd := (((hgs p hp).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt).2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_id, Function.comp_id, modelWithCornersSelf_coe, range_id,
    inter_univ, id_eq] at hd
  let b' : Basis (Fin 2) ℝ E' := b
  let A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E' :=
    (planeBasis.equiv b' (Equiv.refl _)).toContinuousLinearEquiv
  have hbA : planeBasis.map A.toLinearEquiv = b' := by
    refine Basis.eq_of_apply_eq fun i => ?_
    rw [Basis.map_apply]
    exact Basis.equiv_apply _ _ _ _
  have hA : (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E') = mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      I g (planeToTriangle ⁻¹' idealTriangle) p := by
    refine ContinuousLinearMap.coe_injective (planeBasis.ext fun i => ?_)
    refine (Basis.equiv_apply _ _ _ _).trans ((hb i).trans (congrArg _ ?_))
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact ⟨g, A, hg, hA ▸ hd, hbA ▸ hbo⟩

/-- **Two smooth positive parametrisations of one face** differ by a homeomorphism of the triangle
whose derivative has a positive determinant, also at the points of the sides. -/
theorem exists_hasFDerivWithinAt_transition {α β : idealTriangle → S} (hα : IsPositiveFace o h α)
    (hβ : IsPositiveFace o h β) (φ : idealTriangle ≃ₜ idealTriangle) (hφ : ∀ x, β (φ x) = α x)
    {Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ∀ p hp, Φ p = triangleToPlane (φ ⟨planeToTriangle p, hp⟩))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : planeToTriangle p ∈ idealTriangle) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivWithinAt Φ L (planeToTriangle ⁻¹' idealTriangle) p ∧
      0 < L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
        L (EuclideanSpace.single 0 1) 1 * L (EuclideanSpace.single 1 1) 0 := by
  have hΦm : ∀ q (hq : planeToTriangle q ∈ idealTriangle),
      planeToTriangle (Φ q) = φ ⟨planeToTriangle q, hq⟩ := fun q hq => by
    rw [hΦ q hq, planeToTriangle_triangleToPlane (φ _).2]
  have hΦs : MapsTo Φ (planeToTriangle ⁻¹' idealTriangle) (planeToTriangle ⁻¹' idealTriangle) :=
    fun q hq => by
      show planeToTriangle (Φ q) ∈ idealTriangle
      rw [hΦm q hq]
      exact (φ _).2
  have hΦc : ContinuousOn Φ (planeToTriangle ⁻¹' idealTriangle) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : (planeToTriangle ⁻¹' idealTriangle).domRestrict Φ = fun q : planeToTriangle ⁻¹'
        idealTriangle => triangleToPlane (φ ⟨planeToTriangle q.1, q.2⟩) := funext fun q => hΦ q q.2
    rw [he]
    exact continuous_triangleToPlane.comp (continuous_subtype_val.comp (φ.continuous.comp
      ((continuous_planeToTriangle.comp continuous_subtype_val).subtype_mk _)))
  obtain ⟨g, A, hg, hA, hAo⟩ := exists_hasFDerivWithinAt hα hp rfl
  obtain ⟨g', B, hg', hB, hBo⟩ := exists_hasFDerivWithinAt hβ (hΦs hp)
    (s := α ⟨planeToTriangle p, hp⟩) ((congrArg β (Subtype.ext (hΦm p hp))).trans (hφ _))
  have hL := HasFDerivWithinAt.of_comp_of_leftInverse
    ((hΦc p hp).tendsto_nhdsWithin hΦs) hB hA (eventually_nhdsWithin_of_forall fun q hq => by
      show extChartAt I _ (g' (Φ q)) = extChartAt I _ (g q)
      rw [hg' _ (hΦs hq), hg _ hq]
      exact congrArg _ ((congrArg β (Subtype.ext (hΦm q hq))).trans (hφ _)))
    (f'symm := (B.symm : E' →L[ℝ] EuclideanSpace ℝ (Fin 2))) B.symm_apply_apply hp
  refine ⟨_, hL, ?_⟩
  have hdet := (Basis.orientation_eq_iff_det_pos _ _).1 (hBo.trans hAo.symm)
  rw [Basis.det_reindex, Basis.det_map, Basis.det_apply, Matrix.det_fin_two] at hdet
  simpa [Basis.toMatrix_apply, mul_comm] using hdet

/-! ### The direction of a side -/

/-- The linear part of a barycentric coordinate of the plane. -/
def coordLin : Fin 3 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  ![-EuclideanSpace.proj 0 - EuclideanSpace.proj 1, EuclideanSpace.proj 0, EuclideanSpace.proj 1]

/-- A barycentric coordinate is affine. -/
theorem coordLin_sub (i : Fin 3) (p q : EuclideanSpace ℝ (Fin 2)) :
    coordLin i (q - p) = planeToTriangle q i - planeToTriangle p i := by
  fin_cases i <;> simp [coordLin, planeToTriangle]
  ring

/-- The derivative of a barycentric coordinate. -/
theorem hasFDerivAt_planeToTriangle (i : Fin 3) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun q => planeToTriangle q i) (coordLin i) p := by
  have h : (fun q => planeToTriangle q i) = fun q => planeToTriangle 0 i + coordLin i q :=
    funext fun q => by rw [← sub_zero q, coordLin_sub, sub_zero]; ring
  rw [h]
  exact (coordLin i).hasFDerivAt.const_add _

/-- The area of a parallelogram in the barycentric coordinates at two neighbouring vertices. -/
theorem coordLin_mul_sub (i : Fin 3) (v w : EuclideanSpace ℝ (Fin 2)) :
    coordLin (i + 1) v * coordLin (i + 2) w - coordLin (i + 2) v * coordLin (i + 1) w =
      v 0 * w 1 - v 1 * w 0 := by
  fin_cases i <;> simp [coordLin] <;> ring

/-- The barycentric coordinates of the centre of the triangle. -/
theorem planeToTriangle_centre (i : Fin 3) : planeToTriangle !₂[1 / 3, 1 / 3] i = 1 / 3 := by
  fin_cases i <;> norm_num [planeToTriangle]

/-- The points of the line through a side of the plane triangle. -/
theorem planeToTriangle_sideAt (k : Fin 3) (t : ℝ) :
    planeToTriangle (triangleToPlane (sideAt k t)) = sideAt k t := by
  funext i
  fin_cases k <;> fin_cases i <;> simp [planeToTriangle, sideAt]

/-- The line through a side is run through with constant speed. -/
theorem hasDerivAt_sideAt (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun t => triangleToPlane (sideAt k t))
      (triangleToPlane (sideAt k 1) - triangleToPlane (sideAt k 0)) t := by
  have h : (fun t => triangleToPlane (sideAt k t)) = fun t => triangleToPlane (sideAt k 0) +
      t • (triangleToPlane (sideAt k 1) - triangleToPlane (sideAt k 0)) := by
    funext t
    ext i
    fin_cases k <;> fin_cases i <;> simp [sideAt] <;> ring
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const
    (triangleToPlane (sideAt k 1) - triangleToPlane (sideAt k 0))).const_add
      (triangleToPlane (sideAt k 0))

/-- **The face lies on the left of its sides.**  If a homeomorphism of the triangle between two
smooth positive parametrisations of one face carries the side `k` into the side `j`, it carries
the counterclockwise direction of the one to that of the other. -/
theorem apply_lt_apply {α β : idealTriangle → S} (hα : IsPositiveFace o h α)
    (hβ : IsPositiveFace o h β) (φ : idealTriangle ≃ₜ idealTriangle) (hφ : ∀ x, β (φ x) = α x)
    {k j : Fin 3}
    (hj : ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 → (φ x : Fin 3 → ℝ) (j + 2) = 0)
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (k + 2) = 0)
    (hxy : (x : Fin 3 → ℝ) (k + 1) < (y : Fin 3 → ℝ) (k + 1)) :
    (φ x : Fin 3 → ℝ) (j + 1) < (φ y : Fin 3 → ℝ) (j + 1) := by
  classical
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p =>
    if hp : planeToTriangle p ∈ idealTriangle then triangleToPlane (φ ⟨planeToTriangle p, hp⟩)
    else 0
  have hΦ : ∀ p hp, Φ p = triangleToPlane (φ ⟨planeToTriangle p, hp⟩) := fun p hp => dif_pos hp
  have hΦm : ∀ p (hp : planeToTriangle p ∈ idealTriangle),
      planeToTriangle (Φ p) = φ ⟨planeToTriangle p, hp⟩ := fun p hp => by
    rw [hΦ p hp, planeToTriangle_triangleToPlane (φ _).2]
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => triangleToPlane (sideAt k t)
  have hc : ∀ t ∈ Ioo (0 : ℝ) 1, planeToTriangle (c t) ∈ idealTriangle := fun t ht => by
    rw [planeToTriangle_sideAt]
    exact sideAt_mem k ht.1 ht.2
  have hval : ∀ {z : idealTriangle}, (z : Fin 3 → ℝ) (k + 2) = 0 → ∀ i,
      planeToTriangle (Φ (c ((z : Fin 3 → ℝ) (k + 1)))) i = (φ z : Fin 3 → ℝ) i := by
    intro z hz i
    have hz' : planeToTriangle (c ((z : Fin 3 → ℝ) (k + 1))) = z := by
      rw [planeToTriangle_sideAt, ← eq_sideAt z.2 hz]
    have hmem : planeToTriangle (c ((z : Fin 3 → ℝ) (k + 1))) ∈ idealTriangle := by
      rw [hz']
      exact z.2
    rw [hΦm _ hmem]
    exact congrArg (fun w : idealTriangle => (φ w : Fin 3 → ℝ) i) (Subtype.ext hz')
  have hmono : StrictMonoOn (fun t => planeToTriangle (Φ (c t)) (j + 1)) (Ioo 0 1) := by
    have hder : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ a > 0,
        HasDerivAt (fun t => planeToTriangle (Φ (c t)) (j + 1)) a t := by
      intro t ht
      obtain ⟨L, hL, hdet⟩ := exists_hasFDerivWithinAt_transition hα hβ φ hφ hΦ (hc t ht)
      set v := triangleToPlane (sideAt k 1) - triangleToPlane (sideAt k 0) with hv
      have hi : ∀ i, HasFDerivWithinAt (fun q => planeToTriangle (Φ q) i) ((coordLin i).comp L)
          (planeToTriangle ⁻¹' idealTriangle) (c t) := fun i =>
        (hasFDerivAt_planeToTriangle i _).comp_hasFDerivWithinAt _ hL
      have hci : ∀ i, HasDerivAt (fun t => planeToTriangle (Φ (c t)) i) (coordLin i (L v)) t :=
        fun i => ((hi i).comp_hasDerivWithinAt t (hasDerivAt_sideAt k t).hasDerivWithinAt
          (s := Ioo 0 1) hc).hasDerivAt (Ioo_mem_nhds ht.1 ht.2)
      -- the height over the side `j` vanishes along the side and is nowhere negative
      have hzero : ∀ t ∈ Ioo (0 : ℝ) 1, planeToTriangle (Φ (c t)) (j + 2) = 0 := fun t ht => by
        rw [hΦm _ (hc t ht)]
        exact hj _ ((congrFun (planeToTriangle_sideAt k t) _).trans (sideAt_add_two k t))
      have hv0 : coordLin (j + 2) (L v) = 0 :=
        (hci (j + 2)).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t ht using hzero t ht))
      let w : EuclideanSpace ℝ (Fin 2) := !₂[1 / 3, 1 / 3] - c t
      have hm : planeToTriangle !₂[1 / 3, 1 / 3] ∈ idealTriangle :=
        planeToTriangle_mem_of_pos fun i => by
          rw [planeToTriangle_centre]
          norm_num
      have hw0 : 0 ≤ coordLin (j + 2) (L w) := by
        refine IsLocalMinOn.hasFDerivWithinAt_nonneg (f := fun q => planeToTriangle (Φ q) (j + 2))
          (f' := (coordLin (j + 2)).comp L) (IsMinOn.localize fun q hq => ?_) (hi (j + 2))
          (sub_mem_posTangentConeAt_of_segment_subset
            (convex_planeTriangle.segment_subset (hc t ht) hm))
        show planeToTriangle (Φ (c t)) (j + 2) ≤ planeToTriangle (Φ q) (j + 2)
        rw [hzero t ht, hΦm q hq]
        exact idealTriangle_nonneg (φ _).2 _
      have harea : 0 < v 0 * w 1 - v 1 * w 0 := by
        rw [← coordLin_mul_sub k, hv, coordLin_sub, coordLin_sub, coordLin_sub]
        simp only [planeToTriangle_sideAt, planeToTriangle_centre, sideAt_add_one, sideAt_add_two,
          c, w, coordLin_sub]
        norm_num
      have hLarea : coordLin (j + 1) (L v) * coordLin (j + 2) (L w) =
          (v 0 * w 1 - v 1 * w 0) * (L (EuclideanSpace.single 0 1) 0 *
            L (EuclideanSpace.single 1 1) 1 - L (EuclideanSpace.single 0 1) 1 *
            L (EuclideanSpace.single 1 1) 0) := by
        have hexp : ∀ u : EuclideanSpace ℝ (Fin 2), L u =
            u 0 • L (EuclideanSpace.single 0 1) + u 1 • L (EuclideanSpace.single 1 1) := by
          intro u
          rw [← map_smul, ← map_smul, ← map_add]
          congr 1
          ext i
          fin_cases i <;> simp
        have := coordLin_mul_sub j (L v) (L w)
        rw [hv0, zero_mul, sub_zero] at this
        rw [this, hexp v, hexp w]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      refine ⟨_, ?_, hci (j + 1)⟩
      by_contra h
      exact absurd (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hw0)
        (not_le.2 (hLarea ▸ mul_pos harea hdet))
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (fun t ht => ?_) fun t ht => ?_
    · obtain ⟨a, -, ha⟩ := hder t ht
      exact ha.continuousAt.continuousWithinAt
    · rw [interior_Ioo] at ht
      obtain ⟨a, ha0, ha⟩ := hder t ht
      rwa [ha.deriv]
  have h1 := hmono ⟨(idealTriangle_pos_of_side x.2 hx).2, idealTriangle_lt_one x.2 _⟩
    ⟨(idealTriangle_pos_of_side y.2 hy).2, idealTriangle_lt_one y.2 _⟩ hxy
  simp only [hval hx, hval hy] at h1
  exact h1

/-! ### The faces -/

/-- The triangle has a point off its sides. -/
theorem exists_pos : ∃ x : idealTriangle, ∀ i, 0 < (x : Fin 3 → ℝ) i := by
  have h : ∀ i, 0 < planeToTriangle !₂[1 / 3, 1 / 3] i := fun i => by
    rw [planeToTriangle_centre]
    norm_num
  exact ⟨⟨_, planeToTriangle_mem_of_pos h⟩, h⟩

section

variable {X F F' E : Type*} [TopologicalSpace X] {T : IdealTriangulation X F E}
  {T' : IdealTriangulation X F' E}

/-- The open faces of a triangulation lie in the open faces of any triangulation with the same
edges. -/
theorem exists_image_subset (he : ∀ e, T.edgeSet e = T'.edgeSet e) (f : F) :
    ∃ f', T.faceMap f '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} ⊆
      T'.faceMap f' '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} := by
  have hcover : ∀ x : idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) →
      ∃ f', T.faceMap f x ∈ T'.faceMap f' '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i} :=
    fun x hx => (T'.exists_mem_edgeSet_or_exists_mem_image _).resolve_left fun ⟨e, h⟩ =>
      T.faceMap_notMem_edgeSet_of_pos hx e (he e ▸ h)
  obtain ⟨x₀, h0⟩ := exists_pos
  obtain ⟨f', hf'⟩ := hcover x₀ h0
  refine ⟨f', (isPreconnected_setOf_forall_pos.image _
    (T.continuous_faceMap f).continuousOn).subset_left_of_subset_union
    (T'.isOpen_image_faceMap_setOf_forall_pos f')
    (v := ⋃ (g : F') (_ : g ≠ f'), T'.faceMap g '' {x : idealTriangle | ∀ i, 0 < (x : Fin 3 → ℝ) i})
    (isOpen_iUnion fun g => isOpen_iUnion fun _ => T'.isOpen_image_faceMap_setOf_forall_pos g)
    (disjoint_left.2 ?_) ?_ ⟨_, mem_image_of_mem _ h0, hf'⟩⟩
  · rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨g, hg, y, -, hy⟩ := mem_iUnion₂.1 h
    exact hg (T'.eq_of_faceMap_eq_of_pos hx hy.symm).1.symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := hcover x hx
    by_cases h : g = f'
    · exact Or.inl (h ▸ hg)
    · exact Or.inr (mem_iUnion₂.2 ⟨g, h, hg⟩)

/-- Two triangulations with the same edges have the same faces. -/
theorem exists_faceSet_eq (he : ∀ e, T.edgeSet e = T'.edgeSet e) :
    ∃ τ : F ≃ F', ∀ f, T.faceSet f = T'.faceSet (τ f) := by
  choose τ hτ using exists_image_subset he
  choose τ' hτ' using exists_image_subset fun e => (he e).symm
  obtain ⟨x₀, h0⟩ := exists_pos
  have h1 : ∀ f, τ' (τ f) = f := fun f => by
    obtain ⟨y, -, hy⟩ := hτ' _ (hτ f (mem_image_of_mem _ h0))
    exact ((T.eq_of_faceMap_eq_of_pos h0 hy.symm).1).symm
  have h2 : ∀ f, τ (τ' f) = f := fun f => by
    obtain ⟨y, -, hy⟩ := hτ _ (hτ' f (mem_image_of_mem _ h0))
    exact ((T'.eq_of_faceMap_eq_of_pos h0 hy.symm).1).symm
  refine ⟨⟨τ, τ', h1, h2⟩, fun f => ?_⟩
  rw [← T.closure_image_setOf_forall_pos, ← T'.closure_image_setOf_forall_pos]
  refine congrArg closure (Subset.antisymm (hτ f) ?_)
  have := hτ' (τ f)
  rwa [h1] at this

/-- A point of a face that lies on an edge lies on a side with this edge. -/
theorem exists_side_of_mem_edgeSet {f : F} {x : idealTriangle} {e : E}
    (h : T.faceMap f x ∈ T.edgeSet e) :
    ∃ l, T.side f l = e ∧ (x : Fin 3 → ℝ) (l + 2) = 0 := by
  obtain ⟨g, l, y, hl, hy, hyx⟩ := h
  rcases T.faceMap_eq_faceMap_iff.1 hyx with ⟨rfl, rfl⟩ | ⟨l₁, l₂, -, hs, h1, h2, -⟩
  · exact ⟨l, hl, hy⟩
  · obtain rfl := side_unique y.2 hy h1
    exact ⟨l₂, hs.symm.trans hl, h2⟩

/-- If a face of one triangulation is not self-folded, the same face of another triangulation with
the same edges is not self-folded either. -/
theorem injective_side (he : ∀ e, T.edgeSet e = T'.edgeSet e) {f : F} {f' : F'}
    (hf : T.faceSet f = T'.faceSet f') (hi : Function.Injective (T.side f)) :
    Function.Injective (T'.side f') := by
  have h : ∀ k, ∃ l, T'.side f' l = T.side f k := fun k => by
    let x : idealTriangle := ⟨_, sideAt_mem k (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)⟩
    obtain ⟨y, hy⟩ := hf.subset (mem_range_self x)
    obtain ⟨l, hl, -⟩ := exists_side_of_mem_edgeSet (T := T') (f := f') (x := y)
      (hy ▸ he _ ▸ T.faceMap_mem_edgeSet (sideAt_add_two k _))
    exact ⟨l, hl⟩
  choose j hj using h
  have hji : Function.Injective j := fun a b hab => hi (by rw [← hj, ← hj, hab])
  have hjs := Finite.surjective_of_injective hji
  intro a b hab
  obtain ⟨a, rfl⟩ := hjs a
  obtain ⟨b, rfl⟩ := hjs b
  rw [hj, hj] at hab
  rw [hi hab]

end

end RefinedNotions.SameArcs

namespace RefinedNotions

open Surface SameArcs

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X} {F F' E : Type*}
  {T : IdealTriangulation X F E} {T' : IdealTriangulation X F' E}

/-- **The arcs of a triangulation determine the cyclic order of the sides of its triangles.**  Two
smooth, positively oriented triangulations of an oriented surface with the same arcs have the same
triangles, and the sides of each triangle follow each other in the same cyclic order unless the
triangle is self-folded. -/
theorem exists_side_eq_of_edgeSet_eq (hT : T.IsSmooth I o) (hT' : T'.IsSmooth I o)
    (he : ∀ e, T.edgeSet e = T'.edgeSet e) :
    ∃ τ : F ≃ F', ∀ f, (∃ r, ∀ k, T'.side (τ f) (k + r) = T.side f k) ∨
      ¬ Function.Injective (T.side f) ∧ ¬ Function.Injective (T'.side (τ f)) := by
  obtain ⟨hE, hT⟩ := hT
  obtain ⟨_, hT'⟩ := hT'
  obtain ⟨τ, hτ⟩ := exists_faceSet_eq he
  refine ⟨τ, fun f => ?_⟩
  by_cases hi : Function.Injective (T.side f)
  swap
  · exact .inr ⟨hi, mt (injective_side (fun e => (he e).symm) (hτ f).symm) hi⟩
  have hi' := injective_side he (hτ f) hi
  -- the change of parametrisation
  let φ : idealTriangle ≃ₜ idealTriangle :=
    ((T.isEmbedding_faceMap_iff f).2 hi).toHomeomorph.trans ((Homeomorph.setCongr (hτ f)).trans
      ((T'.isEmbedding_faceMap_iff (τ f)).2 hi').toHomeomorph.symm)
  have hφ : ∀ x, T'.faceMap (τ f) (φ x) = T.faceMap f x := fun x =>
    congrArg Subtype.val (((T'.isEmbedding_faceMap_iff (τ f)).2
      hi').toHomeomorph.apply_symm_apply (Homeomorph.setCongr (hτ f)
        (((T.isEmbedding_faceMap_iff f).2 hi).toHomeomorph x)))
  -- it carries each side to the side on the same arc
  have hside : ∀ k (x : idealTriangle), (x : Fin 3 → ℝ) (k + 2) = 0 → ∃ l,
      T'.side (τ f) l = T.side f k ∧ (φ x : Fin 3 → ℝ) (l + 2) = 0 := fun k x hx =>
    exists_side_of_mem_edgeSet (hφ x ▸ he _ ▸ T.faceMap_mem_edgeSet hx)
  have hj : ∀ k, ∃ l, T'.side (τ f) l = T.side f k ∧
      ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 → (φ x : Fin 3 → ℝ) (l + 2) = 0 := by
    intro k
    obtain ⟨l, hl, -⟩ := hside k ⟨_, sideAt_mem k (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)⟩
      (sideAt_add_two k _)
    refine ⟨l, hl, fun x hx => ?_⟩
    obtain ⟨l', hl', h⟩ := hside k x hx
    rwa [hi' (hl'.trans hl.symm)] at h
  choose j hjs hj using hj
  have hadd := apply_add_one_eq φ hj fun k x y hx hy hxy =>
    apply_lt_apply (h := hE) (hT f) (hT' (τ f)) φ hφ (hj k) hx hy hxy
  have h1 : j 1 = j 0 + 1 := hadd 0
  have h2 : j 2 = j 0 + 1 + 1 := (hadd 1).trans (by rw [h1])
  refine .inl ⟨j 0, fun k => (congrArg _ ?_).trans (hjs k)⟩
  fin_cases k
  · exact zero_add _
  · exact (add_comm _ _).trans h1.symm
  · exact (add_comm _ _).trans ((add_assoc (j 0) 1 1).symm.trans h2.symm)

end RefinedNotions
