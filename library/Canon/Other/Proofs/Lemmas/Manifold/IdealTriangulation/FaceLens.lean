import Canon.Other.Proofs.Lemmas.Manifold.IdealFlip.TriangleBoundary
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeDiamond
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.Plane.ConvexCrossCuts

/-!
# Straightening an arc with both ends on one side

An arc in a triangle between two different points of one closed side is carried by an isotopy of
the surface, supported in the open face, to a flat lens over the segment between its ends.
-/

noncomputable section

open scoped Topology unitInterval
open Set Function

namespace Canon

/-- The height of the flat lens over the segment between `A` and `B`. -/
def lensHeight (A B x : ℝ) : ℝ := max 0 ((x - A) * (B - x)) / 4

/-- The lens height is continuous. -/
lemma continuous_lensHeight (A B : ℝ) : Continuous (lensHeight A B) := by
  unfold lensHeight; fun_prop

/-- The lens height is not negative. -/
lemma lensHeight_nonneg (A B x : ℝ) : 0 ≤ lensHeight A B x := by
  unfold lensHeight; positivity

/-- The lens is flat at both ends. -/
lemma lensHeight_left (A B : ℝ) : lensHeight A B A = 0 := by simp [lensHeight]

/-- The lens is flat at both ends. -/
lemma lensHeight_right (A B : ℝ) : lensHeight A B B = 0 := by simp [lensHeight]

/-- Strictly between its ends the lens is above the segment. -/
lemma lensHeight_pos {A B x : ℝ} (h : x ∈ Ioo (min A B) (max A B)) : 0 < lensHeight A B x := by
  refine div_pos (lt_max_of_lt_right ?_) (by norm_num)
  rcases le_total A B with hab | hab <;> simp [hab] at h <;> nlinarith

/-- The lens stays below the upper edges of the diamond. -/
lemma abs_add_lensHeight_le {A B x : ℝ} (hA : A ∈ Icc (-1 : ℝ) 1) (hB : B ∈ Icc (-1 : ℝ) 1)
    (hx : |x| ≤ 1) : |x| + lensHeight A B x ≤ 1 ∧ (|x| < 1 → |x| + lensHeight A B x < 1) := by
  have h : max 0 ((x - A) * (B - x)) ≤ 1 - x ^ 2 := by
    refine max_le (by nlinarith [abs_nonneg x, sq_abs x]) ?_
    obtain ⟨x₁, x₂⟩ := abs_le.1 hx
    rcases le_total A x with hax | hax <;> rcases le_total x B with hxb | hxb
    · nlinarith [mul_le_mul (show x - A ≤ x + 1 by linarith [hA.1]) (show B - x ≤ 1 - x by
        linarith [hB.2]) (sub_nonneg.2 hxb) (show 0 ≤ x + 1 by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hax) (sub_nonneg.2 hxb)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hax) (sub_nonneg.2 hxb)]
    · nlinarith [mul_le_mul (show A - x ≤ 1 - x by linarith [hA.2]) (show x - B ≤ x + 1 by
        linarith [hB.1]) (sub_nonneg.2 hxb) (show 0 ≤ 1 - x by linarith)]
  unfold lensHeight
  constructor
  · nlinarith [sq_abs x, abs_nonneg x]
  · intro hlt; nlinarith [sq_abs x, abs_nonneg x]

/-- The horizontal position of a point of the upper half of the diamond is a difference of two of
the coordinates of its image in the triangle. -/
lemma coord_sub_coord_diamondPoint (k : Fin 3) {x τ : ℝ} (h : |x| + τ ≤ 1) :
    stdTriangleCoord (k + 1) (diamondPoint k id x τ) -
      stdTriangleCoord k (diamondPoint k id x τ) = x := by
  obtain ⟨c₀, c₁, -⟩ := stdTriangleCoord_diamondPoint k (θ := id) (x := x) (τ := τ) rfl
  rw [projIcc_of_mem _ (half_mem_Icc h)] at c₀ c₁
  simp only [id] at c₀ c₁
  rw [c₀, c₁]
  rcases eq_or_ne (1 - τ) 0 with e | e
  · have : x = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg x))
    simp [e, this]
  · field_simp; ring

namespace IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S)

/-- A homeomorphism of the plane that is the identity outside the open triangle is carried by a
face map to an isotopy of the surface supported in the open face. -/
theorem exists_isIsotopicToId_face_of_plane (f : Fin T.numFaces) (χ : ℂ ≃ₜ ℂ)
    (hχ : ∀ x, x ∉ interior complexTriangle → χ x = x) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      (∀ x ∉ T.openFace f, ψ x = x) ∧
      ∀ w ∈ stdTriangle,
        ψ (T.face f w) = T.face f (planeToComplex.symm (χ (planeToComplex w))) := by
  set L : EuclideanPlane ≃ₜ ℂ := planeToComplex.toHomeomorph
  set K : Set ℂ := complexTriangle
  have hK : Convex ℝ K := convex_stdTriangle.linear_image planeToComplex.toLinearEquiv.toLinearMap
  have hKc : IsCompact K := isCompact_stdTriangle.image planeToComplex.continuous
  have hKi : (interior K).Nonempty := by
    rw [interior_complexTriangle]
    exact Nonempty.image _ ⟨(1 / 4 : ℝ) • EuclideanSpace.single 0 1 +
      (1 / 4 : ℝ) • EuclideanSpace.single 1 1, by norm_num [stdTriangleInterior]⟩
  have hmem_int : ∀ {w}, L w ∈ interior K ↔ w ∈ stdTriangleInterior := fun {w} => by
    rw [interior_complexTriangle]
    exact planeToComplex.injective.mem_set_image
  obtain ⟨H, hH, hHb, h₀, h₁, hout⟩ := exists_alexander_convex hK hKc hKi χ hχ
  set G : ℂ → S.carrier := fun c => T.face f (L.symm c) with hG
  have hGi : InjOn G (interior K) := fun a ha b hb e => by
    rw [← L.apply_symm_apply a] at ha
    rw [← L.apply_symm_apply b] at hb
    exact L.symm.injective (T.eq_of_face_eq_interior (stdTriangleInterior_subset (hmem_int.1 ha))
      (hmem_int.1 hb) e).2
  have himg : G '' interior K = T.openFace f := by
    rw [interior_complexTriangle, complexTriangleInterior, image_image]
    exact image_congr fun w _ => congrArg (T.face f) (L.symm_apply_apply w)
  obtain ⟨ψ, hψ, hψo, hψG⟩ := exists_isIsotopicToId_of_supported hKc interior_subset
    (G := G) ((T.face_continuousOn f).comp L.symm.continuous.continuousOn fun c hc => by
      obtain ⟨w, hw, rfl⟩ := hc
      rwa [show L.symm (planeToComplex w) = w from L.symm_apply_apply w])
    hGi (himg ▸ T.isOpen_openFace f)
    (fun c hc hc' hm => by
      obtain ⟨w, hw, rfl⟩ := hc
      rw [himg] at hm
      obtain ⟨y, hy, e⟩ := hm
      rw [hG] at e
      simp only [show L.symm (planeToComplex w) = w from L.symm_apply_apply w] at e
      exact hc' (hmem_int.2 ((T.eq_of_face_eq_interior hw hy e.symm).2 ▸ hy)))
    hH hHb h₀ (fun t x hx => hout t x hx) fun t c hc hm => by
      rw [← L.apply_symm_apply c] at hc
      exact absurd hm (T.notMem_marked f _ (hmem_int.1 hc))
  rw [himg] at hψo
  refine ⟨ψ, hψ, hψo, fun w hw => ?_⟩
  have := hψG (L w) (mem_image_of_mem _ hw)
  simpa [G, L, h₁] using this

/-- **Straightening an arc with both ends on one side**: an isotopy supported in the open face
carries the arc onto the flat lens over the segment between its ends. -/
theorem exists_isIsotopicToId_face_lens (f : Fin T.numFaces) (k : Fin 3) {z : ℝ → EuclideanPlane}
    {u v : ℝ} (huv : u < v) (hc : ContinuousOn z (Icc u v))
    (hi : MapsTo z (Ioo u v) stdTriangleInterior) (hinj : InjOn z (Ioo u v)) {A B : ℝ}
    (hA : A ∈ Icc (-1 : ℝ) 1) (hB : B ∈ Icc (-1 : ℝ) 1) (hAB : A ≠ B)
    (hu : z u = sidePath k ((1 + A) / 2)) (hv : z v = sidePath k ((1 + B) / 2)) :
    ∃ (χ : EuclideanPlane ≃ₜ EuclideanPlane) (ψ : S.carrier ≃ₜ S.carrier),
      MarkedSurface.IsIsotopicToId ψ ∧ (∀ w ∉ stdTriangleInterior, χ w = w) ∧
      (∀ x ∉ T.openFace f, ψ x = x) ∧ (∀ w ∈ stdTriangle, ψ (T.face f w) = T.face f (χ w)) ∧
      χ '' (z '' Ioo u v) =
        (fun x => diamondPoint k id x (lensHeight A B x)) '' Ioo (min A B) (max A B) := by
  classical
  set L : EuclideanPlane ≃ₜ ℂ := planeToComplex.toHomeomorph
  set K : Set ℂ := complexTriangle
  have hK : Convex ℝ K := convex_stdTriangle.linear_image planeToComplex.toLinearEquiv.toLinearMap
  have hKc : IsCompact K := isCompact_stdTriangle.image planeToComplex.continuous
  have hKi : (interior K).Nonempty := by
    rw [interior_complexTriangle]
    exact Nonempty.image _ ⟨(1 / 4 : ℝ) • EuclideanSpace.single 0 1 +
      (1 / 4 : ℝ) • EuclideanSpace.single 1 1, by norm_num [stdTriangleInterior]⟩
  have hmem_int : ∀ {w}, L w ∈ interior K ↔ w ∈ stdTriangleInterior := fun {w} => by
    rw [interior_complexTriangle]
    exact planeToComplex.injective.mem_set_image
  have hmem_fr : ∀ t ∈ Icc (0 : ℝ) 1, L (sidePath k t) ∈ frontier K := fun t ht => by
    rw [hKc.isClosed.frontier_eq]
    refine ⟨mem_image_of_mem _ (sidePath_mem_stdTriangle k ht), fun h => ?_⟩
    have hin := mem_stdTriangleInterior_iff_coord.1 (hmem_int.1 h) (k + 2)
    rw [stdTriangleCoord_sidePath] at hin
    fin_cases k <;> simp at hin
  have hhalf : ∀ {X : ℝ}, X ∈ Icc (-1 : ℝ) 1 → (1 + X) / 2 ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hne : sidePath k ((1 + A) / 2) ≠ sidePath k ((1 + B) / 2) := fun e =>
    hAB (by linarith [sidePath_injective k e])
  -- the two cross cuts
  set r : ℝ → ℝ := fun s => u + s * (v - u)
  have hrI : MapsTo r (Icc 0 1) (Icc u v) := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hrO : MapsTo r (Ioo 0 1) (Ioo u v) := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hrimg : r '' Ioo 0 1 = Ioo u v := by
    refine Subset.antisymm (image_subset_iff.2 hrO) fun y hy => ?_
    refine ⟨(y - u) / (v - u), ⟨div_pos (by linarith [hy.1]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [hy.2])⟩, ?_⟩
    simp only [r]
    rw [div_mul_cancel₀ _ (by linarith)]
    ring
  set X : ℝ → ℝ := fun s => A + s * (B - A)
  have hXI : ∀ s ∈ Icc (0 : ℝ) 1, X s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2, hA.1, hB.1], by nlinarith [hs.1, hs.2, hA.2, hB.2]⟩
  have hXO : ∀ s ∈ Ioo (0 : ℝ) 1, X s ∈ Ioo (min A B) (max A B) := fun s hs => by
    rcases hAB.lt_or_gt with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]
      constructor <;> simp only [X] <;> nlinarith [hs.1, hs.2]
    · rw [min_eq_right h.le, max_eq_left h.le]
      constructor <;> simp only [X] <;> nlinarith [hs.1, hs.2]
  have hXimg : X '' Ioo 0 1 = Ioo (min A B) (max A B) := by
    refine Subset.antisymm (image_subset_iff.2 hXO) fun y hy => ⟨(y - A) / (B - A), ?_, ?_⟩
    · have hne' : B - A ≠ 0 := sub_ne_zero.2 hAB.symm
      rcases hAB.lt_or_gt with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hy
        exact ⟨div_pos (by linarith [hy.1]) (by linarith),
          (div_lt_one (by linarith)).2 (by linarith [hy.2])⟩
      · rw [min_eq_right h.le, max_eq_left h.le] at hy
        exact ⟨div_pos_of_neg_of_neg (by linarith [hy.2]) (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith [hy.1])⟩
    · simp only [X]
      rw [div_mul_cancel₀ _ (sub_ne_zero.2 hAB.symm)]
      ring
  set p : ℝ → EuclideanPlane := fun x => diamondPoint k id x (lensHeight A B x)
  have hpc : Continuous p := by
    have h := (continuous_diamondPoint k continuousOn_id (bijOn_id _).mapsTo).comp
      (continuous_id.prodMk (continuous_lensHeight A B))
    exact h
  have hpA : p A = sidePath k ((1 + A) / 2) := by
    simp only [p, lensHeight_left, diamondPoint_zero k (abs_le.2 hA), id]
  have hpB : p B = sidePath k ((1 + B) / 2) := by
    simp only [p, lensHeight_right, diamondPoint_zero k (abs_le.2 hB), id]
  have hγ : IsConvexCrossCut K fun s => L (z (r s)) := by
    refine ⟨L.continuous.comp_continuousOn (hc.comp (by fun_prop) hrI), ?_, ?_, ?_,
      fun s hs => hmem_int.2 (hi (hrO hs))⟩
    · intro s hs t ht e
      have e' : z (r s) = z (r t) := L.injective e
      have hbd : ∀ y, (y = u ∨ y = v) → z y ∉ stdTriangleInterior := by
        rintro y (rfl | rfl) h
        · exact (hmem_fr _ (hhalf hA)).2 (hmem_int.2 (hu ▸ h))
        · exact (hmem_fr _ (hhalf hB)).2 (hmem_int.2 (hv ▸ h))
      have key : r s = r t := by
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hrI hs) with h | h | h <;>
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (hrI ht) with h' | h' | h'
        · exact h.trans h'.symm
        · rw [h, h', hu, hv] at e'; exact absurd e' hne
        · exact absurd (e' ▸ hi h') (hbd _ (.inl h))
        · rw [h, h', hu, hv] at e'; exact absurd e'.symm hne
        · exact h.trans h'.symm
        · exact absurd (e' ▸ hi h') (hbd _ (.inr h))
        · exact absurd (e'.symm ▸ hi h) (hbd _ (.inl h'))
        · exact absurd (e'.symm ▸ hi h) (hbd _ (.inr h'))
        · exact hinj h h' e'
      simp only [r] at key
      exact mul_right_cancel₀ (sub_ne_zero.2 huv.ne') (by linarith)
    · simpa [r, hu] using hmem_fr _ (hhalf hA)
    · simpa [r, hv] using hmem_fr _ (hhalf hB)
  have hδ : IsConvexCrossCut K fun s => L (p (X s)) := by
    refine ⟨(L.continuous.comp (hpc.comp (by fun_prop))).continuousOn, fun s hs t ht e => ?_,
      ?_, ?_, fun s hs => hmem_int.2 ?_⟩
    · have e' := congrArg (fun w => stdTriangleCoord (k + 1) w - stdTriangleCoord k w)
        (L.injective e : p (X s) = p (X t))
      simp only [p, coord_sub_coord_diamondPoint k
          (abs_add_lensHeight_le hA hB (abs_le.2 (hXI s hs))).1,
        coord_sub_coord_diamondPoint k (abs_add_lensHeight_le hA hB (abs_le.2 (hXI t ht))).1,
        X] at e'
      exact mul_right_cancel₀ (sub_ne_zero.2 hAB.symm) (by linarith)
    · simpa [X, hpA] using hmem_fr _ (hhalf hA)
    · simpa [X, hpB] using hmem_fr _ (hhalf hB)
    · have hx := hXO s hs
      have h1 : |X s| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [hx.1, hx.2, le_min hA.1 hB.1, max_le hA.2 hB.2]
      exact ((diamondPoint_mem_sector_iff k (bijOn_id _) (.inl ⟨rfl, rfl⟩)
        (abs_add_lensHeight_le hA hB h1.le).1 (lensHeight_pos hx)).2
          ((abs_add_lensHeight_le hA hB h1.le).2 h1)).1
  obtain ⟨χ, hχ, hχγ⟩ := exists_homeomorph_crossCut hK hKc hKi hγ hδ
    (by simp [r, X, hu, hpA]) (by simp [r, X, hv, hpB])
  obtain ⟨ψ, hψ, hψo, hψG⟩ := T.exists_isIsotopicToId_face_of_plane f χ hχ
  refine ⟨L.trans (χ.trans L.symm), ψ, hψ, fun w hw => ?_, hψo, fun w hw => ?_, ?_⟩
  · simp only [Homeomorph.trans_apply]
    rw [hχ _ (mt hmem_int.1 hw), L.symm_apply_apply]
  · exact hψG w hw
  · rw [← hrimg, ← hXimg, image_image, image_image, image_image]
    exact image_congr fun s hs => by
      simp only [Homeomorph.trans_apply, hχγ s (Ioo_subset_Icc_self hs), L.symm_apply_apply, p]

end IdealTriangulation

end Canon

end
